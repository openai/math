module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteGallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Safety

/-!
# Continuation at sites

Cf. Hd and Xk–Xo. After mounting circuitry, we will want to retain
the site condition through repetitions and moves to nearby calibrated
sites. In this file:

* explicit definition (constructor and elimination API);
* stability requirements for strong moves of sites;
* contracts for repetition and persistence.

`Heart` here is still abstract; its continuation requirements are separate.
We give also finer-grained contracts, to allow working e.g. with markings
before knowing access or having secured spin separation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
@[expose] public section

open Filter Geometry Bichar Cyl
open scoped Topology

variable [SiteCore]

/-! ## Realize the site classes -/

class SiteIntro [SiteData] : Prop where
  of_header {env : Env} {laser : Bool} {s : Shell} :
    Header env.farm (cap laser) s → s.Winds →
    (laser = false → env.safety.Stable env.farm s) → Posture env laser s
  safe {env : Env} {s : Shell} :
    Posture env false s → env.safety.Stable env.farm s
  of_marks {env : Env} {laser : Bool} {s : Site} :
    Posture env laser s.shell → Heart env.farm (cap laser) s.shell → SiteMarks env s →
    SiteGood env laser s

namespace Posture
export SiteIntro (of_header safe)
end Posture

namespace SiteGood
export SiteIntro (of_marks)
end SiteGood

@[instance_reducible] def makeSiteData : SiteData where
  posture env laser s := s.Winds ∧ (laser = false → env.safety.Stable env.farm s)
  good env _laser s := SiteMarks env s

section
attribute [local instance] makeSiteData

theorem makeSiteIntro : @SiteIntro _ makeSiteData where
  of_header h hw hs := ⟨h, hw, hs⟩
  safe h := h.posture_extra.2 rfl
  of_marks h hh hm := ⟨h, hh, hm⟩

theorem makeSiteAssets : @SiteAssets _ makeSiteData where
  winds h := h.posture_extra.1
  marks h := h.site_extra

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.makeSiteData SmoothBranching.Cal.makeSiteIntro SmoothBranching.Cal.makeSiteAssets

/-! ## Calibration -/

/-- Markings except spin. -/
structure Scaffold (env : Env) (s : Site) : Prop where
  marked : Hb.IsMarked (env.job s.P) s.i s.program
  geo : Hb.MarkedGeo env.circuit s.P Sector.R s.i
    s.shell.sheet s.shell.src s.shell.sink s.program
  crossing : Hb.ClearCrossing env.circuit s.P s.i s.shell.sheet s.program
  hits : Hits env.farm env.circuit s.shell s.program

omit [SiteCore] in
lemma Scaffold.marks {env : Env} {s : Site} (h : Scaffold env s)
    (hs : Hb.SpinOK (env.job s.P) s.i s.program) : SiteMarks env s :=
  ⟨h.marked, hs, h.geo, h.crossing, h.hits⟩

omit [SiteCore] in
lemma SiteMarks.scaffold {env : Env} {s : Site} (h : SiteMarks env s) : Scaffold env s :=
  ⟨h.marked, h.geo, h.crossing, h.hits⟩

/-- Requirements for moving to nearby marked data. -/
structure StrongSite (env : Env) {ι : Type} (l : Filter ι) (s : ι → Site) (s₀ : Site) :
    Prop where
  shell : StrongShell env.farm l (fun i => (s i).shell) s₀.shell
  dirty : ∀ᶠ i in l, (s i).shell.dirty ⊆ s₀.shell.dirty
  program : Tendsto (fun i => (s i).program) l (𝓝 s₀.program)
  high : TendsCOn (env.job s₀.P).loss l (fun i => (s i).g) s₀.g X
  marked : ∀ᶠ i in l, Hb.IsMarked (env.job (s i).P) (s i).i (s i).program

omit [SiteCore] in
lemma StrongSite.reindex {env : Env} {ι ι' : Type} {l : Filter ι} {s : ι → Site} {s₀ : Site}
    (h : StrongSite env l s s₀) {L : Filter ι'} {f : ι' → ι} (hf : Tendsto f L l) :
    StrongSite env L (fun i => s (f i)) s₀ where
  shell := h.shell.reindex hf
  dirty := hf.eventually h.dirty
  program := h.program.comp hf
  high x hx := (h.high x hx).reindex hf
  marked := hf.eventually h.marked

class SiteContinuation [SiteData] : Prop where
  scaffold_rep {env : Env} {s : Site} {r : ℝ} {n : ℕ} :
    Scaffold env s → Header env.farm r s.shell →
    IsCd (env.job s.P).loss s.g → 0 < n → Scaffold env (s.rep n)
  marks_rep {env : Env} {s : Site} {r : ℝ} {n : ℕ} :
    SiteMarks env s → Header env.farm r s.shell →
    IsCd (env.job s.P).loss s.g → 0 < n → SiteMarks env (s.rep n)
  bundle {env : Env} {r : ℝ} {ι : Type} {l : Filter ι} {s : ι → Site} {s₀ : Site} :
    Scaffold env s₀ → Header env.farm r s₀.shell → StrongSite env l s s₀ →
    Hb.ProgramBundle (env.job s₀.P) l (fun i => (s i).i) (fun i => (s i).program) s₀.program
  scaffold_strong {env : Env} {r : ℝ} {ι : Type} {l : Filter ι} {s : ι → Site} {s₀ : Site} :
    Scaffold env s₀ → Header env.farm r s₀.shell → StrongSite env l s s₀ →
    ∀ᶠ i in l, Scaffold env (s i)
  marks_strong {env : Env} {r : ℝ} {ι : Type} {l : Filter ι} {s : ι → Site} {s₀ : Site} :
    SiteMarks env s₀ → Header env.farm r s₀.shell → StrongSite env l s s₀ →
    ∀ᶠ i in l, SiteMarks env (s i)
  posture_post {env : Env} {laser : Bool} {s : Shell} :
    Posture env laser s → Posture env true s
  posture_rep {env : Env} {laser : Bool} {s : Shell} {e : Phase} {n : ℕ} :
    Posture env laser s → (env.pinned = true → Pin.Tangency s.e s.P env.K e) → 0 < n →
    Posture env laser (s.rep n)
  posture_strong {env : Env} {laser : Bool} {ι : Type} {l : Filter ι}
      {s : ι → Shell} {s₀ : Shell} :
    Posture env laser s₀ → StrongShell env.farm l s s₀ →
    (∀ᶠ i in l, (s i).dirty ⊆ s₀.dirty) → ∀ᶠ i in l, Posture env laser (s i)
  post {env : Env} {laser : Bool} {s : Site} :
    SiteGood env laser s → SiteGood env true s
  rep {env : Env} {laser : Bool} {s : Site} {n : ℕ} :
    SiteGood env laser s → IsCd (env.job s.P).loss s.g →
    0 < n → SiteGood env laser (s.rep n)
  strong {env : Env} {laser : Bool} {ι : Type} {l : Filter ι} {s : ι → Site} {s₀ : Site} :
    SiteGood env laser s₀ → StrongSite env l s s₀ →
    (∀ᶠ i in l, Heart env.farm (cap laser) (s i).shell) →
    ∀ᶠ i in l, SiteGood env laser (s i)

namespace Scaffold
export SiteContinuation (bundle)
alias rep := SiteContinuation.scaffold_rep
alias strong := SiteContinuation.scaffold_strong
end Scaffold

namespace SiteMarks
alias rep := SiteContinuation.marks_rep
alias strong := SiteContinuation.marks_strong
end SiteMarks

namespace Posture
alias post := SiteContinuation.posture_post
alias rep := SiteContinuation.posture_rep
alias strong := SiteContinuation.posture_strong

lemma safety [SiteData] [SiteIntro] {env : Env} {s : Shell} (h : Posture env false s) :
    env.safety.Valid env.farm s :=
  h.safe.valid h.header

end Posture

namespace SiteGood
export SiteContinuation (post rep strong)

lemma scaffold [SiteData] [SiteAssets] {env : Env} {laser : Bool} {s : Site}
    (h : SiteGood env laser s) : Scaffold env s := h.marks.scaffold

end SiteGood

lemma Grand.site [GalleryAPI] [SiteData] [SiteAssets]
    {env : Env} {laser : Bool} {ι : Type} {l : Filter ι} {s : ι → Site} {s₀ : Site} {G : Gallery}
    (h : Grand env laser s₀ G) (hs : SiteGood env laser s₀)
    (ht : StrongSite env l s s₀)
    (he : ∀ᶠ i in l, SiteGood env laser (s i)) :
    ∀ᶠ i in l, Grand env laser (s i) G :=
  h.strong hs.display (he.mono fun _ hi => hi.display) ht.shell ht.dirty ht.program

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
