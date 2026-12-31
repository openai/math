module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.WardCore

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Sites: global requirements on a header, and strong transfer

Symmetric pair: in addition to the damping and anti-symmetry buffer
in the vacuum metric, this includes the course geometry in the filled
metric.

`StrongShell` specifies a converging family of data (at the baseline
regularity), **not** requiring e.g. vacuum or damping.

`HeaderWorld` and `HeaderStrong`: transfer and estimates. In particular,
given a header, a strong move or a period repetition again yields one.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter SmoothBranching.Geometry SmoothBranching.Bichar Branching.Cyl SmoothBranching.Cyl SmoothBranching.World
open scoped Topology ContDiff Matrix.Norms.Elementwise

structure GlobalFront (φ : Farm) (s : Shell) : Prop where
  ma : Damping.Ma (1.0001 / φ.θ.S) s.g
  prism : PrismWard s.g
  course : PRS.Course (φ.θ.S / 2) s.p s.f
  track (x) : rad x ≤ φ.rho → PRS.Flight.Track s.f false x

/-- Regularity and support requirements for data, independent of
requested through-level. -/
structure Coated (φ : Farm) (s : Shell) : Prop where
  echo : Echo s.p s.g
  echo_f : Echo s.p s.f
  isCd : IsCd φ.j s.g
  isCd_f : IsCd φ.j s.f
  clean : s.dirty ⊆ {z | rad (sp z) < φ.rho}
  clean_rev : s.rev.dirty ⊆ {z | rad (sp z) < φ.rho}

/-- Strong convergence for shell data: same period, coated, metric convergence.
No hypotheses required on the reference itself (typically applied at a header). -/
structure StrongShell (φ : Farm) {ι : Type*} (l : Filter ι) (s : ι → Shell) (s₀ : Shell) :
    Prop where
  same : ∀ᶠ i in l, (s i).p = s₀.p
  coated : ∀ᶠ i in l, Coated φ (s i)
  tends : TendsCOn φ.j l (fun i => (s i).g) s₀.g X
  tends_f : TendsCOn φ.j l (fun i => (s i).f) s₀.f X

/-- Convergence of the I markings in strong transfers. -/
structure FaceConvergence (φ : Farm) {ι : Type*} (l : Filter ι) (s : ι → Shell) (s₀ : Shell) :
    Prop where
  sheet : TendsCOn φ.θ.G l (fun i => (s i).sheet.state) s₀.sheet.state {v | rad v.2 = 1}
  src : TendsCOn φ.θ.G l (fun i => (s i).src) s₀.src univ
  sink : TendsCOn φ.θ.G l (fun i => (s i).sink) s₀.sink univ
  red : TendsCOn φ.θ.G l (fun i => (s i).red) s₀.red univ
  rates : Tendsto (fun i => (s i).rates φ.θ.a) l (𝓝 (s₀.rates φ.θ.a))
  κ : Tendsto (fun i => (s i).κ) l (𝓝 s₀.κ)
  k : Tendsto (fun i => (s i).k) l (𝓝 s₀.k)

section
open SmoothBranching.Extensions

variable {φ : Farm} {ι : Type*} {l : Filter ι} {s : ι → Shell} {s₀ : Shell}

lemma Coated.move (hs : Coated φ s₀)
    {g : Fabric} (he : Echo s₀.p g) (hc : IsCd φ.j g) :
    Coated φ (s₀.move g) where
  echo := he
  echo_f := by
    simp only [Shell.move_p, Shell.move_f]
    intro x
    simp only [Pi.add_apply, Pi.sub_apply, hs.echo_f x, he x, hs.echo x]
  isCd := hc
  isCd_f := by
    simp only [Shell.move_f]
    exact ⟨by simp [hs.isCd.at_zero, hs.isCd_f.at_zero, hc.at_zero],
      fun hx => (hs.isCd_f.contDiffAt hx).add
        ((hc.contDiffAt hx).sub (hs.isCd.contDiffAt hx))⟩
  clean := by rw [Shell.move_dirty]; exact hs.clean
  clean_rev := by rw [Shell.move_rev, Shell.move_dirty]; exact hs.clean_rev

lemma Coated.strong_move (hs : Coated φ s₀)
    {g : ι → Fabric} (he : ∀ᶠ i in l, Echo s₀.p (g i))
    (hc : ∀ᶠ i in l, IsCd φ.j (g i)) (ht : TendsCOn φ.j l g s₀.g X) :
    StrongShell φ l (fun i => s₀.move (g i)) s₀ where
  same := Eventually.of_forall fun _ => rfl
  coated := (he.and hc).mono fun _ h => hs.move h.1 h.2
  tends := ht
  tends_f x hx := by
    simpa only [Shell.move_f, sub_self, add_zero] using!
      ((hs.isCd_f.contDiffAt hx).tendsCAt.add
        ((ht x hx).sub (hs.isCd.contDiffAt hx).tendsCAt))

lemma Coated.strong_const (hs : Coated φ s₀) :
    StrongShell φ l (fun _ => s₀) s₀ where
  same := Eventually.of_forall fun _ => rfl
  coated := Eventually.of_forall fun _ => hs
  tends _ hx := (hs.isCd.contDiffAt hx).tendsCAt
  tends_f _ hx := (hs.isCd_f.contDiffAt hx).tendsCAt

lemma Coated.rev (h : Coated φ s₀) : Coated φ s₀.rev := by
  have cd {g : Fabric} (hc : IsCd φ.j g) : IsCd φ.j (PRS.face true g) :=
    ⟨by simpa using hc.at_zero,
      fun hx => PRS.contDiffAt_face (WithTop.coe_le_coe.mpr le_top) hx
        (hc.contDiffAt (PRS.turn_mem.mpr hx))⟩
  exact ⟨h.echo.face true, h.echo_f.face true, cd h.isCd, cd h.isCd_f, h.clean_rev,
    by rw [Shell.rev_rev]; exact h.clean⟩

namespace StrongShell

variable (h : StrongShell φ l s s₀)
include h

lemma reindex {ι' : Type*} {L : Filter ι'} {e : ι' → ι} (he : Tendsto e L l) :
    StrongShell φ L (fun i => s (e i)) s₀ where
  same := he.eventually h.same
  coated := he.eventually h.coated
  tends x hx := (h.tends x hx).reindex he
  tends_f x hx := (h.tends_f x hx).reindex he

lemma same_P : ∀ᶠ i in l, (s i).P = s₀.P :=
  h.same.mono fun _ e => by rw [Shell.P, e]

lemma chamber_i : TendsCOn φ.j l (fun i => (s i).i) s₀.i univ :=
  tendsCOn_back (WithTop.coe_le_coe.mpr le_top) h.tends .i

lemma chamber_fi : TendsCOn φ.j l (fun i => (s i).fi) s₀.fi univ :=
  tendsCOn_back (WithTop.coe_le_coe.mpr le_top) h.tends_f .i

lemma rev : StrongShell φ l (fun i => (s i).rev) s₀.rev where
  same := h.same
  coated := h.coated.mono fun _ => Coated.rev
  tends := PRS.tendsCOn_face (WithTop.coe_le_coe.mpr le_top) h.tends true
  tends_f := PRS.tendsCOn_face (WithTop.coe_le_coe.mpr le_top) h.tends_f true

end StrongShell
end

variable [SiteCore]

namespace Header

variable {φ : Farm} {r : ℝ} {s : Shell} (hs : Header φ r s)
include hs

lemma coated : Coated φ s :=
  ⟨hs.echo, hs.echo_f, hs.isCd, hs.isCd_f, hs.clean, hs.clean_rev⟩

lemma cd_met {x : V 4} (hx : x ∈ X) : ContDiffAt ℝ φ.j (met s.g) x :=
  contDiffAt_met (hs.isCd.contDiffAt hx)

lemma cd_met_f {x : V 4} (hx : x ∈ X) : ContDiffAt ℝ φ.j (met s.f) x :=
  contDiffAt_met (hs.isCd_f.contDiffAt hx)

lemma cd_back (c : Ch) : ContDiff ℝ φ.j (back c s.g) :=
  contDiff_back (WithTop.coe_le_coe.mpr le_top)
    (fun _ hx => (hs.isCd.contDiffAt hx).contDiffWithinAt) c

lemma cd_back_f (c : Ch) : ContDiff ℝ φ.j (back c s.f) :=
  contDiff_back (WithTop.coe_le_coe.mpr le_top)
    (fun _ hx => (hs.isCd_f.contDiffAt hx).contDiffWithinAt) c

lemma cd_i : ContDiff ℝ φ.j s.i := hs.cd_back .i
lemma cd_fi : ContDiff ℝ φ.j s.fi := hs.cd_back_f .i

end Header

class HeaderWorld : Prop where
  world {φ : Farm} {r : ℝ} {s : Shell} :
    Header φ r s → GlobalFront φ s
  damped {φ : Farm} {r : ℝ} {s : Shell} :
    Header φ r s → Damping.Damped φ.j s.g
  live {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s → Live s.g
  live_f {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s → Live s.f
  reach {φ : Farm} {r r' : ℝ} {s : Shell} :
    Header φ r s → 0.193 ≤ r' → r' ≤ 0.202 → Header φ r' s
  rep {φ : Farm} {r : ℝ} {s : Shell} {n : ℕ} :
    Header φ r s → 0 < n → Header φ r (s.rep n)
  rev {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s → Header φ r s.rev

class HeaderStrong : Prop where
  strong {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {φ : Farm} {r : ℝ} {s : ι → Shell} {s₀ : Shell} :
    Header φ r s₀ → StrongShell φ l s s₀ → ∀ᶠ i in l, Header φ r (s i)
  faceConvergence {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {φ : Farm} {r : ℝ} {s : ι → Shell} {s₀ : Shell} :
    Header φ r s₀ → StrongShell φ l s s₀ → FaceConvergence φ l s s₀

namespace Header

export HeaderWorld (world damped live live_f reach rep rev)
export HeaderStrong (strong faceConvergence)

variable [HeaderWorld] {φ : Farm} {r : ℝ} {s : Shell} (hs : Header φ r s)
include hs

lemma mono {r' : ℝ} (lo : 0.193 ≤ r') (hr : r' ≤ r) : Header φ r' s :=
  hs.reach lo (hr.trans hs.r_hi)

lemma ma : Damping.Ma (1.01 / φ.θ.S) s.g :=
  hs.world.ma.mono (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

lemma prism : PrismWard s.g := hs.world.prism

lemma course : PRS.Course (φ.θ.S / 2) s.p s.f := hs.world.course

lemma track (x : V 3) (hx : rad x ≤ φ.rho) : PRS.Flight.Track s.f false x :=
  hs.world.track x hx

end Header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
