module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Expansion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
# API for regular fields

`Regular`: gauge estimates (`Evenly`) *and* internally the corresponding
ordinary estimates (`AllSmooth`). Use this pair especially on noncompact
domains. Prove rules first for `Evenly`; then applying also with the
ordinary gauge gives the corresponding rules for `Regular`.

Here smoothness and bounds on any set use *ambient* derivatives at points
of the set (convenient e.g. for fields on spheres provided with extensions).
-/

open Gauge Topology

variable {E F H ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Axes E ι]
  {G : Gauge} {s s' : Set E} {f g : ℋ (E → F)}

theorem AllSmooth.cOn {u : E → F} (hu : AllSmooth s u) : COn ⊤ u s :=
  fun x hx => contDiffAt_infty.mpr fun n =>
    Ev.const_iff.mp ((hu x (Ev.const_iff.mpr hx)).uc n le_top)

theorem Regular.cOn (hf : Regular G s f) : Ev (COn ⊤ f s) :=
  hf.smooth.mono fun h => h.cOn

theorem Evenly.restrict (hf : Evenly G s f) (hs : s' ⊆ s) : Evenly G s' f :=
  fun x hx => hf x (hx.mono fun h => hs h)

theorem Regular.restrict (hf : Regular G s f) (hs : s' ⊆ s) : Regular G s' f :=
  ⟨hf.estimates.restrict hs, hf.smooth.mono fun h => Evenly.restrict h hs⟩

theorem Evenly.locality (hf : Evenly G s f) (he : Ev (∀ x ∈ s, g =ᶠ[𝓝 x] f)) :
    Evenly G s g :=
  fun x hx => (hf x hx).congr (by evt [he, hx]; exact he _ hx)

theorem Regular.locality (hf : Regular G s f) (he : Ev (∀ x ∈ s, g =ᶠ[𝓝 x] f)) :
    Regular G s g :=
  ⟨hf.estimates.locality he, by
    evt [hf.smooth, he] with hf he
    exact Evenly.locality hf (Ev.const_iff.mpr he)⟩

theorem Regular.congr (hf : Regular G s f) (hs : IsOpen s) (he : Ev (Set.EqOn f g s)) :
    Regular G s g :=
  hf.locality <| he.mono fun h _ hx => h.symm.eventuallyEq_of_mem (hs.mem_nhds hx)

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]

namespace Evenly

theorem sub (hf : Evenly G s f) (hg : Evenly G s g) : Evenly G s (f - g) :=
  fun x h => (hf x h).sub (hg x h)

theorem add (hf : Evenly G s f) (hg : Evenly G s g) : Evenly G s (f + g) :=
  fun x h => (hf x h).add (hg x h)

theorem neg (hf : Evenly G s f) : Evenly G s (-f) :=
  fun x h => (hf x h).neg

theorem pd (hf : Evenly G s f) (i : ι) : Evenly G s (pd i f) :=
  fun x h => by simpa only [one_mul] using (hf x h).pd i (l := ⊤) le_top

theorem clm (hf : Evenly G s f) (L : F →L[ℝ] H) : Evenly G s (fun x => L (f x)) :=
  fun x h => (hf x h).clm L

theorem prodMk {g : ℋ (E → H)} (hf : Evenly G s f) (hg : Evenly G s g) :
    Evenly G s (fun x => (f x, g x)) :=
  fun x h => (hf x h).prodMk (hg x h)

theorem fst {f : ℋ (E → F × H)} (hf : Evenly G s f) : Evenly G s (fun x => (f x).1) :=
  fun x h => (hf x h).fst

theorem snd {f : ℋ (E → F × H)} (hf : Evenly G s f) : Evenly G s (fun x => (f x).2) :=
  fun x h => (hf x h).snd

theorem apply [Fintype κ] {f : ℋ (E → κ → F)} (hf : Evenly G s f) (i : κ) :
    Evenly G s (fun x => f x i) :=
  fun x h => (hf x h).apply i

theorem mul {f g : ℋ (E → A)} (hf : Evenly G s f) (hg : Evenly G s g) : Evenly G s (f * g) :=
  fun x h => by simpa only [one_mul] using! (hf x h).mul (hg x h)

theorem smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    {f : ℋ (E → A)} (hf : Evenly G s f) (hg : Evenly G s g) :
    Evenly G s (fun x => f x • g x) :=
  fun x h => by simpa only [one_mul] using (hf x h).smul (hg x h)

end Evenly

namespace Regular

theorem sub (hf : Regular G s f) (hg : Regular G s g) : Regular G s (f - g) :=
  ⟨hf.estimates.sub hg.estimates, (hf.smooth.and hg.smooth).mono fun h => Evenly.sub h.1 h.2⟩

theorem add (hf : Regular G s f) (hg : Regular G s g) : Regular G s (f + g) :=
  ⟨hf.estimates.add hg.estimates, (hf.smooth.and hg.smooth).mono fun h => Evenly.add h.1 h.2⟩

theorem neg (hf : Regular G s f) : Regular G s (-f) :=
  ⟨hf.estimates.neg, hf.smooth.mono fun h => Evenly.neg h⟩

theorem pd (hf : Regular G s f) (i : ι) : Regular G s (pd i f) :=
  ⟨hf.estimates.pd i, hf.smooth.mono fun h => Evenly.pd h i⟩

theorem clm (hf : Regular G s f) (L : F →L[ℝ] H) : Regular G s (fun x => L (f x)) :=
  ⟨hf.estimates.clm L, hf.smooth.mono fun h => Evenly.clm h L⟩

theorem prodMk {g : ℋ (E → H)} (hf : Regular G s f) (hg : Regular G s g) :
    Regular G s (fun x => (f x, g x)) :=
  ⟨hf.estimates.prodMk hg.estimates, (hf.smooth.and hg.smooth).mono fun h => Evenly.prodMk h.1 h.2⟩

theorem fst {f : ℋ (E → F × H)} (hf : Regular G s f) : Regular G s (fun x => (f x).1) :=
  ⟨hf.estimates.fst, hf.smooth.mono fun h => Evenly.fst h⟩

theorem snd {f : ℋ (E → F × H)} (hf : Regular G s f) : Regular G s (fun x => (f x).2) :=
  ⟨hf.estimates.snd, hf.smooth.mono fun h => Evenly.snd h⟩

theorem apply [Fintype κ] {f : ℋ (E → κ → F)} (hf : Regular G s f) (i : κ) :
    Regular G s (fun x => f x i) :=
  ⟨hf.estimates.apply i, hf.smooth.mono fun h => Evenly.apply h i⟩

theorem mul {f g : ℋ (E → A)} (hf : Regular G s f) (hg : Regular G s g) :
    Regular G s (f * g) :=
  ⟨hf.estimates.mul hg.estimates, (hf.smooth.and hg.smooth).mono fun h => Evenly.mul h.1 h.2⟩

theorem smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    {f : ℋ (E → A)} (hf : Regular G s f) (hg : Regular G s g) :
    Regular G s (fun x => f x • g x) :=
  ⟨hf.estimates.smul hg.estimates, (hf.smooth.and hg.smooth).mono fun h => Evenly.smul h.1 h.2⟩

end Regular

theorem Evenly.const {a : ℋ F} (ha : G.Dom a 1) : Evenly G s (fun _ => a) :=
  fun _ _ => Sym.const ha

theorem Regular.const {a : ℋ F} (ha : G.Dom a 1) : Regular G s (fun _ => a) :=
  ⟨Evenly.const ha, Ev.all (Evenly.const (Dom.const _))⟩

theorem Regular.fixed (a : F) : Regular G s (fun _ => a) := const (Dom.const a)

theorem Regular.zero : Regular G s (0 : ℋ (E → F)) := fixed 0

theorem AllSmooth.regular {u : E → F} (hu : AllSmooth s u) : Regular G s u :=
  ⟨fun x h => (hu x h).of_ordinary, Ev.const_iff.mpr hu⟩

theorem AllSmooth.compact {u : E → F} (hs : IsCompact s) (hu : COn ⊤ u s) :
    AllSmooth s u :=
  fun _ h => (Safe.of_compact hs h).sym hu

theorem Regular.compact {u : E → F} (hs : IsCompact s) (hu : COn ⊤ u s) : Regular G s u :=
  (AllSmooth.compact hs hu).regular

theorem Regular.of_compact (hs : IsCompact s) (hu : Ev (COn ⊤ f s))
    (hf : Evenly G s f) : Regular G s f :=
  ⟨hf, hu.mono fun h => AllSmooth.compact hs h⟩

theorem Regular.inside {u : E → F} (hs : s ⊆ s') (ht : IsCompact s') (hu : COn ⊤ u s') :
    Regular G s u :=
  (compact ht hu).restrict hs

theorem Evenly.pi [Fintype κ] {f : ℋ (E → κ → F)}
    (hf : ∀ i, Evenly G s (fun x => f x i)) : Evenly G s f :=
  fun x h => Sym.pi fun i => hf i x h

theorem Regular.pi [Fintype κ] {f : ℋ (E → κ → F)}
    (hf : ∀ i, Regular G s (fun x => f x i)) : Regular G s f := by
  refine ⟨Evenly.pi fun i => (hf i).estimates, ?_⟩
  have : Ev (∀ i, AllSmooth s (fun x => f x i)) :=
    Filter.eventually_all.mpr fun i => (hf i).smooth
  exact this.mono fun h => Evenly.pi h

theorem Regular.sum (t : Finset κ) {u : ℋ (κ → E → F)}
    (hu : ∀ i ∈ t, Regular G s (u i)) : Regular G s (∑ i ∈ t, u i) :=
  seq_sum_induction _ add zero hu

theorem Regular.sumFn (t : Finset κ) {u : ℋ (κ → E → F)}
    (hu : ∀ i ∈ t, Regular G s (u i)) : Regular G s (fun x => ∑ i ∈ t, u i x) := by
  simp only [← Finset.sum_apply]
  exact sum t hu

variable [Axes F κ] [Fintype κ] {v : ℋ (F → H)} {t : Set F}

theorem Evenly.comp (hv : Evenly G t v) (hf : Evenly G s f)
    (hm : Ev (Set.MapsTo f s t)) : Evenly G s (fun x => v (f x)) :=
  fun x h => (hv (f x) (by evt [hm, h]; exact hm h)).comp (hf x h).drift.fits_one

theorem Regular.comp (hv : Regular G t v) (hf : Regular G s f)
    (hm : Ev (Set.MapsTo f s t)) : Regular G s (fun x => v (f x)) :=
  ⟨hv.estimates.comp hf.estimates hm, by
    evt [hv.smooth, hf.smooth, hm] with hv hf hm
    exact Evenly.comp hv hf (Ev.const_iff.mpr hm)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
