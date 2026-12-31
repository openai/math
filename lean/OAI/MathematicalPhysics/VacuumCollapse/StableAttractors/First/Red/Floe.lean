module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Cv

/-!
# Smooth family convergence

A variant of `CvJet` at all points over a given standard point.
Pack the sequence and its limit as `❄ α`. Use `Floe n f x` to mean
jet convergence towards `f`'s designated limit, over `x`. This
also subsumes purely standard regularity by taking constant sequences.

For `f : ❄ (E → F)` use `@f noon` for the standard function; `f`
in a sequence (such as a field of a `CvJet` hypothesis) will take
the index from `Cur`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false
open scoped Accelerate

open scoped Est

open Filter Topology MeasureTheory

class inductive Flake
  | noon
  | day (i : Cur)

export Flake (noon)

scoped instance [i : Cur] : Flake := .day i

scoped macro:max "❄ " x:term:max : term => `([Flake] → $x)

/-- Joining a sequence to its limit. -/
abbrev snow {α : Type*} (a : ℋ α) (b : α) [i : Flake] : α :=
  match i with
  | .noon => b
  | .day j => @a j

variable {E F G ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

@[estimate f +n]
def Floe (n : ℕ∞) (f : ❄ (E → F)) (x : E) : Prop :=
  ∀ y : ℋ E, Cv y x → CvJet n f y (@f noon) x

namespace Floe
open scoped EO

variable {n m : ℕ∞} {f g : ❄ (E → F)} {x : E}

theorem reg (hf : Floe n f x) : CAt n (@f noon) x :=
  (hf x tendsto_const_nhds).reg

theorem fixed {f : E → F} (hf : CAt n f x) : Floe n f x :=
  fun _ h => CvJet.fixed hf h

@[est_weaken] theorem lower (hf : Floe n f x) (hm : m ≤ n) : Floe m f x :=
  fun _ h => (hf _ h).lower hm

attribute [est 25] fixed

theorem const {c : ❄ F} (hc : Cv c (@c noon)) : Floe n (fun _ => c) x :=
  fun _ _ => .const hc

theorem congr (hf : Floe n f x)
    (h0 : @g noon =ᶠ[𝓝 x] @f noon)
    (he : ∀ y : ℋ E, Cv y x → Ev (g =ᶠ[𝓝 y] f)) :
    Floe n g x :=
  fun y hy => (hf y hy).congr (he y hy) h0

@[est 20]
theorem chain [Axes F κ] [Fintype κ] {g : ❄ (F → G)}
    (hf : Floe n f x) (hg : Floe n g (@f noon x)) :
    Floe n (fun z => g (f z)) x := by
  intro y hy
  exact (hg _ (hf y hy).val).comp (hf y hy)

theorem smooth {g : F → G} (hf : Floe n f x) (hg : CAt n g (@f noon x)) :
    Floe n (fun z => g (f z)) x := by
  intro y hy
  exact (hf y hy).smooth hg

@[est] theorem neg
    (hf : Floe n f x) :
    Floe n (fun z => -f z) x :=
  fun y hy => (hf y hy).neg

@[est] theorem add
    (hf : Floe n f x) (hg : Floe n g x) :
    Floe n (fun z => f z + g z) x :=
  fun y hy => (hf y hy).add (hg y hy)

@[est] theorem sub
    (hf : Floe n f x) (hg : Floe n g x) :
    Floe n (fun z => f z - g z) x :=
  fun y hy => (hf y hy).sub (hg y hy)

@[est] theorem mul {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f g : ❄ (E → A)}
    (hf : Floe n f x) (hg : Floe n g x) :
    Floe n (fun z => f z * g z) x :=
  fun y hy => (hf y hy).mul (hg y hy)

@[est] theorem smul {f : ❄ (E → ℝ)}
    (hf : Floe n f x) (hg : Floe n g x) :
    Floe n (fun z => f z • g z) x :=
  fun y hy => (hf y hy).smul (hg y hy)

@[est] theorem eval {f : ❄ (E → F →L[ℝ] G)}
    (hf : Floe n f x) (hg : Floe n g x) :
    Floe n (fun z => f z (g z)) x :=
  fun y hy => (hf y hy).eval (hg y hy)

@[est] theorem prodMk {g : ❄ (E → G)}
    (hf : Floe n f x) (hg : Floe n g x) :
    Floe n (fun z => (f z, g z)) x :=
  fun y hy => (hf y hy).prodMk (hg y hy)

@[est] theorem fst {f : ❄ (E → F × G)}
    (hf : Floe n f x) :
    Floe n (fun z => (f z).1) x :=
  fun y hy => (hf y hy).fst

@[est] theorem snd {f : ❄ (E → F × G)}
    (hf : Floe n f x) :
    Floe n (fun z => (f z).2) x :=
  fun y hy => (hf y hy).snd

@[est 40] theorem apply [Fintype κ] {f : ❄ (E → κ → F)}
    (hf : Floe n f x) (i : κ) :
    Floe n (fun z => f z i) x :=
  fun y hy => (hf y hy).apply i

@[est] theorem clm (hf : Floe n f x) (L : F →L[ℝ] G) :
    Floe n (fun z => L (f z)) x :=
  fun y hy => (hf y hy).clm L

@[est] theorem pi [Fintype κ] {f : ❄ (κ → E → F)}
    (hf : ∀ i, Floe n (f i) x) :
    Floe n (fun z i => f i z) x := by
  intro y hy
  exact .pi fun i => hf i y hy

@[est] theorem sum (s : Finset κ) {f : ❄ (κ → E → F)}
    (hf : ∀ i ∈ s, Floe n (f i) x) :
    Floe n (fun z => ∑ i ∈ s, f i z) x := by
  intro y hy
  exact .sum s fun i hi => hf i hi y hy

@[est] theorem pd (hf : Floe (n+1) f x) (i : ι) :
    Floe n (StableAttractors.pd i f) x :=
  fun y hy => (hf y hy).pd i le_rfl

@[est] theorem pds (w : List ι) (hf : Floe (n+w.length) f x) :
    Floe n (StableAttractors.pds w f) x :=
  fun y hy => (hf y hy).pds w le_rfl

@[est] theorem fderivJet [Fintype ι] (hf : Floe (n+1) f x) :
    Floe n (fderiv ℝ f) x :=
  fun y hy => (hf y hy).fderivJet le_rfl

section

variable [Axes G κ] {f : ❄ (G × E → F)} {z : G × E}

theorem right_pds (w : List ι)
    (hf : Floe (n+w.length) f z) :
    Floe n (fun p => StableAttractors.pds w (fun u => f (p.1, u)) p.2) z := by
  refine (pds (w.map Sum.inr) (by simpa using hf)).congr ?_ ?_
  · filter_upwards [(hf.reg.lower (l := w.length) (by enat_omega)).ev_nat]
    exact fun _ h => pds_right w h
  · intro y hy
    evt [(hf _ hy).uc w.length (by enat_omega)] with h
    filter_upwards [h.ev_nat]
    exact fun _ h => pds_right w h

theorem right_pd (i : ι) (hf : Floe (n+1) f z) :
    Floe n (fun p => StableAttractors.pd i (fun u => f (p.1, u)) p.2) z :=
  right_pds [i] hf

end

section

variable [Axes G κ] [Fintype ι] [Fintype κ]
  {f : ❄ (G → E → F)} {g : ❄ (G → E)} {z : G}

@[est 900]
theorem pds_family (w : List ι)
    (hf : Floe (n+w.length) (fun p : G × E => f p.1 p.2) (z, @g noon z))
    (hg : Floe n g z) :
    Floe n (fun y => StableAttractors.pds w (f y) (g y)) z := by
  exact (prodMk (fixed (f := fun y => y) (by est)) hg).chain (right_pds w hf)

@[est 900]
theorem pd_family (i : ι)
    (hf : Floe (n+1) (fun p : G × E => f p.1 p.2) (z, @g noon z))
    (hg : Floe n g z) :
    Floe n (fun y => StableAttractors.pd i (f y) (g y)) z :=
  pds_family [i] hf hg

end

omit [NormedSpace ℝ G] in
private theorem sweep {s : Set G} (hs : IsCompact s) {p : ℋ (G → Prop)}
    (h : ∀ (y : ℋ G), ∀ z ∈ s, Cv y z → Ev (p y)) :
    Ev (∀ z ∈ s, p z) := by
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
  obtain ⟨z, hz, hc⟩ := exists_cv_mem hs hy
  exact h y z hz hc

omit [NormedSpace ℝ G] in
private theorem cv_int [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {s : Set G} (hs : IsCompact s)
    {f : ℋ (G → F)} {g : G → F}
    (hf : Ev (IntegrableOn f s μ)) (hg : IntegrableOn g s μ)
    (h : ∀ (y : ℋ G), ∀ z ∈ s, Cv y z → Cv (f y - g y) 0) :
    Cv (∫ y in s, f y ∂μ) (∫ y in s, g y ∂μ) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let d := ε / (μ.real s + 1)
  have hd : 0 < d := by unfold d; positivity
  have hb : Ev (∀ z ∈ s, ‖f z - g z‖ ≤ d) := sweep hs fun y z hz hy =>
    (h y z hz hy).norm.eventually (ge_mem_nhds (by simpa))
  change Ev (dist (∫ y in s, f y ∂μ) (∫ y in s, g y ∂μ) < ε)
  evt [hf, hb]
  rw [dist_eq_norm, ← integral_sub hf hg]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const hs.measure_lt_top hb) ?_
  unfold d
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (lt_add_one _) hε

/-- Compact-set integration. Use `IntJet`, then uniform convergence under
each integral, via the partial-derivative law on products. -/
@[est]
theorem integral [Fintype ι] [CompleteSpace F]
    [MeasurableSpace G] [BorelSpace G] [Axes G κ] [Fintype κ]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {s : Set G} (hs : IsCompact s) {f : ❄ (E → G → F)}
    (hf : ∀ z ∈ s, Floe n (fun p : E × G => f p.1 p.2) (x, z)) :
    Floe n (fun y => ∫ z in s, f y z ∂μ) x := by
  intro y hy
  refine .of_fin fun k hk => ?_
  have hj : IntJet k (μ.restrict s) (@f noon) x :=
    intJet_compact hs fun z hz => ((hf z hz).lower hk).reg
  have hj' : Ev (IntJet k (μ.restrict s) f y) := by
    have hu : Ev (∀ z ∈ s, CAt k (Function.uncurry f) (y, z)) :=
      sweep hs fun z w hw hz => (hf w hw _ (hy.prodMk_nhds hz)).uc k hk
    evt [hu]
    exact intJet_compact hs hu
  refine ⟨fun l hl => ?_, hj.reg, fun w hw => ?_⟩
  · evt [hj']
    exact hj'.reg.lower hl
  rw [hj.pds w hw]
  have hi : Ev (IntegrableOn (fun z => StableAttractors.pds w (fun y => f y z) y) s μ) :=
    hj'.mono fun h => h.int w hw
  refine Cv.congr_ev (cv_int hs hi (hj.int w hw) ?_) ?_
  · intro z z₀ hz₀ hz
    have sw : Floe n (fun p : G × E => (p.2, p.1)) (z₀, x) := by est
    have hd := (sw.chain (hf z₀ hz₀)).lower (m := 0+w.length) (by enat_omega)
    have hh := hd.right_pds w
    have a := (hh _ (hz.prodMk_nhds hy)).val
    have b := ((fixed hh.reg) _ (hz.prodMk_nhds tendsto_const_nhds)).val
    simpa only [sub_self] using! a.sub b
  · evt [hj']
    exact (hj'.pds w hw).symm

@[est]
theorem prop [Fintype ι] [FiniteDimensional ℝ F]
    {f : ❄ (E → ℝ → F →L[ℝ] F)} {s t : ❄ (E → ℝ)}
    (hf : ∀ z, Floe n (fun p : E × ℝ => f p.1 p.2) (x, z))
    (hs : Floe n s x) (ht : Floe n t x) :
    Floe n (fun y => Ode.prop (f y) (s y) (t y)) x := by
  let U : ❄ (E × ℝ × ℝ → F →L[ℝ] F) := fun p => Ode.prop (f p.1) p.2.1 p.2.2
  have hi : Floe n (fun y => y) x := by est
  refine (hi.prodMk (hs.prodMk ht)).chain (g := U) ?_
  intro y hy
  exact Ode.cvJet_prop hy.snd_nhds.fst_nhds hy.snd_nhds.snd_nhds
    (fun _ _ z _ hr => hf z _ (hy.fst_nhds.prodMk_nhds hr))

attribute [elab_without_expected_type] chain smooth

variable {H α : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [Axes F α] [Axes G κ]
  [Fintype α] [Fintype κ]

@[elab_without_expected_type]
theorem chain₂
    {g : ❄ (E → G)} {h : ❄ (F → G → H)}
    (hf : Floe n f x) (hg : Floe n g x)
    (hh : Floe n (fun p : F × G => h p.1 p.2) (@f noon x, @g noon x)) :
    Floe n (fun y => h (f y) (g y)) x :=
  (hf.prodMk hg).chain hh

end Floe

/-- Annotate binary calls for `est` to trigger uncurrying. -/
abbrev duo {A B C : Type} (h : A → B → C) (a : A) (b : B) := h a b

@[est] theorem Floe.duo {H α : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Axes F α] [Axes G κ] [Fintype α] [Fintype κ]
    {f : ❄ (E → F)} {g : ❄ (E → G)} {h : ❄ (F → G → H)}
    {n : ℕ∞} {x : E}
    (hf : Floe n f x) (hg : Floe n g x)
    (hh : Floe n (fun p : F × G => h p.1 p.2) (@f noon x, @g noon x)) :
    Floe n (fun y => duo h (f y) (g y)) x :=
  hf.chain₂ hg (h := h) hh

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
