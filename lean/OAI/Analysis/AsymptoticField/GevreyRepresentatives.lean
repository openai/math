module

public import OAI.Analysis.Calculus.JetBounds.CompositionDifference
public import OAI.Analysis.Calculus.JetBounds.Mollify
public import OAI.Analysis.AsymptoticField.DescendJet
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift

/-!
# Gevrey representatives from symbol bounds

A regular function on the whole space with uniform `JetBound` bounds and a support
condition has a genuinely Gevrey representative with arbitrarily small loss
in exponents. This includes literal support control provided one allows for
a jet-width collar around the nonzero points.

## Iteration

This will be done by correcting an existing smooth representative. Idea:
at a fixed mollification width (strictly below the width of the estimates),
each residual gains a power in every fixed-order jet norm. Accumulate
the Gevrey mollifications and use saturation.

* `Through`: jet estimates through arbitrary standard orders
* `GeoSeq`: jet estimates through all orders at once
* `Reach`: support is within a specified power of an allowed source
* `RegularOn.exists_gevRep`: the lifting theorem
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open Set Metric Filter
open Real (exp)

variable [Scale]
variable {E F : Type} [NormedAddCommGroup E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def GeoSeq [NormedSpace ℝ E] (s b : ℝ) (f : RepresentativeSequence (E → F)) : Prop :=
  Ev i, ∀ k, JetBoundOn k 2 (scalePower s i) (f i) univ (scalePower b i)

namespace Upgrade

variable {r s t a b : ℝ} {f g : RepresentativeSequence (E → F)}

private def Through [NormedSpace ℝ E] (r a : ℝ) (f : RepresentativeSequence (E → F)) : Prop :=
  ∀ k, Ev i, JetBoundOn k 2 (scalePower r i) (f i) univ (scalePower a i)

/-- Nonzero values at the output can only come from a nearby nonzero value
at the input. This relation is closed for saturation. -/
private def Reach (t : ℝ) (f g : RepresentativeSequence (E → F)) : Prop :=
  ∀ x : RepresentativeSequence E, (Ev i, g i (x i) ≠ 0) → ∃ y :
    RepresentativeSequence E, (Ev i, f i (y i) ≠ 0) ∧ x - y ≼ scalePower t

omit [NormedSpace ℝ F] in
private lemma combine {u : RepresentativeSequence (E → F)} (h : Reach t f g) (k : Reach t (f - g) u) :
    Reach t f (g + u) := by
  intro x hx
  rcases (holds_em (fun i => g i (x i) = 0)).symm with hg | hg
  · exact h x hg
  obtain ⟨y, hy, b⟩ := k x (by internal i; simpa [hg] using hx)
  rcases (holds_em (fun i => f i (y i) = 0)).symm with hf | hf
  · exact ⟨y, hf, b⟩
  obtain ⟨z, hz, c⟩ := h y (by internal i; simpa [hf] using hy)
  exact ⟨z, hz, by simpa using b.add c⟩

section Mollify

open _root_.MeasureTheory

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

private def sm (t : ℝ) (f : RepresentativeSequence (E → F)) : RepresentativeSequence (E → F) :=
  fun i => mollify (scalePower t i) (f i)

private theorem reach_sm : Reach t f (sm t f) := by
  intro x hx
  have h : Ev i, ∃ y, dist (x i) y ≤ scalePower t i ∧ f i y ≠ 0 := by
    internal i
    by_contra! hz
    refine hx (norm_le_zero_iff.mp (norm_mollify_le (scalePower_pos ..).le fun y hy => ?_))
    exact norm_le_zero_iff.mpr (hz y ((dist_comm ..).le.trans hy))
  obtain ⟨y, hy⟩ := holds_exists.mp h
  obtain ⟨hd, ne⟩ := holds_and.mp hy
  exact ⟨y, ne, Growth.of_le_scalePower (by simpa [dist_eq_norm] using hd)⟩

private theorem Through.smooth (hf : Through r a f) (hs : s < t) (hb : a < b) :
    GeoSeq s b (sm t f) := by
  filter_upwards [hf 0, holds_mul_scalePower_le hs 16384,
    holds_mul_scalePower_le hb (36 * 4 ^ Module.finrank ℝ E)] with i hi hr hA
  intro k
  exact ((jetOn_mollify_bounded (scalePower_pos t i)
    hi.contDiff.continuous.locallyIntegrable (fun y => (hi y trivial).norm_le)).shrink
    ((le_div_iff₀' (by norm_num)).mpr hr)).weaken hA

variable [CompleteSpace F]

private theorem Through.residual (hf : Through r a f) (hb : a - r + t < b) :
    Through r b (f - sm t f) := by
  intro k
  let C := ((k : ℝ) + 1) ^ max 1 (2 : ℝ)
  filter_upwards [hf (k + 1), holds_mul_scalePower_le hb C] with i hi hc
  intro x _
  have h' := hi.mono (Nat.le_succ _) le_rfl le_rfl
  have hm := (h'.subset (subset_univ _)).mollify_at (x := x) (scalePower_pos t i)
  have hx := h' x trivial
  refine ⟨hx.smooth.sub hm.smooth, ?_⟩
  change jetNorm _ _ _ (fun z => f i z - mollify (scalePower t i) (f i) z) x ≤ _
  rw [← djet_eq_sub hx.smooth hm.smooth, djet_comm]
  apply djet_mollify_le (scalePower_pos ..) (fun y _ => (h' y trivial).smooth) hx.smooth
  intro y hy
  rw [scalePower_add_apply, scalePower_sub, Pi.div_apply] at hc
  refine ((hi.subset (subset_univ _)).djet_mean (scalePower_pos ..)).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_assoc]
  refine le_trans ?_ hc
  gcongr
  · exact div_nonneg (scalePower_pos ..).le (scalePower_pos ..).le
  · exact hy

/-- Accumulate mollifications through n corrections; take d strictly below
r − t as the gain per residual. -/
private theorem steps (n : ℕ) {d} (hd : 0 < d) (dt : d < r - t)
    (hf : Through r a f) (hs : s < t) (hb : a < b) :
    ∃ g, GeoSeq s b g ∧ Reach t f g ∧
      (Ev i, ∀ x, ‖f i x - g i x‖ ≤ scalePower (a - d * n) i) := by
  induction n generalizing f a b with
  | zero =>
    exact ⟨0, holds_of_all (fun _ _ _ _ => JetBoundAt.zero.weaken (scalePower_pos ..).le),
      fun _ hx => False.elim (hx.exists.choose_spec rfl),
      (hf 0).mono (fun _ hi x => by simpa using (hi x trivial).norm_le)⟩
  | succ n ih =>
    obtain ⟨b', ha, hb⟩ := exists_between hb
    obtain ⟨g, hg, goes, he⟩ := ih (hf.residual (t := t) (b := a - d) (by linarith))
      ((sub_lt_self _ hd).trans ha)
    refine ⟨sm t f + g, ?_, combine reach_sm goes, ?_⟩
    · filter_upwards [hf.smooth hs ha, hg, holds_mul_scalePower_le hb 2] with i hi hj h
      rw [two_mul] at h
      exact fun k => ((hi k).add (hj k)).weaken h
    · rw [Nat.cast_succ, show a - d * (n + 1) = a - d - d * n by ring]
      simpa only [Pi.add_apply, Pi.sub_apply, sub_sub] using he

private theorem iterate (hf : Through r a f) (hs : s < t) (ht : t < r) (hb : a < b) :
    ∃ g, GeoSeq s b g ∧ Reach t f g ∧ ∀ x :
      RepresentativeSequence E, Rapid (fun i => f i (x i) - g i (x i)) := by
  obtain ⟨d, hd, dt⟩ := exists_between (sub_pos.mpr ht)
  have limit := saturation_antitone (h := fun n => steps n hd dt hf hs hb)
  obtain ⟨g, hg⟩ := limit (by unfold GeoSeq Reach; ns_closed) (by
    intro n m le _ h
    exact ⟨h.1, h.2.1, h.2.2.mono fun i hi x => (hi x).trans (scalePower_mono (by gcongr) i)⟩)
  refine ⟨g, (hg 0).1, (hg 0).2.1, fun x => rapid_iff_le_scalePower.mpr fun q => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((a - q) / d)
  have he : a - d * n ≤ q := by linarith [(div_lt_iff₀' hd).mp hn]
  exact (hg n).2.2.mono fun i hi => (hi _).trans (scalePower_mono he i)

end Mollify

variable [NormedSpace ℝ E]

private theorem finite_dim [CompleteSpace F] [FiniteDimensional ℝ E]
    (hf : Through r a f) (hs : s < t) (ht : t < r) (hb : a < b) :
    ∃ g, GeoSeq s b g ∧ Reach t f g ∧ ∀ x :
      RepresentativeSequence E, Rapid (fun i => f i (x i) - g i (x i)) := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    .ofFinrankEq (by simp)
  let A := L.toContinuousLinearMap
  let B := L.symm.toContinuousLinearMap
  obtain ⟨s', hs, hs'⟩ := exists_between hs
  obtain ⟨r', ht, hr⟩ := exists_between ht
  have bound : Through r' a (fun i y => f i (B y)) := by
    intro k
    filter_upwards [hf k, holds_mul_scalePower_le hr ‖B‖] with i hi hn y _
    exact (hi _ trivial).precomp B hn
  obtain ⟨g, hg, goes, e⟩ := iterate bound hs' ht hb
  refine ⟨fun i x => g i (A x), ?_, ?_, fun x => ?_⟩
  · filter_upwards [hg, holds_mul_scalePower_le hs ‖A‖] with i hi hn k y _
    exact (hi k _ trivial).precomp A hn
  · intro x hx
    obtain ⟨y, hy, c⟩ := goes (fun i => A (x i)) hx
    refine ⟨_, hy, ?_⟩
    rw [← one_mul (scalePower t)]
    apply (Growth.const B).mul_bound c
    exact holds_of_all fun i => by simpa [A, B] using B.le_opNorm (A (x i) - y i)
  · simpa [A, B] using e (fun i => A (x i))

end Upgrade

variable [NormedSpace ℝ E] {X Y : Type} [Model X (fun _ => E)] [Model Y (fun _ => F)]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X (fun _ => E)]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y (fun _ => F)]

theorem GeoSeq.descend {f : RepresentativeSequence (E → F)} {r a : ℝ} (h : GeoSeq r a f) :
    ∃ u : X → Y, SMRep f u ∧ ∀ x, JetBound {v | ‖v‖ ≤ exp r} u x (exp a) :=
  jetNorm_descend X Y (fun k => h.mono fun _ hi _ => hi k _ trivial)

/-- Gevrey representative with strict slack in both exponents.
We can also prescribe support inside a moderate region D if it covers
a tube (of jet width) around nonzero Colombeau values. -/
theorem RegularOn.exists_gevRep [FiniteDimensional ℝ E] [CompleteSpace F]
    {u : X → Y} {r s a b : ℝ} {D : ℕ → Set E}
    (hu : Regular u) (hj : ∀ x, JetBound {v | ‖v‖ ≤ exp r} u x (exp a))
    (hs : s < r) (hb : a < b)
    (tube : ∀ x, u x ≠ 0 → ∀ {z y}, Represents z y → ‖y - x‖ < exp r → Ev i, z i ∈ D i)
    (bounded : ∀ z : RepresentativeSequence E, (Ev i, z i ∈ D i) → PolyGrowth z) :
    ∃ g, SMRep g u ∧ Ev i, Function.support (g i) ⊆ D i ∧
      ∀ k, JetBoundOn k 2 (scalePower s i) (g i) univ (scalePower b i) := by
  obtain ⟨q, hs, hq⟩ := exists_between hs
  obtain ⟨t, hs, ht⟩ := exists_between hs
  obtain ⟨b', ha, hb⟩ := exists_between hb
  let K i := {x | closedBall x (scalePower q i) ⊆ D i}
  have lands (x) (ne : u x ≠ 0) : x ∈ shadow K := by
    obtain ⟨z, hz⟩ := exists_represents x
    refine ⟨z, holds_all.mpr (fun w => holds_imp.mpr fun hw => ?_), hz⟩
    have dif : w - z ≼ scalePower q := Growth.of_le_scalePower (by simpa [dist_eq_norm] using hw)
    have poly : PolyGrowth w := by simpa using dif.polyGrowth.add hz.poly
    obtain ⟨y, hy⟩ := (poly_iff_represents (X := X)).mp poly
    exact tube x ne hy (((hy.sub hz).norm_le_exp_iff.mpr dif).trans_lt (Real.exp_lt_exp.mpr hq))
  have collar {x y : RepresentativeSequence E} (mem : Ev i, y i ∈ K i)
    (c : x - y ≼ scalePower t) : Ev i, x i ∈ D i := by
    filter_upwards [mem, c.lt_scalePower ht] with i hi c
    exact hi ((dist_eq_norm ..).le.trans c.le)

  obtain ⟨f, hf, _, near⟩ := RegOn.exists_sMRepOn_support hu .univ K fun x _ => lands x
  have through : Upgrade.Through r b' f := by
    intro k
    have h : Ev i, JetBoundOn k 2 (scalePower r i) (f i) (tsupport (f i)) (scalePower b' i) := by
      refine holds_all.mpr fun x => holds_imp.mpr fun hx => ?_
      obtain ⟨y, hy, h⟩ := near.tsupport hx
      have poly := bounded x (collar hy (h t))
      exact (SMRepOn.cjet_iff_jetAt hf isOpen_univ trivial
        (represents_realiz poly) 2).mp (hj _) k b' ha
    exact h.mono fun _ hi => hi.global subset_rfl (scalePower_pos ..).le

  obtain ⟨g, geo, goes, e⟩ := Upgrade.finite_dim through hs (ht.trans hq) hb
  obtain ⟨v, hv, _⟩ := geo.descend (X := X) (Y := Y)
  refine ⟨g, hv.congr (fun x _ => ?_), holds_and.mpr ⟨?_, geo⟩⟩
  · have hx := represents_reprSeq x
    exact ((hf.repOn trivial hx).eq_iff (hv.repOn trivial hx)).mpr (e _)
  · refine holds_all.mpr fun x => holds_imp.mpr fun hx => ?_
    obtain ⟨y, hy, c⟩ := goes x hx
    obtain ⟨z, hz, rapid⟩ := near y hy
    exact collar hz (by simpa using c.add (rapid t))

end AsymptoticField

end

end OAI.Analysis
