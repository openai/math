module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Span
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Stock
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Two perks of a sufficiently slim drive

1. A freezing lemma for shaves and suffixes, as in
`../../CX/Arc/SkinnyGeo`; here we only need the plain single-edge case.
2. A stamp Ready opportunity.

Also another lemma contributing to freezing: an H¹ injection criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Visit.Own

open Filter Studio Scale Gait
open scoped Studio.Slices Studio.RowGrowth

open Function

section

variable {R : Type} [Ring R] {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {a b f : D}

/-- Paying a tiny fee:
if the cut f fits into a sectionless box b+f whose rebate b already has zero H¹,
then rising by this fee is injective on H¹ from *any* lower price a differing from b
along disjoint pins. The two cut slots are isomorphic by waiver. -/
theorem tiny_inj (disj : F.CRT (b - a) f)
    (wide : (F.slot ∅ b).Van 1) (small : Subsingleton (F.W (b + f))) :
    Injective ((F.up ∅ (le_add_of_nonneg_right (a := a) disj.right)).H 1) := by
  let p : F.Pierce ∅ {f} f := ⟨F.monic_empty disj.right, by simp⟩
  have vanish : (F.slot ∅ (b + f)).Van 0 := by
    have q := DC.Hom.quasi_of_bijective _ (F.rf_empty_bij (b + f))
    apply (q.van_iff 0).mp
    have := (F.Wcycles (b + f)).surjective.subsingleton
    exact (DC.mkH_surjective _ _).subsingleton
  have zero : (F.slot {f} (a + f)).Van 0 := by
    have v : (F.slot {f} (b + f)).Van 0 :=
      ((p.add b).delta_inj (show 0 + 1 = (1 : ℤ) from rfl) vanish).subsingleton
    have wab := disj.waive.bij_of (add_le_add_left (sub_nonneg.mp disj.left) f)
      (by apply le_of_eq; abel)
    exact ((DC.Hom.quasi_of_bijective _ wab).van_iff 0).mpr v
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨w, rfl⟩ := ((p.add a).exact_delta_up (show 0 + 1 = (1 : ℤ) from rfl) z).mp hz
  rw [Subsingleton.elim w 0, map_zero]

end

variable {tick : Unit} [Epoch tick] {K : Type} [Group K] [TopologicalSpace K]
  [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)} {p : Panel K}
  {M : HB I} {E : HS I K} {x y : ℕ}

open Fabric

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem bid (sl : Slim p.P E M) :
    Bid (p.bed I) false Set.univ x y (-E) 1 (-M) := by
  have h0 : 0 ≤ E.mass := by simpa using HS.mass_mono sl.nonneg
  obtain ⟨u, s, hu, hb, _⟩ := sl
  obtain ⟨a, b, al, ha, bb⟩ := s.rebate_right
  refine ⟨a, b, al.nonneg, al.flip.nonneg, fun _ _ => ⟨al.neg, al.neg.flip⟩, ?_, ?_⟩
  · simp [Panel.bed, polarity]
    apply le_trans _ (le_add_of_nonneg_right h0)
    obtain ⟨_, ha⟩ := (ha.trans hu).nat_bound
    row_growth [ha]
  · simp [Panel.bed, polarity]
    ultra [bb, hb] with n h₁ h₂ i
    linarith only [h₁ i, h₂ i]

/-- At any rectangular price with x width sufficiently negative (y width
controlled), inserting along the seam is injective in H¹. Indeed the price
reduced by the seam has two cold axes—and H¹ vanishes. -/
theorem see_inj [ForestTheorem] {a : HD I K}
    (u : p.Use F) (xy : x ≠ y) (sl : Slim p.P E M)
    (rect : a.2 = 0) (hx : (p.bed I).w a x ≤ -1) (hy : (p.bed I).w a y ≤ M) :
    Function.Injective (see {seam x y E} : Gait.Voice F J a →ₗ[R] _) := by
  have st : F.Stock (p.bed I) (hRoad I K) false Set.univ (fun _ => -M)
      x ∅ (seam x y (-E)) {y} ∅ 1 := Stock.free u.loom.ok xy (bid sl) (fun _ => le_rfl)
  have cold : (F.slot ∅ (a - seam x y E)).AtLeast 2 := by
    rw [sub_eq_add_neg, ← map_neg]
    refine st.lower u.loom.bounds a rect {x, y} (Set.subset_univ _) 2 (by simp [xy]) ?_ ?_ ?_
    · simpa [headroom, Panel.bed, polarity] using (neg_le_neg hx)
    · simp [headroom, Panel.bed, polarity, hy, xy]
    · simp
  have van := cold 1 (by decide)
  have s := (F.monic_empty (seam_nonneg (i := x) (j := y) sl.nonneg)).short a
  have inj : Function.Injective ((F.cut ∅ (seam x y E) a).H 1) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨w, rfl⟩ := (s.exact_H 1 z).mp hz
    rw [Subsingleton.elim w 0, map_zero]
  rw [show ({seam x y E} : Set (HD I K)) = insert (seam x y E) ∅ by simp]
  intro v w h
  funext j
  exact inj (congrFun h j)

/-- A readiness criterion via the finite stamps. From price s, one pays for
x depth a by y depth b (sufficiently deep). The move is affordable with target
price r if even post-fee this fits. -/
theorem ready [PaletteAPI K]
    (u : p.Use F) (xy : x ≠ y) (sl : Slim p.P E M)
    (S : Finset (Place ℚ)) (a b : HB I) (ha : 0 ≤ a) (ha' : a ≤ HB.natScale)
    (hb : HB.natScale ^ 8 ≤ b) (f r s : HD I K)
    (pay : s + ((mark y (HP.stamp S b) - mark x (HP.stamp S a)) + f) ≤ r) :
    Ready F {seam x y E} f r s := by
  have el : HEligible (seam x y E) (mark x (HP.stamp S a)) (mark y (HP.stamp S b)) := by
    obtain ⟨h, t, sm, _⟩ := sl
    rw [← seam_turn]
    apply PaletteAPI.spray S t.dab.turn xy.symm ha
    obtain ⟨_, sm⟩ := sm.nat_bound
    apply pico_via_mul
    intro N
    row_growth [sm, ha', hb]
  have a0 : 0 ≤ (HP.stamp S a : HP I K) := HP.stamp_nonneg _ ha
  have sh := sl.trial.short
  have m := u.monic (.mark_seam (z := x) xy a0 sl.nonneg sh)
  have g := u.guard (.seam_mark xy sl.nonneg a0 sh) el
  rw [Set.pair_comm] at g
  refine ⟨_, _, _, m.relay_ok g, rfl, ?_, pay⟩
  rw [sub_sub_cancel]
  rfl

end Visit.Own
end OAI.NumberTheory.Langlands.BlochKato.TP
