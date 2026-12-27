module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACRiemannRoch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Imposing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DoubleSlot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotCone
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Contact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart

/-! Slots, inertia, allowances. For imposing seams see `Imposing`. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
  [SharedCat.TensorExact C] [SharedCat.Length C]
  [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]

open P2.Synthetic


variable {W : P2.Wire C} (S : Systems W) {n : ℕ}

attribute [local instance] Abelian.hasFiniteBiproducts

open _root_.CochainComplex CochainComplex

section DoubleSlot

open SharedCat

private def doubleCone {a b c d : Internal n} (ab : a ≤ b) (cd : c ≤ d)
    (ac : a ≤ c) (bd : b ≤ d) :=
  mappingCone (mappingCone.map
    ((S n).R.map (homOfLE ab))
    ((S n).R.map (homOfLE cd))
    ((S n).R.map (homOfLE ac))
    ((S n).R.map (homOfLE bd))
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl))

omit [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C] in
private lemma slotIsoAux [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
    {W : P2.Wire C} (S : Systems W) {n : ℕ} (p q : Cut (Internal n)) {a b c d}
    (ha : a = d - p.val - q.val) (hb : b = d - p.val) (hc : c = d - q.val)
    (ab : a ≤ b) (cd : c ≤ d) (ac : a ≤ c) (bd : b ≤ d) :
    Nonempty ((P2.KSlot (S n).R [p,q]).obj d ≅ doubleCone S ab cd ac bd) := by
  subst a b c
  exact ⟨Slot.consAt p [q] _ _ ≪≫ mappingCone.iso _ _
    (Slot.oneAt q _ _) (Slot.oneAt q _ _) (Slot.map_oneAt q _ _)⟩


private lemma slotIso (D : Divisor n) {P Q : Divisor n} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (p q : Cut (Internal n)) (ep : twist P = p.val) (eq : twist Q = q.val) :
    Nonempty ((P2.KSlot (S n).R [p,q]).obj (twist D) ≅ doubleSlot (cohomology S) D hp hq) :=
  slotIsoAux S p q (by rw [twist_sub,twist_sub,ep,eq]) (by rw [twist_sub,ep]) (by rw [twist_sub,eq])
    (twist_mono (sub_le_self (D-P) hq))
    (twist_mono (sub_le_self D hq))
    (twist_mono (sub_le_sub (sub_le_self D hp) le_rfl))
    (twist_mono (sub_le_self D hp))

end DoubleSlot

open Local

private lemma twist_condition (P : Prescription) :
    twist (condition P) = ((prescribe P).cut orient).val := by
  apply pair_ext
  · intro i
    fin_cases i <;> simp [condition,pair,P2.Prescription.cut,twist_pole,prescribe,pins]
  · rw [condition,twist_pair_seam]
    exact (P2.Prescription.seam_cut (prescribe P) orient).symm

theorem categorifies : Categorifies (cohomology S) := by
  intro P Q hd D
  obtain ⟨e⟩ := slotIso S D (condition_nonneg P) (condition_nonneg Q)
    _ _ (twist_condition P) (twist_condition Q)
  obtain ⟨_,F,a,b,_⟩ := hd.guard
  obtain ⟨F,rfl⟩ := level.symm.surjective F
  obtain ⟨diff,v,X,⟨x⟩,hx⟩ := (S 2).intersection orient a.isLevel b.isLevel hd.disjoint (twist D)
  refine ⟨fun k h => (v k h).of_iso (HomologicalComplex.homologyMapIso e _).symm,
    X, ⟨x ≪≫ HomologicalComplex.homologyMapIso e _⟩, hx.trans ?_, fun L a' b' => ?_⟩
  · simp_rw [← diff, chi_eq, twist_sub, twist_condition]
    rfl
  obtain ⟨L,rfl⟩ := level.symm.surjective L
  refine tsum_contact a' b' hd ?_
  change HasSum _ (SharedCat.len X)
  rw [hx,(P2.Prescription.total a.isLevel b.isLevel hd.disjoint).tsum_eq]
  exact P2.Prescription.total a'.isLevel b'.isLevel hd.disjoint

lemma seams_apart (p q : Seam) :
    P2.apart (seams p) (seams q) ↔ ∀ z, p.val z * q.val z = 0 := by
  rw [clock.surjective.forall]
  simp_rw [mul_eq_zero]
  rfl

lemma allowance_iff (s : Seam) (a b : ℝ) :
    Allowance weights s a b ↔ P2.Allowance (seams s) a b := by
  constructor
  · rintro ⟨p,q,h,apart,ha,hb⟩
    refine ⟨⟨_,_⟩,⟨fun i => (seams_nonneg _).mpr (h i).1,
      fun i => (seams_nonneg _).mpr (h i).2.1,
      fun i => P2.Seam.energy_eq_zero.mp (h i).2.2.1,
      fun i => P2.Seam.energy_eq_zero.mp (h i).2.2.2,
      (seams_apart ..).mpr apart⟩, ha, (P2.Seam.mass_rev _).trans hb⟩
  · rintro ⟨⟨p,q⟩,h,ha,hb⟩
    obtain ⟨p,rfl⟩ := Function.Surjective.comp_left seams_surjective p
    obtain ⟨q,rfl⟩ := Function.Surjective.comp_left seams_surjective q
    exact ⟨p,q, fun i => ⟨(seams_nonneg _).mp (h.plus_nonneg i),
      (seams_nonneg _).mp (h.minus_nonneg i),
      P2.Seam.energy_eq_zero.mpr (h.plus_packet i),
      P2.Seam.energy_eq_zero.mpr (h.minus_packet i)⟩,
      (seams_apart ..).mp h.apart_parts, ha, (P2.Seam.mass_rev _).symm.trans hb⟩

lemma decayNorm_eq (s) (k) : (seams s).decayNorm (1/4) k = decayNorm s k := rfl

theorem thresholds : HasThresholds weights := by
  refine ⟨fun s h => (allowance_iff ..).mpr (.of_null (P2.Seam.energy_eq_zero.mp h)), ?_⟩
  intro F
  obtain ⟨k,M,hM,h⟩ := P2.Seam.exists_allowance_le (level F)
  refine ⟨k,M,hM,fun s _ hp => ?_⟩
  obtain ⟨a,b,u,ha,hb⟩ := h _ hp.atLevel
  rw [← decayNorm_eq]
  exact ⟨a,b,(allowance_iff ..).mpr u,max_le ha hb⟩

theorem refinements : Refinements weights (cohomology S) where
  impose := imposing S
  mono {n} _ _ h := (S n).stat.frame.mono_H0 (homOfLE (twist_mono h))
  crt {n} D i A B a b apart := by
    obtain ⟨e⟩ := slotIso S D (unary_nonneg i a) (unary_nonneg i b)
      (P2.unaryCut i ⟨_,(poles_nonneg _).mpr a⟩)
      (P2.unaryCut i ⟨_,(poles_nonneg _).mpr b⟩)
      (twist_unary ..) (twist_unary ..)
    intro k
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    refine IsZero.of_iso ?_ (HomologicalComplex.homologyMapIso e k).symm
    rw [← HomologicalComplex.exactAt_iff_isZero_homology]
    exact (S n).stat.frame.cr _ ((poles_apart ..).mpr apart) _ _
  inertia {n} D U a diag ok k := by
    have bill : (twist D).seam.Bill ↑U a := by
      refine ⟨?_,fun _ _ => Set.toFinite _⟩
      intro i hi j hj
      rcases lt_trichotomy i j with h | rfl | h
      · rw [twist_lt D h]
        exact (allowance_iff ..).mp (ok _ hi _ hj h)
      · simp [diag]
      · rw [← P2.SeamTuple.symm, twist_lt D h]
        exact ((allowance_iff ..).mp (ok _ hj _ hi h)).rev
    constructor <;> intro h hk <;> apply zero_cohomology S
    · have b : (-twist D).BigOn ↑U 0 := by
        refine P2.Twist.bigOn_iff.mpr ⟨_,bill.neg,fun i hi => ?_⟩
        simpa [P2.SeamTuple.due_finset,twist_width] using neg_le_neg (h i hi)
      have := (S n).stat.frame.lower b
      rw [Set.ncard_coe_finset] at this
      exact isZero_of_isGE _ _ _ hk
    · have b : (twist D).BigOn ↑U 0 := by
        refine P2.Twist.bigOn_iff.mpr ⟨_,bill,fun i hi => ?_⟩
        simpa [P2.SeamTuple.due_finset,twist_width] using h i hi
      have := (S n).stat.frame.upper b
      rw [Set.ncard_coe_finset, Nat.card_fin] at this
      exact isZero_of_isLE _ _ _ hk

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
