module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stellar.Buttons
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Critical leaf insertion on a marked star

Subtracting the last seam makes width zero at the leaf, forcing vanishing.
The induced restriction is an isomorphism.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

namespace Stellar

open Fabric Function

section

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {J L : Set D} {a d : D}

private lemma critical_res (hi : J ⊆ L) (eq : L = insert a J)
    (reg : F.Reg L) (hv : ∀ i, (F.slot J (d-a)).Van i)
    (i : ℤ) :
    Bijective ((F.res hi d).H i) := by
  by_cases ha : a ∈ J
  · rw [Set.insert_eq_of_mem ha] at eq
    subst L
    have e : F.res hi d = (F.slot J d).id :=
      DC.Hom.ext (LinearMap.ext ((F.to_res hi d).map_self))
    rw [e]
    simpa using (bijective_id : Bijective (id : (F.slot J d).H i → _))
  subst L
  have s := (reg.monic ha).short d
  refine ⟨?_, fun w => (s.exact_H_δ _ _ rfl w).mp ((hv _).elim ..)⟩
  intro x y he
  obtain ⟨z,hz⟩ := (s.exact_H i (x-y)).mp (by rw [map_sub]; exact sub_eq_zero.mpr he)
  rw [(hv i).elim z 0, map_zero] at hz
  exact sub_eq_zero.mp hz.symm

end

variable {I : Batch} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {p : Panel K} {x y : ℕ} {s : Finset ℕ} {J : Set (HD I K)}
variable {W : HB I} {d : HD I K} {z : ℕ} {E : HS I K}
variable {R : Type} [Ring R] {F : Fabric R (HD I K)}

private lemma boundary_van (use : p.Use F) {T : Finset ℕ}
    (spin : Spindle (hRoad I K) T T J) (sk : Skirts T d)
    (hz : z ∉ T) (wz : (p.bed I).w d z = 0) (U : Finset ℕ) (hu : z ∉ U) (dis : Disjoint U T)
    (cold : ∀ i ∈ U, (p.bed I).w d i ≤ 0)
    (hot : ∀ i ∉ U, i ∉ T → 0 ≤ (p.bed I).w d i) : ∀ i, (F.slot J d).Van i := by
  intro i
  rcases lt_or_ge (U.card : ℤ) i with h|h
  · exact spin.upper use.boost use.loom.ok sk U Finset.subset_union_right hot _ h
  · have room (i) (hi : i ∈ insert z U) : (p.bed I).w d i ≤ -(p.bed I).rug i := by
      rw [show (p.bed I).rug i = 0 from rfl, neg_zero]
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact wz.le
      exact cold i hi
    apply spin.lower use.boost use.loom.ok sk (insert z U)
      (Finset.disjoint_insert_left.mpr ⟨hz,dis⟩) room i
    rw [Finset.card_insert_of_notMem hu]
    omega

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma mass_length (hw : Gauge W) (hl : Laid I.all E) (he : E.Familiar p.P) :
    Length W (turn E).mass := by
  refine ⟨?_, ?_, he.mass_right_nano.mono_right hw.one⟩
  · ultra [he.nonneg] with n h i
    apply Seam.mass_nonneg
    exact turn_nonneg.mpr (h i)
  · ultra [hl] with n h i j eq
    rw [h i j eq]

/-- A star just extended by one leaf, with that leaf at critical width. -/
structure EdgeCase (p : Panel K) (x y : ℕ) (s : Finset ℕ) (J : Set (HD I K))
    (z : ℕ) (E : HS I K) (W : HB I) (d : HD I K) : Prop where
  fan : Fanout p x y s J
  hx : x ≠ z
  hy : y ≠ z
  hz : z ∉ s
  laid : Laid I.all E
  familiar : E.Familiar p.P
  angle : Angle p x y W s d
  critical : (p.bed I).w d z = (turn E).mass

namespace EdgeCase

variable (e : EdgeCase p x y s J z E W d)
include e

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma extended : Fanout p x y (insert z s) (insert (seam x z E) J) :=
  e.fan.leaf e.hx e.hy e.hz e.laid e.familiar

section

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

private lemma fresh : z ∉ insert x s := by simp [e.hx.symm, e.hz]

private lemma skirts : Skirts (insert x s) (d - seam x z E) :=
  .sub (.unary e.angle.unary) (.of_seam _ (.inl (Finset.mem_insert_self ..)))

private lemma zero : (p.bed I).w (d - seam x z E) z = 0 := by
  rw [Bed.w_sub, Bed.shift_seam _ e.hx, Finsupp.add_apply,
    Finsupp.single_eq_of_ne e.hx.symm, Finsupp.single_eq_same, zero_add, e.critical]
  exact sub_self _

private lemma width {i} (hx : i ≠ x) (hz : i ≠ z) :
    (p.bed I).w (d - seam x z E) i = (p.bed I).w d i := by
  rw [Bed.w_sub, Bed.shift_seam _ e.hx, Finsupp.add_apply,
    Finsupp.single_eq_of_ne hx, Finsupp.single_eq_of_ne hz, zero_add, sub_zero]

private lemma hot {i} (hy : i ≠ y) (hs : i ∉ insert x s) :
    0 ≤ (p.bed I).w (d - seam x z E) i := by
  simp only [Finset.mem_insert, not_or] at hs
  by_cases hz : i = z
  · rw [hz,e.zero]
  rw [e.width hs.1 hz]
  exact e.angle.watch hs.1 hy hs.2

end

variable {a : HP I K}

lemma target (ok : p.OK) (hxy : x ≠ y) (ha : 0 ≤ a) (use : p.Use F) (i : ℤ) :
    Bijective ((F.res (Set.insert_subset_insert (Set.subset_insert (seam x z E) J) :
      insert (mark x a) J ⊆ _) d).H i) := by
  apply critical_res _ (Set.insert_comm ..) (use.loom.reg (e.extended.tree.forest_insert_mark _ ha))
  apply boundary_van use
    (e.fan.tree.mark_at (Finset.mem_insert_self ..) ha) e.skirts e.fresh e.zero {y}
  · simpa using e.hy.symm
  · simp [hxy.symm, e.fan.not_y]
  · intro j hj
    rw [Finset.mem_singleton] at hj
    rw [hj,e.width hxy.symm e.hy,e.angle.cool]
    apply neg_nonpos.mpr
    change 0 ≤ HB.const I (p.b y)
    ultra with n j
    exact (ok y).le
  · exact fun _ h => e.hot (by simpa using h)

lemma source (hxy : x ≠ y) (ha : 0 ≤ a) (use : p.Use F)
    {A : HS I K} (hA : 0 ≤ A) (hs : A.Short) (r : HP I K) (i : ℤ) :
    Bijective ((F.res (Set.insert_subset_insert (Set.insert_subset_insert
      (Set.subset_insert (seam x z E) J)) :
      insert (seam x y A) (insert (mark x a) J) ⊆ _)
      (d - mark x r + seam x y A)).H i) := by
  apply critical_res (F := F) (a := seam x z E)
  · rw [Set.insert_comm (mark x a), Set.insert_comm (seam x y A)]
  · apply use.loom.reg
    rw [Set.insert_comm]
    exact (e.extended.planted hxy hA hs).forest_insert_mark _ ha
  · rw [Set.insert_comm, show d - mark x r + seam x y A - seam x z E =
        d - seam x z E - mark x r + seam x y A by abel]
    have width {j} (hx : j ≠ x) (hy : j ≠ y) :
        (p.bed I).w (d - seam x z E - mark x r + seam x y A) j =
          (p.bed I).w (d - seam x z E) j := by
      rw [Bed.w_add, Bed.w_sub, Bed.shift_mark, Bed.shift_seam _ hxy,
        Finsupp.add_apply, Finsupp.single_eq_of_ne hx, Finsupp.single_eq_of_ne hx,
        Finsupp.single_eq_of_ne hy]
      simp
    refine boundary_van (z := z) use
      ((e.fan.planted hxy hA hs).mark_at (by simp) ha) ?_ ?_ ?_
      ∅ (by simp) (by simp) (by simp) ?_
    · exact .add (.sub (e.skirts.mono (Finset.subset_insert ..)) (.unary rfl))
        (.of_seam _ (.inr (Finset.mem_insert_self ..)))
    · exact Finset.mem_insert.not.mpr (not_or.mpr ⟨e.hy.symm,e.fresh⟩)
    · rw [width e.hx.symm e.hy.symm,e.zero]
    · intro j _ hj
      have ⟨hy,hj⟩ := not_or.mp (Finset.mem_insert.not.mp hj)
      have hx := (not_or.mp (Finset.mem_insert.not.mp hj)).1
      rw [width hx hy]
      exact e.hot hy hj

end EdgeCase

end Stellar

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
