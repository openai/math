module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len
public import Mathlib.Topology.Instances.ENNReal.Lemmas


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open AddMonoidAlgebra

attribute [-simp] End.one_def End.mul_def

namespace BSD.P3.Invisible

open SharedCat

variable {d j h : ℕ} {R k : Type*} [Ring R] [CommRing k]

def Desk.Scalar (D : Desk R d) (e : k →+* R) : Prop :=
  ∀ t i, ∀ x ∈ (D.col i).lane, Commute (e t) x

structure Fits (D : Desk R d) (f : LPBase k d →+* R) : Prop where
  scalar : D.Scalar (baseScalar f)
  val_X (i) : f (single (Pi.single i 1) 1) = (D.col i).u.val

namespace Desk

lemma fits (D : Desk R d) : Fits D D.eval where
  scalar := by
    intro t i x _
    rw [Subsingleton.elim (baseScalar _) (Int.castRingHom _)]
    exact Int.cast_commute t _
  val_X := D.eval_X

namespace Scalar

variable {D : Desk R d} {e : k →+* R} (he : D.Scalar e)

include he in
lemma commute (t) (p) : Commute (e t) (D.eval p) := by
  induction p using LP.induction with
  | int n => simp
  | x i => simpa using he t i _ (D.col i).pos
  | inv i => simpa using he t i _ (D.col i).neg
  | add _ _ hp hq => simpa using hp.add_right hq
  | mul _ _ hp hq => simpa using hp.mul_right hq

include he

def mix (he : D.Scalar e) : LPBase k d →+* R :=
  liftNCRingHom e (D.eval.toMonoidHom.comp (of _ _)) (fun t _ => he.commute t _)

lemma single (m) (a : k) :
    he.mix (single m a) = e a * D.eval (single m 1) :=
  liftNCRingHom_single _ _ _ _ _

lemma base : baseScalar he.mix = e := by
  ext t
  change he.mix (AddMonoidAlgebra.single 0 t) = _
  rw [he.single, ← one_def, map_one, mul_one]

lemma fit : Fits D he.mix where
  scalar := by rw [he.base]; exact he
  val_X i := by rw [he.single, map_one, one_mul, ← LP.val_X, D.eval_X]

end Scalar
end Desk

namespace Fits

section
variable {D : Desk R d} {f : LPBase k d →+* R} (hf : Fits D f)
  {p : LPBase k d} (prim : Prim p) (hp : Narrow h p)

include hf

theorem follows : Follows D j f := by
  intro i a b hs hk
  rw [hf.val_X, tile_step _ i a b hs hk]

include prim hp

/-- Extract the z coordinate among the interior columns. -/
theorem decoder (z : Core d j h) :
    ∃ t : R, ∀ b : Core d j h,
      t * (f p * tile D b.val b.val) =
      if b = z then tile D b.val b.val else 0 := by
  obtain ⟨c,eq⟩ := decode hp prim (fun b => if b = z then 1 else 0)
  refine ⟨∑ a, baseScalar f (c a) * tile D z.val a, fun b => ?_⟩
  let v (a : Board d j) := p.coeff (spot a - spot b.val)
  have read (a) : tile D z.val a * (f p * tile D b.val b.val) =
      baseScalar f (v a) * tile D z.val b.val := by
    have sw (u) := (tile_commute D (hf.scalar u) z.val a).symm
    rw [hf.follows.column hp b.property, Finset.mul_sum]
    simp [fun u => (sw u).left_comm, tile_mul, mul_ite, v]
  rw [Finset.sum_mul]
  simp_rw [mul_assoc, read, ← mul_assoc, ← map_mul]
  rw [← Finset.sum_mul, ← map_sum, eq]
  split
  · subst z; simp
  · simp

end

variable {C : Type*} [Category* C] [Abelian C] {X : C}
  {D : Desk (End X) d} {f : LPBase k d →+* End X}
  (hf : Fits D f) {p : LPBase k d} (prim : Prim p)

include hf prim

open OAI.NumberTheory.BirchSwinnertonDyer

/-- Kernel elements are determined by boundary coordinates. -/
theorem interior (hp : Narrow h p) {Y : C} (x : Y ⟶ X) (hx : x ≫ (f p).coeHom = 0)
    (hr : ∀ b : Board d j, ¬ Deep h b → x ≫ (tile D b b).coeHom = 0) : x = 0 := by
  have dec : x = ∑ b : Board d j, x ≫ (tile D b b).coeHom := by
    simp [← Preadditive.comp_sum, ← End.coeHom_sum, tile_sum]
  refine dec.trans (Finset.sum_eq_zero (fun z _ => ?_))
  by_cases hz : Deep h z
  · obtain ⟨t,ht⟩ := hf.decoder prim hp (j := j) ⟨z,hz⟩
    have k : x ≫ (f p).coeHom ≫ t.coeHom = 0 := by
      rw [← Category.assoc, hx, zero_comp]
    rw [dec, Preadditive.sum_comp, Finset.sum_eq_single_of_mem z (Finset.mem_univ _)] at k
    · simpa [Category.assoc, ← End.coeHom_mul, mul_assoc,
        show t * (f p * tile D z z) = _ from (ht ⟨z,hz⟩).trans (_root_.ite_eq_left rfl)] using k
    · intro b _ ne
      by_cases hb : Deep h b
      · have e : t * (f p * tile D b b) = 0 :=
          (ht ⟨b,hb⟩).trans (_root_.ite_eq_right (ne ∘ congrArg Subtype.val))
        simp [Category.assoc, ← End.coeHom_mul, mul_assoc, e]
      · rw [hr _ hb, zero_comp]
  · exact hr _ hz

theorem bound {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    (hp : Narrow h p) (L : Len C M) (j : ℕ) :
    ((2 ^ j) ^ d : ℕ) • L (kernel (f p).coeHom) ≤ Fintype.card (Rim d j h) • L X := by
  -- Pack boundary coordinates of as many kernel inputs as matrix columns.
  let K (_ : Board d j) := kernel (f p).coeHom
  let col (i) := ∑ s, biproduct.π K s ≫ kernel.ι (f p).coeHom ≫ (tile D s i).coeHom
  let t : ⨁ K ⟶ ⨁ (fun _ : Rim d j h => X) := biproduct.lift (fun b => col b.val)
  suffices Mono t by simpa [L.len_biproduct, K, card_box] using L.len_le_of_mono t
  refine Preadditive.mono_of_cancel_zero _ (fun {Y} g hg => biproduct.hom_ext _ _ fun s => ?_)
  rw [zero_comp, ← cancel_mono (kernel.ι (f p).coeHom), zero_comp]
  refine hf.interior prim hp (j := j) _ (by simp) (fun i hi => ?_)
  have hz : g ≫ col i = 0 := by
    simpa [t] using congrArg (· ≫ biproduct.π _ ⟨i,hi⟩) hg
  have read : col i ≫ (tile D i s).coeHom =
      biproduct.π K s ≫ kernel.ι (f p).coeHom ≫ (tile D i i).coeHom := by
    simp only [col, Preadditive.sum_comp, Category.assoc, ← End.coeHom_mul, tile_mul]
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _), _root_.ite_eq_left rfl]
    intro r _ h
    simp [Ne.symm h]
  rw [Category.assoc, Category.assoc, ← read, ← Category.assoc, hz, zero_comp]

open scoped ENNReal

/-- Vanishing in finite length. -/
theorem nullity (L : Len C ℝ≥0∞) (hX : L X ≠ ⊤) :
    L (kernel (f p).coeHom) = 0 := by
  obtain ⟨h,hp⟩ := exists_narrow p
  have e : ⊤ * L (kernel (f p).coeHom) ≤ (d * (2*h) : ℕ) • L X := by
    refine le_of_tendsto' (ENNReal.Tendsto.mul_const ENNReal.tendsto_nat_nhds_top
      (.inl (by simp))) fun j => ?_
    rw [← nsmul_eq_mul]
    refine (nsmul_le_nsmul_left zero_le Nat.lt_two_pow_self.le).trans ?_
    apply (ENNReal.mul_le_mul_iff_right
      (a := ((2 ^ j)^d : ℕ)) (by positivity) (by simp)).mp
    rw [← nsmul_eq_mul, ← nsmul_eq_mul,
        smul_comm ((2 ^ j)^d : ℕ), smul_comm ((2 ^ j)^d : ℕ)]
    refine (nsmul_le_nsmul_right (hf.bound prim hp L j) _).trans ?_
    rw [← mul_smul, ← mul_smul, Nat.mul_comm (2 ^ j)]
    exact nsmul_le_nsmul_left zero_le (card_rim ..)
  by_contra ne
  rw [ENNReal.top_mul ne, nsmul_eq_mul] at e
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hX (top_unique e)

theorem nullity_real (L : Len C ℝ) : L (kernel (f p).coeHom) = 0 := by
  let L' := L.map ENNReal.ofReal (by simp) (fun _ => zero_le)
    (fun _ _ => ENNReal.ofReal_add (L.len_nonneg _) (L.len_nonneg _))
  exact (ENNReal.ofReal_eq_zero.mp (hf.nullity prim L' ENNReal.ofReal_ne_top)).antisymm
    (L.len_nonneg _)

theorem iso (L : Len C ℝ≥0∞) (hL : L.Faithful) (hX : L X ≠ ⊤) :
    IsIso (f p).coeHom := by
  have : Mono (f p).coeHom := Abelian.mono_of_kernel_ι_eq_zero _
    ((hL (hf.nullity prim L hX)).eq_of_src ..)
  exact L.isIso_of_mono_of_len_le hL _ le_rfl (fun _ _ => (ENNReal.add_le_add_iff_left hX).mp)

end Fits

lemma field_prim {K : Type*} [Field K] {p : LPBase K d} (hp : p ≠ 0) : Prim p := by
  intro M hM z
  apply hp
  ext m
  have := congrArg (fun q => q.coeff m) z
  simpa using this

end BSD.P3.Invisible

end OAI.NumberTheory.BirchSwinnertonDyer
