module

public import OAI.NumberTheory.Langlands.AG.Tangent.Block
public import OAI.NumberTheory.Langlands.AG.Tangent.Extract
public import OAI.NumberTheory.Langlands.AG.Tangent.Ring

/-!
# Proof of the coordinate rule
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tangent

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

private lemma poly_annihilator {R : Type*} [CommRing R] [Algebra ℝ R]
    {r m : ℕ} (hm : 0 < m) {x y b z : R} (h : poly r x b = 0)
    (ha : (m • b - m • y) * z = 0) : poly r x y * z = 0 := by
  have he : b * z = y * z := by
    rw [sub_mul, sub_eq_zero, smul_mul_assoc, smul_mul_assoc,
      ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at ha
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr hm.ne') ha
  have hp (i : ℕ) : (x+y)^i * z = (x+b)^i * z := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc, ih, mul_left_comm, pow_succ, mul_assoc]
      rw [add_mul x y, add_mul x b, he]
  have : poly r x y * z = poly r x b * z := by
    simp only [poly, Finset.sum_mul, mul_assoc, hp]
  rw [this,h,zero_mul]

theorem coordinateRule (k : Type) [CommRing k] : CoordinateRule k := by
  intro X G M r x y ι E j h m hm L hL s hs z hz
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hl : wt L ∈ M := by rw [hL]; exact M.toAddSubmonoid.nsmul_mem y.2 _
  apply Dzero.image L hl s (bundle_word h.rank.isBundle _)
  intro Y H N i hy p
  rw [map_mul, map_poly, Test.pull_ι, Test.pull_ι]
  rcases p with e|⟨hd,K,t,g,hK,ht,e⟩
  · exact Dzero.mul_left _ (hz i hy (by rw [e]; rfl))
  let E' (a) := (EQC.pull i.g).obj (E a)
  have he : FiberPure (E := E') (l := List.replicate (m+1) j) (t ≫ g) := by
    exact (congrArg (fun a => FiberPure (E := E') (l := List.replicate (m+1) j) a) e).mp
      (hs.pull i.g)
  rw [e] at hd
  obtain ⟨B,q,hq,hcls⟩ := extract (E := E') K t hy (h.pull i).rank.isBundle ht
    (FiberPure.often_factor _ _ _ _ he hd)
  have hk : wt K = (m+1 : ℕ) • wt B := by rw [wt, hcls, map_nsmul]
  have hb : wt B ∈ N := by
    rw [hk, ← Nat.cast_smul_eq_nsmul ℝ] at hK
    exact (N.smul_mem_iff (Nat.cast_ne_zero.mpr hm.ne')).mp hK
  have hq' := cls_eq_zero.mpr (h.quot i B hb q hq)
  rw [map_poly, cls_charLine] at hq'
  rw [← cls_eq_zero, map_mul, map_poly]
  refine poly_annihilator hm hq' ?_
  have hy' : wt (L.pull i.g) = m.succ • (i.lin y).val := by
    have : RealCoeff.map (EPic.pull i.g) (wt L) = wt (L.pull i.g) :=
      RealCoeff.map_of _ _
    rw [← this,hL,map_nsmul]; rfl
  have yy : m.succ • cls N (SymmetricAlgebra.ι ℝ N (i.lin y)) =
      line (L.pull i.g) (i.measured hl) := by
    change _ • incl N (i.lin y) = _
    rw [← map_nsmul]
    exact congrArg (incl N) (Subtype.ext hy'.symm)
  have bb : m.succ • line B hb = line K hK := by
    rw [line, ← map_nsmul]
    exact congrArg (incl N) (Subtype.ext hk.symm)
  rw [yy,bb]
  apply eliminate K (L.pull i.g) _ _ g
  intro Z I O j hh hg
  rw [Test.change_cls, ← i.pull_comp, cls_eq_zero]
  apply hz _ hh
  suffices (EQC.pull j.g).map ((EQC.pull i.g).map s) = 0 from congrArg EQC.Hom.hom this
  rw [e, Functor.map_comp, hg, Limits.comp_zero]

end OAI.NumberTheory.Langlands.AG.Tangent
