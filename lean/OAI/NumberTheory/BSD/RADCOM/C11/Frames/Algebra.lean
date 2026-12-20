module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis
public import OAI.NumberTheory.BSD.RADCOM.C12.FrameSet
import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Positive
import OAI.NumberTheory.BSD.RADCOM.HMat.Real
import OAI.NumberTheory.BSD.RADCOM.HMat.LDL
import OAI.NumberTheory.BSD.RADCOM.HMat.Diag

/-!
# Quaternionic compression with two full blocks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Frames

open C12 QMat Energy
open scoped Quaternion

variable {a : ℕ} {I J K : Type}

def block [Finite I] (X : QMat K J) (f : I → J) : QMat K I :=
  X * (select f).adj

theorem block_sq [Finite I] (X : QMat K J) (f : I → J) :
    (block X f).sq = X.sq.select f := by
  rw [block, sq_mul, HMat.pull_adj]
  rfl

variable [Finite J]

/-- Gram conditions. -/
structure Thin (a : ℕ) (H : HMat J) : Prop where
  nonneg : 0 ≤ H
  rank (z : J → ℍ) : (H.pull (diag z)).rePart.mat.rank ≤ 4*a

theorem injective_vec_iff (X : QMat K J) :
    Function.Injective X.vec ↔ X.sq.rePart.PosDef := by
  let := Fintype.ofFinite J
  rw [injective_iff_map_eq_zero, ← HMat.toHMat_real, SymMat.toHMat_posDef]
  simp only [SymMat.PD, HMat.ev_real_self, sq_quad, ← vec_def,
    sq_pos_iff, norm_ne_zero_iff]
  exact forall_congr' fun _ => not_imp_not.symm

section Range


private theorem range_le (X : QMat K J) :
    Module.finrank ℝ X.vec.range ≤ X.sq.rePart.mat.rank := by
  let := Fintype.ofFinite J
  let e := (Module.finBasis ℝ X.vec.range).equivFun.symm
  obtain ⟨g,hg⟩ := X.vec.rangeRestrict.exists_rightInverse_of_surjective X.vec.range_rangeRestrict
  let M := LinearMap.toMatrix' (g.comp e.toLinearMap)
  have he x : (X * ofReal M).vec x = (e x).val := by
    rw [mul_ofReal_vec, ← Matrix.toLin'_apply]
    dsimp only [M]
    rw [Matrix.toLin'_toMatrix']
    exact congrArg Subtype.val (LinearMap.congr_fun hg (e x))
  have hp : Function.Injective (X * ofReal M).vec := fun x y h =>
    e.injective (Subtype.ext (by simpa only [← he]))
  rw [injective_vec_iff, sq_mul, ← HMat.toHMat_real, HMat.real_pull, SymMat.toHMat_pull,
    HMat.toHMat_real, HMat.posDef_iff_nonneg_and_isFullCol] at hp
  simpa only [hp.2.rank_eq, Nat.card_fin] using X.sq.rePart.rank_pull_le (ofReal M)

variable [Finite I]

private theorem range_block {X : QMat K J} (h : Thin a X.sq)
    (hc : Nat.card I = 4*a)
    {f : I → J} (hf : (X.sq.select f).rePart.PosDef)
    {z : J → ℍ} (hz : ∀ i, z (f i) = 1) :
    (block X f).vec.range = (X * diag z).vec.range ∧
    Module.finrank ℝ (X * diag z).vec.range = 4*a := by
  let := Fintype.ofFinite I
  rw [← block_sq, ← injective_vec_iff] at hf
  have hfin : Module.finrank ℝ (block X f).vec.range = 4*a := by
    rw [LinearMap.finrank_range_of_inj hf, ← hc]; simp
  have he : (block X f).vec.range = _ := Submodule.eq_of_le_of_finrank_le (by
    rintro _ ⟨x,rfl⟩
    have : block X f = block (X * diag z) f := by
      ext i j : 1; simp [block, mul_diag_apply, hz]
    obtain ⟨M,hM⟩ := (exists_ofReal_iff _).mpr (entriesIn_select qReal f).adj
    rw [this, block, ← hM, mul_ofReal_vec]
    exact ⟨_,rfl⟩) ((range_le (X * diag z)).trans (by rw [sq_mul, hfin]; exact h.rank z))
  exact ⟨he, he ▸ hfin⟩


private theorem dimension {X : QMat K J} (h : Thin a X.sq)
    (hc : Nat.card I = 4*a)
    {f g : I → J} (hfg : ∀ i j, f i ≠ g j)
    (hf : (X.sq.select f).rePart.PosDef) (hg : (X.sq.select g).rePart.PosDef) :
    X.rank = a := by
  classical
  have ho : X * diag (fun _ : J => 1) = X := by
    ext i j : 1; rw [mul_diag_apply]; simp
  obtain ⟨he₁,hd⟩ := range_block h hc hf (z := fun _ => 1) (fun _ => rfl)
  obtain ⟨he₂,-⟩ := range_block h hc hg (z := fun _ => 1) (fun _ => rfl)
  rw [ho] at he₁ he₂ hd
  have hs : X.vec.range = X.colSpace := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [vec_def]
      exact mem_colSpace.mpr ⟨_,rfl⟩
    · intro x hx
      obtain ⟨y,rfl⟩ := mem_colSpace.mp hx
      let z₁ j := if j ∈ Set.range f then 1 else y j ()
      let z₂ j := if j ∈ Set.range f then y j () else 1
      have hz₁ i : z₁ (f i) = 1 := ite_eq_left (Set.mem_range_self _)
      have hz₂ j : z₂ (g j) = 1 := ite_eq_right (by rintro ⟨i,hi⟩; exact hfg i j hi)
      let o := realCol (1 : J → ℝ)
      have hy : y = diag z₁ * o + diag z₂ * o - o := by
        dsimp only [o]
        ext j ⟨⟩ : 1
        simp [diag_mul_apply, z₁, z₂]
        split <;> abel
      dsimp only [o] at hy
      rw [hy, QMat.mul_sub, QMat.mul_add, ← QMat.mul_assoc, ← QMat.mul_assoc,
        ← vec_def, ← vec_def, ← vec_def]
      refine sub_mem (add_mem ?_ ?_) ⟨_,rfl⟩
      · rw [← he₁, (range_block h hc hf hz₁).1]
        exact ⟨_,rfl⟩
      · rw [← he₂, (range_block h hc hg hz₂).1]
        exact ⟨_,rfl⟩
  rw [hs, finrank_colSpace] at hd
  omega

end Range

theorem Thin.compress [Finite I] {H : HMat J} (h : Thin a H)
    (hc : Nat.card I = 4*a)
    {f g : I → J} (hfg : ∀ i j, f i ≠ g j)
    (hf : (H.select f).rePart.PosDef) (hg : (H.select g).rePart.PosDef) :
    ∃ X : QMat (Fin a) J, X.sq = H := by
  have hd : H.mat.rank = Nat.card (Fin a) := by
    obtain ⟨X,rfl⟩ := HMat.exists_sq h.nonneg
    simpa using dimension h hc hfg hf hg
  obtain ⟨t,-,ht⟩ := exists_select_row_basis hd
  let Y := select t * H.mat
  obtain ⟨Z,hZ⟩ := HMat.exists_sq (HMat.pull_nonneg h.nonneg Y.pinv)
  exact ⟨Z * Y, by rw [sq_mul, hZ, HMat.pull_pinv_pull ht]⟩


variable [Finite I]

theorem bijective_vec {Y : QMat (Fin a) I} (hc : Nat.card I = 4*a)
    (h : Y.sq.rePart.PosDef) : Function.Bijective Y.vec := by
  let := Fintype.ofFinite I
  rw [← injective_vec_iff] at h
  refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
  rw [QMat.finrank]
  simpa using hc

section Relative

variable {S : FrameSet a I}

private theorem frame_isFullRow (Y : S.Val) : Y.val.IsFullRow := by
  rw [← colSpace_eq_top]
  apply top_unique
  intro x _
  obtain ⟨t, rfl⟩ := (S.bijective Y.property).2 x
  exact mem_colSpace.mpr ⟨_,(vec_def ..).symm⟩

theorem exists_unitary {Y : S.Val} {X : QMat (Fin a) I} (he : X.sq = Y.val.sq) :
    ∃ R : Rot a, X = R.val * Y.val := by
  have hY := frame_isFullRow Y
  have hl : X.RowLE Y.val := by
    rw [rowLE_iff_kernel]
    intro v hv
    simpa [hv] using congrArg (fun H => H.quad v) he
  let R := X * Y.val.pinv
  have e : X = R * Y.val := hl.factor.symm
  have ho : R.adj * R = 1 := by
    apply hY.mul_eq_iff.mp
    apply hY.adj.mul_eq_iff.mp
    rw [QMat.one_mul, QMat.mul_assoc R.adj, ← QMat.mul_assoc, ← adj_mul, ← e]
    exact congrArg HMat.mat he
  have hf : R.IsFullRow := by
    rw [← rank_eq_card_row_iff, ← rank_adj_mul_self, ho, rank_one]
  have ho' : R * R.adj = 1 := hf.mul_eq_iff.mp (by rw [QMat.mul_assoc, ho]; simp)
  exact ⟨⟨R,ho,ho'⟩,e⟩

def link (Y Z : S.Val) (R : Rot a) : QMat I I :=
  Y.val.adj * R.val * Z.val

theorem link_injective (Y Z : S.Val) : Function.Injective (link Y Z) :=
  fun _ _ h => Subtype.ext ((frame_isFullRow Y).adj.mul_eq_iff.mp
    ((frame_isFullRow Z).mul_eq_iff.mp h))

def span (H : HMat (I ⊕ I)) : QMat I I :=
  select (Sum.inl : I → I ⊕ I) * H.mat * (select (Sum.inr : I → I ⊕ I)).adj

omit [Finite J] in
theorem link_eq_span {Y Z : S.Val} {U V : Rot a} {f g : I → J}
    {X : QMat (Fin a) J}
    (h₁ : block X f = U.val * Y.val) (h₂ : block X g = V.val * Z.val) :
    link Y Z (U⁻¹ * V) = span (X.sq.select (Sum.elim f g)) := by
  calc
    _ = (block X f).adj * block X g := by
      rw [h₁, h₂, adj_mul, ← QMat.mul_assoc, QMat.mul_assoc _ _ V.val]
      rfl
    _ = select f * X.sq.mat * (select g).adj := by
      simp [block, QMat.mul_assoc]
    _ = _ := by
      ext i j : 1
      simp [span]


theorem norm_pairRead {Y Z : S.Val} {U V : Rot a}
    {X : QMat (Fin a) (I ⊕ I)}
    (h₁ : block X Sum.inl = U.val * Y.val)
    (h₂ : block X Sum.inr = V.val * Z.val)
    {v : QCol (I ⊕ I)} {x y : I → ℝ} {z w : ℍ}
    (hx : ∀ i, v (.inl i) () = (x i : ℍ) * z)
    (hy : ∀ i, v (.inr i) () = (y i : ℍ) * w) :
    X.sq.quad v = ‖S.pairRead z w ((Y,Z), U⁻¹ * V) x y‖^2 := by
  have he : X = hcat (U.val * Y.val) (V.val * Z.val) := by
    rw [← h₁, ← h₂]
    ext i (j | j) : 1 <;> simp [block]
  have hv : v = vcat (realCol x * scalar z) (realCol y * scalar w) := by
    ext (i | i) ⟨⟩ : 1 <;> simp [hx, hy, mul_scalar_apply]
  rw [sq_quad, he, hv, hcat_mul_vcat, ← norm_unitary_mul U (S.pairRead ..)]
  congr 2
  have hu : U.val * (U⁻¹ * V).val = V.val := congrArg Subtype.val (mul_inv_cancel_left U V)
  simp only [FrameSet.pairRead, vec_def, QMat.mul_add, ← QMat.mul_assoc, hu]

end Relative
end OAI.NumberTheory.BSD.RADCOM.C11.Frames
