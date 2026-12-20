module
public import OAI.NumberTheory.EllipticRank.Dense.Shrink

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

namespace Dense.Runner
open Growth
variable {k d m n l : ℕˢ} {R : Runner X Y}

def points (m : ℕˢ) (hm : G.Mod m) (hn : G.Mod n) (i : HFin n) : G.Integer :=
  num (m + hval i) (by push_cast; exact hm.add (mod_val i hn))

@[legal] lemma legal_points : Legal (@points G) := by unfold points; legal

lemma pts_inj (hm : G.Mod m) (hn : G.Mod n) :
    Function.Injective (points m hm hn) := by
  intro i j h
  have he : m + hval i = m + hval j := hnatCast_inj.mp (congrArg Subtype.val h)
  standardize with he
  exact Fin.ext (add_left_cancel he)

lemma val_trop (i : HFin n) : (hval i : ℝˢ) < n :=
  hnatCast_lt.mpr (val_lt i)

lemma sub (h : R.Rules k) (hd : d ≤ k) (a b) :
    R.read d (a - b) = R.read d a - R.read d b := by
  apply eq_sub_of_add_eq
  rw [← h.add hd,sub_add_cancel]

/-- Constant term for row pencil. -/
@[internal] def endRow (m : ℕˢ) (A : Hy Sheet) : Hy Sheet :=
  ★(fun i j => A m j - ((0+i : ℕ) : ℤ) • A i j)

/-- Constant term for column pencil. -/
@[internal] def endCol (m n : ℕˢ) (B : Hy Sheet) : Hy Sheet :=
  ★(fun i j => B i n - ((m+j : ℕ) : ℤ) • B i j)

private lemma finStep (m : ℕˢ) :
    ∃ (τ : HFin m ⟶ᵢ HFin (m+1)) (a : HFin (m+1)),
      (∀ j, j = a ∨ ∃ i, j = τ i) ∧ (∀ i, hval (τ i) = hval i) ∧ hval a = m := by
  standardize
  refine ⟨Fin.castSucc,Fin.last _,?_,fun _ => rfl,rfl⟩
  intro j
  by_cases h : j.val = m
  · exact Or.inl (Fin.ext h)
  · exact Or.inr ⟨⟨j.val, by omega⟩,Fin.ext rfl⟩

lemma zeroMod (G : Scale) : G.Mod (↑(0 : ℕˢ)) := by push_cast; trop

section
variable [G.Small (HFin m)] [G.Small (HFin n)]

lemma row_bound [Flat Y] (h : R.Rules k) (hd : d ≤ k)
    (hm : G.Mod m) (hn : G.Mod n) (hm' : G.Mod (↑(m+1 : ℕˢ))) (A : Hy Sheet) :
    G.res m * R.score d (m+1) n hm' hn A ≤
    (rows (fun i =>
      R.block d m n (endRow m A) + points 0 (zeroMod G) hm i • R.block d m n A)
      (R.block d m n A)).rank := by
  have := Scale.small_hFin hm'
  obtain ⟨τ,a,cover,eqn,last⟩ := finStep m
  conv_lhs => lhs; rw [← hcard_hFin m]
  refine row_cost (R.block d (m+1) n A) _ _ _ (pts_inj ..) _ _ cover ?_ ?_
  · intro i j
    rw [block_entry,block_entry,block_entry,last,eqn,← h.scale hd,← sub h hd]
    congr 1
    unfold points num
    dsimp
    standardize
    rfl
  · intro i j; rw [block_entry,block_entry,eqn]

lemma col_bound [Flat Y] (h : R.Rules k) (hd : d ≤ k)
    (hm : G.Mod m) (hn : G.Mod n) (hn' : G.Mod (↑(n+1 : ℕˢ))) (B : Hy Sheet) :
    G.res n * R.score d m (n+1) hm hn' B ≤
    (cols (fun j =>
      R.block d m n (endCol m n B) + points m hm hn j • R.block d m n B)
      (R.block d m n B)).rank := by
  have := Scale.small_hFin hn'
  obtain ⟨τ,a,cover,eqn,last⟩ := finStep n

  conv_lhs => lhs; rw [← hcard_hFin n]
  refine col_cost (R.block d m (n+1) B) _ _ _ (pts_inj ..) _ _ cover ?_ ?_
  · intro j i
    rw [block_entry,block_entry,block_entry,last,eqn,← h.scale hd,← sub h hd]
    congr 1
    unfold points num
    dsimp
    standardize
    rfl
  · intro j i; rw [block_entry,block_entry,eqn]

lemma expansion (h : R.Rules k) (hd : d ≤ k)
    {t z : ℕˢ} (ht : G.Mod t) (hz : G.Mod z) (A B : Hy Sheet) :
    R.block d m n (shrinkSheet m n t (z+1) A B) =
      R.block d m n (endRow m A) + num t ht • R.block d m n (endCol m n B) +
        num z hz • (R.block d m n A + num t ht • R.block d m n B) := by
  refine Hom.entry_ext (fun i j => ?_)
  simp only [Hom.entry_add,entry_smul,block_entry,← h.scale hd,← h.add hd]
  congr 1
  unfold num
  dsimp
  standardize
  simp [packBit,mul_add]

lemma expansion_zero (h : R.Rules k) (hd : d ≤ k)
    {t : ℕˢ} (ht : G.Mod t) (A B : Hy Sheet) :
    R.block d m n (shrinkSheet m n t 0 A B) =
      R.block d m n A + num t ht • R.block d m n B := by
  refine Hom.entry_ext (fun i j => ?_)
  simp only [Hom.entry_add,entry_smul,block_entry,← h.scale hd,← h.add hd]
  congr 1
  unfold num
  dsimp
  standardize
  simp [packBit]
end

lemma succMod (hm : G.Mod m) : G.Mod (↑(m+1 : ℕˢ)) := by push_cast; trop

/-- Rectangle compression, in one shape. -/
lemma score_step [Flat Y] (h : R.Rules k) (hd : d ≤ k)
    (hm : G.Mod m) (hn : G.Mod n)
    (A B : Hy Sheet) (hl : G.Mod l) (lp : 0 < l) (z : G.R)
    (hz : ∀ t x : ℕˢ, t < l → x ≤ m+n →
      R.score d m n hm hn (shrinkSheet m n t x A B) ≤ z) :
    (G.res l-1) * (G.res m * R.score d (m+1) n (succMod hm) hn A +
      G.res n * R.score d m (n+1) hm (succMod hn) B) ≤
      G.res l * ((G.res m + G.res n + 1) * z) := by

  have := Scale.small_hFin hm
  have := Scale.small_hFin hn
  have := Scale.small_hFin hl
  have : Nonempty (HFin l) := by standardize with lp; exact ⟨⟨_,lp⟩⟩
  have l1 : 1 ≤ (l : ℝˢ) := by standardize with lp; exact_mod_cast lp
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (row_bound h hd hm hn (succMod hm) A)
      (col_bound h hd hm hn (succMod hn) B)) (by rtrop)).trans ?_
  conv_rhs =>
    lhs; rw [← hcard_hFin l]
  conv_rhs =>
    rhs; lhs; rw [← hcard_hFin m,← hcard_hFin n]
  conv_lhs => lhs; rw [← hcard_hFin l]
  refine compress _ _ _ _ _ _ ?_ (points 0 (zeroMod G) hl) (pts_inj ..) z ?_ ?_ ?_
  · intro i j e
    have eqn : 0 + hval i = m + hval j := hnatCast_inj.mp (congrArg Subtype.val e)
    standardize with eqn; omega
  · intro p i
    unfold points
    rw [← expansion h hd]
    exact hz _ _ (by simpa using val_lt p) (by standardize; omega)
  · intro p j
    unfold points
    rw [← expansion h hd]
    exact hz _ _ (by simpa using val_lt p) (by standardize; omega)
  · intro p
    unfold points
    rw [← expansion_zero h hd]
    exact hz _ _ (by simpa using val_lt p) (by standardize; omega)

end Dense.Runner
end OAI.NumberTheory.RankCircuits.HX
