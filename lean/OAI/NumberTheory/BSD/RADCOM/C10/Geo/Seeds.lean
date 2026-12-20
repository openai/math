module
public import OAI.NumberTheory.BSD.RADCOM.HMat.LDL
public import OAI.NumberTheory.BSD.RADCOM.HMat.Schur
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
import Mathlib.SetTheory.Cardinal.Finsupp

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10.Geo.Seed

open Function
open scoped Quaternion Classical

abbrev Key := ℕ × ℝ

@[ext] structure Label where
  coeff : ℍ
  pin : Bool
  level : ℕ
  past : QRow Key
  r : ℝ
  old : ∀ k : Key, level ≤ k.1 → past () k = 0
  pos : 0 < r

namespace Label

instance : Inhabited Label := ⟨⟨0, false, 0, 0, 1, fun _ _ => rfl, zero_lt_one⟩⟩

section
open Cardinal

private theorem small : #Label ≤ #ℝ := by
  have prod {A B : Type} (ha : #A ≤ #ℝ) (hb : #B ≤ #ℝ) : #(A × B) ≤ #ℝ := by
    rw [mk_prod, lift_id, lift_id]
    exact mul_le_of_le (aleph0_le_mk _) ha hb
  have ct {A : Type} [Countable A] : #A ≤ #ℝ := mk_le_aleph0.trans (aleph0_le_mk _)
  have q : #ℍ ≤ #ℝ := by
    apply le_trans (mk_le_of_injective (f := fun z : ℍ => (z.re,z.imI,z.imJ,z.imK)) ?_)
    · exact prod le_rfl (prod le_rfl (prod le_rfl le_rfl))
    intro x y h
    simp only [Prod.mk.injEq] at h
    exact Quaternion.ext x y h.1 h.2.1 h.2.2.1 h.2.2.2
  have row : #(QRow Key) ≤ #ℝ := by
    let f (x : QRow Key) : Key →₀ ℍ := Finsupp.ofSupportFinite (x ()) (by
      obtain ⟨s, hs⟩ := x.exists_cols
      exact s.finite_toSet.subset fun _ hk => hs hk)
    apply le_trans (mk_le_of_injective (f := f) ?_)
    · rw [mk_finsupp_of_infinite]
      exact max_le (prod ct le_rfl) q
    exact fun _ _ h => QMat.ext fun _ k => DFunLike.congr_fun h k
  apply le_trans (mk_le_of_injective
    (f := fun l => (l.coeff,l.pin,l.level,l.past,l.r)) ?_)
  · exact prod q (prod ct (prod ct (prod row le_rfl)))
  intro x y h
  simp only [Prod.mk.injEq] at h
  exact Label.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[no_expose] def code : Label ↪ ℝ := Classical.choice ((Cardinal.le_def _ _).mp small)

end

def key (l : Label) : Key := (l.level, code l)

def row (l : Label) : QRow Key := l.past + l.r • QMat.unitRow l.key

def pair (l l' : Label) : ℍ := (l.row * l'.row.adj) () ()

theorem pair_symm (l l' : Label) : star (l.pair l') = l'.pair l := by
  rw [pair, ← QMat.adj_apply, QMat.adj_mul, QMat.adj_adj]
  rfl

private theorem row_zero (l : Label) (k : Key) (h : l.level ≤ k.1) (hne : l.key ≠ k) :
    l.row () k = 0 := by simp [row, l.old k h, QMat.unitRow_apply, Ne.symm hne]

private theorem row_ne (l : Label) : l.row () l.key ≠ 0 := by
  simpa only [row, QMat.add_apply, l.old l.key le_rfl, zero_add, QMat.smul_apply,
    QMat.unitRow_apply, ite_true] using smul_ne_zero l.pos.ne' (one_ne_zero (α := ℍ))

variable {I : Type} [Fintype I]

def rows (f : I → Label) : QMat I Key :=
  QMat.stackRows Finset.univ fun i => (f i).row

def gram (f : I → Label) : HMat I := (rows f).cov

private theorem rows_mul (f : I → Label) (i : I) :
    QMat.unitRow i * rows f = (f i).row :=
  QMat.unitRow_mul_stackRows _ (Finset.mem_univ _)

theorem gram_apply (f : I → Label) (i j : I) : gram f i j = (f i).pair (f j) := by
  rw [pair, ← rows_mul, ← rows_mul, QMat.adj_mul, QMat.adj_unitRow, ← QMat.mul_assoc,
    QMat.mul_assoc (QMat.unitRow i), QMat.mul_unitCol_apply, QMat.unitRow_mul_apply]
  rfl

theorem gram_pos {f : I → Label} (hf : Injective f) : (gram f).PosDef := by
  intro x hx
  rw [gram, QMat.cov_quad]
  apply pow_pos
  rw [norm_pos_iff]
  let s := Finset.univ.filter fun i => x i () ≠ 0
  have hs : s.Nonempty := by
    by_contra h
    apply hx
    ext i j : 1
    by_contra hz
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  obtain ⟨i, hi, hm⟩ := s.exists_max_image (fun i => (f i).level) hs
  suffices ((rows f).adj * x) (f i).key () ≠ 0 by
    intro h; apply this; rw [h]; rfl
  simp only [QMat.mul_apply_fintype, QMat.adj_apply, rows, QMat.stackRows_apply,
    Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact mul_ne_zero (star_ne_zero.mpr (row_ne _)) (Finset.mem_filter.mp hi).2
  intro j hj ne
  by_cases hz : x j () = 0
  · rw [hz, mul_zero]
  · rw [row_zero, star_zero, zero_mul]
    · exact hm j (Finset.mem_filter.mpr ⟨hj,hz⟩)
    · exact fun e => ne (hf (code.injective (congrArg Prod.snd e)))

private theorem supply (f : I → Label) (b : ℍ) (p : Bool)
    (x : QCol I) (D : HMat Unit) (h : ((gram f).block x D).PosDef) :
    ∃ l : Label, l.coeff = b ∧ l.pin = p ∧ (∀ i, l ≠ f i) ∧
      l.pair l = D () () ∧ ∀ i, (f i).pair l = x i () := by
  let n := Finset.univ.sup (fun i => (f i).level) + 1
  have hn (i : I) : (f i).level < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (f i).level) (Finset.mem_univ _))
  let A := gram f
  have hg : (rows f).cov = A := rfl
  let v := x.adj * A⁻¹.mat * rows f
  have old (k : Key) (hk : n ≤ k.1) (i : I) : rows f i k = 0 := by
    have hi := (hn i).trans_le hk
    rw [rows, QMat.stackRows_apply, ite_eq_left (Finset.mem_univ _)]
    exact row_zero _ _ hi.le (fun e => hi.ne (congrArg Prod.fst e))
  have hv (k : Key) (hk : n ≤ k.1) : v () k = 0 := by
    simp [v, QMat.mul_apply_fintype, old _ hk]
  let S := A.schur x D
  obtain ⟨hA, hS⟩ : A.PosDef ∧ S.PosDef := HMat.posDef_block_iff.mp h
  let r := √S.tr
  have htr : 0 < S.tr := by rw [← HMat.posDef_scalar, HMat.scalar_tr]; exact hS
  have hr : 0 < r := Real.sqrt_pos.mpr htr
  let l : Label := ⟨b, p, n, v, r, hv, hr⟩
  let w := r • QMat.unitRow l.key
  have hz : rows f * w.adj = 0 := by
    simp only [w, QMat.adj_smul, QMat.adj_unitRow, QMat.mul_smul]
    ext i j : 1
    rw [QMat.smul_apply, QMat.mul_unitCol_apply, old l.key le_rfl, smul_zero]; rfl
  have hw : w.cov = S := by
    refine Eq.trans ?_ (HMat.scalar_tr S)
    rw [← Real.sq_sqrt htr.le, HMat.scalar_eq_smul]
    have hh : QMat.unitRow l.key * (QMat.unitRow l.key).adj = 1 := by
      rw [QMat.adj_unitRow, QMat.unitRow_mul_unitCol, ite_eq_left rfl]
    change (r • QMat.unitRow l.key).cov = (r ^ 2) • 1
    hmat [hh]
  have hx : rows f * l.row.adj = x := by
    change rows f * (x.adj * A⁻¹.mat * rows f + w).adj = x
    hmat [hg, hz, hA.mul_inv]
  have hd : l.row.cov = D := by
    change (x.adj * A⁻¹.mat * rows f + w).cov = D
    change w.cov = D - A⁻¹.pull x at hw
    hmat [hg, hz, hw, hA.mul_inv]
  refine ⟨l, rfl, rfl, fun i e => (hn i).ne (congrArg level e.symm), ?_, ?_⟩
  · rw [← hd]; rfl
  intro i
  rw [pair, ← rows_mul, QMat.mul_assoc, hx, QMat.unitRow_mul_apply]

/-- Extend a partial encoding of a PD matrix by one new index. -/
theorem interpolate (M : HMat I) (hm : M.PosDef) (s : Set I) (f : I → Label)
    (hs : ∀ i ∈ s, ∀ j ∈ s, (f i).pair (f j) = M i j)
    (i : I) (hi : i ∉ s) (b : ℍ) (p : Bool) :
    ∃ l : Label, l.coeff = b ∧ l.pin = p ∧ l.pair l = M i i ∧
      ∀ j ∈ s, l ≠ f j ∧ (f j).pair l = M j i ∧ l.pair (f j) = M i j := by
  let g : s ⊕ Unit → I := Sum.elim Subtype.val (fun _ => i)
  have ne (j : s) : (j : I) ≠ i := fun e => hi (e ▸ j.property)
  have hg : Injective g := by
    rintro (j|_) (k|_) h
    · rw [Subtype.ext (show (j:I) = k from h)]
    · exact (ne j h).elim
    · exact (ne k h.symm).elim
    · rfl
  let D := M.select g
  have he : gram (fun j : s => f j) = D.ul := HMat.ext_apply fun j k => by
    rw [gram_apply, hs j j.property k k.property]
    exact (M.select_apply g (.inl j) (.inl k)).symm
  obtain ⟨l,hb,hp,ne',hd,hx⟩ := supply (fun j : s => f j) b p D.ur D.lr
    (by rw [he, HMat.block_parts]; exact hm.select hg)
  refine ⟨l,hb,hp,hd.trans (M.select_apply g (.inr ()) (.inr ())), fun j hj => ?_⟩
  have h : (f j).pair l = M j i :=
    (hx ⟨j,hj⟩).trans (M.select_apply g (.inl ⟨j,hj⟩) (.inr ()))
  exact ⟨ne' ⟨j,hj⟩, h, by rw [← pair_symm, h, HMat.star_apply]⟩

end Label
end OAI.NumberTheory.BSD.RADCOM.C10.Geo.Seed
