module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Reed.Labels
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Chamber geometry for reading the sheet. -/

open scoped RealInnerProductSpace
open Function

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Reed

open LieTheory.Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {S : SubTor G} {T : SubTor H}
  [IsCompactLie G] [IsCompactLie H] [RootGeometry.{0}]

open scoped Classical

open Module


theorem realize (c : S.X → Circle) (hc : ∀ m n, c (m+n) = c m * c n) :
    ∃ t, ∀ m : S.X, S.char m.val t = c m := by
  let b := Free.chooseBasis ℤ (↥S.X)
  let B := Basis.ofZLatticeBasis ℝ S.X b
  choose a ha using fun i => Circle.exp_surjective (c (b i))
  let f := (B.constr ℝ a).toContinuousLinearMap
  let x := (InnerProductSpace.toDual ℝ S.h).symm f
  have e : (fun m : S.X => Circle.exp (f m.val)) = c := by
    let E : S.X →ₗ[ℤ] Additive Circle := AddMonoidHom.toIntLinearMap <|
      AddMonoidHom.mk' (fun m => Additive.ofMul (Circle.exp (f m.val))) (by
        intro m n
        rw [Submodule.coe_add, map_add, Circle.exp_add]; rfl)
    let C : S.X →ₗ[ℤ] Additive Circle := AddMonoidHom.toIntLinearMap <|
      AddMonoidHom.mk' (fun m => Additive.ofMul (c m)) (by intro m n; rw [hc]; rfl)
    have : E = C := b.ext (fun i => Additive.toMul.injective (by
      change Circle.exp (B.constr ℝ a (b i).val) = c (b i)
      rw [show (b i).val = B i from (Basis.ofZLatticeBasis_apply ℝ S.X b i).symm,
        Basis.constr_basis, ha]))
    exact funext fun m => congrArg Additive.toMul (DFunLike.congr_fun this m)
  refine ⟨S.exp x, fun m => ?_⟩
  rw [S.char_exp m.prop, real_inner_comm, show ⟪x,m.val⟫ = f m.val from
    InnerProductSpace.toDual_symm_apply, ← e]
  rfl

variable (hS : S.IsMax) (P : S.Chamber)

/-- If all simples vanish at t, so does any nonnegative root sum. -/
theorem vanishing (t : S.S) (h : ∀ a ∈ P.simple, S.char a t = 1)
    (x) (hx : x ∈ AddSubmonoid.closure (P.pos : Set S.h)) :
    x ∈ S.X ∧ S.char x t = 1 := by
  rw [← P.closure_simple] at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => exact ⟨S.root_mem_X (root_of_simple P ⟨_,hx⟩), h x hx⟩
  | zero => exact ⟨S.X.zero_mem, S.char_zero t⟩
  | add x y _ _ i j =>
    exact ⟨S.X.add_mem i.1 j.1, by rw [S.char_add i.1 j.1, i.2,j.2,mul_one]⟩

include hS in
lemma center_of [ConnectedSpace G] (t : S.S) (h : ∀ a ∈ P.simple, S.char a t = 1) :
    t.val ∈ Subgroup.center G := by
  rw [hS.mem_center_iff t]
  intro x hx
  rcases P.pos_or_neg hx with p|p
  · exact (vanishing P t h x (AddSubmonoid.subset_closure p)).2
  · have z := (vanishing P t h (-x) (AddSubmonoid.subset_closure p)).2
    rwa [S.char_neg (S.root_mem_X hx), inv_eq_one] at z

lemma below_of (t : S.S) (h : ∀ a ∈ P.simple, S.char a t = 1)
    {m n} (hm : m ∈ S.X) (e : P.RootLE m n) : S.char m t = S.char n t := by
  have z := vanishing P t h _ e
  conv_rhs => rw [← sub_add_cancel n m, S.char_add z.1 hm, z.2, one_mul]

include hS

private lemma defect_split {a x y} (ha : a ∈ P.simple)
    (hx : x ∈ AddSubmonoid.closure (P.pos : Set S.h))
    (hy : y ∈ AddSubmonoid.closure (P.pos : Set S.h)) (e : x + y = a) : x = 0 ∨ y = 0 := by
  have li : LinearIndepOn ℝ id (P.simple : Set S.h) := P.li_simple hS
  let f := (Basis.extend li).constr ℝ (fun _ => (1 : ℝ))
  have one (b) (hb : b ∈ P.simple) : f b = 1 := by
    rw [show b = Basis.extend li ⟨b,li.subset_extend _ hb⟩ from by rw [Basis.coe_extend]]
    exact Basis.constr_basis _ _ _ _
  have test (z) (hz : z ∈ AddSubmonoid.closure (P.pos : Set S.h)) : z = 0 ∨ 1 ≤ f z := by
    rw [← P.closure_simple] at hz
    induction hz using AddSubmonoid.closure_induction with
    | mem b hb => exact Or.inr (one b hb).ge
    | zero => exact Or.inl rfl
    | add b c _ _ i j =>
      rcases i with rfl|i
      · simpa using j
      rcases j with rfl|j
      · right; simpa using i
      right; rw [map_add]; linarith
  rcases test x hx with h|h
  · exact Or.inl h
  rcases test y hy with k|k
  · exact Or.inr k
  have : f x + f y = 1 := by rw [← map_add,e,one a ha]
  linarith

omit [IsCompactLie G] [RootGeometry.{0}] hS in
private lemma coroot_pos (a x : S.h) (h : 0 ≤ ⟪a,x⟫) : 0 ≤ ⟪S.coroot a,x⟫ := by
  rw [SubTor.coroot, real_inner_smul_left]
  exact mul_nonneg (div_nonneg (by norm_num) real_inner_self_nonneg) h

omit [IsCompactLie G] [RootGeometry.{0}] hS in
private lemma coroot_self (a : S.h) (ha : a ≠ 0) : ⟪S.coroot a,a⟫ = 2 := by
  rw [SubTor.coroot, real_inner_smul_left, div_mul_cancel₀ _ (real_inner_self_pos.mpr ha).ne']

lemma next_dominant {m a} (hm : P.Dominant m)
    (ha : a ∈ P.simple) (l : ⟪S.coroot a,m⟫ = 1) :
    P.Dominant (m + m - a) := by
  have n := (S.mem_roots.mp (root_of_simple P ⟨a,ha⟩)).1
  rw [P.dominant_iff hS]
  intro b hb
  by_cases e : b = a
  · rw [e, inner_sub_right, inner_add_right, l, coroot_self a n]
    norm_num
  apply coroot_pos
  rw [add_sub_assoc, inner_add_right]
  have p := P.simple_subset hb
  apply add_nonneg (hm _ p)
  have r := hm _ (P.refl_mem_pos hS ha p e)
  rw [← show S.refl a m = m - a from by rw [S.refl_apply,l, one_smul]]
  rw [← (S.refl a).inner_map_map]
  rwa [show S.refl a (S.refl a m) = m from Submodule.reflection_reflection _ _]

/-- In char(m) * alternant(m+ρ), only identity contributes at
`m+m-a+ρ`. An orbit defect that used up all of `a` would be singular. -/
lemma next_select [ConnectedSpace G]
    {m a} (int : m ∈ S.X) (hm : P.Dominant m)
    (ha : a ∈ P.simple) (l : ⟪S.coroot a,m⟫ = 1)
    (w : S.W)
    (h : P.RootLE (m + m - a + P.rho - w.val (m + P.rho)) m) : w = 1 := by
  let z := m + P.rho
  have strict := (P.strict_add_rho_iff hS int).mpr hm
  have reg := (P.strict_iff_dominant_regular.mp strict).2
  have dw : P.RootLE (w.val z) z := by
    refine P.rootLE_w_of_integral hS strict.dominant (fun b hb => ?_) w
    obtain ⟨n,e⟩ := hS.integral_pairing int (root_of_simple P ⟨_,hb⟩)
    change ⟪S.coroot b,m⟫ = _ at e
    exact ⟨n+1, by rw [inner_add_right, e, P.coroot_rho hS hb]; simp⟩
  rcases defect_split hS P ha dw h (by dsimp [z]; abel) with e|e
  · exact hS.eq_one_of_regular reg _ (sub_eq_zero.mp e).symm
  have wa : w.val z = z - a := by
    rw [sub_eq_zero, eq_comm, sub_eq_iff_eq_add'] at e
    apply add_left_cancel (a := m)
    rw [add_comm m (w.val z), show w.val z + m = _ from e.symm]
    dsimp [z]; abel
  have ra : a ∈ S.roots := root_of_simple P ⟨_,ha⟩
  have n := (S.mem_roots.mp ra).1
  have k : ⟪S.coroot a, w.val z⟫ = 0 := by
    rw [wa, inner_sub_right, coroot_self a n, show z = m + P.rho from rfl]
    rw [inner_add_right, l, P.coroot_rho hS ha]
    norm_num
  rw [SubTor.coroot, real_inner_smul_left,
    mul_eq_zero_iff_left (div_ne_zero (by norm_num) (real_inner_self_pos.mpr n).ne')] at k
  exfalso
  apply reg _ ((S.w_mem_roots w⁻¹).mpr ra)
  change ⟪w.val.symm a, z⟫ = 0
  rwa [← w.val.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

end OAI.NumberTheory.Langlands.BlochKato.GCC.Reed
