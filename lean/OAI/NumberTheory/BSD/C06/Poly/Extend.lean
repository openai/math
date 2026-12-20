module

public import OAI.NumberTheory.BSD.C06.Poly.Change
public import OAI.NumberTheory.BSD.C06.Poly.Tests
import OAI.NumberTheory.BSD.AG.Widths.Restrict

/-!
# Operations on consistent extensions
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.EP
public section

open FMat

variable {s b s' b' : Scope} {K K' : Set Color}
variable {t v : Test} {T U V : Finset Test} {x y : MarkRow}

namespace Test

variable (t : Test)

lemma good_a : GoodRowIn t.scope t.a.color t.a.row := .axis t.a_mem rfl t.div_a
lemma good_b : GoodRowIn t.scope t.b.color t.b.row := .axis t.b_mem rfl t.div_b

lemma real_a : RealRow t.a.color t.a.row := t.good_a.1.toRealRow
lemma real_b : RealRow t.b.color t.b.row := t.good_b.1.toRealRow

lemma real_diag (r s : ℝ) : RealWidthIn t.scope (t.diag r s) :=
  .add (.smul (.sq t.a_mem) _) (.smul (.sq t.b_mem) _)

lemma diag_in (r s : ℝ) : (t.diag r s).In t.scope :=
  (t.real_diag r s).2

lemma diag_cast (r s : ℚ) : t.diag r s = r • t.a.sq + s • t.b.sq := by
  rw [diag, Rat.cast_smul_eq_qsmul, Rat.cast_smul_eq_qsmul]

lemma good_diag (r s : ℚ) : GoodWidthIn t.scope (t.diag r s) := by
  rw [diag_cast]
  exact .add (.qsmul t.good_a.outer t.allDiv _) (.qsmul t.good_b.outer t.allDiv _)

@[simp] lemma diag_zero : t.diag 0 0 = 0 := by simp only [diag, zero_smul, add_zero]

lemma diag_one_zero : t.diag 1 0 = t.a.sq := by rw [diag, one_smul, zero_smul, add_zero]
lemma diag_zero_one : t.diag 0 1 = t.b.sq := by rw [diag, one_smul, zero_smul, zero_add]

lemma diag_add (r s p q : ℝ) :
    t.diag (r+p) (s+q) = t.diag r s + t.diag p q := by
  simp only [diag, add_smul]
  exact add_add_add_comm ..

lemma diag_smul (c r s : ℝ) : t.diag (c*r) (c*s) = c • t.diag r s := by
  simp only [diag, mul_smul, smul_add]

lemma diag_add_sq_a (r s : ℝ) : t.diag r s + t.a.sq = t.diag (r+1) s := by
  rw [← t.diag_one_zero, ← t.diag_add, add_zero]

lemma diag_add_sq_b (r s : ℝ) : t.diag r s + t.b.sq = t.diag r (s+1) := by
  rw [← t.diag_zero_one, ← t.diag_add, add_zero]

lemma op_add_left (x y z : MarkRow) : t.op (x+y) z = t.op x z + t.op y z := by
  simp only [op, e_add_left, add_mul]

lemma op_add_right (x y z : MarkRow) : t.op x (y+z) = t.op x y + t.op x z := by
  simp only [op, e_add_right, mul_add]

lemma op_smul_left (r : ℝ) (x y : MarkRow) : t.op (r • x) y = r • t.op x y := by
  simp only [op, e_smul_left, smul_mul_assoc]

lemma op_smul_right (x : MarkRow) (r : ℝ) (y : MarkRow) : t.op x (r • y) = r • t.op x y := by
  simp only [op, e_smul_right, mul_smul_comm]

@[simp] lemma op_zero_left (x : MarkRow) : t.op 0 x = 0 := by simp [op]

@[simp] lemma op_zero_right (x : MarkRow) : t.op x 0 = 0 := by simp [op]

lemma op_on (ht : t.scope ⊆ s) (hx : x.support ⊆ s) (hy : y.support ⊆ s) :
    (t.op x y).On s :=
  .mul (.e hx (t.good_a.2.trans ht)) (.e (t.good_b.2.trans ht) hy)

lemma op_mul_shift_diag (hx : RealRow t.a.color x) (hy : RealRow t.b.color y) (r s : ℝ) :
    t.op x y * shift (t.diag r s) = t.op x y := by
  rw [op, diag, shift_add, e_comm x, mul_mul_mul_comm,
    e_mul_shift t.real_a hx, e_mul_shift t.real_b hy]

lemma op_apply_add_diag (hx : RealRow t.a.color x) (hy : RealRow t.b.color y)
    (P : Poly) (W : Width) (r s : ℝ) :
    (t.op x y • P) (W + t.diag r s) = (t.op x y • P) W := by
  rw [← shift_apply', ← mul_smul, mul_comm, t.op_mul_shift_diag hx hy]

end Test

namespace Single

variable {P : Poly}

lemma zero (h : Single t P) : P 0 = 0 := by simpa using h.diag 0 0

lemma u_a (h : Single t P) (r s : ℝ) : (u t.a.row • P) (t.diag r s) = 1 := by
  rw [u_eq (.axis _), sub_smul, Poly.sub_apply, shift_apply', one_smul, t.diag_add_sq_a,
    h.diag, h.diag, add_right_comm r, add_sub_cancel_left]

lemma u_b (h : Single t P) (r s : ℝ) : (u t.b.row • P) (t.diag r s) = 1 := by
  rw [u_eq (.axis _), sub_smul, Poly.sub_apply, shift_apply', one_smul, t.diag_add_sq_b,
    h.diag, h.diag, ← add_assoc, add_sub_cancel_left]

lemma u_a_zero (h : Single t P) : (u t.a.row • P) 0 = 1 := by rw [← t.diag_zero, h.u_a]
lemma u_b_zero (h : Single t P) : (u t.b.row • P) 0 = 1 := by rw [← t.diag_zero, h.u_b]

lemma u_mul_u (h : Single t P) (r s : ℝ) :
    ((u t.a.row * u t.b.row) • P) (t.diag r s) = 0 := by
  rw [mul_smul, u_eq t.a.sqRow, sub_smul, Poly.sub_apply, shift_apply', one_smul,
    t.diag_add_sq_a, h.u_b, h.u_b, sub_self]

end Single

/-! ## Configurations -/

lemma test_ne (h : Disjoint t.scope v.scope) : t ≠ v := by
  rintro rfl
  exact Finset.disjoint_left.mp h t.a_mem t.a_mem

lemma test_notMem (h : Disjoint t.scope (axes T)) : t ∉ T :=
  fun ht => Finset.disjoint_left.mp h t.a_mem (scope_subset_axes ht t.a_mem)

lemma Bunch.pair (d : Disjoint t.scope v.scope) : Bunch {t, v} :=
  (.singleton v : Bunch {v}).insert (by simpa)

lemma Bunch.disjoint (h : Bunch T) (ht : t ∈ T) (hv : v ∈ T) (ne : t ≠ v) :
    Disjoint t.scope v.scope :=
  h ht hv ne

lemma Colors.more (h : Colors K s) (hK : K ⊆ K') : Colors K' s :=
  fun _ hi di => hK (h hi di)

lemma OK.more (h : OK K b T) (hK : K ⊆ K') : OK K' b T :=
  ⟨h.bunch, h.disj, h.colors.more hK⟩

lemma OK.left (h : OK K b (U ∪ V)) : OK K b U := h.mono Finset.subset_union_left
lemma OK.right (h : OK K b (U ∪ V)) : OK K b V := h.mono Finset.subset_union_right

lemma OK.insert (h : OK K b T) (g : OK K b {t}) (d : Disjoint t.scope (axes T)) :
    OK K b (insert t T) := by
  rw [← Finset.singleton_union]
  exact g.union h (by simpa)

lemma OK.pair (h : OK K b {t}) (g : OK K b {v}) (d : Disjoint t.scope v.scope) :
    OK K b {t, v} :=
  g.insert h (by simpa)

lemma ok_union_iff :
    (OK K b (U ∪ V) ∧ Disjoint U V) ↔
    (OK K b U ∧ OK K b V ∧ Disjoint (axes U) (axes V)) :=
  ⟨fun ⟨h, d⟩ => ⟨h.left, h.right, h.bunch.disj_axes d⟩,
   fun ⟨h, g, d⟩ => ⟨h.union g d, disjoint_of_axes d⟩⟩

lemma ok_block_union :
    OK K (b ∪ b') T ↔ OK K b T ∧ Disjoint b' (axes T) :=
  ⟨fun h => ⟨h.weaken Finset.subset_union_left, h.disj.mono_left Finset.subset_union_right⟩,
   fun ⟨h, d⟩ => ⟨h.bunch, by simp [h.disj, d], h.colors⟩⟩

lemma ok_union_adjoin :
    (OK K b (U ∪ V) ∧ Disjoint U V) ↔
    (OK K b U ∧ OK K (b ∪ axes U) V) := by
  rw [ok_union_iff, ok_block_union]

lemma OK.adjoin (h : OK K b U) (g : OK K (b ∪ axes U) V) :
    OK K b (U ∪ V) :=
  (ok_union_adjoin.mpr ⟨h, g⟩).1

/-! ## Extensions -/

variable {τ P Q : Family}

namespace IsXP

lemma on_empty (h : IsXP τ K b s P) : (P ∅).On s := by
  simpa using h.on .empty

lemma disj (h : IsXP τ K b s P) (g : OK K b T) : Disjoint s (axes T) :=
  g.disj.mono_left h.sub

lemma split_union (h : IsXP τ K b s P) (gu : OK K b U) (gv : OK K b V)
    (d : Disjoint (axes U) (axes V)) :
    Split (s ∪ axes U) (axes V) (P (U ∪ V)) (P U) (τ V) :=
  h.split (gu.union gv d) (disjoint_of_axes d)

lemma split_empty (h : IsXP τ K b s P) (g : OK K b T) :
    Split s (axes T) (P T) (P ∅) (τ T) := by
  simpa using h.split_union .empty g (by simp)

lemma split_singleton (h : IsXP τ K b s P) (g : OK K b {t}) :
    Split s t.scope (P {t}) (P ∅) (τ {t}) := by
  simpa using h.split_empty g

lemma split_insert (h : IsXP τ K b s P) (g : OK K b T) (gt : OK K b {t})
    (d : Disjoint (axes T) t.scope) :
    Split (s ∪ axes T) t.scope (P (insert t T)) (P T) (τ {t}) := by
  simpa using h.split_union g gt (by simpa)

lemma congr (h : IsXP τ K b s P) (e : ∀ ⦃T⦄, OK K b T → P T = Q T) :
    IsXP τ K b s Q where
  qt := h.qt
  colors := h.colors
  sub := h.sub
  «on» := fun _ g => e g ▸ h.on g
  split := by
    intro U V g d
    rw [← e g, ← e g.left]
    exact h.split g d

lemma block (h : IsXP τ K b s P) (hb : b ⊆ b') :
    IsXP τ K b' s P where
  qt := h.qt
  colors := h.colors
  sub := h.sub.trans hb
  «on» _ g := h.on (g.weaken hb)
  split _ _ g := h.split (g.weaken hb)

lemma fewer (h : IsXP τ K b s P) (hK : K' ⊆ K) (hc : Colors K' s) :
    IsXP τ K' b s P where
  qt := h.qt
  colors := hc
  sub := h.sub
  «on» _ g := h.on (g.more hK)
  split _ _ g := h.split (g.more hK)

lemma zero (qt : QT τ) (hc : Colors K s) (hb : s ⊆ b) :
    IsXP τ K b s 0 where
  qt := qt
  colors := hc
  sub := hb
  «on» _ _ := .zero
  split _ _ _ _ := .zero_left

lemma add (h : IsXP τ K b s P) (k : IsXP τ K b s Q) :
    IsXP τ K b s (P + Q) where
  qt := h.qt
  colors := h.colors
  sub := h.sub
  «on» _ g := (h.on g).add (k.on g)
  split _ _ g d := (h.split g d).add_left (k.split g d)

lemma smul (h : IsXP τ K b s P) (r : ℝ) : IsXP τ K b s (r • P) where
  qt := h.qt
  colors := h.colors
  sub := h.sub
  «on» _ g := (h.on g).smul r
  split _ _ g d := (h.split g d).smul_left r

lemma neg (h : IsXP τ K b s P) : IsXP τ K b s (-P) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma sub_family (h : IsXP τ K b s P) (k : IsXP τ K b s Q) :
    IsXP τ K b s (P - Q) :=
  sub_eq_add_neg P Q ▸ h.add k.neg

lemma op (h : IsXP τ K b s P) {a : Op} (ha : a.On s) :
    IsXP τ K b s (a • P) where
  qt := h.qt
  colors := h.colors
  sub := h.sub
  «on» _ g := (h.on g).op a
  split _ _ g d := (h.split g d).op_left (ha.mono Finset.subset_union_left)

lemma adjoin (h : IsXP τ K b s P) (g : OK K b T) :
    IsXP τ K (b ∪ axes T) (s ∪ axes T) (adjoin P T) where
  qt := h.qt
  colors := colors_union.mpr ⟨h.colors, g.colors⟩
  sub := Finset.union_subset_union h.sub Finset.Subset.rfl
  «on» _ gv := by
    simpa only [EP.adjoin, axes_union, Finset.union_assoc] using h.on (g.adjoin gv)
  split U V guv d := by
    have d' := (ok_union_adjoin.mpr ⟨g, guv.right⟩).2
    have g' : OK K b (T ∪ U ∪ V) := by rw [Finset.union_assoc]; exact g.adjoin guv
    simpa only [EP.adjoin, axes_union, Finset.union_assoc] using
      h.split g' (Finset.disjoint_union_left.mpr ⟨d', d⟩)

lemma insert (h : IsXP τ K b s P) (g : OK K b {t}) :
    IsXP τ K (b ∪ t.scope) (s ∪ t.scope) (fun T => P (insert t T)) := by
  have hh := h.adjoin g
  unfold EP.adjoin at hh
  simpa only [axes_singleton, Finset.singleton_union] using hh

lemma cut (h : IsXP τ K b s P) (hs : s' ⊆ s) :
    IsXP τ K b s' (fun T => cut (s' ∪ axes T) (P T)) where
  qt := h.qt
  colors := h.colors.mono hs
  sub := hs.trans h.sub
  «on» _ _ := cut_on _ _
  split _ _ g d := by
    rw [axes_union, ← Finset.union_assoc]
    exact (h.split g d).cut_left (Finset.union_subset_union hs Finset.Subset.rfl)

end IsXP

lemma QT.isXP (h : QT τ) (K : Set Color) (b : Scope) : IsXP τ K b ∅ τ where
  qt := h
  colors := by simp [Colors]
  sub := Finset.empty_subset b
  «on» _ g := by rw [Finset.empty_union]; exact h.on g.bunch
  split _ _ g d := by rw [Finset.empty_union]; exact h.split g.bunch d

lemma QT.xp (h : QT τ) : XP τ ∅ τ := h.isXP _ _

lemma QT.xp_adjoin (h : QT τ) (g : Bunch T) :
    XP τ (axes T) (adjoin τ T) := by
  simpa using h.xp.adjoin (ok_univ.mpr ⟨g, by simp⟩)

lemma QT.xp_insert (h : QT τ) (t : Test) :
    XP τ t.scope (fun T => τ (insert t T)) := by
  simpa using h.xp.insert (t := t) (ok_singleton.mpr ⟨by simp, .univ _⟩)

/-! ## Substitution -/

variable {A : Width}

lemma projW_disj_union (d : Disjoint s s') :
    projW (s ∪ s') = projW s + projW s' := by
  ext1 i j
  rw [FMat.add_apply, proj_apply, proj_apply, proj_apply]
  by_cases hi : i ∈ s
  · simp [hi, Finset.disjoint_left.mp d hi]
  · simp [hi]

lemma on_add_projW (h : A.On s s') (m : Scope) :
    (A + projW m).On (s ∪ m) (s' ∪ m) :=
  (h.mono Finset.subset_union_left Finset.subset_union_left).add
    (On.mono In.proj Finset.subset_union_right Finset.subset_union_right)

lemma realSubst_add_projW (ha : RealSubst A) (hs : A.Rows s) {m : Scope}
    (d : Disjoint s m) : RealSubst (A + projW m) :=
  ha.add_disjoint .proj hs In.proj.1 d

/-- Substitute across all extensions, leaving the fresh tests alone. -/
lemma IsXP.pre (h : IsXP τ K b s P) (ha : RealSubst A) (hs : A.On s' s)
    (hb : s' ⊆ b) (hc : Colors K s') :
    IsXP τ K b s' (fun T => pre (A + projW (axes T)) (P T)) where
  qt := h.qt
  colors := hc
  sub := hb
  «on» _ g :=
    pre_on (realSubst_add_projW ha hs.1 (g.disj.mono_left hb)) (on_add_projW hs _).1 _
  split U V g d := by
    have d₁ := g.bunch.disj_axes d
    have d₂ := g.left.disj.mono_left hb
    have d₃ := g.right.disj.mono_left hb
    have sp := (h.split g d).pre (realSubst_add_projW ha hs.1 d₂) .proj (on_add_projW hs _)
      In.proj (Finset.disjoint_union_left.mpr ⟨d₃, d₁⟩)
    rw [axes_union, projW_disj_union d₁, ← add_assoc]
    rwa [pre_projW, (h.qt.on g.right.bunch).cut] at sp

/-! ## Linearity of H -/

@[expose] def HL (s : Scope) (W : Width) : Family →ₗ[ℝ] QPair where
  toFun P := H s P W
  map_add' P Q := by
    let p (R : Family) := fun t => R {t}
    change readH s (p P + p Q) W = _
    rw [map_add]; rfl
  map_smul' r P := by
    let p (R : Family) := fun t => R {t}
    change readH s (r • p P) W = _
    rw [map_smul]; rfl

@[simp] lemma HL_apply (s : Scope) (W : Width) (P : Family) : HL s W P = H s P W := rfl

@[simp] lemma H_zero (s : Scope) (W : Width) : H s 0 W = 0 :=
  (HL s W).map_zero

lemma H_add (s : Scope) (P Q : Family) (W : Width) :
    H s (P + Q) W = H s P W + H s Q W :=
  (HL s W).map_add P Q

lemma H_smul (s : Scope) (r : ℝ) (P : Family) (W : Width) :
    H s (r • P) W = r • H s P W :=
  (HL s W).map_smul _ _

lemma H_congr (h : ∀ t, P {t} = Q {t}) (s : Scope) : H s P = H s Q :=
  congrArg (readH s) (funext h)

end
end OAI.NumberTheory.BSD.EP
