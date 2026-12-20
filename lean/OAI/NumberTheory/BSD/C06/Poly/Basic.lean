module

public import OAI.NumberTheory.BSD.C06.Poly.Defs
public import OAI.NumberTheory.BSD.AG.Widths.Sq
import OAI.NumberTheory.BSD.AG.Widths.Cross
import Mathlib.Tactic.Ring

/-!
# Basic operations on polynomials

* brackets
* support
* linearity and splitting
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.EP
public section

open scoped ComplexOrder
open FMat

variable {s t : Scope} {x y : MarkRow} {c : Color}
variable {U V W : Width} {P Q : Poly} {a b : Op}

/-! ## Square rows -/

lemma SqRow.of_realRow (hx : RealRow c x) : SqRow x :=
  .inl ⟨_, hx⟩

lemma SqRow.axis (i : Axis) : SqRow i.row :=
  .inr ⟨i, 1, (one_smul ℂ _).symm⟩

lemma _root_.OAI.NumberTheory.BSD.Axis.sqRow (i : Axis) : SqRow i.row := .axis i
lemma _root_.OAI.NumberTheory.BSD.RealRow.sqRow (hx : RealRow c x) : SqRow x := .of_realRow hx

lemma square_complex_smul (z : ℂ) (x : MarkRow) :
    outer (z • x) = Complex.normSq z • outer x := by
  ext1 i j
  simp only [FMat.smul_apply, outer_apply, Finsupp.smul_apply, smul_eq_mul, star_mul, Complex.real_smul,
    ← Complex.mul_conj, Complex.star_def]
  ring

lemma square_smul (r : ℝ) (x : MarkRow) : outer (r • x) = r^2 • outer x := by
  rw [← Complex.coe_smul, square_complex_smul]
  simp [sq]

lemma SqRow.realWidth (hx : SqRow x) : RealWidth (outer x) := by
  rcases hx with ⟨_, hx⟩ | ⟨i, z, rfl⟩
  · exact hx.outer
  rw [square_complex_smul]
  change RealWidth (_ • i.sq)
  conv => arg 1; rw [← i.realWidth.projectWidth_eq, ← map_smul]
  exact realWidth_projectWidth _

/-! ## Bracket syntax -/

lemma u_add (x y : MarkRow) : u (x+y) = u x + u y - e x y := by
  rw [u, outer_add, map_add, map_add, e, sub_neg_eq_add]; rfl

lemma u_sub (x y : MarkRow) : u (x-y) = u x + u y + e x y := by
  rw [u, outer_sub, map_sub, map_add, e, ← sub_eq_add_neg]; rfl

lemma u_smul (r : ℝ) (x : MarkRow) : u (r • x) = r^2 • u x := by
  rw [u, square_smul, map_smul]; rfl

lemma u_complex_smul (z : ℂ) (x : MarkRow) : u (z • x) = Complex.normSq z • u x := by
  rw [u, square_complex_smul, map_smul]; rfl

@[simp] lemma u_neg (x : MarkRow) : u (-x) = u x := by simpa using u_smul (-1) x

@[simp] lemma u_zero : u 0 = 0 := by simpa using u_smul 0 0

lemma e_comm (x y : MarkRow) : e x y = e y x := by rw [e, crossW_comm]; rfl

lemma e_self (x : MarkRow) : e x x = -2 * u x := by
  rw [e, crossW_self, two_smul, map_add, neg_mul, two_mul]; rfl

lemma e_add_left (x y z : MarkRow) : e (x+y) z = e x z + e y z := by
  simp only [e, crossW_add_left, map_add, neg_add]

lemma e_add_right (x y z : MarkRow) : e x (y+z) = e x y + e x z := by
  rw [e_comm, e_add_left, e_comm y, e_comm z]

lemma e_smul_left (r : ℝ) (x y : MarkRow) : e (r • x) y = r • e x y := by
  rw [e, e, crossW_smul_left, map_smul, smul_neg]

lemma e_smul_right (x : MarkRow) (r : ℝ) (y : MarkRow) : e x (r • y) = r • e x y := by
  rw [e_comm, e_smul_left, e_comm]

lemma e_slide (z : ℂ) (x y : MarkRow) : e (z • x) y = e x (star z • y) := by
  rw [e, crossW_smul_left_eq_right]; rfl

@[expose] def eL : MarkRow →ₗ[ℝ] MarkRow →ₗ[ℝ] Op :=
  LinearMap.mk₂ ℝ e e_add_left e_smul_left e_add_right (fun r x y => e_smul_right x r y)

@[simp] lemma eL_apply (x y : MarkRow) : eL x y = e x y := rfl

@[simp] lemma e_zero_left (x : MarkRow) : e 0 x = 0 := map_zero (eL.flip x)
@[simp] lemma e_zero_right (x : MarkRow) : e x 0 = 0 := map_zero (eL x)

@[simp] lemma e_neg_left (x y : MarkRow) : e (-x) y = -e x y := map_neg (eL.flip y) x
@[simp] lemma e_neg_right (x y : MarkRow) : e x (-y) = -e x y := map_neg (eL x) y

lemma e_sub_left (x y z : MarkRow) : e (x-y) z = e x z - e y z :=
  map_sub (eL.flip z) x y

lemma e_sub_right (x y z : MarkRow) : e x (y-z) = e x y - e x z :=
  map_sub (eL x) y z

lemma e_sum_left {ι : Type*} (s : Finset ι) (x : ι → MarkRow) (y : MarkRow) :
    e (∑ i ∈ s, x i) y = ∑ i ∈ s, e (x i) y :=
  map_sum (eL.flip y) x s

lemma e_sum_right {ι : Type*} (s : Finset ι) (x : MarkRow) (y : ι → MarkRow) :
    e x (∑ i ∈ s, y i) = ∑ i ∈ s, e x (y i) :=
  map_sum (eL x) y s

/-! ## Evaluation -/

lemma Poly.eq_of_project (P : Poly) (h : projectWidth U = projectWidth V) :
    P U = P V :=
  (P.project U).symm.trans ((congrArg P.toFun h).trans (P.project V))

lemma Poly.project_add (P : Poly) (U V : Width) : P (projectWidth U + V) = P (U + V) := by
  apply P.eq_of_project
  rw [map_add, map_add, projectWidth_projectWidth]

lemma Poly.add_project (P : Poly) (U V : Width) : P (U + projectWidth V) = P (U + V) := by
  rw [add_comm, P.project_add, add_comm]

@[simp] lemma shift_project (W : Width) : shift (projectWidth W) = shift W := by
  ext P V
  rw [shift_apply, shift_apply, Poly.project_add]

lemma shift_apply' (W : Width) (P : Poly) (V : Width) : (shift W • P) V = P (V + W) := by
  rw [shift_apply, add_comm]

lemma Op.ext_zero (h : ∀ P : Poly, (a • P) 0 = (b • P) 0) : a = b := by
  ext P W
  simpa only [smul_comm a, smul_comm b, shift_apply, add_zero]
    using h (shift W • P)

@[simp] lemma shift_one (W : Width) : shift W • (1 : Poly) = 1 := by
  ext V
  rw [shift_apply, Poly.one_apply, Poly.one_apply]

lemma shift_sum {ι : Type*} (s : Finset ι) (W : ι → Width) :
    shift (∑ i ∈ s, W i) = ∏ i ∈ s, shift (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, shift_add, ih, Finset.prod_insert h]

/-! ## Support -/

namespace Poly.On

lemma congr (h : P.On s) (he : U.restrict s s = V.restrict s s) : P U = P V := by
  rw [← h U, he, h V]

lemma eq (h : P.On s) (he : ∀ i ∈ s, ∀ j ∈ s, U i j = V i j) : P U = P V := by
  apply h.congr
  ext1 i j
  rw [restrict_apply, restrict_apply]
  split
  · rename_i hij; exact he i hij.1 j hij.2
  · rfl

lemma ext (h : P.On s) (g : Q.On s)
    (he : ∀ ⦃W : Width⦄, W.In s → P W = Q W) : P = Q :=
  Poly.ext fun W => by rw [← h W, ← g W, he .restrict]

lemma mono (h : P.On s) (hs : s ⊆ t) : P.On t := by
  intro W
  apply h.eq
  intro i hi j hj
  rw [restrict_apply, ite_eq_left ⟨hs hi, hs hj⟩]

lemma zero : (0 : Poly).On s := (space s).zero_mem

lemma one : (1 : Poly).On s := by
  intro W
  rw [Poly.one_apply, Poly.one_apply]

lemma add (h : P.On s) (g : Q.On s) : (P+Q).On s := (space s).add_mem h g

lemma neg (h : P.On s) : (-P).On s := (space s).neg_mem h

lemma sub (h : P.On s) (g : Q.On s) : (P-Q).On s := (space s).sub_mem h g

lemma smul (h : P.On s) (r : ℝ) : (r • P).On s := (space s).smul_mem r h

lemma sum {ι : Type*} {u : Finset ι} {f : ι → Poly}
    (h : ∀ i ∈ u, (f i).On s) : (∑ i ∈ u, f i).On s := (space s).sum_mem h

lemma op (h : P.On s) (a : Op) : (a • P).On s := by
  induction a using Op.induction generalizing P with
  | mem W =>
    intro V
    rw [shift_apply, shift_apply]
    apply h.eq
    intro i hi j hj
    rw [FMat.add_apply, FMat.add_apply, restrict_apply, ite_eq_left ⟨hi, hj⟩]
  | algebraMap r => rw [algebraMap_smul]; exact h.smul r
  | add a b ha hb => rw [add_smul]; exact (ha h).add (hb h)
  | mul a b ha hb => rw [mul_smul]; exact ha (hb h)

lemma restrict_shift (h : P.On s) (W : Width) :
    shift (W.restrict s s) • P = shift W • P := by
  ext V
  rw [shift_apply, shift_apply]
  apply h.eq
  intro i hi j hj
  rw [FMat.add_apply, FMat.add_apply, restrict_apply, ite_eq_left ⟨hi, hj⟩]

end Poly.On

namespace Op

@[expose] def space (s : Scope) : Subalgebra ℝ Op :=
  Algebra.adjoin ℝ (shift '' {W : Width | W.In s})

@[simp] lemma mem_space : a ∈ space s ↔ a.On s := .rfl

namespace On

lemma shift (h : W.In s) : (shift W).On s :=
  Algebra.subset_adjoin ⟨W, h, rfl⟩

lemma mono (h : a.On s) (hs : s ⊆ t) : a.On t :=
  Algebra.adjoin_mono (Set.image_mono (fun _ h => In.mono h hs)) h

lemma zero : (0 : Op).On s := (space s).zero_mem

lemma one : (1 : Op).On s := (space s).one_mem

lemma algebraMap (r : ℝ) : (algebraMap ℝ Op r).On s := (space s).algebraMap_mem r

lemma ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Op).On s := ofNat_mem (space s) n

lemma add (h : a.On s) (g : b.On s) : (a+b).On s := (space s).add_mem h g

lemma neg (h : a.On s) : (-a).On s := (space s).neg_mem h

lemma sub (h : a.On s) (g : b.On s) : (a-b).On s := (space s).sub_mem h g

lemma smul (h : a.On s) (r : ℝ) : (r • a).On s := (space s).smul_mem h r

lemma mul (h : a.On s) (g : b.On s) : (a*b).On s := (space s).mul_mem h g

lemma pow (h : a.On s) (n : ℕ) : (a^n).On s := (space s).pow_mem h n

lemma sum {ι : Type*} {u : Finset ι} {f : ι → Op}
    (h : ∀ i ∈ u, (f i).On s) : (∑ i ∈ u, f i).On s := (space s).sum_mem h

lemma prod {ι : Type*} {u : Finset ι} {f : ι → Op}
    (h : ∀ i ∈ u, (f i).On s) : (∏ i ∈ u, f i).On s := (space s).prod_mem h

end On

lemma on_iff_span :
    a.On s ↔ a ∈ Submodule.span ℝ (shift '' {W : Width | W.In s}) := by
  let m : Submonoid Op := {
    carrier := shift '' {W : Width | W.In s}
    one_mem' := ⟨0, In.zero, shift_zero⟩
    mul_mem' := by
      rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩
      exact ⟨_, In.add hU hV, shift_add _ _⟩
  }
  change a ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ (m : Set Op)) ↔ _
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]
  rfl

/-- Linear induction within scope. -/
@[elab_as_elim] lemma On.induction {motive : (a : Op) → a.On s → Prop} (h : a.On s)
    (shift : ∀ (W : Width) (hW : W.In s), motive (EP.shift W) (.shift hW))
    (zero : motive 0 .zero)
    (add : ∀ a b ha hb, motive a ha → motive b hb → motive (a+b) (ha.add hb))
    (smul : ∀ (r : ℝ) a ha, motive a ha → motive (r • a) (ha.smul r)) :
    motive a h :=
  Submodule.span_induction (p := fun a ha => motive a (on_iff_span.mpr ha))
    (by rintro _ ⟨W, hW, rfl⟩; exact shift W hW)
    zero
    (fun a b _ _ => add a b _ _)
    (fun r a _ => smul r a _)
    (on_iff_span.mp h)

lemma exists_on (a : Op) : ∃ s, a.On s := by
  induction a using Op.induction with
  | mem W =>
    obtain ⟨s, h⟩ := W.exists_in
    exact ⟨s, .shift h⟩
  | algebraMap r => exact ⟨∅, .algebraMap r⟩
  | add a b ha hb =>
    obtain ⟨s, ha⟩ := ha
    obtain ⟨t, hb⟩ := hb
    exact ⟨s ∪ t, (ha.mono Finset.subset_union_left).add (hb.mono Finset.subset_union_right)⟩
  | mul a b ha hb =>
    obtain ⟨s, ha⟩ := ha
    obtain ⟨t, hb⟩ := hb
    exact ⟨s ∪ t, (ha.mono Finset.subset_union_left).mul (hb.mono Finset.subset_union_right)⟩

@[elab_as_elim] lemma linear_induction {motive : Op → Prop} (a : Op)
    (shift : ∀ W, motive (shift W))
    (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (smul : ∀ (r : ℝ) a, motive a → motive (r • a)) : motive a := by
  obtain ⟨s, h⟩ := a.exists_on
  induction h using On.induction with
  | shift W _ => exact shift W
  | zero => exact zero
  | add a b _ _ ha hb => exact add a b ha hb
  | smul r a _ ha => exact smul r a ha

lemma On.congr_zero (ha : a.On s)
    (he : ∀ ⦃W : Width⦄, W.In s → P W = Q W) :
    (a • P) 0 = (a • Q) 0 := by
  induction ha using On.induction with
  | shift W hW => simpa only [shift_apply, add_zero] using he hW
  | zero => rw [zero_smul, zero_smul]
  | add a b _ _ ha hb => rw [add_smul, add_smul, Poly.add_apply, Poly.add_apply, ha, hb]
  | smul r a _ ha => rw [smul_assoc, smul_assoc, Poly.smul_apply, Poly.smul_apply, ha]

lemma On.congr (ha : a.On s)
    (he : ∀ ⦃W : Width⦄, W.In s → P (U + W) = Q (V + W)) :
    (a • P) U = (a • Q) V := by
  have eq := ha.congr_zero (P := EP.shift U • P) (Q := EP.shift V • Q)
    (by intro W hW; rw [shift_apply, shift_apply, he hW])
  rwa [smul_comm a, smul_comm a, shift_apply, shift_apply, add_zero, add_zero] at eq

end Op

/-! ## Splitting -/

namespace Split

variable {L R : Poly}

lemma symm (h : Split s t P L R) : Split t s P R L := by
  intro U V hU hV
  rw [add_comm, h hV hU, mul_comm]

lemma left (h : Split s t P L R) (hU : U.In s) : P U = L U * R 0 := by
  simpa only [add_zero] using h hU .zero

lemma right (h : Split s t P L R) (hV : V.In t) : P V = L 0 * R V := by
  simpa only [zero_add] using h .zero hV

lemma zero (h : Split s t P L R) : P 0 = L 0 * R 0 := h.left .zero

lemma mono {s' t'} (h : Split s t P L R) (hs : s' ⊆ s) (ht : t' ⊆ t) : Split s' t' P L R :=
  fun _ _ hU hV => h (In.mono hU hs) (In.mono hV ht)

lemma op_left (h : Split s t P L R) (ha : a.On s) : Split s t (a • P) (a • L) R := by
  intro U V hU hV
  calc
    _ = (a • R V • L) U := by
      apply ha.congr
      intro W hW
      rw [add_right_comm, h (In.add hU hW) hV, Poly.smul_apply, mul_comm]
    _ = _ := by rw [smul_comm a, Poly.smul_apply, mul_comm]

lemma op_right (h : Split s t P L R) (hb : b.On t) : Split s t (b • P) L (b • R) :=
  (h.symm.op_left hb).symm

lemma ops (h : Split s t P L R) (ha : a.On s) (hb : b.On t) :
    Split s t ((a * b) • P) (a • L) (b • R) := by
  rw [mul_smul]
  exact (h.op_right hb).op_left ha

lemma add_left (h : Split s t P L R) {L'} (g : Split s t Q L' R) :
    Split s t (P+Q) (L+L') R := by
  intro U V hU hV
  rw [Poly.add_apply, h hU hV, g hU hV, Poly.add_apply, add_mul]

lemma smul_left (h : Split s t P L R) (r : ℝ) : Split s t (r • P) (r • L) R := by
  intro U V hU hV
  rw [Poly.smul_apply, Poly.smul_apply, h hU hV, mul_assoc]

lemma zero_left : Split s t 0 0 R := by
  intro U V _ _
  rw [Poly.zero_apply, Poly.zero_apply, zero_mul]

lemma sum_left {ι : Type*} {u : Finset ι} {P L : ι → Poly}
    (h : ∀ i ∈ u, Split s t (P i) (L i) R) :
    Split s t (∑ i ∈ u, P i) (∑ i ∈ u, L i) R := by
  intro U V hU hV
  rw [Poly.sum_apply, Poly.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => h i hi hU hV

end Split

/-! ## Closed conditions -/

theorem isClosed_on (s : Scope) : IsClosed {P : Poly | P.On s} := by
  unfold Poly.On
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun W => isClosed_eq (Poly.continuous_eval _) (Poly.continuous_eval _)

theorem isClosed_nonneg (W : Width) : IsClosed {P : Poly | P.Nonneg W} := by
  unfold Poly.Nonneg
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun V => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const (Poly.continuous_eval _)

end
end OAI.NumberTheory.BSD.EP
