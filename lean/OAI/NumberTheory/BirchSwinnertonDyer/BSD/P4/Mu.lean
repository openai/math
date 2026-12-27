module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Minus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd.Unary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd.Dual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coefficient

/-!
# Negative leg twist (Ribbon operations)

`mu` is the Wide morphism paying back the extra leg.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Wrd
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


private theorem pay_pair {I : Type} {u : I → ℝ}
    {q r} (hq : Lin u q) (hr : Lin u r)
    (h : ∀ i, q i ≤ r i) :
    UnaryCtrl u (fun i => Leg.tpair () (r i) (q i)) (fun _ => 1) (fun _ => Matrix.of (fun _ _ => 1)) := by
  have cut := (UnaryCtrl.one (.ins (.minus Primary.tate) (fun _ => ()) hr)).tensor
    (UnaryCtrl.cutoff (l := .plus Primary.tate) hq hr h)
  have pay := cut.mul (.ev (.ins (.plus Primary.tate) (fun _ => ()) hr))
  refine pay.congr fun _ => ?_
  erw [Matrix.one_kronecker_one, Matrix.mul_one]
  ext _ ⟨c,d⟩
  simp
  rfl

theorem UnaryCtrl.plate {I : Type} {u : I → ℝ}
    {q r} (hq : Lin u q) (hr : Lin u r)
    (h : ∀ i, q i ≤ r i) (n : ℕ) :
    UnaryCtrl u (fun i => Leg.plate () (q i) (r i) n) (fun _ => 1) (fun _ => Matrix.of (fun _ _ => 1)) := by
  induction n with
  | zero =>
    refine (UnaryCtrl.one (.const u 1)).congr fun _ => ?_
    ext ⟨⟩ ⟨⟩
    exact Matrix.one_apply_eq _
  | succ n ih =>
    have net := ih.tensor (pay_pair hq hr h)
    refine (net.mul (.weave net.tgt ih.tgt (fun _ => .rUnit _))).congr fun _ => ?_
    erw [WW.Weave.mat_mul, WW.Weave.e_rUnit]
    ext _ ⟨_,_⟩
    simp

theorem UnaryCtrl.mu {I : Type} {u : I → ℝ}
    {x : I → Wrd Unit} (hx : WrdCtrl u x) {q r} (hq : Lin u q) (hr : Lin u r)
    (h : ∀ i, q i ≤ r i) (n : ℕ) :
    UnaryCtrl u (fun i => (x i).minus () (q i) (r i) n) x (fun i => (x i).muMat () (q i) (r i) n) := by
  have net := (UnaryCtrl.one hx).tensor (UnaryCtrl.plate hq hr h n)
  refine (net.mul (.weave net.tgt hx (fun _ => .rUnit _))).congr fun i => ?_
  erw [WW.Weave.mat_mul, WW.Weave.e_rUnit]
  ext a ⟨b,c⟩
  simp [Matrix.one_apply]
  rfl

theorem Unary.mu (x : Wrd Unit) {q r : ℝ} (h : q ≤ r) (n : ℕ) :
    Unary (x.minus () q r n) x (x.muMat () q r n) :=
  (UnaryCtrl.mu (.const (0 : Unit → ℝ) x) (.const _ q) (.const _ r) (fun _ => h) n).unary ()

end BSD.P4.Wrd

namespace BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory
open P2

variable (X : Ribbon) (q r : ℝ) (n : ℕ)

/-- Twist negatively by n copies of an interval `[q,r)`. -/
@[instance_reducible]
def minus : Ribbon := X.tag (X.coeff.minus () q r n)

@[simp] theorem star_minus : (X.minus q r n).star = X.star := rfl
@[simp] theorem base_minus : (X.minus q r n).base = X.base := rfl
@[simp] theorem scale_minus : (X.minus q r n).scale = X.scale := rfl
@[simp] theorem coeff_minus : (X.minus q r n).coeff = X.coeff.minus () q r n := rfl
@[simp] theorem width_minus : (X.minus q r n).width = X.width := rfl
@[simp] theorem live_minus : (X.minus q r n).live = X.live := rfl
@[simp] theorem support_minus : (X.minus q r n).support = X.support := rfl
@[simp] theorem word_minus : (X.minus q r n).word = X.word.minus X.star.root q r n := by
  exact WW.minus_reaxis ..

variable {X}

@[simp] theorem good_minus {d s} : (X.minus q r n).Good d s ↔ X.Good d s :=
  good_tag _

theorem Good.minus {d s} (h : X.Good d s) (q r n) : (X.minus q r n).Good d s := h.tag _

variable (X) (C : Context)

@[simp] theorem axes_minus : (X.minus q r n).axes C = X.axes C := rfl

@[simp] theorem margin_minus :
    (X.minus q r n).margin C =
    X.margin C + (Leg.plate () q r n).margin C.model.cost () := rfl

theorem margin_le_minus : X.margin C ≤ (X.minus q r n).margin C := by
  rw [margin_minus]; exact le_add_of_nonneg_right (margin_nonneg (X.tag _) C)

theorem buffer_minus : (X.minus q r n).buffer = X.buffer := by
  rfl

theorem ceil_le_minus : X.ceil C ≤ (X.minus q r n).ceil C :=
  sub_le_sub (add_le_add (margin_le_minus ..) le_rfl) le_rfl

variable {X q r n C}

theorem high_of_minus {a} (h : ((X.minus q r n).wide C).High a) :
    (X.wide C).High a :=
  le_trans (X.ceil_le_minus q r n C) h

variable {Y : Ribbon}

open P3.Stars in
theorem Switch.minus (s : Switch X Y) (e : X.star.root = Y.star.root) (q r n) :
    Switch (X.minus q r n) (Y.minus q r n) :=
  .tag s.star s.base (.mul s.coeff ((Aster.switch_same e).mpr (Wrd.rise_refl _)))

theorem Reset.minus {v} (s : Reset X Y v) (q r n) :
    Reset (X.minus q r n) (Y.minus q r n) v := by
  have e := s.tag (X.coeff.minus () q r n)
  rw [Ribbon.minus, Ribbon.minus, ← s.coeff]; exact e

theorem Restrict.minus (s : Restrict X Y) (q r n) :
    Restrict (X.minus q r n) (Y.minus q r n) := by
  rw [Ribbon.minus, Ribbon.minus, ← s.coeff]; exact s.tag _

def mu (X : Ribbon) (C : Context) (q r : ℝ) (n : ℕ) :
    (X.minus q r n).wide C ⟶ X.wide C :=
  arrow C _ X (X.coeff.muMat () q r n)

private theorem mu_impl (v : X.Valid C) (h : q ≤ r) (n : ℕ) :
    Has C (X.minus q r n) X (X.coeff.muMat () q r n) ∧ (X.mu C q r n).Fits 1 := by
  exact ⟨unary_has v (.mu X.coeff h n) (WW.muMat_equivariant _ _ _ _ n),
    unary_arrow_fits v (.mu X.coeff h n) (WW.muMat_equivariant _ _ _ _ n)⟩

theorem mu_has (v : X.Valid C) (h : q ≤ r) (n : ℕ) :
    Has C (X.minus q r n) X (X.coeff.muMat () q r n) :=
  (mu_impl v h n).1

theorem mu_fits (v : X.Valid C) (h : q ≤ r) (n : ℕ) : (X.mu C q r n).Fits 1 :=
  (mu_impl v h n).2

theorem mu_writes (v : X.Valid C) (h : q ≤ r) (n : ℕ) :
    Writes (X.mu C q r n) (signal (X.minus q r n) X (X.coeff.muMat () q r n)) :=
  (mu_has v h n).writes

/-- Compatibility with basic horizontal operations. -/
theorem mu_res (h : q ≤ r) (l : Link C X Y)
    (m : Link C (X.minus q r n) (Y.minus q r n)) :
    X.mu C q r n ≫ res C X Y =
    res C (X.minus q r n) (Y.minus q r n) ≫ Y.mu C q r n := by
  symm
  apply m.naturality l (mu_has l.src h n) (mu_has l.tgt h n)
  change HEq (WW.eraseMat n X.coeff.ι) (WW.eraseMat n Y.coeff.ι)
  rw [l.shape]

open scoped Kronecker in
theorem mu_arrow (h : q ≤ r) (f : Msg X Y) (a : Has C X Y f)
    (b : Has C (X.minus q r n) (Y.minus q r n)
      (f ⊗ₖ (1 : Matrix (Leg.wafer n) (Leg.wafer n) ℤ))) :
    X.mu C q r n ≫ arrow C X Y f =
    arrow C (X.minus q r n) (Y.minus q r n)
      (f ⊗ₖ (1 : Matrix (Leg.wafer n) (Leg.wafer n) ℤ)) ≫ Y.mu C q r n :=
  (mu_has a.src h n).comm a b (mu_has a.tgt h n) (WW.eraseMat_comm_int n f)

end BSD.P4.Ribbon

namespace BSD.P4

open _root_.CategoryTheory CategoryTheory
open scoped Kronecker

variable {q r : ℝ}

private theorem thinner (h : q ≤ r) (n : ℕ) :
    Wrd.Unary (Leg.plate () q r (n+1)) (Leg.plate () q r n) (Matrix.of (fun _ _ => 1)) := by
  have pay := (Wrd.pay_pair (.const (0 : Unit → ℝ) q) (.const _ r) (fun _ => h)).unary ()
  have t := ((Wrd.Unary.one (Leg.plate () q r n)).tensor pay).mul (.weave (.rUnit _))
  rw [Leg.plate_succ]
  convert t using 1
  erw [WW.Weave.mat_mul, WW.Weave.e_rUnit]
  ext a ⟨b,c⟩
  simp [Matrix.one_apply, Subsingleton.elim a b]
  rfl

private theorem thinner_eq (n : ℕ) :
    (Leg.plate () q r (n+1)).coeff.IsEquivariant (Leg.plate () q r n).coeff
      (Matrix.of (fun _ _ => 1)) := by
  intro p g
  rw [WW.act_plate, WW.act_plate, Matrix.one_mul, Matrix.mul_one]

private theorem peel_eq (α : Type) [Fintype α] [DecidableEq α] (m n : ℕ) :
    WW.eraseMat m α * ((1 : Matrix α α ℤ) ⊗ₖ Matrix.of (fun _ _ => 1)) = WW.eraseMat n α := by
  ext a ⟨b,c⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type]
  exact Matrix.one_apply

namespace Ribbon

lemma mu_factor {C : Context} {X : Ribbon} (v : X.Valid C) (h : q ≤ r) {m n : ℕ} (le : m ≤ n) :
    ∃ g, X.mu C q r n = g ≫ X.mu C q r m := by
  induction n, le using Nat.le_induction with
  | base => exact ⟨𝟙 _, (Category.id_comp _).symm⟩
  | succ n _ ih =>
    let D : (X.minus q r (n+1)).Msg (X.minus q r n) :=
      (1 : Matrix X.coeff.ι X.coeff.ι ℤ) ⊗ₖ (Matrix.of (fun _ _ => 1) :
        Matrix (Leg.wafer n) (Leg.wafer (n+1)) ℤ)
    have d : Has C (X.minus q r (n+1)) (X.minus q r n) D :=
      unary_has v ((Wrd.Unary.one X.coeff).tensor (thinner h n))
        ((Coeff.Hom.isEquivariant (𝟙 X.coeff.coeff)).tensor (thinner_eq n))
    obtain ⟨g,e⟩ := ih
    refine ⟨arrow C _ (X.minus q r n) D ≫ g, ?_⟩
    rw [Category.assoc, ← e]
    exact ((d.comp (mu_has v h n)).trans (congrArg (arrow C _ X) (peel_eq _ _ _))).symm

end Ribbon

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
