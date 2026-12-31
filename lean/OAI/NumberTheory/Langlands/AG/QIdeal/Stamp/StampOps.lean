module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.Regular
public import OAI.NumberTheory.Langlands.AG.QIdeal.Ops
public import OAI.NumberTheory.Langlands.AG.LinePic
public import OAI.NumberTheory.Langlands.AG.QC.Line.Eval
public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec
import OAI.NumberTheory.Langlands.AG.SpaceResidue
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Products of stamps. Stamp from a line section -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QIdeal.Stamp

open CategoryTheory Space QC

variable {k : Type} [CommRing k] {X Y : Space k}
variable {A : CommAlgCat.{0} k} {x : X A}

def mul (s t : Stamp X) : Stamp X where
  L := s.L.mul t.L
  e := tensorHom s.e t.e ≫ (tensorLid _).hom

@[simp] lemma L_mul (s t : Stamp X) : (s.mul t).L = s.L.mul t.L := rfl

@[simp] lemma pull_mul (s t : Stamp X) (f : Y ⟶ X) :
    (s.mul t).pull f = (s.pull f).mul (t.pull f) := rfl

lemma app_vec_mul (s t : Stamp X) (b : s.L.Frame x) (c : t.L.Frame x) :
    (s.mul t).e.app x (b.mul c).vec = (s.e.app x b.vec : A) * t.e.app x c.vec := by
  rw [Line.Frame.vec_mul]
  rfl

open scoped TensorProduct
lemma app_tmul (s t : Stamp X) (b : s.L.sheaf.obj x) (c : t.L.sheaf.obj x) :
    (s.mul t).e.app x (b ⊗ₜ c) = (s.e.app x b : A) * t.e.app x c := rfl

@[simp] lemma ideal_mul (s t : Stamp X) : (s.mul t).ideal = s.ideal * t.ideal := by
  refine QIdeal.ext fun x => ?_
  rw [QIdeal.val_mul]
  apply le_antisymm
  · rintro _ ⟨m, rfl⟩
    induction m using tensor_induction with
    | zero => erw [map_zero ((s.mul t).e.appL x)]; exact zero_mem _
    | add _ _ h k => erw [map_add ((s.mul t).e.appL x)]; exact add_mem h k
    | tmul b c =>
      erw [QC.Hom.appL_apply, app_tmul]
      exact Ideal.mul_mem_mul ⟨b, rfl⟩ ⟨c, rfl⟩
  · rw [Ideal.mul_le]
    rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    exact ⟨b ⊗ₜ c, rfl⟩

def one (X : Space k) : Stamp X := ⟨.one _, 𝟙 _⟩

@[simp] lemma L_one : (one X).L = .one _ := rfl

@[simp] lemma pull_one (f : Y ⟶ X) : (one X).pull f = one Y := rfl

@[simp] lemma ideal_one : (one X).ideal = ⊤ :=
  imageIdeal_eq_top.mpr (fun _ _ x => ⟨x,rfl⟩)

lemma regular_one : (one X).Regular where
  mono := inferInstanceAs (Mono (𝟙 _))
  factor f _ := ⟨f,rfl⟩
  detect _ h := imageIdeal_eq_top.mp (h.trans ideal_one)

lemma cls_eq_zero (s : Stamp X) (h : s.ideal = ⊤) : s.L.cls = 0 :=
  Line.cls_eq (regular_one.iso (h.trans ideal_one.symm))

lemma pull_cls_eq_zero (s : Stamp X) (f : Y ⟶ X) (h : Set.range (ptMap f) ⊆ s.ideal.good) :
    Pic.pull f s.L.cls = 0 :=
  (s.pull f).cls_eq_zero ((QIdeal.pull_eq_top _).mpr h)

def pow (s : Stamp X) : ℕ → Stamp X
  | 0 => one _
  | n+1 => (pow s n).mul s

@[simp] lemma ideal_pow (s : Stamp X) (n : ℕ) : (s.pow n).ideal = s.ideal ^ n := by
  induction n with
  | zero => rw [pow, ideal_one, pow_zero]; rfl
  | succ n ih => rw [pow, ideal_mul, ih, pow_succ]

@[simp] lemma cls_pow (s : Stamp X) (n : ℕ) : (s.pow n).L.cls = n • s.L.cls := by
  induction n <;> simp [pow, add_smul, *]

@[simp] lemma pull_pow (s : Stamp X) (n : ℕ) (f : Y ⟶ X) :
    (s.pow n).pull f = (s.pull f).pow n := by
  induction n <;> simp [pow, *]

variable (L : Line X) (s : L.sheaf.Sec)

def ofSec : Stamp X where
  L := L.dual
  e := s.right _ ≫ L.eval

@[simp] lemma L_ofSec : (ofSec L s).L = L.dual := rfl

lemma pull_ofSec (f : Y ⟶ X) :
    (ofSec L s).pull f = ofSec (L.pull f) (s.pull f) := rfl

lemma app_ofSec (v : L.dual.sheaf.obj x) :
    (ofSec L s).e.app x v = happ (E := L.bund) v (s.eval x) := rfl

lemma app_ofSec_vec (b : L.Frame x) :
    (ofSec L s).e.app x b.dual.vec = b.coeff (s.eval x) :=
  b.happ_vec_dual _

lemma val_ofSec (b : L.Frame x) :
    (ofSec L s).ideal.val x = Ideal.span {b.coeff (s.eval x)} := by
  rw [(ofSec L s).val_frame b.dual]
  exact congrArg (fun y : A => Ideal.span {y}) (app_ofSec_vec L s b)

@[simp] lemma good_ofSec : (ofSec L s).ideal.good = s.nonvanishing := by
  ext p
  induction p using Pt.inductionField with
  | point _ x =>
    obtain ⟨b⟩ := Line.Frame.nonempty L x
    rw [QIdeal.mem_good, val_ofSec L s b, Ideal.span_singleton_le_iff_mem,
      Sec.point_mem_nonvanishing_frame s b]

lemma val_ofSec_bot :
    (ofSec L s).ideal.val x = ⊥ ↔ s.eval x = 0 := by
  constructor
  · intro h
    by_contra hn
    have := (L.isLine x).toFiniteProjective.projective
    obtain ⟨t, ht⟩ := Module.Projective.exists_dual_ne_zero A hn
    exact ht (show t (s.eval x) ∈ (⊥ : Ideal A) from h ▸ ⟨t,rfl⟩)
  · intro h
    apply bot_unique
    rintro _ ⟨t, rfl⟩
    let f : _ →ₗ[A] A := show Module.Dual A (L.sheaf.obj x) from t
    change f (s.eval x) = 0
    rw [h, map_zero]

lemma val_bot (t : Stamp X) : t.ideal.val x = ⊥ ↔ t.sec.eval x = 0 := by
  change (t.e.appL x).range = ⊥ ↔ t.e.appL x = 0
  exact LinearMap.range_eq_bot

end OAI.NumberTheory.Langlands.AG.QIdeal.Stamp
