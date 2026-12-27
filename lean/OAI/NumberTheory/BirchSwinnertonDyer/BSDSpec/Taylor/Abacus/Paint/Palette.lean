module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl.Number

/-!
# Algebraic numbers with rationality test
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Paint
open FP Recovery.Model.Algebraic Impl
open scoped Classical

abbrev Bar := AlgebraicClosure ℚ
abbrev Stamp := ℕ × Table × Rows × Docket
abbrev Ink := Element

section
variable (d : Stamp)

def sound := NumberOK d.1 d.2.1 d.2.2.1 d.2.2.2
def rat := constV d.1 d.2.1
def same := EqV d.1
def add := addV d.1
def sub := subV d.1
def mul := mulV d.1 d.2.1
def home (x : Ink) := AllLt d.1 fun i => same d (row d.1 d.2.2.1 i x) x
def inverse (x y : Ink) : Prop :=
  ¬sound d ∨
  ((same d x (rat d 0) ∧ same d y (rat d 0)) ∨ same d (mul d x y) (rat d 1))

end

section
variable {α : Type} [Code α]
variable {d : α → Stamp}
variable {x y : α → Ink}
variable {q : α → ℚ}

@[fun_prop] lemma r_sound (hd : R d) :
    R (fun i => sound (d i)) := by
  unfold sound
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_rat (hd : R d) (hq : R q) :
    R (fun i => rat (d i) (q i)) := by
  unfold rat
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_same (hd : R d) (hx : R x) (hy : R y) :
    R (fun i => same (d i) (x i) (y i)) := by
  unfold same
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_add (hd : R d) (hx : R x) (hy : R y) :
    R (fun i => add (d i) (x i) (y i)) := by
  unfold add
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_sub (hd : R d) (hx : R x) (hy : R y) :
    R (fun i => sub (d i) (x i) (y i)) := by
  unfold sub
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_mul (hd : R d) (hx : R x) (hy : R y) :
    R (fun i => mul (d i) (x i) (y i)) := by
  unfold mul
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_home (hd : R d) (hx : R x) :
    R (fun i => home (d i) (x i)) := by
  unfold home
  with_reducible_and_instances fun_prop

@[fun_prop] lemma r_inverse (hd : R d) (hx : R x) (hy : R y) :
    R (fun i => inverse (d i) (x i) (y i)) := by
  unfold inverse
  with_reducible_and_instances fun_prop

end

structure Palette (d : Stamp) where
  ok : sound d
  val : Ink → Bar
  same_iff (x y) : same d x y ↔ val x = val y
  val_rat (q) : val (rat d q) = algebraMap ℚ Bar q
  val_add (x y) : val (add d x y) = val x + val y
  val_sub (x y) : val (sub d x y) = val x - val y
  val_mul (x y) : val (mul d x y) = val x * val y
  inv_range (x) : (val x)⁻¹ ∈ Set.range val
  home_iff (x) : home d x ↔ val x ∈ Set.range (algebraMap ℚ Bar)

variable {d : Stamp}

def ofField (ok : sound d)
    {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    (u : F →ₐ[ℚ] Bar)
    (b : Module.Basis (Fin d.1) ℚ F)
    (e : Fin d.1 ≃ Gal(F/ℚ))
    (fit : Fits b d.2.1) (act : RowFit b (fun i => (e i).toAlgHom) d.2.2.1) :
    Palette d where
  ok := ok
  val x := u (decode b x)
  same_iff x y := by rw [same,eqV_iff b]; exact u.injective.eq_iff.symm
  val_rat q := by rw [rat,fit.const,u.commutes]
  val_add x y := by rw [add,decode_addV,map_add]
  val_sub x y := by rw [sub,decode_subV,map_sub]
  val_mul x y := by rw [mul,fit.mul,map_mul]
  inv_range x := ⟨encode b (decode b x)⁻¹, by simp⟩
  home_iff x := by
    unfold home same
    rw [lt_fin]
    simp_rw [eqV_iff b]
    simp_rw [act _ x]
    change (∀ i, e i (decode b x) = decode b x) ↔ _
    trans ∀ g : Gal(F/ℚ), g (decode b x) = decode b x
    · rw [e.surjective.forall]
    rw [← IsGalois.mem_bot_iff_fixed,IntermediateField.mem_bot]
    apply exists_congr
    intro q
    rw [← u.commutes]
    exact u.injective.eq_iff.symm

lemma palette (ok : sound d) : Nonempty (Palette d) := by
  obtain ⟨F,_,_,gal,b,e,_,fit,act⟩ := NumberOK.sound ok
  exact ⟨ofField ok IsAlgClosed.lift b e fit act⟩

-- As for the analogous finite coverage in
-- the [certificate construction](../../../Recovery/Model/Algebraic/Impl/Construct.lean).
private lemma contains (k : Type) [Field k] [CharZero k]
    (s : Set (AlgebraicClosure k)) [Finite s] :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Algebra k F,
      FiniteDimensional k F ∧ IsGalois k F ∧
      ∃ u : F →ₐ[k] AlgebraicClosure k, s ⊆ Set.range u := by
  let K := FiniteGaloisIntermediateField.adjoin k s
  refine ⟨K,_,_,inferInstance,K.isGalois,K.toIntermediateField.val,fun x hx => ?_⟩
  exact ⟨⟨x,FiniteGaloisIntermediateField.subset_adjoin k s hx⟩,rfl⟩

lemma cover (s : Set Bar) (hs : s.Finite) :
    ∃ d, ∃ p : Palette d, s ⊆ Set.range p.val := by
  have := hs.to_subtype
  obtain ⟨F,_,A,h,g,u,hu⟩ := contains ℚ s
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  obtain rfl : A = DivisionRing.toRatAlgebra := Subsingleton.elim ..
  have := NumberField.of_module_finite ℚ F
  obtain ⟨n,t,r,m,ok,b,e,_,fit,act⟩ := number_complete F
  refine ⟨(n,t,r,m), ofField ok u b e fit act, hu.trans ?_⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨encode b x, congrArg u (decode_encode b x)⟩

lemma Palette.inverse_iff (p : Palette d) (x y) :
    inverse d x y ↔ p.val y = (p.val x)⁻¹ := by
  simp only [inverse,p.ok, not_true_eq_false, false_or, p.same_iff,p.val_mul,p.val_rat,
    map_zero,map_one]
  by_cases h : p.val x = 0
  · simp [h]
  simp only [h,false_and,false_or]
  rw [← one_div, eq_div_iff h, mul_comm]

lemma inverse_exists (d : Stamp) (x) : ∃ n, inverse d x (enum Ink n) := by
  by_cases ok : sound d
  · obtain ⟨p⟩ := palette ok
    obtain ⟨y,e⟩ := p.inv_range x
    obtain ⟨n,rfl⟩ := enum_surjective Ink y
    exact ⟨n,(p.inverse_iff ..).mpr e⟩
  · exact ⟨0,Or.inl ok⟩

def inv (d : Stamp) (x) := enum Ink (Nat.find (inverse_exists d x))

@[fun_prop] lemma r_inv {α : Type} [Code α] {d : α → Stamp} {x : α → Ink}
    (hd : R d) (hx : R x) : R (fun i => inv (d i) (x i)) := by
  have : R (enum Ink) := F.ident.enumF.r
  unfold inv
  with_reducible_and_instances fun_prop

lemma Palette.val_inv (p : Palette d) (x) : p.val (inv d x) = (p.val x)⁻¹ :=
  (p.inverse_iff ..).mp (Nat.find_spec (inverse_exists d x))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Paint
