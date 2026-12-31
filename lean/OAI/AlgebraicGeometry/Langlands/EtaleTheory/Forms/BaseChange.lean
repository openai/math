module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Maps
public import Mathlib.RingTheory.Etale.Kaehler
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.EtaleCoords
public import OAI.NumberTheory.Langlands.IsBC
import OAI.NumberTheory.Langlands.IsBCTensor

/-!
# Étale base change on forms

Given agreement on Kähler differentials, extend to all forms using the
symbol presentation in one direction and the tensor universal property
in the other. Apply to formally étale maps; in particular localization.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

open NumberTheory.Langlands

open TensorProduct

variable {R A S B : Type} [CommRing R] [CommRing A] [CommRing S] [CommRing B]

section
variable {M : Type} [Ring M] [Algebra B M] (g : S →+* B)

lemma eval_deriv (δ : B →+ M)
    (prod : ∀ x y, δ (x*y) = x • δ y + y • δ x)
    (const : ∀ s, δ (g s) = 0)
    (alt : ∀ x, δ x * δ x = 0) :
    ∃ L : Forms g →ₗ[B] M, ∀ b l, L (sym g b l) = b • (l.map δ).prod := by
  have h : Good g (fun b l => b • (l.map δ).prod) := by
    constructor
    · intros; rw [add_smul]
    · intros; simp [add_mul, mul_add, smul_add]
    · intros
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
        prod, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, mul_smul]
    · intros; simp [const]
    · intros; simp [← mul_assoc (δ _) (δ _), alt]
  let F := lift _ _ h
  refine ⟨{ F with map_smul' := ?_ }, fun b l => lift_sym _ _ h b l⟩
  intro b ω
  change F _ = b • F ω
  induction ω using induction with
  | sym => simp [F, smul_sym, mul_smul]
  | add _ _ ih jh => rw [smul_add, map_add, map_add, ih, jh, smul_add]

end

section
variable {M : Type} [Ring M] [Algebra B M]

lemma sq_span (u : Set M) (sq : ∀ x ∈ u, x*x=0)
    (anti : ∀ x ∈ u, ∀ y ∈ u, x*y + y*x=0) :
    ∀ x ∈ Submodule.span B u, x*x=0 := by
  have ac (x : M) (h : ∀ y ∈ u, x*y + y*x = 0) :
      ∀ y ∈ Submodule.span B u, x*y + y*x=0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem => exact h _ ‹_›
    | zero => simp
    | add _ _ _ _ ih jh =>
      rw [mul_add, add_mul, add_add_add_comm, ih, jh, add_zero]
    | smul _ _ _ ih => rw [mul_smul_comm, smul_mul_assoc, ← smul_add, ih, smul_zero]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem => exact sq _ ‹_›
  | zero => simp
  | add x y hx hy ih jh =>
    rw [add_mul, mul_add, mul_add, ih, jh, zero_add, add_zero]
    refine ac x (fun z hz => ?_) y hy
    rw [add_comm]
    exact ac z (anti z hz) x hx
  | smul _ _ _ ih => rw [smul_mul_assoc, mul_smul_comm, ih, smul_zero, smul_zero]

end

section
variable [Algebra R A] [Algebra S B] [Algebra A B]
  (e : Ω[B⁄S] ≃ₗ[B] B ⊗[A] Ω[A⁄R])
  (he : ∀ a, e (KaehlerDifferential.D S B (algebraMap A B a)) =
    1 ⊗ₜ[A] KaehlerDifferential.D R A a)
include he

lemma span_image {M : Type} [AddCommGroup M] [Module B M]
    (L : Ω[B⁄S] →ₗ[B] M) (u : Submodule B M)
    (h : ∀ a, L (KaehlerDifferential.D S B (algebraMap A B a)) ∈ u)
    (x) : L x ∈ u := by
  obtain ⟨x,rfl⟩ := e.symm.surjective x
  induction x with
  | add x y hx hy => rw [map_add, map_add]; exact u.add_mem hx hy
  | tmul b x =>
    have hx : x ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hx using Submodule.span_induction generalizing b with
    | mem _ hz =>
      obtain ⟨a,rfl⟩ := hz
      have eq := congrArg (fun z => b • z) (he a)
      rw [← map_smul, smul_tmul', smul_eq_mul, mul_one] at eq
      rw [← eq, e.symm_apply_apply, map_smul]
      exact u.smul_mem _ (h a)
    | zero => simp
    | add _ _ _ _ ih jh =>
      rw [tmul_add, map_add, map_add]; exact u.add_mem (ih _) (jh _)
    | smul _ _ _ ih =>
      rw [← smul_tmul]
      exact ih _

variable (allow : Allows (algebraMap R A) (algebraMap S B) (algebraMap A B))

lemma backward :
    ∃ L : Forms (algebraMap S B) →ₗ[B] (B ⊗[A] Forms (algebraMap R A)),
      ∀ ω, L (map _ allow ω) = 1 ⊗ₜ ω := by
  let f := algebraMap R A
  let g := algebraMap S B
  let i := algebraMap A B
  obtain ⟨dA, hd⟩ := lift_deriv (R := R) _ (D_mul f) (D_const f)
  let J := (dA.baseChange B).comp e.toLinearMap
  let δ := J.toAddMonoidHom.comp (KaehlerDifferential.D S B).toLinearMap.toAddMonoidHom
  have val (a) : J (KaehlerDifferential.D S B (i a)) = 1 ⊗ₜ D f a := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearMap.baseChange_tmul, hd]
  have prod (x y) : δ (x*y) = x • δ y + y • δ x := by
    change J (KaehlerDifferential.D S B _) = _
    rw [Derivation.leibniz, map_add, map_smul, map_smul]
    rfl
  have const (r) : δ (g r) = 0 := by
    change J (KaehlerDifferential.D S B (algebraMap S B r)) = _
    simp
  let u := Set.range fun a => (1 : B) ⊗ₜ[A] D f a
  have alt (x) : δ x * δ x = 0 := by
    refine sq_span (B := B) (Set.range fun a => (1 : B) ⊗ₜ[A] D f a) ?_ ?_ _
      (span_image e he J (Submodule.span B u) (fun a => Submodule.subset_span ⟨a,(val a).symm⟩)
        (KaehlerDifferential.D S B x))
    · rintro _ ⟨a,rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, D_sq, tmul_zero]
    · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        ← tmul_add, D_skew, neg_add_cancel, tmul_zero]
  obtain ⟨L,hL⟩ := eval_deriv g δ prod const alt
  refine ⟨L, fun ω => ?_⟩
  induction ω using induction with
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, tmul_add]
  | sym a l =>
    rw [map_sym, hL]
    change i a • ((l.map i).map δ).prod = 1 ⊗ₜ sym f a l
    induction l with
    | nil =>
      have z : sym f a [] = a • (1 : Forms f) := by rw [← C_mul, mul_one, sym_nil]
      rw [z, List.map_nil, List.map_nil, List.prod_nil, Algebra.TensorProduct.one_def,
        smul_tmul', smul_eq_mul, ← smul_tmul, Algebra.smul_def]
    | cons x l ih =>
      have c : δ (i x) = 1 ⊗ₜ D f x := val x
      rw [List.map_cons, List.map_cons, List.prod_cons, ← mul_smul_comm, ih, c,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, D_sym]

lemma span_map (u : Submodule B (Forms (algebraMap S B)))
    (h : ∀ x, map _ allow x ∈ u) (ω : Forms (algebraMap S B)) : ω ∈ u := by
  let f := algebraMap R A
  let g := algebraMap S B
  let i := algebraMap A B
  obtain ⟨dB, hd⟩ := lift_deriv (R := S) _ (D_mul g) (D_const g)
  induction ω using induction with
  | add _ _ ih jh => exact u.add_mem ih jh
  | sym b l =>
    suffices ∀ x, sym g b l * map _ allow x ∈ u by simpa using this 1
    induction l with
    | nil =>
      intro x
      rw [sym_nil, C_mul]
      exact u.smul_mem _ (h x)
    | cons y l ih =>
      intro x
      rw [← D_sym, D_sym_comm g y b l, smul_mul_assoc, mul_assoc, ← hd]
      let m : Ω[B⁄S] →ₗ[B] Forms g :=
        { toFun := fun z => sym g b l * (dB z * map _ allow x)
          map_add' := by intros; rw [map_add, add_mul, mul_add]
          map_smul' := by intros; rw [map_smul, smul_mul_assoc, mul_smul_comm]; rfl }
      apply zsmul_mem
      refine span_image e he m u (fun a => ?_) (KaehlerDifferential.D S B y)
      change sym g b l * (dB (KaehlerDifferential.D S B _) * _) ∈ _
      rw [hd, ← map_D _ allow, ← map_mul]
      exact ih _

end

section
variable {f : R →+* A} {g : S →+* B} {i : A →+* B}

@[expose] public def mapSL (allow : Allows f g i) : Forms f →ₛₗ[i] Forms g :=
  { map _ allow with map_smul' := map_form_smul i allow }

@[expose] public def mapGrade (allow : Allows f g i) (p : ℕ) :
    grade f p →ₛₗ[i] grade g p where
  toFun x := ⟨map i allow x, map_mem _ _ x.property⟩
  map_add' x y := Subtype.ext (map_add (map i allow) x.val y.val)
  map_smul' a x := Subtype.ext (map_form_smul i allow a x.val)

@[expose] public def splitGrade (f : R →+* A) (p : ℕ) :
    Forms f →ₗ[A] grade f p where
  toFun x := ⟨proj f p x, proj_mem x⟩
  map_add' x y := Subtype.ext (map_add (proj f p) x y)
  map_smul' _ _ := Subtype.ext (proj_smul ..)

public lemma splitGrade_val (p) (x : grade f p) : splitGrade f p x = x :=
  Subtype.ext x.property

public lemma splitGrade_map (allow : Allows f g i) (p) (x : Forms f) :
    splitGrade g p (mapSL allow x) = mapGrade allow p (splitGrade f p x) := by
  induction x using induction with
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
  | sym a l =>
    apply Subtype.ext
    change proj g p (map i allow (sym f a l)) = map i allow (proj f p (sym f a l))
    rw [map_sym, proj_sym, proj_sym, List.length_map]
    split
    · rw [map_sym]
    · rw [map_zero]

public lemma bc_grade {allow : Allows f g i} (h : IsBC (mapSL allow)) (p) :
    IsBC (mapGrade allow p) := by
  intro M _ _ F
  obtain ⟨L,hL,hU⟩ := h (F.comp (splitGrade f p))
  let K := L.comp (grade g p).subtype
  have hK (x) : K (mapGrade allow p x) = F x :=
    (hL x.val).trans (congrArg F (splitGrade_val ..))
  refine ⟨K,hK,fun L' h' => ?_⟩
  have HL : L'.comp (splitGrade g p) = L := hU _ fun x => by
    rw [LinearMap.comp_apply, splitGrade_map, h']
    rfl
  refine LinearMap.ext fun y => ?_
  calc
    L' y = L' (splitGrade g p y.val) := congrArg L' (splitGrade_val ..).symm
    _ = K y := DFunLike.congr_fun HL _

end

public lemma bc_kaehler [Algebra R A] [Algebra S B] [Algebra A B]
    (allow : Allows (algebraMap R A) (algebraMap S B) (algebraMap A B))
    (e : Ω[B⁄S] ≃ₗ[B] B ⊗[A] Ω[A⁄R])
    (he : ∀ a, e (KaehlerDifferential.D S B (algebraMap A B a)) =
      1 ⊗ₜ[A] KaehlerDifferential.D R A a) :
    IsBC (mapSL allow) := by
  intro M _ _ F
  obtain ⟨K,hK,_⟩ := isBC_extendSL A B _ F
  obtain ⟨L,hL⟩ := backward e he allow
  have lift (x) : (K.comp L) (mapSL allow x) = F x :=
    (congrArg K (hL x)).trans (hK x)
  refine ⟨_, lift, fun L' h' => LinearMap.ext fun y => ?_⟩
  exact span_map e he allow (LinearMap.eqLocus L' (K.comp L))
    (fun x => (h' x).trans (lift x).symm) y

public lemma bc_formallyEtale {f : R →+* A} {g : R →+* B} {i : A →+* B}
    (allow : Allows f g i)
    (comm : ∀ r, i (f r) = g r)
    (h : i.FormallyEtale) :
    IsBC (mapSL allow) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := i.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun r => (comm r).symm
  have : Algebra.FormallyEtale A B := h
  exact bc_kaehler allow (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B).symm
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R A B)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms
