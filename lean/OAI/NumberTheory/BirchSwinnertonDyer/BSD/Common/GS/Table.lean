module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver
public import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Structure constants for finite free group schemes

For a basis of the coordinate ring, record an algebra with a basis whose
multiplication table describes translation of functions ("dual table").
Construct it using convolution; meanwhile we construct the coalgebra
of functions of any affine group scheme. All group schemes here commutative.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Module
open scoped TensorProduct

namespace BSD.Common.GS

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {ι : Type} [Fintype ι]

/-- An algebra with a basis whose structure constants encode the group law. -/
public structure DualTable (G : GS R) (b : Basis ι R G.Func)
    {A : Type} [CommRing A] [Algebra R A] (d : Basis ι R A) : Prop where
  zero : ∀ k, G.eval (0 : G.pt (.id R)) (b k) = d.repr 1 k
  add : ∀ {T} [CommRing T] {a : R →+* T} (x y : G.pt a) (k),
    G.eval (x + y) (b k) =
      ∑ i, ∑ j, G.eval x (b i) * G.eval y (b j) * a (d.repr (d i * d j) k)

namespace AffCoalgebra

open Algebra.TensorProduct

variable (G : GS R) [G.Aff]

@[expose] public section

-- In proofs use the inverse of points-as-maps.
def asPt [Algebra R T] : (G.Func →ₐ[R] T) ≃ G.pts T := (G.ptsEquiv T).symm

lemma asPt_eval [Algebra R T] (x : G.pts T) :
    asPt G (G.evalPts x) = x :=
  (G.ptsEquiv T).symm_apply_apply _

lemma asPt_comp [Algebra R S] [Algebra R T] (q : S →ₐ[R] T) (i : G.Func →ₐ[R] S) :
    asPt G (q.comp i) = G.mapPts q (asPt G i) :=
  (G.map_map _ i.comp_algebraMap _ q.comp_algebraMap G.gpt).symm

def eps : G.Func →ₐ[R] R := G.evalPts 0
def delta : G.Func →ₐ[R] (G.Func ⊗[R] G.Func) :=
  G.evalPts (asPt G includeLeft + asPt G includeRight)

lemma pt_eps [Algebra R T] (q : R →ₐ[R] T) :
    asPt G (q.comp (eps G)) = 0 := by
  rw [asPt_comp, eps, asPt_eval, map_zero]

lemma pt_delta [Algebra R T] (q : (G.Func ⊗[R] G.Func) →ₐ[R] T) :
    asPt G (q.comp (delta G)) =
      asPt G (q.comp includeLeft) + asPt G (q.comp includeRight) := by
  rw [asPt_comp, delta, asPt_eval, map_add, ← asPt_comp, ← asPt_comp]

lemma eps_left :
    (Algebra.TensorProduct.map (eps G) (.id R G.Func)).comp (delta G) =
      includeRight := by
  apply (asPt G).injective
  rw [pt_delta, map_comp_includeLeft, map_comp_includeRight, AlgHom.comp_id,
      pt_eps, zero_add]

lemma eps_right :
    (Algebra.TensorProduct.map (.id R G.Func) (eps G)).comp (delta G) =
      includeLeft := by
  apply (asPt G).injective
  rw [pt_delta, map_comp_includeLeft, map_comp_includeRight, AlgHom.comp_id,
      pt_eps, add_zero]

lemma delta_comm :
    (Algebra.TensorProduct.comm R _ _).toAlgHom.comp (delta G) = delta G := by
  apply (asPt G).injective
  rw [pt_delta, delta, asPt_eval, add_comm]
  apply congrArg₂ (· + ·) <;> apply congrArg (asPt G) <;> ext <;> simp

lemma delta_assoc :
    (((Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom).comp
        (Algebra.TensorProduct.map (delta G) (.id R G.Func))).comp (delta G) =
      (Algebra.TensorProduct.map (.id R G.Func) (delta G)).comp (delta G) := by
  apply (asPt G).injective
  rw [pt_delta, pt_delta, AlgHom.comp_assoc,
      AlgHom.comp_assoc]
  simp only [map_comp_includeLeft, map_comp_includeRight, AlgHom.comp_id]
  rw [← AlgHom.comp_assoc _ _ (delta G), pt_delta, pt_delta, add_assoc]
  apply congrArg₂ (· + ·)
  swap; apply congrArg₂ (· + ·)
  all_goals apply congrArg (asPt G); ext; simp <;> rfl

@[instance_reducible] def coord : Coalgebra R G.Func where
  comul := (delta G).toLinearMap
  counit := (eps G).toLinearMap
  coassoc := congrArg AlgHom.toLinearMap (delta_assoc G)
  rTensor_counit_comp_comul := congrArg AlgHom.toLinearMap (eps_left G)
  lTensor_counit_comp_comul := congrArg AlgHom.toLinearMap (eps_right G)

lemma coord_comm : letI := coord G; Coalgebra.IsCocomm R G.Func :=
  letI := coord G
  ⟨congrArg AlgHom.toLinearMap (delta_comm G)⟩

lemma delta_add [Algebra R S] (x y : G.pts S) :
    (productMap (G.evalPts x) (G.evalPts y)).comp (delta G) =
      G.evalPts (x + y) := by
  apply (asPt G).injective
  rw [pt_delta]
  simp [asPt_eval]

end

variable {M : Type} [AddCommMonoid M] [Module R M] [DecidableEq ι]

lemma repr_tensor (b : Basis ι R M) (i j : ι) (z : M ⊗[R] M) :
    (b.tensorProduct b).repr z (i,j) =
      LinearMap.mul' R R (TensorProduct.map (b.dualBasis i) (b.dualBasis j) z) := by
  induction z with
  | add _ _ hz hz' => simp [hz, hz']
  | tmul x y => simp [mul_comm]

def db (b : Basis ι R M) : Basis ι R (WithConv (M →ₗ[R] R)) :=
  b.dualBasis.map (WithConv.linearEquiv _ _).symm

lemma repr_db (b : Basis ι R M) (x) (k : ι) :
    (db b).repr x k = x.ofConv (b k) := by
  simp [db, Basis.dualBasis_repr]

lemma repr_db_mul [Coalgebra R M] (b : Basis ι R M) (i j k : ι) :
    (db b).repr (db b i * db b j) k =
      (b.tensorProduct b).repr (Coalgebra.comul (b k)) (i,j) := by
  rw [repr_db, repr_tensor, db, Basis.map_apply, Basis.map_apply]
  rfl

end AffCoalgebra

open AffCoalgebra in
public lemma exists_dualTable (G : GS R) [G.Aff] (b : Basis ι R G.Func) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (d : Basis ι R A), DualTable G b d := by
  classical
  let := coord G
  have := coord_comm G
  refine ⟨WithConv (G.Func →ₗ[R] R), inferInstance, inferInstance, db b, ?_, ?_⟩
  · intro k
    rw [repr_db]
    rfl
  intro T _ a x y k
  let := a.toAlgebra
  change G.evalPts (S := T) (x + y) (b k) = _
  rw [← delta_add, AlgHom.comp_apply,
      ← (b.tensorProduct b).sum_repr (delta G (b k)),
      Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Algebra.smul_def, Basis.tensorProduct_apply,
      repr_db_mul, mul_comm]
  rfl

public section

open CategoryTheory
variable {G : GS R}

omit [Fintype ι] in
lemma exists_bcBasis (G : GS R) [G.Aff] (b : Basis ι R G.Func) (a : R →+* S) :
    ∃ b' : Basis ι S (G.bc a).Func, ∀ i, b' i = G.funcBc a (b i) := by
  let := a.toAlgebra
  refine ⟨(b.baseChange S).map (G.space.tensorFuncBc S).toLinearEquiv, fun i => ?_⟩
  erw [Basis.map_apply, AlgEquiv.toLinearEquiv_apply, Basis.baseChange_apply,
      Sch.tensorFuncBc_tmul, one_smul]
  rfl

/-- Independence after scalar extension, in evaluation form. -/
lemma sum_eval_unique [G.Aff] (b : Basis ι R G.Func) (a : R →+* S)
    {u v : ι → S}
    (h : ∀ {T} [CommRing T] (g : S →+* T) (x : G.pt (g.comp a)),
      ∑ i, G.eval x (b i) * g (u i) = ∑ i, G.eval x (b i) * g (v i))
    (i : ι) : u i = v i := by
  obtain ⟨b',hb⟩ := exists_bcBasis G b a
  have hs : ∑ j, u j • b' j = ∑ j, v j • b' j := by
    refine func_ext (G := G.bc a) ?_
    intro T _ g x
    simp only [hb, map_sum, Algebra.smul_def, map_mul, eval_algebraMap, eval_funcBc]
    simpa only [mul_comm (g _)] using h g x
  exact (Fintype.linearIndependent_iffₛ.mp b'.linearIndependent) u v hs i

lemma sum_eval_unique₂ [G.Aff] (b : Basis ι R G.Func) (a : R →+* S)
    {u v : ι → ι → S}
    (h : ∀ {T} [CommRing T] (g : S →+* T) (x y : G.pt (g.comp a)),
      ∑ i, ∑ j, G.eval x (b i) * (G.eval y (b j) * g (u i j)) =
      ∑ i, ∑ j, G.eval x (b i) * (G.eval y (b j) * g (v i j)))
    (i j : ι) : u i j = v i j := by
  refine sum_eval_unique b a (u := u i) (v := v i) ?_ j
  intro T _ g y
  set c := fun (z : ι → ι → S) i => ∑ j, G.eval y (b j) * g (z i j)
  refine sum_eval_unique b (g.comp a) (u := c u) (v := c v) ?_ i
  intro U _ k x
  have eval_y (j) : G.eval (f := (k.comp g).comp a) (G.map k rfl y) (b j) =
      k (G.eval y (b j)) := G.eval_map_apply k _ y (b j)
  simpa [c, Finset.mul_sum, eval_y] using h (k.comp g) x (G.map k rfl y)

-- Representation of relative characters is natural on the nose via base change.
namespace DualTable

variable {b : Basis ι R G.Func}
variable {A : Type} [CommRing A] [Algebra R A] {d : Basis ι R A}
variable (tb : DualTable G b d)

section

variable [Algebra R S]

-- Value formula.
def val (b : Basis ι R G.Func) (d : Basis ι R A)
    (u : A →ₗ[R] S) (g : S →+* T) (x : G.pt (g.comp (algebraMap R S))) : T :=
  ∑ k, G.eval x (b k) * g (u (d k))

private lemma val_eval (d : Basis ι R A) (u : A →ₗ[R] S) (g : S →+* T) (z : A) :
    g (u z) = ∑ k, (g.comp (algebraMap R S)) (d.repr z k) * g (u (d k)) := by
  conv_lhs => rw [← d.sum_repr z]
  simp only [map_sum, map_smul]
  simp [Algebra.smul_def]

include tb

lemma val_zero (u : A →ₗ[R] S) (g : S →+* T) :
    val b d u g 0 = g (u 1) := by
  rw [val_eval d u g 1, val]
  let a := g.comp (algebraMap R S)
  have h : a.comp (.id R) = a := rfl
  rw [← map_zero (G.map a h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (· * g (u (d j))) ((G.eval_map_apply a h 0 (b j)).trans (congrArg a (tb.zero j)))

lemma val_add (u : A →ₗ[R] S) (g : S →+* T) (x y) :
    val b d u g (x + y) = ∑ i, ∑ j,
      G.eval x (b i) * (G.eval y (b j) * g (u (d i * d j))) := by
  simp only [val, tb.add, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [val_eval d u g (d i * d j)]
  simp only [Finset.mul_sum, mul_assoc]

omit tb in
lemma val_mul (u : A →ₗ[R] S) (g : S →+* T) (x y) :
    val b d u g x * val b d u g y = ∑ i, ∑ j,
      G.eval x (b i) * (G.eval y (b j) * g (u (d i) * u (d j))) := by
  simp only [val, Finset.sum_mul]
  simp only [Finset.mul_sum, map_mul, mul_assoc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (g _)]

lemma exists_char (u : A →ₐ[R] S) :
    ∃ χ : G.bc (algebraMap R S) ⟶ Gm S, ∀ {T} [CommRing T] (g : S →+* T) (x),
      (χ.app g x).toMul.val = val b d u.toLinearMap g x := by
  let t := u.toLinearMap
  have one {T} [CommRing T] (g : S →+* T) : val b d t g 0 = 1 := by
    simp [tb.val_zero, t]
  have mul {T} [CommRing T] (g : S →+* T) (x y) :
      val b d t g (x + y) = val b d t g x * val b d t g y := by
    simp [tb.val_add, val_mul, t]
  refine ⟨{ app := fun g => ?_, naturality := ?_ }, ?_⟩
  · refine { toFun := fun x => .ofMul ⟨val b d t g x, val b d t g (-x),
                by rw [← mul, add_neg_cancel, one],
                by rw [← mul, neg_add_cancel, one]⟩,
             map_zero' := Units.ext (one g),
             map_add' := fun x y => Units.ext (mul g x y) }
  · intro T U _ _ g k i h x
    subst k
    apply Additive.toMul.injective
    apply Units.ext
    change val b d t (i.comp g) (G.map i rfl x) = i (val b d t g x)
    simp [val]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (· * i (g (t (d j)))) (G.eval_map_apply i rfl x (b j))
  · intro; intros; rfl

variable [G.Aff]

omit tb in
lemma exists_val (b : Basis ι R G.Func) (d : Basis ι R A)
    (χ : G.bc (algebraMap R S) ⟶ Gm S) :
    ∃ t : A →ₗ[R] S, ∀ {T} [CommRing T] (g : S →+* T) (x),
      (χ.app g x).toMul.val = val b d t g x := by
  let H := G.bc (algebraMap R S)
  let z : H.Func := (χ.onPts _ H.gpt).toMul.val
  obtain ⟨b',hb⟩ := exists_bcBasis G b (algebraMap R S)
  refine ⟨d.constr R (fun i => b'.repr z i), ?_⟩
  intro T _ g x
  have hz : (χ.app g x).toMul.val = H.eval x z := by
    have := χ.naturality (H.eval x) (eval_over x) H.gpt
    rw [map_eval_gpt] at this
    exact congrArg (fun e => e.toMul.val) this
  rw [hz]
  conv_lhs => rw [← b'.sum_repr z]
  simp only [val, Basis.constr_basis]
  simp [Algebra.smul_def, hb, mul_comm, H]

lemma existsUnique_algHom (χ : G.bc (algebraMap R S) ⟶ Gm S) :
    ∃! u : A →ₐ[R] S, ∀ {T} [CommRing T] (g : S →+* T) (x),
      (χ.app g x).toMul.val = val b d u.toLinearMap g x := by
  obtain ⟨t, ht⟩ := exists_val b d χ
  have one : t 1 = 1 := by
    have e := ht (.id S) 0
    rw [tb.val_zero, map_zero] at e
    exact e.symm
  have mul : (LinearMap.mul R A).compr₂ t = (LinearMap.mul R S).compl₁₂ t t := by
    refine d.ext fun i => d.ext fun j => ?_
    refine sum_eval_unique₂ b (algebraMap R S)
      (u := fun i j => t (d i * d j)) (v := fun i j => t (d i) * t (d j)) ?_ i j
    intro T _ g x y
    erw [← tb.val_add, ← val_mul, ← ht, ← ht, ← ht,
        map_add (χ.app g) x y]
    rfl
  refine ⟨.ofLinearMap t one (fun x y =>
    DFunLike.congr_fun (DFunLike.congr_fun mul x) y), ht, ?_⟩
  intro u hu
  apply AlgHom.toLinearMap_injective
  exact d.ext fun i => sum_eval_unique b (algebraMap R S)
    (u := fun i => u (d i)) (v := fun i => t (d i))
    (fun g x => (hu g x).symm.trans (ht g x)) i

end

variable [G.Aff]

include tb in
lemma exists_equiv (a : R →+* S) :
    ∃ e : (G.bc a ⟶ Gm S) ≃ (Sch.spec (algebraMap R A)).pt a,
      ∀ χ {T} [CommRing T] (g : S →+* T) (x),
      (χ.app g x).toMul.val = ∑ i,
        G.eval (f := g.comp a) x (b i) * g ((e χ).val (d i)) := by
  let := a.toAlgebra
  choose f h using fun (χ : G.bc a ⟶ Gm S) => tb.existsUnique_algHom χ
  have bij : Function.Bijective f := by
    constructor
    · intro χ ψ eq
      ext T _ g x
      apply Additive.toMul.injective
      exact Units.ext (by erw [(h χ).1, (h ψ).1, eq])
    · intro u
      obtain ⟨χ,hχ⟩ := tb.exists_char u
      exact ⟨χ, ((h χ).2 u hχ).symm⟩
  let e : (A →ₐ[R] S) ≃ (Sch.spec (algebraMap R A)).pt a :=
    { toFun u := ⟨u.toRingHom, u.comp_algebraMap⟩
      invFun v := { v.val with commutes' := DFunLike.congr_fun v.property }
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ⟨(Equiv.ofBijective f bij).trans e, fun χ => (h χ).1⟩

def equiv (tb : DualTable G b d) (a : R →+* S) :
    (G.bc a ⟶ Gm S) ≃ (Sch.spec (algebraMap R A)).pt a :=
  (tb.exists_equiv a).choose

lemma char_val {a : R →+* S} (χ : G.bc a ⟶ Gm S) (g : S →+* T) (x) :
    (χ.app g x).toMul.val = ∑ i,
      G.eval (f := g.comp a) x (b i) * g ((tb.equiv a χ).val (d i)) :=
  (tb.exists_equiv a).choose_spec χ g x

omit [Fintype ι] [G.Aff] in
private lemma pt_ext (d : Basis ι R A) {a : R →+* S}
    {u v : (Sch.spec (algebraMap R A)).pt a}
    (h : ∀ i, u.val (d i) = v.val (d i)) : u = v := by
  let := a.toAlgebra
  let u' : A →ₐ[R] S := { u.val with commutes' := DFunLike.congr_fun u.property }
  let v' : A →ₐ[R] S := { v.val with commutes' := DFunLike.congr_fun v.property }
  have e : u' = v' := AlgHom.toLinearMap_injective (d.ext h)
  exact Subtype.ext (congrArg AlgHom.toRingHom e)

lemma naturality {a : R →+* S} (χ : G.bc a ⟶ Gm S) (g : S →+* T) :
    tb.equiv (g.comp a) (χ.bc g) =
      (Sch.spec (algebraMap R A)).map g rfl (tb.equiv a χ) := by
  refine pt_ext d (fun i => sum_eval_unique b (g.comp a)
    (u := fun i => (tb.equiv (g.comp a) (χ.bc g)).val (d i))
    (v := fun i => g ((tb.equiv _ χ).val (d i))) ?_ i)
  intro U _ k x
  exact (tb.char_val (a := g.comp a) (χ.bc g) k x).symm.trans (tb.char_val χ (k.comp g) x)

end DualTable

end

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
