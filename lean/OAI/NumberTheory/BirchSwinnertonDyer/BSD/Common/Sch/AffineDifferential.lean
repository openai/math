module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.FuncDiff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-!
# Global differential frames on affine smooth schemes

Projection onto finitely many generators. Thus global fields span every tangent.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry Module

namespace BSD.Common.Sch

variable {R S : Type} [CommRing R] [CommRing S]
variable (X : Sch R)

public theorem smooth_func [X.Aff] [Smooth X.scheme.hom] :
    Algebra.Smooth R X.Func :=
  RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
    ((prop_func X @Smooth).mp inferInstance))

/-- Tangent vectors spanned by global fields. -/
public theorem span_range_vector [X.Aff] [Smooth X.scheme.hom] {a : R →+* S}
    (x : X.pt a) :
    Submodule.span S (Set.range (X.vector x)) = ⊤ := by
  have := X.smooth_func
  let d := KaehlerDifferential.D R X.Func
  obtain ⟨n,w,hw⟩ := Module.Finite.exists_fin (R := X.Func) (M := Ω[X.Func⁄R])
  obtain ⟨g,hg⟩ := Module.projective_lifting_property
    (Fintype.linearCombination X.Func w) LinearMap.id
    (by rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hw])
  let δ (i : Fin n) := ((LinearMap.proj i).comp g).compDer d
  have exp (f : X.Func) : ∑ i, δ i f • w i = d f := by
    have e := DFunLike.congr_fun hg (d f)
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply] at e
    exact e
  apply top_unique
  intro v _
  let := a.toAlgebra
  let := (X.eval x).toAlgebra
  have : IsScalarTower R X.Func S :=
    IsScalarTower.of_algebraMap_eq fun r => (eval_algebraMap ..).symm
  let D : Derivation R X.Func S :=
    { toFun := fun f => X.deval x f v
      map_add' := by simp
      map_smul' := by intros; rw [deval_smul]; rfl
      map_one_eq_zero' := by simp
      leibniz' := fun f g => DFunLike.congr_fun (deval_mul x f g) v }
  let h := D.liftKaehlerDifferential
  have eh (f : X.Func) : h (d f) = X.deval x f v :=
    D.liftKaehlerDifferential_comp_D f
  have e : v = ∑ i, h (w i) • X.vector x (δ i) := by
    apply tangent_ext
    intro f
    rw [← eh, ← exp]
    simp only [map_sum, map_smul, deval_vector]
    exact Finset.sum_congr rfl fun i _ => mul_comm (X.eval x (δ i f)) _
  rw [e]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

variable {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] (X : Sch K) [X.Aff] [Smooth X.scheme.hom]

/-- A maximal ideal gives a point over a prescribed algebraically closed extension. -/
public theorem exists_eval_kernel (r : K →+* Ω) (𝔪 : Ideal X.Func) [𝔪.IsMaximal] :
    ∃ x : X.pt r, ∀ f : X.Func, X.eval x f = 0 ↔ f ∈ 𝔪 := by
  have := X.smooth_func
  let := Ideal.Quotient.field 𝔪
  have := finite_of_finite_type_of_isJacobsonRing K (X.Func ⧸ 𝔪)
  let := r.toAlgebra
  let e : X.Func ⧸ 𝔪 →ₐ[K] Ω := IsAlgClosed.lift
  let g := e.comp (Ideal.Quotient.mkₐ K 𝔪)
  obtain ⟨x,hx⟩ := eval_surj (X := X) (f := r) (u := g.toRingHom) (RingHom.ext g.commutes)
  refine ⟨x, fun f => ?_⟩
  rw [hx]
  exact ((map_eq_zero_iff e e.injective).trans Ideal.Quotient.eq_zero_iff_mem)

public theorem reduced_func : _root_.IsReduced X.Func :=
  have : Smooth (spMap (algebraMap K X.Func)) :=
    (X.prop_func @Smooth).mp inferInstance
  (affine_isReduced_iff (.of X.Func)).mp
    (SmoothIntegral.reduced (spMap (algebraMap K X.Func)))

public theorem eval_algClosed_ext (r : K →+* Ω) {f g : X.Func}
    (h : ∀ x : X.pt r, X.eval x f = X.eval x g) : f = g := by
  have := X.smooth_func
  have := X.reduced_func
  have : IsJacobsonRing X.Func := isJacobsonRing_of_finiteType (A := K)
  apply sub_eq_zero.mp
  change f - g ∈ (⊥ : Ideal X.Func)
  rw [← IsJacobsonRing.out' _ Ideal.isRadical_bot, Ideal.jacobson, Ideal.mem_sInf]
  rintro 𝔪 ⟨_,hm⟩
  obtain ⟨x,hx⟩ := X.exists_eval_kernel r 𝔪
  exact (hx _).mp (by rw [map_sub, h, sub_self])

public theorem ideal_eq_top_of_eval (r : K →+* Ω) (I : Ideal X.Func)
    (h : ∀ x : X.pt r, ∃ f ∈ I, X.eval x f ≠ 0) : I = ⊤ := by
  by_contra hi
  obtain ⟨𝔪,hm,le⟩ := Ideal.exists_le_maximal I hi
  obtain ⟨x,hx⟩ := X.exists_eval_kernel r 𝔪
  obtain ⟨f,hf,hne⟩ := h x
  exact hne ((hx f).mpr (le hf))

end BSD.Common.Sch

/-! ## Differential expressions -/

@[expose] public section
noncomputable section

namespace BSD.Common.Sch

variable {R S : Type} [CommRing R] [CommRing S] {a : R →+* S}

/-- Written-out differential form as list of `f · d g₁ ∧ ... ∧ d gₙ`. -/
abbrev DExpr (X : Sch R) (n : ℕ) :=
  List (X.Func × (Fin n → X.Func))

namespace DExpr

variable {X : Sch R} {n : ℕ}

def d (e : X.DExpr n) : X.DExpr (n + 1) :=
  e.map fun z => (1, Fin.cons z.1 z.2)

def scale (e : X.DExpr n) (f : X.Func) : X.DExpr n :=
  e.map fun z => (f * z.1, z.2)

/-- Evaluation at a point as an alternating map. -/
def alt (e : X.DExpr n) (x : X.pt a) :
    X.Tangent x [⋀^Fin n]→ₗ[S] S :=
  (e.map fun z =>
    X.eval x z.1 • Matrix.detRowAlternating.compLinearMap
      (LinearMap.pi fun i => X.deval x (z.2 i))).sum

@[simp] lemma alt_nil (x : X.pt a) : alt (n := n) [] x = 0 := rfl

lemma alt_cons (x : X.pt a) (z) (e : X.DExpr n) (v) :
    alt (z :: e) x v =
      X.eval x z.1 * (Matrix.of fun i j => X.deval x (z.2 j) (v i)).det + e.alt x v := by
  simp only [alt, List.map_cons, List.sum_cons]
  rfl

lemma alt_append (x : X.pt a) (e e' : X.DExpr n) :
    alt (e ++ e') x = e.alt x + e'.alt x := by
  simp [alt]

lemma alt_scale (x : X.pt a) (e : X.DExpr n) (f : X.Func) :
    (e.scale f).alt x = X.eval x f • e.alt x := by
  induction e with
  | nil => simp [scale]
  | cons z e ih =>
    ext v
    change alt ((f * z.1, z.2) :: scale e f) x v = _
    simp only [AlternatingMap.smul_apply, smul_eq_mul, alt_cons, ih, map_mul, mul_add, mul_assoc]

/-- Evaluation on a tuple of global derivations. -/
def readD (e : X.DExpr n) (δ : Fin n → Derivation R X.Func X.Func) : X.Func :=
  (e.map fun z => z.1 * (Matrix.of fun i j => δ i (z.2 j)).det).sum

lemma eval_readD [X.Aff] (e : X.DExpr n) (δ : Fin n → Derivation R X.Func X.Func)
    (x : X.pt a) :
    X.eval x (e.readD δ) = e.alt x (fun i => X.vector x (δ i)) := by
  induction e with
  | nil => simp [readD]
  | cons z e ih =>
    rw [alt_cons, ← ih]
    simp only [deval_vector, readD, List.map_cons, List.sum_cons, map_add, map_mul,
      RingHom.map_det]
    rfl

lemma ext_vectors [X.Aff] [Smooth X.scheme.hom] (x : X.pt a)
    (b c : X.Tangent x [⋀^Fin n]→ₗ[S] S)
    (h : ∀ δ : Fin n → Derivation R X.Func X.Func,
      b (fun i => X.vector x (δ i)) = c (fun i => X.vector x (δ i))) : b = c := by
  ext v
  have hv (i) : v i ∈ Submodule.span S (Set.range (X.vector x)) := by
    rw [span_range_vector]; trivial
  choose f hf using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (hv i)
  change b.toMultilinearMap v = c.toMultilinearMap v
  unfold Finsupp.sum at hf
  rw [← funext hf]
  rw [MultilinearMap.map_sum_finset, MultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [MultilinearMap.map_smul_univ, MultilinearMap.map_smul_univ]
  exact congrArg (_ • ·) (h δ)

variable {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω]
variable {X : Sch K} [X.Aff]

/-- Test expression equality at points over a fixed algebraically closed extension. -/
theorem alt_algClosed_ext [Smooth X.scheme.hom]
    (r : K →+* Ω) (e e' : X.DExpr n)
    (h : ∀ x : X.pt r, e.alt x = e'.alt x)
    {a : K →+* S} (x : X.pt a) :
    e.alt x = e'.alt x := by
  refine ext_vectors x _ _ fun δ => ?_
  have he : e.readD δ = e'.readD δ := by
    refine X.eval_algClosed_ext r fun y => ?_
    rw [eval_readD, eval_readD, h]
  rw [← eval_readD, ← eval_readD, he]

theorem span_readD [Smooth X.scheme.hom] (r : K →+* Ω) (e : X.DExpr n)
    (h : ∀ x : X.pt r, e.alt x ≠ 0) :
    Ideal.span (Set.range e.readD) = ⊤ := by
  refine X.ideal_eq_top_of_eval r _ fun x => ?_
  by_contra! hx
  refine h x (ext_vectors x _ _ fun δ => ?_)
  rw [← eval_readD, hx _ (Ideal.subset_span ⟨_, rfl⟩)]
  rfl

/-- Algebraic volume forms generate all top expressions. -/
theorem ratio [SmoothOfRelativeDimension n X.scheme.hom]
    (r : K →+* Ω) (e : X.DExpr n) (h : ∀ x : X.pt r, e.alt x ≠ 0)
    (g : X.DExpr n) :
    ∃ f : X.Func, ∀ {S : Type} [CommRing S] {a : K →+* S} (x : X.pt a),
      (e.scale f).alt x = g.alt x := by
  have := SmoothOfRelativeDimension.smooth n X.scheme.hom
  suffices hr : ∀ z ∈ Submodule.span X.Func (Set.range e.readD),
      ∃ f : X.Func, ∀ x : X.pt r, X.eval x f • e.alt x = X.eval x z • g.alt x by
    obtain ⟨f,hf⟩ := hr 1 (show 1 ∈ Ideal.span _ by rw [span_readD r e h]; trivial)
    refine ⟨f, fun x => alt_algClosed_ext r _ _ (fun y => ?_) x⟩
    rw [alt_scale, hf, map_one, one_smul]
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨δ,rfl⟩ := hz
    refine ⟨g.readD δ, fun x => ?_⟩
    rw [eval_readD, eval_readD]
    have := X.tangent_finite_local x
    let b := Module.finBasisOfFinrankEq _ _ (X.finrank_tangent n x)
    rw [(e.alt x).eq_smul_basis_det b, (g.alt x).eq_smul_basis_det b]
    rw [AlternatingMap.smul_apply, AlternatingMap.smul_apply]
    simp only [smul_eq_mul, smul_smul]
    congr 1
    ring
  | zero => exact ⟨0, by simp⟩
  | add z z' _ _ ih ih' =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨f',hf'⟩ := ih'
    exact ⟨f + f', fun x => by rw [map_add, add_smul, hf, hf', map_add, add_smul]⟩
  | smul a z _ ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨a * f, fun x => by rw [map_mul, mul_smul, hf, smul_eq_mul, map_mul, mul_smul]⟩

end DExpr
end BSD.Common.Sch

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
