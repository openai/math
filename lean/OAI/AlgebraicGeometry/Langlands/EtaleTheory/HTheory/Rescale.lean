module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Pairs
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.TheoryScale
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TheoryBaseChange
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Scale comparison of theories
-/

@[expose] public section

noncomputable section

/-!
## Changing normalizations and coefficients

`Rescale`: semilinear comparison of two theories over the same ground field.
Preserves c₁ up to a unit scalar.

Also a criterion `of_front` for comparing integrals between theories
over different ground fields. It suffices to have some projections
such that the comparison respects c₁ of the associated line (again
up to scale) and one can match the point pullbacks at fibre points.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K L R S : Type} [Field K] [Field L] [Field R] [Field S]
variable {X Y : Over (spec K)} {d : ℕ}

section

variable {T : HTheory K R} {U : HTheory L S} {σ : R →+* S}
variable {X' : Over (spec L)} {f : GAlg.Semi σ (T.H X) (U.H X')}
variable {c : S}

lemma Front.map_lift {p : Front X d} {p' : Front X' d}
    (hc : f _ (T.c X p.line) = c • U.c X' p'.line) (a : T.H X 0) :
    f _ (p.lift T a) = c^d • p'.lift U (f 0 a) := by
  unfold Front.lift
  erw [f.map_cup (i := 2 * d), f.map_pow, hc, GAlg.Semi.pow_smul]
  simp

theorem ScaleIntegral.of_front [ProjectiveFacts K] (ht : T.Numerical) (hu : U.Numerical)
    (hx : SPD X d) (hx' : SPD X' d)
    {p : Front X d} {p' : Front X' d} (e : p.Dots ≃ p'.Dots)
    (hc : f _ (T.c X p.line) = c • U.c X' p'.line)
    (b : GAlg.Semi σ (T.H (basePt K)) (U.H (basePt L)))
    (he : ∀ (x : p.Dots), f.Square b (T.pull x.1) (U.pull (e x).1)) :
    ScaleIntegral T U f d (c^d) := by
  intro z
  obtain ⟨a,rfl⟩ := ht.surj hx p z
  rw [Front.map_lift hc,map_smul,smul_eq_mul]
  congr 1
  apply hu.point.1.injective
  change _ • (U.H _).one = _ • (U.H _).one
  rw [hu.integrates hx' p', ← b.map_one, ← (b _).map_smulₛₗ, ht.integrates hx p,
    ← finsum_comp_equiv e]
  have := p.finite_dots
  let := Fintype.ofFinite p.Dots
  simp only [finsum_eq_sum_of_fintype,map_sum]
  exact Finset.sum_congr rfl fun x _ => (he x _ a).symm

end

/-- A comparison of cohomology theories over the same ground field. -/
structure Rescale (σ : R →+* S) (T : HTheory K R) (U : HTheory K S) where
  c : S
  ne : c ≠ 0
  f {X : _} : SP X → GAlg.Semi σ (T.H X) (U.H X)
  square {X Y : _} (hx : SP X) (hy : SP Y) (g : X ⟶ Y) :
    (f hy).Square (f hx) (T.pull g) (U.pull g)
  pic {X : _} (hx : SP X) (l : Pic X.left) :
    f hx _ (T.c X l) = c • U.c X l

lemma base_sp (K : Type) [Field K] : SP (basePt K) :=
  ⟨(OpenImm.of_isIso (𝟙 _)).etale.smooth, Proper.of_isIso (𝟙 _)⟩

namespace Rescale

variable {σ : R →+* S} {T : HTheory K R} {U : HTheory K S}
variable [ProjectiveFacts K] (a : Rescale σ T U)
  (ht : T.Numerical) (hu : U.Numerical)

include ht hu

lemma scale (front : HasFronts K) (hx : SPD X d) :
    ScaleIntegral T U (a.f hx.toSP) d (a.c^d) := by
  obtain ⟨p⟩ := front _ _ hx
  exact .of_front ht hu hx hx (Equiv.refl p.Dots) (a.pic _ _)
    (a.f (base_sp K)) (fun _ => a.square _ _ _)

lemma tensor {e : ℕ} (hx : SPD X d) (hy : SPD Y e) :
    TensorTransport T U (a.f hx.toSP) (a.f hy.toSP) (a.f (hx.box hy).toSP) :=
  ⟨ht.toBasic.pairing hx hy, hu.toBasic.pairing hx hy, a.square _ _ _, a.square _ _ _⟩

lemma ch (hx : SP X) {V : QC X.left} {r : ℕ} (h : V.HasRank r) (n : ℕ) :
    a.f hx _ (T.ch X V r n) = a.c^n • U.ch X V r n :=
  ch_transport (ht.bundles.hasPower hx h) (hu.bundles.hasPower hx h)
    (a.square (hx.pb h) hx (pbMap X V)) a.ne (a.pic _ _) n

end Rescale

variable {T : HTheory K R} {U : HTheory L S} {σ : R →+* S}
variable {X' Y' : Over (spec L)}

lemma TensorTransport.twisted
    {f : GAlg.Semi σ (T.H X) (U.H X')} {g : GAlg.Semi σ (T.H Y) (U.H Y')}
    {w : GAlg.Semi σ (T.H (Box X Y)) (U.H (Box X' Y'))}
    (t : TensorTransport T U f g w) {c : S} (hc : c ≠ 0)
    (h : ScaleIntegral T U f d (c^d))
    {n : ℕ} {z : T.H (Box X Y) (2*n)} {z' : U.H (Box X' Y') (2*n)}
    (hz : w _ z = c^n • z') {a b : ℕ} (e : n+a=d+b) {i j : ℕ} (x : T.H X i) :
    U.opr X' Y' d (2*n) i j z' (c⁻¹^a • f _ x) =
      c⁻¹^b • g _ (T.opr X Y d (2*n) i j z x) := by
  have u := t.act h z i j x
  rw [hz,map_smul,LinearMap.smul_apply] at u
  apply smul_right_injective _ (pow_ne_zero (n+a) hc)
  dsimp only
  rw [map_smul,pow_add,mul_smul,smul_smul (c^a),inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hc),
    one_smul, u, ← pow_add,e,pow_add,mul_smul,smul_smul (c^b),inv_pow,
    mul_inv_cancel₀ (pow_ne_zero _ hc), one_smul]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

/-!
## The numerical package over a larger coefficient field
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

open scoped TensorProduct

variable {K R : Type} [Field K] [Field R] (S : Type) [Field S] [Algebra R S]
variable {T : HTheory K R}
variable {X : Over (spec K)} {d : ℕ}

def includeCoeff (T : HTheory K R) : Rescale (algebraMap R S) T (T.baseChange S) where
  c := 1
  ne := one_ne_zero
  f {Y} _ :=
    { f := fun _ => { (T.H Y).inc S with map_smul' := (T.H Y).inc_smul S }
      map_one := rfl
      map_cup := (T.H Y).inc_cup S }
  square _ _ g _ x := (T.baseChange_pull_inc S g x).symm
  pic _ _ := (one_smul _ _).symm

lemma BettiBounds.baseChange (h : T.BettiBounds) : (T.baseChange S).BettiBounds where
  finite {X} _ s i := by
    have := h.finite s i
    exact inferInstanceAs (Module.Finite S (S ⊗[R] T.H X i))
  zero s i hi := GAlg.baseChange_subsingleton S _ _ (h.zero s i hi)
  mirrors {X d i j} s e := by
    change Module.finrank S (S ⊗[R] T.H X i) = Module.finrank S (S ⊗[R] T.H X j)
    rw [Module.finrank_baseChange, Module.finrank_baseChange, h.mirrors s e]

namespace Numerical

lemma lift_inc (p : Front X d) (x : T.H X 0) :
    p.lift (T.baseChange S) ((T.H X).inc S x) = (T.H X).inc S (p.lift T x) := by
  rw [Front.lift, Front.lift, baseChange_c, GAlg.inc_cup, GAlg.inc_pow]

lemma base_surj (h : T.Numerical) (s : SPD X d) (p : Front X d) :
    Function.Surjective (p.lift (T.baseChange S)) := by
  intro x
  induction x using GAlg.baseChange_induction with
  | add _ _ hx hy =>
    obtain ⟨_,rfl⟩ := hx
    obtain ⟨_,rfl⟩ := hy
    exact ⟨_, map_add ..⟩
  | smul _ _ hx =>
    obtain ⟨_,rfl⟩ := hx
    exact ⟨_, map_smul ..⟩
  | inc y =>
    obtain ⟨_,rfl⟩ := h.surj s p y
    exact ⟨_, lift_inc ..⟩

private def tr (T : HTheory K R) (X : Over (spec K)) (d : ℕ) :
    (T.baseChange S).H X (2*d) →ₗ[S] S :=
  (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap.comp ((T.integral X d).baseChange S)

private lemma tr_inc (x : T.H X (2*d)) :
    tr S T X d ((T.H X).inc S x) = algebraMap R S (T.integral X d x) := by
  change (TensorProduct.AlgebraTensorModule.rid R S S) ((T.integral X d).baseChange S
    (1 ⊗ₜ x)) = _
  simp [Algebra.smul_def]

variable [ProjectiveFacts K]

private lemma tr_good (h : T.Numerical) (s : SPD X d) :
    (T.baseChange S).Integrates (tr S T X d) := by
  intro p x
  have := p.finite_dots
  let := Fintype.ofFinite p.Dots
  rw [finsum_eq_sum_of_fintype]
  induction x using GAlg.baseChange_induction with
  | inc y =>
    rw [lift_inc, tr_inc]
    rw [show ((T.baseChange S).H (basePt K)).one = (T.H (basePt K)).inc S
        (T.H (basePt K)).one from rfl,
      ← GAlg.inc_smul, h.integrates s, finsum_eq_sum_of_fintype]
    simp
  | add _ _ hx hy => simp [add_smul, hx, hy, Finset.sum_add_distrib]
  | smul _ _ hx => simp [mul_smul, hx, Finset.smul_sum]

theorem integral_inc (front : HasFronts K) (h : T.Numerical)
    (s : SPD X d) (x : T.H X (2*d)) :
    (T.baseChange S).integral X d ((T.H X).inc S x) = algebraMap R S (T.integral X d x) := by
  obtain ⟨p⟩ := front _ _ s
  rw [← (h.tr_good S s).eq_integral (h.toBasic.baseChange S).point.1 p (h.base_surj S s p)]
  exact tr_inc ..

theorem baseChange (front : HasFronts K) (h : T.Numerical) : (T.baseChange S).Numerical where
  toBasic := h.toBasic.baseChange S
  toBettiBounds := h.toBettiBounds.baseChange S
  bundles := h.bundles.baseChange S
  integrates s := Classical.epsilon_spec ⟨_, h.tr_good S s⟩
  surj := h.base_surj S
  positive {X d} s hx l hl := by
    obtain ⟨m,n,hm,hn,e⟩ := h.positive s hx l hl
    refine ⟨m,n,hm,hn,?_⟩
    have v : ((T.baseChange S).H X).pow ((T.baseChange S).c X l) d =
        (T.H X).inc S ((T.H X).pow (T.c X l) d) := ((T.H X).inc_pow S _ _).symm
    rw [v,h.integral_inc S front s]
    simpa using congrArg (algebraMap R S) e
  pieces s u _ hf x := by
    induction x using GAlg.baseChange_induction with
    | add _ _ hx hy => simp [hx,hy,Finset.sum_add_distrib]
    | smul _ _ hx => simp [hx,Finset.mul_sum]
    | inc y =>
      rw [h.integral_inc S front s, h.pieces s u hf, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [baseChange_pull_inc, h.integral_inc S front (u i)]

end Numerical
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
