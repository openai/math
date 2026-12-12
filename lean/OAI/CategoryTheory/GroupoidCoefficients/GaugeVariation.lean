import OAI.CategoryTheory.GroupoidCoefficients.OddDerivations
import OAI.CategoryTheory.GroupoidCoefficients.ShuffleCharacters

/-!
An odd infinitesimal change at the endpoints of a shuffle character determines its variation.
-/

/-! Tangent gauge changes of shuffle points. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct
open _root_.CategoryTheory

open OAI.RepresentationTheory.Graded OAI.Algebra.BigradedComplex SuperAlgebra

variable {U V W : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (L : Grading ℂ U) (M : Grading ℂ V) (N : Grading ℂ W)

namespace Shuffle

variable {A B C : SuperAlgebra}

/-! Cup with tangent. -/

theorem flip_convolution (f g : shuffle L →ₗ[ℂ] A) :
    flipSign A.L ∘ₗ convolution L f g =
      convolution L (flipSign A.L ∘ₗ f) (flipSign A.L ∘ₗ g) :=
  convolution_post _ _ _ _ (A.gra.scale_mul minus)

theorem leibniz_convolution (h : A ⟶ B) (d : A →ₗ[ℂ] B)
    (e : ∀ x y, d (x*y) = d x * h y + flipSign B.L (h x) * d y)
    (f g : shuffle L →ₗ[ℂ] A) :
    d ∘ₗ convolution L f g =
      convolution L (d ∘ₗ f) (h.lin ∘ₗ g) +
      convolution L (flipSign B.L ∘ₗ h.lin ∘ₗ f) (d ∘ₗ g) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.add_apply, convolution_apply, convolution_apply,
      convolution_apply]
  generalize delta L x = t
  induction t with
  | add => simp only [map_add, *]; abel
  | tmul => simp [tensorEvaluate_tmul, e]

section Speed
variable {L}

def tangent (p : Point L A.dual) : shuffle L →ₗ[ℂ] A :=
  Dual.tangent A ∘ₗ p.hom.lin

theorem tangent_apply (p : Point L A.dual) (x) :
    tangent p x = Dual.tangent A (p.hom x) := rfl

theorem tangent_mul (p q : Point L A.dual) :
    tangent (p*q) =
      convolution L (tangent p) (post L (Dual.body A) q).hom.lin +
      convolution L (flipSign A.L ∘ₗ (post L (Dual.body A) p).hom.lin) (tangent q) := by
  rw [tangent, lin_mul]
  exact leibniz_convolution L (Dual.body A) _ (Dual.tangent_mul A) _ _

theorem body_incl (p : Point L A) :
    post L (Dual.body A) (post L (Dual.incl A) p) = p :=
  Point.ext_apply fun _ => Dual.body_incl ..

theorem tangent_incl (p : Point L A) :
    tangent (post L (Dual.incl A) p) = 0 :=
  LinearMap.ext fun _ => Dual.tangent_incl ..

theorem tangent_one : tangent (1 : Point L A.dual) = 0 := by
  rw [←map_one (post L (Dual.incl A)), tangent_incl]

private theorem flip_identity :
    flipSign A.L ∘ₗ (1 : Point L A).hom.lin = convolutionUnit L A := by
  apply LinearMap.ext
  intro x
  rw [lin_one, LinearMap.comp_apply, convolutionUnit_apply, map_smul, flipSign, A.gra.scale_unit]

theorem tangent_inv {p : Point L A.dual} (hp : post L (Dual.body A) p = 1) :
    tangent (p⁻¹) = - tangent p := by
  have e := tangent_mul (p⁻¹) p
  rw [inv_mul_cancel, tangent_one, map_inv, hp, inv_one, flip_identity,
      lin_one, convolution_unit_right, convolution_unit_left] at e
  exact eq_neg_of_add_eq_zero_left e.symm

end Speed

section Linear

def of0 (f : U →ₗ[ℂ] A) (hf : PreservesParity L A.L f) (sq : ∀ u v, f u * f v = 0) :
    Point L A :=
  let r := (1 : Point L A).hom
  let s := r.lin + f ∘ₗ coeff L
  have s_apply (x) : s x = r x + f (coeff L x) := rfl
  point {
    alg := .ofLinearMap s
      (by simp only [s_apply, coeff_one, map_zero, add_zero, map_one])
      (by
        intro x y
        rw [s_apply, s_apply, s_apply, map_mul, coeff_mul,
          map_add, map_smul, map_smul, add_mul, mul_add, mul_add, sq,
          add_zero, add_assoc]
        have e (x) : r x = aug L x • 1 := one_apply x
        rw [e, e, mul_smul_comm _ (f _), mul_one, smul_mul_assoc _ _ (f _), one_mul])
    even x := by
      change s _ = flipSign _ (s _)
      rw [s_apply, s_apply, r.flip, (degree_coeff L).scale, hf, map_add]
  }

variable (f : U →ₗ[ℂ] A) (hf : PreservesParity L A.L f)
  (sq : ∀ u v, f u * f v = 0)

theorem of0_apply (x) :
    (of0 L f hf sq).hom x = aug L x • 1 + f (coeff L x) := by
  change (1 : Point L A).hom x + _ = _
  rw [one_apply, LinearMap.comp_apply]

theorem of0_letter (u) : (of0 L f hf sq).hom (letter L u) = f u := by
  simp [of0_apply]

end Linear

/-- Infinitesimal gauge. -/
structure Gauge (A : SuperAlgebra) where
  a : U →ₗ[ℂ] A
  odd (u) : a (flipSign L u) = - flipSign A.L (a u)

namespace Gauge
variable {L M}

theorem ext {g g' : Gauge L A} (h : ∀ u, g.a u = g'.a u) : g = g' := by
  have e := LinearMap.ext h
  cases g; cases g'; cases e; rfl

variable (g : Gauge L A)

/-- Change ring by f and auxiliary parameter by c. -/
def push (c : ℂ) (f : A ⟶ B) : Gauge L B where
  a := c • (f.lin ∘ₗ g.a)
  odd _ := by simp [g.odd, f.flip]

theorem a_push (c : ℂ) (f : A ⟶ B) (u) :
    (g.push c f).a u = c • f (g.a u) := rfl

def pull (M : Grading ℂ V) (f : V →ₗ[ℂ] U) (hf : PreservesParity M L f) :
    Gauge M A where
  a := g.a ∘ₗ f
  odd u := by simp [hf u, g.odd]

theorem a_pull (f : V →ₗ[ℂ] U) (hf : PreservesParity M L f) (u) :
    (g.pull M f hf).a u = g.a (f u) := rfl

private def insert : U →ₗ[ℂ] A.dual :=
  LinearMap.mul ℂ A.dual (Dual.eta A) ∘ₗ (Dual.incl A).lin ∘ₗ g.a

private theorem even_insert : PreservesParity L A.dual.L g.insert := by
  intro u
  change Dual.eta A * Dual.incl A (g.a _) =
    flipSign _ (Dual.eta A * Dual.incl A (g.a _))
  rw [g.odd, map_neg, mul_neg, (Dual.incl A).flip, A.dual.gra.scale_mul, Dual.flip_eta,
      neg_mul]

private theorem sq_insert (u v) : g.insert u * g.insert v = 0 := by
  change Dual.eta A * _ * (Dual.eta A * _) = _
  rw [← mul_assoc, mul_assoc (Dual.eta A), Dual.mul_eta, ← mul_assoc, Dual.eta_sq,
    zero_mul, zero_mul]

def alpha : shuffle L →ₗ[ℂ] A := g.a ∘ₗ coeff L

theorem alpha_one : g.alpha 1 = 0 := by simp [alpha]

theorem alpha_letter (u) :
    g.alpha (letter L u) = g.a u := by simp [alpha]

theorem alpha_cons (u x) :
    g.alpha (cons L u x) = aug L x • g.a u := by simp [alpha]

/-- The associated point over odd duals. -/
def beta : Point L A.dual :=
  of0 L _ g.even_insert g.sq_insert

theorem beta_apply (x) :
    g.beta.hom x =
      aug L x • 1 + Dual.eta A * Dual.incl A (g.a (coeff L x)) :=
  of0_apply L _ _ _ x

theorem body_beta : post L (Dual.body A) g.beta = 1 :=
  Point.ext_apply fun x => by simp [hom_post, beta_apply, one_apply]

theorem tangent_beta : tangent g.beta = g.alpha := by
  apply LinearMap.ext
  intro x
  simp [tangent_apply, beta_apply, alpha]

theorem post_beta (c : ℂ) (f : A ⟶ B) :
    post L (Dual.map c f) g.beta = (g.push c f).beta :=
  Point.ext_apply fun x => by simp [hom_post, beta_apply, a_push]

theorem pre_beta (f : V →ₗ[ℂ] U) (hf : PreservesParity M L f) :
    pre M L f hf g.beta = (g.pull M f hf).beta :=
  Point.ext_apply fun x => by simp [hom_pre, beta_apply, a_pull]

theorem family_beta {X : Type} {O : RepresentationTheory.Algebraic.CoordinateRing X}
    {g : X → Gauge L A}
    (hg : ∀ u, RepresentationTheory.Algebraic.IsPolynomial O (fun x => (g x).a u)) :
    Family O (fun x => (g x).beta) := by
  intro s
  simp only [beta_apply]
  exact (RepresentationTheory.Algebraic.IsPolynomial.const _).add
    ((RepresentationTheory.Algebraic.IsPolynomial.const _).mul ((hg _).map (Dual.incl A).lin))

end Gauge

attribute [scoped simp] body_incl tangent_incl tangent_one of0_letter
  Gauge.a_push Gauge.a_pull Gauge.alpha_one Gauge.alpha_letter Gauge.alpha_cons
  Gauge.body_beta Gauge.tangent_beta
attribute [scoped ext] Gauge.ext

variable {L M}

section Vary

variable (a b : Gauge L A) (p : Point L A)

def vary : Point L A.dual :=
  (a.beta)⁻¹ * post L (Dual.incl A) p * b.beta

theorem body_vary : post L (Dual.body A) (vary a b p) = p := by
  simp [vary]

theorem tangent_vary :
    tangent (vary a b p) =
      convolution L (flipSign A.L ∘ₗ p.hom.lin) b.alpha - convolution L a.alpha p.hom.lin := by
  rw [vary, tangent_mul, map_mul, map_inv, Gauge.body_beta, Gauge.body_beta,
    body_incl, inv_one, one_mul, lin_one, convolution_unit_right, Gauge.tangent_beta,
    tangent_mul, tangent_inv a.body_beta, body_incl, tangent_incl, map_zero, add_zero,
    Gauge.tangent_beta, map_neg, LinearMap.neg_apply]
  abel

theorem tangent_vary_letter (u) :
    Dual.tangent A ((vary a b p).hom (letter L u)) = b.a u - a.a u := by
  rw [← tangent_apply, tangent_vary, LinearMap.sub_apply, convolution_letter, convolution_letter]
  simp [flipSign, A.gra.scale_unit]

theorem post_vary (c : ℂ) (f : A ⟶ B) :
    post L (Dual.map c f) (vary a b p) =
      vary (a.push c f) (b.push c f) (post L f p) := by
  have e : Dual.incl A ≫ Dual.map c f = f ≫ Dual.incl B :=
    SuperAlgebra.Hom.ext (Dual.map_incl c f)
  rw [vary, vary, map_mul, map_mul, map_inv, Gauge.post_beta, Gauge.post_beta,
    ← post_comp, ← post_comp, e]

theorem pre_vary (f : V →ₗ[ℂ] U) (hf : PreservesParity M L f) :
    pre M L f hf (vary a b p) =
      vary (a.pull M f hf) (b.pull M f hf) (pre M L f hf p) := by
  rw [vary, vary, map_mul, map_mul, map_inv, Gauge.pre_beta, Gauge.pre_beta, post_pre]

theorem vary_mul (c : Gauge L A) (q : Point L A) :
    vary a b p * vary b c q = vary a c (p*q) := by
  simp only [vary, mul_assoc, map_mul, mul_inv_cancel_left]

theorem vary_one (a : Gauge L A) : vary a a 1 = 1 := by
  simp [vary]

theorem family_vary {X : Type} {O : RepresentationTheory.Algebraic.CoordinateRing X}
    {a b : X → Gauge L A} {p : X → Point L A}
    (ha : ∀ u, RepresentationTheory.Algebraic.IsPolynomial O (fun x => (a x).a u)) (hb : ∀ u,
        RepresentationTheory.Algebraic.IsPolynomial O (fun x => (b x).a u))
    (hp : Family O p) :
    Family O (fun x => vary (a x) (b x) (p x)) :=
  ((Gauge.family_beta ha).inv.mul
    (hp.post (f := fun _ => Dual.incl A) (fun _ => .const _))).mul
    (Gauge.family_beta hb)

end Vary

section Square

private def σ : (shuffle L →ₗ[ℂ] A) →ₗ[ℂ] (shuffle L →ₗ[ℂ] A) :=
  LinearMap.llcomp ℂ (shuffle L) A A (flipSign A.L)

private theorem σ_convolution (f g : shuffle L →ₗ[ℂ] A) :
    σ (convolution L f g) = convolution L (σ f) (σ g) :=
  flip_convolution ..

private theorem σσ (f : shuffle L →ₗ[ℂ] A) : σ (σ f) = f :=
  LinearMap.ext fun _ => flipSign_flipSign _ _

private theorem convolution_σ_alpha (a : Gauge L A)
    (sq : ∀ u v, a.a u * a.a v = 0) :
    convolution L (σ a.alpha) a.alpha = 0 := by
  apply convolution_eq_zero
  intro x y
  change flipSign A.L (a.a (coeff L x)) * a.a (coeff L y) = 0
  rw [← neg_neg (flipSign A.L _), ← a.odd, neg_mul, sq, neg_zero]

private theorem square_calc (d : A →ₗ[ℂ] A) (hd : Dual.OddDerivation (𝟙 A) d)
    (f u v : shuffle L →ₗ[ℂ] A)
    (zu : convolution L (σ u) u = 0) (zv : convolution L (σ v) v = 0)
    (du : d ∘ₗ u = 0) (dv : d ∘ₗ v = 0)
    (df : d ∘ₗ f = convolution L (σ f) v - convolution L u f) :
    d ∘ₗ (d ∘ₗ f) = 0 := by
  have prod (x y : shuffle L →ₗ[ℂ] A) :
      d ∘ₗ convolution L x y = convolution L (d ∘ₗ x) y + convolution L (σ x) (d ∘ₗ y) :=
    leibniz_convolution L _ _ hd.mul x y
  have a : d ∘ₗ σ f = - σ (d ∘ₗ f) :=
    LinearMap.ext fun _ => hd.odd _
  rw [df, LinearMap.comp_sub, prod, prod, du, dv, map_zero, add_zero, map_zero (convolution L),
      LinearMap.zero_apply, zero_add, a, df, map_sub σ, σ_convolution, σ_convolution, σσ, neg_sub,
      map_sub (convolution L), LinearMap.sub_apply, convolution_assoc, convolution_assoc _ f, zv, map_zero,
      map_sub, ← convolution_assoc _ _ u f, zu, map_zero, LinearMap.zero_apply]
  abel

theorem square_vary (d : A →ₗ[ℂ] A) (hd : Dual.OddDerivation (𝟙 A) d)
    (a b : Gauge L A) (p : Point L A)
    (sa : ∀ u v, a.a u * a.a v = 0) (sb : ∀ u v, b.a u * b.a v = 0)
    (da : ∀ u, d (a.a u) = 0) (db : ∀ u, d (b.a u) = 0)
    (dp : ∀ x, d (p.hom x) = Dual.tangent A ((vary a b p).hom x)) (x) :
    d (d (p.hom x)) = 0 := by
  have e : d ∘ₗ p.hom.lin = tangent (vary a b p) := LinearMap.ext dp
  rw [tangent_vary] at e
  have := DFunLike.congr_fun
    (square_calc d hd p.hom.lin a.alpha b.alpha (convolution_σ_alpha a sa) (convolution_σ_alpha b sb)
       (LinearMap.ext fun _ => da _) (LinearMap.ext fun _ => db _) e) x
  exact this

/-- Same check, assuming the derivation is given as a morphism into duals. -/
theorem square_velocity (f : A ⟶ A.dual) (hf : f ≫ Dual.body A = 𝟙 A)
    (a b : Gauge L A) (p : Point L A)
    (sa : ∀ u v, a.a u * a.a v = 0) (sb : ∀ u v, b.a u * b.a v = 0)
    (da : ∀ u, Dual.velocity f (a.a u) = 0)
    (db : ∀ u, Dual.velocity f (b.a u) = 0)
    (dp : post L f p = vary a b p) (x) :
    Dual.velocity f (Dual.velocity f (p.hom x)) = 0 :=
  square_vary _ (hf ▸ Dual.vector f) a b p sa sb da db
    (fun x => by rw [← dp]; rfl) x

end Square

theorem alpha_convolution_cons (a : Gauge L A) (f : shuffle L →ₗ[ℂ] A) (u x) :
    convolution L a.alpha f (cons L u x) = a.a u * f x := by
  have e : a.alpha ∘ₗ cons L u =
      LinearMap.mul ℂ A (a.a u) ∘ₗ convolutionUnit L A := by
    apply LinearMap.ext
    intro y
    change a.alpha (cons L u y) = a.a u * convolutionUnit L A y
    rw [Gauge.alpha_cons, convolutionUnit_apply, mul_smul_comm, mul_one]
  rw [convolution_cons, Gauge.alpha_one, zero_mul, zero_add, e, convolution_left_mul,
    convolution_unit_left]
  rfl

theorem tangent_vary_cons (a b : Gauge L A) (p : Point L A) (u x) :
    Dual.tangent A ((vary a b p).hom (cons L u x)) =
      convolution L (flipSign A.L ∘ₗ p.hom.lin) b.alpha (cons L u x) -
        a.a u * p.hom x := by
  rw [← tangent_apply, tangent_vary, LinearMap.sub_apply, alpha_convolution_cons, Hom.lin_apply]

end Shuffle

end

end OAI.CategoryTheory.GroupoidCoefficients
