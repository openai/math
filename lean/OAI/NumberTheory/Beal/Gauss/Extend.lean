module

public import OAI.NumberTheory.Beal.Gauss.Lift
import OAI.NumberTheory.Beal.Gauss.Limit
import OAI.NumberTheory.Beal.Gauss.Interpolate
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {ν A B : Type} [Field A] [Field B]

/-- Compose a ring model with passage to fractions. -/
private theorem model_fraction {I R : Type} [CommRing R] [IsDomain R]
    [Algebra R B] [IsFractionRing R B]
    (u : Ultrafilter I) (eval : I → R →+* A)
    (h : ∀ r, r ≠ 0 → ∀ᶠ i in u, eval i r ≠ 0) :
    ∃ φ : I → B → A, Price.Model u φ ∧
      ∀ r, ∀ᶠ i in u, φ i (algebraMap R B r) = eval i r := by
  let e : R →+* Germ (u : Filter I) A := {
    toFun r := ↑(fun i => eval i r)
    map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun i => map_one _)
    map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun i => map_zero _)
    map_add' r s := Germ.coe_eq.mpr (Eventually.of_forall fun i => map_add _ _ _)
    map_mul' r s := Germ.coe_eq.mpr (Eventually.of_forall fun i => map_mul _ _ _)
  }
  have ie : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro r eq
    by_contra ne
    have hz : ∀ᶠ i in u, eval i r = 0 := Germ.coe_eq.mp eq
    obtain ⟨i, h1,h2⟩ := ((h _ ne).and hz).exists
    exact h1 h2
  let k : B →+* Germ (u : Filter I) A := IsFractionRing.lift ie
  have hrep (g : Germ (u : Filter I) A) : ∃ x : I → A, ↑x = g := by
    exact Germ.inductionOn g (fun x => ⟨x,rfl⟩)
  choose rep hr using fun b => hrep (k b)
  refine ⟨fun i b => rep b i, ⟨?_,?_,?_,?_⟩,?_⟩
  · exact Germ.coe_eq.mp ((hr _).trans (map_zero _))
  · exact Germ.coe_eq.mp ((hr _).trans (map_one _))
  · intro x y
    exact Germ.coe_eq.mp (show ((rep (x+y) : I → A) : Germ (u : Filter I) A) = ↑(rep x + rep y) by
      rw [Germ.coe_add,hr,hr,hr,map_add])
  · intro x y
    exact Germ.coe_eq.mp (show ((rep (x*y) : I → A) : Germ (u : Filter I) A) = ↑(rep x * rep y) by
      rw [Germ.coe_mul,hr,hr,hr,map_mul])
  · intro r
    exact Germ.coe_eq.mp ((hr _).trans (IsFractionRing.lift_algebraMap ie r))

open MvPolynomial
section

private theorem poly_upper (w : ν → ℝ) (f : A → ℝ) (P : MvPolynomial ν A) :
    ∃ b : ℝ, ∀ {v : AbsoluteValue A ℝ} (_h : ∀ c, v c ≤ f c)
      {I : Type} {u : Ultrafilter I} {x : I → ν → A}, Orthogonal v u x w →
      ∀ᶠ i in u, v (eval (x i) P) ≤ b := by
  let r (d : ν →₀ ℕ) := Real.exp (wt d w) + 1
  refine ⟨∑ d : P.support, r d.val * f (P.coeff d.val), ?_⟩
  intro v h I u x hx
  have he (d : P.support) : ∀ᶠ i in u, v (mon d.val (x i)) ≤ r d.val :=
    (hx.mon_lim d.val).eventually (ge_mem_nhds (lt_add_one _))
  filter_upwards [eventually_all.mpr he] with i hi
  change v (eval₂Hom (RingHom.id _) (x i) P) ≤ _
  rw [expand (P := P) (D := P.support) (fun _ => id)]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_mul, RingHom.id_apply]
  exact mul_le_mul (hi d) (h _) (v.nonneg _) ((v.nonneg _).trans (hi d))

private theorem poly_lower (w : ν → ℝ) (f : A → ℝ) {P : MvPolynomial ν A} (hP : P ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ {v : AbsoluteValue A ℝ} (_h : ∀ c, v c ≤ f c)
      {I : Type} {u : Ultrafilter I} {x : I → ν → A}, Orthogonal v u x w →
      ∀ᶠ i in u, b < v (eval (x i) P) := by
  obtain ⟨d,hd⟩ : ∃ d, P.coeff d ≠ 0 := by
    by_contra! h
    exact hP (MvPolynomial.ext _ _ fun d => by simp [h])
  let c := P.coeff d
  let r := max (f c⁻¹) 0 + 1
  have rp : 0 < r := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  refine ⟨_, mul_pos (Real.exp_pos (wt d w)) (inv_pos.mpr rp), ?_⟩
  intro v h I u x hx
  have lt : (v c)⁻¹ < r := by
    rw [← map_inv₀]
    exact ((h _).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  filter_upwards [hx.dom P.support (fun t => P.coeff t.val)
    ⟨d,mem_support_iff.mpr hd⟩ _
    (mul_lt_mul_of_pos_left ((inv_lt_comm₀ rp (v.pos hd)).mpr lt) (Real.exp_pos _))]
    with i hi
  change _ < v (eval₂Hom (RingHom.id _) (x i) P)
  rw [expand (P := P) (D := P.support) (fun _ => id)]
  exact hi

variable [Algebra (MvPolynomial ν A) B] [IsFractionRing (MvPolynomial ν A) B]

private theorem fraction_upper (w : ν → ℝ) (f : A → ℝ) (y : B) :
    ∃ b : ℝ, ∀ {v : AbsoluteValue A ℝ} (_h : ∀ c, v c ≤ f c)
      {I : Type} {u : Ultrafilter I} {x : I → ν → A}, Orthogonal v u x w →
      ∀ φ : I → B → A, Price.Model u φ →
        (∀ P : MvPolynomial ν A, ∀ᶠ i in u, φ i (algebraMap _ B P) = eval (x i) P) →
        ∀ᶠ i in u, v (φ i y) ≤ b := by
  obtain ⟨P,Q,hQ,eq⟩ := IsFractionRing.div_surjective (MvPolynomial ν A) y
  have qne : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  have rel : y * algebraMap _ B Q = algebraMap _ B P := by
    rw [← eq, div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ B)).mpr qne)]
  obtain ⟨b,hb⟩ := poly_upper w f P
  obtain ⟨c,hc0,hc⟩ := poly_lower w f qne
  refine ⟨b/c, ?_⟩
  intro v h I u x hx φ m a
  filter_upwards [hb h hx,hc h hx,m.mul y (algebraMap _ B Q),a P,a Q]
    with i hi hj hk hp hq
  rw [rel,hp,hq] at hk
  rw [hk,map_mul] at hi
  exact (le_div_iff₀ hc0).mpr ((mul_le_mul_of_nonneg_left hj.le (v.nonneg _)).trans hi)

end

private abbrev Vars := ℝ × ℕ

private def radius : Vars → ℝ := fun j => -j.1

section
variable [Algebra (MvPolynomial Vars A) B]

private def arena : Arena A B :=
  ⟨(algebraMap (MvPolynomial Vars A) B).comp C,
   fun s n => algebraMap (MvPolynomial Vars A) B (X (s,n))⟩

private def label [Finite ν] (w : ν → ℝ) (j : ν) : Vars :=
  (w j, Arena.num ν j)

private theorem label_inj [Finite ν] (w : ν → ℝ) : Function.Injective (label w) :=
  fun _ _ h => (Arena.num ν).injective (congrArg Prod.snd h)

private theorem arena_eval [Finite ν] (w : ν → ℝ) (P : MvPolynomial ν A) :
    arena.eval w P = algebraMap _ B (rename (label w) P) := by
  have : arena.eval w = (algebraMap _ B).comp (rename (R := A) (label w)).toRingHom := by
    ext
    · simp [arena]
    · simp [arena, Arena.x, label]
  rw [this]; rfl

variable [IsFractionRing (MvPolynomial Vars A) B]

private theorem inj [Finite ν] (w : ν → ℝ) :
    Function.Injective ((arena : Arena A B).eval w) := by
  intro x y h
  rw [arena_eval, arena_eval] at h
  exact rename_injective _ (label_inj w) ((IsFractionRing.injective _ B) h)

private theorem extending : Extending (arena : Arena A B) := by
  let a : Arena A B := arena
  intro f
  choose g hg using fraction_upper (B := B) radius f
  refine ⟨g, fun v P vf vd => ?_⟩
  obtain ⟨u,hu⟩ := orthogonal_eval v P.ultra vd radius
  let x (i : Vars → Aˣ) (j : Vars) : A := i j
  have hx : Orthogonal v u x radius := hu id Function.injective_id
  have hne : ∀ R : MvPolynomial Vars A, R ≠ 0 → ∀ᶠ i in u, eval (x i) R ≠ 0 := by
    intro R hn
    obtain ⟨c,hc,h⟩ := poly_lower radius f hn
    exact (h vf hx).mono fun _ hi e => (hc.trans hi).ne' (v.eq_zero.mpr e)
  obtain ⟨φ,m,ev⟩ := model_fraction (B := B) u _ hne
  have b (y) := hg y vf hx φ m ev
  obtain ⟨z,Q,hz,hQ⟩ := price_limit m (fun y => ⟨_,b y⟩) (fun _ => P)
  have emb (y : A) : ∀ᶠ i in u, φ i (a.emb y) = y :=
    (ev (C y)).mono fun i hi => hi.trans (eval_C ..)
  have eq {X : Type} [Finite X] (L : Layout Plane X) (T : X → A) :
      Q.real L (a.emb ∘ T) = P.real L T := by
    refine tendsto_nhds_unique_of_eventuallyEq (hQ.real m L _) tendsto_const_nhds ?_
    filter_upwards [eventually_all.mpr (fun t => emb (T t))] with i hi
    rw [show φ i ∘ a.emb ∘ T = T from funext hi]
  have gen (s n) : z (a.var s n) = Real.exp (-s) := by
    refine tendsto_nhds_unique_of_eventuallyEq (hz _) (hx.variable_lim (s,n)) ?_
    filter_upwards [ev (X (s,n))] with i hi
    exact congrArg v (hi.trans (eval_X ..))
  have onto (b : ℝ) (hb : 0 < b) : ∃ y, z y = b :=
    ⟨a.var (-Real.log b) 0, by rw [gen,neg_neg,Real.exp_log hb]⟩
  refine ⟨⟨z,Q,onto⟩, ⟨fun w => inj w,gen,?_⟩, fun y => le_of_tendsto (hz y) (b y),
    fun y => tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
      ((emb y).mono fun i hi => congrArg v hi), eq⟩
  intro ν X _ _ w L s hs hL T D hD d hd
  have hxe : Orthogonal v u (fun i => x i ∘ label w) (-w) :=
    hu _ (label_inj w)
  have conv : Tendsto (fun i => P.real L (eval (x i ∘ label w) ∘ T)) u
      (𝓝 (Q.real L (a.eval w ∘ T))) := by
    refine (hQ.real m L _).congr' ?_
    filter_upwards [eventually_all.mpr (fun t => ev (rename (label w) (T t)))] with i hi
    congr 1
    ext t
    simp only [Function.comp_apply, a, arena_eval, hi, eval_rename]
  change Q.real L (a.emb ∘ _) - _ ≤ _
  rw [eq]
  simpa only [map_neg,sub_eq_add_neg] using hxe.interpolate P hs hL hD hd conv

end

public theorem exists_extending (A : Type) [Field A] [CharZero A] :
    ∃ (B : Type) (_ : Field B) (_ : CharZero B) (a : Arena A B), Extending a :=
  ⟨FractionRing (MvPolynomial Vars A), inferInstance, inferInstance, arena, extending⟩

end OAI.NumberTheory.Beal.Gauss
