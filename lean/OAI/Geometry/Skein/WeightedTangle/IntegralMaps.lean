import OAI.Geometry.Skein.WeightedTangle.CentralPotential
import OAI.Geometry.Skein.WeightedTangle.Localization

/-!
Constant arrows, retractions, rescalings and opposites extend from the integral theory to its
localization.
-/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing PhasedTangle FramedFamily Function

variable {A B : OrdinaryTheory} {G : BareTheory}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {R : DenseEmbedding G A} {T : TwistedTheory A}
variable {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M}
  {t : WeightedTangle.Boundary N} {x y z : DecoratedTangle s}

namespace IntegralConstants
variable (I : IntegralConstants R T)

/-- Reduction of integral constant. -/
private def reduceConst :=
  (TwistSystem.reduceHom T.toTwistSystem).comp (I.const (x := x) (y := y))

private lemma reduceConst_bij (x y : DecoratedTangle s) :
    Bijective (I.reduceConst (x := x) (y := y)) := by
  have transfer {X : Labels} {C : Interpretation X} {s : Site M} {x y x' y' : ClosedTerm X True s}
      {V : Type} [Zero V] {f : V → C.homology x y} (hf : Bijective f) (g : V → C.homology x' y')
      (h : ∀ v, C.arrow _ _ (f v) = C.arrow _ _ (g v)) : Bijective g := by
    have a : x = x' := congrArg Arrow.src (h 0)
    have b : y = y' := congrArg Arrow.tgt (h 0)
    cases a; cases b
    have e : f = g := funext fun v => C.arrow_injective _ _ (h v)
    exact e ▸ hf
  exact transfer (f := R.map (x := x) (y := y)) (R.ff s ⟨x⟩ x y) _ (fun v => I.reduceHom v)

/-- Integral leading coefficient. -/
def constantCoefficient :=
  (I.reduceConst.inv (I.reduceConst_bij x y)).comp T.reduceHom

lemma constantCoefficient_const (a : (G.dg s).cohomHom x y) :
    I.constantCoefficient (I.const a) = a :=
  I.reduceConst.inv_apply (I.reduceConst_bij x y) a

lemma map_constantCoefficient (u : T.integralHom x y) :
    R.mapArrow (I.constantCoefficient u) = A.interpretation.arrow _ _ (T.reduceHom u) := by
  rw [I.reduceHom]
  exact congrArg (A.interpretation.arrow _ _) (I.reduceConst.apply_inv (I.reduceConst_bij x y)
      (T.reduceHom u))

lemma constantCoefficient_w (u : T.integralHom x y) : I.constantCoefficient (T.w _ ⋄ u) = 0 := by
  have h : T.reduceHom (T.w (ClosedTerm.weightZero T.labels y)) = 0 :=
    T.positivePower_reduces _ (by decide)
  rw [constantCoefficient, Morita.CohomologyMap.comp_apply, TwistSystem.reduceHom_mul, h, map_zero,
      LinearMap.zero_apply, map_zero]

variable (div : KernelDivisibleByW T.toTwistSystem)

include div in
lemma exists_peel (u : T.integralHom x y) :
    ∃ v, u - I.const (I.constantCoefficient u) = T.w _ ⋄ v := by
  apply div
  rw [map_sub]
  exact sub_eq_zero.mpr (I.reduceConst.apply_inv (I.reduceConst_bij x y) (T.reduceHom u)).symm

include div in
lemma split (n : ℤ) (u : T.integralHom x y) :
    ∃ v, T.fraction n u = T.fraction n (I.const (I.constantCoefficient u)) +
      T.fraction (n-1) v := by
  obtain ⟨v, hv⟩ := I.exists_peel div u
  have h := congrArg (T.fraction n) hv
  rw [map_sub, TwistSystem.w, TwistSystem.fraction_roll] at h
  exact ⟨v, (sub_eq_iff_eq_add'.mp h)⟩

variable (sep : SeparatedAtZero T.toTwistSystem)

include sep in

private lemma w_cancel {u v : T.integralHom x y}
    (h : T.w _ ⋄ u = T.w _ ⋄ v) : u = v := by
  apply sep.into
  have a := congrArg (T.fraction 1) h
  rw [TwistSystem.w, TwistSystem.fraction_roll, TwistSystem.fraction_roll, add_neg_cancel,
      TwistSystem.fraction_zero, TwistSystem.fraction_zero] at a
  exact a

include div sep in
private lemma peeling (x y : DecoratedTangle s) :
    ∃ p : Module.End ℂ (T.integralHom x y),
      ∀ u, u - I.const (I.constantCoefficient u) = T.w _ ⋄ p u := by
  choose p hp using (I.exists_peel (x := x) (y := y) div)
  refine ⟨⟨⟨p, ?_⟩, ?_⟩, hp⟩
  · intro u v
    apply w_cancel sep
    rw [map_add, ← hp, ← hp, ← hp, map_add, map_add]
    abel
  · intro c u
    change p (c • u) = c • p u
    apply w_cancel sep
    rw [map_smul, ← hp, ← hp, map_smul, map_smul, smul_sub]

section Expansion

variable (p : Module.End ℂ (T.integralHom x y))

private def fractionSeries (n : ℤ) :
    T.integralHom x y →ₗ[ℂ] Algebra.LaurentSeriesAtInfinity ((G.dg s).cohomHom x y) where
  toFun u := ⟨fun j => if j ≤ n then I.constantCoefficient ((p ^ (n-j).toNat) u) else 0,
    n, fun j h => ite_eq_right (not_le.mpr h)⟩
  map_add' u v := by
    apply Algebra.LaurentSeriesAtInfinity.ext; intro j
    rw [Algebra.LaurentSeriesAtInfinity.add_eq]; dsimp [Algebra.LaurentSeriesAtInfinity.coeffFun]
    split
    · rw [map_add, map_add]
    · rw [add_zero]
  map_smul' c u := by
    apply Algebra.LaurentSeriesAtInfinity.ext; intro j
    rw [Algebra.LaurentSeriesAtInfinity.smul_eq]; dsimp [Algebra.LaurentSeriesAtInfinity.coeffFun]
    split
    · rw [map_smul, map_smul]
    · rw [smul_zero]

private lemma fractionSeries_coeff (n : ℤ) (u : T.integralHom x y) (j : ℤ) :
    I.fractionSeries p n u j = if j ≤ n then I.constantCoefficient ((p ^ (n-j).toNat) u) else 0 :=
      rfl

private lemma fractionSeries_w
    (hp : ∀ u, p (T.w _ ⋄ u) = u)
    (n : ℤ) (u : T.integralHom x y) :
    I.fractionSeries p n (T.w _ ⋄ u) = I.fractionSeries p (n-1) u := by
  apply Algebra.LaurentSeriesAtInfinity.ext; intro j
  rw [fractionSeries_coeff, fractionSeries_coeff]
  rcases lt_trichotomy j n with h|rfl|h
  · rw [ite_eq_left (by omega), ite_eq_left (by omega),
      show (n-j).toNat = (n-1-j).toNat + 1 by omega, pow_succ, Module.End.mul_apply, hp]
  · rw [ite_eq_left le_rfl, ite_eq_right (by omega), sub_self,
      Int.toNat_zero, pow_zero, Module.End.one_apply, constantCoefficient_w]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma balanced
    (hp : ∀ u, p (T.w _ ⋄ u) = u) :
    LocalizationAtW.Balanced (I.fractionSeries p) := by
  intro n m hm u
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by have := hm rfl; omega⟩
  induction k generalizing n with
  | zero =>
    change I.fractionSeries p n (T.inversePower false _ 0 hm ⋄ u) = I.fractionSeries p (n + 0) u
    rw [TwistSystem.zero, Morita.id_cohomComp, add_zero]
  | succ k ih =>
    have hk : AllowedPole false (-(k:ℤ)) := fun _ => by omega
    have e (z : ClosedTerm T.labels True (.weightZero s ⟨y⟩)) :
        T.inversePower false z (-(k.succ : ℤ)) hm =
          T.w z ⋄ T.inversePower false z (-(k : ℤ)) hk := by
      rw [TwistSystem.w, TwistSystem.add]
      congr 1
      omega
    rw [e, Morita.cohomComp_assoc, I.fractionSeries_w p hp, ih]
    congr 2
    omega

end Expansion

structure ExpansionData where
  expand {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} :
    T.laurentHom x y →ₗ[ℂ] Algebra.LaurentSeriesAtInfinity ((G.dg s).cohomHom x y)
  bound {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (n : ℤ) (u : T.integralHom x y) :
    (expand (T.fraction n u)).Bound n
  single {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (n : ℤ) (a : (G.dg s).cohomHom x y) :
    expand (T.fraction n (I.const a)) = Algebra.LaurentSeriesAtInfinity.single n a

include div sep in
private lemma exists_expansionData (loc : LocalizationAtW T.toTwistSystem) :
    Nonempty I.ExpansionData := by
  have makeScore {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M}
      (x y : DecoratedTangle s) :
      ∃ score : T.laurentHom x y →ₗ[ℂ] Algebra.LaurentSeriesAtInfinity ((G.dg s).cohomHom x y),
        (∀ n u, (score (T.fraction n u)).Bound n) ∧
        ∀ n a, score (T.fraction n (I.const a)) = Algebra.LaurentSeriesAtInfinity.single n a := by
    obtain ⟨p, peel⟩ := I.peeling div sep x y
    have hp (u) : p (T.w _ ⋄ u) = u := by
      apply w_cancel sep
      rw [← peel, constantCoefficient_w, map_zero, sub_zero]
    have hc (a) : p (I.const a) = 0 := by
      apply w_cancel sep
      rw [← peel, constantCoefficient_const, sub_self, map_zero]
    obtain ⟨q, hq⟩ := loc.descends _ (I.balanced p hp)
    refine ⟨q, ?_, ?_⟩
    · intro n u j h
      rw [hq, fractionSeries_coeff, ite_eq_right (not_le.mpr h)]
    · intro n a
      apply Algebra.LaurentSeriesAtInfinity.ext; intro j
      rw [hq, fractionSeries_coeff, Algebra.LaurentSeriesAtInfinity.single_eq]
      rcases lt_trichotomy j n with h|rfl|h
      · rw [ite_eq_left h.le, ite_eq_right h.ne,
          show (n-j).toNat = (n-j-1).toNat + 1 by omega,
          pow_succ, Module.End.mul_apply, hc, map_zero, map_zero]
      · rw [ite_eq_left le_rfl, ite_eq_left rfl, sub_self, Int.toNat_zero, pow_zero,
          Module.End.one_apply, constantCoefficient_const]
      · rw [ite_eq_right (not_le.mpr h), ite_eq_right h.ne']
  refine ⟨⟨(fun {_ _ x y} => (makeScore x y).choose), ?_, ?_⟩⟩
  · intro M s x y
    exact (makeScore x y).choose_spec.1
  · intro M s x y
    exact (makeScore x y).choose_spec.2

variable {I : IntegralConstants R T}

namespace ExpansionData
variable (p : I.ExpansionData)

include div in
lemma top (n : ℤ) (u : T.integralHom x y) :
    p.expand (T.fraction n u) n = I.constantCoefficient u := by
  obtain ⟨v, e⟩ := I.split div n u
  rw [e, map_add, p.single, Algebra.LaurentSeriesAtInfinity.add_eq,
      p.bound (n-1) v (by omega), add_zero, Algebra.LaurentSeriesAtInfinity.single_eq, ite_eq_left rfl]

variable (loc : LocalizationAtW T.toTwistSystem)

include div loc in

lemma tighten {j : ℤ} {a : T.laurentHom x y} (h : (p.expand a).Bound j) :
    ∃ u, a = T.fraction j u := by
  obtain ⟨n, u, e⟩ := loc.fraction a
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n ≤ j + k := ⟨(n-j).toNat, by omega⟩
  induction k generalizing n u with
  | zero =>
    have en : n ≤ j := by omega
    exact ⟨_, e.trans (T.fraction_roll_up en u).symm⟩
  | succ k ih =>
    by_cases en : n ≤ j
    · exact ⟨_, e.trans (T.fraction_roll_up en u).symm⟩
    have hv := h (lt_of_not_ge en)
    rw [e, p.top div] at hv
    obtain ⟨v, b⟩ := I.split div n u
    rw [hv, map_zero, map_zero, zero_add] at b
    exact ih (n-1) v (e.trans b) (by omega)

include div sep loc in
lemma injective (x y : DecoratedTangle s) :
    Injective (p.expand (x := x) (y := y)) := by
  intro a b e
  apply sub_eq_zero.mp
  apply sep.vanish
  intro n
  apply p.tighten div loc
  rw [map_sub, e, sub_self]
  exact Algebra.LaurentSeriesAtInfinity.bound_zero

include div loc in
lemma grade {d} {a : T.laurentHom x y} (g : Morita.Homogeneous d a) (j : ℤ) :
    Morita.Homogeneous (d + Algebra.LaurentSeriesAtInfinity.degreeShift j) (p.expand a j) := by
  obtain ⟨n, u, rfl, gu⟩ := loc.fractionGrade g
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n < j + k := ⟨(n-j).toNat + 1, by omega⟩
  clear g
  induction k generalizing n u with
  | zero =>
    rw [p.bound n u (by omega)]
    exact Morita.Homogeneous.zero
  | succ k ih =>
    by_cases en : j = n
    · subst n
      rw [p.top div]
      exact I.constantCoefficient.map_degree gu
    obtain ⟨v, e⟩ := I.split div n u
    have gm := I.const.map_degree (I.constantCoefficient.map_degree gu)
    have gv : Morita.Homogeneous d (T.fraction (n-1) v) := by
      rw [← add_sub_cancel_left (T.fraction n (I.const (I.constantCoefficient u)))
          (T.fraction (n-1) v), ← e]
      exact (T.fraction_grade gu).sub (T.fraction_grade gm)
    obtain ⟨w, b, gw⟩ := T.exists_graded_fraction gv
    rw [e, map_add, p.single, Algebra.LaurentSeriesAtInfinity.add_eq,
        Algebra.LaurentSeriesAtInfinity.single_eq, ite_eq_right en, zero_add, ← b]
    exact ih (n-1) w gw (by omega)

lemma laurentPower (x : DecoratedTangle s) (n : ℤ) :
    p.expand (T.laurentPower (ClosedTerm.weightZero T.labels x) n) =
      Algebra.LaurentSeriesAtInfinity.single n ((G.dg s).one x) := by
  rw [← TwistSystem.fraction_one, ← I.one, p.single]

end ExpansionData

include div in

lemma test_monomials {V : Type} [AddCommGroup V] [Module ℂ V]
    (loc : LocalizationAtW T.toTwistSystem) (l : ℤ)
    (f g : T.laurentHom x y → Algebra.LaurentSeriesAtInfinity V)
    (f_add : ∀ a b, f (a+b) = f a + f b)
    (g_add : ∀ a b, g (a+b) = g a + g b)
    (f_cost : ∀ n u, (f (T.fraction n u)).Bound (n+l))
    (g_cost : ∀ n u, (g (T.fraction n u)).Bound (n+l))
    (eq : ∀ n a, f (T.fraction n (I.const a)) = g (T.fraction n (I.const a)))
    (b : T.laurentHom x y) :
    f b = g b := by
  obtain ⟨n, u, rfl⟩ := loc.fraction b
  apply Algebra.LaurentSeriesAtInfinity.ext; intro j
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n+l < j + k := ⟨(n+l-j).toNat + 1, by omega⟩
  induction k generalizing n u with
  | zero =>
    have h : n+l < j := by omega
    rw [f_cost n u h, g_cost n u h]
  | succ k ih =>
    obtain ⟨v, e⟩ := I.split div n u
    rw [e, f_add, g_add, eq, Algebra.LaurentSeriesAtInfinity.add_eq,
        Algebra.LaurentSeriesAtInfinity.add_eq, ih (n-1) v (by omega)]

namespace ExpansionData
variable (p : I.ExpansionData)
variable (loc : LocalizationAtW T.toTwistSystem)

include div loc in
lemma zip (a : T.laurentHom y z) (b : T.laurentHom x y) :
    p.expand (a ⋄ b) = Algebra.LaurentSeriesAtInfinity.convolution (G.dg s).mul (p.expand a)
      (p.expand b) := by
  obtain ⟨l, v, e⟩ := loc.fraction b
  refine test_monomials (I := I) div loc l
    (fun a : T.laurentHom y z => p.expand (a ⋄ b))
    (fun a => Algebra.LaurentSeriesAtInfinity.convolution (G.dg s).mul (p.expand a) (p.expand b))
    ?_ ?_ ?_ ?_ ?_ a
  · intro a c
    rw [map_add, LinearMap.add_apply, map_add]
  · intro a c
    rw [map_add, map_add, LinearMap.add_apply]
  · intro n u
    rw [e, TwistSystem.fraction_mul]
    exact p.bound _ _
  · intro n u
    rw [e]
    exact Algebra.LaurentSeriesAtInfinity.Bound.convolution _ (p.bound n u) (p.bound l v)
  intro n u
  refine test_monomials (I := I) div loc n
    (fun b : T.laurentHom x y => p.expand (T.fraction n (I.const u) ⋄ b))
    (fun b => Algebra.LaurentSeriesAtInfinity.convolution (G.dg s).mul (p.expand (T.fraction n (I.const u))) (p.expand b))
    ?_ ?_ ?_ ?_ ?_ b
  · intro a c; rw [map_add, map_add]
  · intro a c; rw [map_add, map_add]
  · intro m w
    rw [TwistSystem.fraction_mul, add_comm m n]
    exact p.bound _ _
  · intro m w
    rw [add_comm m n]
    exact Algebra.LaurentSeriesAtInfinity.Bound.convolution _ (p.bound n _) (p.bound m _)
  · intro m w
    rw [TwistSystem.fraction_mul, ← I.mul, p.single, p.single, p.single,
        Algebra.LaurentSeriesAtInfinity.single_convolution_single]

open ExtendScalars

variable {x' y' : DecoratedTangle t}

include div loc in
lemma coefficient_map {F : Morita.CohomologyMap (T.integral.complex
        (ClosedTerm.weightZero T.labels x) (ClosedTerm.weightZero T.labels y))
                         (T.integral.complex (ClosedTerm.weightZero T.labels x') (ClosedTerm.weightZero T.labels y'))}
    {F' : Morita.CohomologyMap (T.laurent.complex (ClosedTerm.weightZero T.labels x)
          (ClosedTerm.weightZero T.labels y))
               (T.laurent.complex (ClosedTerm.weightZero T.labels x') (ClosedTerm.weightZero T.labels y'))}
    {k : ℂˣ} (up : Upper k F F')
    (φ : Morita.CohomologyMap ((G.dg s).homComplex x y) ((G.dg t).homComplex x' y'))
    (c : ∀ u, F (I.const u) = I.const (φ u)) (a : T.laurentHom x y) (n : ℤ) :
    p.expand (F' a) n = factor k n • φ (p.expand a n) := by
  let d (n : ℤ) := factor k n • φ.toLinearMap
  suffices p.expand (F' a) = Algebra.LaurentSeriesAtInfinity.diagonal d (p.expand a) by rw [this]; rfl
  refine test_monomials (I := I) div loc 0
    (fun a => p.expand (F' a))
    (fun a => Algebra.LaurentSeriesAtInfinity.diagonal d (p.expand a)) ?_ ?_ ?_ ?_ ?_ a
  · intro a b; rw [map_add, map_add]
  · intro a b; rw [map_add, map_add]
  · intro m u
    rw [up, map_smul, add_zero]
    exact (p.bound m (F u)).smul _
  · intro m u
    rw [add_zero]
    exact (p.bound m u).diagonal d
  · intro m u
    rw [up, c, map_smul, p.single, p.single, Algebra.LaurentSeriesAtInfinity.diagonal_single]
    exact (map_smul (Algebra.LaurentSeriesAtInfinity.single m) (factor k m) (φ u)).symm

include div loc in

lemma exists_laurentArrow_of_upper {q : Site N} {b c : ClosedTerm T.labels True q}
    (site : q = Site.weightZero t ⟨x'⟩)
    {F : Morita.CohomologyMap (T.integral.complex (ClosedTerm.weightZero T.labels x)
          (ClosedTerm.weightZero T.labels y)) (T.integral.complex b c)}
    {F' : Morita.CohomologyMap (T.laurent.complex (ClosedTerm.weightZero T.labels x)
          (ClosedTerm.weightZero T.labels y)) (T.laurent.complex b c)}
    {k : ℂˣ} (up : Upper k F F')
    (φ : Morita.CohomologyMap ((G.dg s).homComplex x y) ((G.dg t).homComplex x' y'))
    (h : ∀ u, HEq (T.integral.arrow _ _ (F (I.const u))) (T.integral.arrow _ _ (I.const (φ u))))
    (a : T.laurentHom x y) :
    ∃ v : T.laurentHom x' y',
      HEq (T.laurent.arrow _ _ (F' a)) (T.arrow _ _ v) ∧
      ∀ n, p.expand v n = factor k n • φ (p.expand a n) := by
  subst q
  have sb : b = ClosedTerm.weightZero T.labels x' := congrArg Arrow.src (eq_of_heq (h 0))
  have sc : c = ClosedTerm.weightZero T.labels y' := congrArg Arrow.tgt (eq_of_heq (h 0))
  subst b; subst c
  exact ⟨F' a, HEq.rfl,
    p.coefficient_map div loc up φ (fun u => T.integral.arrow_injective _ _ (eq_of_heq (h u))) a⟩

end ExpansionData

open ExtendScalars

def ExpansionData.laurentExpansion (p : I.ExpansionData) (loc : LocalizationAtW T.toTwistSystem)
    (div : KernelDivisibleByW T.toTwistSystem) (sep : SeparatedAtZero T.toTwistSystem) :
      LaurentExpansion R T where
  expand := p.expand
  grade g n := p.grade div loc g n
  laurentPower := p.laurentPower
  expand_mul := p.zip div loc
  injective := p.injective div sep loc
  bound u := by rw [← TwistSystem.fraction_zero]; exact p.bound _ _
  reduceHom u := by rw [← TwistSystem.fraction_zero, p.top div, I.map_constantCoefficient]
  const := T.localizeHom.comp I.const
  single a := by rw [Morita.CohomologyMap.comp_apply, ← TwistSystem.fraction_zero, p.single]
  move a b r s u n := by
    have up : Upper 1
        ((T.transport false).move (.weightZero T.labels a r s) (.weightZero T.labels b r s))
        ((T.transport true).move (.weightZero T.labels a r s) (.weightZero T.labels b r s)) := by
      intro i v
      rw [factor_one, one_smul, T.move_fraction]
    have e := p.coefficient_map div loc up
      (G.move a b r s) (fun a' => (I.move a b r s a').symm) u n
    rw [factor_one, one_smul] at e
    exact e
  push f big x y u := by
    let w := f.insert (fun _ => x)
    let c := Term.weightZero (g := True) T.labels (fun _ => ⟨x⟩) ⟨w⟩ f big
    have up : Upper 1
        ((T.action false).act c (x := ClosedTerm.weightZero T.labels x) (y := ClosedTerm.weightZero T.labels y))
        ((T.action true).act c) := by
      intro n v
      rw [factor_one, one_smul, T.act_fraction]
    obtain ⟨v, hv, h⟩ := p.exists_laurentArrow_of_upper div loc rfl up
      ((G.unary f).mapCohomology (i := x) (i' := y)) (fun a => heq_of_eq (I.push f big a)) u
    exact ⟨v, eq_of_heq hv, fun n => by rw [h, factor_one, one_smul]⟩

theorem exists_laurentExpansion (I : IntegralConstants R T) (loc : LocalizationAtW T.toTwistSystem)
    (div : KernelDivisibleByW T.toTwistSystem) (sep : SeparatedAtZero T.toTwistSystem) :
    ∃ H : LaurentExpansion R T, I.Align H := by
  obtain ⟨p⟩ := I.exists_expansionData div sep loc
  exact ⟨p.laurentExpansion loc div sep, fun _ => rfl⟩

def expansionData {H : LaurentExpansion R T} (al : I.Align H) : I.ExpansionData where
  expand := H.expand
  bound n u :=
    (H.clears (show T.Clears n (T.fraction n u) u from rfl)).1
  single n a := by
    rw [TwistSystem.fraction_eq, al, H.expand_mul, H.laurentPower, H.single,
        Algebra.LaurentSeriesAtInfinity.single_convolution_single, add_zero, Morita.id_cohomComp]

end IntegralConstants

end

end OAI.Geometry.Skein.WeightedTangle

/-! ## Extension of regular changes -/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing PhasedTangle FramedFamily Function

variable {A B : OrdinaryTheory} {G : BareTheory}

variable {R : DenseEmbedding G A} {T : TwistedTheory A} {U : TwistedTheory B}
variable {I : IntegralConstants R T} {H : LaurentExpansion R T}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG ExtendScalars

namespace IntegralRescaling
variable {k : ℝ} {h : 0 < k}

private def unit (k : ℝ) (h : 0 < k) : ℂˣ :=
  Units.mk0 (k : ℂ) (by exact_mod_cast h.ne')

private lemma resizes (J : IntegralRescaling I k h) : Resizes (unit k h) J.map :=
  fun x _ hn => J.inversePower x hn

/-- Extend positive rescalings. -/
def extend (J : IntegralRescaling I k h) (loc : LocalizationAtW T.toTwistSystem)
    (div : KernelDivisibleByW T.toTwistSystem) (al : I.Align H) : RegularRescaling H k h where
  key := J.key
  map := Resizes.pour J.resizes loc
  laurentPower x n := (Resizes.upper J.resizes loc x x).laurentPower (J.map.map_one x) n
  integralMap := J.map
  localizeHom u := (Resizes.upper J.resizes loc _ _).localizeHom u
  reduceHom := J.reduceHom
  rescaleCoefficients {_ s x y} u :=
    (IntegralConstants.expansionData al).exists_laurentArrow_of_upper div loc
      ((Reweighting.scale k h).site_weightZero s ⟨x⟩)
      (Resizes.upper J.resizes loc (ClosedTerm.weightZero T.labels x) (ClosedTerm.weightZero T.labels y))
      (.id _) J.const u

end IntegralRescaling

def IntegralMap.extend (p : IntegralMap U T)
    (locU : LocalizationAtW U.toTwistSystem) (loc : LocalizationAtW T.toTwistSystem) :
    LaurentMap U T where
  label := p.label
  map := (PreservesPower.extend p.keeps locU loc).map

variable {v : TheoryMap B A} {t : WeightGrading v}

def IntegralRetraction.extend (J : IntegralRetraction T U t)
    (loc : LocalizationAtW T.toTwistSystem) (locU : LocalizationAtW U.toTwistSystem) :
    LaurentRetraction T U t := by
  let cup := PreservesPower.extend J.keeps loc locU
  let cap (b : Bool) := PreservesPower.extend (J.down b).keeps locU loc
  exact {
    down := fun b => (J.down b).extend locU loc
    up := J.up
    cancel := J.cancel
    join := cup.map
    «over» := J.over
    weightProjection := J.weightProjection
    off := J.off.extend locU locU
    overProjection := J.overProjection
    factor := J.factor
    agree := by
      intro M s x y a
      obtain ⟨n, u, rfl⟩ := locU.fraction a
      change (cap true).map.mapArrow (U.fractionArrow n (U.integral.arrow _ _ u)) =
        (cap false).map.mapArrow (U.fractionArrow n (U.integral.arrow _ _ u))
      rw [LocalizationLift.fractionArrow, LocalizationLift.fractionArrow, J.agree]
    sectioned := by
      intro M s b a
      change (cap b).map.mapArrow (cup.map.mapArrow a) = a
      obtain ⟨n, u, rfl⟩ := loc.fractionArrow a
      rw [cup.fractionArrow, (cap b).fractionArrow, J.sectioned]
  }

namespace IntegralOpposite
variable {f : G.Flip} (J : IntegralOpposite I f)
variable {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {x y z : ClosedTerm T.labels True s}

def turn :
    Morita.CohomologyMap (T.integral.complex x y) (T.integral.complex (J.minus.closedTerm y)
        (J.minus.closedTerm x)) :=
  J.map.map

lemma turn_one (x : ClosedTerm T.labels True s) :
    J.turn (T.integral.one x) = T.integral.one (J.minus.closedTerm x) :=
  J.map.map_one x

lemma turn_mul {u : T.integral.homology y z} {v : T.integral.homology x y} {d e}
    (gu : Morita.Homogeneous d u) (gv : Morita.Homogeneous e v) :
    J.turn (u ⋄ v) = koszulSign d e • (J.turn v ⋄ J.turn u) := by
  rw [koszulSign_comm]
  exact (J.map.map_mul u v).trans
    (op_mul (S := T.integral.category s.minus) (J.turn.map_degree gv) (J.turn.map_degree gu))

private lemma sign (n : ℤ) (d : Degree) :
    koszulSign (-Algebra.LaurentSeriesAtInfinity.degreeShift n) d = 1 := by
  have h := Curved.koszulSign_add_degreeShift 0 d (-n) 0
  rw [zero_add, ← zero_sub n, Algebra.LaurentSeriesAtInfinity.degreeShift_sub,
      Algebra.LaurentSeriesAtInfinity.degreeShift_zero, add_zero, zero_sub] at h
  simpa [koszulSign] using h

lemma scales (x y : ClosedTerm T.labels True s) :
    Scales 1 (J.turn (x := x) (y := y)) := by
  intro u n hn
  rw [factor_one, one_smul]
  induction u using (T.integral.complex x y).coh.cx.toGrading.induction with
  | A => simp only [map_add, *]
  | H _ _ h =>
    have b :
        J.turn (T.inversePower false y n hn) = T.inversePower false (J.minus.closedTerm y) n hn :=
      J.inversePower y hn
    rw [J.turn_mul (T.grade false y n hn) h, IntegralOpposite.sign, one_smul, b]
    exact (T.comm false _ hn).symm

private def reversal (J : IntegralOpposite I f) (loc : LocalizationAtW T.toTwistSystem) :
    Reversal T where
  minus := J.minus
  map {_ _ x y} := (J.scales x y).up loc

variable (loc : LocalizationAtW T.toTwistSystem)

private lemma upper (x y : ClosedTerm T.labels True s) :
    Upper 1 (J.turn (x := x) (y := y)) (J.reversal loc).map :=
  (J.scales x y).formula loc

private lemma reverses (n : ℤ) (u : T.integral.homology x y) :
    (J.reversal loc).map (T.fraction n u) = T.fraction n (J.turn u) :=
  (J.upper loc x y).plain n u

private lemma over_fraction (n : ℤ) (u : Arrow T.integral s) :
    (J.reversal loc).over (T.fractionArrow n u) =
      T.fractionArrow n (J.map.mapArrow u).unop :=
  congrArg (T.laurent.arrow _ _) (J.reverses loc n u.val)

def extend (J : IntegralOpposite I f) (loc : LocalizationAtW T.toTwistSystem) :
    ReflectionEquivalence T where
  toReversal := J.reversal loc
  ff x y := (J.upper loc x y).bijective (J.scales x y) loc loc (J.ff x y)
  one x := (J.upper loc x x).one (J.turn_one x)
  laurentPower x n := by
    have h := (J.upper loc x x).laurentPower (J.turn_one x) n
    rw [factor_one, one_smul] at h
    exact h
  mul := by
    intro M s x y z a b d e ga gb
    obtain ⟨n, u, rfl, gu⟩ := loc.fractionGrade ga
    obtain ⟨m, v, rfl, gv⟩ := loc.fractionGrade gb
    rw [TwistSystem.fraction_mul, J.reverses, J.reverses, J.reverses, J.turn_mul gu gv,
        Curved.koszulSign_add_degreeShift, map_smul, add_comm n m]
    exact congrArg (koszulSign d e • ·)
      (T.fraction_mul m n (J.turn v) (J.turn u)).symm
  action P a := by
    obtain ⟨n, u, rfl⟩ := loc.fractionArrow a
    rw [T.applyContext_fraction, over_fraction, over_fraction, J.map.action,
        T.applyContext_fraction]
    rfl
  move x y a := by
    obtain ⟨n, u, rfl⟩ := loc.fraction a
    rw [T.move_fraction, J.reverses, J.reverses]
    have e : J.turn ((T.transport false).move x y u) =
        (T.transport false).move ((J.minus.termMap True).closedPath y) ((J.minus.termMap True).closedPath x) (J.turn u) :=
      J.map.closedPath x y u
    rw [e]
    exact (T.move_fraction ((J.minus.termMap True).closedPath y)
        ((J.minus.termMap True).closedPath x)
      n (J.turn u)).symm

lemma localizeHom (u : T.integral.homology x y) :
    (J.extend loc).map (T.localizeHom u) = T.localizeHom (J.turn u) :=
  (J.upper loc x y).localizeHom u

lemma respectsCoefficients (div : KernelDivisibleByW T.toTwistSystem) (al : I.Align H) :
    (J.extend loc).PreservesExpansion H f := by
  intro M s x y u
  obtain ⟨v, hv, e⟩ := (IntegralConstants.expansionData al).exists_laurentArrow_of_upper div loc
    (Site.minus_weightZero s ⟨x⟩)
    (J.upper loc (ClosedTerm.weightZero T.labels x) (ClosedTerm.weightZero T.labels y))
    f.map J.const u
  refine ⟨v, hv, fun n => ?_⟩
  have h := e n
  rw [factor_one, one_smul] at h
  exact h

end IntegralOpposite

end

end OAI.Geometry.Skein.WeightedTangle
