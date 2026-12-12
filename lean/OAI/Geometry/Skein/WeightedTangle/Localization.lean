import OAI.CategoryTheory.BigradedDG.TensorTwists
import OAI.Geometry.Skein.WeightedTangle.OppositeTransport
import OAI.Geometry.Skein.WeightedTangle.TwistSystem

/-!
Fractions extend integral transport and the action of contexts to the localized theory.
-/

/-! ## Fractions at the arrow level -/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing PhasedTangle FramedFamily Function

variable {A B : OrdinaryTheory} {G : BareTheory}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {M N : Manifold.Collars.CollaredPiece 2} {s : Site M} {t : Site N}

namespace TwistSystem
variable (S : TwistSystem A)
variable {x y z : ClosedTerm S.labels True s}

def fraction (n : ℤ) : S.integral.homology x y →ₗ[ℂ] S.laurent.homology x y :=
  (Morita.IndexedCategory.mul _ (S.laurentPower y n)).comp S.localizeHom.toLinearMap

lemma fraction_eq (n : ℤ) (u : S.integral.homology x y) :
    S.fraction n u = S.laurentPower y n ⋄ S.localizeHom u := rfl

lemma fraction_zero (u : S.integral.homology x y) : S.fraction 0 u = S.localizeHom u := by
  rw [fraction_eq, laurentPower_zero, Morita.id_cohomComp]

lemma fraction_one (x : ClosedTerm S.labels True s) (n : ℤ) :
    S.fraction n (S.integral.one x) = S.laurentPower x n := by
  rw [fraction_eq, localizeHom_one, Morita.cohomComp_id]

lemma fraction_mul (n m : ℤ) (u : S.integral.homology y z) (v : S.integral.homology x y) :
    S.fraction n u ⋄ S.fraction m v = S.fraction (n+m) (u ⋄ v) := by
  rw [fraction_eq, fraction_eq, fraction_eq, Morita.cohomComp_assoc, ← Morita.cohomComp_assoc
      (S.localizeHom u),
      ← laurentPower_comm, Morita.cohomComp_assoc, ← Morita.cohomComp_assoc, laurentPower_add, localizeHom_mul]

lemma fraction_roll (n : ℤ) {m} (hm : AllowedPole false m) (u : S.integral.homology x y) :
    S.fraction n (S.inversePower false y m hm ⋄ u) = S.fraction (n+m) u := by
  rw [fraction_eq, fraction_eq, localizeHom_mul, localizeHom_inversePower, ← Morita.cohomComp_assoc,
      laurentPower_add]

lemma laurentPower_fraction (n m : ℤ) (u : S.integral.homology x y) :
    S.laurentPower y n ⋄ S.fraction m u = S.fraction (n+m) u := by
  rw [fraction_eq, fraction_eq, ← Morita.cohomComp_assoc, laurentPower_add]

lemma laurentPower_cancel_fraction (n : ℤ) (u : S.integral.homology x y) :
    S.laurentPower y (-n) ⋄ S.fraction n u = S.localizeHom u := by
  rw [laurentPower_fraction, neg_add_cancel, fraction_zero]

lemma fraction_eq_zero (n : ℤ) (u : S.integral.homology x y) :
    S.fraction n u = 0 ↔ S.localizeHom u = 0 := by
  constructor <;> intro h
  · rw [← S.laurentPower_cancel_fraction n, h, map_zero]
  · rw [fraction_eq, h, map_zero]

lemma fraction_roll_up {n m : ℤ} (h : n ≤ m) (u : S.integral.homology x y) :
    S.fraction m (S.inversePower false y (n-m) (fun _ => sub_nonpos.mpr h) ⋄ u) =
      S.fraction n u := by
  rw [fraction_roll, show m + (n - m) = n by abel]

lemma fraction_grade {n d} {u : S.integral.homology x y}
    (h : Morita.Homogeneous (d + Algebra.LaurentSeriesAtInfinity.degreeShift n) u) :
    Morita.Homogeneous d (S.fraction n u) := by
  convert (S.grade true y n (AllowedPole.free _)).mul (S.localizeHom.map_degree h) using 1
  abel
  rfl

lemma exists_graded_fraction {n d} {u : S.integral.homology x y}
    (h : Morita.Homogeneous d (S.fraction n u)) :
    ∃ v, S.fraction n v = S.fraction n u ∧ Morita.Homogeneous
      (d + Algebra.LaurentSeriesAtInfinity.degreeShift n) v := by
  have h' := (S.grade true y (-n) (AllowedPole.free _)).mul h
  change Morita.Homogeneous _ (S.laurentPower y (-n) ⋄ S.fraction n u) at h'
  rw [laurentPower_cancel_fraction] at h'
  rw [show -Algebra.LaurentSeriesAtInfinity.degreeShift (-n) + d = d +
      Algebra.LaurentSeriesAtInfinity.degreeShift n by
    rw [← zero_sub n, Algebra.LaurentSeriesAtInfinity.degreeShift_sub, Algebra.LaurentSeriesAtInfinity.degreeShift_zero]; abel] at h'
  have aux {X Y : Cochain} (f : Morita.CohomologyMap X Y) {u d} (hu : Morita.Homogeneous d (f u)) :
      ∃ v, f v = f u ∧ Morita.Homogeneous d v := by
    refine ⟨X.coh.cx.proj d u, ?_, X.coh.cx.mem_component.mpr (X.coh.cx.proj_idempotent ..)⟩
    exact (X.coh.cx.map_proj Y.coh.cx.toGrading f.toLinearMap (fun _ _ => f.map_degree) d u).trans
      (Y.coh.cx.mem_component.mp hu)
  obtain ⟨v, hv, gv⟩ := aux S.localizeHom h'
  exact ⟨v, by rw [fraction_eq, fraction_eq, hv], gv⟩

def fractionArrow (n : ℤ) (u : Arrow S.integral s) : Arrow S.laurent s :=
  S.laurent.arrow _ _ (S.fraction n u.val)

lemma fractionArrow_smul (n : ℤ) (u : Arrow S.integral s) (c : ℂ) :
    S.fractionArrow n (c • u) = c • S.fractionArrow n u :=
  congrArg (S.laurent.arrow _ _) (map_smul (S.fraction n) c u.val)

lemma fractionArrow_mul (n m : ℤ) {u v : Arrow S.integral s} (eq : u.src = v.tgt) :
    S.fractionArrow n u * S.fractionArrow m v = S.fractionArrow (n+m) (u * v) := by
  obtain ⟨y, z, a⟩ := u; obtain ⟨x, _, b⟩ := v; cases eq
  change S.laurent.arrow _ _ (S.fraction n a) * S.laurent.arrow _ _ (S.fraction m b) =
    S.fractionArrow _ (S.integral.arrow _ _ a * S.integral.arrow _ _ b)
  rw [← Interpretation.arrow_mul, ← Interpretation.arrow_mul, fraction_mul]
  rfl

end TwistSystem

namespace LocalizationAtW
variable {S : TwistSystem A} (loc : LocalizationAtW S)
variable {x y : ClosedTerm S.labels True s}
include loc

lemma fraction (a : S.laurent.homology x y) : ∃ n u, a = S.fraction n u := loc.clears a

lemma fractionGrade {d} {a : S.laurent.homology x y} (h : Morita.Homogeneous d a) :
    ∃ n u, a = S.fraction n u ∧ Morita.Homogeneous (d + Algebra.LaurentSeriesAtInfinity.degreeShift
        n) u := by
  obtain ⟨n, u, rfl⟩ := loc.fraction a
  obtain ⟨v, hv, gv⟩ := S.exists_graded_fraction h
  exact ⟨n, v, hv.symm, gv⟩

lemma fractionPair (a b : S.laurent.homology x y) :
    ∃ n u v, a = S.fraction n u ∧ b = S.fraction n v := by
  obtain ⟨n, u, rfl⟩ := loc.fraction a
  obtain ⟨m, v, rfl⟩ := loc.fraction b
  exact ⟨max n m, _, _, (S.fraction_roll_up (le_max_left ..) u).symm,
    (S.fraction_roll_up (le_max_right ..) v).symm⟩

lemma fractionArrow (a : Arrow S.laurent s) :
    ∃ n u, a = S.fractionArrow n u := by
  obtain ⟨x, y, a⟩ := a
  obtain ⟨n, u, rfl⟩ := loc.fraction a
  exact ⟨n, S.integral.arrow _ _ u, rfl⟩

lemma fractionArrow_grade {a : Arrow S.laurent s} {d} (h : a.grade d) :
    ∃ n u, a = S.fractionArrow n u ∧ u.grade (d + Algebra.LaurentSeriesAtInfinity.degreeShift
        n) := by
  obtain ⟨x, y, a⟩ := a
  change Morita.Homogeneous d a at h
  obtain ⟨n, u, rfl, hu⟩ := loc.fractionGrade h
  exact ⟨n, S.integral.arrow _ _ u, rfl, hu⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

omit loc in
/-- Compatibility with rolling an integral scalar into the denominator. -/
def Balanced (f : ℤ → S.integral.homology x y →ₗ[ℂ] V) : Prop :=
  ∀ n {m} (hm : AllowedPole false m) (u),
    f n (S.inversePower false y m hm ⋄ u) = f (n+m) u

lemma eq_of_fraction_eq {f : ℤ → S.integral.homology x y →ₗ[ℂ] V} (hf : LocalizationAtW.Balanced f)
    {n m : ℤ} {u v} (h : S.fraction n u = S.fraction m v) :
    f n u = f m v := by
  have same (k : ℤ) (u v : S.integral.homology x y) (e : S.fraction k u = S.fraction k v) :
      f k u = f k v := by
    obtain ⟨i, hi, he⟩ := loc.kernelTorsion (u-v)
      ((S.fraction_eq_zero k _).mp (by rw [map_sub, e, sub_self]))
    have hv := hf (k-i) hi (u-v)
    rw [he, map_zero, sub_add_cancel, map_sub] at hv
    exact sub_eq_zero.mp hv.symm
  let k := max n m
  have a : n ≤ k := le_max_left ..
  have b : m ≤ k := le_max_right ..
  have hv := same k _ _ (((S.fraction_roll_up a u).trans h).trans (S.fraction_roll_up b v).symm)
  rwa [hf, hf, show k+(n-k) = n by abel, show k+(m-k) = m by abel] at hv

lemma descends (f : ℤ → S.integral.homology x y →ₗ[ℂ] V) (hf : LocalizationAtW.Balanced f) :
    ∃ g : S.laurent.homology x y →ₗ[ℂ] V, ∀ n u, g (S.fraction n u) = f n u := by
  choose k u eq using fun a : S.laurent.homology x y => loc.fraction a
  let g a := f (k a) (u a)
  have formula (n v) : g (S.fraction n v) = f n v :=
    loc.eq_of_fraction_eq hf (eq (S.fraction n v)).symm
  refine ⟨⟨⟨g, ?_⟩, ?_⟩, formula⟩
  · intro a b
    obtain ⟨n, v, w, rfl, rfl⟩ := loc.fractionPair a b
    rw [← map_add, formula, formula, formula, map_add]
  · intro c a
    change g (c • a) = c • g a
    obtain ⟨n, v, rfl⟩ := loc.fraction a
    rw [← map_smul, formula, formula, map_smul]

end LocalizationAtW

namespace TwistedTheory
variable (T : TwistedTheory A)

lemma act_fraction (p : Context T.labels True t s) {x y : ClosedTerm T.labels True t}
    (n : ℤ) (u : T.integral.homology x y) :
    (T.action true).act p (T.fraction n u) = T.fraction n ((T.action false).act p u) := by
  have a : (T.action true).act p (T.localizeHom u) = T.localizeHom ((T.action false).act p u) :=
    T.laurent.arrow_injective _ _ (T.action_localization p (T.integral.arrow _ _ u)).symm
  have b : (T.action true).act p (T.laurentPower y n) = T.laurentPower _ n :=
    T.act_inversePower true p y _
  rw [TwistSystem.fraction_eq, TwistSystem.fraction_eq, FunctorialAction.act_mul, a, b]

lemma applyContext_fraction (p : Context T.labels True t s) (n : ℤ) (u : Arrow T.integral t) :
    (T.action true).applyContext p (T.fractionArrow n u) = T.fractionArrow n
      ((T.action false).applyContext p u) :=
  congrArg (T.laurent.arrow _ _) (T.act_fraction p n u.val)

lemma move_fraction {P : Topology.Prism} {s : P → Site M} {p q : P}
    (x y : ClosedPath T.labels True s p q) (n : ℤ) (u : T.integral.homology x.lo y.lo) :
    (T.transport true).move x y (T.fraction n u) = T.fraction n
      ((T.transport false).move x y u) := by
  have b : (T.transport true).move y y (T.laurentPower y.lo n) = T.laurentPower _ n :=
    T.move_inversePower true y _
  rw [TwistSystem.fraction_eq, TwistSystem.fraction_eq, (T.transport true).move_mul x y y, b,
      localizeHom_move]

end TwistedTheory

end

end OAI.Geometry.Skein.WeightedTangle

/-! ## Extending linear operations across localization -/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing PhasedTangle FramedFamily Function

variable {A B : OrdinaryTheory}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace ExtendScalars

variable {M N : Manifold.Collars.CollaredPiece 2} {s : Site M} {t : Site N}
variable {S : TwistSystem A} {T : TwistSystem B}
variable {x y : ClosedTerm S.labels True s} {x' y' : ClosedTerm T.labels True t}

def factor (k : ℂˣ) (n : ℤ) : ℂ := (k : ℂ) ^ (-n)

lemma factor_ne (k : ℂˣ) (n : ℤ) : factor k n ≠ 0 :=
  zpow_ne_zero _ (Units.ne_zero k)

lemma factor_add (k : ℂˣ) (n m : ℤ) :
    factor k (n+m) = factor k n * factor k m := by
  unfold factor
  rw [neg_add, zpow_add₀ (Units.ne_zero k)]

lemma factor_zero (k : ℂˣ) : factor k 0 = 1 := by simp [factor]

lemma factor_one (n : ℤ) : factor 1 n = 1 := by simp [factor]

/-- Input condition on the integral operation. -/
def Scales (k : ℂˣ) (F : Morita.CohomologyMap (S.integral.complex x y) (T.integral.complex x' y')) :
    Prop :=
  ∀ (u) {n} (hn : AllowedPole false n),
    F (S.inversePower false y n hn ⋄ u) = factor k n • (T.inversePower false y' n hn ⋄ F u)

/-- Characteristic equation for the extension. -/
def Upper (k : ℂˣ) (F : Morita.CohomologyMap (S.integral.complex x y) (T.integral.complex x' y'))
    (G : Morita.CohomologyMap (S.laurent.complex x y) (T.laurent.complex x' y')) : Prop :=
  ∀ n u, G (S.fraction n u) = factor k n • T.fraction n (F u)

lemma Scales.exists_upper {k : ℂˣ} {F : Morita.CohomologyMap (S.integral.complex x y)
      (T.integral.complex x' y')}
    (h : Scales k F) (loc : LocalizationAtW S) :
    ∃ G, Upper k F G := by
  let f (n : ℤ) : S.integral.homology x y →ₗ[ℂ] T.laurent.homology x' y' :=
    factor k n • ((T.fraction n).comp F.toLinearMap)
  have hf : LocalizationAtW.Balanced f := by
    intro n m hm u
    change factor k n • T.fraction n (F (S.inversePower false y m hm ⋄ u)) =
      factor k (n+m) • T.fraction (n+m) (F u)
    rw [h, map_smul, TwistSystem.fraction_roll, smul_smul, factor_add]
  obtain ⟨G, e⟩ := loc.descends f hf
  refine ⟨⟨G, ?_⟩, e⟩
  intro d a ga
  obtain ⟨n, u, rfl, gu⟩ := loc.fractionGrade ga
  rw [e]
  change Morita.Homogeneous d (factor k n • T.fraction n (F u))
  exact Morita.Homogeneous.smul (factor k n) (T.fraction_grade (n := n) (d := d) (F.map_degree gu))

variable {k : ℂˣ} {F : Morita.CohomologyMap (S.integral.complex x y) (T.integral.complex x' y')}

/-- Chosen arrow extension. -/
def Scales.up (h : Scales k F) (loc : LocalizationAtW S) :=
  (h.exists_upper loc).choose

lemma Scales.formula (h : Scales k F) (loc : LocalizationAtW S) :
    Upper k F (h.up loc) :=
  (h.exists_upper loc).choose_spec

namespace Upper
variable {G : Morita.CohomologyMap (S.laurent.complex x y) (T.laurent.complex x' y')}

lemma localizeHom (up : Upper k F G) (u : S.integral.homology x y) :
    G (S.localizeHom u) = T.localizeHom (F u) := by
  rw [← TwistSystem.fraction_zero, up, factor_zero, one_smul, TwistSystem.fraction_zero]

lemma plain (up : Upper 1 F G) (n : ℤ) (u : S.integral.homology x y) :
    G (S.fraction n u) = T.fraction n (F u) := by
  rw [up, factor_one, one_smul]

lemma injective (up : Upper k F G) (h : Scales k F)
    (loc : LocalizationAtW S) (loc' : LocalizationAtW T) (i : Injective F) :
    Injective G := by
  intro a b e
  suffices ∀ c, G c = 0 → c = 0 by
    exact sub_eq_zero.mp (this _ (by rw [map_sub, e, sub_self]))
  intro c hc
  obtain ⟨n, u, rfl⟩ := loc.fraction c
  rw [up, smul_eq_zero, TwistSystem.fraction_eq_zero] at hc
  obtain ⟨m, hm, hv⟩ := loc'.kernelTorsion _ (hc.resolve_left (factor_ne _ _))
  have hu : S.inversePower false y m hm ⋄ u = 0 :=
    i (by rw [h, hv, smul_zero, map_zero])
  rw [← sub_add_cancel n m, ← S.fraction_roll _ hm, hu, map_zero]

lemma surjective (up : Upper k F G)
    (loc' : LocalizationAtW T) (i : Surjective F) : Surjective G := by
  intro a
  obtain ⟨n, v, rfl⟩ := loc'.fraction a
  obtain ⟨u, rfl⟩ := i v
  exact ⟨(factor k n)⁻¹ • S.fraction n u, by
    rw [map_smul, up, smul_smul, inv_mul_cancel₀ (factor_ne k n), one_smul]⟩

lemma bijective (up : Upper k F G) (h : Scales k F)
    (loc : LocalizationAtW S) (loc' : LocalizationAtW T) (i : Bijective F) :
    Bijective G :=
  ⟨up.injective h loc loc' i.1, up.surjective loc' i.2⟩

lemma laurentPower {F : Morita.CohomologyMap (S.integral.complex x x) (T.integral.complex x' x')}
    {G : Morita.CohomologyMap (S.laurent.complex x x) (T.laurent.complex x' x')} (up : Upper k F G)
    (u : F (S.integral.one x) = T.integral.one x') (n : ℤ) :
    G (S.laurentPower x n) = factor k n • T.laurentPower x' n := by
  rw [← TwistSystem.fraction_one, up, u, TwistSystem.fraction_one]

lemma one {F : Morita.CohomologyMap (S.integral.complex x x) (T.integral.complex x' x')}
    {G : Morita.CohomologyMap (S.laurent.complex x x) (T.laurent.complex x' x')} (up : Upper k F G)
    (u : F (S.integral.one x) = T.integral.one x') :
    G (S.laurent.one x) = T.laurent.one x' := by
  rw [← TwistSystem.laurentPower_zero, up.laurentPower u, factor_zero, one_smul,
      TwistSystem.laurentPower_zero]

lemma mul {z : ClosedTerm S.labels True s} {z' : ClosedTerm T.labels True t}
    {F₁ : Morita.CohomologyMap (S.integral.complex z y) (T.integral.complex z' y')}
      {G₁ : Morita.CohomologyMap (S.laurent.complex z y) (T.laurent.complex z' y')}
    {F₂ : Morita.CohomologyMap (S.integral.complex x z) (T.integral.complex x' z')}
      {G₂ : Morita.CohomologyMap (S.laurent.complex x z) (T.laurent.complex x' z')}
    (up : Upper k F G) (up₁ : Upper k F₁ G₁) (up₂ : Upper k F₂ G₂)
    (loc : LocalizationAtW S) (prod : ∀ u v, F (u ⋄ v) = F₁ u ⋄ F₂ v) (a b) :
    G (a ⋄ b) = G₁ a ⋄ G₂ b := by
  obtain ⟨n, u, rfl⟩ := loc.fraction a
  obtain ⟨m, v, rfl⟩ := loc.fraction b
  rw [TwistSystem.fraction_mul, up, prod, factor_add, up₁, up₂]
  rw [map_smul (Morita.IndexedCategory.mul _), LinearMap.smul_apply, map_smul,
      TwistSystem.fraction_mul, smul_smul]

end Upper
end ExtendScalars

variable {T : TwistedTheory A} {U : TwistedTheory B} {F : TermMap T.labels U.labels True}
variable {p : TransportMap (T.transport false) (U.transport false) F}
variable {M : Manifold.Collars.CollaredPiece 2} {s : Site M}

namespace ExtendScalars

def Resizes (k : ℂˣ) (p : TransportMap (T.transport false) (U.transport false) F) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm T.labels True s) {n}
    (hn : AllowedPole false n),
    p.map (T.inversePower false x n hn) = factor k n • U.inversePower false _ n hn

namespace Resizes
variable {k : ℂˣ}

lemma scales (h : Resizes k p) (x y : ClosedTerm T.labels True s) :
    Scales k (p.map (x := x) (y := y)) := by
  intro u n hn
  rw [p.map_mul, h, map_smul, LinearMap.smul_apply]

private def interpretationMap (h : Resizes k p) (loc : LocalizationAtW T.toTwistSystem) :
    InterpretationMap T.laurent U.laurent F where
  map {_ _ x y} := (h.scales x y).up loc
  map_one x := ((h.scales x x).formula loc).one (p.map_one x)
  map_mul {_ _ x y z} := ((h.scales x z).formula loc).mul
    ((h.scales y z).formula loc) ((h.scales x y).formula loc) loc p.map_mul

private lemma rule (h : Resizes k p) (loc : LocalizationAtW T.toTwistSystem)
    (x y : ClosedTerm T.labels True s) :
    Upper k (p.map (x := x) (y := y)) (h.interpretationMap loc).map :=
  (h.scales x y).formula loc

private lemma over_fraction (h : Resizes k p) (loc : LocalizationAtW T.toTwistSystem)
    (n : ℤ) (u : Arrow T.integral s) :
    (h.interpretationMap loc).mapArrow (T.fractionArrow n u) = factor k n • U.fractionArrow n
      (p.mapArrow u) :=
  congrArg (U.laurent.arrow _ _) (h.rule loc _ _ n u.val)

/-- Scaled Laurent change. -/
def pour (h : Resizes k p) (loc : LocalizationAtW T.toTwistSystem) :
    TransportMap (T.transport true) (U.transport true) F where
  toInterpretationMap := h.interpretationMap loc
  action A u := by
    obtain ⟨n, v, rfl⟩ := loc.fractionArrow u
    rw [T.applyContext_fraction, h.over_fraction, h.over_fraction, p.action,
        ← U.applyContext_fraction]
    generalize U.fractionArrow n (p.mapArrow v) = w
    exact congrArg (U.laurent.arrow _ _) (map_smul ((U.action true).act (F.context A)) _ w.val).symm
  closedPath x y a := by
    obtain ⟨n, u, rfl⟩ := loc.fraction a
    rw [T.move_fraction, h.rule, h.rule, map_smul, p.closedPath]
    exact congrArg (factor k n • ·)
      (U.move_fraction (F.closedPath x) (F.closedPath y) n (p.map u)).symm

lemma upper (h : Resizes k p) (loc : LocalizationAtW T.toTwistSystem)
    (x y : ClosedTerm T.labels True s) :
    Upper k (p.map (x := x) (y := y)) (h.pour loc).map :=
  h.rule loc x y

end Resizes
end ExtendScalars

open ExtendScalars

lemma PreservesPower.stays (h : PreservesPower p) : Resizes 1 p := by
  intro _ _ x n hn
  rw [h, factor_one, one_smul]

def PreservesPower.extend (h : PreservesPower p) (loc : LocalizationAtW T.toTwistSystem)
    (locU : LocalizationAtW U.toTwistSystem) : LocalizationLift p where
  map := Resizes.pour h.stays loc
  localizeHom u := (Resizes.upper h.stays loc _ _).localizeHom u
  laurentPower x n := by
    rw [(Resizes.upper h.stays loc x x).laurentPower (p.map_one x), factor_one, one_smul]
  ff x y := (Resizes.upper h.stays loc x y).bijective (Resizes.scales h.stays x y) loc locU

lemma LocalizationLift.fraction (q : LocalizationLift p) {x y : ClosedTerm T.labels True s}
    (n : ℤ) (u : T.integral.homology x y) :
    q.map.map (T.fraction n u) = U.fraction n (p.map u) := by
  rw [TwistSystem.fraction_eq, TwistSystem.fraction_eq, q.map.map_mul, q.laurentPower,
      q.localizeHom]

lemma LocalizationLift.fractionArrow (q : LocalizationLift p) (n : ℤ) (u : Arrow T.integral s) :
    q.map.mapArrow (T.fractionArrow n u) = U.fractionArrow n (p.mapArrow u) :=
  congrArg (U.laurent.arrow _ _) (q.fraction n u.val)

end

end OAI.Geometry.Skein.WeightedTangle

/-! ## Extending regular trails -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing PhasedTangle FramedFamily Function

variable {A B : OrdinaryTheory} {G : BareTheory}

namespace IntegralTransport

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG ExtendScalars

variable {S : TwistSystem A} (J : IntegralTransport S) (loc : LocalizationAtW S)
variable {M N : Manifold.Collars.CollaredPiece 2} {s : Site M} {t : Site N}

private lemma act_scales (p : Context S.labels True t s) (x y : ClosedTerm S.labels True t) :
    Scales 1 (J.action.act p (x := x) (y := y)) := by
  intro u n hn
  rw [factor_one, one_smul, FunctorialAction.act_mul, J.act_inversePower]

private def contextAction (J : IntegralTransport S) (loc : LocalizationAtW S) :
    ContextAction S.laurent where
  act p := (J.act_scales p _ _).up loc

private lemma act_upper (p : Context S.labels True t s) (x y : ClosedTerm S.labels True t) :
    Upper 1 (J.action.act p (x := x) (y := y)) ((J.contextAction loc).act p) :=
  (J.act_scales p x y).formula loc

private lemma applyContext_fraction (p : Context S.labels True t s) (n : ℤ)
    (u : Arrow S.integral t) :
    (J.contextAction loc).applyContext p (S.fractionArrow n u) = S.fractionArrow n
      (J.action.applyContext p u) :=
  congrArg (S.laurent.arrow _ _) ((J.act_upper loc p _ _).plain n u.val)

private def functorialAction (J : IntegralTransport S) (loc : LocalizationAtW S) :
    FunctorialAction S.laurent where
  toContextAction := J.contextAction loc
  applyContext_idArrow p x := congrArg (S.laurent.arrow _ _) ((J.act_upper loc p x x).one (J.action.act_one p x))
  applyContext_mul p a b e := by
    obtain ⟨n, u, rfl⟩ := loc.fractionArrow a
    obtain ⟨m, v, rfl⟩ := loc.fractionArrow b
    change u.src = v.tgt at e
    have e' : (J.action.applyContext p u).src = (J.action.applyContext p v).tgt := congrArg p.fill e
    rw [S.fractionArrow_mul _ _ e, applyContext_fraction, applyContext_fraction,
        applyContext_fraction,
        S.fractionArrow_mul _ _ e', J.action.applyContext_mul p u v e]
  applyContext_id a := by
    obtain ⟨n, u, rfl⟩ := loc.fractionArrow a
    rw [applyContext_fraction, J.action.applyContext_id]
  applyContext_pre p q a := by
    obtain ⟨n, u, rfl⟩ := loc.fractionArrow a
    rw [applyContext_fraction, applyContext_fraction, applyContext_fraction,
        J.action.applyContext_pre]
  swap A x y i j ne rest a b sx sy tx ty d e ga gb := by
    obtain ⟨n, u, rfl, gu⟩ := loc.fractionArrow_grade ga
    obtain ⟨m, v, rfl, gv⟩ := loc.fractionArrow_grade gb
    change u.src = x i at sx
    change u.tgt = y i at sy
    change v.src = x j at tx
    change v.tgt = y j at ty
    have hj := J.action.applyContext_join A x y ne rest u v sx ty
    have hk := J.action.applyContext_join A x y ne.symm (fun k a b => rest k b a) v u tx sy
    rw [applyContext_fraction, applyContext_fraction, applyContext_fraction, applyContext_fraction,
        S.fractionArrow_mul _ _ hj, S.fractionArrow_mul _ _ hk,
        J.action.swap A x y ne rest u v sx sy tx ty gu gv,
        Curved.koszulSign_add_degreeShift, S.fractionArrow_smul, add_comm n m]

private lemma functorialAction_fraction (p : Context S.labels True t s)
    {x y : ClosedTerm S.labels True t}
    (n : ℤ) (u : S.integral.homology x y) :
    (J.functorialAction loc).act p (S.fraction n u) = S.fraction n (J.action.act p u) :=
  (J.act_upper loc p x y).plain n u

section Motion

variable {P : Topology.Prism} {a : P → Site M} {p q : P}

private lemma move_scales (x y : ClosedPath S.labels True a p q) :
    Scales 1 (J.integralTransport.move x y) := by
  intro u n hn
  rw [factor_one, one_smul, J.integralTransport.move_mul x y y, J.move_inversePower]

private def move (J : IntegralTransport S) (loc : LocalizationAtW S)
    (x y : ClosedPath S.labels True a p q) :=
  (J.move_scales x y).up loc

private lemma move_upper (x y : ClosedPath S.labels True a p q) :
    Upper 1 (J.integralTransport.move x y) (J.move loc x y) :=
  (J.move_scales x y).formula loc

private lemma move_fraction (x y : ClosedPath S.labels True a p q) (n : ℤ)
    (u : S.integral.homology x.lo y.lo) :
    J.move loc x y (S.fraction n u) = S.fraction n (J.integralTransport.move x y u) :=
  (J.move_upper loc x y).plain n u

private def transport (J : IntegralTransport S) (loc : LocalizationAtW S) :
    Transport (J.functorialAction loc) True where
  move := J.move loc
  move_one x := (J.move_upper loc x x).one (J.integralTransport.move_one x)
  move_mul x y z := (J.move_upper loc x z).mul (J.move_upper loc y z)
    (J.move_upper loc x y) loc (J.integralTransport.move_mul x y z)
  move_act m x y a := by
    obtain ⟨n, u, rfl⟩ := loc.fraction a
    rw [functorialAction_fraction, J.move_fraction loc x y, functorialAction_fraction]
    exact (J.move_fraction loc (m.fill x) (m.fill y) n (J.action.act m.lo u)).trans
      (congrArg (S.fraction n) (J.integralTransport.move_act m x y u))
  move_self x y a := by
    obtain ⟨n, u, rfl⟩ := loc.fraction a
    rw [move_fraction, J.integralTransport.move_self]; rfl
  move_split x y r e f a := by
    obtain ⟨n, u, rfl⟩ := loc.fraction a
    rw [move_fraction]
    exact (J.move_fraction loc (x.back r e) (y.back r f) n
      (J.integralTransport.move (x.front r e) (y.front r f) u)).trans
        ((congrArg (S.fraction n) (J.integralTransport.move_split x y r e f u)).trans
          (J.move_fraction loc x y n u).symm)
  move_pull j _ _ x y a := by
    obtain ⟨n, u, rfl⟩ := loc.fraction a
    rw [move_fraction]
    exact (congrArg (S.fraction n) (J.integralTransport.move_pull j x y u)).trans
      (J.move_fraction loc x y n u).symm

end Motion

private def actionAt (J : IntegralTransport S) (loc : LocalizationAtW S) :
    ∀ l, FunctorialAction (S.interpretations l)
  | false => J.action
  | true => J.functorialAction loc

private def transportAt (J : IntegralTransport S) (loc : LocalizationAtW S) :
    ∀ l, Transport (J.actionAt loc l) True
  | false => J.integralTransport
  | true => J.transport loc

/-- Regular-trail algebra at both integral and Laurent level. -/
def twistTransport (J : IntegralTransport S) (loc : LocalizationAtW S) : TwistTransport S where
  action := J.actionAt loc
  transport := J.transportAt loc
  act_inversePower := by
    intro l; cases l <;> intro _ _ _ _ p x n hn
    · exact J.act_inversePower p x hn
    · have e := (J.act_upper loc p x x).laurentPower (J.action.act_one p x) n
      rw [factor_one, one_smul] at e
      exact e
  move_inversePower := by
    intro l; cases l <;> intro _ _ _ _ _ x n hn
    · exact J.move_inversePower x hn
    · have e := (J.move_upper loc x x).laurentPower (J.integralTransport.move_one x) n
      rw [factor_one, one_smul] at e
      exact e
  action_red := J.action_red
  closedPath_red := J.closedPath_red
  action_localization p u := congrArg (S.laurent.arrow _ _) ((J.act_upper loc p _ _).localizeHom u.val).symm
  closedPath_localization x y u := ((J.move_upper loc x y).localizeHom u).symm

def extend (J : IntegralTransport S) (loc : LocalizationAtW S) (tu : LiftingAxioms S) :
    TwistedTheory A where
  toTwistSystem := S
  toTwistTransport := J.twistTransport loc
  liftingAxioms := tu

end IntegralTransport

end

end OAI.Geometry.Skein.WeightedTangle
