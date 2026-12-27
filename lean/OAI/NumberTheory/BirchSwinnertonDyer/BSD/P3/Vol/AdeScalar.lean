module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QOrigin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac.Extend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Scalars

import OAI.NumberTheory.BirchSwinnertonDyer.Fubini

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}} [P.Saturated]

attribute [local irreducible] Frac.functor

section

variable {p : ℕ} [Fact p.Prime] {U V X Y : P.RAb}

namespace PChart

variable {i : U ⟶ X} {j : V ⟶ Y} (hi : PChart p i)

/-- Action defined with the help of one chart. -/
def scalars : Scalars ℚ_[p] X :=
  (Scalars.ofRingHom (Frac.padic (Adic.smul p hi.pc.complete))).transport hi.hull.iso

omit [P.Saturated] in
@[reassoc] lemma act (a : ℤ_[p]) :
    i ≫ hi.scalars a = Adic.act p hi.pc.complete a ≫ i := by
  unfold scalars
  conv_lhs => lhs; rw [← hi.hull.ι_iso]
  rw [Category.assoc, ← Scalars.Inter.comm (Scalars.inter_transport _ _), ← Category.assoc]
  erw [Frac.ι_padic_coe]
  rw [Category.assoc,hi.hull.ι_iso]
  rfl

omit [P.Saturated] in
lemma inter_of_chart_map (hj : PChart p j) {a : U ⟶ V} {f : X ⟶ Y}
    (e : a ≫ j = i ≫ f) : hi.scalars.Inter hj.scalars f := by
  refine Frac.commPadic hi.scalars.ringHom hj.scalars.ringHom f ?_
  intro x
  apply hi.hull.ext hj.hull.loc
  change i ≫ hi.scalars _ ≫ f = i ≫ f ≫ hj.scalars _
  rw [hi.act_assoc, ← Category.assoc i, ← e, Category.assoc, hj.act, ← Category.assoc,
    ← Category.assoc a, Adic.act_nat _ _ hj.pc.complete]

private lemma ses_graph {C : Type*} [Category* C] [Abelian C] {X Y : C} (f : X ⟶ Y) :
    IsSES (biprod.lift (𝟙 _) f) (biprod.desc (-f) (𝟙 _)) := by
  let S := ShortComplex.mk (biprod.lift (𝟙 _) f) (biprod.desc (-f) (𝟙 _))
    (by simp [biprod.lift_desc])
  have h : S.Splitting := ⟨biprod.fst,biprod.inr,biprod.lift_fst ..,biprod.inr_desc ..,by
    dsimp [S]
    ext <;> simp⟩
  exact h.shortExact.ses


omit [Fact p.Prime] in
include hi in
lemma refine (hj : PChart p j) (f : X ⟶ Y) :
    ∃ (A : P.RAb) (k : A ⟶ X) (u : A ⟶ U) (v : A ⟶ V),
      PChart p k ∧ u ≫ i = k ∧ v ≫ j = k ≫ f := by
  obtain ⟨A,_,g,_,k,_,_,e,_,hk,_⟩ := (hi.biprod hj).cut (ses_graph f) hj.lc hj.hull.loc
  refine ⟨A,k,g ≫ biprod.fst, g ≫ biprod.snd,hk,?_,?_⟩
  · simpa using congrArg (· ≫ biprod.fst) e.symm
  · simpa using congrArg (· ≫ biprod.snd) e.symm

theorem inter (hj : PChart p j) (f : X ⟶ Y) :
    hi.scalars.Inter hj.scalars f := by
  obtain ⟨_,_,u,_,hk,e,e'⟩ := hi.refine hj f
  have z : hk.scalars.Inter hi.scalars (𝟙 _) :=
    hk.inter_of_chart_map hi (a := u) (by rw [Category.comp_id,e])
  have ez : hk.scalars = hi.scalars := Scalars.ext (fun a => by simpa using z a)
  rw [← ez]
  exact hk.inter_of_chart_map hj e'

end PChart

namespace PBan

variable (hX : PBan p X)

/-- Canonical scalar action. -/
def scalars : Scalars ℚ_[p] X :=
  hX.choose_spec.choose_spec.scalars

theorem inter (hY : PBan p Y) (f : X ⟶ Y) : hX.scalars.Inter hY.scalars f :=
  PChart.inter _ _ _

theorem act {i : U ⟶ X} (hi : PChart p i) (a : ℤ_[p]) :
    i ≫ hX.scalars a = Adic.act p hi.pc.complete a ≫ i := by
  have e : hi.scalars.Inter hX.scalars (𝟙 X) := hi.inter _ _
  rw [show hX.scalars a = hi.scalars a from by simpa using (e _).symm]
  exact hi.act a

theorem logDet_unit (a : ℤ_[p]) (ha : IsUnit a) :
    logDet (hX.scalars a) = 0 := by
  obtain ⟨U,i,hi⟩ := show PBan p X from hX
  have : IsIso (hX.scalars a) := hX.scalars.isIso (ha.map PadicInt.Coe.ringHom)
  have : IsIso (Adic.act p hi.pc.complete a) :=
    (End.isUnit_iff _).mp (ha.map (Adic.smul p hi.pc.complete))
  rw [(hi.logDet_map hi (hX.act hi a).symm).2, sub_self,
    entropy_eq_zero.mpr (isZero_cokernel_of_epi _)]
  simp

theorem logDet_norm_one (q : ℚ_[p]) (hq : ‖q‖ = 1) :
    logDet (hX.scalars q) = 0 := by
  let a : ℤ_[p] := ⟨q,hq.le⟩
  exact hX.logDet_unit a (PadicInt.isUnit_iff.mpr hq)

theorem logDet_mul (q r : ℚ_[p]) (hq : q ≠ 0) (hr : r ≠ 0) :
    logDet (hX.scalars (q*r)) = logDet (hX.scalars q) + logDet (hX.scalars r) := by
  have := hX.scalars.isIso (isUnit_iff_ne_zero.mpr hq)
  have := hX.scalars.isIso (isUnit_iff_ne_zero.mpr hr)
  rw [Scalars.mul, hX.lc.logDet_comp, add_comm]

theorem logDet_zpow (q : ℚ_[p]) (hq : q ≠ 0) (z : ℤ) :
    logDet (hX.scalars (q ^ z)) = z * logDet (hX.scalars q) := by
  induction z using Int.induction_on with
  | zero => simp [hX.lc.logDet_id]
  | succ n ih =>
    rw [zpow_add_one₀ hq,hX.logDet_mul _ _ (zpow_ne_zero _ hq) hq,ih]
    push_cast; ring
  | pred n ih =>
    rw [← add_left_inj (logDet (hX.scalars q)),
      ← hX.logDet_mul _ _ (zpow_ne_zero _ hq) hq,
      ← zpow_add_one₀ hq, sub_add_cancel, ih]
    push_cast; ring

theorem logDet_valuation (q : ℚ_[p]) (hq : q ≠ 0) :
    logDet (hX.scalars q) = q.valuation * logDet (p • 𝟙 X) := by
  have hp : p ≠ 0 := Fact.out (p := p.Prime) |>.ne_zero
  have hn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp
  let z := -q.valuation
  have h : ‖q * (p : ℚ_[p]) ^ z‖ = 1 := by
    rw [norm_mul,norm_zpow,Padic.norm_p,Padic.norm_eq_zpow_neg_valuation hq,
      inv_zpow,mul_inv_cancel₀ (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp))]
  have e := hX.logDet_norm_one _ h
  rw [hX.logDet_mul _ _ hq (zpow_ne_zero _ hn), hX.logDet_zpow _ hn, Scalars.natCast] at e
  dsimp [z] at e
  rw [Int.cast_neg] at e
  linarith

end PBan

end

theorem PBan.logDet_scalar {p : Nat.Primes} {X : P.RAb} (hX : PBan p X)
    (q : ℚ_[p.val]) (hq : q ≠ 0) :
    logDet (hX.scalars q) = pdim p X * Real.log ‖q‖ := by
  rw [hX.logDet_valuation q hq, Padic.norm_eq_zpow_neg_valuation hq,Real.log_zpow,
    Int.cast_neg, mul_left_comm (pdim p X), pdim_log]
  ring

attribute [local irreducible] Adic.Hat

namespace QForm

variable (p : Nat.Primes) (v : Place ℚ) (X Y : QForm P)

def realScalars : Scalars ℝ X.arch := X.lat.arch.scalar
def padicScalars : Scalars ℚ_[p.val] (X.adic p) := (X.pban p).scalars

def scalars : Scalars v.Completion (X.realize v) :=
  match v with
  | .finite p => X.padicScalars p
  | .infinite _ => X.realScalars

theorem inter (f : X.realize v ⟶ Y.realize v) : (X.scalars v).Inter (Y.scalars v) f := by
  cases v with
  | finite p => exact (X.pban p).inter (Y.pban p) f
  | infinite _ => exact Ban.linear (X := X.lat.arch) (Y := Y.lat.arch) f

theorem logDet_scalar (a : v.Completion) (ha : a ≠ 0) :
    logDet (X.scalars v a) = rank X * Real.log ‖a‖ := by
  cases v with
  | finite p =>
    rw [← X.pdim_adic p]
    exact (X.pban p).logDet_scalar a ha
  | infinite _ => exact X.lat.finite.logDet_scalar ha

@[reassoc] lemma chart_act (a : ℤ_[p.val]) :
    X.chartι p ≫ X.padicScalars p a =
      Adic.act p.val (X.lat.pc_unit p).complete a ≫ X.chartι p :=
  (X.pban p).act (X.chart p) a

@[reassoc] lemma completion_act (a : ℤ_[p.val]) :
    Frac.ι (some p.val) (X.completion p) ≫ X.padicScalars p a =
      Adic.act p.val (X.model.pc_completion p).complete a ≫ Frac.ι (some p.val) _ := by
  rw [← π_chartι, Category.assoc, chart_act, ← Category.assoc, ← Adic.act_nat, Category.assoc]

lemma padic_eq_frac :
    (X.padicScalars p).ringHom =
      Frac.padic (Adic.smul p.val (X.model.pc_completion p).complete) :=
  (Frac.padic_unique _ _ (fun a => X.completion_act p a)).symm


/-- Space of all maps on local realizations (type synonym, to carry the
canonical module structure). -/
def LocalHom := (X.realize v ⟶ Y.realize v)

instance : AddCommGroup (LocalHom v X Y) := by unfold LocalHom; infer_instance

instance : Module v.Completion (LocalHom v X Y) :=
  (Y.scalars v).rightModule (X.realize v)

instance : Module ℚ (LocalHom v X Y) :=
  Module.compHom _ (algebraMap ℚ v.Completion)

variable {X Y}

def LocalHom.hom : LocalHom v X Y ≃+ (X.realize v ⟶ Y.realize v) := AddEquiv.refl _

lemma LocalHom.hom_smul (f : LocalHom v X Y) (a : v.Completion) :
    hom v (a • f) = hom v f ≫ Y.scalars v a := rfl

def realizeLinear : (X ⟶ Y) →ₗ[ℚ] LocalHom v X Y :=
  AddMonoidHom.toRatLinearMap
    ⟨⟨realizeMap v, realizeMap_zero v⟩, realizeMap_add v⟩

open scoped TensorProduct

def realizeTensor : (v.Completion ⊗[ℚ] (X ⟶ Y)) →ₗ[v.Completion] LocalHom v X Y :=
  LinearMap.liftBaseChange _ (realizeLinear v)

lemma realizeTensor_tmul (a : v.Completion) (f : X ⟶ Y) :
    realizeTensor v (a ⊗ₜ f) = a • realizeLinear v f :=
  LinearMap.liftBaseChange_tmul ..

lemma realizeMap_smul (q : ℚ) (f : X ⟶ Y) :
    realizeMap v (q • f) =
      realizeMap v f ≫ Y.scalars v (algebraMap ℚ v.Completion q) :=
  (realizeLinear v).map_smul q f

end QForm

namespace Lat

variable (p : Nat.Primes) (v : Place ℚ) (X : Lat P)

abbrev scalars : Scalars v.Completion (X.realize v) := X.toQ.scalars v
abbrev padicScalars := X.toQ.padicScalars p

lemma realScalars_eq : X.toQ.realScalars = X.arch.scalar := by
  have e := Ban.linear (X := X.toQ.lat.arch) (Y := X.arch) (𝟙 X.arch.obj)
  exact Scalars.ext (fun a => by simpa using! e a)

lemma scalars_infinite (w : IPlace ℚ) : X.scalars (.infinite w) = X.arch.scalar :=
  X.realScalars_eq

lemma scalars_finite : X.scalars (.finite p) = X.padicScalars p := rfl

@[reassoc] lemma unit_act (a : ℤ_[p.val]) :
    X.unitι p ≫ X.padicScalars p a =
      Adic.act p.val (X.pc_unit p).complete a ≫ X.unitι p :=
  X.toQ.completion_act p a

end Lat

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
