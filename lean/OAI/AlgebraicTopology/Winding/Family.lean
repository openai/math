module

public import OAI.AlgebraicTopology.Homotopy.MappingSpaces
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Phase and independent winding numbers

We first recall the winding number, then consider joint orbits and curve spaces.
Together with results on products and homotopy equivalences, this will let us
work quite uniformly with path-connected spaces with a suitable family of phases
(`Complete`).

## Winding number

We use additive coordinates with period 1.
-/

open OAI.AlgebraicTopology.Homotopy

@[expose] public noncomputable section

lemma OAI.AlgebraicTopology.Winding.IsQuotientCoveringMap.finite_π₁ {G E X : Type*} [Group G] [TopologicalSpace E]
    [TopologicalSpace X] [MulAction G E] [Finite G] {p : E → X} {x : X}
    (h : IsQuotientCoveringMap p G) (e : p ⁻¹' {x}) (he : Finite (FundamentalGroup E e)) :
    Finite (FundamentalGroup X x) := by
  have : Finite Gᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  refine (h.fundamentalGroupToMulOpposite e).finite_iff_finite_ker_range.mpr
    ⟨?_, inferInstance⟩
  rw [h.ker_fundamentalGroupToMulOpposite, h.ker_monodromyPerm e]
  exact Set.finite_range _

namespace OAI.AlgebraicTopology.Winding

open scoped _root_.ContinuousMap unitInterval
open Topology _root_.HomotopyGroup

local notation "𝕋" => UnitAddCircle

lemma cover : IsAddQuotientCoveringMap ((↑) : ℝ → 𝕋) (AddSubgroup.zmultiples (1 : ℝ)) :=
  AddCircle.isAddQuotientCoveringMap_coe 1

def lattice : ℤ ≃+ AddSubgroup.zmultiples (1 : ℝ) :=
  .ofBijective ((Int.castAddHom ℝ).codRestrict _ fun n ↦
    AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp⟩) (by
      refine ⟨fun _ _ h ↦ Int.cast_injective (congrArg Subtype.val h), fun x ↦ ?_⟩
      obtain ⟨n, h⟩ := AddSubgroup.mem_zmultiples_iff.mp x.prop
      exact ⟨n, Subtype.ext (show (n : ℝ) = _ by simpa using h)⟩)

def decks : Multiplicative ℤ ≃* (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))ᵐᵒᵖ :=
  (AddEquiv.toMultiplicative lattice).trans MulOpposite.opMulEquiv

/-- Winding number at zero. -/
def wind : π_ 1 𝕋 0 ≃* Multiplicative ℤ :=
  pi1MulEquivFundamentalGroup.trans
    ((cover.fundamentalGroupEquiv ⟨0, AddCircle.coe_zero _⟩).trans decks.symm)

lemma wind_loop (p : Path (0 : 𝕋) 0) (q : C(I, ℝ)) (h₀ : q 0 = 0)
    (hq : ∀ t, (q t : 𝕋) = p t) (n : ℤ) :
    wind (HomotopyGroup.loop p) = .ofAdd n ↔ q 1 = n := by
  have hp : p.toContinuousMap 0 = ((0 : ℝ) : 𝕋) :=
    p.source.trans (AddCircle.coe_zero _).symm
  obtain rfl := (cover.isCoveringMap.eq_liftPath_iff' hp).mpr ⟨funext hq, h₀⟩
  rw [wind, MulEquiv.trans_apply, HomotopyGroup.pi1_loop, MulEquiv.trans_apply, decks.symm_apply_eq]
  refine cover.fundamentalGroupToMulOpposite_apply_eq_Iff.trans ?_
  change (n : ℝ) + 0 = _ ↔ _
  rw [add_zero]
  exact eq_comm

lemma lift (p : Path (0 : 𝕋) 0) (h : wind (HomotopyGroup.loop p) = 1) :
    ∃ q : Path (0 : ℝ) 0, ∀ t, (q t : 𝕋) = p t := by
  obtain ⟨q, hq, h₀⟩ := cover.isCoveringMap.exists_path_lifts p.toContinuousMap 0
    (p.source.trans (AddCircle.coe_zero _).symm)
  exact ⟨⟨q, h₀, by simpa using (wind_loop p q h₀ (congrFun hq) 0).mp h⟩, congrFun hq⟩

/-- n turns at constant speed. -/
def turns (n : ℤ) : Path (0 : 𝕋) 0 where
  toFun t := n • ((t : ℝ) : 𝕋)
  continuous_toFun := continuous_const_smul n |>.comp
    ((AddCircle.continuous_mk' _).comp continuous_subtype_val)
  source' := by simp
  target' := by simp [AddCircle.coe_period]

lemma wind_turns (n : ℤ) : wind (HomotopyGroup.loop (turns n)) = .ofAdd n :=
  (wind_loop _ ⟨fun t ↦ n • (t : ℝ), by fun_prop⟩ (by simp)
    (fun _ ↦ AddCircle.coe_zsmul _) n).mpr (by simp)

@[simp] lemma turns_one (t : I) : turns 1 t = ((t : ℝ) : 𝕋) := one_smul ℤ ((t : ℝ) : 𝕋)

section Number

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x x' : X} {y : Y}

def center (f : C(X, 𝕋)) (x : X) : C(X, 𝕋) := ⟨fun z ↦ f z - f x, by fun_prop⟩

/-- Winding number as measured by a circle-valued function, at any base point. -/
def number (f : C(X, 𝕋)) : π_ 1 X x →* Multiplicative ℤ :=
  wind.toMonoidHom.comp (HomotopyGroup.map (center f x) (sub_self _))

lemma number_based (f : C(X, 𝕋)) (hf : f x = 0) (a : π_ 1 X x) :
    number f a = wind (HomotopyGroup.map f hf a) := by
  have e : center f x = f := ContinuousMap.ext fun _ ↦ by simp [center, hf]
  suffices ∀ g : C(X, 𝕋), ∀ h, center f x = g → number f a = wind (HomotopyGroup.map g h a) from
    this f hf e
  rintro _ _ rfl
  rfl

lemma number_id (a : π_ 1 𝕋 0) : number (.id _) a = wind a :=
  (number_based _ rfl _).trans (congrArg wind (HomotopyGroup.map_id a))

lemma number_map (g : C(X, Y)) (hg : g x = y) (f : C(Y, 𝕋)) (a : π_ 1 X x) :
    number f (HomotopyGroup.map g hg a) = number (f.comp g) a := by
  subst y
  exact congrArg wind (HomotopyGroup.map_comp g (center f (g x)) rfl (sub_self _) a).symm

lemma number_homotopic {f g : C(X, 𝕋)} (h : f.Homotopic g) (a : π_ 1 X x) :
    number f a = number g a := by
  obtain ⟨H⟩ := h
  induction a using HomotopyGroup.loop_ind with | loop p =>
  refine congrArg wind ?_
  erw [HomotopyGroup.map_loop, HomotopyGroup.map_loop, HomotopyGroup.loop_eq_loop]
  exact ⟨{
    toFun u := H (u.1, p u.2) - H (u.1, x)
    map_zero_left t := by
      change H (0, p t) - H (0, x) = f (p t) - f x
      rw [H.apply_zero, H.apply_zero]
    map_one_left t := by
      change H (1, p t) - H (1, x) = g (p t) - g x
      rw [H.apply_one, H.apply_one]
    prop' := by rintro t _ (rfl | rfl) <;> simp }⟩

lemma number_change (f : C(X, 𝕋)) (p : Path x x') (a : π_ 1 X x) :
    number f (HomotopyGroup.change p a) = number f a := by
  obtain ⟨b, rfl⟩ := (HomotopyGroup.bijective_map_eval 0 p.toContinuousMap p.source).2 a
  have endpoint : (f.comp (ContinuousMap.evalPoint (0 : I))).Homotopic
      (f.comp (ContinuousMap.evalPoint (1 : I))) :=
    ⟨{ toFun u := f (u.2 u.1)
       map_zero_left _ := rfl
       map_one_left _ := rfl }⟩
  calc
    _ = number f (HomotopyGroup.map (ContinuousMap.evalPoint (1 : I)) p.target b) :=
      congrArg (number f) (HomotopyGroup.change_eval p b)
    _ = number (f.comp (ContinuousMap.evalPoint (1 : I))) b :=
      number_map (ContinuousMap.evalPoint (1 : I)) p.target f b
    _ = number (f.comp (ContinuousMap.evalPoint (0 : I))) b :=
      (number_homotopic endpoint b).symm
    _ = _ := (number_map (ContinuousMap.evalPoint (0 : I)) p.source f b).symm

end Number

/-!
## Phase and winding on the pose manifold

We work first with an abstract joint orbit X under a compact connected group G with
finite fundamental group, and a commuting real flow. In the application X is a component
of the pose manifold and G is the rotation group.
-/

/-- Joint orbit; time normalized to least positive period 1 modulo G. -/
structure Joint (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] where
  x : X
  flow : ℝ → X → X
  cont : Continuous (Function.uncurry flow)
  zero (y) : flow 0 y = y
  add (t s y) : flow (t + s) y = flow t (flow s y)
  comm (t) (g : G) (y) : flow t (g • y) = g • flow t y
  period (t : ℝ) : (∃ g : G, g • x = flow t x) ↔ (t : 𝕋) = 0
  orbit (y) : ∃ (g : G) (t : ℝ), g • flow t x = y
  finite : Set.Finite {g : G | g • x = x}

namespace Joint

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  (j : Joint G X)

local notation "q" => Quotient.mk (MulAction.orbitRel G X)

omit [TopologicalSpace X] in
lemma q_eq (a b : X) : q a = q b ↔ ∃ g : G, g • b = a := Quotient.eq

lemma fiber (t s : ℝ) :
    q (j.flow t j.x) = q (j.flow s j.x) ↔ (t : 𝕋) = s := by
  rw [q_eq, ← sub_eq_zero, ← AddCircle.coe_sub, ← j.period]
  constructor
  · rintro ⟨g, h⟩
    replace h := congrArg (j.flow (-s)) h
    rw [j.comm, ← j.add, neg_add_cancel, j.zero, ← j.add, add_comm] at h
    exact ⟨g, h⟩
  · rintro ⟨g, h⟩
    refine ⟨g, ?_⟩
    rw [← j.comm, h, ← j.add, add_sub_cancel]

variable [CompactSpace X] [T2Space X] [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G X]

/-- Run the flow and forget orientation. -/
def circle : 𝕋 ≃ₜ Quotient (MulAction.orbitRel G X) := by
  have : ProperSMul G X := ⟨(continuous_smul.prodMk continuous_snd).isProperMap⟩
  let f : 𝕋 → _ := Quotient.lift (fun t ↦ q (j.flow t j.x))
    (fun _ _ h ↦ (j.fiber ..).mpr (Quotient.sound h))
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ?bij) ?_
  · constructor
    · rintro ⟨t⟩ ⟨s⟩
      exact (j.fiber ..).mp
    · rintro ⟨y⟩
      obtain ⟨g, t, rfl⟩ := j.orbit y
      exact ⟨t, ((q_eq ..).mpr ⟨g, rfl⟩).symm⟩
  · change Continuous f
    apply Continuous.quotient_lift
    exact continuous_quotient_mk'.comp (j.cont.comp (continuous_id.prodMk continuous_const))

lemma circle_coe (t : ℝ) : j.circle t = q (j.flow t j.x) := rfl

/-- Circle coordinate. -/
def phase : C(X, 𝕋) := ⟨_, j.circle.symm.continuous.comp continuous_quotient_mk'⟩

lemma phase_flow (t : ℝ) : j.phase (j.flow t j.x) = t := j.circle.symm_apply_apply t

@[simp] lemma phase_x : j.phase j.x = 0 := by simpa [j.zero] using j.phase_flow 0

lemma phase_eq (a b : X) :
    j.phase a = j.phase b ↔ ∃ g : G, g • b = a :=
  j.circle.symm.injective.eq_iff.trans (q_eq ..)

lemma phase_smul (g : G) (y : X) : j.phase (g • y) = j.phase y :=
  (j.phase_eq ..).mpr ⟨g, rfl⟩

lemma phase_add (t : ℝ) (y : X) :
    j.phase (j.flow t y) = t + j.phase y := by
  obtain ⟨g, s, rfl⟩ := j.orbit y
  rw [j.comm, ← j.add, j.phase_smul, j.phase_smul, j.phase_flow, j.phase_flow,
    AddCircle.coe_add]

/-- Running the flow while simultaneously correcting orientation gives a genuine
section of the phase. -/
lemma hasSection [PathConnectedSpace G] :
    ∃ s : C(𝕋, X), ∀ t, j.phase (s t) = t := by
  obtain ⟨g, hg⟩ := (j.period 1).mpr (AddCircle.coe_period _)
  let p := PathConnectedSpace.somePath 1 g⁻¹
  let f (t : ℝ) := p.extend t • j.flow t j.x
  have hc : Continuous f := p.continuous_extend.smul
    (j.cont.comp (continuous_id.prodMk continuous_const))
  have he : f 0 = f 1 := by simp [f, j.zero, ← hg]
  refine ⟨⟨_, AddCircle.liftIco_zero_continuous he hc.continuousOn⟩, fun t ↦ ?_⟩
  change j.phase (f (AddCircle.equivIco _ 0 t)) = _
  simp only [f, j.phase_smul, j.phase_flow, AddCircle.coe_equivIco]

/-- Run the flow, then return by rotations. -/
lemma oneTurn [PathConnectedSpace G] :
    ∃ (p : Path j.x (j.flow 1 j.x)) (r : Path (j.flow 1 j.x) j.x) (a : C(I, G)),
      (∀ t, p t = j.flow t j.x) ∧
      (∀ t, r t = a t • j.x) ∧
      number j.phase (HomotopyGroup.loop (p.trans r)) = .ofAdd 1 := by
  obtain ⟨g, hg⟩ := (j.period 1).mpr (AddCircle.coe_period _)
  let a := PathConnectedSpace.somePath g 1
  let p : Path j.x (j.flow 1 j.x) := {
    toFun t := j.flow t j.x
    continuous_toFun := j.cont.comp (continuous_subtype_val.prodMk continuous_const)
    source' := j.zero _
    target' := rfl }
  let r : Path (j.flow 1 j.x) j.x := {
    toFun t := a t • j.x
    source' := by simp [hg]
    target' := by simp }
  refine ⟨p, r, a.toContinuousMap, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  have h₀ := j.phase_x.symm
  have h₁ : 0 = j.phase (j.flow 1 j.x) := by rw [j.phase_flow, AddCircle.coe_period]
  have hp : (p.map j.phase.continuous).cast h₀ h₁ = turns 1 :=
    Path.ext <| funext fun t ↦ by rw [turns_one]; exact j.phase_flow t
  have hr : (r.map j.phase.continuous).cast h₁ h₀ = .refl 0 :=
    Path.ext <| funext fun t ↦ (j.phase_smul (a t) _).trans j.phase_x
  rw [number_based _ j.phase_x, HomotopyGroup.map_loop, Path.map_trans, Path.cast_trans _ _ _ h₁,
    hp, hr, HomotopyGroup.loop_trans, HomotopyGroup.loop_refl, one_mul, wind_turns]

lemma onto [PathConnectedSpace G] :
    Function.Surjective (number (x := j.x) j.phase) := by
  obtain ⟨p, r, -, -, -, h⟩ := j.oneTurn
  intro n
  refine ⟨HomotopyGroup.loop (p.trans r) ^ n.toAdd, ?_⟩
  rw [map_zpow, h]
  exact Multiplicative.toAdd.injective (by simp)

/-- Fiber at zero (orbit of rotations). -/
abbrev Fiber : Set X := {y | j.phase y = 0}

def base : j.Fiber := ⟨j.x, j.phase_x⟩

def incl : C(j.Fiber, X) := ⟨_, continuous_subtype_val⟩

lemma in_fiber (a : π_ 1 X j.x) (h : number j.phase a = 1) :
    ∃ b : π_ 1 _ j.base, HomotopyGroup.map (y := j.x) j.incl rfl b = a := by
  induction a using HomotopyGroup.loop_ind with | loop p =>
  rw [number_based _ j.phase_x, HomotopyGroup.map_loop] at h
  obtain ⟨s, hs⟩ := lift _ h
  have hs (t) : (s t : 𝕋) = j.phase (p t) := hs t
  let r : Path j.base j.base := {
    toFun t := ⟨j.flow (-s t) (p t), by
      show j.phase _ = _
      rw [j.phase_add, AddCircle.coe_neg, hs, neg_add_cancel]⟩
    continuous_toFun := continuous_induced_rng.mpr
      (j.cont.comp (s.continuous.neg.prodMk p.continuous))
    source' := Subtype.ext (by simp [j.zero, base])
    target' := Subtype.ext (by simp [j.zero, base]) }
  refine ⟨HomotopyGroup.loop r, ?_⟩
  symm
  erw [HomotopyGroup.map_loop, HomotopyGroup.loop_eq_loop]
  exact ⟨{
    toFun u := j.flow (u.1 * -s u.2) (p u.2)
    continuous_toFun := j.cont.comp (show Continuous
      (fun u : I × I ↦ (u.1 * -s u.2, p u.2)) by fun_prop)
    map_zero_left _ := by simp [j.zero]
    map_one_left t := by
      change j.flow ((1 : ℝ) * -s t) (p t) = j.flow (-s t) (p t)
      rw [one_mul]
    prop' := by rintro t _ (rfl | rfl) <;> simp [j.zero] }⟩

def orient : C(G, j.Fiber) where
  toFun g := ⟨g • j.x, (j.phase_smul ..).trans j.phase_x⟩

variable [IsTopologicalGroup G] [T2Space G]

lemma orient_cover :
    IsQuotientCoveringMap j.orient (MulAction.stabilizer G j.x).op := by
  apply Topology.IsQuotientMap.isQuotientCoveringMap_of_subgroupOp
  · apply j.orient.continuous.isClosedMap.isQuotientMap j.orient.continuous
    rintro ⟨y, hy⟩
    obtain ⟨g, hg⟩ := (j.phase_eq y j.x).mp (Eq.trans hy j.phase_x.symm)
    exact ⟨g, Subtype.ext hg⟩
  · exact j.finite.isDiscrete
  · intro g h
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]
    exact Subtype.ext_iff

variable [Finite (FundamentalGroup G 1)]

lemma finite_pi : Finite (π_ 1 _ j.base) := by
  have : Finite (MulAction.stabilizer G j.x) := j.finite
  have : Finite (MulAction.stabilizer G j.x).op := Finite.of_equiv _ (Subgroup.equivOp _)
  have h : j.orient 1 = j.base := Subtype.ext (one_smul _ _)
  have := IsQuotientCoveringMap.finite_π₁ j.orient_cover ⟨1, h⟩ (inferInstanceAs (Finite (FundamentalGroup G 1)))
  exact Finite.of_equiv _ pi1MulEquivFundamentalGroup.symm.toEquiv

lemma finite_kernel : Finite (number (x := j.x) j.phase).ker := by
  have := j.finite_pi
  exact (Set.finite_range _).subset (fun a ↦ j.in_fiber a)

end Joint

/-! ## Complete families -/

variable {K X Y : Type*} [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace Y]

lemma countable_lc {D : Type*} [Countable D]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K] :
    Countable (LocallyConstant K D) := by
  let : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  have : DiscreteTopology C(K, D) := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun f ↦ ?_
    let p : C(C(K, D), C(K, D × D)) :=
      ContinuousMap.curry ⟨fun a ↦ (a.1 a.2, f a.2), by fun_prop⟩
    have e : {f} = p ⁻¹' {g | Set.MapsTo g Set.univ (Set.diagonal D)} :=
      Set.ext fun _ ↦ ⟨by rintro rfl _ _; rfl, fun h ↦ ContinuousMap.ext fun _ ↦ h trivial⟩
    rw [e]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ
      (isOpen_discrete _)).preimage p.continuous
  have : Countable C(K, D) := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  exact Function.Injective.countable (f := fun a ↦ (⟨_, a.continuous⟩ : C(K, D)))
    (fun _ _ h ↦ LocallyConstant.ext fun k ↦ DFunLike.congr_fun h k)

lemma order_pull {A B : Type*} [Group A] [Group B] (e : A ≃* B) {a : A}
    (h : IsOfFinOrder (e a)) : IsOfFinOrder a :=
  (Function.Injective.isOfFinOrder_iff (f := e.toMonoidHom) e.injective).mp h

/-- Description of π₁ at one point up to torsion (also record countability). -/
structure Good (f : K → C(X, 𝕋)) (x : X) : Prop where
  lc (a : π_ 1 X x) : IsLocallyConstant (fun k ↦ (number (f k) a).toAdd)
  onto (v : LocallyConstant K ℤ) : ∃ a : π_ 1 X x, ∀ k, (number (f k) a).toAdd = v k
  torsion (a : π_ 1 X x) : (∀ k, number (f k) a = 1) → IsOfFinOrder a
  countable : Countable (π_ 1 X x)

lemma Good.pull {g : K → C(Y, 𝕋)} {y : Y} (hg : Good g y)
    {f : K → C(X, 𝕋)} {x : X} (e : π_ 1 X x ≃* π_ 1 Y y)
    (he : ∀ a k, number (g k) (e a) = number (f k) a) :
    Good f x where
  lc a := by simpa only [he] using hg.lc (e a)
  onto v := by
    obtain ⟨b, hb⟩ := hg.onto v
    obtain ⟨a, rfl⟩ := e.surjective b
    exact ⟨a, fun k ↦ by rw [← he]; exact hb k⟩
  torsion a h := order_pull e (hg.torsion _ (by simp [he, h]))
  countable := by have := hg.countable; exact e.injective.countable

/-- The family captures winding and has a section up to homotopy. -/
structure Complete (f : K → C(X, 𝕋)) : Prop where
  paths : PathConnectedSpace X
  good (x) : Good f x
  realize : ∃ s : C(C(K, 𝕋), X), ∀ k, ((f k).comp s).Homotopic (ContinuousMap.evalPoint k)

namespace Complete

variable {f : K → C(X, 𝕋)} (h : Complete f) {x : X}

include h

/-- Pointwise winding. -/
def numbers : Additive (π_ 1 X x) →+ LocallyConstant K ℤ :=
  AddMonoidHom.mk' (fun a ↦ ⟨_, (h.good x).lc a.toMul⟩)
    fun a b ↦ LocallyConstant.ext fun k ↦ congrArg Multiplicative.toAdd
      (map_mul (number (f k)) a.toMul b.toMul)

lemma numbers_apply (a : π_ 1 X x) (k) :
    h.numbers (.ofMul a) k = (number (f k) a).toAdd := rfl

lemma numbers_change {x' : X} (p : Path x x') (a : π_ 1 X x) :
    h.numbers (.ofMul (HomotopyGroup.change p a)) = h.numbers (.ofMul a) :=
  LocallyConstant.ext fun k ↦ congrArg Multiplicative.toAdd (number_change (f k) p a)

lemma surjective : Function.Surjective (h.numbers (x := x)) := by
  intro v
  obtain ⟨a, ha⟩ := (h.good x).onto v
  exact ⟨.ofMul a, LocallyConstant.ext ha⟩

lemma torsion (a : Additive (π_ 1 X x)) (ha : h.numbers a = 0) :
    IsOfFinAddOrder a :=
  (h.good x).torsion a.toMul (fun k ↦ Multiplicative.toAdd.injective
    (DFunLike.congr_fun ha k))

lemma pull (e : Y ≃ₕ X) :
    Complete fun k ↦ (f k).comp e.toFun where
  paths := by have := h.paths; exact ContinuousMap.HomotopyEquiv.pathConnectedSpace e
  good y := (h.good _).pull (HomotopyGroup.congr e y)
    fun a k ↦ number_map _ rfl _ a
  realize := by
    obtain ⟨s, hs⟩ := h.realize
    exact ⟨e.invFun.comp s, fun k ↦
      ((ContinuousMap.Homotopic.refl (f k)).comp
        (e.right_inv.comp (.refl s))).trans (hs k)⟩

end Complete

section Curves

lemma countable_of_ker {A B : Type*} [Group A] [Group B] [Countable B] (f : A →* B)
    (h : Finite f.ker) : Countable A := by
  have := (QuotientGroup.quotientKerEquivRange f).injective.countable
  exact f.ker.groupEquivQuotientProdSubgroup.injective.countable

variable [CompactSpace K] [T2Space K] [SecondCountableTopology K] (hK : OnLine K)
  (c : Connector X) (p : C(X, 𝕋)) (x : X)
  (onto : Function.Surjective (number (x := x) p))
  (fin : Finite (number (x := x) p).ker)

include hK c onto fin

lemma curves_base :
    Good (fun k : K ↦ p.comp (ContinuousMap.evalPoint k)) (.const K x) := by
  let f := number (x := x) p
  let e := c.eval (x := x) (N := Fin 1) hK
  have he a k : f (e a k) = number (p.comp (ContinuousMap.evalPoint k)) a :=
    (congrArg f (c.eval_apply hK a k)).trans (number_map (y := x) (ContinuousMap.evalPoint k) rfl p a)
  constructor
  · intro a
    simp only [← he]
    exact ((e a).map (Multiplicative.toAdd ∘ f)).isLocallyConstant
  · obtain ⟨s, hs⟩ := onto.hasRightInverse
    intro v
    obtain ⟨a, ha⟩ := e.surjective (v.map (s ∘ Multiplicative.ofAdd))
    refine ⟨a, fun k ↦ ?_⟩
    rw [← he, ha]
    exact congrArg Multiplicative.toAdd (hs (.ofAdd (v k)))
  · intro a ha
    have : Finite f.ker := fin
    apply order_pull e
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card f.ker, Nat.card_pos,
      LocallyConstant.ext fun k ↦ ?_⟩
    have hk : e a k ∈ f.ker := (he a k).trans (ha k)
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, hk⟩ : f.ker)))
  · have : Countable (Multiplicative ℤ) := Countable.of_equiv _ Multiplicative.ofAdd
    have := countable_of_ker _ fin
    have : Countable (LocallyConstant K (π_ 1 X x)) := countable_lc
    exact e.injective.countable

/-- If phase has a section and is onto on π₁ with finite kernel, then its evaluations
give a complete family for curve space. -/
lemma curves [PathConnectedSpace X] (sec : ∃ s : C(𝕋, X), ∀ t, p (s t) = t) :
    Complete (fun k : K ↦ p.comp (ContinuousMap.evalPoint k)) := by
  have := c.pathConnected hK
  refine ⟨this, fun a ↦ ?_, ?_⟩
  · exact (curves_base hK c p x onto fin).pull
      (HomotopyGroup.change (PathConnectedSpace.somePath a _)) (fun _ _ ↦ number_change ..)
  · obtain ⟨s, hs⟩ := sec
    refine ⟨⟨s.comp, s.continuous_postcomp⟩, fun k ↦ ?_⟩
    convert ContinuousMap.Homotopic.refl (ContinuousMap.evalPoint k)
    exact ContinuousMap.ext fun u ↦ hs (u k)

end Curves

section Products

variable {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
  {f : K → C(∀ i, A i, 𝕋)} {S : ι → Set K} {g : ∀ i, S i → C(A i, 𝕋)}

/-- Products. -/
lemma products (good : ∀ i, Complete (g i))
    (glue : ∀ i (k : S i), f k = (g i k).comp (.eval i))
    (op : ∀ i, IsOpen (S i)) (cover : ∀ k, ∃ i, k ∈ S i) :
    Complete f := by
  let inc (i) : C(S i, K) := ⟨_, continuous_subtype_val⟩
  constructor
  · have := fun i ↦ (good i).paths
    infer_instance
  · intro x
    have h (i) := (good i).good (x i)
    have eqn (a : π_ 1 _ x) (i) (k : S i) :
        number (f k) a = number (g i k) (HomotopyGroup.pi a i) := by
      rw [glue]
      exact (number_map (y := x i) (.eval i) rfl (g i k) a).symm
    constructor
    · intro a
      rw [IsLocallyConstant.iff_continuous, continuous_iff_continuousAt]
      intro k
      obtain ⟨i, hi⟩ := cover k
      refine ContinuousOn.continuousAt ?_ ((op i).mem_nhds hi)
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((h i).lc (HomotopyGroup.pi a i)).continuous.congr
        fun _ ↦ congrArg Multiplicative.toAdd (eqn ..).symm
    · intro v
      choose b hb using fun i ↦ (h i).onto (v.comap (inc i))
      obtain ⟨a, rfl⟩ := (HomotopyGroup.pi (a := x)).surjective b
      refine ⟨a, fun k ↦ ?_⟩
      obtain ⟨i, hi⟩ := cover k
      exact (congrArg Multiplicative.toAdd (eqn a i ⟨k, hi⟩)).trans (hb i ⟨k, hi⟩)
    · intro a ha
      apply order_pull HomotopyGroup.pi
      exact .pi fun i ↦ (h i).torsion _ fun k ↦ by rw [← eqn, ha]
    · have := fun i ↦ (h i).countable
      exact HomotopyGroup.pi.injective.countable
  · choose s hs using fun i ↦ (good i).realize
    let r (i) : C(C(K, 𝕋), C(S i, 𝕋)) := ⟨_, (inc i).continuous_precomp⟩
    refine ⟨.pi fun i ↦ (s i).comp (r i), fun k ↦ ?_⟩
    obtain ⟨i, hi⟩ := cover k
    rw [show f k = _ from glue i ⟨k, hi⟩]
    exact (hs i ⟨k, hi⟩).comp (.refl (r i))

end Products
end OAI.AlgebraicTopology.Winding
