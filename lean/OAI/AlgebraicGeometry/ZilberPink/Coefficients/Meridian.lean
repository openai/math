module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ArithmeticSystem
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BoundaryDiskTests
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PolynomialGrowth
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Convex

/-!
# Monodromy around meridians
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Filter
open scoped _root_.Topology Matrix.Norms.Operator

export OAI.NumberTheory.Transcendence.IteratedPeriods.BoundaryDisk
  (tendsto_q continuous_q q_step high_step high_basis)

 abbrev high := IteratedPeriods.BoundaryDisk.highIm
 abbrev q := IteratedPeriods.BoundaryDisk.diskParameter

/-- Positive imaginary tail. -/
def imray : Filter ℂ := map (fun x : ℝ => x * Complex.I) atTop

lemma imray_le_high : imray ≤ high := by
  change Tendsto _ atTop high
  apply tendsto_comap_iff.mpr
  simpa [Function.comp_def] using! (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Polylog bounds both ways along positive-imaginary tail. -/
def Polylog (P : ℂ → GL n ℂ) : Prop :=
  PurePeriod.Soft imray Complex.im (fun z => (P z).val) ∧
    PurePeriod.Soft imray Complex.im (fun z => ((P z)⁻¹).val)

lemma Polylog.congr {P Q : ℂ → GL n ℂ} (hp : Polylog P) (e : P =ᶠ[imray] Q) :
    Polylog Q :=
  ⟨hp.1.congr (e.fun_comp _), hp.2.congr (e.fun_comp (fun x => x⁻¹.val))⟩

lemma Polylog.mul {P Q : ℂ → GL n ℂ} (hp : Polylog P) (hq : Polylog Q) :
    Polylog (fun z => P z * Q z) := by
  exact ⟨hp.1.mul hq.1, hq.2.mul hp.2⟩

lemma Polylog.of_tendsto {P : ℂ → GL n ℂ} {p : GL n ℂ} (h : Tendsto P imray (𝓝 p)) :
    Polylog P :=
  ⟨PurePeriod.Soft.of_tendsto ((Units.continuous_val.tendsto p).comp h),
    PurePeriod.Soft.of_tendsto ((Units.continuous_val.tendsto p⁻¹).comp h.inv)⟩

variable {H : Hall}

/-- Continuous family of Mark lift on high tail, and meridian holonomy (1-step shift). -/
structure Meridian (V : ArithmeticSystem 2 H n) (a : ℂ → H.Mark) (M : GL n ℂ) : Prop where
  cont : ∀ᶠ z in high, ContinuousAt a z
  period : ∀ᶠ z in high, ∃ e, GeneralLinearGroup.map (algebraMap ℚ ℂ)
    (V.shift (a z) (a (z+1)) e) = M

lemma q_eq_exp (z : ℂ) : q z = Complex.exp (2 * Real.pi * Complex.I * z) := by
  change Complex.exp (_ / _) = _
  simp

lemma q_ne (z : ℂ) : q z ≠ 0 := by rw [q_eq_exp]; exact Complex.exp_ne_zero _

def qUnit (z : ℂ) : ℂˣ := .mk0 _ (q_ne z)

/-- 'eventually' can be localized in the scope of high. -/
lemma high_nhds {p : ℂ → Prop} (h : ∀ᶠ z in high, p z) :
    ∀ᶠ z in high, ∀ᶠ x in 𝓝 z, p x := by
  obtain ⟨b,_,hb⟩ := high_basis.eventually_iff.mp h
  exact high_basis.eventually_iff.mpr ⟨b,trivial,fun _ hz =>
    mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz) hb⟩

lemma high_open {p : ℂ → Prop} (h : ∀ᶠ z in high, p z) :
    ∃ U, U ∈ high ∧ IsOpen U ∧ ContractibleSpace U ∧ ∀ z ∈ U, p z := by
  obtain ⟨b,_,hb⟩ := high_basis.eventually_iff.mp h
  have large : {z : ℂ | b < z.im} ∈ high := high_basis.mem_of_mem trivial
  exact ⟨_,large, isOpen_lt continuous_const Complex.continuous_im,
    (convex_halfSpace_im_gt b).contractibleSpace (nonempty_of_mem large), hb⟩

lemma high_lift {x : ℂ → H.Pt} (hx : ∀ᶠ z in high, ContinuousAt x z) :
    ∃ a : ℂ → H.Mark, (∀ᶠ z in high, ContinuousAt a z) ∧ ∀ᶠ z in high, H.loc (a z) = x z := by
  classical
  obtain ⟨U,large,op,ct,h⟩ := high_open hx
  let g : C(U,H.Pt) := ⟨_,(op.continuousOn_iff.mpr h).domRestrict⟩
  have := op.locallyPathConnectedSpace
  obtain ⟨z₀,h₀⟩ := nonempty_of_mem large
  obtain ⟨t₀,ht⟩ := H.surjective (g ⟨z₀,h₀⟩)
  obtain ⟨G,⟨_,lift⟩,_⟩ := H.covering.existsUnique_continuousMap_lifts g _ _ ht
  let u z := if hz : z ∈ U then G ⟨z,hz⟩ else t₀
  have cu : ContinuousOn u U := by
    have : U.domRestrict u = G := funext fun z => dite_eq_left z.property
    rw [continuousOn_iff_continuous_domRestrict, this]
    exact G.continuous
  refine ⟨u,mem_of_superset large (op.continuousOn_iff.mp cu),?_⟩
  filter_upwards [large] with z hz
  rw [show u z = _ from dite_eq_left hz]
  exact congrFun lift ⟨z,hz⟩

lemma mark_tendsto {T : Type*} [TopologicalSpace T] {l : Filter T} [l.NeBot] {a : T → H.Mark}
    (conn : ∀ S ∈ l, ∃ U ∈ l, IsPreconnected U ∧ U ⊆ S)
    (ha : ∀ᶠ z in l, ContinuousAt a z) {x : H.Pt} (hx : Tendsto (fun z => H.loc (a z)) l (𝓝 x)) :
    ∃ s, H.loc s = x ∧ Tendsto a l (𝓝 s) := by
  obtain ⟨t,rfl⟩ := H.surjective x
  obtain ⟨e,ht,he⟩ := H.covering.isLocalHomeomorph t
  have ht' : H.loc t ∈ e.target := he.symm ▸ e.map_source ht
  obtain ⟨U,large,c,hu⟩ := conn _ (ha.and (hx (e.open_target.mem_nhds ht')))
  obtain ⟨z,hz⟩ := nonempty_of_mem large
  have loc (w) (hw : w ∈ U) : H.loc (e.symm (H.loc (a w))) = H.loc (a w) :=
    (congrFun he _).trans (e.right_inv (hu hw).2)
  obtain ⟨p,hp,h0⟩ := (Hom.id H).through _ _ (show
    H.loc (e.symm (H.loc (a z))) = H.loc (a z) from loc _ hz)
  have lp s : H.loc (p.lift s) = H.loc s := by rw [p.loc_lift, hp]; rfl
  have ca : ContinuousOn a U := fun _ h => (hu h).1.continuousWithinAt
  have fc : ContinuousOn (fun w => p.lift (e.symm (H.loc (a w)))) U :=
    p.lift.continuous.comp_continuousOn (e.continuousOn_symm.comp
      (H.loc.continuous.comp_continuousOn ca) (fun _ h => (hu h).2))
  have eq := H.covering.eqOn_of_comp_eqOn c fc ca (fun w hw => (lp _).trans (loc _ hw)) hz h0
  exact ⟨_,(lp _).trans ((congrFun he _).trans (e.right_inv ht')),
    ((p.lift.continuous.tendsto _).comp ((e.symm.continuousAt ht').tendsto.comp hx)).congr'
      (mem_of_superset large eq)⟩

lemma high_tendsto {a : ℂ → H.Mark} (ha : ∀ᶠ z in high, ContinuousAt a z)
    {x : H.Pt} (hx : Tendsto (fun z => H.loc (a z)) high (𝓝 x)) :
    ∃ s, H.loc s = x ∧ Tendsto a high (𝓝 s) := by
  refine mark_tendsto (fun S h => ?_) ha hx
  obtain ⟨U,large,_,ct,s⟩ := high_open (p := fun z => z ∈ S) h
  exact ⟨U,large,isPreconnected_iff_preconnectedSpace.mpr inferInstance,s⟩

variable {a : ℂ → H.Mark}

lemma exists_meridian (V : ArithmeticSystem 2 H n) (ha : ∀ᶠ z in high, ContinuousAt a z)
    (pe : ∀ᶠ z in high, H.loc (a z) = H.loc (a (z+1))) :
    ∃ M, Meridian V a M := by
  obtain ⟨U,large,_,ct,s⟩ := high_open (ha.and ((high_step.eventually ha).and pe))
  let u z := a (z+1)
  have ca : ContinuousOn a U := fun _ h => (s _ h).1.continuousWithinAt
  have cu : ContinuousOn u U := fun _ h =>
    ((s _ h).2.1.comp (f := fun z => z+1) (continuousAt_id.add continuousAt_const)).continuousWithinAt
  obtain ⟨z,hz⟩ := nonempty_of_mem large
  refine ⟨GeneralLinearGroup.map (algebraMap ℚ ℂ) (V.shift _ _ (s _ hz).2.2), ha, ?_⟩
  filter_upwards [large] with y hy
  exact ⟨(s _ hy).2.2, congrArg _ (V.shift_eq ⟨_,ca.domRestrict⟩ ⟨_,cu.domRestrict⟩
    (fun w => (s _ w.prop).2.2) ⟨_,hy⟩ ⟨_,hz⟩)⟩

variable {V : ArithmeticSystem 2 H n} {M : GL n ℂ}

lemma Meridian.loc (h : Meridian V a M) : ∀ᶠ z in high, H.loc (a z) = H.loc (a (z+1)) :=
  h.period.mono fun _ h => h.choose

lemma Meridian.unique (h : Meridian V a M) {N} (k : Meridian V a N) : M = N := by
  obtain ⟨z,⟨_,m⟩,_,n⟩ := (h.period.and k.period).exists
  exact m.symm.trans n

lemma Meridian.eq_one (h : Meridian V a M)
    {x : H.Pt} (hx : Tendsto (fun z => H.loc (a z)) high (𝓝 x)) : M = 1 := by
  obtain ⟨s,_,t⟩ := high_tendsto h.cont hx
  obtain ⟨e,hs,he⟩ := H.covering.isLocalHomeomorph s
  have ev : ∀ᶠ z in high, a z ∈ e.source := t (e.open_source.mem_nhds hs)
  obtain ⟨z,⟨p,m⟩,u,v⟩ := (h.period.and (ev.and (high_step.eventually ev))).exists
  have d := e.injOn u v ((congrFun he _).symm.trans (p.trans (congrFun he _)))
  rw [← m]
  generalize a z = s₁, a (z+1) = s₂ at *
  subst s₂
  simp

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
