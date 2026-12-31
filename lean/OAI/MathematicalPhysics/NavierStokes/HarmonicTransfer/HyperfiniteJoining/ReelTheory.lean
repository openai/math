module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Scene
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColInterior
public import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Glue
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.HyperfiniteJoining

open Analysis.AsymptoticField Set Metric Filter
open scoped Topology FastCol

/-- Command given by a harmonic polynomial. -/
public theorem Command.ceval [Scale] [HarmCol] {I : Set 𝓡} {d : ℕ}
    {u : 𝓡 → Col (VJet d)}
    (h : Regular u) : Command I (fun t => VJet.ceval (u t)) where
  reg := NearlyInternal.RegOn.ceval (h.after RegularOn.id.fst) RegularOn.id.snd
  div _ _ := VJet.cdiv_ceval _
  curl _ _ := VJet.ccurl_ceval _

-- Avoid costly defeq unfolding through the kernel bodies.
attribute [local irreducible] NearlyInternal.cBs

namespace Reel

/-! ## Joint price -/

variable [Scale] {I H γ C L} (R : Reel I H γ C L)
include R

theorem width : 0 < C⁻¹ := inv_pos.mpr (zero_lt_one.trans_le R.large)

theorem open' : IsOpen I := (R.scene 0 (by simpa using R.width)).isOpen

theorem shrink {a : 𝓡} (ha : ‖a‖ = C⁻¹) (z : 𝓡) (hz : ‖z‖ < 1) : ‖a * z‖ < C⁻¹ := by
  rw [norm_mul, ha]
  exact mul_lt_of_lt_one_right R.width hz

theorem discFull {a : 𝓡} (ha : ‖a‖ = C⁻¹) {t} (ht : t ∈ I) (x : AsymptoticVector3) :
    Disc (fun z => L (t, a * z) x) := by
  intro r hr
  obtain ⟨m, hm, hm'⟩ := exists_between hr
  obtain ⟨u, rfl⟩ := NormSurj.exists_eq (K := 𝓡) ((norm_nonneg _).trans_lt hm)
  have hu := (norm_nonneg _).trans_lt hm
  have h : ‖u⁻¹ * r‖ < 1 := by rw [norm_mul, norm_inv, inv_mul_lt_iff₀ hu, mul_one]; exact hm
  simpa [mul_assoc, norm_pos_iff.mp hu] using R.disc t ht x _ (R.shrink ha u hm') _ h

theorem jointFull {a : 𝓡} (ha : ‖a‖ = C⁻¹) :
    RegularOn (fun p => L (p.2.1, a * p.1) p.2.2)
      ({z | ‖z‖ < 1} ×ˢ (I ×ˢ univ)) := by
  refine Disc.joint_bound (f := fun z (p : 𝓡 × AsymptoticVector3) => L (p.1, a * z) p.2)
    (R.open'.prod isOpen_univ)
    (fun z hz => (R.scene _ (R.shrink ha z hz)).reg)
    (fun p hp => R.discFull (t := p.1) ha hp.1 p.2) ?_
  intro z hz vs
  obtain ⟨c, hc, hv⟩ := dc_scale_word (closedBall_mem_nhds _ R.width) vs
  refine ⟨C / ‖c ^ vs.length‖,
    fun p hp => (le_div_iff₀' (norm_pos_iff.mpr (pow_ne_zero _ hc))).mpr ?_⟩
  let f := fun (p : 𝓡 × AsymptoticVector3) => L (p.1, a * z) p.2
  have hj : JetBound (closedBall 0 C⁻¹) f p C :=
    (R.scene _ (R.shrink ha z hz)).jet _ hp.1 _
  have h := hj.bound _ hv
  rw [hj.reg.cdr.cds_smul_dirs, norm_smul] at h
  exact h

abbrev domain (I : Set 𝓡) (C : ℝ) := I ×ˢ {σ : 𝓡 | ‖σ‖ < C⁻¹}

theorem openDomain : IsOpen (domain I C) :=
  R.open'.prod (isOpen_lt continuous_norm continuous_const)

theorem expand {a : 𝓡} (ha : ‖a‖ = C⁻¹) {σ : 𝓡} (h : ‖σ‖ < C⁻¹) :
    ‖a⁻¹ * σ‖ < 1 := by
  rw [norm_mul, norm_inv, ha, inv_mul_lt_iff₀ R.width, mul_one]
  exact h

theorem joint : RegularOn (Function.uncurry L) (domain I C ×ˢ univ) := by
  obtain ⟨a, ha⟩ := NormSurj.exists_eq (K := 𝓡) R.width
  refine ((R.jointFull ha).comp
    (((RegularOn.const a⁻¹).mul RegularOn.id.fst.snd).prod
      (RegularOn.id.fst.fst.prod RegularOn.id.snd))
    (fun _ hp => ⟨R.expand ha hp.1.2, hp.1.1, trivial⟩)).congr ?_
  have ne : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ R.width)
  intro q _
  simp only [mul_inv_cancel_left₀ ne]
  rfl

open ContinuousLinearMap in
theorem jet {p} (hp : p ∈ domain I C) (x : AsymptoticVector3) :
    JetBound (Vortex.priceDirs C 1) (Function.uncurry L) (p, x) C := by
  obtain ⟨a, ha⟩ := NormSurj.exists_eq (K := 𝓡) R.width
  let e : ((𝓡 × 𝓡) × AsymptoticVector3) →L[𝓡] (𝓡 × (𝓡 × AsymptoticVector3)) :=
    (a⁻¹ • ((snd ..).comp (fst ..))).prod (((fst ..).comp (fst ..)).prod (snd ..))
  have h := Disc.joint_cjet (f := fun z (q : 𝓡 × AsymptoticVector3) => L (q.1, a * z) q.2)
    (R.open'.prod isOpen_univ) (R.jointFull ha)
    (fun q hq => R.discFull (t := q.1) ha hq.1 q.2)
    (x := (p.1, x)) ⟨hp.1, trivial⟩ (P := closedBall 0 C⁻¹) (A := C)
    (fun z hz => (R.scene _ (R.shrink ha z hz)).jet p.1 hp.1 x) (R.expand ha hp.2)
  refine (JetBound.comp_linear e (x := (p, x)) h ?_).congr ?_
  · intro q hq
    refine ⟨show ‖a⁻¹ * q.1.2‖ ≤ 1 from ?_, mem_closedBall_zero_iff.mpr ?_⟩
    · rw [norm_mul, norm_inv, ha, inv_mul_le_iff₀ R.width, mul_one]
      exact mem_closedBall_zero_iff.mp hq.1.2
    · exact max_le ((one_div C) ▸ mem_closedBall_zero_iff.mp hq.1.1)
        (mem_closedBall_zero_iff.mp hq.2)
  · filter_upwards
    intro q
    change _ = L (q.1.1, a * (a⁻¹ * q.1.2)) q.2
    have ne : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ R.width)
    rw [mul_inv_cancel_left₀ ne]
    rfl

theorem confined {p} (hp : p ∈ domain I C) : Function.support (L p) ⊆ closedBall 0 1 :=
  (R.scene _ hp.2).confined _ hp.1

theorem price {p} (hp : p ∈ domain I C) : L.Price C 1 p :=
  ⟨R.large, R.jet hp, subset_trans (R.confined hp) (closedBall_subset_closedBall R.large),
    (R.scene _ hp.2).safe _ hp.1⟩

theorem evolves : L.Evolving (domain I C) (fun p => H p.1) (fun p => p.2 * γ p.1) where
  isOpen := R.openDomain
  reg := R.joint
  limited := ⟨_, fun _ => R.confined⟩
  safe := ⟨_, R.width, fun _ hp => (R.price hp).safe⟩
  div _ hp := (R.scene _ hp.2).div _ hp.1
  ambient := R.command.reg.comp (RegularOn.id.fst.fst.prod RegularOn.id.snd)
    (fun _ h => ⟨h.1.1, trivial⟩)
  harmonic _ hp x _ := ⟨R.command.div _ hp.1 x, R.command.curl _ hp.1 x⟩
  shader _ hp := (R.scene _ hp.2).shader _ hp.1

theorem fit [Params] [FarApart] (hC : C ≤ deep) : scope I ⊆ domain I C := by
  intro p hp
  refine ⟨hp.1, (mem_ball_zero_iff.mp hp.2).trans_le ?_⟩
  exact le_trans (by tfast) (inv_anti₀ (zero_lt_one.trans_le R.large) hC)

/-- Joint layer regularity on the common scope. -/
public theorem evolving_price [Params] [FarApart] (hc : C ≤ deep) :
    L.Evolving (scope I) (fun p => H p.1) (fun p => p.2 * γ p.1) ∧
    ∀ p ∈ scope I, L.Price C 1 p :=
  ⟨R.evolves.mono (isOpen_scope R.open') (R.fit hc),
    fun _ hp => R.price (R.fit hc hp)⟩

/-! ## Stress derivative of velocity -/

theorem zero {t} (ht : t ∈ I) : (t, 0) ∈ domain I C :=
  ⟨ht, by simpa using R.width⟩

variable [NearlyInternal.ColKernelTheory]

theorem bReg {t} (ht : t ∈ I) (x) :
    RegularOn (fun σ => L.b (t, σ) x) (ball 0 C⁻¹) :=
  R.evolves.reg_b.comp (((RegularOn.const t).prod RegularOn.id).prod (RegularOn.const x))
    (fun _ h => ⟨⟨ht, mem_ball_zero_iff.mp h⟩, trivial⟩)

theorem bRig {t} (ht : t ∈ I) (x) :
    RigOn (fun σ => L.b (t, σ) x) (ball 0 C⁻¹) := by
  refine rigOn_ball_of_cjet (A := C^2) R.width (R.bReg ht x) (fun σ h => ?_)
  have hp : (t, σ) ∈ domain I C := ⟨ht, mem_ball_zero_iff.mp h⟩
  have h := R.evolves.jet_b hp (R.price hp)
    ((R.openDomain.eventually_mem hp).mono fun _ h => (R.price h).support) x
  rw [Vortex.priceDirs, one_div, closedBall_prod_same] at h
  exact (h.left (P := closedBall 0 C⁻¹) (fun _ hp => ⟨hp, mem_closedBall_self R.width.le⟩)).right
    (fun _ hp => by simpa using hp)

end Reel

section
variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  {S : Set X}

theorem stressJet (hs : IsOpen S) {C} (hc : 0 < C⁻¹) (f : 𝓡 → X → AsymptoticVector3)
    (hr : RegularOn (Function.uncurry f) (ball 0 C⁻¹ ×ˢ S))
    (hd : ∀ y ∈ S, RigOn (fun z => f z y) (ball 0 C⁻¹))
    {x} (hx : x ∈ S) {P A} (hj : ∀ σ, ‖σ‖ < C⁻¹ → JetBound P (f σ) x A) :
    JetBound P (fun y => dirDerivWithin univ 1 (fun σ => f σ y) 0) x (A * C) := by
  have h := hr.regAt ((isOpen_ball.prod hs).mem_nhds (x := (0, x)) ⟨mem_ball_self hc, hx⟩)
  refine ⟨RegularAt.comp (f := fun y => (0, y)) (h.reg_cds_left [1]) ((RegularAt.const _).prod .id),
    fun vs hv => ?_⟩
  refine le_trans (le_of_eq (congrArg (‖·‖) (h.cds_swap [1] vs).symm)) ?_
  rw [← div_inv_eq_mul]
  exact Disc.cds_vertical hs hc (fun _ hz =>
    hr.comp ((RegularOn.const _).prod .id)
      (fun _ hy => ⟨mem_ball_zero_iff.mpr hz, hy⟩))
    hd hx vs (fun _ hz => (hj _ hz).bound _ hv)

end

namespace Reel
variable [Scale] [NearlyInternal.ColKernelTheory] {I H γ C L} (R : Reel I H γ C L) {t x}
include R

theorem farVar (ht : t ∈ I) (hx : 1 < ‖x‖) :
    JetBound (closedBall 0 sight) (fun s => L.b1 s x) t (C * C) :=
  stressJet R.open' R.width (fun σ s => L.b (s, σ) x)
    (R.evolves.reg_b.comp ((RegularOn.id.snd.prod RegularOn.id.fst).prod (RegularOn.const x))
      fun _ h => ⟨⟨h.2, mem_ball_zero_iff.mp h.1⟩, trivial⟩)
    (fun _ hs => R.bRig hs x) ht
    (fun _ h => (R.scene _ h).far t ht x hx)

public theorem variation_spatial (ht : t ∈ I) {P A}
    (jet : ∀ σ, ‖σ‖ < C⁻¹ → JetBound P (L.b (t, σ)) x A) :
    JetBound P (L.b1 t) x (A * C) :=
  stressJet isOpen_univ R.width (fun σ => L.b (t, σ))
    (R.evolves.reg_b.comp (((RegularOn.const t).prod RegularOn.id.fst).prod RegularOn.id.snd)
      fun _ h => ⟨⟨ht, mem_ball_zero_iff.mp h.1⟩, trivial⟩)
    (fun y _ => R.bRig ht y) (mem_univ _) jet

end Reel

public theorem Reel.variation_disc [Scale] [Params] [NearlyInternal.ColKernelTheory]
    {I C A} {L : 𝓡 → Vortex}
    (hh : ∀ z : 𝓡, ‖z‖ < 1 → ∃ H γ, Harvest I H γ C A (L z))
    {t} (ht : t ∈ I) {x}
    (hd : ∀ σ, ‖σ‖ < Slot.tiny → Disc (fun z => (L z).b (t, σ) x)) :
    Disc (fun z => (L z).b1 t x) := by
  have h : ball (0 : 𝓡) Slot.tiny ∈ 𝓝 0 := ball_mem_nhds _ (Real.exp_pos _)
  refine Disc.cd (f := fun z σ => (L z).b (t, σ) x)
    (mem_of_superset h fun _ hs => hd _ (mem_ball_zero_iff.mp hs)) (fun z hz => ?_) 1
  obtain ⟨_, _, g⟩ := hh z hz
  exact (g.evolving.reg_b.comp (((RegularOn.const t).prod RegularOn.id).prod (RegularOn.const x))
    (fun _ hs => ⟨⟨ht, hs⟩, trivial⟩)).regAt h

/-- Glow on a trial disc from analyticity of undifferentiated fields alone. -/
public theorem Reel.glow [Scale] [Params] [NearlyInternal.ColKernelTheory]
    {I C A} {L : 𝓡 → Vortex}
    (hh : ∀ z : 𝓡, ‖z‖ < 1 → ∃ H γ, Harvest I H γ C A (L z))
    (hd : ∀ p ∈ scope I, ∀ x, 1 < ‖x‖ → Disc (fun z => (L z).b p x)) :
    Glow I L :=
  ⟨fun _ ht x => hd _ (zero_mem_scope ht) x,
    fun _ ht x hx => variation_disc hh ht fun _ h => hd _ (mem_scope.mpr ⟨ht, h⟩) x hx⟩

/-! ## Improving times and taking space derivatives -/

variable [Scale]

theorem timeStep [Params] {a b} (hab : a ≤ b) (hw : sight ≤ ‖b - a‖) :
    JetStep (stage a b) (closedBall 0 sight) := by
  apply JetStep.of_ordConnected (ordConnected_thicken ordConnected_Icc)
  exact fun _ hv => ⟨_, left_mem_stage hab, _, right_mem_stage hab,
    (mem_closedBall_zero_iff.mp hv).trans hw⟩

theorem remains {x y : AsymptoticVector3} (hx : 1 < ‖x‖) (hy : y ∈ ball x ‖x‖) : 1 < ‖y‖ := by
  rwa [um_eq_of_near (mem_ball_iff_norm.mp hy)]

theorem finish {I} (hi : IsOpen I) (hw : JetStep I (closedBall 0 sight))
    (g : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (hr : RegularOn (Function.uncurry g) (I ×ˢ univ)) {C A}
    (ht : ∀ s ∈ I, ∀ y, 1 < ‖y‖ → JetBound (closedBall 0 sight) (fun t => g t y) s C)
    (hx : ∀ s ∈ I, ∀ x, 1 < ‖x‖ → RigOn (g s) (ball x ‖x‖))
    (ha : ∀ s ∈ I, ∀ x, 1 < ‖x‖ → ‖g s x‖ ≤ A) :
    Exterior I A g := by
  refine ⟨hr.mono (prod_mono (Subset.refl _) (subset_univ _)), fun t hit x hix => ?_⟩
  have hp := zero_lt_one.trans hix
  have reg : DiscRegion 𝓡 (ball x ‖x‖) (closedBall 0 ‖x‖) := by
    rw [um_box_eq.symm]
    exact discRegion_ball hp le_rfl
  refine reg.joint_cjet _ hi (hr.mono (prod_mono (Subset.refl _) (subset_univ _)))
    ?_ hit (mem_ball_self hp) ?_
  · exact fun s hs y hy v hv =>
      hx s hs x hix (Disc.line y v) (fun _ hz => reg.add_smul hy hv hz)
  · intro y hy
    have h := remains hix hy
    exact (hr.holdRight (mem_univ y)).interp hi (Subset.refl _) hw
      (fun s hs => ht s hs y h) (fun s hs => ha s hs y h) t hit

variable [NearlyInternal.ColKernelTheory]

namespace Reel

theorem spaceRig {I H γ C L} (R : Reel I H γ C L)
    {p} (h : p ∈ domain I C) {x} (hx : 1 < ‖x‖) : RigOn (L.b p) (ball x ‖x‖) := by
  have s := R.scene _ h.2
  have hb := (R.evolves.reg_b.holdLeft h).mono (subset_univ (ball x ‖x‖))
  have hp := zero_lt_one.trans hx
  refine rigOn_ball_of_cjet hp hb (A := C) fun y hy => ?_
  refine (NearlyInternal.cjet_vacuum hp ?_
    (fun z _ => congrFun (R.evolves.cdiv_b h) z) ?_ ?_).mono_set
    (fun _ => mem_closedBall_zero_iff.mpr)
  all_goals rw [← IsUltrametricDist.ball_eq_of_mem hy]
  · exact hb
  · exact fun z hz => (congrFun (R.evolves.ccurl_b h) z).trans (s.omega_zero h.1 (remains hx hz))
  · exact fun z hz => (s.far _ h.1 z (remains hx hz)).norm

theorem spaceRigVar {I H γ C L} (R : Reel I H γ C L)
    {t} (ht : t ∈ I) {x} (hx : 1 < ‖x‖) : RigOn (L.b1 t) (ball x ‖x‖) := by
  intro p hd hm
  have hn := ball_mem_nhds (0 : 𝓡) R.width
  exact Disc.cd (f := fun z σ => L.b (t, σ) (p z))
    (mem_of_superset hn (fun _ h =>
      R.spaceRig ⟨ht, mem_ball_zero_iff.mp h⟩ hx hd hm))
    (fun z _ => (R.bReg ht (p z)).regAt hn) 1

variable [Params] {a b H γ C L} (R : Reel (stage a b) H γ C L)
include R

public theorem exterior (hab : a ≤ b) (hw : sight ≤ ‖b - a‖)
    {A A1} (ext : ∀ t ∈ stage a b, ∀ x, 1 < ‖x‖ → ‖L.b (t, 0) x‖ ≤ A)
    (ext1 : ∀ t ∈ stage a b, ∀ x, 1 < ‖x‖ → ‖L.b1 t x‖ ≤ A1) :
    Exterior (stage a b) A (fun t => L.b (t, 0)) ∧ Exterior (stage a b) A1 L.b1 := by
  have h := R.scene 0 (by simpa using R.width)
  constructor
  · exact finish R.open' (timeStep hab hw) (fun t => L.b (t, 0)) h.reg_b h.far
      (fun _ ht _ => R.spaceRig (R.zero ht)) ext
  · exact finish R.open' (timeStep hab hw) _
      (R.evolves.reg_b1.mono fun _ hp => ⟨R.zero hp.1, trivial⟩)
      (fun _ ht _ hx => R.farVar ht hx) (fun _ ht _ hx => R.spaceRigVar ht hx) ext1

variable [FarApart] (hc : C ≤ deep)
include hc

/-- Ambient packing result, given the separate stability and sharp
pointwise exterior bounds for base and variation. -/
public theorem deep_ambient (hab : a < b) (hw : sight ≤ ‖b - a‖)
    {r} (hr : Room (L.current H) H (stage a b) workspace r C)
    {A} (ext : ∀ t ∈ stage a b, ∀ x, 1 < ‖x‖ → ‖L.b (t, 0) x‖ ≤ A)
    (ext1 : ∀ t ∈ stage a b, ∀ x, 1 < ‖x‖ → ‖L.b1 t x‖ ≤ variationCost) :
    Ambient (stage a b) H γ C A r L := by
  obtain ⟨ev, p⟩ := R.evolving_price hc
  obtain ⟨e, e1⟩ := R.exterior hab.le hw ext ext1
  exact ⟨⟨R.open', R.command, ev, p, fun _ hp => R.confined (R.fit hc hp), e, e1⟩, hr⟩

omit hc in
/-- Non-deep stage: no pointwise first-variation estimate needed. -/
public theorem ambient (h : C ≤ budget) (hab : a < b) (hw : sight ≤ ‖b - a‖)
    {r} (hr : Room (L.current H) H (stage a b) workspace r C)
    {A} (ext : ∀ t ∈ stage a b, ∀ x, 1 < ‖x‖ → ‖L.b (t, 0) x‖ ≤ A) :
    Ambient (stage a b) H γ C A r L := by
  refine R.deep_ambient (h.trans (by tfast)) hab hw hr ext fun _ ht _ hx => ?_
  refine (R.farVar ht hx).norm.trans ?_
  exact (mul_self_le_mul_self (zero_le_one.trans R.large) h).trans (by tfast)

end Reel
end HarmonicTransfer.HyperfiniteJoining

end

end OAI.MathematicalPhysics.NavierStokes
