module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Lens
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Service
public import OAI.Analysis.AsymptoticField.SpacetimeFrames
public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMap
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Pricing on deep legs

The pure estate, its ledger and fields. Both time and space
rates are petite, which makes pricing equivalent to certain
jet estimates or disc estimates (plus global regularity or
near-internality). In particular we can use this for substitutions
in disc families.

* Mixed-shift speed and pair behavior. Even the frame changes
  little in relative terms. Used for the kernel and slot pivot.
* Field prices, integration, shifts.
* Similar prices with angle variables, on the stage for shear
  layers.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open Analysis.AsymptoticField Set
open scoped FastCol
local notation "ST" => 𝓡 × AsymptoticVector3

variable [Scale]

/-! ## Pair bound from relative jets -/

namespace Asymptotic

/-- Relative jet control at a single pair of space points propagates
to synchronized discs. Use coarser control throughout the domain to
make the Taylor series sum, and the center jet to bound it. -/
theorem pair_bdisc {U : Set 𝓡} {Ω : Set AsymptoticVector3} {P : Set (ST)}
    {S : ST → AsymptoticVector3}
    (region : DiscRegion 𝓡 (U ×ˢ Ω) P)
    (reg : RegularOn S (U ×ˢ Ω))
    (jets : ∀ p ∈ U ×ˢ Ω, JetBound P S p 1)
    {t x y} (ht : t ∈ U) (hx : x ∈ Ω) (hy : y ∈ Ω)
    (j : JetBound P (fun p => S (p.1, x + p.2) - S (p.1, y + p.2))
      (t, 0) ‖S (t, x) - S (t, y)‖)
    {v} (hv : v ∈ P) :
    BDisc (fun z : 𝓡 => S ((t, x) + z • v) - S ((t, y) + z • v))
      ‖S (t, x) - S (t, y)‖ := by
  -- Subtract the actual Taylor expansions.
  let g (x : AsymptoticVector3) (p : ST) := S ((0, x) + p)
  have center (x : AsymptoticVector3) : ((0, x) : ST) + (t, 0) = (t, x) := by simp
  have cdr {x} (hx : x ∈ Ω) : CDR (g x) univ (t, 0) := by
    have a := jets (((0, x) : ST) + (t, 0)) (by rw [center]; exact ⟨ht, hx⟩)
    exact (JetBound.comp_affine _ (.id ..) a (fun _ h => h)).reg.cdr
  have jet : JetBound P (fun p => g x p - g y p) (t, 0) ‖S (t, x) - S (t, y)‖ := by
    have e x : g x = fun p => S (p.1, x + p.2) :=
      funext fun _ => congrArg S (Prod.ext (zero_add _) rfl)
    rw [e, e]
    exact j
  refine (CJet.lineTaylor jet hv).congr fun z hz => ?_
  have along {p} (hp : p ∈ U ×ˢ Ω) s (hs : s ∈ uIcc 0 z) :=
    region.add_smul hp hv ((dc_norm_step hs).trans_lt hz)
  have limit {p} (hp : p ∈ U ×ˢ Ω) :=
    reg.tendsto_taylor_open region.isOpen hz (along hp)
      (fun _ hs => (jets _ (along hp _ hs)).bound_replicate hv)
  refine tendsto_nhds_unique (hasSum_taylorDisc (jet.bound_replicate hv) hz).tendsto_sum_nat ?_
  simp only [(cdr hx).cds_sub (cdr hy)]
  simp only [g, cds_comp_add_left, center, smul_sub, Finset.sum_sub_distrib]
  exact (limit (p := (t, x)) ⟨ht, hx⟩).sub (limit (p := (t, y)) ⟨ht, hy⟩)

end Asymptotic

namespace LayerMatching

open MovingDomain Real
open scoped Matrix Matrix.Norms.Elementwise

/-! ## Pure estate and speed -/

namespace Estate

variable {E : Estate}

/-- Mixed-shift rate. -/
def speed (E : Estate) (v : ST) : ℝ :=
  max (exp E.bt * ‖v.1‖) ‖E.dx * v.2‖

section
variable (E)

theorem speed_smul (r : 𝓡) (v : ST) :
    E.speed (r • v) = ‖r‖ * E.speed v := by
  unfold speed
  rw [Prod.smul_fst, Prod.smul_snd, norm_smul, mul_smul_comm, norm_smul,
    mul_left_comm, mul_max_of_nonneg _ _ (norm_nonneg _)]

theorem speed_zero : E.speed 0 = 0 := by simp [speed]

theorem speed_nn (v : ST) : 0 ≤ E.speed v := (norm_nonneg _).trans (le_max_right ..)

theorem speed_lt_one (v : ST) :
    E.speed v < 1 ↔ ‖v.1‖ < exp (-E.bt) ∧ ‖E.dx * v.2‖ < 1 := by
  rw [speed, max_lt_iff, Real.exp_neg, ← lt_inv_mul_iff₀ (exp_pos _), mul_one]

theorem mem_dirs (v : ST) : v ∈ E.dirs ↔ E.speed v ≤ 1 := by
  change ‖v.1‖ ≤ exp (-E.bt) ∧ ‖E.dx * v.2‖ ≤ 1 ↔ _
  rw [speed, max_le_iff, Real.exp_neg, ← le_inv_mul_iff₀ (exp_pos _), mul_one]

end

namespace OK
variable (e : E.OK)
include e

theorem p : 0 < E.p :=
  lt_of_lt_of_le (mul_pos (by norm_num) e.g) e.room

theorem d : 0 < E.d :=
  lt_trans (Real.exp_pos _) e.depth

theorem cheap : E.fee < E.d := by
  trop [lin% e.p, e.depth]

theorem clock : E.clock.OK where
  openRep := e.open_U
  bounded := by
    refine ⟨max 1 ‖E.start‖, fun t h => ?_⟩
    exact um_pass ((e.span t h).trans (le_max_left ..)) (le_max_right ..)
  lower := ⟨_, Real.exp_pos _, fun _ _ => le_rfl⟩
  upper := ⟨_, fun _ _ => le_rfl⟩
  small _ h := h
  norm_le _ h := le_of_lt h
  down _ h a := lt_of_le_of_lt (norm_le_norm_of_abs_le_abs a) h
  mem {t s} h d := by
    rw [← add_sub_cancel t s]
    exact e.stable_U h d
  span_eq _ _ := rfl
  width_eq _ _ := rfl

theorem ledger : E.L.OK where
  clock := e.clock
  time hp := hp.1
  mem {p q} hp h := by
    refine ⟨e.clock.mem hp.1 h.1, ?_⟩
    rw [← add_sub_cancel p.2 q.2]
    exact e.stable_Ω hp.2 h.2
  cap_eq _ _ := rfl
  linear _ := ⟨mul_add _, fun a x => mul_smul_comm ..⟩
  upper := ⟨‖E.dx‖, fun _ _ _ => norm_mul_le ..⟩
  lower := by
    refine ⟨‖E.dx⁻¹‖, fun t _ v => (norm_mul_le E.dx⁻¹ (E.dx * v)).trans' ?_⟩
    have he : E.dx⁻¹ * E.dx = 1 := funext fun i => inv_mul_cancel₀ (e.dx i).ne'
    rw [← mul_assoc, he, one_mul]

theorem epoch : Epoch E.L E.start E.start ∅ :=
  .fixed e.ledger e.start e.ord rfl (fun _ _ => rfl)

theorem inlage : MovingDomain.Inlage E.U E.dom E.core := by
  obtain ⟨L, k, sub, inner⟩ := e.inset
  exact {
    op_base := e.open_U
    op := e.move.op
    time := fun _ h => h.1
    sub := prod_mono Subset.rfl (sub.trans inner)
    inner := fun _ kh a =>
      ⟨_, kh.prod k, fun _ h => ⟨h.2.1, sub h.1.2⟩, prod_mono a inner⟩
  }

theorem stable {p v : ST} (hp : p ∈ E.dom) (hv : E.speed v < 1) :
    p + v ∈ E.dom :=
  let ⟨a, b⟩ := (E.speed_lt_one v).mp hv
  ⟨e.stable_U hp.1 a.le, e.stable_Ω hp.2 b⟩

theorem region : DiscRegion 𝓡 E.dom E.dirs where
  nhds := e.ledger.dirs_nhds e.start
  add_smul {_ _} hp hv {_} hz := e.stable hp (by rw [E.speed_smul]; trop [hz, (E.mem_dirs _).mp hv])

theorem speed_separates (v : ST) (h : E.speed v ≤ 0) : v = 0 := by
  rcases max_le_iff.mp h with ⟨a, b⟩
  refine Prod.ext (norm_le_zero_iff.mp ?_) (funext fun i => ?_)
  · exact nonpos_of_mul_nonpos_right a (exp_pos _)
  · exact (mul_eq_zero.mp (congrFun (norm_le_zero_iff.mp b) i)).resolve_left (e.dx i).ne'

theorem normalize (v : ST) : ∃ z : 𝓡, ∃ u ∈ E.dirs, v = z • u ∧ ‖z‖ = E.speed v := by
  rcases le_or_gt (E.speed v) 0 with h | h
  · rw [e.speed_separates v h]
    exact ⟨0, 0, by rw [E.mem_dirs, E.speed_zero]; norm_num, by simp [speed_zero]⟩
  let z := cpowN (Real.log (E.speed v))
  have hz : ‖z‖ = E.speed v := (norm_cpowN _).trans (exp_log h)
  refine ⟨z, z⁻¹ • v, ?_, (smul_inv_smul₀ (cpowN_pos _).ne' _).symm, hz⟩
  rw [E.mem_dirs, E.speed_smul, norm_inv, hz, inv_mul_cancel₀ h.ne']

/-! ## Synchronized pairs and frames -/

section

variable {t : 𝓡} {x y : AsymptoticVector3}

/-- Relative disc bound. -/
theorem pair_disc (ht : t ∈ E.U) (hx : x ∈ E.Ω) (hy : y ∈ E.Ω) {v}
    (hv : v ∈ E.dirs) :
    BDisc (fun z : 𝓡 => E.S ((t, x) + z • v) - E.S ((t, y) + z • v))
      ‖E.S (t, x) - E.S (t, y)‖ :=
  Asymptotic.pair_bdisc e.region e.move.reg e.jet ht hx hy (e.pair ht hx hy) hv

theorem pair_speed (ht : t ∈ E.U) (hx : x ∈ E.Ω) (hy : y ∈ E.Ω) {v}
    (hv : E.speed v < 1) :
    ‖(E.S ((t, x) + v) - E.S ((t, y) + v)) - (E.S (t, x) - E.S (t, y))‖ ≤
      E.speed v * ‖E.S (t, x) - E.S (t, y)‖ := by
  obtain ⟨z, u, hu, rfl, hz⟩ := e.normalize v
  simpa only [zero_smul, add_zero, sub_zero, hz] using
    (e.pair_disc ht hx hy hu).norm_sub_le (hz.trans_lt hv) (y := 0) (by simp)

theorem pair_norm {s z} (ht : t ∈ E.U) (hx : x ∈ E.Ω) (hy : y ∈ E.Ω)
    (hs : ‖s‖ < exp (-E.bt)) (hz : ‖E.dx * z‖ < 1) :
    ‖E.S (t + s, x + z) - E.S (t + s, y + z)‖ = ‖E.S (t, x) - E.S (t, y)‖ := by
  have speed := (E.speed_lt_one (s, z)).mpr ⟨hs, hz⟩
  simpa only [Prod.mk_add_mk] using um_eq_rel speed (e.pair_speed ht hx hy speed)

open Filter Topology

theorem frame_speed {p v : ST} (hp : p ∈ E.dom) (hv : E.speed v < 1) (d : AsymptoticVector3) :
    ‖(MovingDomain.frame E.S (p + v) - MovingDomain.frame E.S p) *ᵥ d‖ ≤
      E.speed v * ‖MovingDomain.frame E.S p *ᵥ d‖ := by
  have sl {q} (hq : q ∈ E.dom) :
      Tendsto (fun z : 𝓡 => z⁻¹ • (E.S (q + z • ((0, d) : ST)) - E.S q))
        (𝓝[≠] 0) (𝓝 (MovingDomain.frame E.S q *ᵥ d)) := by
    have r := e.move.reg.regAt (e.region.isOpen.mem_nhds hq)
    rw [MovingDomain.frame_mulVec r, dirDerivWithin_univ]
    exact (r.diff.hasFDerivAt.hasLineDerivAt _).tendsto_slope_zero
  rw [Matrix.sub_mulVec]
  apply le_of_tendsto_of_tendsto ((sl (e.stable hp hv)).sub (sl hp)).norm
    ((sl hp).norm.const_mul _)
  have h : Tendsto (fun z : 𝓡 => p.2 + z • d) (𝓝[≠] 0) (𝓝 p.2) := by
    have h0 : ContinuousWithinAt (fun z : 𝓡 => p.2 + z • d) {0}ᶜ 0 := by fun_prop
    simpa [ContinuousWithinAt] using h0
  filter_upwards [h (e.open_Ω.isOpen.mem_nhds hp.2)] with z hz
  rw [← smul_sub, norm_smul, norm_smul, add_right_comm p v, mul_left_comm (E.speed v),
    show p + z • ((0, d) : ST) = (p.1, p.2 + z • d) from Prod.ext (by simp) rfl]
  exact mul_le_mul_of_nonneg_left (e.pair_speed hp.1 hz hp.2 hv) (norm_nonneg _)

open Matrix in
theorem relative {p v : ST} (hp : p ∈ E.dom) (hv : E.speed v < 1) :
    ‖(MovingDomain.frame E.S (p + v) - MovingDomain.frame E.S p) *
      (MovingDomain.frame E.S p)⁻¹‖ ≤ E.speed v := by
  apply (Matrix.norm_le_iff (E.speed_nn _)).mpr
  intro i j
  have h := e.frame_speed hp hv ((MovingDomain.frame E.S p)⁻¹ *ᵥ Pi.single j 1)
  rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (e.move.det p hp)),
    one_mulVec, mulVec_single, MulOpposite.op_one, one_smul, Pi.norm_single, norm_one, mul_one] at h
  exact le_trans (norm_le_pi_norm (((MovingDomain.frame E.S (p + v) - MovingDomain.frame E.S p) *
    (MovingDomain.frame E.S p)⁻¹).col j) i) h

end

/-! ## Field prices -/

omit e in
private theorem small {p v : ST} (h : v ∈ E.L.sheet.dir p) :
    E.speed v < 1 := by
  rw [E.speed_lt_one]
  rcases h with ⟨b, a⟩ | ⟨b, a⟩
  · exact ⟨a, by rw [b]; simp⟩
  · exact ⟨by rw [b, norm_zero]; exact exp_pos _, a⟩

theorem star : MovingDomain.TimeStar E.dom E.start := TimeStar.prod e.ord e.start _

section fields

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
    {f : ST → X} {A B : ℝ}

theorem of_jet (ha : 0 ≤ A) (reg : RegularOn f E.dom) (j : E.Jet f A) :
    MovingDomain.LineExtensionBound E.L f A := by
  refine e.ledger.sheet.of_cjet (Q := E.dirs) ?_ ha reg j
  intro _ _ v hv
  obtain ⟨c, b, lt⟩ := MovingDomain.exists_dilator (small hv)
  refine ⟨c, b, ?_⟩
  rw [E.mem_dirs, E.speed_smul]
  exact lt.le

theorem of_discs (ha : 0 ≤ A) (ni : NearlyInternalOn f E.dom) (d : DiscMap 𝓡 E.dom E.dirs f A) :
    MovingDomain.LineExtensionBound E.L f A :=
  e.of_jet ha (d.regOn e.region ni) (fun _ => d.cjet e.region ni)

theorem jet_of (h : MovingDomain.LineExtensionBound E.L f A) : E.Jet f A :=
  fun _ hp => h.cjet_ledger e.ledger hp

theorem discs (h : MovingDomain.LineExtensionBound E.L f A) : DiscMap 𝓡 E.dom E.dirs f A :=
  .of_cjet e.region (h.reg e.ledger.sheet) (e.jet_of h)

theorem reprice (h : MovingDomain.HasLineExtensionBound E.L f)
    (hb : 0 ≤ B) (b : ∀ p ∈ E.dom, ‖f p‖ ≤ B) :
    MovingDomain.LineExtensionBound E.L f B :=
  e.of_discs hb h.loan.ni ((e.discs h.loan).rebind e.region b)

/-- Substitution in disc families. -/
theorem disc_substitute {g : 𝓡 → ST → X}
    (file : ∀ z, ‖z‖ < 1 → MovingDomain.HasLineExtensionBound E.L (g z))
    (disc : ∀ p ∈ E.dom, Disc (fun z => g z p))
    {q : 𝓡 → ST} (hq : Disc q)
    {p} (hp : p ∈ E.dom) (small : ∀ z, ‖z‖ < 1 → E.speed (q z - p) < 1) :
    Disc (fun z => g z (q z)) := by
  have reg z hz := (file z hz).loan.reg e.ledger.sheet
  refine Disc.substitute_cap e.region.isOpen hp
    (fun _ hv _ h => e.region.add_smul hp hv h) reg disc
    (fun z hz => ⟨_, e.jet_of (file z hz).loan⟩) hq ?_
  intro z hz
  obtain ⟨t, v, hv, ht, b⟩ := e.normalize (q z - p)
  exact ⟨t, v, b.trans_lt (small z hz), hv, ht⟩

theorem prim [EpochAPI] (h : MovingDomain.LineExtensionBound E.L f A) :
    MovingDomain.LineExtensionBound E.L.sheet
      (fun p => intervalIntegral E.start p.1 (fun t => f (t, p.2))) A := by
  refine e.reprice (e.epoch.prim_start h.filed (by simp)).1 h.nonneg fun p hp =>
    (norm_intervalIntegral_le ((h.ni.holdRight hp.2).mono (e.ord.uIcc_subset e.start hp.1))
      (fun _ ht => h.bound (e.star hp _ ht))).trans
      (mul_le_of_le_one_left h.nonneg (e.span p.1 hp.1))

theorem lip (h : MovingDomain.LineExtensionBound E.L f A)
    {p q} (hp : p ∈ E.dom) (s : E.speed (q - p) < 1) :
    ‖f q - f p‖ ≤ E.speed (q - p) * A := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  have : CompleteSpace X := ModelVectorSpace.complete
  obtain ⟨z, v, hv, hq, b⟩ := e.normalize (q - p)
  simpa only [zero_smul, add_zero, sub_zero, b, ← hq, add_sub_cancel] using
    (e.discs h hp hv).norm_sub_le (b.trans_lt s) (y := 0) (by simp)

end fields

theorem lineExtensionBound_S : MovingDomain.LineExtensionBound E.L E.S 1 :=
  e.of_jet zero_le_one e.move.reg e.jet

end OK
end Estate

end LayerMatching

/-! ## Rebinding and pricing with angle variables -/

namespace NonlinearStack.World

open scoped Topology

variable {I : Type} [Fintype I] {w : World I}

theorem OK.region (e : w.OK) : DiscRegion 𝓡 w.S w.dirs where
  nhds := by
    let X := SymbolAlgebra.Pt I
    have a : Continuous ((fun p : X => p.1)) := continuous_fst
    have b : Continuous ((fun p : X => w.cap p.2)) :=
      (continuous_const.mul continuous_snd.fst).prodMk (continuous_const.mul continuous_snd.snd)
    have s := a.norm.continuousAt (x := 0)
    have t := b.norm.continuousAt (x := 0)
    exact Filter.inter_mem
      (s (Iic_mem_nhds (by simp [Real.exp_pos])))
      (t (Iic_mem_nhds (by simp [cap])))
  add_smul {p v} hp hv {t} ht := by
    refine ⟨e.u_add hp.1 ?_, e.w_add hp.2.1 ?_, trivial⟩
    · change ‖t • v.1‖ < _
      rw [norm_smul]
      trop [ht, hv.1]
    · change ‖w.dx * (t • v.2.1)‖ < _
      rw [mul_smul_comm, norm_smul]
      have a : ‖w.dx * v.2.1‖ ≤ 1 := le_trans (norm_fst_le (w.cap v.2)) hv.2
      trop [ht, a]

variable [DecidableEq I]

namespace Nice

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {f : SymbolAlgebra.Pt I → X}

variable [ModelVectorSpace X X₀]

theorem rebind (e : w.OK) (hf : w.Nice f) {B : ℝ} (h : ∀ p ∈ w.S, ‖f p‖ ≤ B)
    {p} (hp : p ∈ w.S) : JetBound w.dirs f p B :=
  let ⟨_, j⟩ := hf.jet
  ((DiscMap.of_cjet e.region hf.reg j).rebind e.region h).cjet e.region hf.reg.ni hp

end Nice
end NonlinearStack.World

namespace LayerMatching

open MovingDomain PressureFeedback NonlinearStack
open scoped Matrix Matrix.Norms.Elementwise

variable {I : Type} [Fintype I] {J : ℕ}
variable {b : Banner I J} {E : Estate}

theorem Pass.ok (p : Pass b E) : b.OK :=
  let ⟨_, _, w⟩ := p.warrant
  w.ok

theorem Estate.OK.stage (e : E.OK) (p : Pass b E) : (E.stage b).OK where
  bt := e.bt
  dx := e.dx
  da := p.ok.da
  start := e.start
  ord := e.ord
  span := e.span
  u_add ht a := e.stable_U ht a.le
  w_add := e.stable_Ω
  ne := p.ok.ne.mono p.sub

theorem Estate.dirs_zero (E : Estate) : 0 ∈ E.dirs := by
  rw [E.mem_dirs, E.speed_zero]
  exact zero_le_one

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Even with label placement read through angle, time rates need only through-stage pricing. -/
lemma Estate.OK.sample_time (e : E.OK) {f : SymbolAlgebra.Pt I → X} {Y A}
    (β) (eq : EqOn (sample b.theta β f) Y E.dom) {q} (hq : q ∈ E.dom)
    (j : ∀ p ∈ (E.stage b).S, JetBound (E.stage b).dirs f p A) :
    JetBound {v | ‖v‖ ≤ Real.exp (-E.bt)} (fun t => Y (t, q.2)) q.1 A := by
  have zero : ‖(E.stage b).cap 0‖ ≤ 1 := by simp [World.cap]
  refine ((j (q.1, q.2, b.theta q.2 + β) ⟨hq.1, hq.2, mem_univ _⟩).left
    (fun _ hv => ⟨hv, zero⟩)).congr ?_
  filter_upwards [e.open_U.isOpen.mem_nhds hq.1] with t ht
  exact (eq (show (t, q.2) ∈ E.dom from ⟨ht, hq.2⟩)).symm

end

variable [DecidableEq I]

open ContinuousLinearMap in
theorem Estate.Jet.nice_aside {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {f : 𝓡 × AsymptoticVector3 → X} {A : ℝ}
    (j : E.Jet f A) (reg : RegularOn f E.dom) : (E.stage b).Nice (aside f) := by
  let L : SymbolAlgebra.Pt I →L[𝓡] 𝓡 × AsymptoticVector3 := (fst ..).prod ((fst ..).comp (snd ..))
  have d : MapsTo L (E.stage b).S E.dom := fun _ h => ⟨h.1, h.2.1⟩
  exact {
    reg := reg.comp (RegularOn.id.clm L) d
    loops := fun k p _ => by simp [aside, SymbolAlgebra.ea]
    jet := ⟨A, fun p hp => (j _ (d hp)).comp_linear L
      (fun v h => ⟨h.1, (norm_fst_le ((E.stage b).cap v.2)).trans h.2⟩)⟩
  }

omit [Fintype I] [DecidableEq I] in
theorem from_sample {P : SymbolAlgebra.Pt I → Prop}
    (h : ∀ β : I → 𝓡, ∀ p ∈ E.dom, P (p.1, p.2, b.theta p.2 + β)) :
    ∀ p ∈ (E.stage b).S, P p := by
  rintro ⟨t, x, θ⟩ hp
  have a : P (t, x, b.theta x + (θ - b.theta x)) := h _ (t, x) ⟨hp.1, hp.2.1⟩
  rwa [add_sub_cancel] at a

namespace Earned
variable {j : Node J} {c : Cast I J} {r : Player I} (h : Earned E b j c r)
include h

theorem y_size : ∀ p ∈ (E.stage b).S, ‖r.Y p‖ ≤ 1 :=
  from_sample fun β => (h.pose β).close.size

theorem y_close : ∀ p ∈ (E.stage b).S, ‖r.Y p - aside E.S p‖ ≤ E.fee / E.d ^ 2 :=
  from_sample fun β => (h.pose β).close.y

theorem f_close :
    ∀ p ∈ (E.stage b).S, ‖r.F p - aside (E.bar E.S) p‖ ≤ E.fee / E.d := by
  apply from_sample
  intro β p hp
  change ‖sample b.theta β r.F p - _‖ ≤ _
  rw [h.frame β hp]
  exact (h.pose β).close.frame p hp

variable (e : E.OK) (v : Pass b E)
include e

theorem f_size {p} (hp : p ∈ (E.stage b).S) : ‖r.F p‖ ≤ Real.exp E.g := by
  apply um_pass (y := aside (E.bar E.S) p)
  · exact (h.f_close p hp).trans (by trop [e.d, e.cheap, lin% e.g])
  · exact e.bar _ ⟨hp.1, hp.2.1⟩

include v

theorem y_jet {p} (hp : p ∈ (E.stage b).S) :
    JetBound (E.stage b).dirs r.Y p 1 :=
  h.playedY.toNice.rebind (e.stage v) h.y_size hp

theorem y_close_jet {p} (hp : p ∈ (E.stage b).S) :
    JetBound (E.stage b).dirs (r.Y - aside E.S) p (E.fee / E.d ^ 2) :=
  let a : E.Jet E.S 1 := e.jet
  (h.playedY.toNice.sub (a.nice_aside e.move.reg)).rebind (e.stage v) h.y_close hp

theorem f_jet {p} (hp : p ∈ (E.stage b).S) :
    JetBound (E.stage b).dirs r.F p (Real.exp E.g) :=
  h.playedF.toNice.rebind (e.stage v) (fun _ => h.f_size e) hp

end Earned

end LayerMatching
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
