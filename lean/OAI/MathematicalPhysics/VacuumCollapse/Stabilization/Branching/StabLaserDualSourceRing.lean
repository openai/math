module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Theater.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.MoldStencil
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.SourceMarch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamMajor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeSector
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Patch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBCarrier
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.Grow SmoothBranching.Ultra.UPar

/-!
# Ringing out the prices

For Hm3 (cf. V.M6), we show how a logarithmic number of exact
forward periods uses lifetime testing at small radii. An initial
state avoiding the region with a moving dip at scale d has no value:
the evolution moves the effective support away and the price at
the end does not see it. Small scales cost polynomially many steps
and we sum negligible errors.

Here we need that evolution for so many periods is not too expensive.
We upgrade a low energy estimate for a phase model via a cold
bootstrap.

Finally a telescope on the angular rings themselves: controlling
prices on states avoiding one ring allows us to excise everything
above a lower sector (`excise`).

## Setup: Tracking seam earnings

There are two gauge conventions in the obstruction argument. We may
use any torus extension representing a wave phase on the chamber, or
require a particular canonical extension; slicing operations output
canonical extensions. Here we lift the fees, which care only about
canonical states, to prices on arbitrary representatives. We also
normalize in the case of a non-negligible price.

Also: spending estimates for a seam run with the cold recurrence and
an energy bound on the cap, for the ring argument in [V] M6 as used
in Hm3. Some tools for paying for the wave in Fourier norms.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
namespace Stab.Laser.Dual.Source
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Branching.EAlg SmoothBranching.EAlg _root_.Set Branching.Ground SmoothBranching.Ground Branching.Wedge SmoothBranching.Wedge
open scoped SmoothBranching.FastInstances

def raw (θ : Turf) (j : ℝ) : Gauge (State θ) :=
  (Ground.Phase.gauge j).prod Gauge.ofNorm

variable {θ : Turf} {j k : ℝ}

def can : Module.End ℝ (State θ) :=
  Ha.shopI.cutPair.prodMap LinearMap.id

lemma slots_can (x : State θ) : (can x).slots = x.slots := rfl

lemma pair_can (x : State θ) : (can x).pair = Ha.shopI.cutPair x.pair := rfl

lemma raw_iff {x : State θ} {r} :
    raw θ j x r ↔ Ground.Phase.gauge j x.pair r ∧ ‖x.slots‖ ≤ r :=
  Iff.rfl

lemma inward [MoldStencilAPI] : Ha.shopI.st.Inward Ha.shopI.out := by
  obtain ⟨st, _, b, _⟩ := MoldStencilAPI.exists_roomy_stencil one_pos one_pos
  have h : Ha.ForBall Ha.ballStencil := Classical.epsilon_spec (show ∃ st, Ha.ForBall st from ⟨_, b⟩)
  exact h.2 0.133 ⟨by norm_num, by norm_num⟩

lemma raw_ok : (raw θ j).Valid :=
  (Ground.Phase.gauge_valid (E := Ten ℝ) (s := j)).prod
    (Gauge.ofNorm_valid (E := Cusp.Slots θ))

lemma down {x : State θ} {r} (h : raw θ j x r) (hk : k ≤ j) : raw θ k x r :=
  raw_iff.mpr ⟨Ground.Phase.gauge_of_le (raw_iff.mp h).1 hk, (raw_iff.mp h).2⟩

lemma state_iff [Cusp.Engine] [Tracks] [LawAPI] {x : State θ} {r} :
    stGauge θ j x r ↔ can x = x ∧ raw θ j x r := by
  rw [LawAPI.st_iff, raw_iff]
  constructor
  · rintro ⟨⟨⟨a, b⟩, g⟩, s⟩
    exact ⟨State.ext (Prod.ext a.1 b.1) rfl, g, s⟩
  · rintro ⟨e, g, s⟩
    exact ⟨⟨⟨⟨congrArg Prod.fst (congrArg State.pair e), fun _ => False.elim⟩,
      ⟨congrArg Prod.snd (congrArg State.pair e), fun _ => False.elim⟩⟩, g⟩, s⟩

section
variable [MoldStencilAPI] [ParaPhysAPI]

omit [MoldStencilAPI] [ParaPhysAPI] in
private lemma two (hj : 6 ≤ j) :
    (↑(3:ℕ):ℝ) + 2 ≤ j ∧ (↑(3:ℕ):ℝ) + 2 ≤ j - 1 := by
  constructor <;> norm_num <;> linarith

lemma agree {x : State θ} (hj : 6 ≤ j) (hx : (raw θ j).mem x) {q} (hq : q ∈ Ha.shopI.out) :
    (can x).pair.1 q = x.pair.1 q ∧ (can x).pair.2 q = x.pair.2 q :=
  let ⟨_, h⟩ := hx
  let p := (raw_iff.mp h).1
  ⟨inward.eqOn_extendPhys (two hj).1 ⟨_, p.1⟩ hq, inward.eqOn_extendPhys (two hj).2 ⟨_, p.2⟩ hq⟩

lemma idemp {x : State θ} (hj : 6 ≤ j) (hx : (raw θ j).mem x) :
    can (can x) = can x :=
  let ⟨_, h⟩ := hx
  let p := (raw_iff.mp h).1
  State.ext (Prod.ext (inward.extendPhys_extendPhys (two hj).1 ⟨_, p.1⟩)
    (inward.extendPhys_extendPhys (two hj).2 ⟨_, p.2⟩)) rfl

lemma can_cost [Cusp.Engine] [Tracks] [LawAPI] (hj : 6 ≤ j) :
    ((raw θ j).op (stGauge θ j)).mem ⇑can := by
  obtain ⟨A, _, a⟩ := Ha.shopI.st.bd_extendPhys (E := Ten ℝ) (two hj).1
  obtain ⟨B, _, b⟩ := Ha.shopI.st.bd_extendPhys (E := Ten ℝ) (two hj).2
  let C := max (max A B) 1
  have c : 1 ≤ C := le_max_right ..
  refine ⟨C, zero_le_one.trans c, ?_⟩
  intro x r h
  have hr := raw_ok.nonneg h
  obtain ⟨p, s⟩ := raw_iff.mp h
  have o := inward.torOpen.1
  refine state_iff.mpr ⟨idemp hj ⟨_, h⟩, raw_iff.mpr ⟨⟨?_, ?_⟩,
    s.trans (le_mul_of_one_le_left hr c)⟩⟩
  · exact (a o p.1).mono (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) hr)
  · exact (b o p.2).mono (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) hr)

end

lemma raw_v : EvValid (raw θ j) := raw_ok.evValid

lemma st_v [Tracks] [StateAPI] : EvValid (stGauge θ j) := st_valid.evValid

section
variable {R : Hy ℝ → Hy ℝ → Prop} {x : Hy (State θ)} {r : Hy ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound.raw_down (hx : GBound R (raw θ j) x r)
    (hk : k ≤ j) : GBound R (raw θ k) x r :=
  hx.map (.of_forall fun _ h => down h hk)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound.raw_pair (hx : GBound R (raw θ j) x r) :
    GBound R (Ground.Phase.gauge j) x.pair r :=
  hx.map (.of_forall fun _ h => (raw_iff.mp h).1)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound.raw_slots {b : Budget} [GRel R b]
    (hx : GBound R (raw θ j) x r) : R ‖x.slots‖ r :=
  gbound_ofNorm_iff.mp (hx.map (.of_forall fun _ h => (raw_iff.mp h).2))

lemma raw_intro {b : Budget} [GRel R b]
    (h : GBound R (Ground.Phase.gauge j) x.pair r) (hs : R ‖x.slots‖ r) :
    GBound R (raw θ j) x r :=
  (Ground.Phase.gauge_valid.evValid.prod_iff Gauge.ofNorm_valid.evValid
    (z := (x.pair, x.slots))).mpr ⟨h, gbound_ofNorm_iff.mpr hs⟩

variable [Tracks]

lemma state_down [StateAPI]
    (hx : GBound R (stGauge θ j) x r) (hk : k ≤ j) : GBound R (stGauge θ k) x r :=
  hx.map (.of_forall fun _ h => StateAPI.st_down h hk)

variable [Cusp.Engine] [LawAPI]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound.st_raw (hx : GBound R (stGauge θ j) x r) :
    GBound R (raw θ j) x r :=
  hx.map (.of_forall fun _ h => (state_iff.mp h).2)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound.fixed_can (hx : GBound R (stGauge θ j) x r) :
    Ev (can x = x) :=
  let ⟨_, h, _⟩ := hx; h.mono fun h => (state_iff.mp h).1

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound.can_st [MoldStencilAPI] [ParaPhysAPI]
    {b : Budget} [GRel R b] (hx : GBound R (raw θ j) x r) (hj : 6 ≤ j) :
    GBound R (stGauge θ j) (can x) r := by
  obtain ⟨C, h⟩ := can_cost (θ := θ) hj
  have g : ⇑can ≲g[b, (raw θ j).op (stGauge θ j)] 1 :=
    ⟨C, .of_forall h, .const _⟩
  simpa only [one_mul] using g.apply_right hx

end

/-! ## Normalizing a nontrivial price -/

open Topology

variable {e : Cal.Env} {N : Theater e} {x y : Hy (State e.θ)}

abbrev J (e : Cal.Env) (n : ℕ) : ℝ := ((e.θ.S + n : ℕ) : ℝ)

abbrev purse (e : Cal.Env) (n := 3000) := raw e.θ (J e n)

abbrev Rich (N : Theater e) (x : Hy (State e.θ)) (n := 1500) : Prop := x ≲g[N.poly, purse e n] 1

lemma till_eq : till e.θ = J e 1500 := by simp [J, till]

lemma six (e : Cal.Env) : 6 ≤ J e 1500 := by unfold J; exact_mod_cast show 6 ≤ _ from by omega

lemma Rich.cut {n m : ℕ} (hx : Rich N x n) (hm : m ≤ n) : Rich N x m :=
  hx.raw_down (Nat.cast_le.mpr (Nat.add_le_add_left hm _))

def lift (p : ℝ → Hy (Fee e.θ)) (t : ℝ) : Hy (Fee e.θ) := (p t).comp can

abbrev book (e : Cal.Env) (n := 3000) : Gauge (State e.θ → ℂ) :=
  (purse e n).op Gauge.ofNorm

lemma book_ok (n : ℕ) : (book e n).Valid := raw_ok.op Gauge.ofNorm_valid

section

variable [Tracks] {p : ℝ → Hy (Fee e.θ)}

structure Ledger (N : Theater e) where
  fee : ℝ → Hy (Fee e.θ)
  earns : Earnings N fee
  tight : Ev (book e 3000 ⇑(lift fee 0) 1)
  unit : Ev ((book e).norm ⇑(lift fee 0) = 1)

private lemma scale_earn (h : Earnings N p) {a : Hy ℝ} (ha : a ≲[N.poly] 1) :
    Earnings N (fun t => a • p t) where
  tame := by
    intro _ ht _ hx
    simp only [LinearMap.smul_apply]
    vgrow [ha, h.tame ht hx]
  twist hx := by
    simp only [LinearMap.smul_apply, mul_smul_comm, ← smul_sub]
    vgrow [ha, h.twist hx]
  free := by
    intro _ _ ha' hab hb _ hs hd hi
    simp only [LinearMap.smul_apply, ← smul_sub]
    vgrow [ha, h.free ha' hab hb hs hd hi]
  source := by
    intro _ ht _ hx _ hu hx'
    simp only [LinearMap.smul_apply]
    vgrow [ha, h.source ht hx hu hx']

section
variable [Cusp.Engine] [LawAPI] [ParaPhysAPI] [MoldStencilAPI]

lemma Rich.can_high (hx : Rich N x) : N.High (can x) := by
  rw [till_eq]
  exact hx.can_st (six _)

lemma lift_bound (h : Earnings N p) {t} (ht : t ∈ N.interval) {n} (hn : 1500 ≤ n) :
    ⇑(lift p t) ≲g[N.poly, book e n] 1 :=
  raw_v.op_of_unit Gauge.ofNorm_valid.evValid
    (.of_forall fun _ _ _ => map_smul _ _ _) fun _ hx =>
      gbound_ofNorm_iff.mpr (h.tame ht (Rich.can_high (Rich.cut (.of_ball hx) hn)))

lemma have_ledger (h : Earnings N p) (hP : 0 ≤ N.P)
    (hx : N.High x (e.θ.S + 5000)) (hbad : ¬ ‖p 0 x‖ ≺[N.poly] 1) :
    Nonempty (Ledger N) := by
  let f : Hy (State e.θ → ℂ) := ⇑(lift p 0)
  let m : Hy ℝ := (book e).norm f
  have good := book_ok (e := e) 3000
  have hf : Ev ((book e).mem f) :=
    (lift_bound h ⟨le_rfl, hP⟩ (show 1500 ≤ 3000 from by decide)).mem
  have fm : Ev (book e 3000 f m) := hf.mono good.self
  have hm : 1 ≲[N.poly] m := by
    have hx' : Rich N x 3000 := hx.st_raw.raw_down (by norm_num [J])
    have fy := gbound_ofNorm_iff.mp ((GBound.of_ball fm).apply hx')
    have eq : Ev (f x = p 0 x) := hx.fixed_can.mono fun he => congrArg _ he
    vgrow [eq, fy, hbad]
  let p' : ℝ → Hy (Fee e.θ) := fun t => m⁻¹ • p t
  have pos : Ev (0 < m) := by ugrow [hm, Ev.of_forall (p := 0 ≤ m) (good.norm_nonneg _)]
  refine ⟨⟨p', scale_earn h (by ugrow [hm]), ?_, ?_⟩⟩
  · filter_upwards [pos, fm] with i hi hf
    have := good.smul m⁻¹ hf
    rwa [abs_of_pos (inv_pos.mpr hi), inv_mul_cancel₀ hi.ne'] at this
  · filter_upwards [pos, hf] with i hi hf
    exact (good.norm_smul m⁻¹ hf).trans (by
      rw [abs_of_pos (inv_pos.mpr hi)]
      exact inv_mul_cancel₀ hi.ne')

end

end

/-! ## Prices modulo negligible error -/

def Parity (b : Budget) (z w : Hy ℂ) : Prop := ‖z - w‖ ≺[b] 1

namespace Parity

variable {b : Budget} {a c z w v : Hy ℂ}

lemma of_eq (h : Ev (z = w)) : Parity b z w := by
  have : Ev (z - w = 0) := h.mono fun h => sub_eq_zero.mpr h
  unfold Parity
  vgrow [this]

@[refl] lemma refl (z : Hy ℂ) : Parity b z z := of_eq (.of_forall rfl)
@[symm] lemma symm (h : Parity b z w) : Parity b w z := by
  simpa only [Parity, norm_sub_rev] using h

lemma trans (h : Parity b z w) (g : Parity b w v) : Parity b z v := by
  unfold Parity at *
  vgrow [h, g, Ev.of_forall (p := z - w + (w - v) = z - v) (sub_add_sub_cancel ..)]

lemma zero : Parity b z 0 ↔ (‖z‖ ≺[b] 1) := by simp only [Parity, sub_zero]

lemma base (h : Parity b z w) : Parity Budget.base z w := by
  unfold Parity at *
  ugrow [h]

lemma mul (h : Parity b z w) (ha : ‖a‖ ≲[b] 1) : Parity b (a * z) (a * w) := by
  unfold Parity at *
  simp only [← mul_sub]
  vgrow [h, ha]

end Parity

section
variable [Tracks]

lemma cap_ball [Cusp.Engine] (g : N.Stage) {t q} (hq : tx t q ∈ N.cap) : q ∈ Ha.shopI.out := by
  have := g.built.inside _ ((le_of_lt hq).trans (by norm_num))
  refine ⟨0, ?_⟩
  simpa [g.radius, show (grid 0 : V 3) = 0 from by ext; simp [grid]] using this

namespace Ledger

variable (L : Ledger N)

abbrev pay := lift L.fee

lemma diff {t : ℝ} {b : Budget}
    (h : Parity b (L.pay t (x - y)) 0) : Parity b (L.pay t x) (L.pay t y) := by
  simpa only [Parity, sub_zero, map_sub] using h

lemma limited (hx : x ≲g[purse e] 1) : ‖L.pay 0 x‖ ≲ 1 := by
  have h := gbound_ofNorm_iff.mp ((GBound.of_ball L.tight).apply hx)
  ugrow [h]

lemma cent (hx : x - y ≺₀g[purse e] 1) : Parity Budget.base (L.pay 0 x) (L.pay 0 y) := by
  apply L.diff
  rw [Parity.zero]
  have h := gbound_ofNorm_iff.mp ((GBound.of_ball L.tight).apply_right hx)
  ugrow [h]

lemma stop (h : ∀ x : Hy (State e.θ), x ≲g[purse e] 1 → Parity Budget.base (L.pay 0 x) 0) :
    False := by
  have ht : ⇑(L.pay 0) ≺₀g[book e] 1 :=
    raw_v.op_of_unit Gauge.ofNorm_valid.evValid
      (.of_forall fun a _ _ => map_smul _ a _) fun _ hx =>
        gbound_ofNorm_iff.mpr (.inr (Parity.zero.mp (h _ (.of_ball hx))))
  have ht' := (book_ok _).evValid.norm ht
  exact (lt_irrefl (0 : ℝ)) (by ugrow [ht', L.unit])

variable [Cusp.Engine] [LawAPI]

lemma fee_eq (t : ℝ) (hx : N.High x) : Ev (L.pay t x = L.fee t x) :=
  hx.fixed_can.mono fun h => congrArg _ h

lemma free {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ N.P)
    {s : Hy (Song e.θ)} (hs : Ev (N.τ.FlowOn false (Icc a b) s)) (hd : Ev (s.drive = 0))
    (hi : N.High (N.τ.slice a s)) (he : N.High (N.τ.slice b s)) :
    Parity N.poly (L.pay b (N.τ.slice b s)) (L.pay a (N.τ.slice a s)) :=
  (Parity.of_eq (L.fee_eq b he)).trans
    (Parity.trans (L.earns.free ha hab hb hs hd hi) (Parity.of_eq (L.fee_eq a hi)).symm)

variable [ParaPhysAPI] [MoldStencilAPI]

lemma equal_can (t : ℝ) (hx : Rich N x) : Ev (L.pay t (can x) = L.pay t x) :=
  L.fee_eq t hx.can_high

lemma twist (hx : Rich N x) : Parity N.poly (L.pay 0 x) (N.z * L.pay N.P x) :=
  L.earns.twist hx.can_high

lemma source (g : N.Stage) {t} (ht : t ∈ N.interval) (hx : Rich N x)
    {U : Set (V 4)} (hu : U ∈ 𝓝 (N.src t)) (hb : Ev (Blank x (N.wedge ∩ U) t)) :
    Parity N.poly (L.pay t x) 0 := by
  apply Parity.zero.mpr
  refine L.earns.source ht hx.can_high hu ?_
  filter_upwards [hx.mem, hb] with i hx hb
  refine ⟨hb.1, fun q hq => ?_⟩
  obtain ⟨ea, eb⟩ := agree (six _) hx (cap_ball g hq.1.1)
  rw [ea, eb]
  exact hb.2 _ hq

lemma tiny {t} (ht : t ∈ N.interval) (hx : x - y ≺₀g[N.poly, purse e 1500] 1) :
    Parity N.poly (L.pay t x) (L.pay t y) := by
  apply L.diff
  rw [Parity.zero]
  have h := gbound_ofNorm_iff.mp ((lift_bound L.earns ht le_rfl).apply_right hx)
  ugrow [h]

end Ledger
end

/-! ## Localized budgets -/

open scoped _root_.ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Budget} {m : ℕ} {r : Hy ℝ} {f : Hy (V 3 → E)}

structure Regular (b : Budget) (m : ℕ) (r : Hy ℝ) (f : Hy (V 3 → E)) : Prop where
  per : Ev (TPer f)
  jet (q : Hy (V 3)) : JetAt b m r f q

abbrev tg (s : ℝ) : Gauge (V 3 → E) := torGauge (sob s)

lemma tv : EvValid (tg (E := E) j) := torGauge_evValid _

lemma tor_per {R} (hf : GBound R (tg j) f r) : Ev (TPer f) :=
  let ⟨_, h, _⟩ := hf; h.mono TorBall.per

lemma tor_down {R} (hf : GBound R (tg j) f r) (hk : k ≤ j) : GBound R (tg k) f r :=
  hf.map (.of_forall fun _ hb => TorBall.wmono hb (sob_mono hk))

lemma Regular.pay (h : Regular b m r f) (hj : j ≤ m) : f ≲g[b, tg j] r :=
  tor_down (GBound.tor_of_jet h.per h.jet) hj

lemma regular [FiniteDimensional ℝ E] (hf : f ≲g[b, tg j] r) (hm : m + 2 ≤ j) :
    Regular b m r f :=
  ⟨tor_per hf, hf.tor_jet (by push_cast; linarith)⟩

lemma Regular.mask (h : Regular b m r f)
    {χ : Hy (V 3 → ℝ)} (hχ : Regular b m 1 χ) :
    Regular b m r (fun q => χ q • f q) :=
  ⟨by
    filter_upwards [h.per, hχ.per] with i hf hχ
    intro k x
    simp only [hf k x, hχ k x],
   fun q => by simpa only [one_mul] using (hχ.jet q).smul (h.jet q) (.const _)⟩

lemma regular_fixed [FiniteDimensional ℝ E] {f : V 3 → E}
    (hp : TPer f) (hc : ContDiff ℝ ∞ f) :
    Regular b m 1 f :=
  regular (((torGauge_valid _).bound_const (tor_mem_smooth hp hc _)).mono b.base_le) le_rfl

abbrev pairG := Ground.Phase.gauge (E := Ten ℝ)

abbrev Pair := Ground.Phase (Ten ℝ)

lemma pv : EvValid (pairG j) := Ground.Phase.gauge_valid.evValid

variable {w : Hy Pair}

lemma pair_budget {R} [GRel R b] :
    GBound R (pairG j) w r ↔ GBound R (tg j) w.1 r ∧ GBound R (tg (j-1)) w.2 r :=
  tv.prod_iff tv (z := (w.1, w.2))

structure Clear (b : Budget) (m : ℕ) (r : Hy ℝ) (w : Hy Pair) : Prop where
  fst : Regular b m r w.1
  snd : Regular b m r w.2

lemma Clear.pay (h : Clear b m r w) (hj : j ≤ m) : w ≲g[b, pairG j] r :=
  pair_budget.mpr ⟨h.fst.pay hj, h.snd.pay ((sub_le_self _ zero_le_one).trans hj)⟩

lemma clear_pair (hw : w ≲g[b, pairG j] r) (hm : m + 3 ≤ j) : Clear b m r w :=
  ⟨regular (pair_budget.mp hw).1 (by linarith), regular (pair_budget.mp hw).2 (by linarith)⟩

def mask (χ : V 3 → ℝ) (w : Pair) : Pair :=
  (fun q => χ q • w.1 q, fun q => χ q • w.2 q)

lemma Clear.mask (h : Clear b m r w)
    {χ : Hy (V 3 → ℝ)} (hχ : Regular b m 1 χ) :
    Clear b m r (mask χ w) :=
  ⟨h.fst.mask hχ, h.snd.mask hχ⟩

lemma reduce_grid (x : V 3) : ∃ k, ‖x + grid k‖ ≤ 1/2 := by
  obtain ⟨a, ha⟩ := exists_closedBall_eq_Icc (0 : V 3)
  obtain ⟨k, hk⟩ := exists_grid_Icc a x
  exact ⟨k, mem_closedBall_zero_iff.mp (ha.symm.subset hk)⟩

lemma shield {S U : Set (V 3)} (hS : IsClosed S) (hU : IsOpen U)
    (h : S ⊆ U) (hc : ∀ q ∈ U, ‖q‖ ≤ 0.3) :
    ∃ χ : V 3 → ℝ, TPer χ ∧ ContDiff ℝ ∞ χ ∧ (∀ q, |χ q| ≤ 1) ∧
      (∀ q ∈ S, χ q = 1) ∧ (∀ q, ‖q‖ ≤ 1/2 → χ q ≠ 0 → q ∈ U) := by
  obtain ⟨u, cd, r, y, n⟩ :=
    PDE.exists_contDiff_cutoff_of_isClosed hS hU.isClosed_compl
      (disjoint_compl_right.mono_left h)
  have sub : Function.support u ⊆ U := fun _ hx =>
    by_contra fun he => hx (subset_of_mem_nhdsSet n he)
  have ball : Function.support u ⊆ Metric.closedBall 0 0.3 :=
    fun _ hx => mem_closedBall_zero_iff.mpr (hc _ (sub hx))
  have eq q (hq : ‖q‖ ≤ 1/2) := periodSum_eq_ball ball
    (x := q) (by rw [dist_zero_right]; exact hq.trans_lt (by norm_num))
  refine ⟨_, tper_periodSum u, contDiff_periodSum (.of_support_subset_isCompact
    (isCompact_closedBall ..) ball) cd, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨k, hk⟩ := reduce_grid q
    rw [← tper_periodSum u q k, eq _ hk, abs_of_nonneg (r _).1]
    exact (r _).2
  · exact fun _ hq => (eq _ ((hc _ (h hq)).trans (by norm_num))).trans (subset_of_mem_nhdsSet y hq)
  · intro q hq; rw [eq _ hq]; exact fun e => sub e

open SmoothBranching.Gauge

lemma redeem (hk : 0 < k) (hj : k < j) (high : f ≲g[b, tg j] r)
    (low : f ≺₀g[b, L2 tvol] r) : f ≺₀g[b, tg k] r := by
  have hj0 := hk.trans hj
  have hz : f ≺₀g[b, tg 0] r :=
    low.map (high.mem.mono fun ⟨_, h⟩ _ g => by
      rw [tg, sob_zero]
      exact torBall_of_integral h.per h.continuous g.lnonneg g.lintegral_sq)
  let a := k / j
  have ha : a ∈ Ioo 0 1 := ⟨div_pos hk hj0, (div_lt_one hj0).mpr hj⟩
  have eq : (1-a) * 0 + a * j = k := by
    rw [mul_zero, zero_add, div_mul_cancel₀ _ hj0.ne']
  have prod (x : ℝ) : |x|^(1-a) * |x|^a = |x| := by
    by_cases z : x = 0
    · rw [z, abs_zero, Real.zero_rpow ha.1.ne', mul_zero]
    · rw [← Real.rpow_add (abs_pos.mpr z), sub_add_cancel, Real.rpow_one]
  have g := hz.tor_interp high ha
  simp only [eq, prod] at g
  exact g.trans_base (abs_same r).1

/-! ## Spending cap energy after a fixed delay -/

/-- The low energy estimate on the cap. Here the state is at a seam,
the slot is silent, and we record a periodic majorant (of low L² cost)
on that slice. -/
structure Frugal (N : Theater e) (x : Hy (State e.θ)) : Prop where
  slots : Ev (x.slots = 0)
  cheap : ∃ w : Hy (V 3 → ℝ), Ev (TPer w) ∧ w ≲g[N.poly, L2 tvol] 1 ∧
    Ev (∀ q, tx 0 q ∈ N.cap → ‖x.pair.1 q‖ ≤ w q ∧ ‖x.pair.2 q‖ ≤ w q)

private lemma mask_l2 (S : Set (V 3)) {χ : V 3 → ℝ}
    (hχ : TPer χ) (h1 : ∀ q, |χ q| ≤ 1)
    (hs : ∀ q, ‖q‖ ≤ 1/2 → χ q ≠ 0 → q ∈ S)
    {v : Hy (V 3 → ℝ)} (vp : Ev (TPer v)) (vc : v ≲g[b, L2 tvol] 1)
    (h : Ev (TPer f)) (le : Ev (∀ q ∈ S, ‖f q‖ ≤ v q))
    (big : 1 ≺[b] r) :
    (fun q => χ q • f q) ≺₀g[b, L2 tvol] r := by
  apply (vc.trans_rel (.inr big)).lle
  filter_upwards [h, vp, le] with i h vp le q
  obtain ⟨k, hk⟩ := reduce_grid q
  rw [← hχ q k, ← h q k, ← vp q k]
  by_cases c : χ (q + grid k) = 0
  · simp [c]
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h1 _)).trans
    ((le _ (hs _ hk c)).trans (le_abs_self _))

abbrev bank [Tracks] (e : Cal.Env) (n : ℕ) := stGauge e.θ (J e n)

abbrev level (e : Cal.Env) (n : ℕ) := e.θ.Level e.θ.roof (J e n)

lemma level_of (h : e.θ.Valid) {n} (hn : n ≤ 5000) : level e n := by
  unfold level Turf.Level J
  upar at h.tower [hn]

section
variable [Tracks]

lemma bank_down [StateAPI] {R} {n n' : ℕ} (hle : n' ≤ n)
    (hx : GBound R (bank e n) x r) : GBound R (bank e n') x r :=
  state_down hx (Nat.cast_le.mpr (Nat.add_le_add_left hle _))

section
variable [Cusp.Engine] [LawAPI] [MoldAPI] [MoldStencilAPI] [ParaPhysAPI]

private lemma reclaim (g : N.Stage) (hx : x ≲g[N.poly, bank e 1900] r)
    (big : 1 ≺[N.poly] r) (hf : Frugal N x) :
    ∃ y : Hy (State e.θ), y ≺₀g[N.poly, bank e 1800] r ∧
      Ev (Life.Blank (N.rim.cap (-2)) 0 (x - y)) := by
  let S := Life.shore (N.rim.cap (-2)) 0
  let U := tx 0 ⁻¹' N.cap
  obtain ⟨_, _, fit⟩ := g.built.fit
  have cs : IsClosed S := isClosed_closure.preimage (continuous_const.tx continuous_id)
  have ou : IsOpen U := (fit.roomy_cap (by norm_num)).isOpen.preimage (continuous_const.tx continuous_id)
  have sub : S ⊆ U := fun _ h =>
    lt_of_le_of_lt ((fit.closed_cap (by norm_num) _).mp h) (by norm_num)
  have radU q (hq : q ∈ U) : ‖q‖ ≤ 0.3 := by
    have a := g.built.inside _ ((le_of_lt hq).trans (by norm_num))
    rw [sp_tx, g.radius] at a
    exact (norm_le_rad q).trans (a.le.trans (by norm_num))
  obtain ⟨χ, hχ, hcd, h1, he, hs⟩ := shield cs ou sub radU
  obtain ⟨v, vp, vc, hv⟩ := hf.cheap
  let y : Hy (State e.θ) := (mask χ x.pair, 0)
  have clear := clear_pair (m := e.θ.S + 1860) hx.st_raw.raw_pair
    (by unfold J; push_cast; linarith)
  have masked := (clear.mask (regular_fixed hχ hcd)).pay le_rfl
  obtain ⟨hi, hi'⟩ := pair_budget.mp masked
  have h6 : 6 ≤ J e 1800 := by unfold J; push_cast; linarith
  have hlt : J e 1800 < J e 1860 := Nat.cast_lt.mpr (by omega)
  have hy : y ≺₀g[N.poly, purse e 1800] r := by
    apply raw_intro
    · exact pair_budget.mpr
        ⟨redeem (by linarith) hlt hi (mask_l2 U hχ h1 hs vp vc clear.fst.per
          (hv.mono fun a _ h => (a _ h).1) big),
         redeem (by linarith) (sub_lt_sub_right hlt _) hi' (mask_l2 U hχ h1 hs vp vc clear.snd.per
          (hv.mono fun a _ h => (a _ h).2) big)⟩
    · exact .inl (.of_forall norm_zero)
  refine ⟨_, hy.can_st h6, ?_⟩
  filter_upwards [hy.mem, hf.slots] with i hy hz
  refine ⟨show x.slots - 0 = 0 by rw [sub_zero, hz], fun q hq => ?_⟩
  obtain ⟨ea, eb⟩ := agree h6 hy (cap_ball g (sub hq))
  change x.pair.1 q - (can y).pair.1 q = 0 ∧ x.pair.2 q - (can y).pair.2 q = 0
  rw [ea, eb]
  exact ⟨sub_eq_zero.mpr (by change _ = χ q • _; rw [he _ hq, one_smul]),
    sub_eq_zero.mpr (by change _ = χ q • _; rw [he _ hq, one_smul])⟩

end
end

variable {n k' : Hy ℕ}

private lemma path {F : Type} [AddCommGroup F] [Module ℝ F]
    {p : Hy (Gauge F)} (hp : EvValid p) (f : Hy (ℕ → F))
    (hn : Nat.cast n ≲[b] 1)
    (step : ∀ i : Hy ℕ, Ev (i < n) → f (i+1) - f i ≺₀g[b, p] r) :
    f n - f 0 ≺₀g[b, p] r := by
  obtain ⟨a, ha, _, h⟩ := hp.uniform_const (fun i => i < n) (fun i => f (i+1) - f i) r step
  refine ⟨n * a, ?_, by ugrow [ha, hn]⟩
  filter_upwards [hp, h] with i hp h
  suffices ∀ m ≤ n, p (f m - f 0) (m * a) from this n le_rfl
  intro m hm
  induction m with
  | zero => rw [sub_self, Nat.cast_zero, zero_mul]; exact hp.zero
  | succ m ih =>
    have := hp.add (h _ hm) (ih (le_of_lt hm))
    rwa [sub_add_sub_cancel, add_comm a, ← add_one_mul, ← Nat.cast_succ] at this

lemma chain (f : Hy (ℕ → ℂ)) (hn : Nat.cast n ≲[b] 1)
    (step : ∀ i : Hy ℕ, Ev (i < n) → Parity b (f (i+1)) (f i)) :
    Parity b (f n) (f 0) := by
  have h := gbound_ofNorm_iff.mp (path ofNorm_valid.evValid f (r := 1) hn
    (fun i hi => gbound_ofNorm_iff.mpr (.inr (step i hi))))
  unfold Parity
  ugrow [h]

/-! ## Cold bootstrap

Suppose a string of seam states obeys the exact recursion. It is
polynomially bounded in high norm at the start; on the cap there is
a polynomial energy bound at every seam. Then there is a polynomial
bound in (only slightly lower) high norm at *all* seams.

Indeed, if the maximum high norm `r` were too large, the cap
energy would be negligible compared with it. After a fixed delay,
lifetime permits cutting to the cap; interpolation then makes
everything negligible compared with `r` at a lower level.
Thus modulo negligible errors we just propagate by the cold part
of the evolution. But that has a power bound.
-/

variable [Tracks]
variable {w : Hy (ℕ → State e.θ)}

structure Run (N : Theater e) (n : Hy ℕ) (w : Hy (ℕ → State e.θ)) : Prop where
  len : Nat.cast n ≲[N.poly] 1
  step : Ev (∀ j < n, w (j+1) = N.τ.A (w j))
  init : N.High (w 0) (J e 2000)
  cap (j : Hy ℕ) (hj : Ev (j ≤ n)) : Frugal N (w j)

namespace Run

variable (run : Run N n w)
include run

lemma iter : Ev (∀ j m : ℕ, j + m ≤ n → w (j+m) = (N.τ.A ^ m) (w j)) := by
  filter_upwards [run.step] with i h j m le
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, h (j+m) le, ih (by omega), pow_succ', Module.End.mul_apply]

lemma count (hk : Ev (k' ≤ n)) : Nat.cast k' ≲[N.poly] 1 := by
  have e : Ev (0 ≤ (k' : ℝ) ∧ (k' : ℝ) ≤ n) :=
    hk.mono fun h => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr h⟩
  ugrow [e, run.len]

variable [Cusp.Engine] [StateAPI] (g : N.Stage)
include g

private lemma peak : ∃ i : Hy ℕ, Ev (i ≤ n) ∧
    Ev (∀ j ≤ n, bank e 1900 (w j) ((bank e 1900).norm (w i))) := by
  suffices Ev (∃ i ≤ n, ∀ j ≤ n, bank e 1900 (w j) ((bank e 1900).norm (w i))) by
    obtain ⟨i, h⟩ := ev_exists.mp this
    exact ⟨i, ev_and.mp h⟩
  obtain ⟨_, h, _⟩ := g.priced.A_bound (level_of (n := 1900) g.valid (by decide))
  filter_upwards [h, (bank_down (show 1900 ≤ 2000 by decide) run.init).mem, run.step] with i op init step
  have mem j (hj : j ≤ n) : (bank e 1900).mem (w j) := by
    induction j with
    | zero => exact init
    | succ j ih =>
      obtain ⟨_, b⟩ := ih (le_of_lt hj)
      rw [step _ hj]
      exact ⟨_, op.2 b⟩
  obtain ⟨j, hj, max⟩ := Finset.exists_max_image (Finset.range (n+1))
    (fun j => (bank e 1900).norm (w j)) (by simp)
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hj max
  exact ⟨j, hj, fun k hk => st_valid.ball_iff.mpr ⟨mem k hk, max k hk⟩⟩
omit run in
private lemma wait (hx : x ≺₀g[N.poly, bank e 1800] r) (m : ℕ) :
    (N.τ.A ^ m) x ≺₀g[N.poly, bank e 1800] r := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    simpa only [pow_succ', Module.End.mul_apply, one_mul]
      using (g.priced.A_bound (level_of g.valid (by decide))).apply_right ih

section
variable [MoldAPI] [Life.LifeAPI] [LawAPI] [ParaPhysAPI] [MoldStencilAPI]

private lemma slow (big : 1 ≺[N.poly] r)
    (hi : ∀ i : Hy ℕ, Ev (i ≤ n) → w i ≲g[N.poly, bank e 1900] r)
    (hk : Ev (k' ≤ n)) :
    w k' ≺₀g[N.poly, bank e 1800] r := by
  obtain ⟨m, _, wipe⟩ := g.wipe_cap (show |-2| ≤ (2:ℝ) by norm_num)
  by_cases ge : Ev (m ≤ k')
  · let i : Hy ℕ := k' - m
    have le : Ev (i ≤ n) := hk.mono fun h => le_trans (Nat.sub_le ..) h
    obtain ⟨y, hy, hb⟩ := reclaim g (hi i le) big (run.cap i le)
    apply (wait g hy m).congr
    have h := st_v.sub (bank_down (by decide) (hi i le)) hy.bound
    have hm := (state_down h (level_of g.valid (by decide)).1).mem
    filter_upwards [hm, wipe, hb, run.iter, hk, ge] with a hm wipe hb hi hk ge
    have eq : i + m = k' := Nat.sub_add_cancel ge
    have e := wipe _ hm hb
    rw [map_sub, ← hi i m (eq.trans_le hk), eq, sub_eq_zero] at e
    exact e.symm
  · have le : Ev (k' ≤ m) := (ev_not.mpr ge).mono fun h => (lt_of_not_ge h).le
    obtain ⟨j, eq⟩ := std_zero_iff.mp (Std.of_le (.const m) le)
    have init := (bank_down (show 1800 ≤ 2000 by decide) run.init).trans_rel
      (show 1 ≺₀[N.poly] r from .inr big)
    apply (wait g init j).congr
    filter_upwards [eq, hk, run.iter] with i eq hk hi
    rw [← eq]
    simpa using (hi 0 k' (by rwa [zero_add])).symm

end

private lemma fast (big : 1 ≺[N.poly] r)
    (low : ∀ i : Hy ℕ, Ev (i ≤ n) → w i ≺₀g[N.poly, bank e 1800] r)
    (hk : Ev (k' ≤ n)) :
    w k' ≺₀g[N.poly, bank e 1900] r := by
  obtain ⟨H, M, hM, ice⟩ := g.priced.ice
  have sm : ⇑(N.τ.A - H) ≲g[N.poly, (bank e 1800).op (bank e 2000)] 1 :=
    ⟨M, ice.mono (fun h => ⟨h.smooth.1, fun _ _ hx =>
      st_down (h.smooth.2 (st_down hx (level_of g.valid (by decide)).1))
        (level_of g.valid (by decide)).2⟩), hM⟩
  have cool (i : Hy ℕ) :
      ⇑(H ^ i) ≲g[N.poly, (bank e 2000).op (bank e 1900)] 1 := by
    refine ⟨M, ?_, hM⟩
    filter_upwards [ice, g.ready] with a h v
    refine (st_valid.op st_valid).mono (h.decay_relax (e.θ.S + 2000) (by
      unfold J; upar at g.valid.tower) i) (mul_le_of_le_one_right h.smooth.1 ?_)
    have neg : e.θ.frost ≤ 0 := by linarith only [v.warmup, v.gamma]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg neg v.pos.le))
  let f : Hy (ℕ → State e.θ) := fun i => (H ^ (k'-i)) (w i)
  have init : f 0 ≺₀g[N.poly, bank e 1900] r := by
    simpa only [one_mul] using (cool (k' - 0)).apply_right
      (run.init.trans_rel (show 1 ≺₀[N.poly] r from .inr big))
  have diff : f k' - f 0 ≺₀g[N.poly, bank e 1900] r := by
    apply path st_v f (run.count hk)
    intro i hi
    have le : Ev (i < n) := (hi.and hk).mono fun h => h.1.trans_le h.2
    have h := (cool (k' - (i+1))).apply_right (sm.apply_right (low i (le.mono fun h => h.le)))
    simp only [one_mul] at h
    apply h.congr
    filter_upwards [hi, le, run.step] with a hi le step
    dsimp only [f]
    rw [step _ le, LinearMap.sub_apply, map_sub,
      show k' - i = (k' - (i+1)) + 1 by omega, pow_succ, Module.End.mul_apply]
  simpa only [f, sub_add_cancel, Nat.sub_self, pow_zero, Module.End.one_apply] using st_v.add diff init

theorem bound [MoldAPI] [Life.LifeAPI] [LawAPI] [ParaPhysAPI] [MoldStencilAPI]
    (hk : Ev (k' ≤ n)) : N.High (w k') (J e 1900) := by
  obtain ⟨i, le, max⟩ := run.peak g
  let r : Hy ℝ := (bank e 1900).norm (w i)
  have hi (j : Hy ℕ) (hj : Ev (j ≤ n)) : w j ≲g[N.poly, bank e 1900] r :=
    .of_ball ((max.and hj).mono fun h => h.1 _ h.2)
  apply (hi k' hk).trans
  by_contra big
  have low := run.fast g big (fun _ => run.slow g big hi) le
  have h : r ≺₀[N.poly] r := st_v.norm low
  exact big (by ugrow [h])

end Run

end Stab.Laser.Dual.Source

end
end

/-! ## The Ring Argument -/

noncomputable section

namespace Stab.Laser.Dual.Source
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual
open _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff

open SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Branching.Wedge SmoothBranching.Wedge Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {e : Cal.Env} {N : Theater e}

/-! ## Cauchy data and low uniqueness on the cap -/

public lemma free_op {θ : Turf} {τ : Take θ} (h : τ.k = 0) (u : Ground (Ten ℝ)) :
    (τ.linF false u).uncurry = wc (τ.scene.lc τ.u).uncurry u.uncurry := by
  change (τ.dF0 u).uncurry = _
  rw [Take.dF0, h, He.Damp.op_off, add_zero]
  funext x
  rw [wc, ← Ground.uncurry_j2]
  rfl

section
variable [MoldStencilAPI] {D : Set (V 4)} {ε a b : ℝ}

public lemma dense_slab (h : Roomy ε D) (p : 0 < ε) (hab : a < b)
    {x : V 4} (hx : x ∈ closure D) (ht : x 0 ∈ Icc a b) :
    x ∈ closure (D ∩ {y | y 0 ∈ Ioo a b}) := by
  rw [mem_closure_iff]
  intro U hU hu
  have c : sp x ∈ closure (tx (x 0) ⁻¹' D) :=
    (h.closure_slice p (x 0)).symm.subset (by simpa)
  obtain ⟨q, hq, hd⟩ := mem_closure_iff.mp c (tx (x 0) ⁻¹' U)
    (hU.preimage (continuous_const.tx continuous_id)) (by simpa)
  obtain ⟨s, ⟨hs, hs'⟩, hs''⟩ := mem_closure_iff.mp ((closure_Ioo hab.ne).symm.subset ht) _
    ((hU.inter h.isOpen).preimage (continuous_id.tx continuous_const)) ⟨hq, hd⟩
  exact ⟨tx s q, hs, hs', hs''⟩

end

public lemma closed_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] [Zero Y]
    {x : X} {S : Set X} {f : X → Y} (c : ContinuousAt f x)
    (h : x ∈ closure S) (z : ∀ y ∈ S, f y = 0) :
    f x = 0 :=
  closure_minimal (show f '' S ⊆ {0} from image_subset_iff.mpr fun _ => z _)
    isClosed_singleton (mem_closure_image c h)

private abbrev Field := V 4 → Ten ℝ

private abbrev Coeff := Phase.Coeff SymIx

private structure On (a b : ℝ) (U : Field) : Prop where
  smooth (x : V 4) (ht : x 0 ∈ Icc a b) : ContDiffAt ℝ 2 U x

private structure Glass (a b : ℝ) (M : Coeff) : Prop where
  smooth (x) (ht : x 0 ∈ Icc a b) : ContDiffAt ℝ 1 M x
  good (x) (ht : x 0 ∈ Icc a b) : (M x).good

section
variable {a b : ℝ} {D : Set (V 4)} {U V' : Field} {M : Coeff}

private lemma cap_depends {ε} (h : Roomy ε D) {g : V 4 → Mat 4 4}
    (step : ∀ x : V 4, x 0 ∈ Icc a b → x ∈ closure D → PDE.PastStep g (closure D) x) :
    PDE.Depends g (closure D ∩ {x | x 0 ∈ Icc a b}) {x | x 0 = a} := by
  apply PDE.Depends.forward
  · refine ((isCompact_Icc (a := a) (b := b)).prod
      (isCompact_closedBall (0 : V 3) 0.25) |>.image (continuous_fst.tx continuous_snd)).of_isClosed_subset
        (isClosed_closure.inter (isClosed_Icc.preimage (continuous_apply _))) ?_
    exact fun x hx => ⟨(x 0, sp x), ⟨hx.2, mem_closedBall_zero_iff.mpr
      ((norm_le_rad _).trans (h.small hx.1))⟩, tx_sp x⟩
  · intro x hx
    rcases hx.2.1.eq_or_lt with e|lt
    · exact .inr e.symm
    refine .inl ((step x hx.2 hx.1).inter ?_)
    intro v hv _
    have pos := div_pos (sub_pos.mpr lt) hv
    filter_upwards [Ioo_mem_nhdsGT pos] with r hr
    exact ⟨(le_sub_comm.mpr ((lt_div_iff₀ hv).mp hr.2).le),
      (sub_le_self _ (mul_pos hr.1 hv).le).trans hx.2.2⟩

private lemma unique [PDE.FinitePropagation] [MoldStencilAPI]
    (hM : Glass a b M) {ε} (h : Roomy ε D) (p : 0 < ε) (hab : a < b)
    (step : ∀ x : V 4, x 0 ∈ Icc a b → x ∈ closure D →
      PDE.PastStep (fun y => (M y).a⁻¹) (closure D) x)
    (u : On a b U) (v : On a b V')
    (eqU : ∀ x ∈ D, x 0 ∈ Ioo a b → wc M U x = 0)
    (eqV : ∀ x : V 4, x 0 ∈ Icc a b → wc M V' x = 0)
    (ic : ∀ x : V 4, x 0 = a → j1 U x = j1 V' x) :
    EqOn (j1 U) (j1 V') (closure D ∩ {x | x 0 ∈ Icc a b}) := by
  refine Ha.lc_unique (cap_depends h step)
    (fun x hx => hM.good x hx.2)
    (fun x hx => (hM.smooth x hx.2).continuousAt.continuousWithinAt)
    (fun x hx => (hM.smooth x hx.2).fst.matrix_inv (hM.good x hx.2).1.det_ne)
    (fun x hx => u.smooth x hx.2)
    (fun x hx => v.smooth x hx.2)
    ?_ (fun x hx => ic x hx.2)
  intro x hx
  change wc M U x = wc M V' x
  rw [eqV x hx.2]
  exact closed_zero (wc_cd (m := 0) ((hM.smooth x hx.2).of_le (by decide))
      (u.smooth x hx.2) (by decide)).continuousAt
    (dense_slab h p hab hx.1 hx.2) (fun y hy => eqU y hy.1 hy.2)

end

private def data (w : Pair) (q : V 3) : Jet1 (Ten ℝ) :=
  (w.1 q, Fin.cons (w.2 q) (grad w.1 q))

private lemma record {U : Field} {w : Pair} {a : ℝ} {q : V 3}
    (d : DifferentiableAt ℝ U (tx a q))
    (ic : ∀ x, U (tx a x) = w.1 x ∧ pd 0 U (tx a x) = w.2 x) :
    j1 U (tx a q) = data w q := by
  refine Prod.ext (ic q).1 (funext ?_)
  intro i
  cases i using Fin.cases with
  | zero => simpa [j1, grad, data] using (ic q).2
  | succ i =>
    simp only [j1, grad, data, Fin.cons_succ, ← pd_tx_right d i]
    rw [funext (fun x => (ic x).1)]

private lemma value {b : Budget} {w : Hy Pair} (h : Clear b 1 1 w)
    (q : Hy (V 3)) : ‖data w q‖ ≲[b] 1 := by
  apply JetAt.val (k := 0)
  apply (h.fst.jet q |>.of_le (.of_forall (Nat.zero_le _))).prodMk
  apply JetAt.pi
  intro i
  cases i using Fin.cases with
  | zero =>
    simpa only [Fin.cons_zero] using (h.snd.jet q).of_le (.of_forall (Nat.zero_le _))
  | succ i =>
    simpa only [Fin.cons_succ, grad] using (h.fst.jet q).pd (k := 0) i

public lemma dt_pair {u : Ground (Ten ℝ)} {t : ℝ} {q : V 3}
    (d : DifferentiableAt ℝ u.uncurry (tx t q)) :
    pd 0 u.uncurry (tx t q) = (u.pair t).2 q := by
  change _ = u.dt t q
  rw [← Ground.uncurry_tx u.dt, Ground.dt_eq_fderiv d, pd]
  congr 1
  ext i; cases i using Fin.cases <;> simp

private lemma per {U : Field} (h : Phase.Periodic U) (t : ℝ) :
    TPer (fun q => j1 U (tx t q)) := by
  intro q k
  refine Prod.ext (h t q k) (funext fun i => ?_)
  change pd i U _ = pd i U _
  have e : (fun x => U (x + tx 0 (grid k))) = U := by
    funext x
    rw [← tx_sp x, ← tx_add, add_zero]
    exact h ..
  rw [show tx t (q + grid k) = tx t q + tx 0 (grid k) by rw [← tx_add, add_zero],
    pd, ← fderiv_comp_add_right, e]
  rfl

open SmoothBranching.Gauge

private lemma march_solution {a b : Hy ℝ} {M : Hy Coeff}
    (h : Phase.Low N.ω M a b) (hab : Ev (a < b))
    (valid : e.θ.Valid) {w : Hy Pair} (hw : w ≲g[N.poly, pairG (J e 2000)] 1) :
    ∃ U : Hy Field,
      Ev (Glass a b M ∧ On a b U ∧ Phase.Periodic U ∧
        (∀ q, j1 U (tx a q) = data w q) ∧
        ∀ x : V 4, x 0 ∈ Icc a b → wc M U x = 0) ∧
      ∀ t : Hy ℝ, Ev (t ∈ Icc a b) →
        (fun q => j1 U (tx t q)) ≲g[N.poly, L2 tvol] 1 := by
  have glass : Ev (Glass a b M) := by
    have j : Ev (∀ x : V 4, x 0 ∈ Icc a b → ContDiffAt ℝ 1 M x ∧ (M x).good) :=
      ev_forall.mpr fun x => ev_imp.mpr fun hx =>
        ev_and.mpr ⟨(h.good x hx).cd.mono (fun c => c.of_le (by unfold Phase.high; norm_num)),
          (h.good x hx).sound.good⟩
    exact j.mono fun g => ⟨fun x t => (g x t).1, fun x t => (g x t).2⟩
  obtain ⟨f, s⟩ := pair_budget.mp hw
  obtain ⟨U, hU, low⟩ := h.solves w.1 w.2 (by
    unfold Phase.high
    rw [show (100000:ℕ∞ω) = ((100000:ℕ):ℕ∞ω) by norm_num]
    exact (tor_per f).and ((tor_per s).and
      ((f.tor_jnorm (by unfold J; upar at valid.tower) 0).1.and
        (s.tor_jnorm (by unfold J; upar at valid.tower) 0).1)))
  have eq : Ev (∀ q, j1 U (tx a q) = data w q) := by
    filter_upwards [hU, hab] with i u ab q
    exact record ((u.2.2 _ ⟨le_rfl, ab.le⟩).1.differentiableAt (by decide)) u.2.1
  refine ⟨U, ?_, ?_⟩
  · filter_upwards [hU, glass, eq] with i u g e
    exact ⟨g, ⟨fun x t => (u.2.2 x t).1⟩, u.1, e, fun x t => (u.2.2 x t).2⟩
  · have hi : (fun q => j1 U (tx a q)) ≲g[N.poly, L2 tvol] 1 := by
      have c := clear_pair (m := 1) hw (by unfold J; push_cast; linarith)
      refine GBound.congr ?_ (eq.mono fun e => (funext e).symm)
      exact (GBound.lbound (.of_forall (by infer_instance)) (value c)).trans_base (.const _)
    obtain ⟨r, h₀, hr⟩ := hi
    exact fun t ht => (low t r ht (.of_ball h₀)).trans hr

variable [Cusp.Engine] [Tracks]

/-! ## Recording the log-time slab -/

public lemma free_wave {θ : Turf} [LawAPI] {τ : Take θ} {s : Song θ} {T : Set ℝ}
    (h : Life.Clear τ) (hf : τ.FlowOn false T s) (hd : s.drive = 0) :
    (∀ x : V 4, x 0 ∈ T → ContDiffAt ℝ 2 s.u.uncurry x) ∧
      ∀ x : V 4, x 0 ∈ T → sp x ∈ Ha.ki →
        wc (τ.scene.lc τ.u).uncurry s.u.uncurry x = 0 := by
  have tune := hf.tune h.toBasic .free
  constructor
  · intro x ht
    rw [← tx_sp x]
    apply (tune.smooth _ ht _).of_le
    exact_mod_cast show 2 ≤ θ.xt / 100 from by
      have : 20000000 ≤ θ.S := by upar at h.valid.tower
      unfold Turf.xt; omega
  · intro x ht hx
    rw [← free_op h.off]
    have hz : s.force = 0 := by rw [Song.force, hd, map_zero]
    exact (tune.eqn (x 0) ht hx).trans (by rw [hz]; rfl)

private def seam (N : Theater e) (j : ℕ) : ℝ := (j + 1 : ℝ) * N.P

private structure Film (N : Theater e) where
  start : ℝ
  endNo : Hy ℕ
  p : Hy ℝ
  song : Hy (Song e.θ)

namespace Film

variable (r : Film N)

private abbrev stop : Hy ℝ := seam N r.endNo

private abbrev span : Hy (Set ℝ) := Icc r.start r.stop

private abbrev w : Hy (ℕ → State e.θ) := fun j => N.τ.slice (seam N j) r.song

private abbrev first : Hy (State e.θ) := N.τ.slice r.start r.song

private structure Valid (r : Film N) : Prop where
  time : r.start ∈ N.interval
  pos : Ev (r.start < r.stop)
  len : Nat.cast r.endNo ≲ Real.log N.ω.K
  flow : Ev (N.τ.FlowOn false r.span r.song)
  drive : Ev (r.song.drive = 0)
  high : N.High r.first (J e 2000)
  silent : Ev (Life.Silent N.τ (N.band r.p) r.span r.song)
  hears : Ev (Life.Hears N.τ (N.band r.p) r.span)
  band : Ev (IsOpen (N.band r.p))

private def March (r : Film N) : Prop :=
  ∃ M : Hy Coeff, Phase.Low N.ω M r.start r.stop ∧
    Ev (∀ x : V 4, x 0 ∈ r.span → x ∈ N.cap → x ∉ N.band r.p → M x = N.real x) ∧
    Ev (∀ x : V 4, x 0 ∈ r.span → x ∈ closure N.cap →
      PDE.PastStep (fun y => (M y).a⁻¹) (closure N.cap) x)

namespace Valid

variable {r} (h : r.Valid) (g : N.Stage) {j : Hy ℕ}
include h g

private lemma when (hj : Ev (j ≤ r.endNo)) : Ev (seam N j ∈ r.span) := by
  filter_upwards [hj] with i hj
  refine ⟨h.time.2.trans (le_mul_of_one_le_left g.pos.le ?_), ?_⟩
  · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hj) g.pos.le

/-- Match the phase model. On the open band we use *silence* instead. -/
private lemma frugal [LawAPI] [MoldAPI] [MoldStencilAPI] [PDE.FinitePropagation]
    (m : r.March) (hj : Ev (j ≤ r.endNo)) : Frugal N (r.w j) := by
  obtain ⟨M, low, matchM, step⟩ := m
  obtain ⟨U, model, energy⟩ := march_solution low h.pos g.valid h.high.st_raw.raw_pair
  obtain ⟨_, p, fit⟩ := g.built.fit
  constructor
  · filter_upwards [h.silent, h.when g hj] with i silent t
    exact (silent.blank _ t).1
  refine ⟨_, model.mono (fun h => (per h.2.2.1 (seam N j)).map norm),
    (energy _ (h.when g hj)).lnorm, ?_⟩
  filter_upwards [g.clear, h.flow, h.drive, h.silent, h.pos, matchM, step, model, h.band, h.when g hj] with
    i cl flow drive quiet pos same step model band t
  obtain ⟨glass, onU, -, initial, eqU⟩ := model
  obtain ⟨cd, wave⟩ := free_wave cl flow drive
  have eq : EqOn (j1 r.song.u.uncurry) (j1 U) (closure N.cap ∩ {x | x 0 ∈ r.span}) := by
    refine unique glass (fit.roomy_cap (by norm_num)) p pos step ⟨cd⟩ onU ?_ eqU ?_
    · intro x xc xt
      have ht := Ioo_subset_Icc_self xt
      by_cases xb : x ∈ N.band r.p
      · have z : r.song.u.uncurry =ᶠ[𝓝 x] 0 := by
          filter_upwards [band.mem_nhds xb, ((continuous_apply 0).continuousAt
            (isOpen_Ioo.mem_nhds xt))] with y yb yt
          have := quiet.jet _ (subset_closure yb) (Ioo_subset_Icc_self yt)
          rw [Ground.uncurry_j1] at this
          exact congrArg Prod.fst this
        exact (wc_congr rfl z).trans (wc_zero _)
      · exact (wc_congr (same x ht xc xb) (EventuallyEq.refl ..)).trans
          (wave _ ht (g.mem_chamber.mp (g.cap_sub (by norm_num) xc)))
    · intro x xt
      rw [← tx_sp x, xt, initial]
      have ha := left_mem_Icc.mpr pos.le
      change _ = data (N.τ.slice r.start r.song).pair _
      rw [(quiet.bare _ ha).pair]
      have d (q) := (cd (tx r.start q) ha).differentiableAt (by decide)
      exact record (d _) (fun _ => ⟨Ground.uncurry_tx .., dt_pair (d _)⟩)
  intro q hq
  have yc : tx (seam N j) q ∈ N.cap := by
    have x : tx (seam N j) q = tx 0 q + (j + 1 : ℕ) • tx N.P 0 := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← tx_smul, smul_zero, ← tx_add, zero_add,
        add_zero, Nat.cast_add, Nat.cast_one]; rfl
    change N.rim.f _ < -1
    rwa [x, g.built.periodic.nsmul (j + 1) _]
  rw [← eq ⟨subset_closure yc, t⟩]
  simp only [Film.w, (quiet.bare _ t).pair]
  constructor
  · change ‖r.song.u _ _‖ ≤ _
    rw [← Ground.uncurry_tx r.song.u]
    rw [Prod.norm_def]
    exact le_max_left _ _
  · rw [← dt_pair ((cd (tx (seam N j) q) t).differentiableAt (by decide)), Prod.norm_def]
    exact le_max_of_le_right (norm_le_pi_norm (grad _ _) 0)

/-- Reread the seam by translation: free step and feedback recursion. -/
private lemma period_step [StateAPI] [Take.LawMajor] [Life.LifeAPI]
    (hj : Ev (j < r.endNo)) :
    Ev (r.w (j+1) = N.τ.A (r.w j)) ∧
    ∃ s : Hy (Song e.θ), Ev (N.τ.FlowOn false N.interval s) ∧ Ev (s.drive = 0) ∧
      Ev (N.τ.slice 0 s = r.w j) ∧ Ev (N.τ.slice N.P s = r.w (j+1)) := by
  let n : Hy ℤ := j + 1
  let s : Hy (Song e.θ) := Song.shift N.τ.P n r.song
  suffices Ev (r.w (j+1) = N.τ.A (r.w j) ∧ N.τ.FlowOn false N.interval s ∧ s.drive = 0 ∧
      N.τ.slice 0 s = r.w j ∧ N.τ.slice N.P s = r.w (j+1)) by
    exact ⟨this.left, _, this.right.left, this.right.right.left,
      this.right.right.right.left, this.right.right.right.right⟩
  filter_upwards [g.period, g.clear, g.ready, h.flow, h.drive, h.hears, h.silent,
    h.when g (hj.mono fun h => h.le), h.when g (j := j+1) hj] with i P cl v flow hd ears quiet t t'
  have e : 0 + n * N.τ.P = seam N j := by simp [n, P, seam]
  have e' : N.τ.P + n * N.τ.P = seam N (j+1) := by simp [n, P, seam]; ring
  have lt : 0 + n * N.τ.P < N.τ.P + n * N.τ.P := by gcongr; exact v.pos
  have sub : Icc (0 + n * N.τ.P) (N.τ.P + n * N.τ.P) ⊆ r.span := by
    rw [e, e']; exact Icc_subset_Icc t.1 t'.2
  have f := v.restrict flow sub .free .free
  have fb := Life.LifeAPI.toggle cl lt (by rw [zero_add]; exact v.start n) f
    (fun x hx ht => quiet.jet _ (ears _ hx (sub ht)) (sub ht)) true
  have s0 := Take.LawMajor.shift cl.toBasic v.pos .free f
  have s1 := Take.LawMajor.shift cl.toBasic v.pos .zero fb
  have sp : N.τ.Spool r.song.tape := by
    rw [Song.tape, hd, map_zero]; exact .zero
  have a := Take.LawMajor.slice_shift cl.toBasic v.pos .free f sp (left_mem_Icc.mpr v.pos.le)
  have z := Take.LawMajor.slice_shift cl.toBasic v.pos .free f sp (right_mem_Icc.mpr v.pos.le)
  rw [e] at a
  rw [e'] at z
  have d : s.drive = 0 := by dsimp only [s]; rw [Song.drive_shift, hd, map_zero]
  rw [Theater.interval, ← P]
  refine ⟨?_, s0, d, a, z⟩
  rw [v.step s1, a] at z
  dsimp only [s] at d
  rw [d, map_zero, add_zero] at z
  exact z.symm

private lemma short_flow : Ev (N.τ.FlowOn false (Icc r.start N.P) r.song) := by
  filter_upwards [g.ready, h.flow, h.when g (.of_forall (Nat.zero_le _))] with i v f t
  exact v.restrict f (Icc_subset_Icc le_rfl (by simpa [seam] using t.2)) .free .free

omit [Cusp.Engine] h g in
private lemma zero_step : Ev (r.w 0 = N.τ.slice N.P r.song) :=
  .of_forall (by intro; simp [w, seam])

private lemma pow (hj : Ev (j ≤ r.endNo)) : ‖(N.z⁻¹)^j‖ ≲[N.poly] 1 := by
  obtain ⟨C, pos, le⟩ := h.len
  obtain ⟨D, d, hD⟩ : ‖N.z⁻¹‖ ≲ 1 := by vgrow [g.z_ge]
  suffices Ev (‖(N.z⁻¹)^j‖ ≤ N.ω.K ^ (C * D)) by ugrow [this, N.ω.Krpow_poly (C*D)]
  filter_upwards [le, hD, hj, N.ω.K_pos, N.ω.log_pos] with i le hz hj k log
  rw [norm_pow, Real.rpow_def_of_pos k]
  rw [abs_one, mul_one] at hz
  refine (pow_le_pow_left₀ (norm_nonneg _) (((le_abs_self _).trans hz).trans
    (show D ≤ Real.exp D by linarith only [Real.add_one_le_exp D])) j).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, ← mul_assoc, mul_comm (Real.log N.ω.K) C]
  apply mul_le_mul_of_nonneg_right _ d.le
  rw [abs_of_pos log] at le
  exact (Nat.cast_le.mpr hj).trans ((le_abs_self _).trans le)

variable [StateAPI]

private lemma init : N.High (r.w 0) (J e 2000) := by
  refine GBound.congr ?_ ((zero_step (r := r)).mono Eq.symm)
  rcases h.time.2.eq_or_lt with eq|lt
  · rw [← eq]; exact h.high
  · exact (g.priced.estimate lt (.of_forall .free) (level_of g.valid (by decide))
      (h.short_flow g) one_pos (Take.vol_evValid.zero.congr (h.drive.mono Eq.symm)) h.high).2 _
        (.of_forall (right_mem_Icc.mpr lt.le))

variable [LawAPI] [Take.LawMajor] [Life.LifeAPI] [MoldAPI] [MoldStencilAPI]
  [PDE.FinitePropagation] [ParaPhysAPI]
variable (L : Ledger N)

/-- Long telescoping after upgrading the low estimate. -/
private lemma paid (m : r.March)
    (endFree : Rich N (r.w r.endNo) → Parity N.poly (L.pay N.P (r.w r.endNo)) 0) :
    Parity N.poly (L.pay r.start r.first) 0 := by
  have run : Run N r.endNo r.w :=
    { len := by ugrow [h.len, N.ω.log_slim, N.ω.slim_le.trans N.ω.sub_le]
      step := ev_forall.mpr fun _ => ev_imp.mpr fun hj => (h.period_step g hj).1
      init := h.init g
      cap := fun _ => h.frugal g m }
  have high (j : Hy ℕ) (hj : Ev (j ≤ r.endNo)) : N.High (r.w j) := by
    rw [till_eq]; exact bank_down (by decide) (run.bound g hj)
  have rich (j : Hy ℕ) (hj : Ev (j ≤ r.endNo)) : Rich N (r.w j) := by
    have := high j hj; rw [till_eq] at this; exact this.st_raw
  have trace : Parity N.poly (L.pay N.P (r.w 0)) (L.pay r.start r.first) := by
    apply (Parity.of_eq (zero_step.mono fun e => congrArg _ e)).trans
    rcases h.time.2.eq_or_lt with eq|lt
    · rw [← eq]
    · refine L.free h.time.1 lt le_rfl (h.short_flow g) h.drive ?_
        ((high 0 (.of_forall (Nat.zero_le _))).congr zero_step)
      rw [till_eq]; exact bank_down (by decide) h.high
  let page : Hy (ℕ → ℂ) := fun j => N.z⁻¹ ^ j * L.pay N.P (r.w j)
  have chain : Parity N.poly (page r.endNo) (page 0) := by
    apply Source.chain page run.len
    intro i hi
    have incl := hi.mono fun h => h.le
    obtain ⟨_, s, f, d, a, z⟩ := h.period_step g hi
    have step : Parity N.poly (L.pay N.P (r.w (i+1))) (N.z * L.pay N.P (r.w i)) := by
      have fr := L.free le_rfl g.pos le_rfl f d
        ((high i incl).congr (a.mono Eq.symm)) ((high (i+1) hi).congr (z.mono Eq.symm))
      apply (Parity.of_eq (z.mono fun e => congrArg _ e.symm)).trans
      apply fr.trans
      apply (Parity.of_eq (a.mono fun e => congrArg _ e)).trans
      exact L.twist (rich i incl)
    apply (step.mul (h.pow g (j := i+1) hi)).trans
    apply Parity.of_eq
    filter_upwards [g.z_ne] with _ nz
    dsimp only [page]
    rw [pow_succ, mul_assoc, inv_mul_cancel_left₀ nz]
  apply trace.symm.trans
  have chain' : Parity N.poly (page r.endNo) (L.pay N.P (r.w 0)) := by
    simpa only [page, pow_zero, one_mul] using chain
  apply chain'.symm.trans
  have refl : Ev (r.endNo ≤ r.endNo) := .of_forall le_rfl
  simpa only [page, mul_zero] using (endFree (rich _ refl)).mul (h.pow g refl)

end Valid
end Film

/-! ## Testing near the source -/

public lemma seat (g : N.Stage) {s} {t : Hy ℝ} (h : Near (𝓝 s) t) :
    Near (𝓝 (N.R.s s)) (N.slot t) := by
  apply (h.map_nhds (g.ok.aligned.hasDerivAt s).continuousAt).trans_dist
  apply near_zero_iff.mpr
  simpa only [dist_comm (N.R.s _) _, dist_eq_norm] using g.closeSlots.value t

@[expose] public def Halo (N : Theater e) (x : Hy (V 4)) : Prop :=
  ∃ t, Near (𝓝 (N.src t)) x

public section
namespace Halo

variable {x : Hy (V 4)} (h : Halo N x) (g : N.Stage)
include h g

lemma close : ‖x - N.src (x 0)‖ ≺ 1 := by
  obtain ⟨t, h⟩ := h
  have ht := (show Near (𝓝 t) (x 0) from h.apply 0)
  apply near_zero_iff.mp
  simpa using (h.sub (ht.map_nhds (g.src_diff t).continuousAt)).norm

lemma coord : Ev (N.view.coord x = (N.slot (x 0)).inv (sp x)) :=
  g.coord (h.close g)

lemma tiny : Near (𝓝 0) (N.view.coord x) := by
  have c := h.coord g
  obtain ⟨t, h⟩ := h
  have map := ((seat g (show Near (𝓝 t) (x 0) from h.apply 0)).prodMk
    (h.map_nhds continuous_sp.continuousAt)).map_nhds
      (Frame.Slot.cd_inv (k := 0) contDiffAt_fst contDiffAt_snd (g.src_ok t)).continuousAt
  have z : (N.R.s t).inv (sp (N.src t)) = 0 := g.src_coord t
  exact (z ▸ map).congr (c.mono Eq.symm)

lemma small : Ev (‖N.view.coord x‖ ≤ N.rim.rad) :=
  ((h.tiny g).norm.ev_lt (.const _) (by simpa using g.built.rad_pos)).mono le_of_lt

lemma rho : Near (𝓝 0) (N.view.ρ x) := by
  have h₁ := ((h.tiny g).map_nhds continuous_sp.continuousAt).map_nhds
    g.built.core_valid.weights.continuous_rho.continuousAt
  suffices Near (𝓝 0) (N.R.r.rho (sp (N.view.coord x))) from
    this.congr (g.rates_view.mono fun e => by rw [View.ρ, e])
  simpa using! h₁

lemma cap : Ev (x ∈ N.cap) :=
  let ⟨t, h⟩ := h
  h.open (isOpen_lt g.built.smooth.continuous continuous_const)
    (lt_trans (g.src_cap t) (by norm_num : (-2 : ℝ) < -1))

end Halo

lemma Ledger.halo [LawAPI] [MoldStencilAPI] [ParaPhysAPI]
    (L : Ledger N) (g : N.Stage) {x : Hy (State e.θ)}
    {t} (ht : t ∈ N.interval) (hx : Rich N x) (hz : Ev (x.slots = 0))
    (h : ∀ q : Hy (V 3), Halo N (tx t q) → Ev (tx t q ∈ N.wedge) →
      Ev (x.pair.1 q = 0 ∧ x.pair.2 q = 0)) :
    Parity N.poly (L.pay t x) 0 := by
  obtain ⟨s, hs, e⟩ := exists_set_of_near (l := 𝓝 (sp (N.src t)))
    (fun q => tx t q ∈ N.wedge → x.pair.1 q = 0 ∧ x.pair.2 q = 0)
    (fun q hq => ev_imp.mpr (h q ⟨t, by
      have a : Near (𝓝 (tx t (sp (N.src t)))) (tx t q) :=
        hq.map_nhds (continuous_const.tx continuous_id).continuousAt
      simpa only [show tx t (sp (N.src t)) = N.src t from tx_sp (N.src t)] using a⟩))
  apply L.source g ht hx (U := sp ⁻¹' s) (continuous_sp.continuousAt hs)
  filter_upwards [hz, e] with i hz e
  exact ⟨hz, fun q hq => e q (by simpa using hq.2) hq.1⟩

end

/-! ## Choosing the moving band

It has an annular dip on the longitudinal barrier.
When the scale is appreciable this dip disappears near the tip.
We reach such a scale by running for logarithmically long.
-/

/-- The dip used on the initial slice (at `t`). -/
@[expose] public def bandAt (N : Theater e) (d : Hy ℝ) : Hy (Set (V 4)) :=
  N.rim.dip N.view (-1) 0 (N.rim.lo - 2) .ring d

private lemma band_app (g : N.Stage) {x : Hy (V 4)} (hx : Halo N x)
    (hw : Ev (x ∈ N.wedge)) {d : Hy ℝ} (hd : Ev (0 < d)) (app : 1 ≲ d) :
    Ev (x ∈ bandAt N d) := by
  have small : Ev (N.view.ρ x ≤ 0.5 * d) := by
    ugrow [app, hd, near_zero_iff.mp (hx.rho g)]
  filter_upwards [hw, small] with i hw hr
  obtain ⟨cap, h⟩ := (N.rim.mem_D ..).mp hw
  exact ⟨cap, fun hq => by rw [N.rim.bar_ring_small _ _ hr]; exact h hq⟩

private lemma shift_band (g : N.Stage) {p : Hy ℝ} {n : Hy ℕ}
    {d : Hy ℝ} (eq : Ev (N.rim.scale N.view p (seam N n) = d)) :
    Ev (∀ q, tx N.P q ∈ bandAt N d → tx (seam N n) q ∈ N.band p) := by
  filter_upwards [eq, g.periodic] with i eq per q h
  have e : tx (seam N n) q = tx N.P q + n • tx N.P 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← tx_smul, smul_zero, ← tx_add, add_zero, add_comm N.P,
      seam, add_one_mul]
  refine ⟨?_, ?_⟩
  · change N.rim.f _ < -1
    rw [e, g.built.periodic.nsmul n _]
    exact h.1
  · rw [View.v, View.ρ, tx_zero, eq, e, per.nsmul n _]
    exact h.2

private abbrev radius (N : Theater e) (p t : Hy ℝ) : Hy ℝ :=
  p * Real.exp (N.R.r.κ * t)

private lemma horizon (g : N.Stage) {p : Hy ℝ}
    (pos : Ev (0 < p)) (inf : p ≺ 1) (hp : 1 ≲[N.poly] p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : Hy ℕ, Ev (N.P < seam N n) ∧ Ev (radius N p (seam N n) ≤ δ) ∧
      1 ≲ (radius N p (seam N n)) ∧
      Nat.cast n ≲ Real.log N.ω.K := by
  let c := N.R.r.κ * N.P
  have cpos : 0 < c := mul_pos g.ok.aligned.valid.κ_pos g.pos
  let r := δ / Real.exp c
  have rpos : 0 < r := div_pos hδ (Real.exp_pos _)
  let n : Hy ℕ := ⌊Real.log (r/p) / c⌋₊
  have h₀ : Ev (p * Real.exp c ≤ r) := by ugrow [inf, rpos]
  have eq [UIdx] : N.R.r.κ * seam N n = (n + 1 : ℝ) * c := mul_left_comm ..
  have band : Ev (N.P < seam N n ∧ radius N p (seam N n) ≤ δ ∧ r ≤ radius N p (seam N n)) := by
    filter_upwards [pos, h₀] with i ppos hi
    have rp := div_pos rpos ppos
    have large : 1 ≤ Real.log (r/p) / c := by
      rw [one_le_div cpos, Real.le_log_iff_exp_le rp]
      exact (le_div_iff₀' ppos).mpr hi
    have lo : 1 ≤ n := Nat.le_floor (by simpa)
    unfold radius
    rw [eq]
    refine ⟨lt_mul_of_one_lt_left g.pos (by simpa using (show 0 < n from lo)), ?_, ?_⟩
    · rw [add_one_mul, Real.exp_add, ← mul_assoc, ← le_div_iff₀ (Real.exp_pos _)]
      change p * _ ≤ r
      rw [← le_div_iff₀' ppos, ← Real.le_log_iff_exp_le rp, ← le_div_iff₀ cpos]
      exact Nat.floor_le (zero_le_one.trans large)
    · rw [← div_le_iff₀' ppos, ← Real.log_le_iff_le_exp rp, ← div_le_iff₀ cpos]
      exact (Nat.lt_floor_add_one _).le
  refine ⟨n, band.left, band.right.left, by ugrow [band.right.right, rpos], ?_⟩
  have exp : Real.exp (N.R.r.κ * seam N n) ≲[N.poly] 1 := by
    have le := band.right.left
    unfold radius at le
    ugrow [le, hp, pos, Ev.of_forall (p := 0 < Real.exp (N.R.r.κ * seam N n)) (Real.exp_pos _)]
  obtain ⟨m, h⟩ := N.ω.poly_iff.mp exp
  have e : Ev (((n:ℝ)+1) * c ≤ m * Real.log N.ω.K) := by
    filter_upwards [h, N.ω.K_pos] with i hi k
    rw [← Real.log_pow, Real.le_log_iff_exp_le (pow_pos k _)]
    simpa [eq] using hi
  ugrow [e, cpos, Ev.of_forall (p := 0 ≤ (n:ℝ)) (Nat.cast_nonneg _)]

section
variable [LawAPI] [MoldStencilAPI] [ParaPhysAPI]

private lemma close_blank (g : N.Stage) {x : Hy (State e.θ)} (hx : Rich N x)
    {t : ℝ} {S : Hy (Set (V 4))} {ε : ℝ} (pos : 0 < ε) (room : Ev (Roomy ε S))
    (cap : Ev (S ⊆ N.cap)) (h : Ev (Blank x S t)) :
    Ev (Life.Blank S t (can x)) := by
  have m : Ev ((purse e 1500).mem (can x)) := (hx.can_st (six e)).st_raw.mem
  filter_upwards [hx.mem, m, room, cap, h] with i hm m room cap h
  obtain ⟨_, m⟩ := m
  have c := (raw_iff.mp m).1
  have cont := c.1.continuous.prodMk c.2.continuous
  refine ⟨h.1, fun q hq => Prod.ext_iff.mp (closed_zero (cont.continuousAt)
    ((room.closure_slice pos t).symm.subset hq) ?_)⟩
  intro q hq
  obtain ⟨ea, eb⟩ := agree (six e) hm (cap_ball g (cap hq))
  exact Prod.ext (ea.trans (h.2 q hq).1) (eb.trans (h.2 q hq).2)

variable [StateAPI] [Life.LifeAPI]

omit [StateAPI] in
private lemma shoot (g : N.Stage) {t : ℝ} (ht : t ∈ N.interval)
    {x : Hy (State e.θ)} (hx : Rich N x 2000)
    {n : Hy ℕ} (pos : Ev (t < seam N n)) (len : Nat.cast n ≲ Real.log N.ω.K)
    {p : Hy ℝ} {ε : ℝ} (pe : 0 < ε)
    (ward : Ev (Life.Ward N.τ ε (N.band p) (Icc t (seam N n))))
    (blank : Ev (Blank x (N.band p) t)) :
    ∃ s : Hy (Song e.θ), Film.Valid (N := N) ⟨t, n, p, s⟩ ∧ Ev (N.τ.slice t s = can x) := by
  have high := hx.can_st (by unfold J; push_cast; linarith)
  have ex : Ev (∃ s, N.τ.FlowOn false (Icc t (seam N n)) s ∧ s.drive = 0 ∧
      N.τ.slice t s = can x) := by
    filter_upwards [g.ready, pos, high.mem] with i v lt y
    exact v.ivp lt .free (level_of g.valid (by decide)) one_pos ⟨_, Take.vol_valid.zero⟩ y
  obtain ⟨s, h⟩ := ev_exists.mp ex
  refine ⟨s, ⟨ht, pos, len, h.left, h.right.left, high.congr (h.right.right.mono Eq.symm),
    ?_, ward.mono (fun w => w.hears), ward.mono (fun w => w.roomy.isOpen)⟩, h.right.right⟩
  change Ev (Life.Silent N.τ (N.band p) (Icc t (seam N n)) s)
  have closed := close_blank g (hx.cut (by decide)) pe (ward.mono fun w => w.roomy)
    (.of_forall fun hy => hy.1) blank
  filter_upwards [g.clear, pos, h, ward, closed] with i cl pos h w b
  exact Life.LifeAPI.silence cl pos .free w.toYard (fun _ => w.hears) w.sees h.1
    (.of_zero h.2.1) (by rwa [h.2.2])

variable [Take.LawMajor] [MoldAPI] [PDE.FinitePropagation] [Booking] [StageAPI] [LongAPI]

/-- Prices on states avoiding a single ring. -/
public theorem ring (book : booked N) (L : Ledger N) {t} (ht : t ∈ N.interval)
    {x : Hy (State e.θ)} (hx : Rich N x 2000)
    {d : Hy ℝ} (hd : Ev (0 < d)) (poly : 1 ≲[N.poly] d)
    (blank : Ev (Blank x (bandAt N d) t)) :
    Parity N.poly (L.pay t x) 0 := by
  have g := stage book
  have cost := hx.cut (show 1500 ≤ 2000 by decide)
  by_cases app : 1 ≲ d
  · apply L.halo g ht cost blank.left
    intro q hq hw
    exact (blank.and (band_app g hq hw hd app)).mono fun a => a.1.2 _ a.2
  obtain ⟨δ₁, p₁, march⟩ := LongAPI.march book
  obtain ⟨δ₂, ⟨p₂, small⟩, ε, pe, move⟩ := g.ward_move
  let p : Hy ℝ := d / Real.exp (N.R.r.κ * t)
  have hp : Ev (0 < p) := hd.mono fun hd => div_pos hd (Real.exp_pos _)
  have same : p ≐ d := by unfold p; ugrow [Real.exp_pos (N.R.r.κ * t)]
  obtain ⟨n, pos, enough, large, len⟩ :=
    horizon g hp (by ugrow [same, app]) (by ugrow [same, poly]) (lt_min p₁ p₂)
  have lt : Ev (t < seam N n) := pos.mono fun h => ht.2.trans_lt h
  have run : Ev (∀ u ∈ Icc t (seam N n), radius N p u ≤ δ₂) := by
    filter_upwards [hp, enough] with i hp enough u hu
    exact (mul_le_mul_of_nonneg_left (Real.exp_monotone (mul_le_mul_of_nonneg_left
      hu.2 g.ok.aligned.valid.κ_pos.le)) hp.le).trans (le_min_iff.mp enough).2
  have ward : Ev (Life.Ward N.τ ε (N.band p) (Icc t (seam N n))) := by
    filter_upwards [move, hp, run] with i m hp run
    exact m _ _ _ _ (by rw [sub_sub_cancel_left]; norm_num) hp.le run
  have eq : Ev (∀ u ∈ Icc t (seam N n), N.rim.scale N.view p u = radius N p u) := by
    filter_upwards [run, g.rates_view] with i run e u hu
    rw [g.built.scale_eq, e]
    rw [e]; exact (run u hu).trans small
  have b : Ev (Blank x (N.band p) t) := by
    filter_upwards [eq, lt, blank] with i eq lt b
    refine ⟨b.1, fun q hq => b.2 q ?_⟩
    obtain ⟨c, h⟩ := hq
    rw [tx_zero, eq t (left_mem_Icc.mpr lt.le)] at h
    have e : radius N p t = d := div_mul_cancel₀ _ (Real.exp_pos _).ne'
    rw [e] at h
    exact ⟨c, h⟩
  obtain ⟨s, v, init⟩ := shoot g ht hx lt len pe ward b
  let r : Film N := ⟨t, n, p, s⟩
  change r.Valid at v
  have model : r.March :=
    march t (seam N n) p lt (by unfold seam; ugrow [len, N.ω.huge.log.one_lt])
      hp (enough.mono fun h => (le_min_iff.mp h).1)
  have init' : Ev (L.pay t x = L.pay r.start r.first) := by
    filter_upwards [init, L.equal_can t cost] with i e h
    exact h.symm.trans (congrArg _ e.symm)
  apply (Parity.of_eq init').trans
  apply v.paid g L model
  intro rich
  let d' : Hy ℝ := radius N p (seam N n)
  have tail : Ev (Life.Blank (N.band p) (seam N n) (r.w n)) :=
    (v.silent.and lt).mono fun h => h.1.blank _ (right_mem_Icc.mpr h.2.le)
  apply L.halo g ⟨g.pos.le, le_rfl⟩ rich tail.left
  intro q hq hw
  have pos : Ev (0 < d') := hp.mono fun h => mul_pos h (Real.exp_pos _)
  have scale : Ev (N.rim.scale N.view p (seam N n) = d') :=
    (eq.and lt).mono fun h => h.1 _ (right_mem_Icc.mpr h.2.le)
  filter_upwards [tail, shift_band g scale, band_app g hq hw pos large] with i b sh h
  exact b.2 _ (subset_closure (sh q h))

end

/-! ## Excision

Translate longitudinally to make some room, then a telescope of
poly-many smooth cutoffs on the anisotropic angular sectors. Changing
the scale of this cutoff by at most a factor of two is undetectable by
the price: the change is supported on a ring, so this is within the
reach of the log-time test.
-/

section
variable {b : Budget} {m : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V 3 → E)}

omit [Cusp.Engine] [Tracks]

private lemma Regular.shift (h : Regular b m 1 f) (v : Hy (V 3)) :
    Regular b m 1 (fun q => f (v + q)) :=
  ⟨h.per.mono (fun p q k => by dsimp only; rw [← add_assoc, p]),
    fun _ => JetAt.comp_add_left _ (h.jet _)⟩

private lemma Regular.tiny [FiniteDimensional ℝ E] (h : Regular b m 1 f)
    {j : ℝ} (pos : 1 ≤ j) (lt : j < m)
    {v : Hy (V 3)} (hv : ‖v‖ ≺[b] 1) :
    ((fun q => f (v + q)) - f) ≺₀g[b, tg j] 1 := by
  refine redeem (zero_lt_one.trans_le pos) lt
    (tv.sub ((h.shift v).pay le_rfl) (h.pay le_rfl)) ?_
  have hm : 1 ≤ m := by exact_mod_cast pos.trans lt.le
  refine (GBound.lbound (r := 1) (.of_forall (by infer_instance)) ?_).trans_base (.const _)
  intro q
  have c : ‖f (v + q) - f q‖ ≲[b] ‖v‖ := by
    simpa using segment_lipschitz (x := v+q) (y := q)
      (fun z _ => (h.jet z).of_le (.of_forall hm))
  change ‖f (v + q) - f q‖ ≺₀[b] 1
  ugrow [hv, c]

private lemma spill (f : Hy (ℝ → ℂ))
    (h : ∀ r : Hy ℝ, Ev (0 < r) → r ≺ 1 → 1 ≲[N.poly] r → Parity N.poly (f r) 0) :
    ∃ r : Hy ℝ, r ≺[N.poly] 1 ∧ Parity N.poly (f r) 0 := by
  let d : Hy (ℕ → ℝ) := fun n => (N.ω.K ^ (n+1))⁻¹
  obtain ⟨n, hn, cheap⟩ := overspill (fun j => ‖f (d j)‖ ≤ d j) (by
    intro j
    have poly := N.ω.Kpow_poly (j+1)
    have p : Ev (0 < d j) := N.ω.K_pos.mono fun k => inv_pos.mpr (pow_pos k _)
    have pc : 1 ≲[N.poly] d j := by unfold d; ugrow [poly]
    have e : Ev (N.ω.K ≤ N.ω.K ^ (j+1)) :=
      N.ω.huge.one_lt.mono fun k => le_self_pow₀ k.le (by omega)
    have c := Parity.zero.mp (h _ p (by unfold d; ugrow [N.ω.K_sub, N.ω.K_pos, e]) pc)
    ugrow [pc, c, p])
  have tiny : d n ≺[N.poly] 1 := by
    suffices ¬1 ≲[N.poly] d n by ugrow [this]
    intro e
    obtain ⟨m, le⟩ := N.ω.poly_iff.mp e
    obtain ⟨_, ⟨le, k⟩, lt⟩ := ((le.and N.ω.huge.one_lt).and (hn.ev (eventually_ge_atTop m))).exists
    unfold d at le
    have p := pow_pos (zero_lt_one.trans k) (n+1)
    rw [abs_one, abs_of_pos (inv_pos.mpr p), ← div_eq_mul_inv, one_le_div p] at le
    exact not_lt.mpr le (pow_lt_pow_right₀ k (Nat.lt_succ_of_le lt))
  exact ⟨_, tiny, Parity.zero.mpr (by ugrow [cheap, tiny])⟩

private lemma box_map :
    ∃ B : V 3 → V 3, TPer B ∧ ContDiff ℝ ∞ B ∧ ∀ q, ‖q‖ ≤ 0.3 → B q = q := by
  obtain ⟨u, cd, -, y, n⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    (isClosed_le (continuous_norm (E := V 3)) continuous_const)
    (isClosed_le continuous_const continuous_norm)
    (disjoint_left.mpr (fun _ h k => not_le.mpr (by norm_num : (0.3 : ℝ) < 0.4) (k.trans h)))
  let f := fun q => u q • q
  have hs : Function.support f ⊆ Metric.closedBall 0 0.4 := fun q hq =>
    mem_closedBall_zero_iff.mpr (le_of_not_gt fun e => hq (by
      unfold f; rw [subset_of_mem_nhdsSet n e.le, zero_smul]))
  refine ⟨_, tper_periodSum f, contDiff_periodSum (.of_support_subset_isCompact
    (isCompact_closedBall ..) hs) (cd.smul contDiff_id), ?_⟩
  intro q hq
  rw [periodSum_eq_ball hs (by rw [dist_zero_right]; exact hq.trans_lt (by norm_num))]
  exact (congrArg (· • q) (subset_of_mem_nhdsSet y hq)).trans (one_smul _ _)

end

private def angle (N : Theater e) (t : ℝ) : Hy (V 3 → ℝ) :=
  fun q => N.R.r.rho (sp ((N.slot t).inv q))

private lemma circles (g : N.Stage) (t : ℝ) (m : ℕ) :
    ∃ a : Hy (ℝ → V 3 → ℝ),
      Ev (∀ d, 0 < d → ∀ q, ‖q‖ ≤ 0.3 →
        (angle N t q ≤ d → a d q = 1) ∧ (2 * d ≤ angle N t q → a d q = 0)) ∧
      ∀ d : Hy ℝ, Ev (0 < d) → d ≐[N.poly] 1 → Regular N.poly m 1 (a d) := by
  have w : N.R.r.Weights := g.built.core_valid.weights
  obtain ⟨B, p, c, e⟩ := box_map
  obtain ⟨u, cu, -, y, n⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    (w.isCompact_rho_le 1).isClosed (isClosed_le continuous_const w.continuous_rho)
    (disjoint_left.mpr (fun _ h k => not_le.mpr (by norm_num : (1 : ℝ) < 2) (le_trans k h)))
  let Θ : Hy (V 3 → V 2) := fun q => sp ((N.slot t).inv (B q))
  refine ⟨fun d q => u (sp (N.R.r.scale d⁻¹) * Θ q), .of_forall ?_, ?_⟩
  · intro i d hd q hq
    simp only [Θ, e q hq, angle]
    constructor
    · intro h; apply subset_of_mem_nhdsSet y
      rw [mem_ofPred_eq, w.rho_scale (inv_pos.mpr hd), inv_mul_le_iff₀ hd, mul_one]; exact h
    · intro h; apply subset_of_mem_nhdsSet n
      rw [mem_ofPred_eq, w.rho_scale (inv_pos.mpr hd), le_inv_mul_iff₀ hd, mul_comm d]; exact h
  intro d hd bd
  constructor
  · exact .of_forall (fun q k => by simp only [Θ, p q k])
  intro q
  have cl := seat g (.const t)
  have j : JetAt N.poly m 1 Θ q := by
    obtain ⟨q₀, _, cq⟩ := near_of_isCompact (p.isCompact_range c.continuous)
      (.of_forall (mem_range_self q))
    exact ((JetAt.const (by ugrow [cl.norm.ev_lt (.const _) (lt_add_one _)])).prodMk
        ((regular_fixed p c).jet q)).comp_left
      (JetAt.of_near ((Frame.Slot.cd_inv contDiffAt_fst contDiffAt_snd (g.src_ok t)).sp)
        (cl.prodMk cq)) (.const _)
  have ujet (x : Hy (V 2)) : JetAt N.poly m 1 u x := by
    by_cases h : Ev (N.R.r.rho x ≤ 2)
    · exact .of_compact (w.isCompact_rho_le 2)
        (fun _ _ => (cu.of_le (by exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top))).contDiffAt) h
    refine JetAt.zero.congr ?_
    filter_upwards [ev_not.mpr h] with i hi
    apply n.filter_mono
    apply nhds_le_nhdsSet
    exact (not_le.mp hi).le
  refine JetAt.comp_left ?_ (ujet _) (.const _)
  have k : JetAt N.poly m 1 (fun _ => sp (N.R.r.scale d⁻¹)) q := by
    apply JetAt.pi
    intro i
    apply JetAt.const
    change |d⁻¹ ^ (N.R.r.weight i.succ)| ≲[N.poly] 1
    have e : d⁻¹ ≐[N.poly] 1 := by ugrow [bd]
    have k := e.rpow (Budget.poly_powers ..) (.const (N.R.r.weight i.succ))
      (hd.mono fun _ => by positivity) (.of_forall one_pos)
    simp only [Real.one_rpow] at k
    ugrow [k]
  simpa using k.mul j (.const _)

section
variable {t : ℝ}

public lemma Halo.slice {q : Hy (V 3)} (g : N.Stage) :
    Halo N (tx t q) ↔ Near (𝓝 (sp (N.src t))) q := by
  constructor
  · intro h
    apply near_nhds_iff.mpr
    simp only [dist_eq_norm]
    have le : Ev (‖q - sp (N.src t)‖ ≤ ‖tx t q - N.src t‖) :=
      .of_forall (by intro; simpa only [sp_sub, sp_tx] using norm_sp_le (tx t q - N.src t))
    have z := h.close g
    simp only [tx_zero] at z
    ugrow [le, z]
  · intro h
    refine ⟨t, ?_⟩
    have r : Near (𝓝 (tx t (sp (N.src t)))) (tx t q) :=
      h.map_nhds (continuous_const.tx continuous_id).continuousAt
    rwa [show tx t (sp (N.src t)) = N.src t from tx_sp (N.src t)] at r

variable [MoldAPI]

private lemma small (g : N.Stage) {x} (hx : x ∈ N.cap) : ‖sp x‖ ≤ 0.25 := by
  obtain ⟨_, _, fit⟩ := g.built.fit
  exact (norm_le_rad _).trans ((fit.roomy_cap (by norm_num)).small (subset_closure hx))

private lemma here (g : N.Stage) {q : Hy (V 3)} (h : Halo N (tx t q)) :
    Ev (‖q‖ ≤ 0.3 ∧ angle N t q = N.view.ρ (tx t q)) := by
  filter_upwards [h.coord g, h.cap g, g.rates_view] with i eq cap rates
  constructor
  · simpa using (small g cap).trans (by norm_num : (0.25 : ℝ) ≤ 0.3)
  · simp [View.ρ, angle, eq, rates]

/-- Value of a wave pair at one point. -/
private def atQ (w : Pair) (q : V 3) : Ten ℝ × Ten ℝ := (w.1 q, w.2 q)

omit [Cusp.Engine] [Tracks] [MoldAPI] in
private lemma splitQ {w : Pair} {q} (h : atQ w q = 0) : w.1 q = 0 ∧ w.2 q = 0 :=
  Prod.ext_iff.mp h

omit [Cusp.Engine] [Tracks] [MoldAPI] in
private lemma maskQ {w : Pair} {q : V 3} {a : V 3 → ℝ} :
    atQ (mask a w) q = a q • atQ w q := rfl

public abbrev free (e : Cal.Env) (w : Pair) : State e.θ := (w, 0)

omit [Cusp.Engine] [Tracks] [MoldAPI] in
public lemma rich_free {w : Hy Pair} {n}
    (h : w ≲g[N.poly, pairG (J e n)] 1) : Rich N (free e w) n :=
  raw_intro h (by change ‖(0 : _)‖ ≲[_] _; simp only [norm_zero]; ugrow [])

variable [LawAPI] [MoldStencilAPI] [ParaPhysAPI] [StateAPI] [Life.LifeAPI]
  [Take.LawMajor] [PDE.FinitePropagation] [Booking] [StageAPI] [LongAPI]
variable {L : Ledger N}

private lemma ring_near (book : booked N) (ht : t ∈ N.interval)
    {x : Hy (State e.θ)} (hx : Rich N x 2100) (hs : Ev (x.slots = 0))
    {d : Hy ℝ} (hd : Ev (0 < d)) (poly : 1 ≲[N.poly] d)
    (blank : ∀ q : Hy (V 3), Halo N (tx t q) → Ev (tx t q ∈ bandAt N d) →
      Ev (atQ x.pair q = 0)) :
    Parity N.poly (L.pay t x) 0 := by
  have g := stage book
  obtain ⟨s, hs', b⟩ := exists_set_of_near (l := 𝓝 (sp (N.src t)))
    (fun q => tx t q ∈ bandAt N d → atQ x.pair q = 0)
    (fun q hq => ev_imp.mpr (blank q ((Halo.slice g).mpr hq)))
  have n : (s ∩ {q | ‖q‖ ≤ 0.3}) ∈ 𝓝 (sp (N.src t)) :=
    inter_mem hs' (continuous_norm.continuousAt (ge_mem_nhds
      ((small g (x := N.src t)
        (lt_trans (g.src_cap t) (by norm_num : (-2:ℝ) < -1))).trans_lt (by norm_num))))
  obtain ⟨U, hU, o, mem⟩ := mem_nhds_iff.mp n
  obtain ⟨V, v, c, hV⟩ := exists_mem_nhds_isClosed_subset (o.mem_nhds mem)
  obtain ⟨a, p, cd, -, one, zero⟩ := shield c o hV (fun _ h => (hU h).2)
  let y : Hy (State e.θ) := free e (mask a x.pair)
  have cl := clear_pair (m := e.θ.S+2000) hx.raw_pair (by unfold J; push_cast; linarith)
  have hy : Rich N y 2000 := rich_free ((cl.mask (regular_fixed p cd)).pay le_rfl)
  have e₁ : Parity N.poly (L.pay t x) (L.pay t y) := by
    apply L.diff
    refine L.halo g ht (raw_v.sub (hx.cut (by decide)) (hy.cut (by decide))) ?_ ?_
    · exact hs.mono fun e => sub_eq_zero.mpr e
    intro q hq _
    filter_upwards [((Halo.slice g).mp hq).ev v] with i qv
    apply splitQ
    change atQ x.pair q - atQ (mask a x.pair) q = 0
    rw [maskQ, one _ qv, one_smul, sub_self]
  apply e₁.trans
  refine ring book L ht hy hd poly ?_
  filter_upwards [b] with i b
  refine ⟨rfl, fun q hq => ?_⟩
  apply splitQ
  change atQ (mask a x.pair) q = 0
  rw [maskQ]
  by_cases z : a q = 0
  · rw [z, zero_smul]
  have size : ‖q‖ ≤ 0.25 := by simpa using small g hq.1
  rw [b q (hU (zero q (size.trans (by norm_num)) z)).1 hq, smul_zero]

/-- Longitudinal height above a lower barrier. -/
@[expose] public def gap (N : Theater e) (x : Hy (V 4)) : Hy ℝ :=
  N.view.v x - N.view.ρ x * (N.rim.lo - 1)

private lemma buffered (book : booked N) (ht : t ∈ N.interval)
    {x : Hy (State e.θ)} (hx : Rich N x 2200) (hs : Ev (x.slots = 0))
    {r : Hy ℝ} (hr : Ev (0 < r)) (inf : r ≺ 1) (poly : 1 ≲[N.poly] r)
    (blank : ∀ q : Hy (V 3), Halo N (tx t q) → Ev (gap N (tx t q) < r) → Ev (atQ x.pair q = 0)) :
    Parity N.poly (L.pay t x) 0 := by
  have g := stage book
  obtain ⟨a, annulus, reg⟩ := circles g t (e.θ.S+2100)
  let n : Hy ℕ := ⌊(r^2)⁻¹⌋₊
  let d : Hy (ℕ → ℝ) := fun i => r^2 * (i + 1)
  let y : Hy (ℕ → State e.θ) := fun i => free e (mask (a (d i)) x.pair)
  have pos (i : Hy ℕ) : Ev (0 < d i) := hr.mono fun hr => by unfold d; positivity
  have len : Nat.cast n ≲[N.poly] 1 := by
    have le : Ev (0 ≤ (n:ℝ) ∧ (n:ℝ) ≤ (r^2)⁻¹) :=
      .of_forall (by intro; exact ⟨by positivity, Nat.floor_le (by positivity)⟩)
    ugrow [poly, le.left, le.right]
  have size (i : Hy ℕ) (hi : Ev (i ≤ n)) : d i ≐[N.poly] 1 := by
    unfold d
    ugrow [poly, inf, len, (show Ev (0 ≤ (i:ℝ)) from .of_forall (Nat.cast_nonneg _)),
      show Ev ((i:ℝ) ≤ n) from hi.mono Nat.cast_le.mpr]
  have rich (i : Hy ℕ) (hi : Ev (i ≤ n)) : Rich N (y i) 2100 := by
    refine rich_free ((Clear.mask ?_ (reg _ (pos i) (size i hi))).pay le_rfl)
    exact clear_pair hx.raw_pair (by unfold J; push_cast; linarith)
  have under (q : Hy (V 3)) (hq : Halo N (tx t q)) :
      Ev ((gap N (tx t q) < r → atQ x.pair q = 0) ∧ 0 ≤ N.view.ρ (tx t q)) :=
    ev_and.mpr ⟨ev_imp.mpr (blank q hq),
      (here g hq).mono fun h => h.2 ▸ g.built.core_valid.weights.rho_nonneg _⟩
  have last : Parity N.poly (L.pay t x) (L.pay t (y n)) := by
    apply L.diff
    refine L.halo g ht (raw_v.sub (hx.cut (by decide))
      ((rich n (.of_forall le_rfl)).cut (by decide))) (hs.mono fun e => sub_eq_zero.mpr e) ?_
    intro q hq _
    filter_upwards [hr, here g hq, annulus, pos n, (hq.rho g).ev_lt (.const _) one_pos] with i hr h a' pos small
    have large : 1 < d n :=
      (inv_lt_iff_one_lt_mul₀' (sq_pos_of_pos hr)).mp (Nat.lt_floor_add_one _)
    apply splitQ
    change atQ x.pair q - atQ (mask (a (d n)) x.pair) q = 0
    rw [maskQ, (a' _ pos q h.1).1 (by rw [h.2]; exact small.le.trans large.le), one_smul, sub_self]
  have first : Parity N.poly (L.pay t (y 0)) 0 := by
    refine L.halo g ht ((rich 0 (.of_forall (Nat.zero_le _))).cut (by decide)) (.of_forall rfl) ?_
    intro q hq hw
    let c := N.rim.hi - (N.rim.lo - 1)
    have tiny : Ev (|c| * (2 * d 0) ≤ r) := by unfold d; norm_num; ugrow [inf, hr]
    filter_upwards [here g hq, hq.small g, annulus, pos 0, hw, under q hq, tiny] with i h small a' pos hw hz tiny
    apply splitQ
    change atQ (mask (a (d 0)) x.pair) q = 0
    rw [maskQ]
    rcases le_total (2 * d 0) (angle N t q) with e|e
    · rw [(a' _ pos q h.1).2 e, zero_smul]
    rw [hz.1, smul_zero]
    rw [h.2] at e
    have lt := ((N.rim.mem_D ..).mp hw).2 small
    have cost := (mul_le_mul (le_abs_self c) e hz.2 (abs_nonneg _)).trans tiny
    unfold c at cost; unfold gap
    linarith only [lt, cost, mul_nonneg hz.2 (Real.rpow_nonneg hz.2 N.rim.δ)]
  refine last.trans ((chain (fun i => L.pay t (y i)) len ?_).trans first)
  intro j hj
  have hj' := hj.mono fun e => e.le
  apply L.diff
  refine ring_near book ht (raw_v.sub (rich (j+1) hj) (rich j hj')) ?_
    (pos j) (size j hj').2 ?_
  · exact .of_forall (by intro; exact sub_self 0)
  intro q hq hw
  filter_upwards [hr, here g hq, hq.small g, annulus, pos j, pos (j+1), hw, under q hq] with
    i hr h small a' pos pos' hw hz
  change atQ (mask (a (d (j+1))) x.pair) q - atQ (mask (a (d j)) x.pair) q = 0
  rw [maskQ, maskQ]
  obtain ⟨one, zero⟩ := a' _ pos q h.1
  obtain ⟨one', zero'⟩ := a' _ pos' q h.1
  have lower : d j ≤ d (j+1) := by unfold d; gcongr; omega
  by_cases lo : angle N t q ≤ d j
  · rw [one lo, one' (lo.trans lower), sub_self]
  by_cases hi : 2 * d (j+1) ≤ angle N t q
  · rw [zero' hi, zero ((by gcongr : 2 * d j ≤ 2 * d (j+1)).trans hi), sub_self]
  rw [hz.1, smul_zero, smul_zero, sub_self]
  rw [h.2] at lo hi
  have lt := hw.2 small
  have upper : 2 * d (j+1) ≤ 4 * d j := by
    unfold d; push_cast
    linarith only [mul_nonneg (sq_nonneg r) (Nat.cast_nonneg (α := ℝ) j)]
  rw [N.rim.bar_ring _ _ pos (le_of_not_ge lo) ((le_of_not_ge hi).trans upper)] at lt
  unfold gap
  linarith only [lt, hz.2, mul_nonneg hz.2 (Real.rpow_nonneg hz.2 N.rim.δ), hr]

/-- **Excision.** States with slot zero whose wave data vanish below
a lower sector, locally at the source, have negligible price. -/
public theorem excise (book : booked N) (ht : t ∈ N.interval)
    {x : Hy (State e.θ)} (hx : Rich N x 2300) (hs : Ev (x.slots = 0))
    (blank : ∀ q : Hy (V 3), Halo N (tx t q) → Ev (gap N (tx t q) < 0) →
      Ev (x.pair.1 q = 0 ∧ x.pair.2 q = 0)) :
    Parity N.poly (L.pay t x) 0 := by
  have g := stage book
  let v : Hy (ℝ → V 3) := fun r => tx (-(N.slot t).c * r) 0
  let y : Hy (ℝ → State e.θ) := fun r =>
    ((fun q => x.pair.1 (v r + q), fun q => x.pair.2 (v r + q)), x.slots)
  have speed (r : Hy ℝ) : ‖v r‖ ≲ r := by
    have c := ((seat g (.const t)).map_nhds
      (Frame.Slot.contDiff_c (k := 0)).continuous.continuousAt).norm.ev_lt (.const _) (lt_add_one _)
    unfold v
    simp only [norm_tx, norm_zero, Real.norm_eq_abs]
    simp only [Real.norm_eq_abs] at c
    simp only [show ∀ x : ℝ, max |x| 0 = |x| from fun x => max_eq_left (abs_nonneg x)]
    ugrow [c]
  obtain ⟨a, b⟩ := clear_pair (m := e.θ.S+2200) hx.raw_pair
    (by unfold J; push_cast; linarith)
  obtain ⟨r, tiny, paid⟩ := spill (fun r => L.pay t (y r)) (N := N) (by
    intro r hr inf poly
    apply buffered book ht (x := y r) _ hs hr inf poly
    · intro q hq hw
      have small : Near (𝓝 0) (v r) := by
        rw [near_nhds_iff]; simp only [dist_zero_right]; ugrow [speed r, inf]
      have near : Halo N (tx t (v r + q)) := by
        rw [Halo.slice g] at hq ⊢
        simpa using small.add hq
      refine (blank _ near ?_).mono (fun h => Prod.ext h.1 h.2)
      filter_upwards [hq.coord g, near.coord g, g.slot_ok, hw] with i eq eq' ok hw
      have diff : gap N (tx t (v r + q)) = gap N (tx t q) - r := by
        simp only [gap, View.v, View.ρ]
        rw [eq', eq]
        simp only [sp_tx, tx_zero, v, Frame.Slot.inv, sp_add, Pi.add_apply, zero_add]
        rw [show ∀ z p, (- (N.slot t).c * r + z - p) / (N.slot t).c =
          (z-p) / (N.slot t).c - r from by
            intros; field_simp [(ok t).c_pos.ne']; ring]
        exact sub_right_comm ..
      rw [diff]; exact sub_neg.mpr hw
    · refine raw_intro ?_ hx.raw_slots
      exact Clear.pay ⟨a.shift (v r), b.shift (v r)⟩ le_rfl)
  apply Parity.trans _ paid
  apply Parity.symm
  apply L.tiny ht
  have move : ‖v r‖ ≺[N.poly] 1 := by ugrow [speed r, tiny]
  refine raw_intro (pair_budget.mpr
    ⟨a.tiny ?_ ?_ move, b.tiny ?_ ?_ move⟩) ?_
  rotate_left 4
  · change ‖x.slots - x.slots‖ ≺₀[N.poly] 1
    simp only [sub_self, norm_zero]; ugrow []
  all_goals unfold J; push_cast; linarith

end
end Stab.Laser.Dual.Source

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
