module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Voices
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Endpoint.MotionOfInsertionOperators
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Endpoint

open Analysis.AsymptoticField HarmonicTransfer MaterialKernel Observer ChronologicalExpansion Filter
open Set Metric
open SensingAperture hiding buffer Sol center
open scoped FastNormed FastCol FastMatrix
open scoped Matrix Matrix.Norms.Elementwise Topology

variable [Scale] [Params]

open State Deletion

/-! ## Regular families -/

/-- Regular state family. -/
structure RegularStates {α : Type} {α₀ : ℕ → Type} [Model α α₀] (X : α → State)
    (S : Set α) : Prop where
  lantern : Lantern (packet ∘ X) S
  ni : NearlyInternalOn (report ∘ X) S

namespace RegularStates

variable {α : Type} {α₀ : ℕ → Type} [Model α α₀] {S : Set α} {X Y : α → State}
  {f : α → Flame}

lemma add (hx : RegularStates X S) (hy : RegularStates Y S) :
    RegularStates (X + Y) S :=
  ⟨hx.lantern.add hy.lantern, hx.ni.add hy.ni⟩

lemma lie (hx : RegularStates X S) (hf : Smoke f S) :
    RegularStates (fun i => L (f i) • X i) S :=
  ⟨(hx.lantern.burn hf).congr (fun _ hi => packet_L (hf.gas hi) _), .const 0⟩

lemma act [FarApart] (tx : Prop) (hx : RegularStates X S) (hf : Smoke f S) :
    RegularStates (fun i => U tx (f i) • X i) S := by
  by_cases h : tx
  · rw [emitting h]
    exact ⟨.zero, (ni_send hf hx.lantern).congr (fun _ hi => report_sending (hf.gas hi) _)⟩
  · rw [receiving h]
    exact hx.lie hf

end RegularStates

namespace Run

variable {C : SimultaneousObservation.Params} {I : ℕ → Type}

omit [Scale] in
lemma weight_le [FarApart] : weight ≤ gauge := by trop []

/-! ## Measurement -/

/-- Hardware for measurements indexed by markers `i`. -/
structure Sensor (d : Run C) (tx : Prop) (z : Ultra I → AsymptoticVector3) where
  pkt : Ultra I → 𝓡 → Flame
  meter : Ultra I → 𝓡 → State →ₗ[𝓡] Pair

namespace Sensor

variable {d : Run C} {tx : Prop} {z : Ultra I → AsymptoticVector3}
  (s : Sensor d tx z) (i : Ultra I)

open Classical in
/-- Inject packet into state space with zero report. -/
def state (t : 𝓡) : State :=
  (if h : Lit (s.pkt i t) then ⟨s.pkt i t, h⟩ else 0, 0)

/-- Meter reading after applying an operator to the state. -/
def observe (t : 𝓡) : Op →ₗ[𝓡] Pair where
  toFun g := d.c.H • s.meter i t (g • s.state i t)
  map_add' _ _ := by rw [add_smul, map_add, smul_add]
  map_smul' _ _ := by rw [smul_assoc, map_smul, smul_comm, RingHom.id_apply]

variable [FarApart]

/-- Single insertion reading. -/
def voice : Voice :=
  fun t => (s.observe i t).comp (d.ins (z i) (U tx) t)

/-- Mixed measurement of double insertion (viscosity included). -/
def double (q : Mixer) (t : 𝓡) : Two :=
  (d.two (z i) L (U tx) t).compr₂ (d.r.γ • (q.comp (s.observe i t)))

lemma double_eq (q t v w) :
    s.double i q t v w = d.r.γ • q (s.observe i t (d.two (z i) L (U tx) t v w)) := rfl

lemma mix_eq (q t v) :
    (s.voice i).mix q t v = q (s.observe i t (d.ins (z i) (U tx) t v)) := rfl

lemma rate_eq (q t v) :
    heatRate d.m (s.double i q t) v t =
      q (s.observe i t (d.rate (z i) L (U tx) t v)) := by
  simp only [heatRate, double_eq, rate, map_smul, map_sum, Finset.smul_sum]

open Function (uncurry)

/-- Assumptions matching the two sides in the anchor record. -/
structure Ready : Prop extends d.OK where
  domain (i : Ultra I) : z i ∈ a.domain
  ni_loc : NearlyInternal z
  family : Lantern (uncurry s.pkt) (univ ×ˢ times)
  price : ∀ i, ∀ t ∈ times, Price gauge (s.pkt i t) (Q 1)
  cost : ∀ i, ∀ t ∈ times, ∀ x, dm weight (s.meter i t x) ≤ Q 1 * ‖x‖
  step (i : Ultra I) (t t') : Step t t' → ∃ T, Ride d.c d.l d.r.γ (z i) t t' T ∧
    s.pkt i t' = T (s.pkt i t) ∧
    (∀ x y, Carries T x y → s.meter i t' y = s.meter i t x)
  ni {α : Type} {α₀ : ℕ → Type} [Model α α₀] {S : Set α}
      {i : α → Ultra I} {t : α → 𝓡} {X} :
    NearlyInternalOn i S → NearlyInternalOn t S → MapsTo t S times → RegularStates X S →
    NearlyInternalOn (fun u => s.meter (i u) (t u) (X u)) S

namespace Ready
variable {s} (h : s.Ready) {t t' : 𝓡} {v w : Velocity} {M N : ℝ}
include h

lemma station : d.Station (z i) := ⟨h.toOK, h.domain i⟩

lemma lit (ht : t ∈ times) : Lit (s.pkt i t) :=
  h.family.lit (i := (i, t)) ⟨trivial, ht⟩

lemma pkt_eq (ht : t ∈ times) : packet (s.state i t) = s.pkt i t := by
  rewrite [state, dite_eq_left (h.lit i ht)]
  rfl

lemma state_norm (ht : t ∈ times) : ‖s.state i t‖ ≤ Q 1 := by
  have p := h.price i t ht
  rw [← h.pkt_eq i ht] at p
  exact State.le (p.mono_weight weight_le) ((dm_zero weight).trans_le p.nonneg)

lemma bound (ht : t ∈ times) (ht' : t' ∈ times) (g : Op) :
    dm weight (d.c.H • s.meter i t' (g • s.state i t)) ≤ SensingAperture.V (-0.6666) * ‖g‖ := by
  rw [dm_smul]
  trop [h.cost i t' ht' (g • s.state i t), g.bound (s.state i t), h.state_norm i ht,
    h.caps.upper]

lemma loc (hv : BallJet (z i) grain v M) (ht : t ∈ d.m.I) :
    dm weight (s.voice i t v) ≤ feeI * M :=
  let ht := h.inTimes ht
  (h.bound i ht ht (d.ins (z i) (U tx) t v)).trans (by
    trop [(h.station i).bound_ins ht (compatible tx).cheap hv, hv.nonneg])

/-! ### Nearly-internality -/

section
variable {α : Type} {α₀ : ℕ → Type} [Model α α₀] {S : Set α}
  {j : α → Ultra I} {τ : α → 𝓡}
  (nj : NearlyInternalOn j S) (nt : NearlyInternalOn τ S) (ht : MapsTo τ S times)
include nj nt ht

lemma regular : RegularStates (fun u => s.state (j u) (τ u)) S :=
  ⟨(h.family.comp (nj.prod nt) (fun _ hu => ⟨trivial, ht hu⟩)).congr
    (fun _ hu => h.pkt_eq _ (ht hu)),
    .const 0⟩

lemma observed {g : α → Op}
    (hg : RegularStates (fun u => g u • s.state (j u) (τ u)) S) :
    NearlyInternalOn (fun u => s.observe (j u) (τ u) (g u)) S :=
  (NearlyInternalOn.const _).smul (h.ni nj nt ht hg)

omit ht in
lemma ni_voice (maps : MapsTo τ S d.m.I)
    {x b f} (hb : grain ≤ b) (hz : MapsTo (z ∘ j) S (closedBall x b))
    (hf : Tests S x b f) : NearlyInternalOn (fun u => s.voice (j u) (τ u) (f u)) S := by
  rw [h.interval] at maps
  exact h.observed nj nt maps ((h.regular nj nt maps).act tx
    (h.smoke (h.ni_loc.after nj) nt (fun _ _ => h.domain _) maps hb hz hf))

end

omit h in
lemma fixed {x} (hv : BallJet x (wide a) v M) (S : Set 𝓡) :
    Tests S x (wide a) (fun _ => v) :=
  ⟨hv.reg.ni.comp NearlyInternalOn.id.snd (fun _ hu => hu.2), M, fun _ _ => hv⟩

lemma fixed_smoke (hv : BallJet (z i) (wide a) v M) :
    Smoke (fun t => d.readLin (z i) t v) times :=
  h.smoke (.const (z i)) .id (fun _ _ => h.domain _) (mapsTo_id _) grain_wide
    (fun _ _ => center vpos) (fixed hv _)

lemma ni_double (hv : BallJet (z i) (wide a) v M) (hw : BallJet (z i) (wide a) w N)
    (q : Mixer) : NearlyInternalOn (fun t => s.double i q t v w) times := by
  have x := h.regular (.const i) .id (mapsTo_id _)
  have j := h.fixed_smoke i hv
  have k := h.fixed_smoke i hw
  simp only [double_eq]
  refine (NearlyInternalOn.const _).smul ((h.observed (.const i) .id (mapsTo_id _) ?_).linear q)
  simp only [two_eq, chord_eq, add_smul, mul_smul]
  exact ((x.lie j).act tx k).add ((x.act tx k).lie j)

/-! ### Increments -/

section
variable {q : Mixer} {c : ℝ} (bq : Cost q c)
include bq

lemma mix_bound (ht : t ∈ times) (ht' : t' ∈ times) (g : Op) :
    ‖q (d.c.H • s.meter i t' (g • s.state i t))‖ ≤ SensingAperture.V (-0.6663) * c * ‖g‖ :=
  (bq.bound _).trans (by trop [h.bound i ht ht' g, bq.nonneg])

lemma double_bound (ht : t ∈ times) (hv : BallJet (z i) grain v M) (hw : BallJet (z i) grain w N) :
    ‖s.double i q t v w‖ ≤ SensingAperture.V (-1.329) * c * M * N := by
  rw [double_eq, norm_smul]
  refine (mul_le_mul_of_nonneg_left
    (h.mix_bound i bq ht ht (d.two (z i) L (U tx) t v w)) (norm_nonneg _)).trans ?_
  trop [h.anchor.gamma, (h.station i).bound_two ht (compatible tx) hv hw,
    hv.nonneg, hw.nonneg, bq.nonneg]

/-- Operator observation increments estimated by defects. -/
lemma transfer (st : Step t t') (tiny : ‖t' - t‖ ≤ stepSize a) :
    ∃ P, d.RideOp (z i) L t t' P ∧ ∀ g g',
      ‖q (s.observe i t' g') - q (s.observe i t g)‖ ≤
        SensingAperture.V (-0.6663) * c * ‖defect P g g'‖ := by
  obtain ⟨T, r, e, f⟩ := h.step i t t' st
  obtain ⟨P, rp, hp⟩ := (h.station i).op_of_ride st tiny r
  have carry : s.state i t' = P • s.state i t := by
    apply State.ext
    · rw [(hp _).1, h.pkt_eq i st.1, h.pkt_eq i st.2.1, e]
    · exact (hp (s.state i t)).2.symm
  refine ⟨P, rp, fun g g' => ?_⟩
  -- Transport forward for the packet and dual for the meter.
  have shift :
      d.c.H • s.meter i t' (defect P g g' • s.state i t) =
        s.observe i t' g' - s.observe i t g := by
    rewrite [defect, sub_smul, mul_smul, mul_smul, map_sub, f _ _ (hp _),
      ← carry, smul_sub]
    rfl
  rw [← map_sub, ← shift]
  exact h.mix_bound i bq st.1 st.2.1 _

variable (hv : BallJet (z i) (wide a) v M) (sv : tx → Sol a (z i) v)
include hv sv

local notation "B" => s.double i q

/-- Double readings freeze particularly well (for locally solenoidal
tests in the source case). Think second order after including γ:
with roughly γ/H budget for such a reading, its change costs on
the order of (γ/H)² instead (we ask only for V(-2.5) times costs). -/
lemma freeze (hw : BallJet (z i) (wide a) w N) (sw : tx → Sol a (z i) w)
    (ht : t ∈ times) : ‖B t v w - B d.m.star v w‖ ≤ SensingAperture.V (-2.5) * c * M * N := by
  have sub := ordConnected_Icc.uIcc_subset h.star ht
  refine telescope (a := a) (f := fun x => B x v w) ((h.ni_double i hv hw q).mono sub)
    (h.venue.short h.controls.star (h.inI ht)) (fun _ hx _ hy small => ?_)
  have st : Step _ _ := ⟨sub hx, sub hy, small.le, small.slab⟩
  obtain ⟨P, r, step⟩ := h.transfer i bq st small.small
  have err := (h.station i).defect_two r (compatible tx) hv sv (compatible_L tx) hw sw
  rewrite [double_eq, double_eq, ← smul_sub, norm_smul]
  refine (mul_le_mul_of_nonneg_left (step _ _) (norm_nonneg _)).trans ?_
  trop [err, h.anchor.gamma, bq.nonneg, hv.nonneg, hw.nonneg]

/-- Can anchor the double reading in the rate expression. Since the
noise fields (hence both test arguments of B) move with t, here
we use that freezing applies with fixed arbitrary test arguments. -/
lemma rate_freeze (ht : t ∈ times) :
    ‖heatRate d.m (B t) v t - heatRate d.m (B d.m.star) v t‖ ≤ SensingAperture.V (-2.34) * c * M := by
  have hm := hv.nonneg
  rw [heatRate, heatRate, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by trop [hm, bq.nonneg])
    fun k _ => ?_
  have st := h.station i
  have j := st.test_b ht k
  have sb := h.venue.sol_b (x := z i) (t := t) k
  have frozen := h.freeze i bq j (fun _ => sb) (st.test_br ht hv k)
    (fun h => (sv h).bracket sb hv.reg j.reg) ht
  exact frozen.trans (by trop [hm, bq.nonneg])

/-- Before freezing the rate. -/
lemma increment (st : Step t t') (tiny : ‖t' - t‖ ≤ stepSize a) :
    ‖(s.voice i).mix q t' v - (s.voice i).mix q t v - (t' - t) • heatRate d.m (B t) v t‖ ≤
      stepSize a * (SensingAperture.V (-2.34) * c * M) := by
  obtain ⟨P, r, step⟩ := h.transfer i bq st tiny
  rewrite [mix_eq, mix_eq, sub_sub, rate_eq, ← map_smul, ← map_smul, ← map_add, ← map_add]
  exact (step _ _).trans (by
    trop [(h.station i).compare r (compatible tx) hv sv, hv.nonneg, bq.nonneg])

lemma evolves :
    Evolves a d.m (fun t => (s.voice i).mix q t v) (heatRate d.m (B d.m.star) v)
      (SensingAperture.V (-2.34) * c * M) where
  ni := (h.ni_voice (.const i) .id (mapsTo_id _) grain_wide
    (fun _ _ => center vpos) (fixed hv _)).linear q
  step {t t'} ht ht' tiny := by
    have st : Step t t' := ⟨h.inTimes ht, h.inTimes ht', tiny.le, tiny.slab⟩
    refine um_trans (h.increment i bq hv sv st tiny.small) ?_
    rw [← smul_sub]
    exact norm_smul_le_of_le tiny.small (h.rate_freeze i bq hv sv st.1)

end

/-! ### Both modes -/

omit h in
lemma silent_ins (htx : tx) :
    d.ins (z i) L t v * d.ins (z i) (U tx) t w = 0 := by
  rewrite [emitting htx]
  exact silent _ _

/-- All mixes admissible as probes. -/
lemma follows : Follows d tx (z i) (s.voice i) := by
  intro q c cost
  refine ⟨s.double i q d.m.star, {
    nonneg := cost.nonneg
    loc := ?_
    bound j k := h.double_bound i cost h.star
      (j.shrink grain_pos grain_fine) (k.shrink grain_pos grain_fine)
    evolves := h.evolves i cost
    symm := ?_
    source := ?_
  }⟩
  · intro u _ j
    refine (cost.bound (s.voice i d.m.star u)).trans ?_
    trop [h.loc i (j.shrink grain_pos grain_fine) h.controls.star, j.nonneg, cost.nonneg]
  · -- Symmetry for receiver since U=L.
    intro hr u u'
    rw [double_eq, double_eq, receiving hr, two_eq, two_eq, chord_eq, chord_eq, add_comm]
  · -- Source rule: here L kills the image of U, so double insertion
    -- (anticommutator of U and L) is also their commutator.
    intro u u' _ _ ht j k su su'
    rewrite [double_eq, two_eq, mix_eq, ← (h.station i).comm_ins h.star (compatible tx)
      k j (fun _ => su') (fun _ => su), Ring.lie_def, chord_eq]
    rw [silent_ins i ht, add_zero, sub_zero]

end Ready
end Sensor

variable [FarApart]

/-! ## Actual probes -/

variable (d : Run C)

open Classical in
def receivers : Sensor d False d.c.rx where
  pkt := d.r.rx
  meter i t :=
    if h : Lens (d.r.ell i t) then -(h.linearMap.comp (LinearMap.fst ..)) else 0

def sources : Sensor d True d.c.tx where
  pkt := d.r.tx
  meter _ _ := report

def readings : Voices C := ⟨(d.receivers.voice ·), (d.sources.voice ·)⟩

namespace OK

variable {d} (h : d.OK) (i : Ultra C.Row) (j : Ultra C.ColIx)
  {t : 𝓡} {v : Velocity} {N : ℝ}
include h

set_option backward.isDefEq.respectTransparency false in
lemma meter_eq (ht : t ∈ times) (x) :
    d.receivers.meter i t x = -d.r.ell i t (packet x) := by
  simp only [receivers, dite_eq_left (h.anchor.lens i t ht)]
  rfl

lemma ready_rx : d.receivers.Ready where
  toOK := h
  domain := h.caps.domain_rx
  ni_loc := h.caps.ni_rx
  family := h.anchor.rx
  price := h.anchor.rx_price
  cost i t ht x := by
    rw [h.meter_eq i ht, dm_neg]
    exact (h.anchor.fee i t ht).lower (h.anchor.lens i t ht)
      (Real.exp_pos _) weight_le x.lit x.cost
  step i t t' st := by
    obtain ⟨T, r, e, f⟩ := h.anchor.rx_step i t t' st
    refine ⟨T, r, e, fun x y carry => ?_⟩
    rw [h.meter_eq i st.2.1, h.meter_eq i st.1, carry.1, f _ x.lit]
  ni ni nt ht hx :=
    (h.anchor.vista (ni.prod nt) (fun _ hu => ⟨trivial, ht hu⟩) hx.lantern).neg.congr
      fun _ hu => h.meter_eq _ (ht hu) _

lemma ready_tx : d.sources.Ready where
  toOK := h
  domain := h.caps.domain_tx
  ni_loc := h.caps.ni_tx
  family := h.anchor.tx
  price := h.anchor.tx_price
  cost _ _ _ x := x.dm_le.trans (by trop [])
  step j t t' st := by
    obtain ⟨T, r, e⟩ := h.anchor.tx_step j t t' st
    exact ⟨T, r, e, fun _ _ carry => carry.2⟩
  ni _ _ _ hx := hx.ni

lemma formula_rx (ht : t ∈ times) (hv : BallJet (d.c.rx i) grain v N) :
    d.readings.rx i t v = d.c.H • play (d.r.ell i t) (d.r.rx i t) (d.read (d.c.rx i) t v) := by
  change d.c.H • d.receivers.meter i t
    (d.ins _ (U False) t v • d.receivers.state i t) = _
  rewrite [h.meter_eq i ht, ← (h.anchor.lens i t ht).neg (State.lit _),
    (h.rx i).ins_eq ht _ hv, receiving not_false, packet_L ((h.rx i).gas ht hv),
    h.ready_rx.pkt_eq i ht]
  rfl

lemma formula_tx (ht : t ∈ times) (hv : BallJet (d.c.tx j) grain v N) :
    d.readings.tx j t v = d.c.H • send (d.read (d.c.tx j) t v) (d.r.tx j t) := by
  change d.c.H • report (d.ins _ (U True) t v • d.sources.state j t) = _
  rewrite [(h.tx j).ins_eq ht _ hv, emitting trivial, report_sending ((h.tx j).gas ht hv),
    h.ready_tx.pkt_eq j ht]
  rfl

lemma actual : Actual d d.readings :=
  ⟨fun i _ ht _ _ hv => h.formula_rx i (h.inTimes ht) hv,
    fun j _ ht _ _ hv => h.formula_tx j (h.inTimes ht) hv⟩

/-- Constant tests transform by a constant matrix at star. This lets
us transfer the triple rank estimate of the anchor to the voices. -/
lemma rank {p : Fin 3 → Voice} (g : Fin 3 → AsymptoticVector3 → 𝓡)
    (r : ∀ x, ‖x‖ ≤ Q 1 * ‖fun k => g k x‖) (x)
    (e : ∀ k, (p k d.m.star (fun _ => x)).1 = d.c.H • g k (d.c.lin⁻¹ *ᵥ x)) :
    ‖x‖ ≤ feeI * ‖fun k => (p k d.m.star (fun _ => x)).1‖ := by
  rw [funext e, ← Pi.smul_def, norm_smul]
  conv_lhs => rw [← mulVec_inv _ h.caps.unit_lin x]
  trop [h.caps.lin_bound, r (d.c.lin⁻¹ *ᵥ x)]

lemma dynamics : Dynamics d d.readings where
  rx := {
    loc := fun i _ _ hv _ => h.ready_rx.loc i hv
    ni := h.ready_rx.ni_voice
    rank I hI x := by
      refine h.rank (p := fun k => d.readings.rx (I k)) _ (h.anchor.rx_rank I hI) x (fun k => ?_)
      rewrite [h.formula_rx _ h.star (.const grain_pos x), (h.rx _).read_star, h.mirrors.star]
      rfl
  }
  tx := {
    loc := fun j _ _ hv _ => h.ready_tx.loc j hv
    ni := h.ready_tx.ni_voice
    rank I hI x := by
      refine h.rank (p := fun k => d.readings.tx (I k)) _ (h.anchor.tx_rank I hI) x (fun k => ?_)
      rewrite [h.formula_tx _ h.star (.const grain_pos x), (h.tx _).read_star, Prod.smul_fst, send]
      have hx : Lit (d.r.tx (I k) d.m.star) := h.ready_tx.lit _ h.star
      exact congrArg (d.c.H • ·)
        ((source_const hx.stem _).trans (by rw [h.mirrors.star]; rfl))
  }
  receiver i := h.ready_rx.follows i
  source j := h.ready_tx.follows j

end OK
end Run

/-- Existence of source and receiver voices with the required dynamics. -/
public theorem voices [FarApart] {C} {d : Run C} (h : d.OK) :
    ∃ p, Actual d p ∧ Dynamics d p :=
  ⟨_, h.actual, h.dynamics⟩

end StableCascade.Endpoint

end

end OAI.MathematicalPhysics.NavierStokes
