module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Stage.Reduction
public import OAI.Analysis.AsymptoticField.MotionOperators
import OAI.Analysis.AsymptoticField.Integral

/-! # Sensor integration by parts

Two jobs:

* Low component: read the particular tilt as an offset
  `lowRead` cheaply priceable via reduced velocity & reduced sensor.
  By low beat cancellation this offset makes no contribution after
  pooling branches unmarked (`kill`).
* Day: read `sight` by the reduced sensor. Together with the offset
  and signal, up to tiny errors this gives the same excitation (`excitation`).

Both comparisons are needed only on labels of a live actor, and the
day one only on-mark. Key lemmas:

* `Booth.Flat.tangent`: tilt evolution modulo symmetric, in
  vacuum. Uses a Hessian term (`Mechanics.bend`) that's there
  symmetric (vacuum on a spatial neighborhood). Also, tilt
  is trace free anywhere in the slab.
* `sensor`: temporal IBP form of stress reduction on the sensing
  side. The tilt is paired only with **reduced** stress, plus an
  endpoint term. There is a remainder involving momentum gradient
  (rather than the velocity gradient, thanks to symmetry), but it
  sees the same temporal guard as the reduced stress.
* Guard localization (`outside_guard`) by column support of reduction
  (`Natural.zero_at`); under this guard
  we have good control of the discrepancy of displacements and
  even the full momentum gradients.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw.Stage

open Analysis.AsymptoticField Set Relay Filter Topology
open scoped Interval FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

open Matrix

/-! ## Tilt equation -/

namespace Mechanics

variable {b : Board} {g : Vie} (hb : b.OK) (hg : g.OK b)
variable {p : Event} (hp : p ∈ b.dom)
include hb hg hp

/-- Hessian term: derivative of strain in a physical direction. -/
def bend (g : Vie) (p : Event) (v : AsymptoticVector3) :=
  dirDerivWithin univ (0, (g.F p)⁻¹ *ᵥ v) g.A p

lemma bend_comm (v w : AsymptoticVector3) : bend g p v *ᵥ w = bend g p w *ᵥ v := by
  have t := hg.toTravel hb
  have he : g.A =ᶠ[𝓝 p] MovingDomain.jacY g.Y (MovingDomain.dot g.Y) :=
    (eventually_mem_set.mpr (t.nhds hp)).mono fun _ hq => (hg.strainY hb hq).symm
  have hy := t.regAt hp
  have h := t.reg_dot.regAt (t.nhds hp)
  unfold bend
  rw [← hg.frameY hp]
  have fy := t.det _ hp
  rw [MovingDomain.dirDerivWithin_congr he, MovingDomain.dirDerivWithin_congr he,
    MovingDomain.dirDerivWithin_jacY hy fy h, MovingDomain.dirDerivWithin_jacY hy fy h]
  simp only [sub_mulVec, ← mulVec_mulVec]
  rw [MovingDomain.jacY_mulVec (h.cd _), MovingDomain.jacY_mulVec (h.cd _),
    MovingDomain.jacY_mulVec (hy.cd (0, _)), MovingDomain.jacY_mulVec
      (hy.cd (0, _)), h.dirDerivWithin_comm, hy.dirDerivWithin_comm]

lemma bend_trace (v) : (bend g p v).trace = 0 := by
  have he : (fun p => (g.A p).trace) =ᶠ[𝓝 p] fun _ => 0 :=
    (eventually_mem_set.mpr (hb.isOpen.mem_nhds hp)).mono fun _ h => (hg.spot _ h).trace
  rw [bend, ← (hg.regA.regAt (hb.isOpen.mem_nhds hp)).cdr.dirDerivWithin_trace,
    MovingDomain.dirDerivWithin_congr he, dirDerivWithin_const]

lemma bend_sym (hv : slice g.B p.1 =ᶠ[𝓝 p.2] fun _ => 0) (v) :
    (bend g p v)ᵀ = bend g p v := by
  have h := hg.regA.regAt (hb.isOpen.mem_nhds hp)
  rw [bend, ← h.cdr.dirDerivWithin_transpose,
    ← h.transpose.dirDerivWithin_right, ← h.dirDerivWithin_right]
  exact MovingDomain.dirDerivWithin_congr (hv.mono fun _ e => sub_eq_zero.mp e) _

omit hb in
lemma jac_mulVec {f : VF} (hf : RegularAt f p) (v) :
    g.jac f p *ᵥ v = dirDerivWithin univ (0, (g.F p)⁻¹ *ᵥ v) f p := by
  rw [← hg.jacY hp, MovingDomain.jacY_mulVec hf, hg.frameY hp]

lemma dot_jac {f : VF} (hf : RegularAt f p) :
    dot (g.jac f) p = g.jac (dot f) p - g.jac f p * g.A p := by
  have he : g.jac f =ᶠ[𝓝 p] MovingDomain.jacY g.Y f := by
    filter_upwards [hb.isOpen.mem_nhds hp] with _ h
    exact (hg.jacY h f).symm
  exact (MovingDomain.dot_congr he).trans <| ((hg.toTravel hb).dot_jacY hf hp).trans (by
    rw [hg.jacY hp, hg.jacY hp, hg.strainY hb hp]; rfl)

lemma displacement {y v : VF} (hy : RegularAt y p) (hv : RegularAt v p)
    (he : dot y =ᶠ[𝓝 p] fun q => g.A q *ᵥ y q + v q) :
    dot (g.jac y) p =
      (bend g p (y p) + g.A p * g.jac y p + g.jac v p) - g.jac y p * g.A p := by
  rw [dot_jac hb hg hp hy]
  apply congrArg (· - _)
  suffices h : ∀ u, g.jac (dot y) p *ᵥ u =
      (bend g p (y p) + g.A p * g.jac y p + g.jac v p) *ᵥ u from
    ext_of_mulVec_single (fun _ => h _)
  intro u
  have hd : RegularAt (dot y) p := hy.cd _
  have ha := hg.regA.regAt (hb.isOpen.mem_nhds hp)
  rw [jac_mulVec hg hp hd, MovingDomain.dirDerivWithin_congr he,
    (ha.mulVec hy).cdr.dirDerivWithin_add hv.cdr, ha.cdr.dirDerivWithin_mulVec hy.cdr,
    add_mulVec, add_mulVec, bend_comm hb hg hp, ← mulVec_mulVec,
    jac_mulVec hg hp hy, jac_mulVec hg hp hv]
  rfl

end Mechanics

section
variable {M N K A : AsymptoticMatrix3}

lemma contract_bound {a b : ℝ} (hm : ‖M‖ ≤ a) (hn : ‖N‖ ≤ b) :
    ‖contract M N‖ ≤ a * b :=
  (norm_trace_ultra _).trans (norm_matMul_le_of_le (by simpa only [norm_transpose]) hn)

lemma transpose_contract (M N : AsymptoticMatrix3) :
    contract Mᵀ N = contract M Nᵀ := by
  rw [contract_comm M, contract, contract, transpose_transpose, transpose_transpose, trace_mul_comm]

lemma skew_contract (hk : Kᵀ = -K) (M) :
    contract K (skew M) = contract K M := by
  rw [skew, contract_smul, contract_sub, ← transpose_contract, hk,
    contract, contract, transpose_neg, neg_mul, trace_neg]
  ring

lemma skew_perp (hk : Kᵀ = -K) (hm : Mᵀ = M) : contract K M = 0 := by
  rw [← skew_contract hk, skew, hm, sub_self, smul_zero, contract_zero]

lemma commute (ha : Aᵀ = A) (K M) :
    contract (termR A K) M = contract K (A * M - M * A) := by
  rw [termR, contract, contract, transpose_sub, transpose_mul, transpose_mul,
    transpose_transpose, ha, sub_mul, mul_sub, trace_sub, trace_sub,
    mul_assoc, mul_assoc, trace_mul_comm A, mul_assoc]

end

/-- The vacuum tangent identity used at sensor times. It records
the displacement tilt evolution **only modulo symmetric**, in
terms of the momentum Jacobian. -/
structure Tangent (g : Vie) (p : Event) (m : VF) (M : Sq) : Prop where
  trace : (M p).trace = 0
  evolution : ∀ K, Kᵀ = -K →
    contract K (dot M p) =
      contract (termR (g.Av p) K) (M p) + contract K (g.jac m p)

section
variable [Params] {d : Stage} {p : Event} {w : Booth d}

namespace Booth
variable (l : OK d)
include l

lemma tilt (hp : p ∈ d.b.dom) :
    dot w.M p = Mechanics.bend d.g p (w.y p) +
      d.g.A p * w.M p + d.g.jac w.v p - w.M p * d.g.A p :=
  Mechanics.displacement l.board l.vie hp
    ((w.yr l).regAt (l.board.isOpen.mem_nhds hp)) (w.vr.regAt (l.board.isOpen.mem_nhds hp))
    ((eventually_mem_set.mpr (l.board.isOpen.mem_nhds hp)).mono fun _ h =>
      (Transport.displacement l.board l.vie (l.span l.enter) w.vr h).eqn)

omit l in
lemma M_start (x) : w.M (d.desk.start, x) = 0 :=
  jac_zero (.of_forall fun _ => Transport.offset_start)

variable [Projection] [NearlyInternal.ColKernelTheory]

lemma Flat.trace (h : w.Flat) (hp : p ∈ d.b.slab d.all) :
    (w.M p).trace = 0 := by
  obtain ⟨t, x⟩ := p
  have hd s (hs : s ∈ [[d.desk.start, t]]) :
      dot (fun q => (w.M q).trace) (s, x) = 0 := by
    have hu : s ∈ d.all := ordConnected_Icc.uIcc_subset l.enter hp.1 hs
    have hq : (s, x) ∈ d.b.dom := ⟨l.span hu, hp.2⟩
    rw [dot, ((l.regM w).regAt (l.board.isOpen.mem_nhds hq)).cdr.dirDerivWithin_trace, ← dot,
      tilt l hq, trace_sub, trace_add, trace_add, Mechanics.bend_trace l.board l.vie hq,
      (h.jac (p := (s, x)) l ⟨hu, hp.2⟩).1, zero_add, add_zero, trace_mul_comm, sub_self]
  simpa [M_start, interval] using
    (interval_eq_sub (f := fun _ => 0) l.board (l.regM w).trace
      (l.span l.enter) (l.span hp.1) hp.2 hd).symm

lemma Flat.tangent (h : w.Flat) (hp : p ∈ d.b.slab d.all)
    (hv : slice d.g.B p.1 =ᶠ[𝓝 p.2] fun _ => 0) :
    Tangent d.g p w.m w.M := by
  refine ⟨h.trace l hp, fun K hk => ?_⟩
  have hq : p ∈ d.b.dom := ⟨l.span hp.1, hp.2⟩
  have hz : (d.g p).B = 0 := hv.self_of_nhds
  have ha : (d.g.A p)ᵀ = d.g.A p := sub_eq_zero.mp hz
  have hav : d.g.Av p = d.g.A p := (l.vie.spot _ hq).vacuum.trans (by
    rw [hz, zero_mul, add_zero]; rfl)
  have hv' : contract K (d.g.jac w.v p) = contract K (d.g.jac w.m p) := by
    rw [← skew_contract hk, (h.jac l hp).2, skew_contract hk]
  rw [tilt l hq, hav, commute ha, contract_sub, contract_add, contract_add,
    skew_perp hk (Mechanics.bend_sym l.board l.vie hq hv _), hv', contract_sub]
  abel

end Booth
end

/-! ## Temporal reduction pairing -/

section
variable {b : Board} {x : AsymptoticVector3} {p : Event} {s t : 𝓡}
variable {W M : Sq}

def pair (W M : Sq) (p) := contract (W p) (M p)

lemma pair_reg (hw : RegularOn W b.dom) (hm : RegularOn M b.dom) :
    RegularOn (pair W M) b.dom :=
  reg_contract hw hm

lemma dot_pair (hb : b.OK) (hw : RegularOn W b.dom) (hm : RegularOn M b.dom) (hp : p ∈ b.dom) :
    dot (pair W M) p = contract (dot W p) (M p) + contract (W p) (dot M p) :=
  (((hb.dot_at hw hp).transpose.matMul (hb.dot_at hm hp)).trace).eqn.trans (trace_add ..)

/-- Plain temporal stability with an endpoint fee. -/
lemma slip {f g z : FieldOn 𝓡} (hb : b.OK)
    (hf : RegularOn f b.dom) (hg : RegularOn g b.dom) (hz : RegularOn z b.dom)
    (hx : x ∈ b.Ω) (hs : s ∈ b.U) (ht : t ∈ b.U) (h : ‖t - s‖ ≤ 1)
    {a : ℝ} (he : ∀ u ∈ [[s, t]], ‖f (u, x) - g (u, x) + dot z (u, x)‖ ≤ a)
    (h0 : ‖z (s, x)‖ ≤ a) (h1 : ‖z (t, x)‖ ≤ a) :
    ‖interval s t f x - interval s t g x‖ ≤ a := by
  have sub := hb.interval.uIcc_subset hs ht
  have hF := (reg_column hf hx).ni.mono sub
  have hG := (reg_column hg hx).ni.mono sub
  have hZ := (reg_column (reg_dot hb hz) hx).ni.mono sub
  have hh : ‖interval s t f x - interval s t g x + interval s t (dot z) x‖ ≤ a := by
    unfold interval
    rw [← intervalIntegral_sub hF hG, ← intervalIntegral_add (hF.sub hG) hZ]
    exact norm_intervalIntegral_le_short ((hF.sub hG).add hZ) h he
  rw [interval_eq_sub hb hz hs ht hx (f := dot z) (fun _ _ => rfl)] at hh
  rw [← add_sub_cancel_right (interval s t f x - interval s t g x) (z (t, x) - z (s, x))]
  trop [hh, h0, h1]

variable {g : Vie} {m z : VF}

/-- Reduction on test side. Pair `W` against tilts `M`; compare
with reading the reduced sensor using `z`. We need tilt closeness
to the Jacobian of `z` only through the contraction with the reduced
sensor. The integration-by-parts fee involves the Jacobian of `m`,
but again only through contraction with a reduction correction. -/
lemma sensor (hb : b.OK) (hg : g.OK b) (hs : s ∈ b.U) (ht : t ∈ b.U)
    (hx : x ∈ b.Ω) (h : ‖t - s‖ ≤ 1) (hw : RegularOn W b.dom)
    (hz : RegularOn z b.dom) (hm : RegularOn M b.dom)
    (htan : ∀ u ∈ [[s, t]], Tangent g (u, x) m M)
    {a : ℝ} (h0 : ‖pair (g.L.redK t W) M (s, x)‖ ≤ a)
    (hk : ∀ u ∈ [[s, t]], ‖pair (g.L.redK t W) (g.jac m) (u, x)‖ ≤ a)
    (hW : ∀ u ∈ [[s, t]], ‖pair (g.L.red t W) (M - g.jac z) (u, x)‖ ≤ a) :
    ‖interval s t (pair W M) x - g.listen s t (g.L.red t W) z x‖ ≤ a := by
  have rW : RegularOn (g.L.red t W) b.dom := (Performs.red.natural hb ht hg.regL).reg hw
  have rK : RegularOn (g.L.redK t W) b.dom := (Performs.redK.natural hb ht hg.regL).reg hw
  refine slip hb (pair_reg hw hm) ((hg.duct_watch hb rW).reg hz) (pair_reg rK hm)
    hx hs ht h (fun u hu => ?_) h0 ?_
  · have hp : (u, x) ∈ b.dom := ⟨hb.interval.uIcc_subset hs ht hu, hx⟩
    have ie : g.watch (g.L.red t W) z (u, x) =
        contract (g.L.red t W (u, x)) (g.jac z (u, x)) :=
      (hg.shot hp.1).watch hp.2 (W := slice (g.L.red t W) u)
        (Lamp.OK.red_mul_N (L := g.L) (hg.spot _ hp).lamp _ _) _
    suffices he : pair W M (u, x) - g.watch (g.L.red t W) z (u, x)
        + dot (pair (g.L.redK t W) M) (u, x) =
        pair (g.L.red t W) (M - g.jac z) (u, x) +
          pair (g.L.redK t W) (g.jac m) (u, x) from by
      rw [he]
      trop [hk u hu, hW u hu]
    rw [ie, dot_pair hb rK hm hp, (htan u hu).evolution _ (Lantern.redK_skew ..),
      pair, pair, pair, Pi.sub_apply, contract_sub,
      congrArg (fun A => contract A (M (u, x))) (hg.red_vac_identity hb ht hw hp),
      sub_contract, add_contract, add_contract, smul_contract, one_contract,
      (htan u hu).trace, mul_zero]
    abel
  · simpa [pair, zero_contract] using (norm_nonneg _).trans h0

end

/-! ## Sensor readings -/

variable [Params]

namespace Campaign
variable [Campaign]

/-- Nominal of the particular, to be read on the low interval. -/
def lowNominal : VF := d.g.vo d.Ω z.input z.m

def lowZ : VF := d.g.L.bay d.low.a lowNominal

def lowMic (i : ι) := d.g.L.red d.low.b (F.sensor i)

def lowRead (i : ι) := d.g.listen d.low.a d.low.b (lowMic i) lowZ

def mic (i : ι) := r.v.g.L.red finish (F.sensor i)

def dayRead (z : VF) (i : ι) := r.v.g.listen start finish (mic i) z

/-- Proposed reading, with input and low offset. -/
def proposed (v : VF) :=
  dayRead (r.v.g.L.bay start v) + lowRead + F.input c.signal

def lowRaw (i : ι) := interval d.low.a d.low.b (pair (F.sensor i) z.M)

def dayRaw (i : ι) := interval start finish (pair (F.sensor i) w.M)

/-- An actor label for a branch. -/
def Label (i : ι) (x : AsymptoticVector3) : Prop :=
  x ∈ d.Ω ∧ ∃ t ∈ span, F.actor i (t, x) ≠ 0

private lemma persist {t} (ht : t ∈ span) {x} (hx : x ∈ d.Ω)
    {f : Sq} (hf : RegularOn f d.b.dom) (hn : f (t, x) ≠ 0) :
    ∀ᶠ y in 𝓝 x, f (t, y) ≠ 0 :=
  ((reg_slice hf (ok.span (whole.use_day ht))).continuousOn.continuousAt
    (bd.openΩ.isOpen.mem_nhds hx)).eventually_ne hn

variable {i : ι} {x : AsymptoticVector3} {t : 𝓡}

lemma dot_y (w : Booth d) {p} (hp : p ∈ d.b.dom) :
    dot w.y p = d.g.A p *ᵥ w.y p + w.v p :=
  (Transport.displacement ok.board ok.vie (ok.span ok.enter) w.vr hp).eqn

lemma lowL : d.low.a ∈ d.all := ok.useLate ok.openLate
lemma lowR : d.low.b ∈ d.all := ok.useLoop ⟨d.low.order, le_rfl⟩
lemma stop : d.desk.stop ∈ d.all := ⟨ok.forward, le_rfl⟩

lemma range {f : FieldOn 𝓡} (hf : RegularOn f d.b.dom) (hx : x ∈ d.Ω)
    {s t} (hs : s ∈ d.all) (ht : t ∈ d.all) :
    NearlyInternalOn (fun u => f (u, x)) [[s, t]] :=
  (reg_column hf hx).ni.mono (ok.board.interval.uIcc_subset (ok.span hs) (ok.span ht))

lemma regular_pair (w : Booth d) (i : ι) :
    RegularOn (pair (F.sensor i) w.M) d.b.dom :=
  pair_reg (host.film.sensor.tab i).reg (ok.regM w)

lemma read_split (hx : x ∈ d.Ω) (i : ι) :
    actual i x = F.read d w.M i x + F.read d z.M i x + F.input c.signal i x := by
  unfold actual Film.read interval
  simp only [Pi.add_apply, contract_add]
  exact congrArg (· + _) (intervalIntegral_add (range (regular_pair w _) hx ok.enter stop)
    (range (regular_pair z _) hx ok.enter stop))

/-! ## Low offset (particular) -/

namespace Label
variable (h : Label i x)
include h

lemma near : ∀ᶠ y in 𝓝 x, Label i y := by
  obtain ⟨hx, t, ht, hn⟩ := h
  filter_upwards [bd.openΩ.isOpen.mem_nhds hx,
    persist ht hx (host.film.actor.tab i).reg hn] with y hy hg
  exact ⟨hy, t, ht, hg⟩

lemma vac (t) (ht : t ∈ d.all) : d.g.B (t, x) = 0 := by
  obtain ⟨hx, u, hu, hn⟩ := h
  exact host.film.vacuum i _ ⟨whole.use_day hu, hx⟩ hn _ ht

lemma calm (ht : t ∈ d.all) : d.g.Av (t, x) = d.g.A (t, x) := by
  have hv := h.vac t ht
  unfold Vie.B at hv
  unfold Vie.Av Vie.A
  rw [(ok.vie.spot (t, x) ⟨ok.span ht, h.1⟩).vacuum, hv, zero_mul, add_zero]

lemma calm_day (ht : t ∈ span) : r.v.g.Av (t, x) = d.g.A (t, x) :=
  (congrArg (fun p => p.L.Av) (whole.agrees ⟨ht, h.1⟩).symm).trans
    (h.calm (whole.use_day ht))

lemma low_zero (ht : t ∈ d.all) : z.m (t, x) = 0 :=
  tune.vacuum _ ⟨ht, h.1⟩ h.vac

lemma low_jac (ht : t ∈ d.all) : d.g.jac z.m (t, x) = 0 :=
  jac_zero (h.near.mono fun _ g => g.low_zero ht)

lemma low_velocity (ht : t ∈ d.all) : lowNominal (t, x) = z.v (t, x) := by
  have he : lowNominal (t, x) = (z.v (t, x) - z.leray (t, x)) +
    (z.leray (t, x) - (d.g.L (t, x)).proj *ᵥ z.m (t, x)) := rfl
  rw [he, h.low_zero ht, Matrix.mulVec_zero, sub_zero, sub_add_cancel]

lemma low_eq [Projection] (ht : t ∈ d.low.span) :
    z.y (t, x) = lowZ (t, x) := by
  have ha := ok.useLate ok.openLate
  have hv := ok.useLoop ht
  refine ok.vie.eq_bay ok.board (ok.span ha) ⟨ok.span hv, h.1⟩ (z.yr ok)
    (fun s hs => ?_) ((tune.y whole).mute _ ⟨ha, h.1⟩ (fun z => lt_irrefl _ z.1))
  have hu : s ∈ d.all := ordConnected_Icc.uIcc_subset ha hv hs
  rw [h.calm hu, h.low_velocity hu]
  exact dot_y _ ⟨ok.span hu, h.1⟩

end Label

section
variable [Projection]

lemma lowZ_reg : RegularOn lowZ d.b.dom :=
  (Performs.bay.natural ok.board (ok.span lowL) ok.vie.regL).reg
    ((z.input_reg ok).add ((ok.vie.tr_vie ok.board).reg (z.payload ok)))

lemma muted (ht : t ∈ d.all) (he : t ∉ Ioo d.low.a d.low.b) (hx : x ∈ d.Ω) :
    z.M (t, x) = 0 :=
  (tune.y whole).quietJac whole ht he hx

lemma low (hx : x ∈ d.Ω) (i : ι) : F.read d z.M i x = lowRaw i x := by
  have hf := (range (regular_pair z i) hx ok.enter stop).mono Icc_subset_uIcc
  refine hf.intervalIntegral_eq_of_support ordConnected_Icc ok.enter stop lowL lowR
    (fun t ht hn => ⟨ht, ?_⟩)
  by_contra hh
  exact hn (by rw [pair, muted ht (fun h => hh (Ioo_subset_Icc_self h)) hx, contract_zero])

variable [NearlyInternal.ColKernelTheory]

lemma low_test (hx : x ∈ d.Ω) : Film.Test d.low (fun t => z.M (t, x)) :=
  ⟨(tune.y whole).beatJac whole hx,
    fun _ ht => tune.flat.trace ok ⟨ok.useLoop ht, hx⟩,
    muted lowL (fun h => lt_irrefl _ h.1) hx,
    muted lowR (fun h => lt_irrefl _ h.2) hx⟩

lemma low_match (h : Label i x) : lowRaw i x = lowRead i x := by
  have sub : [[d.low.a, d.low.b]] ⊆ d.low.span :=
    (uIcc_of_le d.low.order).le
  refine sub_eq_zero.mp (norm_le_zero_iff.mp <| sensor ok.board ok.vie
    (ok.span lowL) (ok.span lowR) h.1
    (by trop [ok.short _ lowL, ok.short _ lowR])
    (host.film.sensor.tab i).reg lowZ_reg (ok.regM z)
    (fun u hu => tune.flat.tangent ok ⟨ok.useLoop (sub hu), h.1⟩
      (h.near.mono fun _ f => f.vac u (ok.useLoop (sub hu))))
    ?_ (fun u hu => ?_) (fun u hu => ?_))
  · rw [pair, (low_test h.1).left, contract_zero, norm_zero]
  · rw [pair, h.low_jac (ok.useLoop (sub hu)), contract_zero, norm_zero]
  · have he : z.M (u, x) = d.g.jac lowZ (u, x) :=
      jac_germ (h.near.mono fun _ f => f.low_eq (sub hu))
    rw [pair, Pi.sub_apply, he, sub_self, contract_zero, norm_zero]

/-- No unmarked offset delivery. -/
lemma kill (hx : x ∈ d.Ω) (ht : t ∈ span) :
    total (fun i => lowRead i x • F.actor i (t, x)) = 0 := by
  refine (congrArg total (show _ = (fun i => lowRaw i x • F.actor i (t, x)) from
    funext fun i => ?_)).trans (host.film.kill _ (low_test hx) _ hx _ ht)
  by_cases ha : F.actor i (t, x) = 0
  · rw [ha, smul_zero, smul_zero]
  rw [low_match ⟨hx, t, ht, ha⟩]

end

/-! ## Day: residual response

Locally, exploit Film ordering in the region where the sensor
reduction of a marked actor might be nonzero (guard). At such times
and labels the residual momentum is **only** the error and the sight
velocity is **exactly** v.

* `Guard.jac_m`: also the physical Jacobian matches the priced error.
* `Guard.image`: displacement is that of sight, plus a tiny
  initial-displacement term (`carry`), priced through one full
  spatial derivative.
-/

lemma tan_day [Projection] [NearlyInternal.ColKernelTheory] (h : Label i x) (ht : t ∈ span) :
    Tangent r.v.g (t, x) w.m w.M := by
  have hp : (t, x) ∈ daySlab d := ⟨ht, h.1⟩
  have he := flat.tangent ok (whole.work hp)
    (h.near.mono fun _ f => f.vac t (whole.use_day ht))
  refine ⟨he.trace, fun K hk => ?_⟩
  rw [he.evolution K hk, h.calm (whole.use_day ht), h.calm_day ht, whole.jac_eq hp]

def dayZ := r.v.g.L.bay start sight

lemma dayZ_reg : RegularOn dayZ d.v.b.dom :=
  (Performs.bay.natural bd opens g.regL).reg mixed_sight.reg

/-- Transport of the initial displacement to add to bay on the day. -/
def carry (p : Event) :=
  r.v.g.V p *ᵥ (r.v.g.L (start, p.2)).Gᵀ *ᵥ w.y (start, p.2)

/-- Guarding sensor time t: marked actor label, with sensor still ahead. -/
structure Guard (i : ι) (x : AsymptoticVector3) (t : 𝓡) : Prop where
  label : Label i x
  mark : F.mark i x ≠ 0
  time : t ∈ span
  ahead : ∃ u ∈ span, t ≤ u ∧ F.sensor i (u, x) ≠ 0

namespace Guard
variable (h : Guard i x t)
include h

lemma near : ∀ᶠ y in 𝓝 x, Guard i y t := by
  obtain ⟨u, hu, hut, hn⟩ := h.ahead
  filter_upwards [h.label.near,
    ((host.film.mark.tab i).reg.continuousOn.continuousAt
      (bd.openΩ.isOpen.mem_nhds h.label.1)).eventually_ne h.mark,
    persist hu h.label.1 (host.film.sensor.tab i).reg hn] with y hy hm hg
  exact ⟨hy, hm, h.time, u, hu, hut, hg⟩

lemma before {s} (hs : s ∈ [[start, t]]) : Guard i x s := by
  rw [uIcc_of_le h.time.1] at hs
  obtain ⟨u, hu, hut, hn⟩ := h.ahead
  exact ⟨h.label, h.mark, ⟨hs.1, hs.2.trans h.time.2⟩, u, hu, hs.2.trans hut, hn⟩

lemma hp : (t, x) ∈ daySlab d := ⟨h.time, h.label.1⟩

lemma zero : S (t, x) = 0 := by
  by_contra he
  obtain ⟨j, ha, hm⟩ := actor_of_stress he
  obtain rfl := host.film.apart _ _ _ h.label.1 h.mark hm
  obtain ⟨u, hu, hut, hn⟩ := h.ahead
  exact hut.not_gt ((host.film.order _ _ (whole.work h.hp) ha).2 _
    (whole.use_day hu) hn)

lemma ideal_zero : ideal (t, x) = 0 := by
  refine (natural_drift bd g opens).zero_at (day h.hp).1 h.label.1 fun s hs => ?_
  have g := h.before hs
  rw [Pi.sub_apply, Vie.eddy,
    div_zero (S := S) bd Campaign.g (day g.hp) (g.near.mono fun _ f => f.zero),
    ← whole.B_eq g.hp, g.label.vac s (whole.work g.hp).1,
    Matrix.zero_mulVec, sub_self]

lemma equal : w.m (t, x) = C (t, x) := by
  rw [C, Pi.sub_apply, h.ideal_zero, sub_zero]

lemma jac_m : r.v.g.jac w.m (t, x) = r.v.g.jac C (t, x) :=
  jac_germ (h.near.mono fun _ g => g.equal)

lemma watch : sight (t, x) = w.v (t, x) := by
  obtain ⟨hv, hc⟩ := zero_germ (day h.hp).1 h.label.1 (h.near.mono fun _ g =>
    both_zero (day h.hp).1 g.label.1 (fun _ hs => (g.before hs).zero))
  rw [sight, Pi.sub_apply, Pi.sub_apply, hv, clean, Pi.sub_apply, h.ideal_zero, hc,
    sub_self, Matrix.mulVec_zero, sub_zero, sub_zero]

lemma image : w.y (t, x) = carry (t, x) + r.v.g.L.bay start sight (t, x) := by
  refine g.bay_repr bd opens (day h.hp) ((w.yr ok).mono whole.stage)
    (fun s hs => ?_)
  have g := h.before hs
  rw [g.watch, g.label.calm_day g.time]
  exact dot_y _ (whole.stage (day g.hp))

end Guard

lemma carry_tab [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory] :
    Tab (frame d.v.b span high) carry (cost 812.48 * err) := by
  let D := Drum.space span high ∅ 0
  have hv : Tab (D.box d.v.b) r.v.g.V rent :=
    whole.LL.fst.fst.restrict (reduceFrame subset_rfl (fun _ => subset_union_right))
  have hs : Tab (D.spatial d.Ω) (slice w.y start) _ :=
    preY.slice (whole.collar opens) ok.inset
  unfold carry Lamp.G
  simp only [Matrix.transpose_transpose]
  exact (hv.mulVec (((hv.slice opens start_span).adjugate.mulVec hs).static)).mono
    (by trop [err_nn])

lemma carry_jac [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory] :
    Tab (frame d.v.b span high) (r.v.g.jac carry) (cost 812.49 * err) :=
  (jac_tab bd
    (whole.inv.restrict (reduceFrame subset_rfl (fun _ => subset_union_right)))
    carry_tab (Real.exp_pos _) subset_rfl).mono (by trop [err_nn])

lemma carry_tilt (h : Guard i x t) :
    (w.M - r.v.g.jac dayZ) (t, x) = r.v.g.jac carry (t, x) := by
  have nh := bd.isOpen.mem_nhds (day h.hp)
  rw [Pi.sub_apply, Booth.M, whole.jac_eq h.hp,
    ← jac_sub (((w.yr ok).mono whole.stage).regAt nh) (dayZ_reg.regAt nh)]
  exact jac_germ (h.near.mono fun _ f => sub_eq_of_eq_add f.image)

lemma fineFilm : ((d.pose d.late).box d.b).Gives (thinBox d) :=
  (reduceFrame (B := d.b) (d := d.pose d.late) (D := thin) subset_rfl
    (fun _ _ hx => Or.inl hx)).trans (whole.window whole.open_day)

lemma outside_guard (h : Label i x) (hm : F.mark i x ≠ 0)
    (ht : t ∈ span) (hg : ¬ Guard i x t) :
    r.v.g.L.redK finish (F.sensor i) (t, x) = 0 ∧ mic i (t, x) = 0 := by
  have he : ∀ s ∈ [[finish, t]], F.sensor i (s, x) = 0 := by
    rw [uIcc_of_ge ht.2]
    exact fun s hs => by_contra fun hn =>
      hg ⟨h, hm, ht, s, ⟨ht.1.trans hs.1, hs.2⟩, hs.1, hn⟩
  exact ⟨(Performs.redK.natural bd closes g.regL).zero_at (ok.venue.span ht) h.1 he,
    (Performs.red.natural bd closes g.regL).zero_at (ok.venue.span ht) h.1 he⟩

variable [NearlyInternal.ColKernelTheory] [HarmonicTransfer.FarApart]

lemma omit_past (hx : x ∈ d.Ω) (i : ι) :
    ‖F.read d w.M i x - dayRaw i x‖ ≤ cost 812.51 * err := by
  let f t := pair (F.sensor i) w.M (t, x)
  have hu := whole.use_day start_span
  have hf {s t} (hs : s ∈ d.all) (ht : t ∈ d.all) : NearlyInternalOn f [[s, t]] :=
    range (regular_pair w i) hx hs ht
  have h : ∀ t ∈ [[d.desk.start, start]], ‖f t‖ ≤ cost 812.51 * err := by
    rw [uIcc_of_le hu.1]
    intro t ht
    have ha := ok.period ht
    refine (contract_bound (host.film.early i (t, x) ⟨ha, hx⟩)
      (preM.norm (show (t, x) ∈ d.b.dom from ⟨ok.span ha, hx⟩) ht)).trans (by trop [err_nn])
  change ‖intervalIntegral _ _ f - intervalIntegral _ _ f‖ ≤ _
  rw [← intervalIntegral_add_adjacent (hf ok.enter hu) (hf hu stop), whole.end_eq,
    add_sub_cancel_right]
  exact norm_intervalIntegral_le_short (hf ok.enter hu)
    (by trop [ok.short _ ok.enter, ok.short _ hu]) h

variable [Projection]

lemma heard (h : Label i x) (hm : F.mark i x ≠ 0) :
    ‖dayRaw i x - dayRead dayZ i x‖ ≤ cost 812.51 * err := by
  have sub : [[start, finish]] ⊆ span := (uIcc_of_le start_span.2).le
  have ha := mul_nonneg (Real.exp_pos _).le err_nn (a := cost 812.51)
  have hS := (host.film.sensor.tab i).restrict fineFilm
  have hf : Tab (thinBox d) r.v.g.L rent :=
    whole.LL.restrict (reduceFrame subset_rfl (fun _ => subset_union_left))
  have hK := Performs.redK.tab bd whole.thinDrumOK finish_span (one_le_cost _) hf hS
  have hW := Performs.red.tab bd whole.thinDrumOK finish_span (one_le_cost _) hf hS
  refine sensor bd g opens closes h.1
    (by trop [span_small start_span, span_small finish_span])
    hS.reg dayZ_reg ((ok.regM w).mono whole.stage)
    (fun _ hu => tan_day h (sub hu)) ?_ (fun u hu => ?_) (fun u hu => ?_)
  · have hp : (start, x) ∈ daySlab d := ⟨start_span, h.1⟩
    exact (contract_bound (hK.norm (day hp) hp.1)
      (preM.norm (whole.stage (day hp)) ok.inset)).trans (by trop [err_nn])

  · rw [pair]
    by_cases g : Guard i x u
    · rw [g.jac_m]
      exact (contract_bound (hK.norm (day g.hp) g.time)
        (jac_small.norm (day g.hp) g.time)).trans (by trop [err_nn])
    rw [(outside_guard h hm (sub hu) g).1, zero_contract, norm_zero]
    exact ha
  · rw [pair]
    by_cases g : Guard i x u
    · rw [carry_tilt g]
      exact (contract_bound (hW.norm (day g.hp) g.time)
        (carry_jac.norm (day g.hp) g.time)).trans (by trop [err_nn])
    rw [show r.v.g.L.red finish (F.sensor i) (u, x) = mic i (u, x) from rfl,
      (outside_guard h hm (sub hu) g).2,
      zero_contract, norm_zero]
    exact ha

/-- Actual excitation is close to the proposed one on `sight`.
Only needed where the marked actor speaks. -/
lemma excitation (h : Label i x) (hm : F.mark i x ≠ 0) :
    ‖actual i x - proposed sight i x‖ ≤ cost 812.51 * err := by
  rw [read_split h.1, low h.1, low_match h, proposed]
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]
  change ‖F.read d w.M i x - dayRead dayZ i x‖ ≤ _
  rw [← sub_add_sub_cancel (F.read d w.M i x) (dayRaw i x) _]
  trop [omit_past h.1 i, heard h hm]

end Campaign

end PressureFeedback.PressureLaw.Stage

end

end OAI.MathematicalPhysics.NavierStokes
