module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOptic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Intake
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Thin.Flight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEBall
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Clip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeCKExt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.FIRRobust
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRRobustGain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.JetPds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

/-!
# The thin correction solve in the lab

Transport gain on a tapered approximation of the inner station, and reduction
of the thin correction problem to the torus frame solve.

We use openness of Red itself (under the
taper approximation) to pick the return time *after* tapering. Thus
no finite-slab stability step is needed.

The key conclusion here is `Supply.solve`: start with G, a smooth K-small
correction to the standard taper B, and a K-small forcing z (both in the
lab), together constituting a Supply; given the thin regions, produce a
Repair. The size υ governing the repair does not depend on the regions.

Internal module; users import Fill.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Thin

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set MeasureTheory Filter
open scoped ContDiff Topology

open ER Surgery Cyl

variable {c : Source.Config}

/-- Order at which we do the return. -/
def m (c : Source.Config) := c.r + 500

/-- Conditions on the standard taper field used for transport (lab). -/
structure Cool (s : Station c) (B : TenF) : Prop where
  red : (nearOp s).Red B s.L s.v.κ c.r
  eq : ∀ x ∈ tube 1, 0.45 ≤ rad x → B x = s.g .inner x
  reg : COn 102 B (tube 1)
  high : COn (m c + 5) B (tube 0.8)

variable {s : Station c}

section stability
open StableAttractors.Extensions

lemma link (h : Base s) : FrozenLink univ s.L (nearOp s) (nearOp s) :=
  (h.good.setup.inner.periodic.rep_link 0 h.good.pos).freeze
    (.of_eq <| funext (h.good.periodic .inner))

private lemma side (h : Base s) {B : TenF}
    (he : ∀ x ∈ tube 1, 0.45 ≤ rad x → B x = s.g .inner x)
    (hg : ∀ x ∈ tube 1, GoodAt 4 (tensor B) x) :
    GoodSide 2 .inner (tensor B) := by
  refine ⟨fun x hx => (hg x hx).of_le (by decide), fun x v hx => ?_⟩
  have e : tensor B x = tensor (s.g .inner) x :=
    congrArg unpack (he x hx.le (hx.ge.trans' (by norm_num)))
  rw [e]
  exact (h.good.geometry.geo.good.side .inner).rim x v hx

lemma stable_cool [c.Ready] (h : Base s) {B : ℋ TenF}
    (hc : ∀ (x : ℋ (X 4)) (y : X 4), Cv x y → Ev (x ∈ tube 1) →
      CvJet 1 B x (s.g .inner) y)
    (hp : Ev (Periodic B s.L))
    (he : Ev (∀ x ∈ tube 1, 0.45 ≤ rad x → B x = s.g .inner x))
    (hs : Ev (COn 102 B (tube 1)))
    (hr : Ev (COn (m c + 5) B (tube 0.8))) : Ev (Cool s B) := by
  have red : (nearOp s).Red (s.g .inner) s.L s.v.κ c.r := h.good.red
  obtain ⟨n, hn, pn, dn⟩ := red.damp
  -- The strict damping test persists on the compact period block.
  let block := PeriodCompact.tube red.period 1
  have step : Ev (∀ x ∈ tube 1 ∩ {x | x 0 ∈ Icc 0 s.L}, Temporal (tensor B x) ∧
      (nearOp s).Damped B n x) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨y, hy, cv⟩ := exists_cv_mem block.compact hx
    have ht := (red.good y hy.1).temporal
    have j := hc x y cv (hx.mono fun h => h.1)
    have a := (CvJet.fixed (red.a y hy.1) cv).lower (l := 0) bot_le
    have C := (Frozen.C_cvJet (k := 0) (s := nearOp s) (t := nearOp s) j ht a).val
    have p := CvJet.fixed (hn y hy.1) cv
    have dp : Cv (grad4 n x) (grad4 n y) := tendsto_pi_nhds.mpr fun i => p.cv [i] le_rfl
    refine Ev.and (j.val.ev (temporal_eventually ht)) ?_
    exact (j.val.prodMk_nhds (a.val.prodMk_nhds (C.prodMk_nhds
      (p.val.prodMk_nhds dp)))).eventually (Strict.eventually (dn y hy.1) ht)
  have both : Ev ((∀ x ∈ tube 1, GoodAt 4 (tensor B) x) ∧
      (∀ x ∈ tube 1, (nearOp s).Damped B n x)) := by
    evt [step, hp, hs]
    replace step := block.all_of_block ?_ step
    · refine ⟨fun x hx => ?_, fun x hx => (step x hx).2⟩
      have reg : CAt 4 B x := (hs x hx).lower (by decide)
      exact ⟨reg.unpack, reg.continuousAt.eventually (temporal_eventually (step x hx).1)⟩
    · intro x _
      have c : Periodic ((nearOp s).C B) s.L :=
        congrFun ((link h).C (.of_eq <| funext hp)).shift_eq
      have p : Periodic (grad4 n) s.L := fun y => funext fun i => pn.pds [i] y
      dsimp only [tensor, Frozen.Damped]
      rw [hp, red.periodic_a, c, pn, p]
  -- Frequency stability by comparing rays after a period shift.
  have cmp : MetCmp 1 (tensor B) 0 (tensor (s.g .inner)) := by
    intro t t₀ x x₀ ct cx hx
    simp only [sub_zero] at ct
    exact (hc _ _ (ct.xcons cx) (hx.mono fun a => tube_mem_cons.mpr a)).smooth
      (CAt.unpack contDiffAt_id)
  have freq : Ev (Freq (tensor B) (tube 1) (-s.v.κ - 0.02 * s.v.κ^2)
      (-s.v.κ + 0.02 * s.v.κ^2)) := by
    apply Freq.persist cv_const cv_const
    intro t
    obtain ⟨k, a⟩ := cv_anchor t s.L ⟨s.L, by evt []; exact ⟨red.period, le_rfl⟩⟩
    refine ⟨_, a, _, MetCmp.ray (cmp.shift ?_) ?_ (side h (fun _ _ _ => rfl) red.good), red.freq⟩
    · simp only [sub_zero]
      evt [hp]
      intro x; unfold tensor
      rw [hp.int_mul k x]
    · evt [both, he]; exact side h he both.1
  evt [both, freq, hp, he, hs, hr]
  exact ⟨{red with
    good := both.1, periodic := hp, freq := freq,
    damp := ⟨n, hn, pn, both.2⟩}, he, hs, hr⟩

end stability

open Wave hiding tube

section station

abbrev op (s : Station c) := (nearOp s).qeq

/-- Smoothness of the frozen coefficients. Here the repetitions
of channels are smooth for *any* reading field. -/
lemma data_reg (h : Base s) {k : ℕ∞} : COn k (nearOp s).data (tube 1) := by
  have hi := h.good.setup.inner
  have hl := h.good.pos
  have hr := h.smooth .inner
  obtain ⟨d, _, ch⟩ := hi.channels
  have hs : (s.par .inner).Seamed ⊤ (room 0 s.L (s.H .inner)) d 0 s.L :=
    ⟨hl, fun _ hx => hx.1, ch, by simp [Settings.ScaleEnds, hi.scale]⟩
  exact (hs.data_reg (k := ⊤) hi.periodic (by rw [top_add]; exact hr) (s.g .inner)).lower le_top

lemma op_reg (h : Base s) {k : ℕ∞} {x} (hx : x ∈ tube 1)
    {v} (hv : Temporal (unpack v)) : (op s).Reg k x v :=
  Frozen.qeq_reg (data_reg h x hx) hv

lemma op_period (h : Base s) : Periodic (param (op s)) s.L := by
  have per : Periodic (nearOp s).data s.L := congrFun (link h).data.shift_eq
  intro x
  let param0 := fun z => qsym.rebase (fun _ : Unit => z)
  change param0 ((nearOp s).data (x + X.cons s.L 0)) = param0 ((nearOp s).data x)
  rw [per]

lemma op_F {u : TenF} {x} (hg : CAt 2 u x) (ht : Temporal (tensor u x)) :
    resid (op s) u x = (nearOp s).F u x := ((nearOp s).F_eq_acc ht hg).symm

end station

section clamp

private lemma clamp_exists : ∃ p, Clip.Retract 0.8 0.6 p :=
  Clip.retract (by norm_num) (by norm_num) (by norm_num)

private def clip := clamp_exists.choose

private lemma clipping : Clip.Retract 0.8 0.6 clip := clamp_exists.choose_spec

private lemma clip_reg {k : ℕ∞} {x} : CAt k clip x := (clipping.smooth _).contDiffAt

private lemma clip_near {x} (hx : x ∈ tube 0.5) : clip =ᶠ[𝓝 x] id := by
  have h : rad x < 0.6 := lt_of_le_of_lt hx (by norm_num)
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds h)]
    with y hy using clipping.eq y hy

private lemma clip_mem {x} : clip x ∈ tube 0.8 := (clipping.maps x).le

private lemma clip_one {x} : clip x ∈ tube 1 := (clipping.maps x).le.trans (by norm_num)

private lemma clip_both {E : Type} {f : X 4 → E} {L} (hp : Periodic f L) :
    Both L (f ∘ clip) := by
  refine ⟨fun x => ?_, rolls_iff.mpr fun k x => congrArg f (clipping.space x k)⟩
  exact (congrArg f (clipping.add x L)).trans (hp _)

end clamp

section torus

private abbrev framedQ (s : Station c) := (op s).rebase clip
private def valid : Set (Ten ℝ) := {v | Temporal (unpack v)}

private def framed (h : Base s) {B} (t : Cool s B) (n : ℕ) (hn : 2 ≤ n) : Frame IdS where
  m := m c
  n := n
  L := s.L
  Q := framedQ s
  V := valid
  B := B ∘ clip
  size := by unfold m; omega
  count := hn
  len := t.red.period
  openV := isOpen_iff_mem_nhds.mpr fun _ hv => temporal_eventually hv
  repeatQ := clip_both (op_period h)
  reg := fun _ _ hv => (op_reg h clip_one hv).rebase clip_reg
  good := fun _ _ hv => wp_good hv
  repeatB := clip_both t.red.periodic
  smooth := fun _ _ => (t.high _ clip_mem).comp _ clip_reg
  inV := fun _ => (t.red.good _ clip_one).temporal

end torus

section transport

private abbrev tor (s : Station c) (B : TenF) := (framedQ s).linear (B ∘ clip)

variable (h : Base s) {B} (t : Cool s B)
local notation "seed" => framed h t 2 le_rfl
include h t

private lemma outflow (T : ℝ) :
    Outflow (tor s B).prin (Icc 0 T) (fun _ => ball 0.5) := by
  have barrier : Boundary.out.Barrier (tor s B).prin (ball 0.5) 0 T := by
    refine ball_barrier (s := .inner) (by norm_num) fun x _ hx v hv => ?_
    have hx1 : x ∈ tube 1 := hx.le.trans (by norm_num)
    change Timelike (wp (B (clip x))).metric dtCov v at hv
    rw [(clip_near hx.le).self_of_nhds, id, t.eq x hx1 (hx.ge.trans' (by norm_num))] at hv
    have g := h.good.geometry.geo.good
    have ht := (g.good .inner x hx1).temporal
    have vf := (ht.wpOf_timelike.mp hv)
    have hr := (g.both x hx1 (hx.ge.trans' (by norm_num))).speed (by rw [hx]; norm_num)
      ht vf.future vf.ne
    have vp : 0 < v 0 := by simpa using vf.2
    exact mul_neg_of_neg_of_pos (show (-1:ℝ) < 0 by norm_num) (vp.trans hr)
  exact barrier.outflow (ball_cylDomain (by norm_num) (by norm_num))
    (fun _ _ => rfl) (fun r _ x k => congrArg Prod.fst ((seed).back.per r trivial x k))

omit h in
private lemma tor_match (x) (hx : x ∈ tube 0.5) :
    (nearOp s).eWave B x = tor s B x := by
  have hy : x ∈ tube 1 := le_trans (show rad x ≤ _ from hx) (by norm_num)
  have e := clip_near hx
  have hg : CAt 2 B x := (t.reg x hy).lower (by decide)
  rw [← (nearOp s).linear_eq (t.red.good x hy).temporal hg]
  have eq : JEq x 2 B (B ∘ clip) :=
    JEq.of_eq hg (e.mono fun _ h => congrArg B h.symm)
  unfold tor framedQ QSym.linear
  rw [QSym.coeff_rebase, same_slots eq, e.self_of_nhds]
  rfl

omit h t in
private lemma restrict_decay {b : LinearBlock IdS} {D D' : Set (X 3)} {k} {t₀ t₁ j : ℝ}
    (sub : D ⊆ D') (d : b.CylDecay k D' t₀ t₁ j) :
    b.CylDecay k D t₀ t₁ j := by
  obtain ⟨L, reg, per, eq, bd⟩ := d
  refine ⟨L, fun x hx => reg x (sub hx), per, fun x hx => eq ⟨hx.1, sub hx.2⟩, fun ε he => ?_⟩
  filter_upwards [bd ε he] with n hn e z hz
  exact hn e z ⟨hz.1, hz.2.1, fun a ha => sub (hz.2.2 a ha)⟩

/-- Decay on any torus extension; apply to our clipped linearization. -/
private lemma decay {j : ℝ} (hj : c.r+1 ≤ j) :
    LinearBlock.TorDecay ⟨tor s B, []⟩ (tor s B) j (ball 0.5) 0 s.L := by
  let L := (nearOp s).eWave B
  have reg : COn 100 L (tube 1) := fun x hx =>
    Frozen.eWave_cAt (t.reg x hx) (t.red.good x hx).temporal (data_reg h x hx)
  have rate : UpperRate L j 0 :=
    (t.red.reduced ⟨reg.lower (by decide), fun _ _ => rfl, fun _ _ => rfl⟩ hj).mono
      (mul_neg_of_neg_of_pos (by norm_num) t.red.pos).le
  have per : Periodic L (s.L - 0) := by
    rw [sub_zero]
    have p : Periodic ((nearOp s).input B) s.L :=
      congrFun ((link h).input (.of_eq <| funext t.red.periodic)).shift_eq
    intro x; unfold L Frozen.eWave
    rw [p]
  have d := rate.cylDecay (b := ⟨L, []⟩) t.red.period reg per (fun _ _ => rfl)
  have sub : ball 0.5 ⊆ ball 1 := fun x hx =>
    le_trans (show len x ≤ _ from hx) (by norm_num)
  exact LinearBlock.torDecay_of (ball_cylDomain (by norm_num) (by norm_num)) t.red.period
    (.of_backdrop (seed).back isOpen_univ (by decide) (subset_univ _))
    (by rw [sub_zero]; exact (seed).echo)
    (fun _ _ => rfl) (fun _ hx => tor_match t _ hx.2) (restrict_decay sub d)

variable {p : ℋ (Pack IdS)}

private lemma frame_gain (hp : Scheme seed p) (hd : Ev (p.D.carrier ⊆ tube 0.5))
    {j : ℕ} (hj : c.r+1 ≤ j) :
    ∀ᶠ (n : ℕ) in atTop,
      ∃ w > 0, Ev ((Y IdS).Op j (Y IdS) j p.D.proj w) ∧
      (∀ z : Ray.Phase 3, z.2 ≠ 0 →
        (traj (tor s B).prin true 0 (n*s.L) z).1 ∈ HF.cluster p.D.base →
        HF.gain (tor s B) j 0 (n*s.L) z ≤ (1/4) / w) := by
  have sub : HF.cluster p.D.base ⊆ closure (Torus.cell (ball 0.5)) := by
    rw [← HF.cluster_const]
    apply HF.cluster_mono
    evt [hd]
    exact Torus.cell_mono fun _ h => tube_mem_cons.mp (hd h)
  obtain ⟨w, hw, pr⟩ := hp.op j
  have dec := decay h t (j := j) (by exact_mod_cast hj)
  have small := dec.gain (show 0 < (1/4)/w by positivity)
  simp only [sub_zero, zero_add] at small
  filter_upwards [small] with n hn
  have time := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) t.red.period.le
  refine ⟨w, hw, pr, fun z hz he => hn z hz ?_⟩
  exact (dec.ready.mono (subset_univ _)).ray_back time (outflow h t _) true hz (sub he)

private lemma frame_solve (hp : ∀ n hn, Scheme (framed h t n hn) p)
    (hd : Ev (p.D.carrier ⊆ tube 0.5)) :
    ∃ n hn, Ev (∃ w, Return (framed h t n hn) p w) := by
  have g := frame_gain h t (hp 2 le_rfl) hd (j := m c) (by unfold m; omega)
  have g' := frame_gain h t (hp 2 le_rfl) hd (j := m c - 1) (by unfold m; omega)
  obtain ⟨n, hn, g, g'⟩ := ((eventually_ge_atTop 2).and (g.and g')).exists
  refine ⟨n, hn, (hp n hn).solve ?_⟩
  rintro _ (rfl|rfl)
  · exact g
  · exact g'

end transport

section small

variable {K : Scale} {b : ℝ}

/-- Turn unit-scale symbols into one internal cost for through-order-n pds. -/
lemma cost_of_sym {f : ℋ TenF} {n : ℕ} {R : ℋ (Set (X 4))}
    (h : ∀ x : ℋ (X 4), Ev (x ∈ R) → K.g.Sym n f x 1 (K.val ^ b)) :
    ∃ r : ℋ ℝ, K.Bd b r ∧ Ev (0 < r ∧ COn n f R ∧
      ∀ x ∈ R, ∀ w : List (Fin 4), w.length ≤ n → ‖pds w f x‖ ≤ r) := by
  obtain ⟨reg, r, bd, cost⟩ := Gauge.uniformJet (R := 1) h n le_rfl
  refine ⟨r, Scale.Bd.of_dom bd, ?_⟩
  evt [reg, cost]
  refine ⟨(Real.rpow_pos_of_pos K.pos b).trans_le ((le_abs_self _).trans cost.1),
    reg, fun x hx w lw => ?_⟩
  simpa only [abs_one, one_pow, mul_one] using cost.2 w lw x hx

lemma widen {a : ℋ ℝ} (bd : K.Bd b a) (hp : Ev (0 < a)) :
    ∃ r : ℋ ℝ, K.Bd b r ∧ Ev (0 < r) ∧ Ev (a ≤ r) ∧ ∀ C : ℝ, Ev (C*a ≤ r) := by
  have l : Ev (1 ≤ Real.log K.val) := K.log_tendsto.eventually (eventually_ge_atTop 1)
  refine ⟨a * Real.log K.val, by simpa using bd.mul K.log_mag.1, ?_, ?_, ?_⟩
  · evt [hp, l]
    exact mul_pos hp (zero_lt_one.trans_le l)
  · evt [hp, l]
    exact le_mul_of_one_le_right hp.le l
  · intro C
    evt [hp, K.log_tendsto.eventually (eventually_ge_atTop C)] with hp h
    exact (mul_comm C a).le.trans (mul_le_mul_of_nonneg_left h hp.le)

end small

section lab
open scoped EO

/-- Approximation G (Eulerian), and internal residual correction z.
Force small through m; smooth enough for solving the order-m wave.
The choice of correction sizes below does not depend on thin regions. -/
structure Supply (s : Station c) (B : TenF) (K : Scale) (b : ℝ) (G z : ℋ TenF) : Prop where
  base : Base s
  pos : 0 < b
  cool : Cool s B
  repeatG : Ev (Periodic G s.L)
  repeatZ : Ev (Periodic z s.L)
  smooth : Ev (COn (m c + 5) G (tube 0.8))
  cv : ∀ (x : ℋ (X 4)) (y : X 4), Ev (x ∈ tube 0.8) → Cv x y → CvJet (m c + 5) G x B y

  sym : ∀ (x : ℋ (X 4)) (y : X 4), Ev (x ∈ tube 0.8) → Cv x y →
    K.g.Sym (m c) z x 1 (K.val ^ (-b))

/-- Small perturbation on a slice that retains the field on W. -/
structure Alteration (c : Source.Config) (W : Region) (υ t : ℝ) (w : TenF) : Prop where
  size : ∀ y, y 0 = t → JetBound (m c - 3) w y υ
  zero : ∀ y ∈ W.carrier, y 0 = t → w y = 0

private lemma noop {W : Region} {υ t : ℝ} (h : 0 ≤ υ) : Alteration c W υ t 0 :=
  ⟨fun _ _ => ⟨contDiffAt_const, fun k _ => by simpa using h⟩, fun _ _ _ => rfl⟩

/-- Region pair. Across both boundaries: metric temporal with outflow
barrier, robust under all alterations of size υ. -/
structure LabSets (s : Station c) (G z : TenF) (υ : ℝ) (W D : Region) : Prop where
  sub : W.carrier ⊆ D.carrier
  inner : W.Valid
  outer : D.Valid
  echoW : W.Echo s.L
  echoD : D.Echo s.L
  mem : D.carrier ⊆ tube 0.5
  zero : EqOn z 0 W.carrier
  guard : ∀ x ∈ D.carrier, ∀ w, Alteration c W υ (x 0) w →
    Temporal (tensor (G+w) x) ∧
    (x ∈ frontier W.carrier → Aug.Barrier W.carrier (tensor (G+w) x) x) ∧
    (x ∈ frontier D.carrier → Aug.Barrier D.carrier (tensor (G+w) x) x)

/-- Region hypotheses to apply the contraction. -/
structure LabThin (s : Station c) (G z : ℋ TenF) (υ : ℋ ℝ) (W D : ℋ Region) : Prop where
  sets : Ev (LabSets s G z υ W D)
  fixed : ∃ a, Ev (D.aperture = a)
  close : ∀ ε : ℝ, 0 < ε → Ev (∀ x ∈ D.base, ∃ y ∈ W.base, ‖x-y‖ ≤ ε)

/-- Achieves the desired change z of residual on D. -/
structure Repair (s : Station c) (G z : TenF) (υ : ℝ) (W D : Region) (w : TenF) : Prop where
  size : ∀ x, JetBound (m c - 3) w x υ
  zero : EqOn w 0 W.carrier
  periodic : Periodic w s.L
  solves : EqOn ((nearOp s).F (G+w)) ((nearOp s).F G + z) D.carrier

variable {K : Scale} {b : ℝ} {B : TenF} {G z : ℋ TenF}

private lemma tor_cost (h : Supply s B K b G z) :
    ∃ δ : ℋ ℝ, K.Bd (-b) δ ∧ Ev (0 < δ) ∧
      Ev (∀ x, JetBound (m c) (z ∘ clip) x δ) := by
  have sym (x : ℋ (X 4)) (hx : Ev (x ∈ cell 0 s.L)) :
      K.g.Sym (m c) (z ∘ clip) x 1 (K.val ^ (-b)) := by
    obtain ⟨y, _, cv⟩ := exists_cv_mem cell_compact hx
    have cj := CvJet.fixed (clip_reg (k := m c)) cv
    exact (h.sym _ _ (by evt []; exact clip_mem) cj.val).comp
      cj.sym.of_ordinary.drift.fits_one
  obtain ⟨δ, bd, cost⟩ := cost_of_sym (R := cell 0 s.L) sym
  let A := (↑(4 : ℕ) : ℝ)^(m c)
  have pos : 0 < A := pow_pos (by norm_num) _
  refine ⟨A * δ, ?_, cost.mono (fun h => mul_pos pos h.1), ?_⟩
  · exact Scale.Bd.of_dom <| by
      simpa only [one_mul] using (Gauge.Dom.const A).mul_real bd.dom
  evt [cost, h.repeatZ] with cost p
  intro x
  obtain ⟨d, p, xd⟩ := (clip_both p).cell h.cool.red.period x
  have bound := JetBound.of_pds (by decide) (cost.2.1 _ xd) (cost.2.2 _ xd)
  exact bound.translate.congr (Eventually.of_forall fun y => (p y).symm)

private lemma fence_wp {D : Region} {u x} (ht : Temporal (tensor u x))
    (b : Aug.Barrier D.carrier (tensor u x) x) :
    Aug.Barrier D.carrier (wp (u x)).metric x := by
  obtain ⟨f, hf, step, sign⟩ := b
  exact ⟨f, hf, step, fun v hv => sign v (ht.wpOf_timelike.mp hv)⟩

private def setup (G z : TenF) (δ σ τ υ : ℝ) (W D : Region) : Pack IdS :=
  ⟨D, W, G ∘ clip, z ∘ clip, δ, σ, τ, υ⟩

private lemma valid_setup (h : Base s) (t : Cool s B)
    (n hn) {G z : TenF} {δ σ τ υ : ℝ} {W D}
    (g : LabSets s G z υ W D) (pG : Periodic G s.L) (pz : Periodic z s.L)
    (reg : COn (m c + 5) G (tube 0.8))
    (cost : ∀ x, JetBound (m c) (z ∘ clip) x δ)
    (pos : 0 < δ) (l : δ ≤ σ) (m' : σ ≤ τ) (u : τ ≤ υ) :
    (setup G z δ σ τ υ W D).Valid (framed h t n hn) := by
  have eq {x} (hx : x ∈ D.carrier) : clip x = x :=
    (clip_near (g.mem hx)).self_of_nhds
  refine ⟨g.outer, g.inner, g.echoD, g.echoW, g.sub, clip_both pG, clip_both pz,
    fun x _ => (reg _ clip_mem).comp _ clip_reg, cost, ?_, ?_, ?_, pos, l, m', u⟩
  · intro x hx
    change z (clip x) = _
    rw [eq (g.sub hx)]
    exact g.zero hx
  · intro x hx
    change Aug.Barrier W.carrier (wp (G (clip x))).metric x
    have xd := g.sub (g.inner.closed.frontier_subset hx)
    rw [eq xd]
    obtain ⟨t, b, _⟩ := g.guard x xd _ (noop <| pos.le.trans (l.trans (m'.trans u)))
    simpa only [add_zero] using fence_wp t (b hx)
  · intro x hx v small match'
    have xd := g.outer.closed.frontier_subset hx
    let w := v - G ∘ clip
    have a : Alteration c W υ (x 0) w :=
      ⟨small, fun y hy t => sub_eq_zero.mpr (match' y hy t)⟩
    have val : (G+w) x = v x := by
      change G x + (v x - G (clip x)) = _
      rw [eq xd, add_sub_cancel]
    obtain ⟨t, _, b⟩ := g.guard x xd _ a
    change Aug.Barrier D.carrier (wp (v x)).metric x
    rw [← val]
    exact fence_wp t (b hx)

private lemma resid_clip {ι : Type} [Fintype ι] (q : QEq ι)
    {x} (hx : x ∈ tube 0.5) (u : Field ι) :
    resid (q.rebase clip) u x = resid q u x := by
  have cx : clip x = x := (clip_near hx).self_of_nhds
  simp only [resid, Pi.sub_apply, QSym.acc, QSym.vel, QSym.rebase, cx]

private lemma repair_setup (h : Base s) (t : Cool s B)
    (n hn) {G z : TenF} {δ σ τ υ : ℝ} {W D}
    (g : LabSets s G z υ W D) (reg : COn (m c + 5) G (tube 0.8))
    {w} (r : Return (framed h t n hn) (setup G z δ σ τ υ W D) w) :
    Repair s G z υ W D w := by
  have size : ∀ x, JetBound (m c - 3) w x υ := r.size
  refine ⟨size, r.zero, r.periodic, fun x hx => ?_⟩
  have xd := g.mem hx
  have e : G =ᶠ[𝓝 x] G ∘ clip := (clip_near xd).mono fun _ a => congrArg G a.symm
  have hx' : x ∈ tube 0.8 := le_trans (show rad x ≤ 0.5 from xd) (by norm_num)
  have cg := (reg x hx').lower (show 2 ≤ (m c : ℕ∞) + 5 by enat_omega)
  have cw : CAt 2 w x := (size x).smooth.lower (by unfold m; enat_omega)
  have eq : resid ((op s).rebase clip) (G ∘ clip + w) x =
      resid ((op s).rebase clip) (G ∘ clip) x + z (clip x) := r.solves hx
  have cx : clip x = x := (clip_near xd).self_of_nhds
  rw [resid_clip _ xd, resid_clip _ xd, cx] at eq
  have ej : JEq x 2 (G+w) (G ∘ clip + w) := JEq.of_eq (cg.add cw) (e.add (EventuallyEq.refl _ w))
  have t₁ := (g.guard x hx _ (noop (size x).nonneg)).1
  rw [add_zero] at t₁
  have t₂ := (g.guard x hx w
    ⟨fun y _ => size y, fun _ hy _ => r.zero hy⟩).1
  rw [Pi.add_apply, ← op_F ej.left t₂, ← op_F cg t₁, resid_eq _ ej, eq, resid_eq _ (JEq.of_eq cg e)]

/-- Thin periodic correction; the sizes are chosen before the regions. -/
theorem Supply.solve (h : Supply s B K b G z) :
    ∃ υ : ℋ ℝ, K.Bd (-b) υ ∧
      ∀ W D : ℋ Region, LabThin s G z υ W D → Ev (∃ w, Repair s G z υ W D w) := by
  obtain ⟨δ, d, pd, cost⟩ := tor_cost h
  obtain ⟨σ, a, pa, da, rda⟩ := widen d pd
  obtain ⟨τ, e, pe, ae, rae⟩ := widen a pa
  obtain ⟨υ, u, _, eu, reu⟩ := widen e pe
  refine ⟨υ, u, fun W D g => ?_⟩
  let p : ℋ (Pack IdS) := fun [_] => setup G z δ σ τ υ W D
  have sch (n hn) : Scheme (framed h.base h.cool n hn) p := by
    refine ⟨?_, ?_, g.close, g.fixed, rda, rae, reu, u.cv_of_neg (neg_lt_zero.mpr h.pos)⟩
    · evt [g.sets, h.repeatG, h.repeatZ, h.smooth, cost, pd, da, ae, eu]
        with g pg pz sm cost pd da ae eu
      exact valid_setup h.base h.cool n hn g pg pz sm cost pd da ae eu
    · intro x y cv
      have cj := CvJet.fixed (clip_reg (k := (m c : ℕ∞)+5)) cv
      exact (h.cv _ _ (by evt []; exact clip_mem) cj.val).comp cj
  obtain ⟨n, hn, sol⟩ := frame_solve h.base h.cool sch (g.sets.mono fun g => g.mem)
  evt [sol, g.sets, h.smooth] with sol g sm
  obtain ⟨w, r⟩ := sol
  exact ⟨w, repair_setup h.base h.cool n hn g sm r⟩

end lab

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Thin
