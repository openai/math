module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Rig.SecondExteriorTraining
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Response -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPiece -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Bank -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Calm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Coeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Contraction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Memory -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.TrainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.PersistRim -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccelOp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Quiet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveRecipeEBlockCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Exterior retarded upgrade with a comparison operator

Proof of the retarded upgrade ([V] N4.1). First the classical ingredients:
compile the comparison system (trial wave operator with reference potential);
package the packet, local and memory conditions needed for `Train.retarded`
and `Bank.control`. Then the high-frequency limit: control the coefficients
of this *mixed* operator (the Hessian of the trial metric can be large),
invoke `Harness.contraction` to get a uniform contraction for it, and pay the remaining
fixed costs from the diverging power budget.

Main results at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Rig

set_option autoImplicit false
noncomputable section

open ER Robust Robust.Train

-- begin internal

namespace Upgrade

open scoped Accelerate FastAdditive

open Cyl Set Filter MeasureTheory
open Wave hiding tube
open scoped Topology

/-! ## Ingredients for comparison (one system) -/

section
open StableAttractors.Extensions

/-! ### Compile the comparison operator

`loc` is the trial local operator; compiled on one period by `eBlock`.
`mixed` and `block`: keep trial principal and transport terms and
channels, switch potential back to reference. Because of this mix,
we re-check the ingredients of a periodic compilation (needed
for monodromy contraction and `Bank.Line`).
-/

abbrev PieceOK (b : Rig) (a : TenF) := Piece 220 .supp b.R 0 b.L b.L b.par a
abbrev loc (b : Rig) (a : TenF) := (b.law.freeze a).eWave a
abbrev eBlock (b : Rig) (a : TenF) := b.par.eBlock a
abbrev P (b : Rig) (a : TenF) := b.law.linF a
abbrev Q (b : Rig) (a : TenF) :=
  comparison (P b a) b.g a (b.law.freeze b.g) (b.law.freeze a)

/-- Replace only the potential (undifferentiated unknown). -/
def mixed (b : Rig) (a : TenF) : LinearEq IdS :=
  replacePot (loc b a) (loc b b.g)

def block (b : Rig) (a : TenF) : LinearBlock IdS :=
  {eBlock b a with eqn := mixed b a}

variable {b : Rig} {a u v : TenF} {x : X 4} {T d : ℝ}

lemma high (b : Rig) : 220 ≤ (b.q : ℕ∞) + 300 := by
  exact_mod_cast (show 220 ≤ b.q + 300 by omega)

lemma piece (h : b.Sound) : PieceOK b b.g := by
  simpa only [zero_add] using h.cycle.piece.lower (high b)

/-- Periodic compilation plus explicit expression (everywhere on the tube)
through a local equation with cap response. -/
structure Form (b : Rig) (a : TenF) (op : TenF → TenF)
    (w : LinearEq IdS) (z : LinearBlock IdS) : Prop
    extends Compiled 200 .supp b.R 0 b.L z w op where
  sound : b.Sound
  pa : PieceOK b a
  eq {u : TenF} {x : X 4} : x ∈ tube b.R → CAt 2 u x →
    op u x = (w x).lhs u x - accel (a x) (b.law.cap u x)

lemma only (h : b.Sound) : E5.CapOnly b.par := h.cycle.cap rfl

lemma P_eq (h : b.Sound) :
    P b a u x = (b.law.freeze a).linF a u x - accel (a x) (b.law.cap u x) :=
  (only h).linF _ _ _ _ _

lemma formP (h : b.Sound) (pa : PieceOK b a) : Form b a (P b a) (loc b a) (eBlock b a) := by
  refine ⟨pa.e (by decide), h, pa, fun {u x} hx hu => ?_⟩
  rw [P_eq h, Frozen.linF_eq_acc _ (pa.temporal x hx) hu]
  rfl

lemma chans (b : Rig) (a : TenF) : (block b a).channels = (eBlock b a).channels := rfl

lemma block_eqn : (block b a).eqn = mixed b a := rfl

abbrev potential (b : Rig) (a : TenF) := pot (b.law.freeze a) a

lemma pot_shift {r : ℝ} (per : Cyl.Periodic (loc b a) r) :
    shift r (potential b a u) = potential b a (shift r u) := by
  funext x i
  have he' : (b.law.freeze a).eWave a (x + X.cons r 0) = loc b a x := per x
  unfold shift potential pot
  rw [he']

lemma swap {f : Ten ℝ} (hp : P b a u x = (loc b a x).lhs u x - f) :
    Q b a u x = (mixed b a x).lhs u x - f := by
  have e : (mixed b a x).acc u x =
      (loc b a x).acc u x - potential b a u x + potential b b.g u x :=
    replacePot_acc (loc b a) (loc b b.g) u x
  change P b a u x + potential b a u x - potential b b.g u x = _
  rw [hp, Coeff.lhs, Coeff.lhs, e]
  abel

lemma force_eq {w z : LinearBlock IdS} (he : w.channels = z.channels) :
    w.force u v = z.force u v := by unfold LinearBlock.force; rw [he]

lemma resid_formula (w : LinearBlock IdS) :
    w.resid u x = (w.eqn x).lhs u x - w.force u (pd 0 u) x :=
  (sub_sub _ _ _).symm

lemma formQ (h : b.Sound) (pa : PieceOK b a) : Form b a (Q b a) (mixed b a) (block b a) := by
  have p := formP h pa
  have g := formP h (piece h)
  have reg : COn 200 (mixed b a) (tube b.R) :=
    fun x hx => replacePot_cAt (p.reg x hx) (g.reg x hx)
  have per : Cyl.Periodic (mixed b a) (b.L - 0) :=
    replacePot_periodic p.periodic g.periodic
  exact {
    sound := h
    pa := pa
    eq := fun hx hu => swap (p.eq hx hu)
    valid := by
      have v := p.valid
      apply pa.valid _ rfl
      · intro _
        unfold LinearBlock.Internal
        rw [chans]
        exact v.internal rfl
      refine ⟨fun x hx => reg x hx.2, fun x hx => ER.wp_good (pa.temporal x hx.2), ?_⟩
      rw [chans]
      exact v.channels
    eqn := fun _ _ => rfl
    periodic := per
    reg := reg
    seam := by
      refine ⟨?_, p.seam.act⟩
      intro w _ x _
      rw [block_eqn]
      simpa only [← X.cons_add, sub_zero, zero_add, add_zero] using
        (Function.Periodic.pds per w (X.cons 0 x)).symm
    resid := by
      intro u hu x hx
      rw [resid_formula, block_eqn, force_eq (chans ..)]
      symm
      apply swap
      rw [← p.resid hu hx, resid_formula, p.eqn hx]
    comm := by
      intro m u
      let t := (m : ℝ) * (b.L - 0)
      change shift t (P b a u) + shift t (potential b a u) - shift t (potential b b.g u) = _
      rw [p.comm m u, pot_shift (p.periodic.int_mul m), pot_shift (g.periodic.int_mul m)]
      rfl
  }

/-! ### Feedback and packets

Caps are the only channels in the rig. Delay means they give no
contribution on a slab when sensors there don't see the support;
in particular a packet-supported field only feels the local operator. -/

lemma span (ht : 0 < T) : Span (Icc 0 T) := .inr ⟨T, ht, rfl⟩

lemma cap_zero (h : b.Sound) (ht : 0 < T) (hx : x ∈ cylinder b.R T)
    (hz : ∀ c ∈ b.par.cap, ∀ y ∈ tsupport c.sensor, ∀ n : ℤ,
      y + X.cons (n * b.L) 0 ∈ cylinder b.R T → u (y + X.cons (n * b.L) 0) = 0) :
    b.law.cap u x = 0 := by
  obtain ⟨_, hd, hm⟩ := h.memory
  obtain ⟨n, x, hx0, rfl⟩ := exists_base 0 hm.pos x
  refine (hm.to_base n hx0 u).self_of_nhds.trans ?_
  have hg : ER.response b.par.cap (shift (n * b.L) u) =ᶠ[𝓝 x] ER.response b.par.cap 0 :=
    response_congr fun c hc ha y hy =>
      hz c hc y hy n (Sound.cap_mem (span ht) hd hx.1
        (hm.maps hx0 (hm.repeats.toChannelsOn.sample hc ha hy)))
  rw [hg.self_of_nhds, response_zero]
  rfl

lemma packet (h : b.Sound) (ht : 0 < T) (ps : Finset Packet)
    (hs : ∀ c ∈ b.par.cap, ∀ x ∈ tsupport c.sensor, ∀ n : ℤ, ∀ p ∈ ps,
      x + X.cons (n * b.L) 0 ∉ p.image)
    (hu : ∀ x ∈ cylinder b.R T, u x ≠ 0 → ∃ p ∈ ps, x ∈ p.image) :
    EqOn (P b a u) ((b.law.freeze a).linF a u) (cylinder b.R T) := by
  intro x hx
  have hz : b.law.cap u x = 0 := by
    apply cap_zero h ht hx
    intro c hc y hy n hy'
    by_contra hn
    obtain ⟨p, hp, he⟩ := hu _ hy' hn
    exact hs c hc y hy n p hp he
  rw [P_eq h, hz, (accel_linear _).map_zero, sub_zero]

section
variable {op w z} (p : Form b a op w z)
include p

lemma Form.linked : Linked .supp b.disk b.L z w :=
  ⟨p.valid, p.valid.internal rfl, p.eqn, p.reg, by simpa only [sub_zero] using! p.periodic⟩

lemma Form.sub (ht : 0 < T) (hu : Bank.Reg b.R T u) (hv : Bank.Reg b.R T v) :
    EqOn (op (u - v)) (op u - op v) (cylinder b.R T) := by
  intro x hx
  have he : b.law.cap (u - v) x = b.law.cap u x - b.law.cap v x :=
    (p.sound.cap_sub (span ht) hx.1 hv.smooth.continuousOn hu.smooth.continuousOn).self_of_nhds
  replace hu := hu.smooth x hx
  replace hv := hv.smooth x hx
  have hd : CAt 2 (u - v) x := hu.sub hv
  rw [p.eq hx.2 hd, Pi.sub_apply, p.eq hx.2 hu, p.eq hx.2 hv, he, Coeff.lhs_sub _ hu hv,
    (accel_linear _).map_sub]
  exact sub_sub_sub_comm ..

lemma Form.cont (hu : Bank.Reg b.R T u) : ContinuousOn (op u) (cylinder b.R T) := by
  refine ContinuousOn.congr (f := fun x => (w x).lhs u x - accel (a x) (b.law.cap u x))
    ?_ fun x hx => p.eq hx.2 (hu.smooth x hx)
  intro x hx
  have d := hu.smooth x hx
  have lhs := (d.pds [0, 0] (l := 0) (by decide)).sub
    (((p.reg x hx.2).lower (l := 0) (by decide)).acc d)
  have gain := (accelOp_cAt (p.pa.temporal x hx.2)).continuousAt.comp
    (p.pa.field x hx.2).continuousAt
  have cap := (p.sound.smooth_cap u).continuous.continuousAt (x := x)
  exact (lhs.continuousAt.sub (gain.clm_apply cap)).continuousWithinAt

end

/-! ### Fixed costs for the comparison -/

def ReadBound (b : Rig) (d C : ℝ) :=
  ∀ {T u}, 0 < T → Bank.Reg b.R T u → ∀ x ∈ cylinder b.R T,
    ∀ A ≥ 0, (∀ r ∈ Icc 0 (x 0 - d), Bank.j b.R u r ≤ A) →
    ‖b.law.cap u x‖ ≤ C * A

lemma read_bound (hm : Memory ⊤ b.L b.disk d b.par.cap) (hd : 0 < d) : ∃ C > 0, ReadBound b d C := by
  obtain ⟨C, hc, he⟩ := hm.bound [] le_top
  refine ⟨C, hc, ?_⟩
  intro T u ht hu x hx A ha hj
  refine he x u A ha fun r hr => ?_
  have hc : Continuous (X.cons (d := 3) r) :=
    X.continuous_cons.comp (continuous_const.prodMk continuous_id)
  have t := Sound.lag_mem (span ht) hd hx.1 hr
  have hs : MapsTo (X.cons r) b.disk (cylinder b.R T) := fun _ hy => ⟨t, hy⟩
  refine ⟨hu.smooth.continuousOn.comp hc.continuousOn hs,
    le_trans ?_ (hj r ⟨t.1, le_sub_iff_add_le.mpr hr.1⟩)⟩
  have cont : ContinuousOn (slice (Train.first u) r) b.disk :=
    (Bank.first_cont hu.smooth).comp hc.continuousOn hs
  exact norm2_mono (memLp_compact (ball_compact _) cont)
    fun y => norm_le_pi_norm (slice (Train.first u) r y) none

abbrev mon (b : Rig) (a : TenF) :=
  (block b a).mono 1 .supp (ball b.R) 0 b.L

lemma line (h : b.Sound) (pa : PieceOK b a)
    {cost gain read : ℝ}
    (hr : ReadBound b d read)
    (hb : Budget (mixed b a) b.bufferSet cost)
    (hgn : 0 ≤ gain) (hg : ∀ x ∈ tube b.R, ‖accelOp (a x)‖ ≤ gain) :
    Bank.Line b.R b.L d (max cost (gain * read)) a (Q b a) (block b a) := by
  have q := formQ h pa
  refine {
    valid := q.valid
    seam := q.seam
    resid := fun hu => q.resid hu.smooth
    comm := fun m u => by simpa only [sub_zero] using q.comm m u
    periodic := pa.periodic_g
    buffer := ⟨_, h.width, hb.reg, hb.cost.raise hb.reg (le_max_left ..)⟩
    cont := fun _ => q.cont
    sub := q.sub pa.pos
    delay := ?_
  }
  intro T u ht hu x hx A ha hj
  have he := q.eq hx.2 (hu.smooth x hx)
  have wave := hb.error u (h.buffer_of hx)
  rw [Energy.norm_error_time] at wave
  rw [add_assoc]
  refine wave.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)) ?_)
  rw [he]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl ?_)
  refine ((accelOp _).le_of_opNorm_le (hg x hx.2) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (hr ht hu x hx A ha hj) hgn).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) ha

end

variable {K : Scale} {b : Rig} {x : ℋ (X 4)} {p : X 4} {L R : ℝ}

/-! ## Supplying the comparison in the high-frequency limit -/

structure Team (b : Rig) (K : Scale) (δ : ℝ) (a : ℋ TenF) : Prop where
  trained : b.Trained
  trial : b.Training K δ a
  pos : 0 < δ

namespace Team
open scoped Dominance
variable {δ : ℝ} {a : ℋ TenF} (h : Team b K δ a)
include h

lemma sound : b.Sound := h.trained.1
lemma sub : tube b.R ⊆ b.bufferSet := fun _ hx => le_trans hx h.sound.width.le
lemma inside (hx : Ev (x ∈ tube b.R)) : Ev (x ∈ b.bufferSet) := hx.mono fun h' => h.sub h'
lemma base : PieceOK b b.g := piece h.sound
lemma reg : COn 220 b.g b.bufferSet := h.sound.reg.lower (high b)

/-! ### First-order limits (also on the buffer) -/

lemma ref_limit (hx : Ev (x ∈ b.bufferSet)) : ∃ p ∈ b.bufferSet, CvJet 220 b.g x b.g p := by
  obtain ⟨p, hp, j⟩ := (PeriodCompact.tube h.base.pos _).jet_limit
    (Ev.all h.base.periodic_g) (fun _ _ _ hp => CvJet.fixed (h.reg _ hp)) hx
  exact ⟨p, hp.1, j⟩

lemma da (hx : Ev (x ∈ b.bufferSet)) : Ev (DifferentiableAt ℝ a x) :=
  (hx.and h.trial.smooth).mono fun ⟨hx, hf⟩ => (hf x hx).diff (by decide)

lemma dg (hx : Ev (x ∈ b.bufferSet)) : Ev (DifferentiableAt ℝ b.g x) :=
  hx.mono fun hx => (h.reg x hx).diff (by decide)

lemma pw (hx : Ev (x ∈ b.bufferSet)) : Pw K (a x - b.g x, grad4 a x - grad4 b.g x) := by
  refine Scale.not_lo_iff.mpr ⟨-0.08, by norm_num, (h.trial.close x hx).congr ?_⟩
  evt [h.da hx, h.dg hx] with da dg
  have e : grad4 (a - b.g) x = grad4 a x - grad4 b.g x := by
    funext i
    exact pd_sub i da dg
  rw [e]

lemma cv : JetsCv 1 b.bufferSet a b.g := by
  intro x hx p hp hc
  refine (CvJet.fixed ((h.reg p hp).lower (by decide)) hc).perturb_pds ?_ ?_
  · exact .of_ev ((hx.and h.trial.smooth).mono fun ⟨hx, hr⟩ => (hr x hx).lower (by decide))
  rintro (_|⟨i, _|⟨_, _⟩⟩) hw
  · exact (h.pw hx).fst.cv_zero
  · exact ((h.pw hx).snd.eval i).cv_zero
  · norm_cast at hw

lemma lim (hx : Ev (x ∈ b.bufferSet)) : ∃ p ∈ b.bufferSet, CvJet 1 a x b.g p := by
  obtain ⟨p, hp, j⟩ := (PeriodCompact.tube h.base.pos _).jet_limit h.trial.periodic h.cv hx
  exact ⟨p, hp.1, j⟩

lemma temporal : Ev (∀ x ∈ b.bufferSet, Temporal (unpack (a x))) :=
  E5.temporal_persists h.sound.temporal h.base.pos h.trial.periodic
    fun x hx p hp hc => (h.cv x hx p hp hc).val

lemma rim : Ev (E5.Rim .supp b.R a) :=
  h.base.rim.persists h.base.pos h.trial.periodic fun x hx p hp hc =>
    (h.cv x (h.inside hx) p (h.sub hp) hc).val

lemma trial_piece : Ev (PieceOK b a) := by
  evt [h.trial.smooth, h.temporal, h.rim, h.trial.periodic] with hr ht hrim hp
  exact { h.base with
    field := fun x hx => hr x (h.sub hx)
    temporal := fun x hx => ht x (h.sub hx)
    rim := hrim
    periodic_g := hp }

/-! ### Reference data -/

lemma caps (u : TenF) :
    b.law.freeze u = {b.par.base with f := b.par.base.f + b.law.cap u} :=
  (only h.sound).freeze _ _ _

lemma data_base_sym (hx : Ev (x ∈ b.bufferSet)) : ordinary.Sym 6 (b.data b.g) x 1 1 :=
  h.sound.data_periodic.sym_tube h.base.pos ((h.sound.data_reg _).lower (by norm_cast; omega)) hx

lemma data_gap : ordinary.Sym 6 (b.data a - b.data b.g) x 1 (K.val ^ (-0.07 : ℝ)) := by
  have ca : Ev (ContinuousOn a (b.box univ)) :=
    h.trial.smooth.mono fun h' => h'.continuousOn.mono fun _ hx => h.sub hx.2
  have cg : ContinuousOn b.g (b.box univ) := h.reg.continuousOn.mono fun _ hx => h.sub hx.2
  have bd (y : ℋ (X 4)) (hy : Ev (y ∈ b.box univ)) :
      ordinary.Dom ((a - b.g) y) (K.val ^ (-0.07 : ℝ)) := by
    have hc := h.trial.close y (hy.mono h.sound.buffer_of)
    change ordinary.Dom (a y - b.g y) _
    dominance only [hc]
  have d := h.sound.response_bound (ca.mono fun c => c.sub cg) bd x 6
  exact d.congr (ca.mono fun c => h.sound.data_sub (Or.inl rfl) trivial cg c)

lemma datadiff : Ev (∀ x, ‖b.data a x - b.data b.g x‖ ≤ size K.val) := by
  refine Ev.forall_iff.mpr fun x => ?_
  have d := (h.data_gap (x := x)).val
  have hb : K.Bd (-0.07) ((b.data a - b.data b.g) x) := by dominance only [d]
  exact hb _ (by norm_num)

lemma data_poly (hx : Ev (x ∈ b.bufferSet)) : CMod K 6 (b.data a) x := by
  have hs := (h.data_gap.mono (t := 1) (by dominance only)).add (h.data_base_sym hx)
  simp only [Pi.sub_apply, sub_add_cancel] at hs
  exact .mk_sym fun _ _ => hs.of_ordinary

/-! ### Coefficient contrast

The potential in the comparison is fixed. The remaining coefficients
use only the first derivatives and the auxiliary value (here
unchanged since the rig uses only cap channels).
-/
lemma mixed_close (hx : Ev (x ∈ b.bufferSet)) : Tame K b.ref (loc b a) x := by
  obtain ⟨p, hp, j⟩ := h.ref_limit hx
  have g : Cv (grad4 b.g x) (grad4 b.g p) :=
    tendsto_pi_nhds.mpr fun i => j.cv [i] (show (1 : ℕ∞) ≤ 220 by decide)
  refine eWave_close (s := b.law.freeze a) (t := b.law.freeze b.g)
    (h.da hx) (h.dg hx) j.val (h.sound.temporal p hp)
    g.dom (h.pw hx).fst (h.pw hx).snd ?_ ?_
  · simp only [h.caps, sub_self]
    exact Pw.zero
  · exact (h.data_base_sym hx).val.mono_left (Ev.all
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        fun i => norm_le_pi_norm (b.data b.g x) (.a i)))

omit h in
lemma fixed_mod {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} {k : ℕ} (hL : 0 < L)
    (per : Cyl.Periodic f L) (reg : COn k f (Cyl.tube R)) (hx : Ev (x ∈ Cyl.tube R)) :
    CMod K k f x :=
  .mk_sym fun _ _ => per.sym_tube hL reg hx

lemma ref_reg : COn 6 b.ref b.bufferSet :=
  h.sound.ref_reg.lower (by norm_cast; omega)

lemma loc_poly (hx : Ev (x ∈ b.bufferSet)) : CMod K 6 (loc b a) x := by
  obtain ⟨p, hp, j⟩ := h.lim hx
  refine eWave_mod (s := b.law.freeze a) ⟨?_, ?_⟩ (h.data_poly hx) j.val (h.sound.temporal p hp)
  · evt [hx, h.trial.smooth] with hx hs
    exact (hs x hx).lower (by decide)
  · exact fun w hlen => h.trial.poly x hx w (hlen.trans (by decide))

lemma mixed_poly (hx : Ev (x ∈ b.bufferSet)) : CMod K 6 (mixed b a) x :=
  replacePot_mod (h.loc_poly hx) (fixed_mod h.base.pos h.sound.ref_periodic h.ref_reg hx)

/-! ### Uniform bounds: monodromy contraction, coefficients -/

lemma jetcv : JetsCv 1 (cylinder b.R b.L) a b.g :=
  fun x hx y hy => h.cv x (hx.mono fun hx => h.sub hx.2) y (h.sub hy.2)

lemma settings_cv : SettingsCv 1 (cylinder b.R b.L) b.par b.par :=
  .fixed (h.base.lower (by decide)).block.base

lemma channels :
    CvList (LFConv b.disk 0 b.L) (block b a).channels (eBlock b b.g).channels := by
  simp only [chans]
  refine (BlockOK.cv_channels (k := 0)
    (h.base.lower (by decide)).block h.settings_cv h.jetcv
    (h.trial_piece.mono fun hp => (hp.lower (by decide)).block)).mono ?_
  rintro f g ⟨hs, ha⟩
  refine ⟨fun hx hc => (hs _ hx _ (hc.mem_closed (Bank.compact ..).isClosed hx) hc).val, ?_⟩
  intro r hr
  unfold norm2
  rw [← Real.sqrt_zero]
  have hc := ball_compact b.R
  have : IsFiniteMeasure (volume.restrict b.disk) :=
    isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  refine Tendsto.sqrt (cv_integral_finite_zero (ae_restrict_mem hc.measurableSet) ?_)
  intro y hy
  have hx : Ev (X.cons r y ∈ cylinder b.R b.L) := hr.and hy
  obtain ⟨p, hp, hl⟩ := exists_cv_mem (Bank.compact ..) hx
  have hj := ha _ hx p hp hl
  simpa only [sub_self, norm_zero, sq, mul_zero] using!
    ((hj.val.sub (hl.post hj.reg.continuousAt)).norm.pow 2)

lemma harness : Harness K .supp b.disk b.L (block b a) (eBlock b b.g) (mixed b a) (loc b b.g) where
  base := (formP h.sound h.base).linked
  trial := h.trial_piece.mono fun hp => (formQ h.sound hp).linked
  poly _ hx w hw := (h.mixed_poly (h.inside hx)).bound w (hw.trans (by decide))
  contrast := .of_close (fun _ hx => h.mixed_close (h.inside hx))
  boundary _ _ _ _ hx := h.mixed_close (h.inside hx)

lemma contract :
    ∃ n : ℕ, 0 < n ∧ Ev (‖mon b a ^ n‖ ≤ 1/4) := by
  refine h.harness.contraction h.channels ?_ ?_ (by norm_num)
  · simpa only [E5.Decay, zero_add, Nat.cast_one] using h.sound.decay 1 le_rfl (by omega)
  · simpa only [zero_add] using h.trained.2

lemma gain : ∃ C > 0, Ev (∀ x ∈ tube b.R, ‖accelOp (a x)‖ ≤ C) := by
  refine Gauge.Dom.uniform_ordinary_one (x := fun x => accelOp (a x)) fun x hx => ?_
  obtain ⟨p, hp, j⟩ := h.lim (h.inside hx)
  exact (j.val.post (accelOp_cAt (h.sound.temporal p hp)).continuousAt).dom

lemma calm (hx : Ev (x ∈ b.bufferSet)) : ∃ c, Calm (mixed b a) x c := by
  obtain ⟨p, hp, j⟩ := (PeriodCompact.tube h.base.pos _).jet_limit
    (Ev.all h.sound.ref_periodic) (fun _ _ _ hp => CvJet.fixed (h.ref_reg _ hp)) hx
  exact ⟨b.ref p, (h.mixed_close hx).calm j (ER.wp_good (h.sound.temporal p hp.1))
    ((h.loc_poly hx).reg.and ((hx.and h.temporal).mono fun ⟨hx, ht⟩ => ER.wp_good (ht x hx)))⟩

lemma budget : ∃ C, 1 ≤ C ∧ Ev (Budget (mixed b a) b.bufferSet C) := by
  obtain ⟨C, e⟩ := Calm.collect fun _ hx => h.calm hx
  have hc := e.mono fun h => h.1
  exact ⟨C, Ev.const_iff.mp (hc.mono fun h => h.one), hc⟩

/-! ### Consequences in the train scale -/

local notation "H" => K.val ^ δ

lemma big : Tendsto (fun (_ : Cur) => H) curU atTop :=
  (tendsto_rpow_atTop h.pos).comp K.tendsto

lemma big_le {E : Type} [NormedAddCommGroup E] {f : ℋ E} {e}
    (hc : Cv f e) : Ev (‖f‖ ≤ H) :=
  Scale.Bd.of_tendsto (K := K) hc _ h.pos

lemma jets {k : ℕ} {f : ℋ TenF} (hp : p ∈ b.bufferSet) (hj : CvJet k f x b.g p) :
    Ev (Jets k f x H ∧ Safe (f x) H) := by
  have hw : Ev (∀ w : List (Fin 4), w.length ≤ k → ‖pds w f x‖ ≤ H) :=
    Ev.forall_words fun w hw => h.big_le (hj.cv w (by exact_mod_cast hw))
  have ht := h.sound.temporal p hp
  have hd := left_ne_zero_of_mul_eq_one (mul_normalizer ht)
  evt [hw, hj.uc k le_rfl, (temp_cv hj.val ht).1,
    h.big_le (hj.val.post (invTen_cAt ht.lorentz.det).continuousAt),
    h.big_le (hj.val.post (normalizer_cAt ht.lorentz.det hd).continuousAt)]
    with hw hreg ht hi hn
  exact ⟨⟨hreg, hw⟩, ht, hi, hn⟩

lemma refjets : Ev (∀ x ∈ tube b.R, Jets 2 b.g x H ∧ Safe (b.g x) H) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨p, hp, j⟩ := h.ref_limit (h.inside hx)
  exact h.jets hp (j.lower (by decide))

lemma bufferjets : Ev (∀ x ∈ b.bufferSet, Jets 1 a x H ∧ Safe (a x) H) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨p, hp, j⟩ := h.lim hx
  exact h.jets hp j

lemma control : Ev (∀ T > 0, Control b.R T H a (Q b a)) := by
  obtain ⟨d, hd, m⟩ := h.sound.memory
  obtain ⟨r, _, hr⟩ := read_bound m hd
  obtain ⟨g, hg0, hg⟩ := h.gain
  obtain ⟨c, hc1, hc⟩ := h.budget
  obtain ⟨n, hn, hv⟩ := h.contract
  have he := h.big.eventually (Bank.control hn h.sound.shape h.base.pos hd
    (M := max c (g * r)) (le_max_of_le_left hc1))
  evt [h.trial_piece, he, hg, hc, hv] with hs he hg hc hv
  have hline := line h.sound hs hr hc hg0.le hg
  exact fun _ ht => he hline hv ht

/-- Pay the hypotheses of the supported train estimate. -/
lemma supported :
    Ev (∀ T > 0, ∃ ps, Supported K.val H b.R T b.g a
      (b.law.freeze b.g) (b.law.freeze a) (P b a) ps) := by
  have hs : Ev (∀ x ∈ tube b.R, ‖b.data b.g x‖ ≤ H) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    have d := (h.data_base_sym (h.inside hx)).val
    have hb : K.Bd 0 (b.data b.g x) := by dominance only [d]
    exact hb _ h.pos
  have hc : Cv (b.R + 100/K.val) b.R := by
    simpa only [add_zero] using Tendsto.add (tendsto_const_nhds (x := b.R))
      (tendsto_const_nhds.div_atTop K.tendsto (a := 100))
  evt [hs, hc.ev (ge_mem_nhds h.sound.width), h.refjets, h.bufferjets, h.trial_piece,
    h.trial.packets, h.datadiff, h.control] with hs hw hr hb pa hp hd hc
  intro T ht
  obtain ⟨ps, hp, hpd, ho, hz⟩ := hp T ht
  have form := formP h.sound pa
  have cont f : ContinuousOn (b.law.freeze f).data (cylinder b.R T) :=
    (h.sound.data_reg f).continuousOn.mono fun _ hx => h.sub hx.2
  exact ⟨ps, {
    radius := ⟨(h.sound.one.trans h.sound.room).le, (h.sound.width.trans h.sound.small).le⟩
    time := ht
    ref := fun x hx => hr x hx.2
    settings := ⟨cont _, cont _⟩
    small := fun x hx => ⟨hs x hx.2, hd x⟩
    reg := fun x hx => (pa.field x hx.2).lower (by decide)
    buffer := fun x hx => hb x (le_trans hx.2 hw)
    tubes := hp
    disjoint := hpd
    outside := ho
    continuous := fun _ hu => form.cont (Bank.reg hu)
    sub := fun _ _ hu hv => form.sub ht (Bank.reg hu) (Bank.reg hv)
    smul := fun _ _ c _ _ => congrFun (h.sound.linF_smul _ _ c) _
    packet := fun _ _ => packet h.sound ht ps hz
    control := hc T ht
  }⟩

end Team

/-! ## Specialization to a constant trial -/

lemma vacuous {k H T : ℝ} (hk : 0 ≤ k) : b.Packets k H T b.g := by
  refine ⟨∅, by simp, by simp, fun x _ _ => ?_, by simp⟩
  rw [sub_self]
  refine ⟨contDiffAt_const, fun w _ => ?_⟩
  change ‖pds w (fun _ => (0 : Ten ℝ)) x‖ ≤ _
  rw [pds_zero, norm_zero]
  exact Real.rpow_nonneg hk _

lemma constant (h : b.Sound) (K : Scale) (δ) : b.Training K δ b.g := by
  have hp := piece h
  have hr := h.reg.lower (high b)
  refine ⟨Ev.all (fun [Cur] => hr), Ev.all (fun [Cur] => hp.periodic_g),
    ?_, fun x hx => (Team.fixed_mod hp.pos hp.periodic_g hr hx).bound,
    Ev.all (fun [Cur] _ _ => vacuous K.pos.le)⟩
  intro x _
  have hz [Cur] : grad4 (0 : TenF) x = 0 := by
    funext i
    exact pds_zero (x := x) (F := Ten ℝ) [i]
  simp only [hz, sub_self]
  exact Scale.Bd.zero

end Upgrade

open Upgrade Filter

-- end internal

/-- From stable reference dynamics and the trained packet decomposition,
obtain a power-cost retarded estimate for linearization at the trial field. -/
public theorem retarded_upgrade :
    ∃ δ > (0 : ℝ), ∀ {b : Rig} {K : Scale} {a : ℋ TenF},
      b.Trained → b.Training K δ a → Ev (b.Retarded a (K.val ^ 4)) := /-impl-/ by
  obtain ⟨δ, hδ, k₀, e⟩ := Train.retarded
  refine ⟨δ, hδ, ?_⟩
  intro b K a hb ha
  let h : Team b K δ a := ⟨hb, ha, hδ⟩
  evt [h.supported, K.large k₀, h.big.eventually (eventually_ge_atTop 2)] with hs hk hk2
  intro T A ht ha u hu hsup hd hf
  obtain ⟨ps, hp⟩ := hs T ht
  have hv : Candidate b.R T u := ⟨hu.lower (by decide), hsup, hd⟩
  refine (e _ hk _ ⟨hk2, le_rfl⟩ hp u hv A ha hf).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ K.one_lt.le (by decide)) ha.le

/-- The constant (no packets) case furnishes a fixed retarded estimate
for linearization at the reference. -/
public theorem Trained.base {b : Rig} (h : b.Trained) : ∃ D ≥ 1, b.Retarded b.g D := /-impl-/ by
  obtain ⟨δ, _, up⟩ := retarded_upgrade
  let K := Ep.K
  obtain ⟨i, hi⟩ := (up h (constant h.1 K δ)).exists
  let := i
  exact ⟨K.val ^ 4, one_le_pow₀ K.one_lt.le, hi⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Rig
