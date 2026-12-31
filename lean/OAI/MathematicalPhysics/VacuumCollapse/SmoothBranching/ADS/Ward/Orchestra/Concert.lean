module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Orchestra.Quartet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.ProbeAPI

/-!
# Probe identities and the metric interface

## Positive and real probes

Loose curvature criterion, passage to the optical delay input,
and the calibration formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Orchestra

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open MeasureTheory Filter
open RSec Echo Ext
open Collar (z put tail)
open scoped Matrix Real ContDiff ComplexConjugate Topology Matrix.Norms.Elementwise

open Ext.EE.Spot WAction

variable {x y : GravOsc} {h k : TDisk}

section Color
open WCart

lemma real_extract {a b : ℂ} (ha : conj a = a) (hb : conj b = b) :
    ((a - Complex.I*b).re : ℂ) = a ∧ ((-(a - Complex.I*b).im : ℝ) : ℂ) = b := by
  rw [Complex.conj_eq_iff_im] at ha hb
  constructor <;> apply Complex.ext <;> simp [ha, hb]

lemma real_pack (W : R4 ℂ) (r : ∀ a b c d, conj (W a b c d) = W a b c d) (i j k l) :
    WCart.pack (electric W) (magnetic W) i j k l = algebraMap ℝ ℂ
      (WCart.pack ((chiral Complex.I W).map Complex.re)
        (-((chiral Complex.I W).map Complex.im)) i j k l) := by
  have e (a b) := real_extract (a := electric W a b) (b := magnetic W a b)
    (r 0 a.succ 0 b.succ) (r (fstC a).succ (sndC a).succ 0 b.succ)
  exact (map_pack (fun a b => (e a b).1) (fun a b => (e a b).2) i j k l).symm

lemma cast_color [TT.Theory] (s : Grav.State x) (p) (i j k l) :
    (apo x).weyl p i j k l = algebraMap ℝ ℂ (Delay.color x p i j k l) := by
  let W := (apo x).weyl p
  have ch : chiral Complex.I W = Grav.polar x x p := by
    rw [left_chiral]
    simp [apo, GravPair.field]
  have packW : WCart.pack (electric W) (magnetic W) = W := by
    dsimp [W, GravPair.weyl, TT.pack, both]
    rw [electric_pack, magnetic_pack]
  have flip := TT.Theory.weyl_flip (apo_state s)
  rw [apo_flip] at flip
  have r (a b c d) : conj (W a b c d) = W a b c d :=
    congrArg (fun f => f p a b c d) flip.symm
  change W i j k l = _
  rw [← packW, Delay.color, ← ch]
  exact real_pack W r i j k l

end Color

lemma delayWave [TT.Theory] [Collar.Theory] (i : Grav.State x) (n : Normal h) (r : dag h = h)
    {p} (m : p ∈ tube)
    (e : linWeyl baseB h p = defZ p • four (apo x).weyl p) :
    linWeyl bg (ReT h) p = defZ p • WCart.disk p (Delay.color x (ESU.stereo.symm p)) := by
  funext a b c d
  apply Complex.ofReal_injective
  rw [cast_weyl (nice_ReT (n.nice _ m)), cast_ReT r, e, four]
  simp only [Pi.smul_apply]
  simp only [asDisk]
  rw [disk_base _ (cast_color i _)]
  simp [Algebra.smul_def]

lemma delayNormal [Collar.Theory] (n : Normal h) (r : dag h = h) :
    Delay.Normal (ReT h) where
  smooth _ hp := nice_ReT (n.nice _ hp)
  symm _ hp := (n.symm _ hp).map _
  per x hp := by
    have e : x + tx (2*π) 0 = tx (x 0 + 2*π) (sp x) := by
      ext i
      cases i using Fin.cases <;> simp [sp]
    rw [e]
    exact congrArg realPart (n.per hp)
  quiet t _ hw := quiet_ReT n r (t, ⟨_, hw⟩)

lemma delayNormal_smul {f} (n : Delay.Normal f) (c : ℝ) : Delay.Normal (c • f) where
  smooth _ hp := (n.smooth _ hp).smul (Cal.nice_const c)
  symm _ hp := (n.symm _ hp).smul c
  per _ hp := congrArg (c • ·) (n.per _ hp)
  quiet _ _ hw := (n.quiet _ _ hw).smul (n.smooth _ (tube_wall _ ⟨_, hw⟩)) _

lemma real_v1 [Collar.Theory] [RealOps] [VertexTheory]
    (i : OpenLeg h) (r : dag h = h) (p) (m : p ∈ tube) :
    dN defZ bg (ReT h) p = 0 := by
  apply cx_inj
  rw [cast_dN (nice_ReT (i.nice _ m)), cast_ReT r, map_zero]
  exact VertexTheory.vac1 i.homogeneous m

lemma real_v2 [Collar.Theory] [RealOps] [VertexTheory]
    (i : OpenLeg h) (j : PairLeg h h k) (r : dag h = h) (s : dag k = k) (p) (m : p ∈ tube) :
    dN defZ bg (ReT k) p + d2N defZ bg (ReT h) (ReT h) p = 0 := by
  have n := nice_ReT (i.nice _ m)
  apply cx_inj
  rw [map_add, cast_dN (nice_ReT (j.nice _ m)), cast_d2N n n, cast_ReT r, cast_ReT s, map_zero]
  exact VertexTheory.vac2 i i j p m

lemma mem_tube {p} (z : 0 < defZ p) : p ∈ tube := defZ_nonneg.mp z.le

lemma delay [Collar.Theory] [RealOps] [VertexTheory] [TT.Theory]
    (a : Grav.State x) (i : OpenLeg h) (j : PairLeg h h k)
    (r : dag h = h) (s : dag k = k) (f : Fills h (apo x)) :
    Delay.Input x (ReT h) ((2 : ℝ)⁻¹ • ReT k) where
  state := a
  fst := delayNormal i.toNormal r
  snd := delayNormal_smul (delayNormal j.toNormal s) _
  one p hp := real_v1 i r p (mem_tube hp)
  two p hp := by
    rw [(dN_slot ..).smul _ (nice_ReT (j.nice _ (mem_tube hp))),
      smul_smul, mul_inv_cancel₀ (by norm_num), one_smul, add_comm]
    exact real_v2 i j r s p (mem_tube hp)
  wave p hp := delayWave a i.toNormal r (mem_tube hp) (f p hp)

section

attribute [local instance] makeSecMetric
variable [RealOps] [RealTheory] [TT.Theory] [OscAPI] [SchAPI]
  [Hyp.RealAPI] [Hyp.API] [WCart.FluxTheory] [VertexTheory]

lemma dag_second (i : OpenLeg h) (j : OpenLeg k) (r : dag h = h) (s : dag k = k) :
    dag (second h k) = second h k := by rw [← laws.second_dag i j, r, s]

variable [Collar.Theory]

theorem makeDelayTheory : DelayTheory where
  input a :=
    let i := openH (apo_state a)
    delay a i (laws.pair_second i i) (dag_H a) (dag_second i i (dag_H a) (dag_H a))
      (fillsH (apo_state a))
  wave a _ m := delayWave a (openH (apo_state a)).toNormal (dag_H a) m
    (curvatureH (apo_state a) m)

end

/-! ### Notes: curvature criterion -/

lemma dag_base : dag baseB = baseB := scalarMap_conj.base_map

lemma dag_weyl [Collar.Theory] {p} (i : Cal.niceM h p) :
    linWeyl baseB (dag h) p = star (linWeyl baseB h p) := by
  funext a b c d
  conv_lhs => rw [← dag_base]
  exact scalarMap_conj.linWeyl_map FG.nice_base i a b c d

def LikeW (a b : Leg) : Prop :=
  ∀ p, 0 < defZ p → linWeyl baseB a.field p = linWeyl baseB b.field p

section
variable {a b c d : Leg} [RealOps] [VertexTheory]

lemma LikeW.add (u : LikeW a b) (v : LikeW c d) : LikeW (a+c) (b+d) := by
  intro p hp
  have n (x : Leg) := x.leg.nice p (mem_tube hp)
  have e (x y : Leg) : (x+y).field = fun p => x.field p + y.field p := rfl
  rw [e, e]
  rw [(linWeyl_linear _).add (n a) (n c), (linWeyl_linear _).add (n b) (n d), u p hp, v p hp]

lemma LikeW.smul (u : LikeW a b) (w : ℂ) : LikeW (w • a) (w • b) := by
  intro p hp
  have e (x : Leg) : (w • x).field = fun p => w • x.field p := rfl
  rw [e, e]
  rw [(linWeyl_linear _).smul _ (a.leg.nice _ (mem_tube hp)),
    (linWeyl_linear _).smul _ (b.leg.nice _ (mem_tube hp)), u p hp]

lemma LikeW.bar [Collar.Theory] (u : LikeW a b) : LikeW a.bar b.bar := by
  intro p hp
  change linWeyl _ (dag _) _ = linWeyl _ (dag _) _
  rw [dag_weyl (a.leg.nice _ (mem_tube hp)), dag_weyl (b.leg.nice _ (mem_tube hp)), u p hp]

end

def pulse [RealOps] [VertexTheory] (a : Leg) : Leg := ⟨dt a.field, VertexTheory.open_dt a.leg⟩

lemma deriv_atf {f : ℝ → CM 3} {A t} (h : HasDerivAt f A t) (n : V 3) :
    HasDerivAt (fun u => atf n (f u)) (atf n A) t :=
  let l : CM 3 →ₗ[ℂ] CM 3 := ⟨⟨atf n, atf_add n⟩, atf_smul n⟩
  (l.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

lemma deriv_pitch [RealOps] [VertexTheory] (a : Leg) (p : cyl) :
    HasDerivAt (fun t => a.pitch (t, p.2)) ((pulse a).pitch p) p.1 := by
  have e : (pulse a).field = fun x => EE.Spot.dm a.field x 0 := rfl
  unfold Leg.pitch Leg.edge
  rw [e]
  have k := deriv_atf (VertexTheory.corner_dt a.leg.toNormal p) p.2.val
  exact k

lemma deriv_wall [TT.Theory] (r : Rapid x) (p : cyl) :
    HasDerivAt (fun t => Grav.wall x (t, p.2))
      ((-Complex.I) • Grav.wall (Grav.energy x) p) p.1 := by
  have d := hasDerivAt_Ederiv (((TT.Theory.free_graviton r).smooth
    (p.1, S3.equator p.2)).of_le (by simp))
  have m := (deriv_atf d p.2.val).const_smul (2/3:ℂ)
  unfold Grav.wall
  rw [TT.Theory.graviton_energy r]
  unfold TT.trace
  rw [Pi.smul_apply, atf_smul, smul_comm (-Complex.I) (2/3:ℂ), smul_smul (-Complex.I),
    neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  exact m

def perform (n : Note x h) : Leg := ⟨_, n.toOpenLeg⟩

variable [RealOps] [RealTheory] [TT.Theory] [OscAPI] [SchAPI]
  [Hyp.RealAPI] [Hyp.API] [WCart.FluxTheory] [VertexTheory]

lemma note_iff (i : Grav.State x) (a : Leg) :
    Note x a.field ↔ LikeW a (hi x) := by
  have m (p) (hp : 0 < defZ p) :
      linWeyl baseB (hi x).field p =
        defZ p • WCart.disk p
          (WCart.both Complex.I (graviton x (ESU.stereo.symm p))
            (TT.flip (graviton x) (ESU.stereo.symm p))) := by
    rw [hi, play_eq _ i.rapid]
    refine (fillsH (chord_state .pos i.rapid) p hp).trans ?_
    unfold four asDisk GravPair.weyl
    rw [field_chord i.rapid]; rfl
  exact ⟨fun n p hp => (n.weyl p hp).trans (m p hp).symm,
    fun l => ⟨a.leg, i, fun p hp => (l p hp).trans (m p hp)⟩⟩

lemma like (n : Note x h) : LikeW (perform n) (hi x) := (note_iff n.state _).mp n

lemma note_add (n : Note x h) (m : Note y k) : Note (x+y) (h+k) := by
  apply (note_iff (n.state.add m.state) (perform n + perform m)).mpr
  rw [hi, play_add _ n.state.rapid m.state.rapid]
  exact (like n).add (like m)

lemma note_smul (w : ℂ) (n : Note x h) : Note (w • x) (w • h) := by
  apply (note_iff (n.state.csmul w) (w • perform n)).mpr
  rw [hi, play_smul _ n.state.rapid]
  exact (like n).smul w

lemma LikeW.fills {x : GravPair} (i : x.State) {a} (h : LikeW a (tone i)) :
    Fills a.field x := fun p hp => (h p hp).trans (fillsH i p hp)

lemma tone_apo (i : Grav.State x) :
    tone (apo_state i) = hi x + lo x := by
  rw [tone_split]
  simp only [apo, star_star]

variable [Collar.Theory]

lemma fills_real (n : Note x h) : Fills (h + dag h) (apo x) := by
  apply LikeW.fills (a := perform n + (perform n).bar) (apo_state n.state)
  rw [tone_apo n.state, ← bar_hi n.state.rapid]
  exact (like n).add (like n).bar

lemma LikeW.edge {x : GravPair} (i : x.State) {a} (h : LikeW a (tone i)) :
    a.edge = (tone i).edge :=
  (descent (by rw [pitch_tone]; exact funext ((h.fills i).wall a.leg.toNormal i))).1

lemma sound (n : Note x h) : (perform n).edge = (hi x).edge := by
  have l := like n
  rw [hi, play_eq _ n.state.rapid] at l ⊢
  exact l.edge _

lemma sound_bar (n : Note x h) : (perform n).bar.edge = (lo x).edge := by
  funext p
  rw [← bar_hi n.state.rapid, Leg.edge_bar, Leg.edge_bar, sound n]

lemma sound_dt (n : Note x h) :
    (pulse (perform n)).edge = ((-Complex.I) • hi (Grav.energy x)).edge := by
  refine (descent ?_).1
  rw [Leg.pitch_smul, pitch_hi (Grav.state_energy n.state).rapid]
  have e : (perform n).pitch = Grav.wall x := by
    rw [← pitch_hi n.state.rapid]
    unfold Leg.pitch
    rw [sound n]
  funext p
  have d := deriv_pitch (perform n) p
  rw [e] at d
  exact d.unique (deriv_wall n.state.rapid p)

lemma sound_real (n : Note x h) :
    (perform n + (perform n).bar).edge = (tone (apo_state n.state)).edge :=
  (descent (by
    rw [pitch_tone]
    exact funext ((fills_real n).wall (perform n + (perform n).bar).leg.toNormal
      (apo_state n.state)))).1

variable [Diamond.API] [GreenTheory] [Dia.API] [KV.DiskAPI]
attribute [local instance] makeSecNorm

lemma pulse_flux (n : Note x h) (m : Note y k) (d : ℂ) :
    F (perform m).bar (d • pulse (perform n)) =
      d * mass * ip2 y (Grav.energy x) := by
  rw [Fmul₂, Fleft (sound_bar m), Fright _ (sound_dt n), Fmul₂,
    Fip m.state (Grav.state_energy n.state)]
  rw [← mul_assoc (-Complex.I), ← mul_assoc (-Complex.I), neg_mul, Complex.I_mul_I]
  ring

lemma Qreal2 (i : Grav.State x) (j : Rapid y) {w} (k : Rapid w) :
    Q (tone (apo_state i)) (tone (apo_state i)) (hi y) (lo w) =
      8 * mass * actualB y x w x := by
  have r := i.rapid
  have z : Q (lo x) (lo x) (hi y) (lo w) = 0 := by rw [Qright, Qlo r r k]
  have e : Q (hi x) (lo x) (hi y) (lo w) = 4 * mass * actualB y x w x := by
    rw [Qmiddle, Qswap, Qright, Q_B]
  rw [tone_apo i, Qadd, Qadd₂, Qadd₂, Qhi r r j, z, Qswap (lo x), e]
  ring

lemma Qreal3 (i : Grav.State x) (j : Rapid y) :
    Q (tone (apo_state i)) (tone (apo_state i)) (tone (apo_state i)) (lo y) =
      12 * mass * actualB x x y x := by
  have r := i.rapid
  have z (a) : Q a (lo x) (lo x) (lo y) = 0 := by rw [cycle, Qlo r r j]
  nth_rw 3 [tone_apo i]
  rw [Qadd₃, Qreal2 i r j, tone_apo i, Qadd₂, z, Qadd, Qswap (lo x), z, Qright, Q_B]
  ring

lemma calibration : ProbeFlux mass where
  tally_low := by
    intro x y z a b c p q _ n m l i j
    let v := perform n + (perform n).bar
    have e := laws.vertex_tally v.leg v.leg (perform m).leg (perform l).bar.leg i j j
    refine ⟨e.1, e.2.symm.trans ?_⟩
    change Q v v (perform m) (perform l).bar = _
    rw [Qlike (sound_real n) (sound_real n) (sound m) (sound_bar l)]
    exact Qreal2 n.state m.state.rapid l.state.rapid
  probe_time := by
    intro y z b c u d n m nice sym shift zero
    let l := d • pulse (perform n)
    have e := laws.flux_affine (perform m).bar.leg.homogeneous
      l.leg.homogeneous nice sym zero shift
    exact ⟨e.1, e.2.trans (pulse_flux n m d)⟩

theorem makeProbeTheory : ProbeTheory where
  open_dag := VertexTheory.open_dag
  open_add := VertexTheory.open_add
  note_add := note_add
  note_smul d := note_smul d
  pair := by
    obtain ⟨C, p, h⟩ := laws.second_bound 4
    refine ⟨4*4+2000, C, p, fun i j => ⟨_, laws.pair_second i j, TNorm_le
      (mul_nonneg (mul_nonneg p.le (TNorm_nonneg ..)) (TNorm_nonneg ..))
      (fun x _ => h i j x), dag_second i j⟩⟩
  input := by
    intro x a p h n i s
    have r : dag h = h := by
      ext : 3
      simp [h, dag, add_comm]
    exact delay n.state (perform n + (perform n).bar).leg i r s (fills_real n)
  flux := ⟨_, mass_ne', calibration⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ward.Orchestra.makeDelayTheory
  SmoothBranching.ADS.Ward.Orchestra.makeProbeTheory

/-!
## Canonical metric and slope through cubic order

The `med` coefficients are full derivatives. Use the vertex law to
read the positive component of the resonant slope, and the flux
normalization for the work relation.
-/

section

open MeasureTheory Filter
open RSec Echo Ext
open Collar (z put tail)
open scoped Matrix Real ContDiff ComplexConjugate Topology Matrix.Norms.Elementwise

open WAction

attribute [local instance] makeSecMetric makeSecNorm

variable {a b c d : GravPair} {x y : GravOsc}

lemma sec_def [RealOps] (a b c) :
    sec3 a b c = hear (third (H a) (H b) (H c)).2 := rfl

lemma med_def [RealOps] (a b) :
    med2 a b = second (H a) (H b) := rfl

section
variable [RealOps] [RealTheory] [TT.Theory] [OscAPI] [SchAPI]
  [Hyp.RealAPI] [Hyp.API] [WCart.FluxTheory] [VertexTheory]

lemma played (i : a.State) (j : b.State) (k : c.State) :
    third (H a) (H b) (H c) = (med3 a b c, H (sec3 a b c)) :=
  Prod.ext rfl (hear_spec (laws.slope_third (openH i) (openH j) (openH k))).2.symm

lemma ringing (i : a.State) (j : b.State) (k : c.State) : (sec3 a b c).State :=
  (hear_spec (laws.slope_third (openH i) (openH j) (openH k))).1

lemma exact2 (i : a.State) (j : b.State) : Exact (med2 a b) :=
  laws.exact_second (openH i) (openH j)

lemma exact3 (i : a.State) (j : b.State) (k : c.State) : Exact (med3 a b c) :=
  laws.exact_third (openH i) (openH j) (openH k)

lemma Pair (i : a.State) (j : b.State) : PairLeg (H a) (H b) (med2 a b) :=
  laws.pair_second (openH i) (openH j)

lemma cube_vac (i : a.State) (j : b.State) (k : c.State) (p) (hp : p ∈ tube) :
    dN defZ baseB (aug3 a b c) p +
      d3N defZ baseB (med1 a) (med1 b) (med1 c) p +
      d2N defZ baseB (med2 a b) (med1 c) p +
      d2N defZ baseB (med2 a c) (med1 b) p +
      d2N defZ baseB (med2 b c) (med1 a) p = 0 := by
  have e := laws.vac_third (openH i) (openH j) (openH k) p hp
  rw [played i j k] at e
  exact e

lemma bridge_tone (i : a.State) (j : b.State) (k : c.State) :
    bridge (tone i) (tone j) (tone k) = tone (ringing i j k) :=
  Leg.ext (by change (third (H _) (H _) (H _)).2 = _; rw [played i j k]; rfl)

variable [Collar.Theory]

lemma both_add (i : a.State) (l : d.State) (j : b.State) (k : c.State) :
    med3 (a+d) b c = med3 a b c + med3 d b c ∧ sec3 (a+d) b c = sec3 a b c + sec3 d b c := by
  have e := laws.third_add (openH i) (openH l) (openH j) (openH k)
  rw [← addH i l, played (i.add l) j k, played i j k, played l j k,
    Prod.mk.injEq] at e
  refine ⟨e.1, injH (ringing (i.add l) j k) ((ringing i j k).add (ringing l j k)) ?_⟩
  exact e.2.trans (addH (ringing i j k) (ringing l j k)).symm

lemma both_smul (z) (i : a.State) (j : b.State) (k : c.State) :
    med3 (z • a) b c = (z:ℂ) • med3 a b c ∧ sec3 (z • a) b c = z • sec3 a b c := by
  have e := laws.third_smul z (openH i) (openH j) (openH k)
  rw [← smulH i, played (i.smul z) j k, played i j k, Prod.mk.injEq] at e
  refine ⟨e.1, injH (ringing (i.smul z) j k) ((ringing i j k).smul _) ?_⟩
  exact e.2.trans (smulH (ringing i j k) _).symm

lemma both_flip (i : a.State) (j : b.State) (k : c.State) :
    med3 a.flip b.flip c.flip = dag (med3 a b c) ∧
    sec3 a.flip b.flip c.flip = (sec3 a b c).flip := by
  have e := laws.third_dag (openH i) (openH j) (openH k)
  rw [← flipH i, ← flipH j, ← flipH k, played i.flip j.flip k.flip,
    played i j k, Prod.mk.injEq] at e
  refine ⟨e.1, injH (ringing i.flip j.flip k.flip) (ringing i j k).flip ?_⟩
  exact e.2.trans (flipH (ringing i j k)).symm

lemma both_time {s} {a' b' c' : GravPair}
    (i : a.State) (j : b.State) (k : c.State) (i' : a'.State) (j' : b'.State) (k' : c'.State)
    (f : StepT s a a') (g : StepT s b b') (h : StepT s c c') :
    shiftT s (med3 a b c) = med3 a' b' c' ∧ StepT s (sec3 a b c) (sec3 a' b' c') := by
  have e := laws.third_shift s (openH i) (openH j) (openH k)
  rw [timeH i i' f, timeH j j' g, timeH k k' h, played i j k, played i' j' k', Prod.mk.injEq] at e
  exact ⟨e.1.symm, step_time (ringing i j k) (ringing i' j' k') e.2.symm⟩

lemma both_invert {a' b' c' : GravPair}
    (i : a.State) (j : b.State) (k : c.State) (i' : a'.State) (j' : b'.State) (k' : c'.State)
    (f : StepI a a') (g : StepI b b') (h : StepI c c') :
    invert (med3 a b c) = med3 a' b' c' ∧ StepI (sec3 a b c) (sec3 a' b' c') := by
  have e := laws.third_invert (openH i) (openH j) (openH k)
  rw [invH i i' f, invH j j' g, invH k k' h, played i j k, played i' j' k', Prod.mk.injEq] at e
  exact ⟨e.1.symm, step_invert (ringing i j k) (ringing i' j' k') e.2.symm⟩

end

/-! ### Estimates -/

lemma T_loss [TT.Theory] [RealOps] [RealTheory] (k n : ℕ)
    (h : 10*(n+200) ≤ 10^9*(k+1)) :
    ∃ A : ℝ, 0 < A ∧ ∀ {a : GravPair}, a.State → TNorm n (H a) ≤ A * power (loss k) a :=
  let ⟨A, p, e⟩ := T_boundH n
  ⟨A, p, fun i => (e i).trans (mul_le_mul_of_nonneg_left
    (power_mono i (h.trans (loss_floor _))) p.le)⟩

lemma extend_bound {x y z w : ℝ} (h : 0 ≤ x ∧ x ≤ y) (z0 : 0 ≤ z) (le : z ≤ w) :
    0 ≤ x*z ∧ x*z ≤ y*w := ⟨mul_nonneg h.1 z0, mul_le_mul h.2 le z0 (h.1.trans h.2)⟩

section
variable [RealOps] [RealTheory] [TT.Theory] [OscAPI] [SchAPI]
  [Hyp.RealAPI] [Hyp.API] [WCart.FluxTheory] [VertexTheory]

lemma bound2 (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {a b : GravPair}, a.State → b.State → ∀ p,
    jnorm k (med2 a b) p ≤ C * power (loss k) a * power (loss k) b := by
  obtain ⟨A, f, l⟩ := laws.second_bound k
  obtain ⟨B, g, m⟩ := T_loss k (4*k+2000) (by omega)
  refine ⟨A*B^2, by positivity, fun i j p => (l (openH i) (openH j) p).trans ?_⟩
  exact (extend_bound (extend_bound ⟨f.le, le_rfl⟩ (TNorm_nonneg ..) (m i))
    (TNorm_nonneg ..) (m j)).2.trans (le_of_eq (by ring))

lemma bound_cube (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {a b c : GravPair}, a.State → b.State → c.State →
      ∃ w, RSec.Free w ∧ sec3 a b c = hear (realFree w) ∧
        ∀ p, jnorm k (med3 a b c) p + eSup (10*(k+100)) w ESU.half ≤
          A * power (loss k) a * power (loss k) b * power (loss k) c := by
  obtain ⟨A, f, l⟩ := laws.third_bound (10*(k+100))
  obtain ⟨B, g, m⟩ := T_loss k (16*(10*(k+100))+10000) (by omega)
  refine ⟨A*B^3, by positivity, fun i j s => ?_⟩
  obtain ⟨w, u, e, h⟩ := l (openH i) (openH j) (openH s)
  refine ⟨w, u, by rw [sec_def, e], fun p =>
    (add_le_add_left (jnorm_mono (by omega : k ≤ 10*(k+100))) _).trans ((h p).trans ?_)⟩
  exact (extend_bound (extend_bound (extend_bound ⟨f.le, le_rfl⟩ (TNorm_nonneg ..) (m i))
    (TNorm_nonneg ..) (m j)) (TNorm_nonneg ..) (m s)).2.trans (le_of_eq (by ring))

variable [Collar.Theory]

lemma bound4 (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {a b c : GravPair}, a.State → b.State → c.State →
    power k (sec3 a b c) ≤ C * power (loss k) a * power (loss k) b * power (loss k) c := by
  obtain ⟨A, f, l⟩ := bound_cube k
  obtain ⟨B, g, m⟩ := bound_hear k
  refine ⟨B*A, mul_pos g f, fun i j s => ?_⟩
  obtain ⟨w, u, e, h⟩ := l i j s
  rw [e, mul_assoc B, mul_assoc B, mul_assoc B]
  exact (m u).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (jnorm_nonneg ..)).trans (h 0)) g.le)

/-! ### Real solutions -/

lemma real_sec (i : Grav.State x) :
    apo (rl4 x) = sec3 (apo x) (apo x) (apo x) := by
  have j := apo_state i
  have e := (both_flip j j j).2.symm
  rw [apo_flip] at e
  exact apo_of_flip e

lemma real_cubic (i : Grav.State x) : RealCubic x := by
  have j := apo_state i
  have s := ringing j j j
  have g := openH j
  have r := dag_H i
  have u : dag (med2 (apo x) (apo x)) = med2 (apo x) (apo x) := dag_second g g r r
  have v := (both_flip j j j).1.symm
  rw [apo_flip] at v
  have e1 : RealExact (rl1 x) := exact_ReT (exactH j) r
  have e2 : RealExact (rl2 x) := exact_ReT (exact2 j j) u
  have e3 : RealExact (rl3 x) := exact_ReT (exact3 j j j) v

  refine ⟨e1, e2, e3, s.pos, corner_real i, real_v1 g r, real_v2 g (Pair j j) r u, fun p hp => ?_⟩
  have i' : Grav.State (rl4 x) := s.pos
  have e4 : RealExact (rl1 (rl4 x)) := exact_ReT (exactH (apo_state i')) (dag_H i')
  have c1 : cast (rl1 x) = med1 (apo x) := cast_ReT r
  have c2 : cast (rl2 x) = med2 (apo x) (apo x) := cast_ReT u
  have c3 : cast (rtilde x) = aug3 (apo x) (apo x) (apo x) := by
    have c : cast (rl1 (rl4 x)) = med1 (apo (rl4 x)) := cast_ReT (dag_H i')
    rw [rtilde, cast_affine, c, real_sec i, rl3, cast_ReT v]; rfl
  have a := field_nice e1.toRealField p
  have b := field_nice e2.toRealField p
  have t : Cal.niceM (rtilde x) p := nice_affineR e3.toRealField e4.toRealField p
  apply cx_inj
  rw [map_add, map_add, map_smul, map_zero, cast_dN t, cast_d3N a a a, cast_d2N a b, c1, c2, c3]
  rw [d2N, d2T_comm]
  rw [show (3:ℝ) = 1+1+1 by norm_num, add_smul, add_smul, one_smul,
    ← add_assoc, ← add_assoc]
  exact cube_vac j j j p hp

lemma wall_sft (i : Grav.State x) (t v) :
    Grav.wallReal (SFT x) (t, v) = Grav.wallReal x (t, -v) := by
  have e := parity_step (apo_state i) t v
  apply cx_inj
  rw [apo_wall, apo_wall, e]
  congr 2
  simp [parity, apo]

variable [Diamond.API] [Dia.API] [GreenTheory] [KV.DiskAPI]

lemma diagonal (i : Grav.State x) (j : Grav.State y) :
    ip2 y (sec3 (apo x) (apo x) (apo x)).1 = 12 * Complex.I * actualB x x y x := by
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero mass_ne')
  have g := apo_state i
  rw [← Ftone j (ringing g g g), ← bridge_tone g g g, Qflux, Qreal3 i j.rapid]
  linear_combination (-12 * (mass:ℂ) * actualB x x y x) * Complex.I_sq

end

/-! ### Real drive -/

variable {Λ : RWall}

def glass (Λ : RWall) : TWall := cx ∘ Λ

lemma drive_glass (r : RealDrive Λ) : Drive (glass Λ) where
  smooth := r.smooth.postcomp cx.contDiff
  symm p := (r.symm p).map Complex.ofReal
  per := congrArg glass r.per

lemma angular_glass (r : RealDrive Λ) : Angular (glass Λ) := by
  intro p
  have h : IsATF p.2.1 (Λ p) := ⟨⟨r.symm p, r.tf p⟩, r.angular p⟩
  have e : atf p.2.1 (glass Λ p) = glass Λ p :=
    (atf_map (φ := algebraMap ℝ ℂ) (fun _ => rfl) _ _).trans (by rw [h.atf_eq]; rfl)
  exact e ▸ isATF_atf p.2.2 _

lemma star_glass (r : RealDrive Λ) : star (glass Λ) = glass Λ := by
  ext p i j : 3
  change conj (Λ p j i : ℂ) = ↑(Λ p i j)
  rw [Complex.conj_ofReal, (r.symm p).apply]

open Set

lemma finite_order (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)

lemma bdd_bNorm (r : RealDrive Λ) (k) : BddAbove (bNorm k Λ '' univ) := by
  obtain ⟨C, h⟩ := BCyl.isDFrame.bddAbove_frNorm
    ((isCompact_Icc (a := 0) (b := 2*π)).prod isCompact_univ)
    (fun _ _ => (r.smooth _).of_le (finite_order k))
  refine ⟨C, ?_⟩
  rintro _ ⟨⟨t, v⟩, _, rfl⟩
  obtain ⟨m, hm, _⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos t 0
  rw [zero_add] at hm
  have per : Function.Periodic (fun s => bNorm k Λ (s, v)) (2*π) := by
    intro s
    have e := bNorm_shift (2*π) k Λ (s, v)
    change bNorm k (wallShift _ Λ) _ = bNorm k Λ (_, v) at e
    rw [r.per] at e
    exact e.symm
  exact (per.zsmul m t).symm.trans_le (h ⟨_, ⟨Ioc_subset_Icc_self hm, trivial⟩, rfl⟩)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def opNorm (L : E →L[ℝ] F) := ‖L‖

lemma op_nn (L : E →L[ℝ] F) : 0 ≤ opNorm L := norm_nonneg _
end

lemma bound_glass (r : RealDrive Λ) {k n} (h : k ≤ 10^9*(n+1)) :
    bSup k (glass Λ) univ ≤ opNorm (cx (n:=3)) * bSup (loss n) Λ univ := by
  refine frSup_le (mul_nonneg (op_nn _) frSup_nonneg) (fun p hp => ?_)
  exact (BCyl.isDFrame.frNorm_clm ((r.smooth p).of_le (finite_order k)) cx).trans
    (mul_le_mul_of_nonneg_left ((frNorm_mono (h.trans (loss_floor _))).trans
      (frNorm_le_frSup (bdd_bNorm r _) hp)) (op_nn (cx (n:=3))))

section
variable [RealOps]
def playDrive (Λ : RWall) := (realDrive (glass Λ)).1
def ringDrive (Λ : RWall) := hear (realDrive (glass Λ)).2

variable [RealTheory] [TT.Theory]

lemma driveSlope (r : RealDrive Λ) : (ringDrive Λ).State ∧
    H (ringDrive Λ) = (realDrive (glass Λ)).2 :=
  hear_spec (RealTheory.drive_slope (drive_glass r))

variable [OscAPI] [SchAPI] [Hyp.RealAPI] [Hyp.API] [Collar.Theory]
  [WCart.FluxTheory] [VertexTheory]

lemma realityDrive (r : RealDrive Λ) :
    dag (playDrive Λ) = playDrive Λ ∧ apo (ringDrive Λ).1 = ringDrive Λ := by
  have i := drive_glass r
  have e := (RealTheory.drive_star i).symm
  rw [star_glass r] at e
  obtain ⟨s, h⟩ := driveSlope r
  constructor
  · rw [playDrive, dagger (RealTheory.drive i).1.symm]
    exact congrArg Prod.fst e
  · refine apo_of_flip (injH s.flip s ?_)
    rw [starH s, h]
    exact congrArg Prod.snd e

lemma boundResponse (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ}, RealDrive Λ → ∀ p,
      jnorm n (ReT (playDrive Λ)) p + jnorm n (ReT (H (ringDrive Λ))) p +
        spn n (ringDrive Λ).1 ≤ C * bSup (loss n) Λ univ := by
  obtain ⟨A, a, t⟩ := RealTheory.drive_slope_bound
  obtain ⟨B, b, l⟩ := RealTheory.drive_bound n
  obtain ⟨D, d, m⟩ := bound_hear n
  let R := opNorm (realPart (n := 4))
  let S := opNorm (cx (n := 3))
  have u : 0 ≤ R := op_nn _
  have v : 0 ≤ S := op_nn _
  have aa := a (10*(n+100))
  refine ⟨(R*B+R*B+D*A (10*(n+100))) * S + 1, by positivity, fun {Λ} r p => ?_⟩
  rw [add_mul, one_mul, mul_assoc, add_mul, add_mul, mul_assoc R, mul_assoc D]
  obtain ⟨i, e⟩ := driveSlope r
  have g := drive_glass r
  obtain ⟨w, f, h, k⟩ := t _ g
  obtain ⟨u1, u2⟩ := l _ g p
  have hR {g : TDisk} (c : TGood g) (le : jnorm n g p ≤ B * bSup (4*n+1100) (glass Λ) univ) :
      jnorm n (ReT g) p ≤ R * (B * (S * bSup (loss n) Λ univ)) :=
    (jnorm_clm_comp realPart (c.smooth.contDiffAt.of_le (finite_order n))).trans
      (mul_le_mul_of_nonneg_left (le.trans
        (mul_le_mul_of_nonneg_left (bound_glass r (by omega)) b.le)) u)
  apply le_trans _ (le_add_of_nonneg_right frSup_nonneg)
  refine add_le_add (add_le_add (hR (RealTheory.drive g).1 u1)
    (hR (exactH i).toTGood (e.symm ▸ u2))) ?_
  refine le_trans (le_add_of_nonneg_right (spn_nonneg n (ringDrive Λ).2)) ?_
  change power n (hear (realDrive _).2) ≤ _
  rw [← h]
  exact (m f).trans (mul_le_mul_of_nonneg_left ((k _).trans
    (mul_le_mul_of_nonneg_left (bound_glass r (by omega)) aa.le)) d.le)

variable [Diamond.API] [Dia.API] [KV.DiskAPI] [GreenTheory]

lemma payment (r : RealDrive Λ) (i : Grav.State x) :
    ip2 x (ringDrive Λ).1 = 2 * Complex.I * qDrive * wallIP (Grav.wall x) Λ := by
  have g := drive_glass r
  obtain ⟨s, h⟩ := driveSlope r
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero mass_ne')
  rw [work g (angular_glass r) i s h, drive_def]
  have e : wallIP (Grav.wall x) Λ = ∫ p, pair (Grav.wall x) (glass Λ) p ∂Dia.wallVol := by
    rw [wallIP, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact (integral_prod _ (integrable (driver i.rapid) g)).symm
  rw [e, ← mul_assoc, show Complex.I * mass *
    (2 * Complex.I * (-3 / (2*mass) : ℝ)) = 3 by
      push_cast
      rw [← mul_div_assoc, ← mul_div_assoc]
      apply (div_eq_iff (mul_ne_zero (by norm_num) mass_ne')).mpr
      linear_combination (-6 * (mass:ℂ)) * Complex.I_sq]

lemma response (r : RealDrive Λ) :
    Response Λ (ReT (playDrive Λ)) (ReT (H (ringDrive Λ))) (ringDrive Λ).1 := by
  obtain ⟨ru, eq⟩ := realityDrive r
  obtain ⟨i, h⟩ := driveSlope r
  have rk := dag_H i.pos
  have e := corner_real i.pos
  rw [eq] at rk e
  have g := drive_glass r
  obtain ⟨l, a, -⟩ := RealTheory.drive g
  have v := exact_ReT (exactH i) rk
  have u : RealField (ReT (playDrive Λ)) := field_ReT l a ru
  refine ⟨u, v, i.pos, ?_, fun p hp => ?_, e, payment r⟩
  · funext p
    apply cx_inj
    rw [cast_wall, cast_ReT ru, playDrive, RealTheory.drive_wall g]
    rfl
  · apply cx_inj
    rw [cast_dN (nice_affineR u v.toRealField p), cast_affine, cast_ReT ru, cast_ReT rk,
      map_zero]
    apply (VertexTheory.L_eq_zero
      ((l.symm p).add (((exactH i).symm p).smul (p 0 / (2*π))))).mp
    rw [h]
    exact RealTheory.drive_L g p hp

end

/-! ### Metric interface -/

variable [RealOps] [RealTheory] [TT.Theory] [OscAPI] [SchAPI]
  [Hyp.RealAPI] [Hyp.API] [Collar.Theory] [WCart.FluxTheory] [VertexTheory]
  [Diamond.API] [GreenTheory] [Dia.API] [KV.DiskAPI] [WCart.DiracTheory]

theorem makeMetricTheory : MetricTheory where
  corner1 := wallH
  weyl1 i _ hp := curvatureH i hp
  rotate1 := rotateH
  vacuum1 i _ hp := VertexTheory.vac1 (openH i).homogeneous hp
  vacuum2 i j := VertexTheory.vac2 (openH i) (openH j) (Pair i j)
  vacuum3 := cube_vac
  diagonal := diagonal

  exact1 := exactH
  normal1 i := (openH i).toNormal
  odd1 := oddH
  add1 := addH
  smul1 z _ i := smulH i z
  flip1 := starH
  time1 i j e := timeH i j e
  invert1 := invH
  estimate1 k :=
    let ⟨A, p, h⟩ := boundH k
    ⟨A, p, fun i x => (h i x).trans (mul_le_mul_of_nonneg_left
      (power_mono i (by have := loss_floor k; omega)) p.le)⟩

  exact2 := exact2
  normal2 i j := (Pair i j).toNormal
  even2 i j := (Pair i j).even
  swap2 i j := laws.second_swap (openH i) (openH j)
  add2 i l j := by
    rw [med_def, addH i l]
    exact laws.second_add (openH i) (openH l) (openH j)
  smul2 z _ _ i j := by
    rw [med_def, smulH i]
    exact laws.second_smul z (openH i) (openH j)
  flip2 i j := by
    rw [← dagger (exact2 i j).symm, med_def, flipH i, flipH j]
    exact laws.second_dag (openH i) (openH j)

  time2 i j k l e f := by
    rw [med_def, med_def, ← laws.second_shift _ (openH i) (openH j),
      timeH i k e, timeH j l f]
  invert2 i j k l e f := by
    rw [med_def, med_def, ← laws.second_invert (openH i) (openH j),
      invH i k e, invH j l f]
  estimate2 := bound2

  exact3 := exact3
  normal3 i j k := VertexTheory.exact_normal (exact3 i j k)
  odd3 i j k := laws.odd_third (openH i) (openH j) (openH k)
  flip3 i j k := (both_flip i j k).1.trans (dagger (exact3 i j k).symm)
  swap3 i j k :=
    congrArg Prod.fst (laws.third_swap (openH i) (openH j) (openH k))
  cycle3 i j k :=
    congrArg Prod.fst (laws.third_cycle (openH i) (openH j) (openH k))
  add3 i l j k := (both_add i l j k).1
  smul3 z _ _ _ i j k := (both_smul z i j k).1
  time3 i j k l m n e f g := (both_time i j k l m n e f g).1
  invert3 i j k l m n e f g := (both_invert i j k l m n e f g).1
  estimate3 k := by
    obtain ⟨A, p, h⟩ := bound_cube k
    refine ⟨A, p, fun i j s x => ?_⟩
    obtain ⟨_, _, _, l⟩ := h i j s
    exact (le_add_of_nonneg_right frSup_nonneg).trans (l x)

  state4 := ringing
  flip4 i j k := (both_flip i j k).2
  swap4 i j k :=
    congrArg (hear ∘ Prod.snd) (laws.third_swap (openH i) (openH j) (openH k))
  cycle4 i j k :=
    congrArg (hear ∘ Prod.snd) (laws.third_cycle (openH i) (openH j) (openH k))
  add4 i l j k := (both_add i l j k).2
  smul4 z _ _ _ i j k := (both_smul z i j k).2
  time4 i j k l m n e f g := (both_time i j k l m n e f g).2
  invert4 i j k l m n e f g := (both_invert i j k l m n e f g).2
  estimate4 := bound4

  real_cubic := real_cubic
  wall_sft := wall_sft
  real_drive := by
    choose C p h using boundResponse
    exact ⟨C, p, fun r => ⟨_, _, _, response r, fun n => h n r⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ward.Orchestra.makeMetricTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Orchestra
