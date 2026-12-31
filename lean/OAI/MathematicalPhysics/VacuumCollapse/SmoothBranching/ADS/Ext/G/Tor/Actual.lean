module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorCase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorTempo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorContrast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Correcting the optical normalization at launch

AdS normalization (`ggeo`, `gend`).

* Second solver: extra inversion for the axial modes.
* Slow correction, with linear and nonlinear versions.
* The actual tide normalization, from the stationary chart.
* A linear solve packaged in similar format.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc Set
open scoped FastAdd

/-!
## The second rotational motion

Combine the fast inversion with a slower one to get generator and
target corrections for optical normalization at launch. Work in
nominal target coordinates: for any residual we can invert to first
order up to a smaller residual.

The fast inversion suffices to deal with both normal modes and
the round-oscillatory part of the foot value. For the remaining foot
obstruction we use a second inversion with the slow (axial) frequency.
This involves loss in amplitude but is exact on these modes, up to a
helpfully tiny time derivative. Off the foot we can absorb brackets
with the nominal quadratic directly into the new target since the
slow correction is independent of the normals.
-/

section

open Tor TS

section
variable [Zoom]

theorem nu_bounds : nu ∈ Icc 0.19 0.20 := by
  have p := K.sqrt_nonneg 27
  have s := K.sq_sqrt (a := 27) (by karith)
  have l : 5 < K.sqrt 27 := by by_contra! j; karith [s,p*j,j]
  have u : K.sqrt 27 < 5.2 := by by_contra! j; karith [s,p*j,j]
  have n : 0 < K.sqrt 27 := by karith [l]
  constructor
  · rw [nu, le_div_iff₀ n]; karith [u]
  · rw [nu, div_le_iff₀ n]; karith [l]

theorem nu_ne : nu ≠ 0 := by karith [nu_bounds.1]

theorem price_inv_nu : Price 0 nu⁻¹ :=
  (low_coin (by karith [nu_bounds.1])).inv.mono neg_zero.ge

/-- Nominal symmetries. -/
def Guard (S : Ward) (b : Testament K) : Prop :=
  ∀ ⦃t φ⦄, S t φ → Fixed b t φ

namespace Guard
variable {S : Ward} {b : Testament K} (h : Guard S b)
  {m : Motion} (u : S.Uses m) (z : TS K)
include h u

theorem act_freq : b.freq ((m.act z).1,(m.act z).c) = b.freq (z.1,z.c) := by
  rw [m.t_act,u.e,one_mul,m.c_act]
  cases u with
  | shift j =>
    simpa only [Prod.mk_add_mk,add_zero,Motion.shift] using (h j).freq (z.1,z.c)
  | scale => exact congrArg (fun t => b.freq (t,z.c)) (add_zero _)

theorem act_spin : b.yawRate ((m.act z).1,(m.act z).c) = b.yawRate (z.1,z.c) := by
  rw [m.t_act,u.e,one_mul,m.c_act]
  cases u with
  | scale => exact congrArg (fun t => b.yawRate (t,z.c)) (add_zero _)
  | @shift t φ j =>
    rw [show (z.1+(Motion.shift t φ).t,z.c) = (z.1,z.c)+(t,0) by
      rw [Prod.mk_add_mk,add_zero]; rfl]
    exact congrArg Neg.neg (difZ_congr_line (.of_forall (fun _ => by
      rw [add_right_comm,(h j).freq])))

theorem act_a : b.A (m.act z) = m.l * b.A z := by
  cases u with
  | scale j =>
    rw [Motion.act_scale]
    exact rehom_rise _ z j.ne'
  | shift j =>
    rw [Motion.act_shift]
    exact (rehom_shift (slide_drift ..) (fun y => by rw [← of_slide,(h j).face]) z).trans
      (one_mul _).symm

theorem act_q : b.Q (m.act z) = m.l * b.Q z := by
  cases u with
  | scale j =>
    rw [Motion.act_scale]
    exact clean_rise _ z j.ne'
  | shift j =>
    rw [Motion.act_shift]
    exact (clean_shift (slide_drift ..) (fun y => by rw [← of_slide,(h j).loft]) z).trans
      (one_mul _).symm

theorem act_h : b.H (m.act z) = m.l * b.H z := by
  unfold Testament.H Booth.target
  rw [m.I_act,h.act_freq u,h.act_q u,mul_assoc,mul_add]

end Guard

theorem Anthem.mono {D S p H} (h : Anthem D S p H) {q} (l : q ≤ p) :
    Anthem D S q H :=
  { h with toRibbon := h.toRibbon.mono l }

theorem Motion.Link.bracket [ArcTheory] {m : Motion} {Q B : TS K → K} {z}
    (h : m.Link m.l Q Q z) (k : m.Link m.l B B z) (e : m.e = 1) :
    TS.bracket Q B (m.act z) = m.l * TS.bracket Q B z := by
  rw [TS.bracket,h.ham,e,one_smul,k.slope]
  rfl

theorem Axis.slope_zero [ArcTheory] [ElemTheory] {z : TS K} {g : TS K → K}
    (i : Axis) (hz : z.Crown) (h : HolAt g z) (k : ∀ t, g (i.turn z t) = g z) :
    difZ g z (i.vec z) = 0 := by
  have l := (i.slope hz 0).comp (show HolAt g _ from (i.zero hz).symm ▸ h)
  rw [i.zero hz] at l
  rw [← l.difZ,funext k,difZ_const]

namespace Second

open Tor.Bowl

variable (b : Testament K)

def mean (f : TS K → K) := Axis.axial.conv avg (Fast.gamma f)

def wave (f : TS K → K) := Axis.axial.conv primitive (Fast.gamma f)

def factor (z : TS K) := (b.yawRate (z.1,z.c))⁻¹

def tardy (f : TS K → K) (z : TS K) := factor b z * wave f z

def B (f : TS K → K) (z : TS K) := nu⁻¹ * Fast.B f z + tardy b f z

def C (f : TS K → K) : TS K → K :=
  Fast.C f - Fast.gamma f + mean f + bracket b.Q (tardy b f)

/-- Generator correction in mixed coordinates. -/
def E (f : TS K → K) (z : TS K) := B b f (z.castTo b.A)

theorem level_mean (f) : Level (mean f) := Axis.axial.level (Fast.level_gamma f)
theorem level_wave (f) : Level (wave f) := Axis.axial.level (Fast.level_gamma f)
theorem level_factor : Level (factor b) := fun _ => rfl
theorem level_slow (f) : Level (tardy b f) := fun _ => by
  rw [tardy,level_factor,level_wave]
  rfl

variable (f g : TS K → K) (t : K)

theorem mean_line (z) : mean (f+t • g) z = mean f z + t*mean g z :=
  Bowl.congr_line (fun _ _ => Fast.gamma_line ..)

theorem wave_line (z) : wave (f+t • g) z = wave f z + t*wave g z :=
  Bowl.congr_line (fun _ _ => Fast.gamma_line ..)

theorem slow_line : tardy b (f+t • g) = tardy b f + t • tardy b g :=
  funext fun _ => by rw [tardy,wave_line,mul_add,mul_left_comm _ t]; rfl

theorem factor_invariant (i : Axis) {z : TS K} (h : z.Crown) (x) :
    factor b (i.turn z x) = factor b z := by
  cases i <;> simp only [factor,Axis.turn,h.c_rotor] <;> rfl

end Second

end

variable [Request] [Design] [Block] [Aria]

/-- Nominal data, with guard. -/
structure Basis (a : Note) (S : Ward) (g : KV 4 → KMat 4 4) (e l : K)
    (b : Testament K) (π : TS K → TS K) : Prop
    extends View a g e l b π where
  cover : S.Cover Aria.booth.toTicks
  guard : Guard S b

namespace Basis

open Tor.Second

variable [Aurora] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory]
  {a : Note} {S : Ward} {g : KV 4 → KMat 4 4} {e l : K}
  {b : Testament K} {π : TS K → TS K} (v : Basis a S g e l b π)
  {p : ℝ} {z : TS K}
include v

omit [Aurora] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem a_law {m} (u : S.Uses m) {D} : m.Law D (m.l*m.e) b.A := by
  rw [u.e,mul_one]; exact fun z _ _ => v.guard.act_a u z

omit [ElemTheory] in
theorem factor_ok : Fringe a.desk.long (-T.sVal) (factor b) :=
  (v.inv_spin.comp a.desk.foot).congr (fun _ _ => rfl)

variable [IntegrationTheory] [GenericTheory] {f : TS K → K} (r : Ribbon a.desk.deep S.axes p f)
include r

omit [ElemTheory] [IntegrationTheory] [GenericTheory] in
theorem fit : Fast.Fit a.desk p f := Fast.fit_ribbon r v.cover.seam

theorem mean_ok : Fringe a.desk.long p (mean f) :=
  a.desk.conv (v.fit r).gamma_ok .axial Bowl.mild_avg

theorem wave_ok : Fringe a.desk.long p (wave f) :=
  a.desk.conv (v.fit r).gamma_ok .axial Bowl.mild_primitive

theorem slow_ok : Fringe a.desk.long (p-T.sVal) (tardy b f) :=
  (v.factor_ok.mul (v.wave_ok r)).mono (by price [])

abbrev loss : ℝ := s 410

theorem B_ok : Fringe a.desk.long (p-loss) (B b f) :=
  ((((v.fit r).B_ok.scaleK price_inv_nu).mono
    (show _ ≤ p+T.sVal-Aurora.width by price [])).add
    ((v.slow_ok r).mono (by price [])))

theorem E_ok : Fringe a.desk.flat (p-loss) (E b f) :=
  (v.B_ok r).comp v.script.cast_long

theorem bracket_ok : Fringe a.desk.deep (p-loss) (bracket b.Q (tardy b f)) :=
  (((v.slow_ok r).restrict a.desk.deep_long).diff_var a.desk.cozy
    (v.q.ham a.desk.cozy)).mono
      (show _ ≤ _ + (_ - Aurora.width) - Aurora.width by price [])

theorem C_ok : Fringe a.desk.deep (p-loss) (C b f) :=
  ((((v.fit r).C_ok.mono (show _ ≤ p+T.sVal-Aurora.width by price [])).sub
    (((v.fit r).gamma_ok.restrict a.desk.deep_long).mono (by price []))).add
    (((v.mean_ok r).restrict a.desk.deep_long).mono (by price []))).add (v.bracket_ok r)

section Linear

variable {h : TS K → K} (k : Ribbon a.desk.deep S.axes p h) (t : K)
include k

omit [IntegrationTheory] [GenericTheory] in
theorem B_line (x : a.desk.Long z) :
    B b (f+t • h) z = B b f z + t*B b h z := by
  rw [B,B,B,(v.fit r).B_line (v.fit k) t x,slow_line,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  karith

omit [IntegrationTheory] [GenericTheory] in
theorem E_line (x : a.desk.Flat z) :
    E b (f+t • h) z = E b f z + t*E b h z :=
  v.B_line r k t (v.script.cast_long.maps x)

theorem C_line (x : a.desk.Deep z) :
    C b (f+t • h) z = C b f z + t*C b h z := by
  have y := (Pad.Map.of_le a.desk.deep_long).maps x
  have d := ((v.slow_ok r).holAt a.desk.cozy y).hasDifZ (ham b.Q z)
  have d' := ((v.slow_ok k).holAt a.desk.cozy y).hasDifZ (ham b.Q z)
  simp only [C,Pi.add_apply,Pi.sub_apply,bracket]
  rw [(v.fit r).C_line (v.fit k) t y,Fast.gamma_line,mean_line,slow_line,
    show difZ (tardy b f + t • tardy b h) z (ham b.Q z) = _ from
      (d.add (d'.const_smul t)).difZ,smul_eq_mul]
  karith

end Linear

/-! ### Symmetries -/

section
variable {m : Motion} (u : S.Uses m)
include u

omit [GenericTheory]

theorem gamma_law : m.Law a.desk.long.s m.l (Fast.gamma f) :=
  (v.fit r).gamma_law (r.law u)

theorem mean_law : m.Law a.desk.long.s m.l (mean f) :=
  Axis.axial.law_plus u.e (v.gamma_law r u)

theorem slow_law : m.Law a.desk.long.s m.l (tardy b f) := by
  have w : m.Law a.desk.long.s m.l (wave f) :=
    Axis.axial.law_plus u.e (v.gamma_law r u)
  intro z x y
  rw [tardy,tardy,w x y,mul_left_comm _ m.l,factor,v.guard.act_spin u]
  rfl

theorem B_law : m.Law a.desk.long.s m.l (B b f) := by
  have w := (v.fit r).B_law (r.law u)
  rw [u.e,mul_one] at w
  exact (w.smul nu⁻¹).add (v.slow_law r u)

end

theorem B_ribbon : Ribbon a.desk.long S.axes (p-loss) (B b f) :=
  ⟨v.B_ok r,fun u => v.B_law r u⟩

theorem E_ribbon : Ribbon a.desk.flat S.axes (p-loss) (E b f) where
  toFringe := v.E_ok r
  law u z x y := by
    have w := (v.script.fringe.link a.desk.cozy (v.a_law u) x y).cast
    rw [E,w]
    exact v.B_law r u (v.script.cast_long.maps x) (w ▸ v.script.cast_long.maps y)

theorem C_ribbon : Ribbon a.desk.deep S.axes (p-loss) (C b f) where
  toFringe := v.C_ok r
  law {m} u := by
    change S.Uses m at u
    have i : a.desk.deep.s ⊆ a.desk.long.s := (Pad.Map.of_le a.desk.deep_long).maps
    refine ((((v.fit r).C_law (r.law u)).sub ((v.gamma_law r u).mono i)).add
      ((v.mean_law r u).mono i)).add ?_
    intro _ x y
    exact (v.q.link a.desk.cozy (fun z _ _ => v.guard.act_q u z) x y).bracket
      ((v.slow_ok r).link a.desk.cozy (v.slow_law r u) (i x) (i y)) u.e

omit [GenericTheory] in
theorem gamma_seam : Seam a.desk.long.s (Fast.gamma f) :=
  v.gamma_law r v.cover.seam

theorem mean_invariant (x : a.desk.Long z) (j k) :
    mean f (z.rotor j k) = mean f z := by
  have u : Axis.round.Invariant a.desk.long.s (mean f) :=
    (v.fit r).gamma_invariant.conv _
  have w : Axis.axial.Invariant a.desk.long.s (mean f) :=
    a.desk.avg_invariant (v.fit r).gamma_ok .axial (v.gamma_seam r)
  exact (congrArg (mean f) (show z.rotor j k = (z.rotor j 0).rotor 0 k by
    rw [x.crown.rotor_add,add_zero,zero_add])).trans
      ((w (x.turn .round j) k).trans (u x j))

omit [ElemTheory] [IntegrationTheory] [GenericTheory] r in
theorem C_foot (x : a.desk.Deep z) (e' : z.foot = z) :
    C b f z = mean f z := by
  have k : Fast.C f z = Fast.gamma f z := (congrArg (Fast.C f) e').symm.trans (Fast.C_foot ..)
  simp only [C,Pi.add_apply,Pi.sub_apply,k,v.tempo.bracket_foot x.crown e',add_zero,
    sub_self,zero_add]

theorem flat (x : a.desk.Deep z) (e' : z.foot = z) : NoTilt (C b f) z := by
  have y := (Pad.Map.of_le a.desk.deep_long).maps x
  have n := v.tempo.dif_bracket x.crown e' ((v.slow_ok r).holAt a.desk.cozy y)
    ((level_slow b f).noTilt z)
  have c := (v.fit r).C_ok.holAt a.desk.cozy x
  have d := (v.fit r).gamma_ok.holAt a.desk.cozy y
  have m := (v.mean_ok r).holAt a.desk.cozy y
  exact ((((v.fit r).C_noTilt x e').sub ((Fast.level_gamma f).noTilt z) c d).add
    ((level_mean f).noTilt z) (c.sub d) m).add ⟨n _,n _⟩ ((c.sub d).add m)
      ((v.bracket_ok r).holAt a.desk.cozy x)

theorem anthem : Anthem a.desk S (p-loss) (C b f) where
  toRibbon := v.C_ribbon r
  flat x := v.flat r x.foot rfl
  rot x j k := by
    rw [v.C_foot (x.foot.rotor ..) (by rw [rotor_foot]; rfl),v.C_foot x.foot rfl]
    exact v.mean_invariant r ((Pad.Map.of_le a.desk.deep_long).maps x.foot) j k

/-! ### Gain -/

section

variable (x : a.desk.Deep z)
include x

theorem slow_round : difZ (tardy b f) z z.U = 0 := by
  have h : Axis.round.Invariant a.desk.long.s (wave f) :=
    (v.fit r).gamma_invariant.conv _
  have y := (Pad.Map.of_le a.desk.deep_long).maps x
  exact Axis.round.slope_zero x.crown ((v.slow_ok r).holAt a.desk.cozy y) (fun _ => by
    rw [tardy,factor_invariant _ _ x.crown,h y]
    rfl)

theorem slow_axial :
    b.yawRate (z.1,z.c) * difZ (tardy b f) z Z = -Fast.gamma f z + mean f z := by
  have y := (Pad.Map.of_le a.desk.deep_long).maps x
  have h := v.factor_ok.holAt a.desk.cozy y
  have w := (v.wave_ok r).holAt a.desk.cozy y
  have zero : difZ (factor b) z Z = 0 :=
    Axis.axial.slope_zero x.crown h (factor_invariant _ _ x.crown)
  unfold tardy
  rw [((h.hasDifZ _).mul (w.hasDifZ _)).difZ,zero,zero_mul,zero_add,factor,
    mul_inv_cancel_left₀ (v.spin_pos x).ne']
  exact a.desk.slope_primitive (v.fit r).gamma_ok .axial (v.gamma_seam r) y

theorem slow_eq :
    advect b.H (tardy b f) z =
      difZ (tardy b f) z tick + (-Fast.gamma f z + mean f z) + bracket b.Q (tardy b f) z := by
  have y := (Pad.Map.of_le a.desk.deep_long).maps x
  have h := (v.slow_ok r).holAt a.desk.cozy y
  rw [v.tempo.advect_split x.crown h,Booth.orbit,h.difZ_dir_add,h.difZ_dir_add,
    h.difZ_dir_smul,h.difZ_dir_smul,v.slow_round r x,smul_zero,add_zero,
    smul_eq_mul,v.slow_axial r x]
  rfl

omit v r x in
private def flutter (b : Testament K) (g : TS K → K) (z : TS K) :=
  difZ g z tick +
  (b.roundRate (z.1,z.c) - nu - nu * retard z) * difZ g z z.U +
  b.yawRate (z.1,z.c) * difZ g z Z -
  difZ (fun x => b.Q x - initialQ x) z (ham g z)

omit r [GenericTheory] [IntegrationTheory] in
private theorem fast_eq {g' : TS K → K} (h : HolAt g' z) :
    advect b.H g' z = nu*difZ g' z (z.U+z.swing) + flutter b g' z := by
  rw [v.tempo.advect_split x.crown h,Booth.orbit,flutter,
    (v.tempo.q x.crown).difZ_sub (holAt_initialQ x.crown),
    ham_skew (holAt_initialQ x.crown) h,ham_skew (v.tempo.q x.crown) h,
    initialQ_swing x.crown h]
  simp only [h.difZ_dir_add,h.difZ_dir_smul,smul_eq_mul]
  karith

private theorem given :
    f z + advect b.H (B b f) z - C b f z =
      difZ (tardy b f) z tick + nu⁻¹ * flutter b (Fast.B f) z := by
  have y := (Pad.Map.of_le a.desk.deep_long).maps x
  have h := (v.fit r).B_ok.holAt a.desk.cozy y
  have w := (v.slow_ok r).holAt a.desk.cozy y
  have l : advect b.H (B b f) z = nu⁻¹ * advect b.H (Fast.B f) z + advect b.H (tardy b f) z :=
    (((h.hasDifZ _).const_smul nu⁻¹).add (w.hasDifZ _)).difZ
  rw [l,v.fast_eq x h,v.slow_eq r x,mul_add,inv_mul_cancel_left₀ nu_ne]
  simp only [C,Pi.add_apply,Pi.sub_apply]
  rw [← (v.fit r).solved y]
  karith

end

abbrev gain : ℝ := s 280

private theorem flutter_ok : Fringe a.desk.deep (p+gain) (flutter b (Fast.B f)) := by
  have c := a.desk.cozy (m := false) (j := .short)
  have h : Fringe a.desk.deep (p+T.sVal-Aurora.width) _ :=
    (v.fit r).B_ok.restrict a.desk.deep_long
  refine ((Fringe.add ?_ ?_).add ?_).sub ?_
  · exact (h.tick c).mono (show _ ≤ _ - a.τ by price [a.fast])
  · exact ((v.rate.sub ((a.desk.retard.scaleK price_nu).mono
      (show _ ≤ T.sVal+T.sVal by price []))).mul
        ((v.fit r).round.restrict a.desk.deep_long)).mono
          (show _ ≤ _ + (p+T.sVal-Aurora.width+T.sVal-Aurora.width) by price [])
  · exact (v.spin.mul (h.lon c)).mono (show _ ≤ _ + (_ - lambda) by price [])
  · exact (v.q_error.diff_var c (h.ham c)).mono
      (show _ ≤ _ + (_ - Aurora.width) - Aurora.width by price [])

/-- Correction identity, with smaller error. -/
theorem gain_ok : Fringe a.desk.deep (p+gain)
    (fun z => f z + advect b.H (B b f) z - C b f z) :=
  (((((v.slow_ok r).restrict a.desk.deep_long).tick a.desk.cozy).mono
      (show _ ≤ _ - a.τ by price [a.fast])).add
    ((v.flutter_ok r).scaleK price_inv_nu)).congr fun _ x => (v.given r x).symm

end Basis

end

/-!
## Optical Picard steps at launch

We solve the normalization residual equation on thick windows;
packing (for a slightly narrower aperture) happens separately.
The residual is a scalar field used as fixed point unknown; transport
inversion is the two-axis inversion. We do both a linear solve based
on exact nominal data and the nonlinear solve after adding tide.

Here and in the two-axis inversion, projections are the **canonical**
ones from the script, regardless of any explicitly given projection
in the nominal data (such projections might be specified on narrower
windows).
-/

section

open TS Tor

section
variable [Zoom]

theorem Motion.Link.advect [ArcTheory] {m : Motion} {H B : TS K → K} {z}
    (h : m.Link m.l H H z) (k : m.Link m.l B B z) (e : m.e = 1) :
    TS.advect H B (m.act z) = m.l * TS.advect H B z := by
  have t : m.lin TS.tick = TS.tick := by rw [m.lin_tick,e,one_smul]
  rw [TS.advect,h.ham,e,one_smul,← t,← m.lin_add,k.slope]
  rfl

theorem Ribbon.restrict {P Q : Pad (TS K)} {o p f} (h : Ribbon P o p f) (i : Q ≤ P) :
    Ribbon Q o p f :=
  ⟨h.toFringe.restrict i,fun u => (h.law u).mono (Pad.Map.of_le i).maps⟩

theorem loc_slide (z : TS K) (t φ : K) :
    (z + slide t φ).loc = AxK.shiftZ φ (AxK.shiftT t z.loc) := by
  funext i; fin_cases i
  · rfl
  · rfl
  · exact add_zero _
  · exact add_zero _

theorem Ward.Uses.sp {m : Motion} {S} (u : Ward.Uses S m) (i) : m.sp i = m.l := by
  unfold Motion.sp Motion.sx
  rw [u.e,u.d,mul_one]
  fin_cases i <;> exact mul_one _

end

open Tor.Second
variable [Request] [Design] [Block] [Aria] [Aurora] [Aria.Sound] [Aurora.Sound]
  [ArcTheory] [ElemTheory]
  {a : Note} {S : Ward} {e l : K} {b : Testament K} {π : TS K → TS K}
  {p : ℝ} {R f : TS K → K} {z : TS K}

namespace Basis

section
variable {g : KV 4 → KMat 4 4} (v : Basis a S g e l b π)
include v

theorem transport (r : Ribbon a.desk.hole S.axes p R) :
    Ribbon a.desk.deep S.axes p (fun z => R (project b.A z)) where
  toFringe := r.toFringe.comp v.script.proj
  law u _ x y := by
    have k := v.script.proj_act (v.a_law u) x y
    exact (congrArg R k).trans (r.law u (v.script.land x) (k ▸ v.script.land y))

variable [GenericTheory] [IntegrationTheory]
variable (r : Ribbon a.desk.deep S.axes p f)
include r

omit v r in
private def once (b : Testament K) (f : TS K → K) :=
  f + advect b.H (B b f) - C b f

private theorem once_ok : Ribbon a.desk.deep S.axes (p+gain) (once b f) where
  toFringe := v.gain_ok r
  law {m} u := by
    refine ((r.law u).add ?_).sub ((v.C_ribbon r).law u)
    intro _ x y
    have w := (v.B_ribbon r).restrict a.desk.deep_long
    exact (v.target.link a.desk.cozy (fun z _ _ => v.guard.act_h u z) x y).advect
      (w.toFringe.link a.desk.cozy (w.law u) x y) (Ward.Uses.e u)

private theorem once_arc {f'} (r' : Ribbon a.desk.deep S.axes p f') (x : a.desk.Deep z) :
    Arc (fun t => once b (f+t • f') z) := by
  have y := (Pad.Map.of_le a.desk.deep_long).maps x
  have h := (v.B_ok r).holAt a.desk.cozy y
  have k := (v.B_ok r').holAt a.desk.cozy y
  refine ((Arc.const (once b f z)).add (Arc.id.mul (.const (once b f' z)))).congr (fun t _ => ?_)
  simp only [once,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,advect]
  have d := ((h.hasDifZ (tick + ham b.H z)).add ((k.hasDifZ _).const_smul t)).difZ
  simp only [smul_eq_mul] at d
  rw [v.C_line r r' t x,difZ_congr ((a.desk.cozy.around y).mono (fun _ => v.B_line r r' t)),d]
  karith

omit r

/-- Linear solve, for data in mixed coordinates. -/
theorem linear (h : Ribbon a.desk.hole S.axes p R) :
    ∃ f, Ribbon a.desk.deep S.axes p f ∧
      ∀ z, a.desk.Hole z → (advect b.H (B b f) - C b f) (z.castTo b.A) = R z := by
  set J := fun x => R (project b.A x)
  have l : p < p+gain := by price []
  have k := v.transport h
  obtain ⟨f,r,w⟩ := Ribbon.picard (fun f => once b f - J) (-J) l (fun f r =>
    ⟨((v.once_ok r).mono l.le).sub k,fun x y => by
      rw [Pi.sub_apply,Pi.neg_apply,sub_neg_eq_add,sub_add_cancel]
      exact (v.once_ok r).price y⟩)
    (fun _ _ r r' _ y => (v.once_arc r r' y).sub (.const _))
  refine ⟨f,r,fun z x => ?_⟩
  have t := w (v.script.cast.maps x)
  simp only [once,J,Pi.add_apply,Pi.sub_apply,v.script.left x] at t
  rw [Pi.sub_apply]
  karith [t]

end

end Basis

/-! ### Nonlinear solve -/

abbrev sails := Ward.sail Aria.booth.toTicks

open AxK

omit [ElemTheory] in
theorem sky_act {m} (u : sails.Uses m) (x : a.desk.Hole z) :
    Aria.sky (m.act z).loc = Aria.sky z.loc := by
  cases u with
  | scale => rw [Motion.act_scale]; rfl
  | shift v =>
    obtain ⟨j,k,hj,hk,rfl,rfl⟩ := v
    have w (p q) (s) : shiftZ (p+q) s = shiftZ q (shiftZ p s) := by
      funext i; fin_cases i
      · rfl
      · exact (add_assoc ..).symm
      · rfl
      · rfl
    rw [Motion.act_shift,loc_slide,w,← mul_assoc]
    have y := a.zone (x.drift (slide_drift (j*Aria.booth.step / Aria.booth.m)
      (j*Aria.booth.yaw*K.pi)))
    rw [loc_slide] at y
    rw [Aria.Sound.periodic _ y k hk,Aria.Sound.screw _ (a.zone x) j hj]

variable [IntegrationTheory] [GenericTheory]

namespace Basis

def draft (b : Testament K) (f : TS K → K) := b.A + E b f

def goal (b : Testament K) (f : TS K → K) := b.H + C b f

private def err (b : Testament K) (f : TS K → K) :=
  residual Aria.sky (draft b f) (goal b f)

private def op (b : Testament K) (f : TS K → K) (z) :=
  f z + err b f (project b.A z)

private def src (b : Testament K) (z) :=
  massSq * source b.A (project b.A z)

variable (v : Basis a sails Aurora.round e l b π)
  (r : Ribbon a.desk.deep sails.axes double f)
include v r

theorem grad_e : Fringe a.desk.flat tiltPrice (gradTS (E b f)) :=
  ((v.E_ok r).grad a.desk.cozy).mono (show _ ≤ _ - Aurora.width by price [])

theorem save : Script a (draft b f) where
  fringe := v.script.fringe.add ((v.E_ok r).mono (by price []))
  gradient z x := by
    rw [draft,gradTS_add (v.script.hol x) ((v.E_ok r).holAt a.desk.cozy x),add_sub_right_comm]
    exact (v.script.gradient _ x).add (((v.grad_e r).price x).mono (by price []))

private theorem goal_ok : Fringe a.desk.deep 0 (goal b f) :=
  v.target.add ((v.C_ok r).mono (by price []))

private theorem err_law {m} (u : sails.Uses m) :
    m.Law a.desk.hole.s m.l (err b f) := by
  have s := v.save r
  have d : m.Law a.desk.flat.s (m.l*m.e) (draft b f) :=
    (v.a_law u).add (by rw [u.e,mul_one]; exact (v.E_ribbon r).law u)
  have h : m.Law a.desk.deep.s m.l (goal b f) :=
    Motion.Law.add (fun z _ _ => v.guard.act_h u z) ((v.C_ribbon r).law u)
  intro z x y
  have i := (Pad.Map.of_le (a.desk.short_flat (m := true))).maps
  have k := s.fringe.link a.desk.cozy d (i x) (i y)
  have p : physical (draft b f) (m.act z) = m.l • physical (draft b f) z := by
    funext j
    change m.sp j * _ + (gradTS _ _).2.1 j = m.l * (_ + _)
    rw [k.grad_x,u.sp,mul_add]
  unfold err residual energy
  rw [k.cast,p,k.grad_t,sky_act u x,root_rise _ _ m.pos.le,
    h (s.cast.maps x) (k.cast ▸ s.cast.maps y),mul_sub,mul_add]

section

variable [Silo.Warden.LowTheory]

private theorem small (x : a.desk.Deep z) :
    Price (double+gain) (op b f z - src b z) := by
  have d : Fringe a.desk.hole tiltPrice (draft b f - b.A) := by
    rw [draft,add_sub_cancel_left]
    exact ((v.E_ok r).restrict a.desk.short_flat).mono (by price [])
  have h : Fringe a.desk.deep tiltPrice (goal b f - b.target b.Q) := by
    rw [goal,Testament.H,add_sub_cancel_left]
    exact (v.C_ok r).mono (by price [])
  have k := v.contrast d h (v.script.land x) (B := B b f)
    (by rw [v.script.right x]; exact ((v.B_ok r).restrict a.desk.deep_long).holAt a.desk.cozy x)
    (fun _ _ => by rw [draft,add_sub_cancel_left]; rfl)
  change Price _ (err b f _ - (src b z + (advect b.H _ - (goal b f - b.H)) _)) at k
  rw [v.script.right x,goal,add_sub_cancel_left,Pi.sub_apply] at k
  rw [op,← add_sub,← sub_add_sub_cancel (err b f (project b.A z))
    (src b z + (advect b.H (B b f) z - C b f z)),add_sub_cancel_left,add_left_comm,add_sub (f z)]
  exact (k.mono (by price [])).add ((v.gain_ok r).price x)

private theorem next_ok : Ribbon a.desk.deep sails.axes double (op b f) := by
  have g : Ribbon a.desk.hole sails.axes 0 (err b f) :=
    ⟨(v.save r).residual a.canvas (v.goal_ok r),fun u => v.err_law r u⟩
  refine ((r.mono (by price [])).add (v.transport g)).reprice fun z x => ?_
  exact ((v.small r x).mono (by price [])).bring
    (((show Price double massSq by zprice []).mul
      (v.script.source.price (v.script.land x))).mono (by price []))

end

variable {f' : TS K → K} (k : Ribbon a.desk.deep sails.axes double f')
include k

private theorem grad_line (x : a.desk.Hole z) (t : K) :
    gradTS (draft b (f+t • f')) z = gradTS (draft b f) z + t • gradTS (E b f') z := by
  have y := x.flat a.desk.look
  have h := (v.save r).hol y
  have w : HolAt (t • E b f') z :=
    (HolAt.const t).mul ((v.E_ok k).holAt a.desk.cozy y)
  rw [← gradTS_smul,← gradTS_add h w]
  exact grad_congr ((a.desk.cozy.around y).mono (fun _ u => by
    simp only [Set.mem_ofPred_eq,draft,Pi.add_apply,Pi.smul_apply,smul_eq_mul,v.E_line r k t u,add_assoc]))

private theorem target_arc (x : a.desk.Hole z) :
    Arc (fun t => goal b (f+t • f') (z.castTo (draft b (f+t • f')))) := by
  let w : TS K := dx (gradTS (E b f') z).2.2
  have h : Price Aurora.width w :=
    Price.zero.pair ((((v.grad_e k).price (x.flat a.desk.look)).mono (by price [])).snd.snd.pair
      Price.zero)
  have c := a.desk.cozy (m := false) (j := .short)
  have y := (v.save r).cast.maps x
  have i := (((v.goal_ok r).hol c y).mono (c.disc y)).line h
  have j := (((v.C_ok k).hol c y).mono (c.disc y)).line h
  refine (i.add (Arc.id.mul j)).congr fun t ht => ?_
  have l : z.castTo (draft b f) + t • w = z.castTo (draft b (f+t • f')) := by
    simp only [w,dx,castTo,v.grad_line r k x t,Prod.snd_add,Prod.smul_snd,Prod.smul_mk,
      Prod.mk_add_mk,smul_zero,add_zero,add_assoc]
  have y' := (v.save (r.line k (High.price ht))).cast.maps x
  simp only [l,goal,Pi.add_apply,v.C_line r k t y',add_assoc]

variable [Silo.Warden.LowTheory]

private theorem err_arc (x : a.desk.Hole z) :
    Arc (fun t => err b (f+t • f') z) := by
  have y := a.canvas.gate (v.save r) x
  have h := Gate.fringe.hol Gate.cozy (x := (Aria.sky z.loc,physical (draft b f) z)) y
  have p : Price 0 (gradTS (E b f') z) :=
    ((v.grad_e k).price (x.flat a.desk.look)).mono (by price [])
  have q := h.line (Price.zero.pair p.snd.fst)
  refine ((q.add ((Arc.const (gradTS (draft b f) z).1).add
    (Arc.id.mul (.const (gradTS (E b f') z).1)))).congr ?_).sub (v.target_arc r k x)
  intro t _
  simp only [energy,physical,v.grad_line r k x t,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_zero,add_zero,add_assoc,smul_eq_mul]

private theorem op_arc (x : a.desk.Deep z) :
    Arc (fun t => op b (f+t • f') z) :=
  ((Arc.const (f z)).add (Arc.id.mul (.const (f' z)))).add
    (v.err_arc r k (v.script.land x))

omit r k

/-- Correction for adding the tide. -/
theorem nonlinear :
    ∃ f, Ribbon a.desk.deep sails.axes double f ∧
      ∀ z, a.desk.Hole z → residual Aria.sky (draft b f) (goal b f) z = 0 := by
  obtain ⟨f,r,h⟩ := Ribbon.picard (op b) (src b) (by price [])
    (fun _ r => ⟨v.next_ok r,fun _ => v.small r⟩)
    (fun _ _ r k _ => v.op_arc r k)
  refine ⟨f,r,fun z x => ?_⟩
  have j := h (v.script.cast.maps x)
  rw [op,v.script.left x,add_eq_left] at j
  exact j

end Basis

end

/-!
## Optical normalization with the tide

Finish the actual optical normalization at launch. We pack the
corrections obtained above: this keeps changes of the *raw*
fields small everywhere, which makes it easy to compare solutions.
-/

section

open TS Tor

variable [Request] [Design] [Block] [Aria] [Aurora] [Aria.Sound] [Aurora.Sound]
  [ArcTheory] [ElemTheory]

theorem Form.prism {g l b π} (h : Form g (-3) l b π) (hl : 0 < l) :
    Prism b.toBooth b.A (-1) (b.slack^10) := by
  let a : Note := ⟨0,longRate,by rw [abs_zero]; karith,le_rfl,long_echo⟩
  have v : View a _ _ _ _ _ :=
    ⟨h,by rw [abs_le]; constructor <;> karith, hl, room (show _ ≤ (0:K) by karith)⟩
  rw [h.setup.ticks,Aria.Sound.slack_eq]
  have cost {x : K} (hx : Price T.sVal x) : |x| ≤ mon 10^10 := by
    have p : 0 < mon 10 ^ 10 := pow_pos (mon_pos _) _
    have k : Low 100 (mon 10^10) := by zprice []
    exact ((hx.high (by price [])).abs_lt k).le.trans_eq (abs_of_pos p)
  have grad {z} (hz : z ∈ b.Band (-1)) : Price T.sVal (gradTS b.A z) := by
    have x : z ∈ Aria.booth.Shore a.e := by
      rw [← h.setup.shore]
      exact Booth.band_shore (by rw [h.setup.ticks]; exact Aria.scale_pos)
        (by karith) ((le_abs_self _).trans a.aperture) hz
    exact v.script.grad.price ((Booth.of_shore Aria.scale_pos a.aperture x).flat a.desk.look)
  refine ⟨?_,fun _ hz => cost (grad hz).fst,
    fun _ hz i => cost (price_pi_iff.mp (grad hz).snd.fst i),
    fun _ hz i => cost (price_pi_iff.mp (grad hz).snd.snd i)⟩
  rw [h.setup.boost]
  intro y hy
  refine (Aria.modest y hy).trans ?_
  rw [Aria.Sound.scale_eq]
  exact (le_abs_self _).trans (cost (Price.mon _))

namespace Landing

open Orb Orb.Chart Tor.Second Tor.Basis

variable [Chart] [Chart.OK]

abbrev a : Note :=
  ⟨-3.5,longRate,by rw [abs_le]; constructor <;> karith,le_rfl,long_echo⟩

omit [Aria] [Aurora] [Aria.Sound] [Aurora.Sound] [ArcTheory] [ElemTheory] [Chart] [OK] in
theorem pass : Reserve a.e (-3) :=
  ⟨room (show (-3.5:K)+_ ≤ _ by karith), by rw [abs_le]; constructor <;> karith⟩

omit [Aurora.Sound] [ArcTheory] [ElemTheory] in
theorem base : Basis a sails Aurora.round (-4) 0.002 pact Chart.proj :=
  ⟨old (room (show _ ≤ (-3.5:K) by karith)), Ward.sail_cover Aria.Sound.ticks,
    fun _ _ _ => Chart.OK.fixed ..⟩

/-- Packed corrections. -/
structure Corrections where
  A : TS K → K
  H : TS K → K
  F : TS K → K
  L : TS K → K
  f : K × K → K
  engine : Script a (pact.A+A)
  solution (z) : a.desk.Hole z → residual Aria.sky (pact.A+A) (pact.H+H) z = 0
  cargo : Packed a (-3) sails (double-loss) A H F L f

namespace Corrections

variable (d : Corrections)

def result := bundle (pact.face+d.F) (pact.loft+d.L) (pact.freq+d.f)

def projection := project (pact.A+d.A)

section
omit [ElemTheory]
omit [OK] in
theorem motor : Engine a (-3) (pact.A+d.A) d.result.face :=
  ⟨d.engine,fun z hz => by
    change rehom (pact.face + d.F) z = _
    rw [rehom_add, Pi.add_apply,d.cargo.face hz]; rfl,
    pass.le,by rw [abs_le]; constructor <;> karith⟩

theorem stored : Cargo longRate 0 d.result.toBooth (-3) d.result.face d.result.loft d.result.freq :=
  let h := (base.setup.cargo.mp base.cargo).narrow Aria.scale_pos (show (-4:K) ≤ -3 by karith)
  (h.add (d.cargo.cargo.mono (by price []))).refreq _

theorem screw (j : K) (h : IntK j) :
    Fixed d.result (j*d.result.step/d.result.m) (j*d.result.yaw*K.pi) :=
  let u := Chart.OK.fixed (j*d.result.step/d.result.m) (j*d.result.yaw*K.pi)
  let v := d.cargo.fixed (Ward.sail_screw h)
  ⟨fun z => congrArg₂ (· + ·) (u.face z) (v.face z),
    fun z => congrArg₂ (· + ·) (u.loft z) (v.loft z),
    fun z => congrArg₂ (· + ·) (u.freq z) (v.freq z)⟩

theorem quadratic {z : TS K} (h : z.Crown) : d.result.Q z = pact.Q z + clean d.L z :=
  have k : z.foot.2.2 0 ≠ 0 := h.west.ne
  clean_add (holAt_rehom k ⟨_,base.cargo.loft.hol _⟩)
    (holAt_rehom k ⟨_,d.cargo.cargo.loft.hol _⟩)

theorem target {z} (hz : Aria.booth.Deep (-3) z) : d.result.H z = (pact.H+d.H) z := by
  change z.I * (pact.freq _ + d.f _) + d.result.Q z = _
  rw [mul_add,d.quadratic hz.crown,add_add_add_comm,d.cargo.target hz]
  rfl

theorem center (x) : Price T.sVal (d.result.freq x - nu) := by
  change Price _ (pact.freq x + d.f x - nu)
  rw [add_sub_right_comm]
  exact (base.freq _).add ((d.cargo.cargo.freq.price x).mono (by price []))

theorem increment : d.result.yawRate = pact.yawRate + spur d.f :=
  funext fun _ => spur_add (f := pact.freq) (g := d.f)
    ⟨_,base.cargo.freq.hol _⟩ ⟨_,d.cargo.cargo.freq.hol _⟩

end

theorem q_est (z) (h : z ∈ Aria.booth.Far (-3)) :
    Price dust (d.result.Q z - initialQ z) := by
  have x := (Booth.of_far Aria.scale_pos pass.size h).mono pass.le
  rw [d.quadratic x.crown,add_sub_right_comm]
  exact (base.q_error.price x).add
    (((a.desk.clean (d.cargo.cargo.loft_slow.restrict
      (slow_mono le_rfl (subset_univ _)))).price x).mono
        (show _ ≤ _ + T.sVal - Aurora.width by price []))

omit [OK] in
theorem change_yaw : Fringe a.musicPad tiltPrice (spur d.f) :=
  (d.cargo.song.toFringe.spur (cozy_score width_pos.le a.desk.rates.t)).mono
    (show _ ≤ _ - 2*Aurora.width by price [])

theorem yaw (x) : Price (s 295) (d.result.yawRate x) := by
  rw [d.increment]
  exact (base.yaw x).add ((d.change_yaw.price (mem_univ x)).mono (by price []))

theorem positive (x : K × K) (h : x.2 ∈ Icc (0.0575 + 0.0001 * -3) 1) :
    0.001 * Aria.booth.scale ≤ d.result.yawRate x := by
  have l := base.positive x ⟨by karith [h.1],h.2⟩
  rw [base.setup.ticks,Aria.Sound.scale_eq] at l
  have hi := (d.change_yaw.price (mem_univ x)).high (show T.sVal < _ by price [])
  have q := hi.abs_lt (show Low T.sVal (0.001*T.sZ) by zprice [])
  rw [abs_of_pos (show 0 < 0.001*T.sZ by karith [spin_pos]),abs_lt] at q
  rw [Aria.Sound.scale_eq,d.increment,Pi.add_apply]
  karith [q.1,l]

theorem precession (x : K × K) (h : x.2 ∈ Icc 0.07 0.4) :
    Price (2 * T.sVal) (d.result.yawRate x - K.sqrt 3 / 27 * Aria.booth.scale) := by
  rw [d.increment,Pi.add_apply,add_sub_right_comm,← base.setup.ticks]
  exact (base.precession x h).add ((d.change_yaw.price (mem_univ x)).mono (by price []))

theorem twist (x : K × K) (h : x.2 ∈ Icc 0.07 0.4) :
    Price (2 * T.sVal + s 295)
      (spur d.result.yawRate x - nu * (5/24) * Aria.booth.scale^2) := by
  have c := cozy_score width_pos.le a.desk.rates.t
  have k : HolAt pact.yawRate x := ((base.tempo.freq x).holAt_difZ_const (0,1)).neg
  rw [d.increment,spur_add k (d.change_yaw.holAt c (mem_univ x)),add_sub_right_comm,
    ← base.setup.ticks]
  exact (base.twist x h).add (((d.change_yaw.spur c).price (mem_univ x)).mono
    (show _ ≤ _ - 2*Aurora.width by price []))

theorem yaw_slow :
    Fringe a.desk.deep (s 295) (fun z => d.result.yawRate (z.1,z.c)) := by
  rw [d.increment]
  exact base.spin.add ((d.change_yaw.comp a.desk.to_score).mono (by price []))

theorem inverse :
    Fringe a.desk.deep (-T.sVal) (fun z => (d.result.yawRate (z.1,z.c))⁻¹) := by
  have k := (d.change_yaw.comp a.desk.to_score).mul base.inv_spin
  have j := (Fringe.const Price.one).add (k.mono (by price []))
  refine ((base.inv_spin.div j (fun _ x =>
    (ExactPrice.one.add ((k.price x).high (by price []))).low)).mono
      (by price [])).congr fun z x => ?_
  have n := (base.spin_pos x).ne'
  beta_reduce
  rw [d.increment,Pi.add_apply,← div_eq_mul_inv,one_add_div n,div_div_eq_mul_div,
    inv_mul_cancel₀ n,one_div]

theorem form : Form Aria.sky (-3) 0.001 d.result d.projection :=
  let i := a.far_mono pass.size pass.le
  ⟨rfl,d.stored,d.screw,d.center,d.yaw,d.positive,d.precession,d.twist,
    base.freq_open.add
      ((d.cargo.song.toFringe.restrict (thin_open width_pos.le)).mono (by price [])),
    d.yaw_slow.restrict i, d.inverse.restrict i,
    d.motor.equation d.solution (fun _ => d.target),d.motor.gradient,d.q_est,
    d.motor.proj_reg,d.motor.right,d.motor.left⟩

include d in
theorem done : ∃ _ : Actual, Actual.OK := by
  let a' : Actual := ⟨d.result,d.projection⟩
  refine ⟨a',d.form,?_,?_,?_,d.form.prism (by karith)⟩
  · intro z
    change Price _ (pact.face z + d.F z - _)
    rw [add_sub_cancel_left]
    exact (d.cargo.cargo.face.price z).mono (by price [])
  · intro z
    change Price _ (pact.loft z + d.L z - _)
    rw [add_sub_cancel_left]
    exact (d.cargo.cargo.loft.price z).mono (by price [])
  · intro x
    change Price _ (pact.freq x + d.f x - _)
    rw [add_sub_cancel_left]
    exact (d.cargo.cargo.freq.price x).mono (by price [])

end Corrections

variable [IntegrationTheory] [GenericTheory] [KmanTheory] [Silo.Warden.LowTheory]

theorem landing : ∃ _ : Actual, Actual.OK := by
  obtain ⟨r,h,j⟩ := base.nonlinear
  obtain ⟨_,_,_,m⟩ := pack pass base.cover (base.E_ribbon h) (base.anthem h)
  exact Corrections.done ⟨_,_,_,_,_,base.save h,j,m⟩

@[instance_reducible] def actual : Actual := landing.choose

theorem actualOK : @Actual.OK _ _ _ _ _ actual := landing.choose_spec

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Tor.Landing.actual
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Tor.Landing.actualOK

end Landing

end

/-!
## Slow correction at launch

Package the linear optical correction obtained above. Gives
an exact linear solve from an actual normalization; like that
normalization, the inputs and outputs are *slow* (no hard phases).
-/

section

open TS Filter

/-- Full variation of the target, in terms of variations of the two
fields parametrizing it. -/
def hamilton [Zoom] (f : K × K → K) (L : TS K → K) (z : TS K) :=
  z.I * f (z.1,z.c) + L z

section
variable [Zoom] [ArcTheory]

theorem grad_line {A B : TS K → K} {z} (h : HolAt A z) (k : HolAt B z) (t : K) :
    gradTS (A+t • B) z = gradTS A z + t • gradTS B z :=
  let j : HolAt (t • B) z := (HolAt.const t).mul k
  by rw [gradTS_add h j,gradTS_smul]

theorem tweak_eq {b : Testament K} {g A f L z} (h : b.Edge g b.A b.Q z)
    (k : HolAt A z) (j : HolAt (hamilton f L) (z.castTo b.A)) :
    tweak b g A L f z =
      difZ (b.pkAlg (g z.loc) b.Q z) (gradTS b.A z) (gradTS A z) -
      hamilton f L (z.castTo b.A) := by
  let X (t : K) := gradTS b.A z + t • gradTS A z
  let Y (v : TS K) := (z.1,z.2.1+v.2.2,z.2.2)
  let M := b.pkAlg (g z.loc) b.Q z
  have i := HasDifZ.id (x := (0 : K)) (v := (1 : K))
  have d : HasDifZ X 0 1 (gradTS A z) := by
    simpa using (HasDifZ.const (gradTS b.A z)).add (i.smul (.const (gradTS A z)))
  have zero : X 0 = gradTS b.A z := by simp [X]
  have a := d.comp (show HolAt M (X 0) by rw [zero]; exact h.alg)
  have n := (HasDifZ.const z.1).pair
    (((HasDifZ.const z.2.1).add d.snd.snd).pair (.const z.2.2))
  have t := a.sub (i.mul (n.comp (show HolAt (hamilton f L) (Y (X 0)) from
    by rw [zero]; exact j)))
  rw [zero,zero_mul,one_mul,add_zero] at t
  unfold tweak
  refine (difZ_congr (Eventually.of_forall ?_) 1).trans t.difZ
  intro u
  change Booth.pkl _ _ _ _ _ = M (X u) - u*hamilton f L (Y (X u))
  rw [Booth.pkl,grad_line h.generator k]
  simp only [M,Booth.pkAlg,Booth.target,X,Y,hamilton,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  karith

end

variable [Request] [Design] [Block] [Aria]

theorem Form.guard {g e l b π} (v : Form g e l b π) :
    Guard (Ward.deck b.toTicks) b := by
  intro t φ h
  have k : Slides b.optPer (TS.of t φ 0 0 0 0 0) := by
    rw [of_slide]
    exact ⟨h.1,.vec3 h.2 .zero .zero,.zero⟩
  exact ⟨v.cargo.face.tile k,v.cargo.loft.tile k,v.cargo.freq.tile ⟨h.1,.zero⟩⟩

open Second
variable [Aurora] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory] [KmanTheory]

theorem Basis.echo {a S g e l b π} (v : Basis a S g e l b π)
    (c : Canvas a g) {p R} (h : Ribbon a.desk.hole S.axes p R)
    {k} (w : Reserve a.e k) :
    ∃ F L f, Cargo a.τ (p-Basis.loss) b.toBooth k F L f ∧
      EqOn (tweak b g (rehom F) (clean L) f) R (b.Shore k) := by
  obtain ⟨r,rh,i⟩ := v.linear h
  obtain ⟨F,L,f,m⟩ := pack w v.cover (v.E_ribbon rh) (v.anthem rh)
  refine ⟨F,L,f,v.setup.cargo.mpr m.cargo,?_⟩
  rw [v.setup.shore]
  intro z hz
  let d := a.set w.size
  have x : d.desk.Hole z := Booth.of_shore Aria.scale_pos w.size hz
  have x' := x.mono w.le
  have y : d.desk.Deep (z.castTo b.A) := (v.script.set w.size w.le).cast.maps x
  have y' := y.mono w.le
  have qq : hamilton f (clean L) =ᶠ[nhdsZ (z.castTo b.A)] C b r :=
    (d.desk.cozy.around y).mono (fun _ => m.target)
  have ff : rehom F =ᶠ[nhdsZ z] E b r :=
    (d.desk.cozy.around (x.flat d.desk.look)).mono (fun _ => m.face)
  have a0 := v.edge c x'
  have u := ((v.B_ok rh).restrict a.desk.deep_long).holAt a.desk.cozy y'
  rw [tweak_eq a0
        (((v.E_ok rh).holAt a.desk.cozy (x'.flat a.desk.look)).congr ff.symm)
        (((v.C_ok rh).holAt a.desk.cozy y').congr qq.symm),
      a0.slope,show hamilton _ _ _ = _ from m.target y,
      ← physical,
      ← v.vary c x' u ff]
  exact i z x'

variable [Silo.Warden.LowTheory] [Orb.Chart] [Actual] [Actual.OK]

theorem echo : Echo where
  responds := by
    intro i j hi hij hj gap p R r t l
    have room' : Room i j := ⟨hij,gap⟩
    have f := room'.front
    have g := room'.rear
    have bnd {x : K} (a : i ≤ x) (b : x ≤ j) : |x| ≤ 8 := by
      rw [abs_le]; constructor <;> karith [hi,hj,a,b]
    let a : Note := ⟨_,echoRate,bnd f.lt.le g.lt.le,long_echo,le_rfl⟩
    have v := now (a := a) ((room (by karith [hi])).step f.lt.le)
    have q : Basis a (Ward.deck Actual.pact.toTicks) _ _ _ _ _ :=
      ⟨v, by rw [v.setup.ticks]; exact fun _ _ h => h, v.guard⟩
    have s : a.desk.hole.s ⊆ Actual.pact.Shore i := by
      rw [v.setup.shore]
      exact fun _ hx => Booth.Thick.shore hx Aria.scale_pos
        (bnd le_rfl hij.le) f.lt f.low
    obtain ⟨_,_,_,c,w⟩ := q.echo a.canvas
      ((Ribbon.deck r l t).restrict (slow_mono le_rfl s))
      ⟨g,bnd hij.le le_rfl⟩
    exact ⟨_,_,_,c.mono (by price []),w⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Tor.echo

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor
