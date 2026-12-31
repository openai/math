module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CivicSunTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Sides
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Outlook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Sunlight interpolation

At the upper graph (ADS `rattach`), present compact solver a global
field using the opened outer metric where it applies and blending
back to the stationary venue otherwise. This file: interpolation at
any port. Use `Lamp.Ready`; instantiated in subsequent file. Handles
motion estimates with angular and temporal width better than spatial.
Also transfer of explicit drift bounds to late zooms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sunlight

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KArith

open Ultra ZoomCalc

open Station Harbor AxK
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [Zoom]

section
variable {x y : KV 4}

abbrev Near (x : KV 4) := x ∈ shell 0.385

def aim (p : KV 4 × K) := sdir (rot p.2 p.1)

variable [AxK.Theory]

lemma spread (hx : Near x) : disc 0 x ⊆ shell 0.39 :=
  widen_shell hx (by karith) (by rw [show (0.39:K)-0.385=0.005 by karith]; zprice [])

lemma missed (hx : ¬ Near x) (hy : y ∈ disc 0 x) : y ∉ shell 0.38 :=
  fun ha => hx (widen_shell ha (by karith) (p := 0)
   (by rw [show (0.385:K)-0.38=0.005 by karith]; zprice []) (by rw [disc_eq hy]; exact mem_disc_self))

omit [AxK.Theory] in
lemma cost (hx : x ∈ shell 0.39) : ExactPrice 0 (srad x) := by
  obtain ⟨l,u⟩ := tall hx; zprice +sign [l,u]

lemma direction_unit (hx : 0 < srad x) : sdir x ⬝ᵥ sdir x = 1 := by
  simpa [dotProduct,Fin.sum_univ_succ,dr,sdir,ktx] using dr_dot_self hx

lemma direction_dom (hx : 0 < srad x) : sdir x ∈ heightDom := by
  change High 0 _
  rw [direction_unit hx, sub_self]
  exact .zero

lemma direction_price : Price 0 (sdir x) :=
  fun i => by simpa [dr,sdir,ktx] using (price_dr x).apply i.succ

lemma hit : aim (x,0) = sdir x := by unfold aim; rw [rot_zero]

lemma fired (hx : Near x) {p} (hp : p ∈ disc 0 (x,0)) : aim p ⬝ᵥ aim p = 1 :=
  direction_unit (by rw [srad_rot]; karith [tall (spread hx hp.fst)])

variable [ArcTheory]

lemma aim_ok (hx : Near x) : Hol aim (disc 0 (x,0)) := by
  have f : Hol (fun p => rot p.2 p.1) (disc 0 (x,0)) :=
    (hol_rot 0).comp (Hol.id.snd.pair Hol.id.fst) (fun _ h => ⟨h.snd, trivial⟩)
  have c := cost (spread hx mem_disc_self)
  have g : Hol (fun p => srad (rot p.2 p.1)) (disc 0 (x,0)) := by
    simp only [srad_rot]
    exact (hol_srad c.low).comp Hol.id.fst (fun _ h => h.fst)
  exact (g.inv (fun _ h => by rw [srad_rot]; exact cost (spread hx h.fst))).smul
    (hol_pi_iff.mpr fun i => f.apply i.succ)

lemma aim_into (hx : Near x) {w : ℝ} (hw : 0 ≤ w) :
    Set.MapsTo aim (disc w (x,0)) (disc w (sdir x)) := by
  intro p hp
  have h := (aim_ok hx).high_sub_disc (fun _ _ => direction_price)
    (hp.mono hw) mem_disc_self hp
  rwa [zero_add, sub_zero, hit] at h

end

variable [Request] [Design] [Block] [Morn] [Shed] [Bell] [AlmanacTables]

abbrev space (p : Port) := Relay.feeSpace p.dw
abbrev angle (p : Port) := Relay.feeAngle p.dw
abbrev spin (p : Port) := p.dw * T.sVal
abbrev wage (p : Port) := p.dw * s 650

abbrev face (p : Port) := Sun.screenK p.gap p.height

structure Open (p : Port) : Prop extends p.Safe where
  dw : 0 ≤ p.dw
  size_price : ExactPrice (spin p) p.s
  size_pos : 0 < p.s
  margin : 0 < p.pow (s 270)
  gap_price : ExactPrice p.w p.gap
  gap_pos : 0 < p.gap
  gap_read : Reads p.gap (p.atWorld (d ^ width))
  slow_pos : 0 < p.slow

namespace Open

variable {p : Port} (o : Open p)
include o

lemma fees :
    0 ≤ p.azimuth ∧ p.azimuth ≤ angle p ∧ angle p ≤ p.w ∧
    p.w ≤ space p ∧ space p ≤ wage p ∧ p.delay ≤ angle p := by
  unfold space angle wage Relay.feeSpace Relay.feeAngle Port.azimuth Port.w Port.delay width
  repeat' apply And.intro
  · exact mul_nonneg o.dw (by eprice [])
  all_goals
    apply mul_le_mul_of_nonneg_left _ o.dw
    eprice []

lemma volley : p.w ≤ spin p + angle p - p.azimuth := by
  unfold Port.w width spin angle Relay.feeAngle Port.azimuth
  rw [← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by eprice []) o.dw

lemma spin_space : spin p ≤ space p :=
  mul_le_mul_of_nonneg_left (by eprice []) o.dw

lemma angle_nonneg : 0 ≤ angle p := le_trans o.fees.1 o.fees.2.1

lemma az : p.azimuth ≤ angle p := o.fees.2.1
lemma cost_le : p.w ≤ space p := o.fees.2.2.2.1
lemma angle_le : angle p ≤ space p := le_trans o.fees.2.2.1 o.cost_le

lemma nonneg : 0 ≤ space p := le_trans o.angle_nonneg o.angle_le

lemma height_price {n : KV 3} (hn : n ⬝ᵥ n = 1) : Price (spin p) (p.height n) := by
  apply o.size_price.price.of_le
  · karith [(o.height_size n hn).1, o.size_pos]
  · karith [(o.height_size n hn).2, o.margin * o.size_pos, o.size_pos]

variable {x : KV 4}
variable [AxK.Theory] [ArcTheory]

omit [Request] [Design] [Block] [Morn] [Shed] [Bell] [AlmanacTables] o [ArcTheory] in
lemma dom (hx : Near x) : sdir x ∈ heightDom :=
  direction_dom (by karith [tall (spread hx mem_disc_self)])

lemma tilted (hx : Near x) :
    Hol (fun z => p.height (aim z)) (disc p.azimuth (x,0)) :=
  (o.height_hol _ (dom hx)).comp
    ((aim_ok hx).mono fun _ h => h.mono o.fees.1) (aim_into hx o.fees.1)

lemma tilt (hx : Near x) {z} (hz : z ∈ disc (angle p) (x,0)) :
    High p.w (p.height (aim z) - p.height (sdir x)) := by
  rw [← hit]
  exact ((o.tilted hx).high_sub_disc
    (fun _ h => o.height_price (fired hx (h.mono o.fees.1)))
    (hz.mono o.az) mem_disc_self hz).mono o.volley

abbrev line (p : Port) (x : KV 4) :=
  srad x - (3 + p.height (sdir x) + 16 * p.gap)

lemma moved (hx : Near x) {y z} (hy : y ∈ disc (space p) x) (hz : z ∈ disc (angle p) 0) :
    High p.w (line p (rot z y) - line p x) := by
  have a := o.tilt hx (show (y,z) ∈ _ from (hy.mono o.angle_le).pair hz)
  unfold aim at a
  unfold line
  rw [srad_rot]
  rw [sub_sub_sub_comm, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
  exact ((srad_disc hy).mono o.cost_le).sub a

/-- Triple overlap: Near and warning line meet. -/
def Noon (p : Port) (x : KV 4) :=
  Near x ∧ -(2 * p.gap) ≤ line p x

lemma usable (hx : Noon p x) : disc (space p) x ⊆ p.bay := by
  intro y hy
  have h := o.moved hx.1 hy mem_disc_self
  rw [rot_zero] at h
  have small := h.abs_lt o.gap_price.low
  rw [abs_of_pos o.gap_pos] at small
  have b := tall (spread hx.1 (hy.mono o.nonneg))
  refine ⟨by karith [b], ?_, by karith [b]⟩
  have l := hx.2
  unfold line at small l
  karith [abs_lt.mp small, l]

lemma dark (hx : ¬ Noon p x) {y z} (hy : y ∈ disc (space p) x) (hz : z ∈ disc (angle p) 0) :
    face p (rot z y) = 0 := by
  by_cases n : Near x
  · have l := lt_of_not_ge (fun h => hx ⟨n,h⟩)
    have h := (o.moved n hy hz).abs_lt o.gap_price.low
    rw [abs_of_pos o.gap_pos] at h
    exact Sun.screenK.zero_in o.gap_pos.le
      (sub_nonpos.mp (show line p (rot z y) ≤ 0 by karith [l,abs_lt.mp h]))
  · apply Sun.screenK.zero_out
    rw [srad_rot]
    exact le_of_not_ge (missed n (hy.mono o.nonneg))

variable [ElemTheory]

lemma gleam (hx : Near x) :
    Hol (fun q => face p (rot q.2 q.1))
      (disc (space p) x ×ˢ disc (angle p) (0:K)) := by
  simp only [face, Sun.screenK]
  let D := disc (space p) x ×ˢ disc (angle p) (0:K)
  have reach : Set.MapsTo Prod.fst D (disc 0 x) := fun _ h => h.1.mono o.nonneg
  have line_hol : Hol (fun q => line p (rot q.2 q.1)) D := by
    simp only [line,srad_rot]
    apply ((hol_srad (cost (spread hx mem_disc_self)).low).comp Hol.id.fst reach).sub
    exact ((Hol.const _).add ((o.tilted hx).mono
      (fun q h => ((h.1.mono o.angle_le).pair h.2).mono o.az))).add (.const _)
  apply Hol.mul
  · simp only [srad_rot]
    exact (Ground.hol_curtain x).comp Hol.id.fst reach
  · apply (hol_smoothTransition (line p x / (4*p.gap))).comp
    · simp only [div_eq_mul_inv]
      exact line_hol.mul (.const _)
    · intro q h
      change High 0 (line p (rot q.2 q.1) / (4*p.gap) - line p x / (4*p.gap))
      rw [← sub_div]
      zprice [o.moved hx h.1 h.2, o.gap_price]

end Open

structure Lamp where
  port : Port
  venue : Pot
  source : Hy (V 4 → Mat 4 4)
  a : K

namespace Lamp
variable (l : Lamp)

abbrev advance (v : K) := l.a * v / l.port.slow

def lit (v : K) (x : KV 4) :=
  l.venue x + face l.port x • (l.port.shed (shiftT (l.advance v) x) - l.venue x)

structure Ready : Prop extends Open l.port where
  pace : Price 0 l.a
  toric : ∀ x, ToricAt l.venue x
  width : ∀ x, Hol l.venue (disc (wage l.port) x)
  symmetric : ∀ x, (l.venue x).IsSymm
  draws : ∀ x, DrawsAt l.venue l.source x

/-! ### Time -/

variable [AxK.Theory]

section

omit [Shed] [Bell] [AlmanacTables]
variable {p : Port} {x : KV 4}

omit [Request] [Design] [Block] [Morn] in
lemma sdir_time (t : K) : sdir (shiftT t x) = sdir x := by
  rw [sdir,sdir,ksp_shiftT,srad_shiftT]

lemma face_time (t : K) : face p (shiftT t x) = face p x := by
  simp only [face, Sun.screenK,srad_shiftT,sdir_time]

lemma bay_time (hx : x ∈ p.bay) (t : K) : shiftT t x ∈ p.bay := by
  change 0 < srad _ ∧ _
  rwa [srad_shiftT,sdir_time]

end

namespace Ready
variable {l : Lamp} (r : l.Ready) {x : KV 4}
include r

omit [AxK.Theory] in
lemma live (hx : face l.port x ≠ 0) :
    x ∈ shell 0.38 ∧ x ∈ l.port.bay := by
  have a : x ∈ shell 0.38 :=
    le_of_not_ge (fun h => hx (Sun.screenK.zero_out h))
  have b := tall (shell_subset (by karith) a)
  refine ⟨a, by karith [b], ?_, by karith [b]⟩
  have h := le_of_not_ge (fun h => hx (Sun.screenK.zero_in r.gap_pos.le h))
  karith [h,r.gap_pos]

lemma symmetry (v : K) (x : KV 4) : (l.lit v x).IsSymm := by
  by_cases h : face l.port x = 0
  · rw [lit,h,zero_smul,add_zero]; exact r.symmetric _
  exact (r.symmetric x).add (((r.symm _ (bay_time (r.live h).2 _)).sub (r.symmetric x)).smul _)

lemma shift {u t} (h : l.port.Time (l.advance u + t)) (v : K) (x : KV 4) :
    l.lit (v+u) (shiftT t x) = l.lit v x := by
  rw [lit,lit,face_time,(r.toric _).time]
  by_cases hx : face l.port x = 0
  · rw [hx,zero_smul,zero_smul]
  have q : l.advance (v+u) + t = l.advance u + t + l.advance v := by
    unfold advance
    rw [mul_add,add_div]
    abel
  rw [← shiftT_add,q,shiftT_add,r.periodic _ (bay_time (r.live hx).2 _) _ h]

lemma centered (v : K) (x : KV 4) :
    l.lit v x = l.lit 0 (shiftT (l.advance v) x) := by
  rw [lit,lit,face_time,(r.toric x).time,show l.advance 0 = 0 by simp [advance],shiftT_zero]

/-! ### A motion estimate

Spatial price is global (wage) or finer if the stationary background
is sharper locally. Longitude and slow time can use angular price.
-/

lemma arc [ArcTheory] [ElemTheory] {w : ℝ} (hw : space l.port ≤ w)
    (ven : Hol l.venue (disc w x)) (v : K)
    {X : K → KV 4} {V t z : K → K}
    (hx : Arc X) (mx : Set.MapsTo X delta (disc w x))
    (hv : Arc V) (mv : Set.MapsTo V delta (disc (angle l.port) v))
    (ht : Arc t) (mt : Set.MapsTo t delta (disc (angle l.port) 0))
    (hz : Arc z) (mz : Set.MapsTo z delta (disc (angle l.port) 0)) :
    Arc (fun u => l.lit (V u) (shiftT (t u / l.port.slow) (rot (z u) (X u)))) := by
  have mat := (hol_rotM 0).arc hz fun _ d => (mz d).mono r.angle_nonneg
  have ve : Arc (fun u => l.venue (rot (z u) (X u))) :=
    ((mat.matMulZ (ven.arc hx mx)).matMulZ mat.transposeZ).congr
      (fun _ _ => ((r.toric _).axial _).symm)
  have time (a : KV 4) (s : K) := (r.toric a).time s
  simp only [lit, time, face_time]
  by_cases n : Open.Noon l.port x
  swap
  · refine ve.congr fun u d => ?_
    rw [r.dark n ((mx d).mono hw) (mz d), zero_smul,add_zero]
  have gl := (r.gleam n.1).arc (hx.pair hz) fun _ d => ⟨(mx d).mono hw,mz d⟩
  refine ve.add (gl.smul (Arc.sub ?_ ve))
  let d := l.advance v
  let e := fun u => l.a * (V u - v) + t u
  have ax : Arc (fun u => shiftT d (X u)) :=
    hol_shiftT.arc (c := fun u => (d,X u)) ((Arc.const d).pair hx) (fun _ _ => trivial)
  have ae : Arc e := ((Arc.const _).mul (hv.sub (.const _))).add ht
  have yc := bay_time (r.usable n mem_disc_self) d
  refine ((r.hol _ yc).arc (ax.pair (hz.pair ae)) ?_).congr ?_
  swap
  · intro u _
    dsimp only
    rw [rot_shiftT, ← shiftT_add, ← shiftT_add]
    have h : e u / l.port.slow + d = l.advance (V u) + t u / l.port.slow := by
      unfold e d advance
      rw [mul_sub,add_div,sub_div]
      abel
    rw [h]
  · intro u h
    refine ⟨?_,(mz h).mono r.az,?_⟩
    · change High _ (shiftT _ _ - shiftT _ _)
      rw [shiftT_eq_add_smul,shiftT_eq_add_smul,add_sub_add_right_eq_sub]
      exact (mx h).mono (r.cost_le.trans hw)
    · change High _ (e u - 0)
      rw [sub_zero]
      have tmp : High (angle l.port) (t u) := sub_zero (t u) ▸ mt h
      have be := r.pace.mul_high (mv h)
      rw [zero_add] at be
      exact (be.add tmp).mono r.fees.2.2.2.2.2

variable [ArcTheory] [ElemTheory]

lemma sharp (ven : Hol l.venue (disc (space l.port) x)) (v : K) :
    Hol (fun p : KV 4 × (K × K × K) =>
      l.lit p.2.1 (shiftT (p.2.2.1 / l.port.slow) (rot p.2.2.2 p.1)))
      (disc (space l.port) x ×ˢ disc (angle l.port) (v,0,0)) := by
  intro f h m
  exact r.arc le_rfl ven v
    h.fst (fun _ d => (m d).1)
    h.snd.fst (fun _ d => (m d).2.fst)
    h.snd.snd.fst (fun _ d => (m d).2.snd.fst)
    h.snd.snd.snd (fun _ d => (m d).2.snd.snd)

lemma lit_base (q : K × KV 4) {w : ℝ} (hw : space l.port ≤ w)
    (ven : Hol l.venue (disc w q.2)) :
    Hol (Function.uncurry l.lit) (disc w q) := by
  intro f h m
  refine (r.arc hw ven q.1
    h.snd (fun _ d => (m d).snd)
    h.fst (fun _ d => (m d).fst.mono (r.angle_le.trans hw))
    (.const 0) (fun _ _ => mem_disc_self)
    (.const 0) (fun _ _ => mem_disc_self)).congr fun _ _ => ?_
  simp only [rot_zero,zero_div,shiftT_zero,Function.uncurry]

lemma hol_lit (q : K × KV 4) :
    Hol (Function.uncurry l.lit) (disc (wage l.port) q) :=
  r.lit_base q r.fees.2.2.2.2.1 (r.width _)

end Ready
end Lamp

/-! ## Through raw representatives -/

open Filter Topology
open scoped ContDiff

section
omit [Request] [Design] [Block] [Morn] [Shed] [Bell] [AlmanacTables]

open Real in
lemma glow {x : K} : DrawsAt K.smoothTransition Real.smoothTransition x := by
  refine ⟨Set.univ,.univ, fun _ _ _ h => h.smoothTransition, ?_⟩
  intro a _ y hy n
  have c : ContDiff ℝ n smoothTransition := by
    simpa using (Real.smoothTransition.contDiff (n := n))
  refine ⟨.of_forall c.contDiffAt,?_⟩
  by_cases h : n = 0
  · subst n; simpa using hy.smoothTransition.abs.moderate
  obtain ⟨C,k⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (c.continuous_iteratedFDeriv le_rfl).continuousOn
  have b (t : ℝ) : ‖iteratedFDeriv ℝ n smoothTransition t‖ ≤ C := by
    by_cases ht : t ∈ Set.Icc 0 1
    · exact k _ ht
    have : ∃ c, smoothTransition =ᶠ[𝓝 t] fun _ => c := by
      rcases lt_or_ge t 0 with h₁ | h₁
      · exact ⟨_, (eventually_le_nhds h₁).mono fun _ => smoothTransition.zero_of_nonpos⟩
      · exact ⟨_, (eventually_ge_nhds (lt_of_not_ge fun e => ht ⟨h₁,e⟩)).mono fun _ =>
          smoothTransition.one_of_one_le⟩
    obtain ⟨c,e⟩ := this
    rw [(e.iteratedFDeriv (𝕜 := ℝ) (n := n)).self_of_nhds, iteratedFDeriv_const_of_ne h,Pi.zero_apply,norm_zero]
    exact (norm_nonneg _).trans (k 0 (by simp))
  exact (Moderate.const C).of_bound (.of_le (.of_forall (norm_nonneg _)) (.of_forall (b _)))

lemma spatial {x : KV 4} : DrawsAt ksp sp x :=
  DrawsAt.pi (fun i => DrawsAt.id.apply i.succ)

lemma radial {x : KV 4} (hx : 0 < srad x) : DrawsAt srad Ax.srad x := by
  refine DrawsAt.sqrt (DrawsAt.sum ?_) (K.sqrt_pos.mp hx)
  exact fun _ _ => (spatial.apply _).mul (spatial.apply _)

abbrev direction (x : V 4) := (Ax.srad x)⁻¹ • sp x

lemma aim_draw {x : KV 4} (hx : 0 < srad x) : DrawsAt sdir direction x :=
  ((radial hx).inv hx.ne').smul spatial

lemma shutter {x : KV 4} (hx : 0 < srad x) :
    DrawsAt Ground.curtain (fun z => Ground.shutter (Ax.srad z)) x :=
  glow.comp ((((DrawsAt.const read_decimal).pow _).sub
    (((radial hx).sub (.const (.ofNat _))).pow _)).mul (.const (.ofNat _)))

end

abbrev rawFace (p : Port) : Hy (V 4 → ℝ) :=
  p.atWorld (Sun.screen (d ^ width) Morn.heightR)

abbrev rawLine (p : Port) : Hy (V 4 → ℝ) :=
  p.atWorld (fun y => Ax.srad y - (3 + Morn.heightR (direction y) + 16 * d ^ width))

namespace Open
variable [AxK.Theory] [ArcTheory] {p : Port} {x : KV 4}

omit [Request] [Design] [Block] [Morn] [Shed] [Bell] [AlmanacTables] in
lemma height_dom (hx : 0 < srad x) : NearZ (sdir x) heightDom := by
  have h (y : KV 3) (hy : y ∈ disc 0 (sdir x)) : Price 0 (y ⬝ᵥ y) := by
    have a : Price 0 y := sub_add_cancel y (sdir x) ▸ hy.price.add direction_price
    simpa using a.dotZ a
  have m := (Hol.id.dotZ Hol.id).mapsTo_disc h
  refine ⟨0,fun y hy => ?_⟩
  change High _ (_ - 1)
  rw [← direction_unit hx]
  exact m hy

lemma line_draw (o : Open p) (hx : 0 < srad x) :
    DrawsAt (line p) (rawLine p) x :=
  (radial hx).sub (((DrawsAt.const (.ofNat _)).add
    ((o.height_model.drawsAt o.height_tame (height_dom hx)).comp (aim_draw hx))).add
    (.const ((Reads.ofNat _).mul o.gap_read)))

lemma near_draw (o : Open p) (hx : 0 < srad x) :
    DrawsAt (face p) (rawFace p) x :=
  (shutter hx).mul (glow.comp
    ((o.line_draw hx).div (.const ((Reads.ofNat _).mul o.gap_read)) (by karith [o.gap_pos])))

lemma raw_dark (o : Open p) (hx : ¬ Noon p x) {z : Hy (V 4)} (hz : Reads x z) :
    Ev (rawFace p z = 0) := by
  by_cases n : Near x
  · have h : 0 < srad x := by karith [tall (spread n mem_disc_self)]
    have d := lt_of_not_ge fun k => hx ⟨n,k⟩
    apply Ev.mono (((o.line_draw h).reads hz).ev_lt Reads.zero
      (by karith [d,o.gap_pos]) |>.and (Reads.zero.ev_lt o.gap_read o.gap_pos))
    intro _ w
    exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg w.1.le (mul_nonneg (by norm_num) w.2.le)))
  · have h : (0.38:K) < |srad x - 3| := lt_of_not_ge (missed n mem_disc_self)
    exact (read_decimal.ev_lt (((model_srad trivial hz).sub (.ofNat _)).abs) h).mono fun b =>
      mul_eq_zero_of_left (Ground.shutter_outer (not_le_of_gt b)) _

end Open

namespace Lamp

def draft (l : Lamp) : Hy (V 4 → Mat 4 4) := fun [_] x =>
  l.source x + rawFace l.port x • (l.port.atWorld Shed.g x - l.source x)

namespace Ready
variable [AxK.Theory] [ArcTheory] {l : Lamp} (r : l.Ready)
include r

lemma drafts (x : KV 4) : DrawsAt (l.lit 0) l.draft x := by
  have eq : l.advance 0 = 0 := by simp [advance]
  by_cases n : Open.Noon l.port x
  · have m := r.model.drawsAt r.tame ⟨_,r.usable n⟩
    have f := r.near_draw (show 0 < srad x by karith [tall (spread n.1 mem_disc_self)])
    exact ((r.draws x).add (f.smul (m.sub (r.draws x)))).congr
      (.of_forall fun y => by rw [lit,eq,shiftT_zero])
  · refine ((r.draws x).congr ?_).congr_raw ?_
    · refine ⟨space l.port, fun y hy => ?_⟩
      have h := r.dark n hy mem_disc_self
      rw [rot_zero] at h
      change l.lit 0 y = _
      rw [lit,h,zero_smul,add_zero]
    · intro z hz
      exact (r.raw_dark n hz).mono fun h => by rw [draft,h,zero_smul,add_zero]

lemma models : Models (l.lit 0) l.draft := modelsOn_of_drawsAt (fun _ _ => r.drafts _)

lemma tame_draft : TameZ l.draft (Set.univ : Set (KV 4)) :=
  tameZ_of_drawsAt (fun _ _ => r.drafts _)

lemma uniform [ElemTheory] : UniformZ (wage l.port) (Function.uncurry l.lit) := by
  refine ⟨?_,r.hol_lit⟩
  refine ⟨fun z => l.draft (Ax.shiftT (rep l.a * z.1 / rep l.port.slow) z.2), ?_⟩
  intro q _ z hz
  rw [Function.uncurry,r.centered]
  apply r.models trivial
  exact model_shiftT trivial
    ((((Reads.rep _).mul hz.fst).div (.rep _) r.slow_pos.ne').pair hz.snd)

end Ready
end Lamp

/-! ## Scale and collar estimates

We also want explicit inequalities in late zooms where the scale
can have price zero.
-/

section Scale
omit [Morn] [Shed] [Bell] [AlmanacTables]

omit [Zoom] in
lemma half [UIdx] : d ≤ (0.5:ℝ) := by
  have c : 1 ≤ -Real.log d := by simpa only [pow_zero] using! Block.tiny.log (Nat.zero_le _)
  have e := Real.log_le_sub_one_of_pos (inv_pos.mpr d_pos)
  rw [Real.log_inv] at e
  karith [(c.trans e) * d_pos, inv_mul_cancel₀ d_pos.ne']

abbrev seed (p : Port) : Hy ℝ := p.atWorld d

structure Scale (p : Port) : Prop where
  nonneg : 0 ≤ p.dw
  read (q : ℝ) : Reads (p.pow q) (seed p ^ q)
  price (q : ℝ) : ExactPrice (p.dw*q) (p.pow q)

omit [Zoom] in
lemma seed_pos (p : Port) [UIdx] : 0 < seed p := (@Block.tiny _ _ _ p.world).pos
omit [Zoom] in
lemma seed_half (p : Port) [UIdx] : seed p ≤ 0.5 := @half _ _ _ p.world

namespace Scale
variable {p : Port} (b : Scale p)
include b

lemma pos (q) : 0 < p.pow q :=
  lt_of_le_of_ne ((b.read q).nonneg (.of_forall (Real.rpow_pos_of_pos (seed_pos p) _).le))
    (Ne.symm (b.price q).low.ne_zero)

lemma read_scale : Reads p.d (seed p) := by
  have h := (b.read 1).congr (.of_forall (Real.rpow_one _))
  change Reads (K.of _) _
  rw [h.of_eq]
  exact h

lemma power (n : ℕ) : p.d ^ n = p.pow n :=
  (b.read_scale.pow n).uniq ((b.read _).congr (.of_forall (Real.rpow_natCast _ n)))

lemma size : p.s = p.pow T.sVal := by
  unfold Port.s
  refine ((b.read _).congr (.of_forall ?_)).of_eq
  exact Real.rpow_sub (seed_pos _) _ _

omit b in
lemma mass : p.m = p.pow (s 800) := rfl

lemma add (q r) : p.pow q * p.pow r = p.pow (q+r) :=
  ((b.read q).mul (b.read r)).uniq ((b.read _).congr
    (.of_forall (Real.rpow_add (seed_pos p) _ _)))

lemma anti {q r} (h : q ≤ r) : p.pow r ≤ p.pow q :=
  (b.read _).le (b.read _) (.of_forall
    (Real.rpow_le_rpow_of_exponent_ge (seed_pos p) ((seed_half p).trans (by norm_num)) h))

lemma tiny {q} (h : 400 ≤ q) : p.pow q ≤ 1e-110 := by
  refine (b.anti h).trans ((b.read _).le read_decimal (.of_forall ?_))
  refine (Real.rpow_le_rpow (seed_pos p).le (seed_half p) (by norm_num)).trans ?_
  rw [show (400:ℝ)=↑(400:ℕ) by norm_num,Real.rpow_natCast]
  rw [show (400:ℕ)=20*20 by rfl,pow_mul]
  norm_num

lemma margin {q r} (h : q + 400 ≤ r) : p.pow r ≤ p.pow q * 0.001 :=
  (b.anti h).trans (by
    rw [← b.add]
    exact mul_le_mul_of_nonneg_left ((b.tiny le_rfl).trans (by karith)) (b.pos _).le)

lemma narrow : p.s ≤ 0.01 := b.size.trans_le ((b.tiny (by eprice [])).trans (by karith))

lemma vertical : p.pow (s 270) ≤ 0.01 := (b.tiny (by eprice [])).trans (by karith)

lemma gap : p.gap ≤ p.s * (p.pow (s 270) * 0.001) := by
  rw [b.size, ← mul_assoc,b.add]
  exact b.margin (by unfold width; eprice [])

lemma equatorial : p.pow (1.9 * s 800) ≤ p.m * K.sqrt p.m := by
  rw [mass]
  have e : (p.pow (s 800)).sqrt = p.pow ((s 800 : ℝ)/2) :=
    K.sqrt_eq (b.pos _).le (by rw [sq,b.add,add_halves])
  rw [e,b.add]
  exact b.anti (by eprice [])

lemma side {x : K} (hx : |x| ≤ p.d ^ s 270.8) :
    |x| ≤ p.pow (s 270) * 0.001 := by
  rw [b.power] at hx
  exact hx.trans (b.margin (by eprice []))

lemma latitude {x : K} (hx : |x| ≤ p.d ^ s 270.8) : |x| < K.pi/2 := by
  have pi : (1:K) ≤ K.pi := Reads.one.le (.real Real.pi) (.of_forall (Real.two_le_pi.trans' (by norm_num)))
  karith [b.side hx, b.vertical, pi]

lemma s_pos : 0 < p.s := b.size.symm ▸ b.pos _

def Top (p : Port) (r : K) :=
  3 + (0.24 - p.pow (s 270))*p.s ≤ r ∧ r ≤ 3.2

lemma top {q} (hq : q ∈ Relay.dawnCollar p.d p.s) : Top p (q 2) := by
  obtain ⟨l,u⟩ := abs_le.mp (b.side hq.1)
  have k := div_mul_cancel₀ (q 2 - 3) b.s_pos.ne'
  constructor
  · karith [k,l*b.s_pos,b.pos (s 270)*b.s_pos]
  · karith [k,u*b.s_pos,b.vertical*b.s_pos,b.narrow]

lemma high {r} (h : Top p r) : 3 ≤ r := by
  karith [h.1,b.vertical*b.s_pos,b.s_pos]

lemma open_polar {q} (hq : q ∈ Relay.dawnCollar p.d p.s) : q ∈ polarDom :=
  ⟨by karith [b.high (b.top hq)], b.latitude hq.2⟩

end Scale
end Scale

lemma Scale.opens {p} (b : Scale p) (s : p.Safe) : Open p :=
  ⟨s,b.nonneg,b.size.symm ▸ b.price _,b.s_pos,b.pos _,b.price _,b.pos _,b.read _,by
    have : 0 < p.m := by rw [Scale.mass]; exact b.pos _
    karith [this,s.slow_mem.1]⟩

namespace Lamp.Ready

variable [AxK.Theory] {l : Lamp} (r : l.Ready) (b : Scale l.port)
include r b

lemma full {x} (hx : Scale.Top l.port (srad x)) : face l.port x = 1 := by
  have h := b.high hx
  refine Sun.screenK.one r.gap_pos ?_ (abs_le.mpr ⟨by karith [h], by karith [hx.2]⟩)
  karith [hx.1,b.gap,r.gap_pos,
    (r.height_size _ (direction_unit (by karith [h] : 0 < srad x))).2]

lemma daily {x} (hx : Scale.Top l.port (srad x)) (v : K) :
    l.lit v x = l.port.shed (shiftT (l.advance v) x) := by
  rw [lit,r.full b hx,one_smul,add_sub_cancel]

lemma bay {x} (hx : Scale.Top l.port (srad x)) : x ∈ l.port.bay :=
  (r.live (by rw [r.full b hx]; exact one_ne_zero)).2

lemma at_equator {q} (hq : q ∈ Relay.dawnCollar l.port.d l.port.s)
    (hz : q 3 = 0) (v : K) (i) (hi : i ≠ 2) :
    |chart polar (l.lit v) q 2 i| ≤ l.port.m * K.sqrt l.port.m := by
  have h := b.open_polar hq
  have n := b.top hq
  have e : Scale.Top l.port (srad (polar q)) := by rw [srad_polar h]; exact n
  let d := l.advance v
  rw [chart,r.daily b e, jac_polar, ← polar_shiftT]
  have a := r.equator (shiftT d q) h hz (by change q 2 ≤ _;karith [n.2])
    (by rw [polar_shiftT]; exact bay_time (r.bay b e) _) i hi
  rw [chart,jac_polar] at a
  exact a.trans b.equatorial

lemma collar [GenericAPI.SizeTheory] : Relay.DawnTop l.port.dw l.port.d l.port.m l.port.s l.lit where
  equator := fun _ => r.at_equator b
  variation d q hq v v' t z := by
    have n := b.top hq
    have h : Scale.Top l.port (srad (polar q)) := by rw [srad_polar (b.open_polar hq)]; exact n
    rw [r.daily b h, r.daily b (by rw [srad_shiftT,srad_rot]; exact h)]
    have a := r.variation _ (bay_time (r.bay b h) (l.advance v))
      (by rw [srad_shiftT]; karith [h.2]) (l.advance v'+t-l.advance v) z
    rw [rot_shiftT, ← shiftT_add, sub_add_cancel, shiftT_add] at a
    apply Cart.price_size.mp
    refine ((b.price _).price.of_le (Cart.size_nonneg _) a).mono ?_
    rw [d]; eprice []

end Lamp.Ready

/-! ### Using a main View -/

section
variable {l : Lamp} {mag : T.Magnitude} {mz : K} {C : ℝ}
variable (vw : T.Bridge.View mag l.port.dw C .main mz l.venue l.source)
include vw

lemma prepare (b : Scale l.port) (sf : l.port.Safe) (pace : Price 0 l.a) :
    l.Ready where
  toOpen := b.opens sf
  pace := pace
  toric := vw.firm.toric rfl
  width x := (vw.firm.width.hol x).mono fun _ hx => hx.mono
    (mul_le_mul_of_nonneg_left (by change (s 579.75:ℝ) ≤ _; eprice []) b.nonneg)
  symmetric := vw.firm.symm
  draws _ := vw.firm.models.drawsAt vw.firm.tame .univ

lemma crisp (r : l.Ready) (ms : mag.s = l.port.s)
    (x) (hx : (0.01:K) ≤ (srad x-3)/l.port.s) :
    Hol l.venue (disc (space l.port) x) := by
  have hq : 0 ≤ spin l.port := mul_nonneg r.dw (by eprice [])
  refine (vw.range.crisp (spin l.port) hq le_rfl ?_).mono fun _ h => h.mono r.spin_space
  rw [T.Magnitude.rad, ms, show K.real ridgeR = (0.005:K) from
    (Reads.real _).uniq (read_decimal.congr (.of_forall (by unfold ridgeR; norm_num)))]
  rw [le_div_iff₀ r.size_pos] at hx
  let k := |srad x - (3 + l.port.s*0.005)| + |x 3|
  have b : l.port.s*0.005 ≤ k := by
    unfold k; karith [hx,le_abs_self (srad x - (3 + l.port.s*0.005)),abs_nonneg (x 3)]
  have p : 0 < l.port.s*0.005 := by karith [r.size_pos]
  change Low (spin l.port) k
  zprice +sign [r.size_price,b,p]

end

/-! ## Through late zooms

Explicit drift is propagated by a world test, not just price; model
through derivatives. Periodicity lets us prove the test by checking
in the first zoom.
-/

def Plaid (f : V 4 → Mat 4 4) (b : ℝ) : Prop :=
  ∀ (n : Fin 7) (i j : Fin 4) (v : Fin n.val → V 4), (∀ k r, |v k r| ≤ 1) →
    ∀ x, |iteratedFDeriv ℝ n.val f x v i j| ≤ b

namespace Lamp

def patch (l : Lamp) : Hy (V 4 → Mat 4 4) :=
  l.draft - l.source

omit [Bell] [AlmanacTables] in
lemma patch_apply [UIdx] (l : Lamp) (x) : l.patch x =
    rawFace l.port x • (l.port.atWorld Shed.g x - l.source x) := add_sub_cancel_left ..

namespace Ready
variable [AxK.Theory] [ArcTheory] [TransferTheory] {l : Lamp} (r : l.Ready)
include r

lemma draws_patch {n : ℕ} {x : KV 4} {v : Fin n → KV 4}
    {y : Hy (V 4)} {w : Hy (Fin n → V 4)} (hx : Reads x y) (hv : Reads v w) :
    Reads (iterZ n (l.lit 0 - l.venue) x v) (iteratedFDeriv ℝ n l.patch y w) := by
  have s (a : KV 4) := (r.drafts a).sub (r.draws a)
  exact (modelsOn_of_drawsAt (fun a _ => s a)).reads_iterZ
    (tameZ_of_drawsAt (fun a _ => s a)) .univ hx hv

lemma late (b : Scale l.port) (hz : l.a = 0)
    (test : Ev (Plaid l.patch (seed l.port ^ s 798))) :
    Drift l.venue l.lit (l.port.d ^ s 798) := by
  intro n hn x v _ hv i j
  have h : (fun z : K × KV 4 => l.lit z.1 z.2 - l.venue z.2)
      = fun z => (l.lit 0 - l.venue) (LinearMap.snd K K (KV 4) z) := by
    ext z
    simp only [Pi.sub_apply, LinearMap.coe_snd, lit,advance,hz,zero_mul]
  rw [h,iterZ_linear]
  let w : Hy (Fin n → V 4) := fun [_] k t => min 1 (max (-1) (rep ((v k).2 t)))
  have m : Reads (fun k => (v k).2) w := by
    intro k t
    obtain ⟨a,c⟩ := abs_le.mp (hv k t)
    simpa only [max_eq_right a,min_eq_right c] using
      Reads.oneK.min (Reads.oneK.neg.max (Reads.rep ((v k).2 t)))
  apply (((r.draws_patch (Reads.rep x.2) m).entry i j).abs).le (b.read_scale.pow _)
  exact test.mono fun e => e ⟨n,Nat.lt_succ_of_le hn⟩ i j w (fun _ _ =>
    abs_le.mpr ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩) _

end Ready
end Lamp

structure Budgeted (l : Lamp) : Prop extends l.Ready where
  scale : Scale l.port
  full : l.port.dw = 1
  budgeted : ∀ v x, Price (s 799) (l.lit v x - l.venue x)

namespace Budgeted
variable [AxK.Theory] [ArcTheory] [ElemTheory] {l : Lamp} (r : Budgeted l)
include r

lemma tight (n : ℕ) (hn : n ≤ 6) (x : K × KV 4)
    (v : Fin n → K × KV 4) (hv : Price 0 v) (i j : Fin 4) :
    |iterZ n (fun z => l.lit z.1 z.2 - l.venue z.2) x v i j| < l.port.d ^ s 798 := by
  have h := (r.hol_lit x).sub
    ((r.width x.2).comp Hol.id.snd (fun _ h => h.snd))
  have p := (h.price_iterZ_disc' (fun _ _ => r.budgeted _ _) mem_disc_self n hv).entry i j
  rw [r.scale.power, ← abs_of_pos (r.scale.pos _)]
  apply (p.high ?_).abs_lt (r.scale.price _).low
  unfold wage
  rw [r.full,one_mul,one_mul]
  have a : (n:ℝ) ≤ 6 := by exact_mod_cast hn
  refine lt_of_lt_of_le (b := (s 799 : ℝ) + 6 * (0 - s 650)) (by eprice []) ?_
  karith [a * (show 0 ≤ (s 650 : ℝ) by positivity)]

lemma drift : Drift l.venue l.lit (l.port.d ^ s 798) := by
  intro n hn x v h h' i j
  apply (r.tight n hn x v ?_ i j).le
  intro k
  exact (Price.one.of_abs_le (by simpa using h k)).pair
    (fun t => Price.one.of_abs_le (by simpa using h' k t))

lemma check_local [TransferTheory] (n : Fin 7) (i j : Fin 4)
    {x : Hy (V 4)} (hx : Moderate ‖x‖)
    {v : Hy (Fin n.val → V 4)} (hv : Ev (∀ k t, |v k t| ≤ 1)) :
    Ev (|iteratedFDeriv ℝ n.val l.patch x v i j| ≤ seed l.port ^ s 798) := by
  have m : Moderate ‖v‖ := (Moderate.const 1).of_bound
    (.of_le (.of_forall (norm_nonneg _)) (hv.mono fun h =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k =>
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr (h k)))
  let X := ofZ (KV 4) x
  let V := ofZ (Fin n.val → KV 4) v
  have vr : Reads V v := m.reads_ofZ
  have w : Price 0 V := fun k t =>
    Price.one.of_abs_le (((vr.apply k).apply t).abs.le Reads.oneK.abs (hv.mono fun h => by simpa using h k t))
  have h := r.tight n.val (by omega) (LinearMap.inr K K (KV 4) X)
    (fun k => LinearMap.inr K K (KV 4) (V k)) (fun k => Price.zero.pair (w k)) i j
  rw [← iterZ_linear] at h
  exact ((((r.draws_patch hx.reads_ofZ vr).entry i j).abs).ev_lt
    (r.scale.read_scale.pow _) h).mono fun e => e.le

end Budgeted

section
omit [Morn] [Bell] [AlmanacTables] [Shed] [Request] [Design] [Block] [Zoom]

structure Cycles (f : V 4 → Mat 4 4) (T : ℝ) : Prop where
  pos : 0 < T
  time : ∀ x, f (Ax.shiftT T x) = f x
  out : ∀ x, 5 < Ax.srad x → f x = 0

namespace Cycles
variable {f : V 4 → Mat 4 4} {T : ℝ} (h : Cycles f T)
include h

lemma int (x : V 4) (n : ℤ) : f (Ax.shiftT (n • T) x) = f x := by
  have p : Function.Periodic (fun t => f (Ax.shiftT t x)) T := by
    intro t
    dsimp only
    rw [add_comm t T,Ax.shiftT_add,h.time]
  simpa [Ax.shiftT_zero] using p.zsmul n 0

lemma reduce (x : V 4) (k : ℕ) :
    iteratedFDeriv ℝ k f x = 0 ∨
    ∃ y, ‖y‖ ≤ T + 5 ∧ iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k f y := by
  rcases lt_or_ge 5 (Ax.srad x) with hx|hx
  · have e : f =ᶠ[𝓝 x] 0 := ((Ax.continuous_srad.continuousAt.eventually (lt_mem_nhds hx))).mono
      fun y hy => h.out y hy
    left
    rw [(e.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_zero]
    rfl
  obtain ⟨z,t,_⟩ := existsUnique_add_zsmul_mem_Ico h.pos (x 0) 0
  let y := Ax.shiftT (z • T) x
  right
  refine ⟨y,?_,?_⟩
  · let p := Ax.shiftT (-(x 0)) x
    have b : ‖p‖ ≤ 5 := deck_norm (by unfold p; rwa [Ax.srad_shiftT]) (add_neg_cancel _)
    rw [pi_norm_le_iff_of_nonneg (by karith [h.pos])]
    intro i
    cases i using Fin.cases with
    | zero =>
      change y 0 ∈ Set.Ico _ _ at t
      rw [Real.norm_eq_abs,abs_of_nonneg t.1]
      karith [t.2]
    | succ i =>
      have a := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 5)).mp b i.succ
      have s : y i.succ = p i.succ := by fin_cases i <;> rfl
      rw [s]; karith [a,h.pos]
  · have e := funext (fun v => h.int v z)
    simp only [Ax.shiftT_eq_add_smul] at e
    unfold y
    rw [Ax.shiftT_eq_add_smul,← iteratedFDeriv_comp_add_right,e]

lemma check_i {b} (hb : 0 ≤ b) (k : ℕ) (v : Fin k → V 4) (i j)
    (ok : ∀ x, ‖x‖ ≤ T+5 → |iteratedFDeriv ℝ k f x v i j| ≤ b)
    (x) : |iteratedFDeriv ℝ k f x v i j| ≤ b := by
  rcases h.reduce x k with z|⟨y,hy,e⟩
  · simpa [z] using hb
  · rw [e]; exact ok y hy

end Cycles
end

lemma Budgeted.plaid [AxK.Theory] [ArcTheory] [ElemTheory] [TransferTheory]
    {l : Lamp} (r : Budgeted l) (T : Hy ℝ) (hT : Moderate T)
    (cy : Ev (Cycles l.patch T)) :
    Ev (Plaid l.patch (seed l.port ^ s 798)) := by
  refine eventually_all.mpr fun n => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  have ok : Ev (∀ x, ‖x‖ ≤ T+5 →
      |iteratedFDeriv ℝ n.val l.patch x v i j| ≤ seed l.port ^ s 798) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      r.check_local n i j
        ((hT.add (.const 5)).of_bound (.of_le (.of_forall (norm_nonneg _)) hx)) hv
  exact (cy.and ok).mono fun ⟨a,b⟩ =>
    a.check_i (pow_nonneg (seed_pos _).le _) n.val v i j b

section
variable [UIdx]
omit [Zoom]

def bar (f : V 4 → Mat 4 4) :=
  fun x => f x + rawFace standard x • (Shed.g x - f x)

omit [Bell] [AlmanacTables] in
lemma bar_sub (f) (x) : (bar f - f) x = rawFace standard x • (Shed.g x - f x) :=
  add_sub_cancel_left ..

section
omit [Bell] [AlmanacTables] [Shed]

lemma bar_shell {x} (hx : rawFace standard x ≠ 0) : x ∈ rawShell 0.38 :=
  of_not_not (fun h => hx (mul_eq_zero_of_left (Ground.shutter_outer h) _))

lemma bar_bay {x} (hx : rawFace standard x ≠ 0) : x ∈ Shed.bay := by
  obtain ⟨l,u⟩ := abs_le.mp (show |Ax.srad x - 3| ≤ 0.38 from bar_shell hx)
  have g : 0 ≤ d ^ width := (Real.rpow_pos_of_pos d_pos _).le
  refine ⟨by karith [l],?_,by karith [u]⟩
  by_contra! hn
  apply hx
  change Sun.screen (d ^ width) Morn.heightR _ = _
  unfold Sun.screen
  refine mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg (by norm_num) g)))
  karith [hn,g]

lemma bar_time (x) (t) : rawFace standard (Ax.shiftT t x) = rawFace standard x := by
  change Sun.screen (d ^ width) Morn.heightR _ = Sun.screen (d ^ width) Morn.heightR _
  simp only [Sun.screen,Ax.srad_shiftT,Ax.sp_shiftT]

end

lemma cycles (hp : 0 < period) (raw : Shed.RawOK) {f} (tor : ∀ x, Ax.ToricAt f x) :
    Cycles (bar f - f) period where
  pos := hp
  time x := by
    rw [bar_sub,bar_sub,(tor _).time,bar_time]
    by_cases hx : rawFace standard x = 0
    · rw [hx,zero_smul,zero_smul]
    rw [raw.periodic _ (bar_bay hx)]
  out x h := by
    have z : rawFace standard x = 0 := by
      by_contra e
      karith [h,(abs_le.mp (show |Ax.srad x - 3| ≤ 0.38 from bar_shell e)).2]
    rw [bar_sub,z,zero_smul]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sunlight
