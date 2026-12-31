module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorHarps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Actual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Glow.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Foot transport through a stage

An explicit flow of the orbit vector. It stays regular, with
finite-order price-0 calibration (`Tune`) on all bounded-price durations,
retains our working window, and respects the deck motions.

# Values solved by the speaker moment

The moment condition says an integral along foot trajectories,
from `-P/2` to `P/2` relative to any speaker, vanishes.
Then trajectory integration from that left endpoint gives a
primitive, periodizing perfectly. There is no need to compare
trajectories over a full return, or solve any small divisor problem.

# Completing a moment-solved jet

After clearing the value jet by path integration, clear the normal
pair by a Green operator along bounded-price durations. Use
normalized normal components `(∂r, I ∂pr)`, so the system is
close to a fixed hyperbolic matrix. Each component transforms
with weight one under scaling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith RealArith

open ZoomCalc Set
open scoped FastAdd

variable [Zoom]

section
open TS

section

variable {A : Type} [AddCommGroup A] [Prices A] [Arcs A] [Module K A] [Cart A]
variable {B B₀ : Type} [AddCommGroup B] [Prices B] [Arcs B] [Module K B] [Cart B]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
variable [ArcTheory] [IntegrationTheory] [GenericTheory]
variable {ι R : Type} [Reps ι R] {μ : MeasureZ ι} [μ.Finite]
variable {n : ℕ} {r : ℝ}

theorem Quiet.integral (m : Price 0 μ.mass) {f : A → ι → B} {x : A}
    (h : ∀ i ∈ μ.set, Hol (fun y => f y i) (disc r x))
    (l : ∀ y ∈ disc r x, IntegrableZ (f y) μ)
    (k : ∀ i ∈ μ.set, Quiet n (fun y => f y i) x) :
    Quiet n (fun y => integralZ μ (f y)) x := by
  induction n generalizing f with
  | zero => exact zero ⟨_,hol_integralZ h l⟩
  | succ n ih =>
    have near {_y : A} (g : _y ∈ disc r x) : NearZ _y (disc r x) :=
      ⟨r,(disc_eq g).subset⟩
    refine step ⟨_,hol_integralZ h l⟩ (fun v hv => ?_) (fun v hv => ?_)
    · rw [(hasDifZ_integralZ_hol h l (near mem_disc_self) v).difZ]
      exact (price_integralZ_finite m
        (integrableZ_difZ_hol h l (near mem_disc_self) v).lifts
        (fun i hi => (k i hi).price_diff hv)).mono (zero_add _).ge
    refine (ih (fun i hi => (h i hi).hol_difZ_const (.disc ..) v)
      (fun _ hy => integrableZ_difZ_hol h l (near hy) v)
      (fun i hi => (k i hi).diff hv)).congr ?_
    filter_upwards [disc_mem_nhdsZ r] with y hy using
      (hasDifZ_integralZ_hol h l (near hy) v).difZ.symm

variable {S : Set A} {A₀ : Type} [Reps A A₀]

theorem Melody.integral (m : Price 0 μ.mass) (c : (Mesh.disc r S).Cozy)
    {f : A → ι → B} (h : ∀ i ∈ μ.set, Melody S r n (fun x => f x i))
    (l : LiftsOn (Function.uncurry f) (S ×ˢ μ.set)) :
    Melody S r n (fun x => integralZ μ (f x)) :=
  let k := (Fringe.integral_of_sections m l (fun i hi => (h i hi).fringe)).mono (zero_add _).ge
  ⟨Tune.of_disc c le_rfl k.lift (fun _ => k.hol c)
    (fun _ hx => Quiet.integral m (fun i hi => (h i hi).hol c hx)
      (fun y hy => (l.comp ((LiftsOn.const y).pair .id)
        (fun _ hi => ⟨c.sub hx hy,hi⟩)).integrableZ)
      (fun i hi => (h i hi).quiet hx)),k.price⟩

end

def hours : Set K := {t | Price 0 t}

theorem unit_hours : unitZ.set ⊆ hours := by
  rw [unitZ_set_k]
  exact fun _ ht => Price.one.of_abs_le (by rw [abs_one,abs_of_nonneg ht.1]; exact ht.2)

theorem box_k (a b t : K) : Cart.boxMap a b t = a + (b-a)*t :=
  rfl

theorem near_hours {r : ℝ} (hr : 0 ≤ r) {x} (hx : x ∈ hours) : disc r x ⊆ hours :=
  fun y hy => (sub_add_cancel y x) ▸
    (Price.add ((mem_disc.mp hy).price.mono hr) hx)

omit [Zoom] in
theorem cozy_product {A B : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    [AddCommGroup B] [Prices B] [PriceGroup B] {S : Set A} {T : Set B} {r : ℝ}
    (h : (Mesh.disc r S).Cozy) (g : (Mesh.disc r T).Cozy) :
    (Mesh.disc r (S ×ˢ T)).Cozy :=
  Mesh.cozy_disc fun _ hx _ hy =>
    ⟨h.sub hx.1 (mem_disc.mp hy).fst, g.sub hx.2 (mem_disc.mp hy).snd⟩

namespace Harps

variable (a : Harps)

section

def keys : Set (K × K) := univ ×ˢ hours

def speed (x : K × K) : K × K :=
  (a.b.roundRate x,a.b.yawRate x)

/-- Rotations in elapsed time t, from anchor (time, inclination). -/
def pace (t : K) (x : K × K) := ∫ᶻ u in 0..t, a.speed (x.1+u,x.2)

variable [ArcTheory] {r : ℝ}

theorem speed_ok (hr : σG/1000 ≤ r) : Melody keys r 998 a.speed :=
  let f := a.good.melody_freq hr
  let yaw : Melody keys r 998 a.b.yawRate :=
    (f.diff Mesh.cozy_disc_univ ⟨.zero,.one⟩).neg.mono (subset_univ _)
  let c := Tune.id (n := 998) (r := r) (S := keys) |>.snd.melody fun _ hx => hx.2
  (((f.down (by decide)).mono (subset_univ _)).add (c.mul yaw)).pair yaw

omit [ArcTheory] in
theorem pace_cozy (hr : 0 ≤ r) : (Mesh.disc r (hours ×ˢ keys)).Cozy :=
  let c := Mesh.cozy_disc fun _ => near_hours hr
  cozy_product c (cozy_product Mesh.cozy_disc_univ c)

variable {x : K × K}

theorem sped (hx : x ∈ keys) {S} :
    LiftsOn (fun t => a.speed (x.1+t,x.2)) S :=
  (a.speed_ok a.base).lift.comp (((LiftsOn.const _).add .id).pair (.const _))
    (fun _ _ => ⟨trivial,hx.2⟩)

variable [IntegrationTheory]

theorem pace_add (hx : x ∈ keys) (t u : K) :
    a.pace (t+u) x = a.pace t x + a.pace u (x.1+t,x.2) := by
  have g := boxZ_translate (a:=0) (b:=u) (t:=t) (a.sped hx)
  rw [zero_add,add_comm u] at g
  rw [pace,← boxZ_add_k (b:=t) (a.sped hx),← g]
  unfold pace
  simp only [← add_assoc]
  simp only [add_right_comm x.1 _ t]

theorem pace_zero (hx : x ∈ keys) : a.pace 0 x = 0 := by
  have g := a.pace_add hx 0 0
  rw [add_zero,add_zero,Prod.mk.eta] at g
  exact (add_left_cancel (g.symm.trans (add_zero _).symm))

theorem pace_time (hx : x ∈ keys) (t) :
    HasDifZ (fun u => a.pace u x) t 1 (a.speed (x.1+t,x.2)) :=
  hasDifZ_primitive (a.sped hx) (subset_univ _) ⟨0,subset_univ _⟩

theorem pace_ok [GenericTheory] (hr : σG/1000 ≤ r) :
    Melody (hours ×ˢ keys) r 998 (Function.uncurry a.pace) := by
  have c := pace_cozy (show 0 ≤ r by rarith [hr])
  have s := a.speed_ok hr
  have g := Tune.id (r:=r) (n:=998) (S:=hours ×ˢ keys)
  have f := g.fst.melody fun _ hx => hx.1
  refine (f.smul (.integral (μ:=unitZ) (by rw [unitZ_mass]; exact .one) c
    (fun t ht => s.comp ((g.snd.fst.add (f.mul (.const (unit_hours ht))).toTune).pair g.snd.snd)
      (fun _ hx => ⟨trivial,hx.2.2⟩)) ?_)).congr c ?_
  · exact s.lift.comp
      ((LiftsOn.id.fst.snd.fst.add (LiftsOn.id.fst.fst.mul LiftsOn.id.snd)).pair
        LiftsOn.id.fst.snd.snd)
      (fun _ hx => ⟨trivial,hx.1.2.2⟩)
  rintro ⟨t,x⟩ hx
  rw [Function.uncurry,pace,boxZ_eq_unitZ (a.sped hx.2)]
  simp only [Cart.content_k,sub_zero,box_k,zero_add]

end

/-- Foot trajectory (normal parameters just carried). -/
def flow (t : K) (z : TS K) : TS K :=
  let x := a.pace t (z.1,z.c)
  (z.1+t, (z.rotor x.1 x.2).2)

variable {z : TS K} {r : ℝ}

theorem flow_add_time (t z) : (a.flow t z).1 = z.1+t := rfl

theorem flow_rr (t z) : (a.flow t z).2.1 1 = z.2.1 1 := rfl

theorem flow_pr (t z) : (a.flow t z).2.2 1 = z.2.2 1 := rfl

theorem flow_west (t z) : (a.flow t z).2.2 0 = z.2.2 0 := rfl

theorem flow_foot (t z) : (a.flow t z).foot = a.flow t z.foot := rfl

theorem flow_c (hz : z.Crown) (t) : (a.flow t z).c = z.c :=
  hz.c_rotor _ _

theorem flow_I (hz : z.Crown) (t) : (a.flow t z).I = z.I :=
  hz.I_rotor _ _

theorem flow_crown (hz : z.Crown) (t) : (a.flow t z).Crown :=
  let g := a.pace t (z.1,z.c)
  let k := hz.crown_rotor g.1 g.2
  ⟨k.lat,k.west,k.unit,k.c_low⟩

theorem aim (hz : z.Crown) (t) :
    let x := a.pace t (z.1,z.c)
    (a.flow t z).Aimed (z.L-x.1+x.2) (rx z.u z.v x.1) (ry z.u z.v x.1) :=
  let g := a.pace t (z.1,z.c)
  let k := hz.aim_rotor g.1 g.2
  ⟨a.flow_crown hz t,k.L,k.u,k.v⟩

theorem stay (hz : a.Deep z) (t) : a.Deep (a.flow t z) :=
  let g := a.pace t (z.1,z.c)
  let k := hz.rotor g.1 g.2
  ⟨a.flow_crown hz.crown t,k.lo,k.hi,k.c,k.r,k.p⟩

theorem key (hz : z.Crown) : (z.1,z.c) ∈ keys := ⟨trivial,hz.c_exact.price⟩

section
variable [ArcTheory] [IntegrationTheory]

theorem flow_zero (hz : z.Crown) : a.flow 0 z = z := by
  simp only [flow,add_zero,a.pace_zero (key hz),Prod.fst_zero,Prod.snd_zero,hz.rotor_zero]

theorem flow_add (hz : z.Crown) (t u) :
    a.flow (t+u) z = a.flow u (a.flow t z) := by
  refine Prod.ext (add_assoc ..).symm ?_
  rw [flow,flow, a.flow_add_time, a.flow_c hz,a.pace_add (key hz)]
  simp only [Prod.fst_add,Prod.snd_add,← hz.rotor_add]
  rfl

theorem vector [ElemTheory] (hz : z.Crown) :
    HasDifZ (fun t => a.flow t z) 0 1 (a.b.orbit z) := by
  have g := (a.pace_time (key hz) 0).comp (hz.holAt_rotor _)
  rw [hz.difZ_rotor,a.pace_zero (key hz),Prod.fst_zero,Prod.snd_zero,hz.rotor_zero,
    add_zero] at g
  refine (((HasDifZ.const z.1).add .id).pair g.snd).congr_value ?_
  rw [Booth.orbit,add_assoc]
  refine Prod.ext ?_ (zero_add _).symm
  change 0 + (1:K) = 1 + (_ * 0 + _ * 0)
  rw [mul_zero,mul_zero,zero_add,zero_add,add_zero]

end

section
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

def path := hours ×ˢ {z : TS K | z.Crown}

theorem flow_ok (hr : σG/1000 ≤ r) : Tune path r 998 (Function.uncurry a.flow) :=
  let n : 0 ≤ r := by rarith [hr]
  let c : Melody {z | Crown z} r 998 TS.c := .of_zero fringe_c cozy_daylight n
  let g := Tune.id (n:=998) (S:=path) (r:=r)
  let p := (a.pace_ok hr).comp
    (g.fst.pair (g.snd.fst.pair (c.toTune.comp g.snd fun _ hx => hx.2)))
    (fun _ hx => ⟨hx.1,key hx.2⟩)
  let V := (univ : Set (K × K)) ×ˢ {z | Crown z}
  let j := Light.id (S:=V) (r:=0)
  let q := (j.snd.rotor (j.snd.sky le_rfl (fun _ hx => hx.2)) j.fst.fst j.fst.snd).tune
    (n:=998) (cozy_product Mesh.cozy_disc_univ cozy_daylight) n
  (g.snd.fst.add g.fst).pair
    (q.comp (p.toTune.pair g.snd) (fun _ hx => ⟨trivial,hx.2⟩)).snd

end

/-! ## Deck invariance -/

abbrev sheet := Ward.deck a.b.toTicks

abbrev P := a.b.period/a.b.m

theorem large : 1000 ≤ a.P := by
  have g : a.b.toTicks.Good := a.good.ticks
  rw [P,le_div_iff₀ g.m_pos,g.period_eq]
  have n : 0 < K.pi := by karith [pi_bounds.1]
  have i : 6 ≤ a.b.beats * K.pi := by karith [g.beats_ge*n,pi_bounds.1]
  have k : 0 < a.b.lam := by karith [g.lam_mem.1]
  karith [i*k,g.lam_mem.1,g.m_le]

theorem period : Price 0 a.P := by
  rw [P,div_eq_mul_inv]
  exact ((show Price 0 a.b.period from a.good.frugal.data 2).mul a.good.frugal.m).mono (zero_add _).ge

theorem guard : Guard a.sheet a.b := by
  intro t φ h
  have k : Slides a.b.optPer (TS.of t φ 0 0 0 0 0) := by
    rw [of_slide]
    exact ⟨h.1,.vec3 h.2 .zero .zero,.zero⟩
  exact ⟨a.good.ready.face.tile k,a.good.ready.loft.tile k,a.good.ready.freq.tile ⟨h.1,.zero⟩⟩

variable {m : Motion} (u : a.sheet.Uses m)
include u

theorem clock (z) : (m.act z).1 = z.1 + m.t := by rw [m.t_act,u.e,one_mul]

theorem tickle : Slides a.P m.t ∧ Slides (2*K.pi) m.φ := by
  cases u with
  | shift k => exact k
  | scale => exact ⟨.zero,.zero⟩

theorem pace_act (z t) :
    a.pace t ((m.act z).1,(m.act z).c) = a.pace t (z.1,z.c) := by
  have g (x : TS K) : a.speed ((m.act x).1,(m.act x).c) = a.speed (x.1,x.c) := by
    simp only [speed,Booth.roundRate,a.guard.act_freq u,a.guard.act_spin u]
    rw [m.c_act]
  rw [pace,pace]
  congr 1
  funext v
  simp only [a.clock u,m.c_act,add_right_comm _ m.t] at g ⊢
  exact g (z.1+v,z.2)

theorem flow_act (z t) : a.flow t (m.act z) = m.act (a.flow t z) := by
  refine Prod.ext ?_ ?_
  · rw [flow_add_time,a.clock u,a.clock u,flow_add_time,add_right_comm]
  · have g := m.act_rotor z (a.pace t (z.1,z.c)).1 (a.pace t (z.1,z.c)).2
    rw [u.e,one_mul,one_mul] at g
    rw [flow,a.pace_act u,← g]
    rfl

theorem sx (i) : m.sx i = 1 := by
  unfold Motion.sx
  rw [u.e,u.d]
  fin_cases i <;> rfl

theorem pos (z) : (m.act z).2.1 = z.2.1 + vec3 m.φ 0 0 :=
  funext fun i => by simp only [Motion.act,Pi.add_apply,a.sx u,one_mul]

variable [ArcTheory]

theorem link (hz : a.Flat z) (k : a.Flat (m.act z)) :
    m.Link (m.l*m.e) a.b.A a.b.A z := by
  rw [u.e,mul_one]
  have f := a.good.melody_a a.base
  exact ⟨(f.quiet (a.well hz)).hol,(f.quiet (a.well k)).hol,.of_forall (a.guard.act_a u)⟩

theorem back_act [IntegrationTheory] [GenericTheory]
    (hz : a.Deep z) (k : a.Deep (m.act z)) :
    a.back (m.act z) = m.act (a.back z) := by
  have g : m.act (a.back z) = move (m.act z) (a.delta z) := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change _ = (m.act z).2.1 + _
    rw [a.pos u,a.pos u,add_right_comm z.2.1]; rfl
  have e : a.Flat (m.act (a.back z)) := g.symm ▸ a.move_flat k (a.solved hz).1
  have p : a.ξ (m.act (a.back z)) = m.act z := by
    rw [show a.ξ _ = m.act (a.ξ (a.back z)) from (a.link u (a.back_flat hz) e).cast,a.right hz]
  exact (congrArg a.back p.symm).trans (a.left e (p.symm ▸ k))

omit u

/-! ## Some regularity tools in the target window -/

abbrev deepSet : Set (TS K) := {z | a.Deep z}

variable [ElemTheory]

theorem cozy : (Mesh.disc a.ρ a.deepSet).Cozy :=
  a.look₇.cozy

theorem I : Fringe a.deep 0 TS.I :=
  ((Melody.I (n:=0) a.live.le).mono (fun _ hz => a.well (a.deep_flat hz))).fringe

theorem c : Fringe a.deep 0 TS.c :=
  ((Melody.c (n:=0) a.live.le).mono (fun _ hz => a.well (a.deep_flat hz))).fringe

theorem invI : Fringe a.deep 0 (fun z => z.I⁻¹) :=
  (a.I.inv (fun _ hz => Booth.Thick.crown hz |>.I_exact.low)).mono (neg_zero).ge

theorem target : Melody a.deepSet a.ρ 998 a.b.H :=
  (a.good.melody_target a.base).mono (fun _ hz => a.well (a.deep_flat hz))

omit [ArcTheory] [ElemTheory] in
theorem footMap : Pad.Map a.deep a.deep TS.foot :=
  Light.id.foot.map (fun _ hz => Booth.Thick.foot hz)

variable [IntegrationTheory] [GenericTheory]

theorem mapFlow {A A₀ : Type} [Reps A A₀] {M : Pad A}
    {t : A → K} (g : Star M a.ρ t)
    {x : A → TS K} (h : M.Map a.deep x) :
    M.Map a.deep (fun y => a.flow (t y) (x y)) :=
  ((a.flow_ok a.base).toLight.comp ((g.toLight.pair (Light.id.comp h)).map
    (fun _ hy => ⟨g.price hy,Booth.Thick.crown (h.maps hy)⟩))).map
    (fun _ hy => a.stay (h.maps hy) _)

theorem current {t} (ht : Price 0 t) : a.deep.Map a.deep (a.flow t) :=
  a.mapFlow (.const ht) .id

theorem path_lift : LiftsOn (Function.uncurry a.flow) (hours ×ˢ a.deepSet) :=
  (a.flow_ok a.base).lift.mono (fun _ hx => ⟨hx.1,hx.2.crown⟩)

end Harps
end

section

namespace Harps

variable (a : Harps)

abbrev half := a.P / 2
abbrev span := Icc (-a.half) a.half

theorem Ppos : 0 < a.P := by karith [a.large]
theorem span_hours : a.span ⊆ hours := by
  intro x hx
  exact a.period.of_abs_le (by
    rw [abs_of_pos a.Ppos]
    exact (abs_le.mpr hx).trans (by dsimp [half]; karith [a.large]))

/-- A valid representative x of the time relative to the anchor. -/
structure Flag (t x : K) : Prop where
  slide : Slides a.P (t-a.t₀-x)
  safe : |x| ≤ 0.6*a.P

variable {t x y : K}

open Ultra

def frac (x : ℝ) := x - round x
private def stamp (a : Harps) : Hy (ℝ → ℝ) := fun t =>
  frac ((t-rep a.t₀) / rep a.P) * rep a.P

theorem frac_read {t : K} {w : Hy ℝ} (h : Reads t w) :
    ∃ x, Reads x (frac w) ∧ |x| ≤ 1/2 ∧ IntK (t-x) := by
  have b : Ev (|frac w| ≤ 1/2) := .of_forall (abs_sub_round _)
  have m : Moderate (frac w) :=
    (Moderate.const (1/2)).of_bound (.of_abs_le (b.mono (fun h => h.trans (le_abs_self _))))
  obtain ⟨x,hx⟩ := m.exists_value
  refine ⟨x,hx,hx.abs.le (Reads.one.div (.ofNat _) (by karith)) b,
    round w,(h.sub hx).congr (.of_forall (sub_sub_cancel ..))⟩

theorem centered {p : K} (h : 0 < p) (t : K) :
    ∃ x, Slides p (x-t) ∧ |x| ≤ p/2 := by
  obtain ⟨d,_,g,k⟩ := frac_read (.rep (t/p))
  refine ⟨d*p, ⟨_,k.neg,by rw [neg_mul,sub_mul,div_mul_cancel₀ _ h.ne',neg_sub]⟩,?_⟩
  rw [abs_mul,abs_of_pos h]; karith [g*h]

private theorem stamped {w : Hy ℝ} (h : Reads t w) :
    ∃ x, a.Flag t x ∧ |x| ≤ a.half ∧ Reads x (a.stamp w) := by
  obtain ⟨d,e,g,k⟩ := frac_read ((h.sub (.rep a.t₀)).div (.rep a.P) a.Ppos.ne')
  have b : |d*a.P| ≤ a.P/2 := by
    rw [abs_mul,abs_of_pos a.Ppos]
    karith [g*a.Ppos]
  exact ⟨_, ⟨⟨_,k,by rw [sub_mul,div_mul_cancel₀ _ a.Ppos.ne']⟩,
    b.trans (by karith [a.Ppos])⟩,b,e.mul (.rep _)⟩

theorem fly (t) : ∃ x, a.Flag t x ∧ |x| ≤ a.half :=
  let ⟨_,f,b,_⟩ := a.stamped (.rep t)
  ⟨_,f,b⟩

def mark (t) := (a.fly t).choose

theorem flag (t) : a.Flag t (a.mark t) := (a.fly t).choose_spec.1
theorem marked (t) : a.mark t ∈ a.span := abs_le.mp (a.fly t).choose_spec.2

theorem waive {v} (h : High 0 (v-t)) : a.Flag v (v-t+a.mark t) :=
  ⟨(show v-a.t₀-(v-t+a.mark t) = t-a.t₀-a.mark t by karith).symm ▸ (a.flag t).slide, by
    have b : |a.mark t| ≤ a.P/2 := abs_le.mpr (a.marked t)
    have k := h.abs_lt_mon
    rw [mon_zero] at k
    exact (abs_add_le ..).trans (by karith [b,k,a.large])⟩

theorem flag_span (h : x ∈ a.span) : a.Flag (a.t₀+x) x :=
  ⟨by rw [add_sub_cancel_left,sub_self]; exact .zero,
    (abs_le.mpr h).trans (by dsimp [half]; karith [a.large])⟩

abbrev hour : Pad K := (Mesh.disc a.ρ hours).pad

variable {a} in
theorem Flag.price (h : a.Flag t x) : Price 0 x :=
  a.period.of_abs_le (by rw [abs_of_pos a.Ppos]; karith [h.safe,a.Ppos])

variable {a} in
theorem Flag.shift (h : a.Flag t x) {v} (k : Slides a.P v) :
    a.Flag (t+v) x :=
  ⟨by rw [add_sub_right_comm,add_sub_right_comm]; exact h.slide.add k,h.safe⟩

variable {a} in
theorem Flag.next (h : a.Flag t x) (k : a.Flag t y) (l : x < y) : y = x+a.P := by
  have j : Slides a.P (y-x) := by simpa using h.slide.sub k.slide
  obtain ⟨i,hi,e⟩ := j
  have n : 1 ≤ i := by
    simpa only [zero_add] using IntK.add_one_le (.zero) hi
      (pos_of_mul_pos_left (e ▸ sub_pos.mpr l) a.Ppos.le)
  rcases n.eq_or_lt with g|g
  · rw [← g,one_mul] at e; karith [e]
  karith [(IntK.one.add_one_le hi g)*a.Ppos,(abs_le.mp h.safe).1,(abs_le.mp k.safe).2,a.Ppos,e]

theorem ensign {A A₀ B B₀ : Type} [Reps A A₀] [Reps B B₀] [Prices B] [Arcs B]
    {M : Pad A} {p : ℝ} {time : A → K} (g : Light M a.ρ time)
    {f : A × K → B} (h : Fringe (M.prod a.hour) p f)
    {F : A → B} (e : ∀ y ∈ M.s, ∀ x, a.Flag (time y) x → f (y,x) = F y) :
    Fringe M p F where
  lift := by
    obtain ⟨q,w⟩ := g.lift
    obtain ⟨r,l⟩ := h.lift
    refine ⟨fun y => r (y,a.stamp (q y)), ?_⟩
    intro y hy v hv
    obtain ⟨x,hx,_,k⟩ := a.stamped (w hy hv)
    rw [← e y hy x hx]
    exact l (show (y,x) ∈ _ from ⟨hy,hx.price⟩) (hv.pair k)
  price hy := e _ hy _ (a.flag _) ▸ h.price ⟨hy,(a.flag _).price⟩
  arc {u} k :=
    let t := time (u 0)
    let v (s : K) := time (u s) - t + a.mark t
    let d (s) (hs : s ∈ ZoomCalc.delta) : a.Flag (time (u s)) (v s) :=
      a.waive ((g.change k hs).mono a.live.le)
    let b : a.hour.Path v :=
      ⟨⟨((g.arc k).sub (.const _)).add (.const _),
        fun _ hs => by
          apply mem_disc.mpr
          dsimp only [v,t]
          rw [add_sub_add_right_eq_sub,sub_self,sub_zero]
          exact g.change k hs⟩,fun _ hs => (d _ hs).price⟩
    (h.arc (k.pair b)).congr fun _ hs => e _ (k.maps hs) _ (d _ hs)

end Harps

theorem interval_hours {x y : K} (h : Price 0 x) (k : Price 0 y) :
    uIcc x y ⊆ hours := by
  intro t ht
  rcases le_total 0 t with g|g
  · rcases le_max_iff.mp ht.2 with a|a
    · exact h.of_abs_le (by rwa [abs_of_nonneg g,abs_of_nonneg (g.trans a)])
    · exact k.of_abs_le (by rwa [abs_of_nonneg g,abs_of_nonneg (g.trans a)])
  rcases min_le_iff.mp ht.1 with a|a
  · exact h.of_abs_le (by rwa [abs_of_nonpos g,abs_of_nonpos (a.trans g),neg_le_neg_iff])
  · exact k.of_abs_le (by rwa [abs_of_nonpos g,abs_of_nonpos (a.trans g),neg_le_neg_iff])

namespace Harps

variable (a : Harps) {x y t : K} {p : ℝ} {z : TS K}

abbrev Silk (p : ℝ) (f : TS K → K) :=
  Ribbon a.deep a.sheet.axes p f

theorem half_price : Price 0 a.half :=
  a.span_hours (right_mem_Icc.mpr (by dsimp [half]; karith [a.large]))

/-- Integrate from relative time x to relative time y. -/
def pathSum (f : TS K → K) (z : TS K) (x y : K) :=
  ∫ᶻ t in x..y, f (a.flow t z)

def moment (f : TS K → K) (z : TS K) :=
  a.pathSum f z (-a.half) a.half

variable {f : TS K → K}

theorem path_act (g : a.Silk p f) {m} (u : a.sheet.Uses m)
    (hz : a.Deep z) (k : a.Deep (m.act z)) (x y) :
    a.pathSum f (m.act z) x y = m.l * a.pathSum f z x y := by
  unfold pathSum
  rw [← smul_eq_mul, ← integralZ_smul]
  exact integralZ_congr fun t _ => (congrArg f (a.flow_act u z t)).trans
    (g.law u (a.stay hz _) ((a.flow_act u z t) ▸ a.stay k t))

section
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
  (g : a.Silk p f)
include g

theorem weave (hz : a.Deep z) : LiftsOn (fun t => f (a.flow t z)) hours :=
  g.lift.comp (a.path_lift.comp (LiftsOn.id.pair (.const z)) (fun _ ht => ⟨ht,hz⟩))
    (fun _ _ => a.stay hz _)

theorem path_add (hz : a.Deep z) (hx : Price 0 x) (ht : Price 0 t) (hy : Price 0 y) :
    a.pathSum f z x t + a.pathSum f z t y = a.pathSum f z x y :=
  boxZ_add_k ((a.weave g hz).mono (union_subset (interval_hours hx ht) (interval_hours ht hy)))

theorem path_shift (hz : a.Deep z) (ht : Price 0 t) (hx : Price 0 x) (hy : Price 0 y) :
    a.pathSum f (a.flow t z) x y = a.pathSum f z (x+t) (y+t) := by
  refine Eq.trans ?_ (boxZ_translate ((a.weave g hz).mono (by
    rw [boxZ_set_k]; exact interval_hours (hx.add ht) (hy.add ht))))
  exact integralZ_congr fun _ _ => by rw [← a.flow_add hz.crown,add_comm]

omit [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] g in
theorem unitStar : Star (.loose unitZ.set) a.ρ (fun t : K => t) where
  lift := .id
  arc k := (Arc.const _).congr fun _ ht => (k.plot _ ht).symm
  price hx := unit_hours hx
  change k _ ht := by rw [k.plot _ ht,sub_self]; exact .zero

theorem path_ok {A A₀ : Type} [Reps A A₀] {M : Pad A} {q}
    (r : M.Map a.deep q)
    {u v : A → K} (h : Star M a.ρ u) (k : Star M a.ρ v) :
    Fringe M p (fun y => a.pathSum f (q y) (u y) (v y)) := by
  let d := k.sub h
  refine (d.fringe.mul0K (g.toFringe.comp (a.mapFlow
    ((h.comp .left).add ((d.comp .left).mul (a.unitStar.comp .right))) (r.comp .left))).integral_unit
    ).congr ?_
  intro y hy
  beta_reduce
  rw [pathSum,boxZ_eq_unitZ ((a.weave g (r.maps hy)).mono (by
    rw [boxZ_set_k]
    exact interval_hours (h.price hy) (k.price hy))),
    Cart.content_k]
  rfl

theorem moment_ok : a.Silk p (a.moment f) :=
  ⟨a.path_ok g .id (.const a.half_price.neg) (.const a.half_price),
    fun u _ hz k => a.path_act g u hz k _ _⟩

end

def Silent (f : TS K → K) : Prop :=
  ∀ z, a.Deep z → Slides a.P (z.1-a.t₀) → a.moment f z = 0

/-- Value primitive, provided f is silent. -/
def hymn (f : TS K → K) (z : TS K) :=
  a.pathSum f z (-a.half - a.mark z.1) 0

section
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
  (g : a.Silk p f) (s : a.Silent f)
include g s

private theorem seam (hz : a.Deep z) (h : a.Flag z.1 x) (k : a.Flag z.1 y) (l : x < y) :
    a.pathSum f z (-a.half-x) 0 = a.pathSum f z (-a.half-y) 0 := by
  have n := a.half_price
  have e := s _ (a.stay hz (-y)) (by
    rw [flow_add_time, ← sub_eq_add_neg, sub_right_comm]; exact k.slide)
  rw [moment,a.path_shift g hz k.price.neg n.neg n,
    show a.half + -y = -a.half-x by dsimp [half]; karith [h.next k l],
    ← sub_eq_add_neg] at e
  rw [← a.path_add g hz (n.neg.sub k.price) (n.neg.sub h.price) .zero, e, zero_add]

theorem verse (hz : a.Deep z) (h : a.Flag z.1 x) :
    a.pathSum f z (-a.half-x) 0 = a.hymn f z := by
  rcases lt_trichotomy x (a.mark z.1) with l|rfl|l
  · exact a.seam g s hz h (a.flag _) l
  · rfl
  · exact (a.seam g s hz (a.flag _) h l).symm

theorem hymn_ok : a.Silk p (a.hymn f) := by
  let i : Star a.hour a.ρ (fun x => x) := Light.id.star fun _ hx => hx
  refine ⟨a.ensign Light.id.fst
    (a.path_ok g .left ((Star.const a.half_price.neg).sub (i.comp .right)) (.const .zero))
    (fun _ hz _ => a.verse g s hz), ?_⟩
  intro m u z hz k
  have h : a.Flag (m.act z).1 (a.mark z.1) := by
    rw [a.clock u]
    exact (a.flag _).shift (a.tickle u).1
  rw [← a.verse g s k h]
  exact a.path_act g u hz k _ _

theorem sing (hz : a.Deep z) :
    HasDifZ (fun t => a.hymn f (a.flow t z)) 0 1 (f z) := by
  have d := hasDifZ_primitive (a.weave g hz)
    (interval_hours (a.half_price.neg.sub (a.flag z.1).price) (Price.zero (p:=0)))
    ⟨0,near_hours le_rfl (show Price 0 (0:K) from .zero)⟩
  rw [a.flow_zero hz.crown] at d
  refine d.congr ?_
  filter_upwards [disc_mem_nhdsZ 0] with t ht
  have h : High 0 ((a.flow t z).1-z.1) := by
    rw [flow_add_time,add_sub_cancel_left]
    simpa only [sub_zero] using mem_disc.mp ht
  have n := a.waive h
  have k := n.price
  have l := (mem_disc.mp ht).price
  rw [sub_zero] at l
  rw [← a.verse g s (a.stay hz _) n,
    a.path_shift g hz l (a.half_price.neg.sub k) .zero,zero_add,flow_add_time,
    add_sub_cancel_left,add_comm t,← sub_sub,sub_add_cancel]
  rfl

end

def Hush (f : TS K → K) : Prop :=
  ∀ z, a.Deep z → z.foot = z → Slides a.P (z.1-a.t₀) → a.moment f z = 0

theorem hush_silent (s : a.Hush f) : a.Silent (TS.base f) :=
  fun _ hz e => s _ hz.foot (TS.foot_foot _) e

theorem base_ok (g : a.Silk p f) : a.Silk p (TS.base f) where
  toFringe := g.toFringe.comp a.footMap
  law {m} u _ hz k := by
    rw [TS.base,m.foot_act]
    exact g.law u (a.footMap.maps hz) ((m.foot_act _) ▸ a.footMap.maps k)

def voice (f : TS K → K) := a.hymn (TS.base f)

theorem level (f : TS K → K) : TS.Level (a.voice f) :=
  fun _ => rfl

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

theorem voice_ok (g : a.Silk p f) (s : a.Hush f) : a.Silk p (a.voice f) :=
  a.hymn_ok (a.base_ok g) (a.hush_silent s)

theorem voice_eq (g : a.Silk p f) (s : a.Hush f) (hz : a.Deep z) :
    HasDifZ (fun t => a.voice f (a.flow t z)) 0 1 (f z.foot) :=
  a.sing (a.base_ok g) (a.hush_silent s) hz

end Harps
end

namespace Harps

open TS
open scoped Matrix

variable (a : Harps)

def pair (f : TS K → K) (z : TS K) : Glow.Vec :=
  ![dr f z,z.I * dpRad f z]

def matrix (z : TS K) : Glow.Mat :=
  let q := a.b.Q
  !![rp q z,-(rr q z * z.I⁻¹);
     z.I * pp q z,-rp q z]

def beacon (z : TS K) := a.matrix z.foot

def shine (f : TS K → K) := Glow.glow a.flow a.beacon (pair f)

variable {f : TS K → K} {p : ℝ} {z : TS K}
variable [ArcTheory]

theorem near (hz : a.Deep z) : Glow.Near (a.beacon z) := by
  have d : (1e-8 : K) ≤ nu/100 := by karith [nu_bounds.1]
  have g := (a.accurate (a.deep_flat hz)).2.2.2
  have r : |rp a.b.Q z.foot| ≤ nu/100 := le_trans g.2.1 d
  refine ⟨nu,⟨by karith [nu_bounds.1],by karith [nu_bounds.2]⟩,r,?_,le_trans g.2.2 d,?_⟩
  · change |-(rr a.b.Q z.foot * z.I⁻¹) - _| ≤ _
    rw [← neg_mul,← div_eq_mul_inv]
    exact le_trans g.1 d
  · exact le_trans (abs_neg (rp a.b.Q z.foot)).le r

variable [ElemTheory]

omit [ElemTheory] in
theorem q : a.Silk 0 a.b.Q :=
  ⟨((a.good.melody_hi a.base).mono (fun _ hz => a.well (a.deep_flat hz))).fringe,
    fun u z _ _ => a.guard.act_q u z⟩

theorem matrix_ok : Fringe a.deep 0 a.matrix := by
  have f := (a.good.melody_hi a.base).mono (U := a.deepSet)
    (fun _ hz => a.well (a.deep_flat hz))
  have r := f.diff a.cozy (price_ex 1)
  have h := (r.diff a.cozy (price_ep 1)).fringe
  refine Fringe.matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact h
  · exact ((r.diff a.cozy (price_ex 1)).fringe.mul0K a.invI).neg
  · exact a.I.mul0K ((f.diff a.cozy (price_ep 1)).diff a.cozy (price_ep 1)).fringe
  · exact h.neg

theorem beacon_ok : Fringe a.deep 0 a.beacon :=
  a.matrix_ok.comp a.footMap

theorem pair_ok (g : a.Silk p f) : Fringe a.deep (p-a.ρ) (pair f) := by
  refine Fringe.pi fun i => ?_
  fin_cases i
  · exact g.diff a.cozy (price_ex 1)
  · exact a.I.mul0K (g.diff a.cozy (price_ep 1))

section
variable {m : Motion} (u : a.sheet.Uses m)
include u

private theorem r_law {x} (g : Fringe a.deep p f) (l : m.Law a.deepSet x f) :
    m.Law a.deepSet x (dr f) := by
  intro z hz k
  have e := (g.link a.cozy l hz k).ex 1
  rw [a.sx u,one_mul] at e
  exact e

private theorem p_law {x} (g : Fringe a.deep p f) (l : m.Law a.deepSet (m.l*x) f) :
    m.Law a.deepSet x (dpRad f) := by
  intro z hz k
  have e := (g.link a.cozy l hz k).ep 1
  rw [u.sp,mul_assoc] at e
  exact mul_left_cancel₀ m.pos.ne' e

private theorem p_one (g : a.Silk p f) : m.Law a.deepSet 1 (dpRad f) :=
  a.p_law u g.toFringe (by rw [mul_one]; exact g.law u)

variable (hz : a.Deep z) (k : a.Deep (m.act z))
include hz k

theorem pair_act (g : a.Silk p f) : pair f (m.act z) = m.l • pair f z := by
  rw [pair,pair,a.r_law u g.toFringe (g.law u) hz k,m.I_act,a.p_one u g hz k,
    one_mul,mul_assoc]
  funext i
  fin_cases i <;> rfl

theorem matrix_act : a.matrix (m.act z) = a.matrix z := by
  let q := a.b.Q
  have r : Fringe a.deep (0-a.ρ) (dr q) := a.q.diff a.cozy (price_ex 1)
  have l := a.r_law u a.q.toFringe (a.q.law u)
  have i : rr a.b.Q (m.act z) = m.l * rr a.b.Q z :=
    a.r_law u r l hz k
  have j : rp a.b.Q (m.act z) = 1 * rp a.b.Q z :=
    a.p_law u r (by rw [mul_one]; exact l) hz k
  have s : pp a.b.Q (m.act z) = m.l⁻¹ * pp a.b.Q z :=
    a.p_law u (f := dpRad a.b.Q) (a.q.diff a.cozy (price_ep 1))
      (by rw [mul_inv_cancel₀ m.pos.ne']; exact a.p_one u a.q) hz k
  simp only [matrix,m.I_act,i,j,s,one_mul,mul_inv]
  rw [mul_mul_mul_comm m.l _ _ z.I⁻¹,mul_mul_mul_comm m.l z.I,
    mul_inv_cancel₀ m.pos.ne',one_mul,one_mul]

theorem beacon_act : a.beacon (m.act z) = a.beacon z := by
  rw [beacon,m.foot_act]
  exact a.matrix_act u hz.foot (m.foot_act _ ▸ k.foot)

end

section

variable [IntegrationTheory] [GenericTheory] (g : a.Silk p f)
include g

theorem awake : Glow.ReadyOn a.flow a.beacon (pair f) a.deepSet :=
  ⟨a.path_lift,fun _ _ _ hz => a.stay hz _,fun _ hz => a.flow_zero hz.crown,
    fun _ _ _ _ _ hz => (congrArg (a.flow · _) (add_comm ..)).trans (a.flow_add hz.crown ..),
    a.beacon_ok.lift,(a.pair_ok g).lift,fun _ => a.near⟩

variable [Glow.Theory]

theorem shine_ok : Fringe a.deep (p-a.ρ) (a.shine f) where
  lift := Glow.lifts_glow (a.awake g)
  price hz := Glow.price_green (Glow.ready_trajectory (a.awake g) hz)
    (fun _ _ => (a.pair_ok g).price (a.stay hz _))
  arc k := Glow.arc_glow _ (a.awake g) k.maps
    (fun _ => (a.pair_ok g).price)
    (fun _ ht => (a.beacon_ok.comp (a.current ht)).arc k)
    (fun _ ht => ((a.pair_ok g).comp (a.current ht)).arc k)

theorem shine_act {m} (u : a.sheet.Uses m) (hz : a.Deep z) (k : a.Deep (m.act z)) :
    a.shine f (m.act z) = m.l • a.shine f z := by
  let i := a.awake g
  refine Eq.trans (Glow.green_congr ?_ ?_ (Glow.ready_trajectory i k))
    (Glow.green_smul (Glow.ready_trajectory i hz) m.l)
  · exact fun t _ => (congrArg _ (a.flow_act u z t)).trans
      (a.beacon_act u (a.stay hz _) (a.flow_act u z t ▸ a.stay k t))
  exact fun t _ => (congrArg _ (a.flow_act u z t)).trans
    (a.pair_act u (a.stay hz _) (a.flow_act u z t ▸ a.stay k t) g)

end

/-! ## Normal operator -/

section
variable [IntegrationTheory] {B : TS K → K}

theorem slope (hz : a.Deep z) (g : HolAt B z) :
    HasDifZ (fun t => B (a.flow t z)) 0 1 (difZ B z (a.b.orbit z)) := by
  have d := (a.vector hz.crown).comp (show HolAt B (a.flow 0 z) by rwa [a.flow_zero hz.crown])
  rwa [a.flow_zero hz.crown] at d

theorem normal (hz : a.Deep z) (e : z.foot = z) (g : HolAt B z) :
    HasDifZ (fun t => pair B (a.flow t z)) 0 1
      (pair (advect a.b.H B) z - a.beacon z *ᵥ pair B z) := by
  have v : a.b.Tempo := a.good.tempo
  unfold pair
  rw [v.dr_advect hz.crown e g,
    v.dp_advect hz.crown e g,beacon,e]
  rw [hasDifZ_pi_iff,Fin.forall_fin_two]
  simp only [Pi.sub_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,matrix,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.of_apply,a.flow_I hz.crown]
  refine ⟨(a.slope hz (show HolAt (dr B) z from g.holAt_difZ_const _)).congr_value ?_,
    ((HasDifZ.const z.I).mul (a.slope hz
      (show HolAt (dpRad B) z from g.holAt_difZ_const _))).congr_value ?_⟩
  · karith [mul_inv_cancel₀ hz.crown.I_pos.ne' * (rr a.b.Q z * dpRad B z)]
  · karith

end

/-! ## A first-normal-jet primitive -/

def song (f : TS K → K) (z : TS K) :=
  a.voice f z + (z.2.1 1 - 3) * a.shine f z.foot 0 +
    (z.2.2 1 * z.I⁻¹) * a.shine f z.foot 1

def refrain (f : TS K → K) (z : TS K) :=
  advect a.b.H (a.song f) z - f z

section
omit [ArcTheory] [ElemTheory]

theorem atFoot (e : z.foot = z) : a.song f z = a.voice f z := by
  rw [← e,song,show z.foot.2.1 1 = 3 by rfl,show z.foot.2.2 1 = 0 by rfl]
  simp only [sub_self,zero_mul,add_zero]

theorem pair_song (hz : a.Deep z) (e : z.foot = z) :
    pair (a.song f) z = a.shine f z := by
  have l (x y) : difZ (a.song f) z (hop x y) =
      x * a.shine f z 0 + (y * z.I⁻¹) * a.shine f z 1 := by
    apply difZ_of_linear
    filter_upwards with t
    rw [song,song,smul_hop,(a.level f).hop,r_hop,p_hop,level_I.hop,foot_hop,e,smul_eq_mul]
    karith
  rw [pair,dr,dpRad,part,part,radial_eq,vertical_eq,l,l]
  simp only [one_mul,zero_mul,zero_add,add_zero,mul_inv_cancel_left₀ hz.crown.I_pos.ne']
  exact funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)

end

variable [IntegrationTheory] [GenericTheory] [Glow.Theory]
  (g : a.Silk p f) (s : a.Hush f)
include g s

theorem song_ok : a.Silk (p-a.ρ) (a.song f) where
  toFringe := by
    let v := a.voice_ok g s
    let i := Light.id (r:=a.ρ) (S:=a.deepSet)
    let c (z) (hz : a.Deep z) := a.well (a.deep_flat hz)
    let r := (i.snd.fst.apply 1).fringe fun z hz => (c z hz).r
    let k := (i.snd.snd.apply 1).fringe fun z hz => (c z hz).mom 1
    let m := (a.shine_ok g).comp a.footMap
    exact ((v.toFringe.mono (sub_le_self _ a.live.le)).add
      ((r.sub (.const (Price.ofNat 3))).mul0K (m.apply 0))).add
        ((k.mul0K a.invI).mul0K (m.apply 1))
  law {m} u z hz k := by
    change a.sheet.Uses m at u
    rw [song,song,(a.voice_ok g s).law u hz k,m.r_act,m.pr_act,u.e,mul_one,m.I_act,m.foot_act,
      a.shine_act g u (a.footMap.maps hz) (m.foot_act _ ▸ a.footMap.maps k),
      mul_inv,mul_mul_mul_comm m.l _ m.l⁻¹,mul_inv_cancel₀ m.pos.ne']
    simp only [Pi.smul_apply,smul_eq_mul]
    karith

private theorem adv_ok : a.Silk (p-3*a.ρ) (advect a.b.H (a.song f)) where
  toFringe :=
    ((a.song_ok g s).advect a.target.fringe a.cozy a.live.le).mono
      (show p-3*a.ρ ≤ p-a.ρ-2*a.ρ by rarith)
  law u _ hz k :=
    Motion.Link.advect
      (a.target.fringe.link a.cozy (fun z _ _ => a.guard.act_h u z) hz k)
      ((a.song_ok g s).link a.cozy ((a.song_ok g s).law u) hz k) (Ward.Uses.e u)

theorem refrain_ok : a.Silk (p-3*a.ρ) (a.refrain f) :=
  (a.adv_ok g s).sub (g.mono (by rarith [a.live]))

theorem blank (hz : a.Deep z) (e : z.foot = z) : a.refrain f z = 0 := by
  have v : a.b.Tempo := a.good.tempo
  rw [refrain,v.advect_base hz.crown e]
  have d := a.voice_eq g s hz
  rw [e] at d
  exact sub_eq_zero.mpr (same_slope (a.slope hz ((a.song_ok g s).holAt a.cozy hz)) d
    (.of_forall fun _ => a.atFoot (by rw [flow_foot,e])))

private theorem normal_song (hz : a.Deep z) (e : z.foot = z) :
    pair (advect a.b.H (a.song f)) z = pair f z := by
  have d := a.normal hz e ((a.song_ok g s).holAt a.cozy hz)
  rw [a.pair_song hz e] at d
  have w := Glow.hasDifZ_glow (a.awake g) hz
  exact sub_left_inj.mp ((d.congr (.of_forall fun _ =>
    a.pair_song (a.stay hz _) (by rw [flow_foot,e]))).uniq w)

theorem refrain_flat (hz : a.Deep z) (e : z.foot = z) :
    NoTilt (a.refrain f) z := by
  have d := a.normal_song g s hz e
  have r := ((a.adv_ok g s).holAt a.cozy hz).difZ_sub (g.holAt a.cozy hz)
  unfold refrain
  constructor
  · rw [r]
    exact sub_eq_zero.mpr (congrFun d 0)
  · rw [r]
    exact sub_eq_zero.mpr (mul_left_cancel₀ hz.crown.I_pos.ne' (congrFun d 1))

end Harps

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor
