module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver.Tempo

/-!
# The wheel arena

The small arena for the second step is invariant under the oscillator
torus. Extend the primary band to an orbit band, preserving the tight
limit on axial charge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KRing ZoomCalc.ZMove KArith
open ZoomCalc

-- We use the Zoom theories as a package throughout the solver.

set_option linter.unusedSectionVars false
set_option genSizeOf false
set_option genInjectivity false

variable [Zoom] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [GenericTheory]
variable [Label]
variable [TransferTheory] [FilterTheory]
open Set Function
variable [ActionTheory]

variable {z y : E} {n : Ang}

def gauge (z : E) := (dlt z / s.t^90)^2 + sqSize (point z)
def Inside (p : ℝ) (z : E) := Price (-(2*p*α)) (gauge z)

theorem Inside.mono {p q} (h : Inside p z) (l : p ≤ q) : Inside q z :=
  Price.mono h (by nlinarith [ap])

theorem gauge_nn (z) : 0 ≤ gauge z := by unfold gauge sqSize; positivity

theorem inside_iff {p : ℝ} : Inside p z ↔
    Price (90*α-p*α) (dlt z) ∧ Price (-(p*α)) (point z) := by
  unfold Inside gauge sqSize
  rw [price_prod_iff]
  constructor <;> intro h <;> zprice +sign [h,tval]

theorem disk_iff : Disk z ↔ z ∈ strip ∧ Inside 10 z := by
  rw [inside_iff, show 90*α-10*α=80*α by ring]
  exact ⟨fun h => ⟨h.strip,h.near,h.pt⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

def Inner (z : E) := rotor.onDisk s ((s.t^6)⁻¹) z
def Core (z : E) := rotor.onDisk s ((s.t^3)⁻¹) z

theorem Inner.inside (h : Inner z) : Inside 6 z := by
  unfold Inner Rotor.onDisk sqSize at h
  unfold Inside gauge point sqSize dlt
  zprice +sign [h,tval]

theorem Inside.core (h : Inside 2 z) : Core z := by
  unfold Inside gauge point sqSize dlt at h
  unfold Core Rotor.onDisk sqSize
  zprice +sign [h,tval,ap]

theorem Inner.disk (h : Inner z) (t : z ∈ strip) : Disk z :=
  disk_iff.mpr ⟨t,h.inside.mono (by norm_num)⟩

theorem Inside.disk (h : Inside 8 z) (t : z ∈ strip) : Disk z :=
  disk_iff.mpr ⟨t,h.mono (by norm_num)⟩

theorem Same.point_eq (k : Same z y) : point y = point z := by
  simp [point,Rotor.point,k.pos_eq,k.j_eq,k.k_eq]
theorem Same.dot_eq (k : Same z y) : dot y = dot z := by rw [dot,k.j_eq,k.point_eq,dot]
theorem Same.gauge_eq (k : Same z y) : gauge y = gauge z := by
  simp [gauge,dlt,k.j_eq,k.point_eq]

theorem Same.onDisk (k : Same z y) (m) :
    rotor.onDisk s m y ↔ rotor.onDisk s m z := by
  unfold Rotor.onDisk
  rw [k.j_eq,show rotor.point s y = rotor.point s z from k.point_eq]

theorem Same.disk (k : Same z y) (t : z ∈ strip) (t' : y ∈ strip) : Disk y ↔ Disk z := by
  simp [disk_iff,t,t',Inside,k.gauge_eq]

theorem move_same (z t ζ φ) : Same z (move t ζ φ z) := ⟨move_pos ..,rfl,rfl⟩

theorem Disk.gauge_fair (h : Disk z) : FairZ (10^60*α) z gauge := by
  have b : ExactPrice (90*α) (s.t^90) := by zprice [tval]
  have c : FairZ 0 z (fun _ => s.t^90) := .const₀ (b.price.mono (by linarith [ap]))
  exact ((((h.jfair.minus .one).div c b.low).pow 2).plus
    ((h.point_fair.fst.pow 2).plus (h.point_fair.snd.pow 2))).mono
      (by unfold loose fee; norm_num; linarith [ap])

abbrev rim := 10^110*α
abbrev width := 10^130*α

theorem Disk.inside_stable (h : Disk z) (d : y ∈ disc rim z) (p : ℝ) (p0 : 0 ≤ p) :
    Inside p y ↔ Inside p z := by
  have a := h.gauge_fair.high_sub
    (disc_anti (by unfold rim; linarith [ap]) d) (mem_disc.mp d)
  have k := a.price.mono (show -(2*p*α) ≤ _ by unfold rim; nlinarith [ap])
  unfold Inside
  constructor <;> intro g <;> zprice [k,g]

theorem gauge_lift : LiftsOn gauge strip := by
  have p : LiftsOn point strip := action.point.lifts.mono fun _ h => h.1
  have q : LiftsOn j strip :=
    (.div (LiftsOn.id.snd.apply _) (LiftsOn.id.snd.apply _) (fun _ h => h.1.ne'))
  unfold gauge sqSize dlt
  zmove [p,q]

/-! ## The action -/

def turn := rotor.turn s
def wheel := rotor.wheel s

def slides (a : Ang) := s.L * (circle * a 1)

theorem wheel_eq (a z) : wheel a z =
    move 0 (circle*a 0 - slides a) (slides a) (turn (circle*a 2) z) := rfl

theorem move_add (t ζ φ t' ζ' φ' : K) (z) :
    move t ζ φ (move t' ζ' φ' z) = move (t+t') (ζ+ζ') (φ+φ') z := by
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> simp [move] <;> kring

theorem move_zero (z : E) : move 0 0 0 z = z := by
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> simp [move]

theorem turn_move (t ζ φ x z) :
    turn x (move t ζ φ z) = move t ζ φ (turn x z) := by
  unfold turn Rotor.turn
  have k := move_same z t ζ φ
  rw [k.j_eq, show rotor.point s _ = rotor.point s _ from k.point_eq]
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> simp [move,add_right_comm]

theorem wheel_move (a t ζ φ z) :
    wheel a (move t ζ φ z) = move t ζ φ (wheel a z) := by
  rw [wheel_eq,wheel_eq,turn_move,move_add,move_add]
  simp [add_comm]

theorem wheel_zoom {r : K} (l : r ≠ 0) (a z) :
    wheel a (Plate.zoom r z) = Plate.zoom r (wheel a z) := by
  have k := zoom_same z l
  unfold wheel Rotor.wheel Rotor.turn
  rw [k.j_eq,show rotor.point s _ = rotor.point s _ from k.point_eq]
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i
  · rfl
  · rfl
  · change s.q * (r * P z) * ?_ = r * (s.q * P z * ?_)
    kring

theorem wheel_zero (hz : 0 < P z) : wheel 0 z = z := by
  simp [wheel_eq,turn,slides,action.turn_zero hz,move_zero]

theorem wheel_add (hz : 0 < P z) (a b) :
    wheel (a+b) z = wheel a (wheel b z) := by
  simp only [wheel_eq,turn_move,move_add,slides,Pi.add_apply,mul_add]
  unfold turn
  rw [action.turn_add _ _ hz,add_zero,add_sub_add_comm]

theorem wheel_spin (hz : 0 < P z) (a) : ∃ t,
    point (wheel a z) = spin t (point z) := by
  rw [wheel_eq,(move_same ..).point_eq]
  exact action.point_turn _ hz

theorem wheel_j (z a) : j (wheel a z) = j z := rfl

theorem wheel_gauge (hz : 0 < P z) (a) : gauge (wheel a z) = gauge z := by
  obtain ⟨t,e⟩ := wheel_spin hz a
  simp [gauge,dlt,wheel_j,e,spin_sq]

theorem Disk.wheeled (h : Disk z) (a) : Disk (wheel a z) := by
  refine disk_iff.mpr ⟨h.strip,?_⟩
  rw [Inside,wheel_gauge h.Ppos]
  exact (disk_iff.mp h).2

theorem Disk.freq_wheel (h : Disk z) (a) : freq (wheel a z) = freq z := by
  obtain ⟨t,e⟩ := wheel_spin h.Ppos a
  rw [freq,dot,e,wheel_j]
  exact h.zone.tone_spin t

theorem Disk.H_wheel (h : Disk z) (a) : m.H₀ (wheel a z) = m.H₀ z := by
  obtain ⟨t,e⟩ := wheel_spin h.Ppos a
  have k : energy (dot (wheel a z)) = energy (dot z) := by
    rw [dot,e,wheel_j]; exact h.zone.energy_spin t
  rw [Model.H₀,Model.H₀,y_eq,y_eq,(h.wheeled a).energy_eq,h.energy_eq,k]
  rfl

def slide : Ang →ₗ[K] E where
  toFun a := (basept 0 (circle*a 0 - slides a) (slides a) 0,0)
  map_add' _ _ := by
    ext i
    · fin_cases i <;> simp [slides] <;> kring
    · simp
  map_smul' _ _ := by
    ext i
    · fin_cases i <;> simp [slides] <;> kring
    · simp

theorem wheel_slide (a z) : wheel a z = turn (circle*a 2) z + slide a :=
  Prod.ext rfl (add_zero _).symm

def twist (p : Ang × E) := turn (circle*p.1 2) p.2 - p.2

theorem wheel_joint :
    uncurry wheel = fun p => twist p + p.2 + slide p.1 := by
  funext p; simp [uncurry,wheel_slide,twist]

theorem circle_price : Price 0 circle := by unfold circle; zprice [Price.pi_const]

namespace Disk
variable (h : Disk z)
include h

theorem twist_fair (a) : FairZ (loose fee) (a,z) twist := by
  refine (fair_of_written prices.turn (x:=(circle*a 2,z)) (fun _ d =>
    tray_stable h.tray ((mem_disc.mp d).snd.mono loose_pos.le))).pull
      (.pair ((Hol.const _).mul (Hol.id.fst.apply 2)) (.snd .id)) ?_
  intro p d
  have k := mem_disc.mp d
  have i : High (loose fee) (p.1 2 - a 2) := k.fst.apply 2
  exact mem_disc.mpr (.pair (by
    rw [← mul_sub]; zprice [circle_price,i]) k.snd)

theorem wheel_hol (a) : Hol (uncurry wheel) (disc rim (a,z)) := by
  rw [wheel_joint]
  exact ((((h.twist_fair a).mono (by unfold loose fee rim; linarith [ap]
    : _ ≤ rim)).hol.add (.snd .id)).add (Hol.id.fst.linear _))

theorem stable_rim (d : High rim (y-z)) : Disk y :=
  h.stable (by unfold rim; linarith [ap] : _ ≤ rim) d

omit h in
theorem rim_le_width : rim ≤ width := by unfold rim width; linarith [ap]

omit h in
theorem slide_high {a} (i : High width a) : High rim (slide a) := by
  refine High.pair (high_pi_iff.mpr ?_) High.zero
  have k : width - 301*α ≥ rim := by unfold rim width; linarith [ap]
  intro j
  fin_cases j
  · exact High.zero
  · change High rim (circle*a 0-slides a)
    unfold slides; zprice [i.apply 1,i.apply 0,lval,circle_price,k,ap]
  · change High rim (slides a)
    unfold slides; zprice [i.apply 1,lval,circle_price,k]
  · exact High.zero

theorem wheel_high {a b} (d : High width (y-z)) (i : High width (b-a)) :
    High rim (wheel b y - wheel a z) := by
  have p : High width ((b,y)-(a,z)) := .pair i d
  have k := (h.twist_fair a).high_sub
    (mem_disc.mpr (p.mono (by unfold loose fee width; linarith [ap]))) p
  have eq a z : wheel a z = twist (a,z) + z + slide a := congrFun wheel_joint (a,z)
  rw [eq,eq,add_sub_add_comm,← map_sub,add_sub_add_comm (twist _)]
  exact ((k.mono (by unfold loose fee width rim; linarith [ap])).add
    (d.mono rim_le_width)).add (slide_high i)
end Disk

theorem wheel_lift : LiftsOn (uncurry wheel) (univ ×ˢ strip) := by
  rw [show uncurry wheel = _ from funext (fun p => wheel_slide p.1 p.2)]
  exact (action.turn.lifts.comp
    (.pair ((LiftsOn.const _).mul (LiftsOn.id.fst.apply 2)) (.snd .id))
    (fun _ h => h.2.1)).add (LiftsOn.id.fst.linear slide)

structure Linked (z y : E) : Prop where
  plain : High rim (y-z)
  all (a) : High rim (wheel a y-wheel a z)

namespace Linked
variable {w : E} (l : Linked z y)
include l

theorem symm : Linked y z := ⟨l.plain.sub_symm,fun a => (l.all a).sub_symm⟩
theorem trans (k : Linked y w) : Linked z w :=
  ⟨k.plain.sub_trans l.plain,fun a => (k.all a).sub_trans (l.all a)⟩

end Linked

def secondary : Arena where
  s := s
  U := {z | Disk z}
  B := width
  w _ := 2*cost
  near z := {y | Linked z y}
  allow z := {n | Band n ∧ n 2 = 0 ∧ (¬ Inside 2 z → n 0 = 0)}
  ann := by unfold width; linarith [ap]
  wnn _ _ := by linarith [regime]
  wide _ h _ d := ⟨(mem_disc.mp d).mono Disk.rim_le_width,
    fun a => Disk.wheel_high h (mem_disc.mp d) (by simp)⟩
  sub _ h _ l := Disk.stable_rim h (Linked.plain l)
  trans _ _ _ l := Set.ext fun _ => ⟨Linked.trans l,(Linked.symm l).trans⟩
  wn _ _ _ _ := rfl
  allow_near _ _ h l := by rw [Disk.inside_stable h (Linked.plain l) 2 (by norm_num)]
  act z h a := ((act_same z a).disk (Disk.strip h) (Disk.strip (z:=z) h)).mpr h
  zoom z _ h l := ((zoom_same z l.1.ne').disk (Disk.strip h)
    (strip_zoom (Disk.strip h) l)).mpr h
  zero _ _ := ⟨.zero,rfl,fun _ => rfl⟩
  plus _ _ _ _ a b := ⟨a.1.add b.1,by simp [a.2.1,b.2.1],fun h => by simp [a.2.2 h,b.2.2 h]⟩
  cheap _ _ _ a := a.1.price

theorem wheel_near (h : Disk z) (l : Linked z y) (a) :
    Linked (wheel a z) (wheel a y) := by
  refine ⟨l.all a,fun b => ?_⟩
  rw [← wheel_add h.Ppos,← wheel_add (h.stable_rim l.plain).Ppos]
  exact l.all _

theorem wheel_swing (h : Disk z) {a b} (d : High width (b-a)) :
    Linked (wheel a z) (wheel b z) := by
  have r : High width (z-z) := by simp
  refine ⟨h.wheel_high r d,fun c => ?_⟩
  rw [← wheel_add h.Ppos,← wheel_add h.Ppos]
  exact h.wheel_high r (by simpa)

variable {f : Fn}

theorem Good.static (k : Good secondary f) (h : Disk z) :
    ∀ t, f (move t 0 0 z) = f z :=
  k.auto h unz (fun _ i l => (k.allow h i l).2.1)

theorem Good.outer (k : Good secondary f) (h : Disk z) (w : ¬ Core z) :
    ToricAt f z := by
  refine k.toric h unz fun _ i l => ?_
  have a := k.allow h i l
  exact ⟨a.2.2 fun u => w u.core, a.2.1⟩

def face (a : Ang) := triple (a 0) (a 1) 0

theorem face_int (i : CartInt n) : CartInt (face n) := by
  apply cartInt_pi.mpr
  intro j
  fin_cases j
  · exact cartInt_pi.mp i 0
  · exact cartInt_pi.mp i 1
  · exact CartInt.zero

theorem Good.equal_orbit (k : Good secondary f) (h : Disk z) {a b : Ang}
    (e : a 0 = b 0) (d : a 1 = b 1) (i : IntK (a 2)) :
    f (wheel a z) = f (s.act b z) := by
  obtain ⟨t,u⟩ : ∃ t, move t 0 0 (wheel a z) = s.act b z := by
    rw [wheel_eq,turn,action.turn_circle i h.Ppos,e]
    simp only [slides,d,Rig.act,Rig.translate,Pi.smul_apply,smul_eq_mul,move_add,
      zero_add,add_zero]
    exact ⟨_,rfl⟩
  rw [← u,k.static (h.wheeled a)]

theorem wheel_periodic (k : Good secondary f) (h : Disk z) : PeriodicZ (orbit wheel f z) := by
  intro a n i
  simp only [orbit]
  rw [add_comm,wheel_add h.Ppos,k.equal_orbit (h.wheeled a) rfl rfl (ang_int i 2),
    show f (s.act _ _) = _ from k.deck (h.wheeled a) i]

theorem secondary_rot : Rotation secondary wheel width where
  nn := secondary.ann.le
  small := le_rfl
  mem _ := Disk.wheeled
  cost _ _ _ := rfl
  allow z h a := by
    have e : Inside 2 (wheel a z) ↔ Inside 2 z := by
      rw [Inside,wheel_gauge (Disk.Ppos h),Inside]
    simp only [secondary,e]
  zero _ h := wheel_zero (Disk.Ppos h)
  add _ h := wheel_add (Disk.Ppos h)
  commute z _ a b := by
    change wheel a (s.act b z) = s.act b (wheel a z)
    unfold Rig.act Rig.translate
    exact wheel_move ..
  zoom z _ _ l a := wheel_zoom l.1.ne' a z
  lifts := wheel_lift.mono fun _ h => ⟨h.1,Disk.strip h.2⟩
  near _ h a _ l := wheel_near h l a
  hol z h a := by
    change Hol (fun y => uncurry wheel (a,y)) _
    exact (Disk.wheel_hol h a).comp (.pair (.const a) .id)
      (fun _ l => mem_disc.mpr (.pair (by simp) (Linked.plain l)))
  periodic _ k _ := wheel_periodic k
  spec f k z h := by
    have l : Lifts (orbit wheel f z) :=
      (k.lifts.comp (wheel_lift.comp (.pair .id (.const z)) (fun _ _ => ⟨trivial,Disk.strip h⟩))
        (fun a _ => Disk.wheeled h a)).ofK
    have r (a) : Hol (orbit wheel f z) (disc width a) := fun _ i j =>
      ((k.hol (Disk.wheeled h a)).comp ((Disk.wheel_hol h a).comp (.pair .id (.const z))
        (fun _ d => High.pair ((mem_disc.mp d).mono Disk.rim_le_width) (by simp)))
          (fun _ d => wheel_swing h d) i j).ofK
    intro n
    exact (FourierTheory.hol_iff_fourierCoeffZ l (wheel_periodic k h)).mp r n

theorem Good.wheel_character (k : Good secondary f) (h : Disk z)
    (i : CartInt n) (a) :
    mode wheel f n (secondary.s.act a z) =
      waveZ (face n) a • mode wheel f n z := by
  have e b : f (wheel b (secondary.s.act a z)) = f (wheel b (wheel (face a) z)) := by
    rw [secondary_rot.commute h,← wheel_add h.Ppos,add_comm,wheel_add h.Ppos]
    exact (k.equal_orbit (h.wheeled b) (a:=face a) (b:=a) rfl rfl IntK.zero).symm
  have q : waveZ n (face a) = waveZ (face n) a := by
    simp [waveZ,pair_ang,face]
  rw [smul_eq_mul,← q,← secondary_rot.translate k h _ i]
  simp only [mode,e]

theorem Good.band (k : Good secondary f) (h : Disk z)
    (i : CartInt n) (l : mode wheel f n z ≠ 0) : Band (face n) := by
  by_contra bad
  have u := secondary_rot.swap k.lifts h n (face n)
  simp_rw [k.wheel_character h i] at u
  have w a := k.quiet (h.wheeled a) (face_int i) (fun ok => bad ok.1)
  simp_rw [w] at u
  rw [fourierCoeffZ_waveZ_smul _ (face_int i) (face_int i),ite_eq_left rfl,
    fourierCoeffZ_zero] at u
  exact l u.symm

/-! ## The exact homological operator -/

def velocity (z : E) : Ang := triple (m.h^2*(freq z 0 + freq z 1))
  (m.h^2*(freq z 1 / s.L)) (m.h^2*freq z 2)

theorem velocity_pair (n z) : n ⬝ᵥ velocity z = m.h^2 * beat z n := by
  simp [dotProduct,Fin.sum_univ_succ,velocity,beat_eq]
  kring +merge

def timeDir : E := (basept 1 0 0 0,0)
def driftDir (z : E) : E := (velocity z 2) • field I z + slide (cycle (velocity z))

theorem slide_velocity (z) : slide (cycle (velocity z)) =
    (basept 0 (m.h^2*freq z 0) (m.h^2*freq z 1) 0,0) := by
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> simp [slide,slides,cycle,velocity] <;> kring +merge [circle_pos.ne',lval.2.ne_zero]

theorem Disk.charVec (h : Disk z) :
    Plate.charVec m.H₀ z = timeDir + driftDir z := by
  rw [driftDir,slide_velocity]
  have e (b) (f : Fin 3 → K) : (Fin.cons b f : Fin 4 → K) = basept b (f 0) (f 1) (f 2) := by
    funext i; fin_cases i <;> rfl
  unfold Plate.charVec field
  rw [e,e]
  ext i <;> fin_cases i <;>
    simp [timeDir,velocity,Plate.dp,Plate.dx,h.dH,P,J] <;> kring +merge

theorem Good.time_zero (k : Good secondary f) (h : Disk z) : difZ f z timeDir = 0 :=
  ((HasDifZ.const (f z) (x:=(0:K)) (v:=1)).congr_line
    (Filter.Eventually.of_forall fun t => by
      have e : z + t • timeDir = move t 0 0 z := by
        ext i <;> fin_cases i <;> simp [timeDir,move]
      rw [e,k.static h])).difZ

theorem Disk.dWheel (h : Disk z) :
    HasDifZ (fun a => wheel a z) 0 (cycle (velocity z)) (driftDir z) := by
  simp only [wheel_slide]
  refine HasDifZ.add ?_ (HasDifZ.id.linear slide)
  apply ((action.turn_deriv h.Ppos).dir_smul (velocity z 2)).congr_line
  refine Filter.Eventually.of_forall fun t => congrArg (fun u => turn u z) ?_
  simp [cycle]; kring +merge [circle_pos.ne']

theorem secondary_detune : Detunes secondary wheel width α m.H₀ velocity := by
  intro f l _ _ z h
  change Disk z at h
  have e := (h.dWheel.comp (l.holAt (h.wheeled 0))).difZ
  rw [e,wheel_zero h.Ppos,Plate.drift,h.charVec,(l.holAt h).difZ_dir_add,
    l.time_zero h,zero_add,sub_self]
  exact Price.zero

/-! ## The wheel divisor multiplier -/

variable {x : K}

def pad (x : K) := (2+x).smoothTransition * (2-x).smoothTransition
def den (x : K) := x^2 + pad x
def safe (x : K) := x / den x

theorem pad_lift : Lifts pad := by unfold pad; zmove
theorem pad_nonneg (x) : 0 ≤ pad x :=
  mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _)
theorem pad_price (x) : Price 0 (pad x) := by
  exact (Price.smoothTransition _).mul (Price.smoothTransition _) |>.mono (by norm_num)

theorem pad_one (h : |x| ≤ 1) : pad x = 1 := by
  have k := abs_le.mp h
  rw [pad,K.smoothTransition.one_of_one_le (show 1 ≤ 2+x by karith [k]),
    K.smoothTransition.one_of_one_le (show 1 ≤ 2-x by karith [k]),one_mul]

theorem pad_bound (h : pad x ≠ 0) : |x| < 2 := by
  rw [abs_lt]
  unfold pad at h
  constructor
  · by_contra! k
    exact h (by rw [K.smoothTransition.zero_of_nonpos (show 2+x ≤ 0 by karith [k]),zero_mul])
  · by_contra! k
    exact h (by rw [K.smoothTransition.zero_of_nonpos (show 2-x ≤ 0 by karith [k]),mul_zero])

theorem den_ge (x) : 1 ≤ den x := by
  by_cases h : |x| ≤ 1
  · rw [den,pad_one h]; karith [sq_nonneg x]
  have k := pow_le_pow_left₀ zero_le_one (le_of_not_ge h) 2
  rw [one_pow,sq_abs] at k
  exact k.trans (le_add_of_nonneg_right (pad_nonneg x))

theorem den_eq (x) : den x = x^2 + pad x := rfl
theorem den_nz (x) : den x ≠ 0 := (one_pos.trans_le (den_ge x)).ne'

theorem safe_lift : Lifts safe :=
  .div .id (.add (.pow .id _) pad_lift) (fun x _ => den_nz x)

theorem safe_neg (x) : safe (-x) = - safe x := by
  simp [safe,den,pad,← sub_eq_add_neg,mul_comm,neg_div]

theorem safe_price (x) : Price 0 (safe x) ∧ Price 0 (x * safe x) := by
  unfold safe
  zprice +sign [den_eq x,pad_nonneg x,den_ge x]

theorem safe_inv (h : ¬ Price 0 x) : x * safe x = 1 := by
  have a : pad x = 0 := by
    by_contra b
    exact h (by zprice +sign [pad_bound b])
  unfold safe
  kring [den_eq x,a,den_nz x]

theorem pad_hol (x) : Hol pad (disc 0 x) :=
  ((hol_smoothTransition (2+x)).comp (.add (.const _) .id)
    (fun y d => mem_disc.mpr (by simpa using mem_disc.mp d))).mul
      ((hol_smoothTransition (2-x)).comp (.sub (.const _) .id)
        (fun y d => mem_disc.mpr (by rw [sub_sub_sub_cancel_left]; exact (mem_disc.mp d).sub_symm)))

theorem safe_hol (x) : Hol safe (disc 0 x) := by
  obtain ⟨p,e⟩ := exists_exact (den_nz x)
  refine Hol.id.div ((Hol.id.pow 2).add (pad_hol x)) (p:=p) (fun y d => ?_)
  zprice +sign [e,den_eq x,pad_nonneg x,pad_price x,den_ge x,mem_disc.mp d,
    den_eq y,pad_nonneg y,pad_price y,den_ge y]

def coarseGate (z : E) := s.t^16 * gauge z
def gate (z : E) := pad (coarseGate z)

def floorT := s.t^1000
def priceUnit (z : E) := freq z 2 * floorT
def pole (z : E) := (m.h^2 * priceUnit z)⁻¹
def baseBeat (z : E) (n : Ang) :=
  (n 0 * freq z 0 + (n 0 + n 1 / s.L)*freq z 1) / priceUnit z
def ratio (z : E) (n : Ang) := baseBeat z n + n 2 / floorT

def second : Weights where
  pull z n := gate z * safe (ratio z n) * pole z
  keep z n := 1 - gate z * (ratio z n * safe (ratio z n))

theorem floorPos : 0 < floorT := pow_pos tp _
theorem floorPrice : ExactPrice (1000*α) floorT := by unfold floorT; zprice [tval]

theorem gate_price (z) : Price 0 (gate z) := pad_price _

theorem pull_inside (l : second.pull z n ≠ 0) : Inside 8 z := by
  have h : gate z ≠ 0 := by intro e; exact l (by simp [second,e])
  have a := pad_bound h
  unfold Inside
  unfold coarseGate at a
  zprice +sign [tval,a]

theorem Inner.gate_one (h : Inner z) : gate z = 1 := by
  have a := h.inside
  unfold Inside at a
  apply pad_one
  unfold coarseGate; zprice +sign [a,tval,ap]

namespace Disk
variable (h : Disk z)
include h

theorem cash : Price (1000*α) (priceUnit z) ∧ Low (1218*α) (priceUnit z) := by
  unfold priceUnit; zprice [h.f2.2,floorPrice,ap]

theorem cashNZ : priceUnit z ≠ 0 := h.cash.2.ne_zero

theorem ratio_beat (n) : ratio z n * priceUnit z = beat z n := by
  rw [ratio,baseBeat,beat_eq]
  have p := h.cashNZ
  have u : priceUnit z = freq z 2 * floorT := rfl
  kring +merge [u,p]

theorem near_resonance (c : Inner z) (k : second.keep z n ≠ 0) :
    Price (1000*α) (beat z n) := by
  have a : Price 0 (ratio z n) := by
    by_contra t
    exact k (by simp [second,c.gate_one,safe_inv t])
  rw [← h.ratio_beat]; zprice [a,h.cash.1]

theorem symbol_eq (n) :
    second.keep z n = 1 - (n ⬝ᵥ velocity z) * second.pull z n := by
  rw [velocity_pair,← h.ratio_beat]
  simp only [second,pole]
  kring [h.cashNZ,hval.ne_zero]

theorem symbol_price (n) :
    Price (-secondary.w z - width) (second.pull z n) ∧ Price (-width) (second.keep z n) := by
  rw [show secondary.w z = 2*cost from rfl]
  simp only [second,pole,width]
  zprice [h.cash.2,hval,safe_price (ratio z n),gate_price z,ap]

theorem cash_fair : FairZ (10^71*α) z priceUnit :=
  ((h.freq_fair.apply 2).mul (.const₀ (floorPrice.price.mono (by linarith [ap])))).mono
    (by linarith [ap])

theorem symbol_hol (b : Band (face n)) :
    Hol (fun y => second.both y n) (disc rim z) := by
  have r : 10^80*α ≤ rim := by unfold rim; linarith [ap]
  have lip {F : E → K} (k : FairZ (10^80*α) z F) :
      MapsTo F (disc rim z) (disc 0 (F z)) :=
    fun _ d => (k.high_sub (disc_anti r d) (mem_disc.mp d)).mono (by unfold rim; linarith [ap])
  have g : Hol gate (disc rim z) := by
    have t : FairZ (10^80*α) z coarseGate :=
      ((FairZ.const₀ (show Price 0 (s.t^16) by zprice [tval,ap])).mul h.gauge_fair).mono
        (show _ ≤ 10^80*α by linarith [ap])
    exact (pad_hol _).comp (t.mono r).hol (lip t)
  have p : Hol pole (disc rim z) := by
    rw [show pole = _ from funext fun _ => mul_inv _ _]
    exact (Hol.const _).mul ((h.cash_fair.inv h.cash.2).mono (by linarith [ap])).hol
  have c : Price 0 (n 0) := b.charge.price
  have o : Price 0 (n 1) := b.offset
  have d : Price 0 (n 0+n 1/s.L) := by zprice [c,o,lval,ap]
  have e : FairZ (10^80*α) z (fun y => baseBeat y n) :=
    ((((FairZ.const₀ c).mul (h.freq_fair.apply 0)).plus
      ((FairZ.const₀ d).mul (h.freq_fair.apply 1))).div h.cash_fair h.cash.2).mono
        (by linarith [ap])
  have v : Hol (fun y => ratio y n) (disc rim z) := (e.mono r).hol.add (.const _)
  have a : Hol (fun y => safe (ratio y n)) (disc rim z) :=
    (safe_hol (ratio z n)).comp v (fun y dy => mem_disc.mpr (by
      rw [ratio,ratio,add_sub_add_right_eq_sub]
      exact lip e dy))
  exact ((g.mul a).mul p).pair ((Hol.const _).sub (g.mul (v.mul a)))

end Disk

theorem freq_lift : LiftsOn freq secondary.U :=
  tone_lift.comp (.pair (j_clear.lifts.mono (fun _ h => Disk.here h))
    (action.point.lifts.mono (fun _ h => Disk.Ppos h))) (fun _ h => Disk.zone h)

theorem symbol_lift : LiftsOn (uncurry second.both) (secondary.U ×ˢ gridZ.set) := by
  have g : LiftsOn gate secondary.U := pad_lift.comp
    ((LiftsOn.const _).mul (gauge_lift.mono fun _ h => Disk.strip h)) (fun _ _ => trivial)
  have c : LiftsOn priceUnit secondary.U := (freq_lift.apply _).mul (.const _)
  have p : LiftsOn pole secondary.U := ((LiftsOn.const _).mul c).inv
    (fun _ h => mul_ne_zero (pow_ne_zero _ hval.ne_zero) (Disk.cashNZ h))
  have r : LiftsOn (fun p => ratio p.1 p.2) (secondary.U ×ˢ gridZ.set) := by
    unfold ratio baseBeat
    have t (i) := leftLift (freq_lift.apply i)
    zmove [leftLift c,t 0,t 1]
    exact fun _ h => Disk.cashNZ h.1
  have a := safe_lift.comp r (fun _ _ => trivial)
  exact (((leftLift g).mul a).mul (leftLift p)).pair
    ((LiftsOn.const _).sub ((leftLift g).mul (r.mul a)))

theorem symbol_invariant (g : gauge y = gauge z) (q : freq y = freq z) (n) :
    second.both y n = second.both z n := by
  simp [Weights.both,second,pole,ratio,baseBeat,priceUnit,q,gate,coarseGate,g]

theorem Same.symbol (k : Same z y) : ∀ n, second.both y n = second.both z n :=
  symbol_invariant k.gauge_eq (by rw [freq,k.dot_eq,freq])

theorem second_safe : second.Safe secondary wheel velocity width where
  act z _ a := (act_same z a).symbol
  spin _ h a := symbol_invariant (wheel_gauge (Disk.Ppos h) a) (Disk.freq_wheel h a)
  zoom z _ _ l := (zoom_same z l.1.ne').symbol
  symm z _ n := by
    have k : ratio z (-n) = -ratio z n := by
      simp only [ratio,baseBeat,Pi.neg_apply]; kring
    simp [second,k,safe_neg]
  lifts := symbol_lift
  pass _ k _ h n i l := ⟨(Disk.symbol_hol h (k.band h i l)).mono (fun _ => Linked.plain),
    (Disk.symbol_price h n).1,(Disk.symbol_price h n).2,Disk.symbol_eq h n⟩

/-! ## Second reduction -/

theorem restrict_gold (l : Gold primary f)
    (k : ∀ z, Disk z → ∀ n, CartInt n → mode s.act f n z ≠ 0 → n ∈ secondary.allow z) :
    Gold secondary f where
  lifts := l.lifts.mono fun _ => Disk.here
  bound := l.bound.imp (fun _ g _ h => g _ (Disk.here h))
  hol _ h := (l.hol (Disk.here h)).mono (fun _ d =>
    Close.disc ((Linked.plain d).mono (by unfold rim; linarith [ap])))
  deck _ h := l.deck (Disk.here h)
  quiet _ h _ i b := by_contra fun w => b (k _ h _ i w)
  zoom _ _ h := l.zoom (Disk.here h)

theorem Disk.weight (h : Disk z) : secondary.w z ≤ primary.w z := by
  have a : Price 0 (span z) := by
    unfold span gapSq B
    zprice [fenceVal,h.near,h.kprice,h.here.coeffWarm.unit,τval,ap]
  change 2*cost ≤ 2*cost + 2*g z
  zprice [a,h.here.span_val]

theorem restrict_paid {p q} (l : Paid primary p f) (s : q ≤ p) :
    Paid secondary q f := fun _ h =>
  (l _ (Disk.here h)).mono (add_le_add (Disk.weight h) s)

theorem second_bill : Bill secondary (-width) m.H₀ where
  toGold := restrict_gold base_bill.toGold (fun z h n i l => by
    by_cases e : n = 0
    · rw [e]; exact secondary.zero h
    · exact (l (constant_mode i e (Hact z))).elim)
  paid := restrict_paid base_bill.paid (by
    change -width ≤ -(1000*α); unfold width; linarith [ap])

namespace PhaseOne
variable (k : PhaseOne)

theorem inBand (h : Here z) (i : CartInt n) (l : mode s.act k.H₁ n z ≠ 0) :
    n ∈ secondary.allow z := by
  refine ⟨(k.r.target.allow h i l).1,k.static_mode h i l,fun w => ?_⟩
  by_contra o
  obtain ⟨a,d,b⟩ := k.charged h i l o
  have p : Trim (j z) := d.high (by linarith [ap])
  have t := (Y_est p.pitch h.xpos ap.le (a.mono (by linarith [ap]))).1
  have e := rotor_Y p h.xpos (t.mono (by linarith [ap]))
  exact w (inside_iff.mpr ⟨d.mono (by linarith [ap]),
    (Price.pair (e ▸ t) b).mono (by linarith [ap])⟩)

theorem outer (h : Here z) (w : ¬ Core z) : ToricAt k.H₁ z := by
  refine k.r.target.toric h unz fun _ i l => ?_
  have a := k.inBand h i l
  exact ⟨a.2.2 (fun u => w u.core),a.2.1⟩

end PhaseOne

def grant := 10^170*α

structure PhaseTwo extends PhaseOne where
  S₂ : Fn
  H₂ : Fn
  r₂ : Result secondary wheel second (grant-10*width) m.H₀ H₁ S₂ H₂

theorem reductions {H} (l : m.Admits H) : ∃ k : PhaseTwo, k.H = H := by
  obtain ⟨k,e⟩ := first_reduction l
  have u : Gold secondary k.H₁ := restrict_gold k.r.target (fun _ h _ => k.inBand h.here)
  have v : Paid secondary grant (k.H₁-m.H₀) := restrict_paid k.r.error (by
    change 10^170*α ≤ 10^190*α-10*(1000*α); linarith [ap])
  have a : 100*width ≤ grant := by unfold width grant; linarith [ap]
  have b : α ≤ width := by unfold width; linarith [ap]
  obtain ⟨_,_,r⟩ := reduce (A:=secondary) a ap b second_bill (fun _ => Disk.H_wheel)
    u v secondary_rot second_safe secondary_detune
  exact ⟨⟨k,_,_,r⟩,e⟩

namespace PhaseTwo
variable (k : PhaseTwo) (h : Disk z)
include h

theorem active (nz : k.S₂ z ≠ 0) : Inside 8 z := by
  obtain ⟨_,i,l⟩ := secondary_rot.find k.r₂.gen.toGood h nz
  exact pull_inside (k.r₂.pull h i l)

theorem inner (c : Inner z) (i : CartInt n) (nz : n ≠ 0)
    (l : mode wheel k.H₂ n z ≠ 0) (a b t) :
    (sheet a b t).Resonance s n z :=
  have d := k.r₂.target.band h i l
  h.resonance a b t i nz d.charge d.offset (h.near_resonance c (k.r₂.keep h i nz l))

end PhaseTwo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver
