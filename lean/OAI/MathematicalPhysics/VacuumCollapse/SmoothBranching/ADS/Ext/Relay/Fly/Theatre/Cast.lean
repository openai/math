module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Theatre.Lamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.RGeometryGlideCounterPilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Quay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver

/-!
# Camera: geometry and circuit

Completes the camera used for glider connectors of ADS `rgeo`.

* Fit the standing geometry to the cutoffs.
* In stationary chart coordinates encode/decode a shot on a leg,
  simply running the glider back to its hinge. This gives all the
  algebraic circuit and reversal rules.
* For Lipschitz estimates, note the stationary velocity depends
  only on pitch and angle. Comparing two stationary arcs for the
  same duration, velocity differences are controlled directly
  by initial separation: no need for a Gronwall loss.
* Budget surpluses in the annular regularity easily give all
  qualitative and quantitative smoothness of this encoding.

We can then use `Lamp` to produce the film.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Theatre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped KSolve Ultra.Auction

open ZoomCalc Geod DSL T.Glide Ultra
open ZoomCalc.Cart (size)
open Filter Set
open scoped Matrix ZoomCalc.Fast

variable [Zoom]

lemma mag_inv {m : T.Magnitude} {w} (h : m.Valid w) (n : ℕ) :
    m.pow (-(n:ℝ)) = (m.pow 1 ^ n)⁻¹ := by
  have p : m.pow n = m.pow 1 ^ n := by
    induction n with
    | zero => simp [h.zero]
    | succ n ih => rw [Nat.cast_succ, h.add, ih, pow_succ]
  rw [← p]
  exact eq_inv_of_mul_eq_one_left (by rw [← h.add, neg_add_cancel, h.zero])

lemma reciprocal {x y : K} (hx : 0 < x) (h : 1/x ≤ y) : y⁻¹ ≤ x := by
  rw [one_div] at h
  simpa using (one_div_le_one_div_of_le (inv_pos.mpr hx) h)

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory]
variable {h : Hall K} {dw w : ℝ} {g : Background K} {m : Model} {e f : Bool}

local notation "tabs" => Table.of h
local notation "A" => h.ann

attribute [local price_def] tax tip gap toll

/-! ## Standing hypotheses -/

structure Control (h : Hall K) (dw : ℝ) : Prop extends Rig h dw where
  speed {q} : q ∈ h.ann.band → size (h.ann.vel q) ≤ toll h
  gradient {q} : q ∈ h.ann.band → ∀ v, size v ≤ 1 →
    size (difZ h.ann.vel q v) ≤ toll h

def limitD : ℝ := min FlightTheory.threshold (min (1/2) (1/Cap.C))

omit [Zoom] in
lemma limit_pos : 0 < limitD :=
  lt_min FlightTheory.pos (lt_min (by norm_num) (one_div_pos.mpr
    (zero_lt_one.trans_le Cap.one_le)))

lemma control (hs : Station h dw limitD) : Control h dw := by
  obtain ⟨mag,r,w,hv,d_eq,_,_,echo⟩ := hs.data
  have reg := echo.regular
  have sm (x : ℝ) (hx : limitD ≤ x) :=
    hs.small.trans (K.real_strictMono.monotone hx)
  have dial : 0 < h.d ∧ h.d ≤ 0.5 := by
    refine ⟨d_eq ▸ hv.pos _, (sm (1/2) (min_le_of_right_le (min_le_left ..))).trans ?_⟩
    norm_num [map_ofNat]
  have M : major mag = (h.d ^ s 600)⁻¹ := by rw [major, mag_inv hv, d_eq]
  have mp : 0 < major mag := hv.pos _
  have cheap : major mag ≤ toll h := by rw [M]; ksolve (dial := dial) []
  have cap : Cap.limit ≤ h.d⁻¹ := by
    have c : 0 < Cap.limit :=
      zero_lt_one.trans_le (by simpa using K.real_strictMono.monotone Cap.one_le)
    have b := sm (1/Cap.C) (min_le_of_right_le (min_le_right ..))
    rw [map_div₀,map_one] at b
    rw [← one_div, le_div_iff₀ dial.1, mul_comm]
    exact (le_div_iff₀ c).mp b
  have dep := reciprocal mp echo.coarse.a.1
  have qr := Gulf.Quay.quarter reg
  refine {
    flights := ⟨sm _ (min_le_left ..), hs.main, hs.data⟩
    dial := dial
    near := ?_
    dep := dep.trans cheap
    len := ?_
    lo := fun k => by linarith only [(qr.offset k).1, pi_lt]
    hi := fun k => by linarith only [(qr.offset k).2, pi_lt]
    unique := ?_
    speed := ?_
    gradient := ?_ }
  · intro p hlt
    rw [Ann.x,abs_mul,abs_of_pos reg.a.pos] at hlt
    have diff : |p - (A).pdag| ≤ (A).near / 2 := by
      calc
        _ ≤ (A).a⁻¹ * (5 * tip h) := (le_inv_mul_iff₀ reg.a.pos).mpr hlt
        _ ≤ major mag * _ := mul_le_mul_of_nonneg_right dep
          ((mul_nonneg reg.a.pos.le (abs_nonneg _)).trans hlt)
        _ ≤ (1 / major mag) / 2 := by rw [M]; ksolve (dial := dial) []
        _ ≤ _ := by gcongr; exact echo.coarse.near.1
    unfold Spine.Near
    linarith only [abs_sub_le p (A).pdag (A).p₀, diff, reg.pdag, reg.near.pos, reg.quiet_small]
  · rw [div_eq_mul_inv]
    apply (mul_le_mul_of_nonneg_left (reciprocal mp echo.coarse.len.1)
      (by norm_num : (0:K) ≤ 100)).trans
    rw [M]; ksolve (dial := dial) []
  · intro k k' θ θ' hm hm' ht
    simp only [margin,left,right,lt_min_iff,mul_pos_iff_of_pos_left reg.a.pos,sub_pos] at hm hm'
    obtain ⟨b,s⟩ := qr.unique (l' := k') ht hm
      (by rw [sub_sub_cancel]; exact ⟨hm'.1.le,hm'.2.le⟩)
    exact ⟨b,sub_eq_zero.mp s⟩
  · intro q hq
    apply (echo.slim.vel hq).trans
    apply cap.trans
    exact inv_anti₀ (pow_pos dial.1 _) (pow_le_of_le_one dial.1.le
      (dial.2.trans (by norm_num)) (s_pos (by decide)).ne')
  · intro q hq v hv
    have hd := echo.slim.der_vel q hq 1 (by decide) (by decide) (fun _ => v) (fun _ => hv)
    simp only [iterZ_succ,iterZ_zero] at hd
    exact hd.trans cheap

/-! ## Stationary circuit -/

def source (h : Hall K) (m : Model) (e : Bool) :=
  (Table.of h m).origin h.ann e (m.leg e).hinge

def rewind (h : Hall K) (k : Leg) (q : K4) :=
  h.ann.advance (q,k.hinge - q 3)

local notation "cast" => Table.view h m (tabs m) e
local notation "entry" => Table.entry h m (tabs m) e
local notation "B" => h.ann.toSpine

lemma cast_eq (a) : cast a = view h (m.leg e) (route h m e a) := by
  unfold Table.view view
  apply congrArg (View.mk _)
  rw [mul_comm (A).a (_ + _)]
  rfl

namespace Control

variable (z : Control h dw) {a b : Coord K} {x y q q' : K4}
include z

lemma window_near {k} (hq : Window h k x q) : (B).Near (q 2) :=
  z.near (by rw [z.level_eq hq]; exact hq.scene.trans (by linarith only [z.tip_pos]))

lemma route_eq (ha : Base h a.1) (m e) :
    route h m e a = (B).advance (source h m e a.1, Wing.sign e * a.2) := by
  have hs : (B).Near (source h m e a.1 2) := z.near ha
  ext i; fin_cases i
  · rfl
  · rfl
  · exact (z.reg.advance_p hs _).symm
  · exact (z.reg.advance_s hs _).symm

lemma bend_formula (k : Leg) (q : K4) (θ : K) :
    (view h k q).bend A ((A).a * θ) =
      view h k (let u := (B).advance (q,θ - q 3); ![u 0,u 1,q 2,θ]) := by
  have y : ((A).a * θ - (view h k q).Y) / (A).a = θ - q 3 := by
    change (_ - q 3 * (A).a) / (A).a = _
    rw [mul_comm (q 3), ← mul_sub, mul_div_cancel_left₀ _ z.a_ne]
  have p : (A).atDepth (view h k q).x = q 2 := (A).atDepth_x z.a_ne _
  have u : (A).pocket (view h k q).q = q := z.of_view ..
  simp only [View.bend,p,u,y]
  apply congrArg (View.mk _)
  rw [mul_comm (A).a θ]
  rfl

lemma bend_eq (hq : (B).Near (q 2)) (k : Leg) (θ : K) :
    (view h k q).bend A ((A).a * θ) =
      view h k ((B).advance (q, θ - q 3)) := by
  rw [z.bend_formula]
  apply congrArg (view h k)
  ext i; fin_cases i
  · rfl
  · rfl
  · exact (z.reg.advance_p hq _).symm
  · change θ = (B).advance _ 3
    rw [z.reg.advance_s hq,add_sub_cancel]

lemma cue_eq (m e) (q : K4) :
    cue h m e q =
      (![Wing.sign e * rewind h (m.leg e) q 1 - (tabs m).shiftZ ((A).x (q 2)),
         Wing.sign e * rewind h (m.leg e) q 0 - (tabs m).shiftT ((A).x (q 2)),
         -(q 2)],
       Wing.sign e * (q 3 - (m.leg e).hinge)) := by
  have p (q) : (A).pocket (view h (m.leg e) q).q = q := z.of_view ..
  have y : (view h (m.leg e) q).Y / (A).a = q 3 := mul_div_cancel_right₀ _ z.a_ne
  simp only [cue,Table.entry,z.bend_formula,p,elapsed,y]
  rfl

lemma cue_level (m e) (q) :
    level A (cue h m e q).1 = (A).x (q 2) := by
  rw [z.cue_eq]
  change (A).x (- -(q 2)) = _
  rw [neg_neg]

lemma cue_time (m e) (q) :
    Wing.sign e * (cue h m e q).2 = q 3 - (m.leg e).hinge := by
  rw [z.cue_eq]; dsimp only
  rw [← mul_assoc,sign_sq,one_mul]

lemma source_cue (hq : (B).Near (q 2)) (m e) :
    source h m e (cue h m e q).1 = rewind h (m.leg e) q := by
  unfold source Table.origin
  rw [z.cue_level,z.cue_eq]
  ext i
  fin_cases i <;> simp [← mul_assoc,sign_sq,rewind,z.reg.advance_p hq,z.reg.advance_s hq]

lemma circle_cue (hq : Window h (m.leg e) x q) :
    cue h m e q ∈ circle h := by
  constructor
  · rw [z.cue_level,z.level_eq hq]
    exact hq.scene
  · rw [z.cue_eq]; dsimp only
    rw [abs_mul,sign_abs,one_mul]
    exact hq.angle.trans (by norm_num)

lemma route_cue (hq : Window h (m.leg e) x q) :
    route h m e (cue h m e q) = q := by
  have hn := z.window_near hq
  rw [z.route_eq (z.base (z.circle_cue hq).1),z.source_cue hn,z.cue_time,
      rewind, ← z.reg.advance_add hn, sub_add_sub_cancel, sub_self, z.reg.advance_zero hn]

lemma rewind_route (ha : Base h a.1) (m e) :
    rewind h (m.leg e) (route h m e a) = source h m e a.1 := by
  have hn : (B).Near (source h m e a.1 2) := z.near ha
  unfold rewind
  rw [show route h m e a 3 = (m.leg e).hinge + Wing.sign e * a.2 by rfl,
    sub_add_cancel_left, z.route_eq ha, ← z.reg.advance_add hn, add_neg_cancel,
    z.reg.advance_zero hn]

lemma cue_route (ha : Base h a.1) (m e) :
    cue h m e (route h m e a) = a := by
  rw [z.cue_eq,z.rewind_route ha,
      show route h m e a 3 = (m.leg e).hinge + Wing.sign e * a.2 by rfl,
      show route h m e a 2 = -(a.1 2) by rfl]
  apply Prod.ext
  · ext i; fin_cases i <;> simp [source,Table.origin,← mul_assoc,sign_sq,level]
  · simp [← mul_assoc,sign_sq]

lemma cast_base (ha : (cast a).Span h) : Base h a.1 :=
  ha.1.trans (by linarith only [z.tip_pos])

lemma span_lift {v : View} (hv : v.Span h) (leg : v.leg = m.leg e) :
    Window h (m.leg e) (v.cart A) (ofView h v) := by
  rw [← leg]
  exact z.span_window hv

lemma viewed {v : View} (leg : v.leg = m.leg e) :
    view h (m.leg e) (ofView h v) = v := by rw [← leg,z.view_back]

lemma entry_eq {v : View} (leg : v.leg = m.leg e) :
    entry v = cue h m e ((A).pocket v.q) :=
  congrArg (Table.entry h m (tabs m) e) (z.viewed leg).symm

lemma cast_entry {v : View} (hv : v.Span h) (leg : v.leg = m.leg e) :
    cast (entry v) = v := by
  rw [cast_eq,z.entry_eq leg]
  exact (congrArg (view h _) (z.route_cue (z.span_lift hv leg))).trans (z.viewed leg)

lemma entry_cast (ha : (cast a).Span h) : entry (cast a) = a := by
  rw [cast_eq]
  exact z.cue_route (z.cast_base ha) _ _

lemma bend (ha : (cast a).Span h) (t) :
    cast (a.1,t) = (cast a).bend A (cast (a.1,t)).Y := by
  have hb := z.cast_base ha
  have hn : (B).Near (source h m e a.1 2) := z.near hb
  have hr : (B).Near (route h m e a 2) := hn
  rw [show (cast (a.1,t)).Y = (A).a * ((m.leg e).hinge + Wing.sign e * t) by rfl,
      cast_eq,cast_eq,z.bend_eq hr,
      show route h m e a 3 = (m.leg e).hinge + Wing.sign e * a.2 by rfl,
      add_sub_add_left_eq_sub,z.route_eq (a := (a.1,t)) hb,z.route_eq hb,
      ← z.reg.advance_add hn,add_sub_cancel]

lemma swap (hef : m.leg f = m.leg e) (ha : (cast a).Span h) :
    Table.view h m (tabs m) f (relabel e f a) = cast a := by
  have hb := z.cast_base ha
  let b := relabel e f a
  have hb' : Base h b.1 := hb
  have hs : source h m f b.1 = source h m e a.1 := by
    apply sub_eq_zero.mp
    unfold source
    rw [z.src_diff hef a.1 b.1 rfl]
    simp [b,relabel,ratio]
  have ht : Wing.sign f * b.2 = Wing.sign e * a.2 := by
    change Wing.sign f * (ratio e f * _) = _
    rw [← mul_assoc,ratio_right]
  rw [cast_eq,cast_eq,z.route_eq hb',z.route_eq hb,hs,ht,hef]

lemma advance_deck (hq : (B).Near (q 2)) (hd : Deck (q' - q)) (t) :
    Deck ((B).advance (q',t) - (B).advance (q,t)) := by
  have ev := z.reg.advance_deck hq t hd
  rw [add_sub_cancel] at ev
  rwa [ev,add_sub_cancel_left]

lemma deck_cue (hef : m.leg f = m.leg e)
    (hq : Window h (m.leg e) x q) (hq' : Window h (m.leg f) x q') (hs : q 3 = q' 3) :
    Across (ratio e f) (cue h m e q).1 (cue h m f q').1 ∧
      (cue h m f q').2 = ratio e f * (cue h m e q).2 := by
  constructor
  · apply (z.src_deck hef ..).mp
    change Deck (source h m f _ - source h m e _)
    rw [z.source_cue (z.window_near hq'),z.source_cue (z.window_near hq),hef,
        rewind,rewind,hs]
    exact z.advance_deck (z.window_near hq) (z.deck hq' hq) _
  · rw [z.cue_eq,z.cue_eq]; dsimp only
    rw [← mul_assoc,ratio_left,hef,hs]

lemma cast_deck (ha : (cast a).Span h) (hb : (cast b).Span h) :
    (cast a).cart A = (cast b).cart A ↔
      a.1 2 = b.1 2 ∧ a.1 1 = b.1 1 ∧ a.2 = b.2 ∧ Turn (a.1 0 - b.1 0) := by
  have ba := z.cast_base ha
  have bb := z.cast_base hb
  constructor
  · intro he
    have wa := z.span_lift ha (show (cast a).leg = m.leg e from rfl)
    have wb := z.span_lift hb (show (cast b).leg = m.leg e from rfl)
    rw [he] at wa
    have hs : ofView h (cast b) 3 = ofView h (cast a) 3 :=
      congrArg (· / (A).a) (z.rules.uniq hb ha he.symm).2.2
    obtain ⟨hc,ht⟩ := z.deck_cue rfl wb wa hs
    rw [cast_eq,cast_eq,z.of_view,z.of_view,z.cue_route ba,z.cue_route bb,
      ratio,sign_sq] at hc ht
    simp only [Across,one_mul] at hc ht
    exact ⟨hc.1,hc.2.1,ht,hc.2.2⟩
  · rintro ⟨hp,hl,ht,hz⟩
    rw [cast_eq,cast_eq,z.view_cart,z.view_cart]
    apply (z.reg.chart_eq (show route h m e a ∈ (A).band from z.wide ba)
      (show route h m e b ∈ (A).band from z.wide bb)).mpr
    rw [z.route_eq ba,z.route_eq bb,ht]
    apply z.advance_deck (q := source h m e b.1) (z.near bb)
    apply (z.src_deck rfl ..).mpr
    rw [ratio,sign_sq,Across,one_mul,one_mul]
    exact ⟨hp,hl,hz⟩

end Control

/-! ## Rendering the encoding -/

def advanceRaw (b : Spine ℝ) (q : Vec4 ℝ) (t : ℝ) :=
  let p := q 2
  b.gauss p (b.ungauss p q + t • ![b.τ p,b.dz p,0,1])

def decoder : Decoder := fun r P m e q =>
  let c := hingeRaw (m.leg e)
  let v := advanceRaw r.ann.toSpine q (c - q 3)
  let x := r.ann.x (q 2)
  (![Wing.sign e * v 1 - P.shiftZ x, Wing.sign e * v 0 - P.shiftT x, -(q 2)],
   Wing.sign e * (q 3 - c))

omit [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] in
lemma advance_reads {b : Spine K} {r : Hy (Spine ℝ)}
    (reg : b.Regular w) (link : b.Link r)
    {q : K4} (hq : b.Near (q 2)) {t} {q' : Hy (Vec4 ℝ)} {t' : Hy ℝ}
    (rq : Reads q q') (rt : Reads t t') :
    Reads (b.advance (q,t)) (advanceRaw r q' t') := by
  have hu : (q 2,q) ∈ b.udom := ⟨hq, by simpa using reg.near.pos⟩
  have n : b.ungauss (q 2) q 2 = 0 := by simpa using reg.ungauss_n hu
  have hd : (q 2,b.ungauss (q 2) q + t • b.drift (q 2)) ∈ b.gdom :=
    ⟨hq, by simpa [n,Spine.drift] using reg.near.pos⟩
  have p := rq.apply 2
  have rd : Reads (b.drift (q 2)) (![r.τ (q' 2),r.dz (q' 2),0,1]) := by
    have hp : q 2 ∈ b.pitches := reg.near_wide hq
    rw [reads_pi_iff]; intro i; fin_cases i
    · exact link.τ hp p
    · exact link.dz hp p
    · exact .zero
    · exact .one
  exact link.gauss hd (p.pair ((link.ungauss hu (p.pair rq)).add (rt.smul rd)))

namespace Control

variable (z : Control h dw) {x y q q' : K4}
include z

lemma read_cue (hq : Window h (m.leg e) x q)
    {r : Hy (Hall ℝ)} (link : (A).Link r.ann)
    {P : Hy (Table ℝ)} (tab : Table.Link h (tabs m) P)
    {q' : Hy (Vec4 ℝ)} (rq : Reads q q') :
    Reads (cue h m e q) (decoder r P m e q') := by
  have lv : Reads ((A).x (q 2)) (r.ann.x (q' 2)) := link.a.mul ((rq.apply 2).sub link.pdag)
  have c := hinge_reads (m.leg e)
  have v := advance_reads z.reg.toRegular link.toLink (z.window_near hq) rq
    (c.sub (rq.apply 3))
  have rs : Reads (Wing.sign e : K) (Wing.sign e) := by
    cases e
    · exact .one
    · exact Reads.one.neg
  rw [z.cue_eq]
  refine Reads.pair ?_ (rs.mul ((rq.apply 3).sub c))
  apply reads_pi_iff.mpr; intro i; fin_cases i
  · exact (rs.mul (v.apply 1)).sub (tab.shiftZ trivial lv)
  · exact (rs.mul (v.apply 0)).sub (tab.shiftT trivial lv)
  · exact (rq.apply 2).neg

lemma advance_lifts :
    LiftsOn (B).advance {a | (B).Near (a.1 2)} := by
  obtain ⟨r,_,link⟩ := z.raw_exists
  exact ⟨Function.uncurry (advanceRaw r.ann.toSpine),
    fun _ ha _ ra => advance_reads z.reg.toRegular link.toLink ha ra.fst ra.snd⟩

lemma advance_curve_lifts (hq : (B).Near (q 2)) :
    Lifts (fun t => (B).advance (q,t)) :=
  z.advance_lifts.comp ((LiftsOn.const q).pair .id) (fun _ _ => hq)

end Control

/-! ## Secants -/

section
omit [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory]
variable [GenericTheory] [IntegrationTheory]
    {U R : Type} [AddCommGroup U] [Module K U] [Prices U] [Arcs U] [Cart U]
    [Reps U R] [AddCommGroup R] [Module ℝ R] [RepsCart U R]

lemma chord {f : K → U} {c : K} (hc : 0 ≤ c) (lf : Lifts f)
    (hd : ∀ t, ∃ v, HasDifZ f t 1 v ∧ size v ≤ c) (x y) :
    size (f x - f y) ≤ c * |x-y| := by
  rw [mul_comm]
  refine Opens.segment lf (fun _ _ => trivial) (mul_nonneg (abs_nonneg _) hc) ?_
  intro t _
  obtain ⟨v,d,e⟩ := hd t
  refine ⟨(x-y) • v, by simpa using d.dir_smul (x-y), ?_⟩
  rw [Cart.size_smul]
  exact mul_le_mul_of_nonneg_left e (abs_nonneg _)

end

namespace Control

variable (z : Control h dw) {x y q q' : K4}
include z

section
variable [ArcTheory] [GenericTheory] [IntegrationTheory]

lemma vel_lip (hq : q ∈ (B).band) (hq' : q' ∈ (B).band) :
    size ((B).vel q - (B).vel q') ≤ toll h * size (q-q') := by
  refine secant z.toll_pos.le ?_ ?_ (fun x hx => z.gradient hx) ?_
  · exact z.reg.k_reg.lifts.comp (f := fun x : K4 => (x 2,x 3))
      ((LiftsOn.id.apply 2).pair (LiftsOn.id.apply 3)) (fun _ hx => hx)
  · intro x hx
    have hk : HolAt (Function.uncurry (B).k) (x 2,x 3) :=
      ⟨_,z.reg.k_reg.hol _ hx⟩
    exact hk.comp (x := x) (f := fun y : K4 => (y 2,y 3))
      ((HolAt.id.apply 2).pair (HolAt.id.apply 3))
  · intro t ht
    change |q' 2 + t • (q 2 - q' 2) - (B).p₀| < _
    have c := (convex_Ioo _ _).add_smul_sub_mem (abs_lt.mp hq') (abs_lt.mp hq) ht
    rw [sub_sub_sub_cancel_right] at c
    rw [add_sub_right_comm]
    exact abs_lt.mpr c

lemma common_time (hq : (B).Near (q 2)) (hq' : (B).Near (q' 2)) (t) :
    size (((B).advance (q,t) - (B).advance (q',t)) - (q-q')) ≤
      toll h * size (q-q') * |t| := by
  let f (u : K) := (B).advance (q,u) - (B).advance (q',u)
  have init : f 0 = q-q' := by
    simp only [f,z.reg.advance_zero hq,z.reg.advance_zero hq']
  suffices size (f t - f 0) ≤ toll h * size (q-q') * |t-0| by rwa [init,sub_zero] at this
  refine chord (mul_nonneg z.toll_pos.le (Cart.size_nonneg _))
    ((z.advance_curve_lifts hq).sub (z.advance_curve_lifts hq')) ?_ t 0
  intro u
  refine ⟨_,(z.reg.advance_curve hq u).sub (z.reg.advance_curve hq' u), ?_⟩
  let v : K4 := ![0,0,0,u]
  have same {r : K4} (hr : (B).Near (r 2)) :
      (B).vel ((B).advance (r,u)) = (B).vel (r+v) := by
    simp [Spine.vel,z.reg.advance_p hr,z.reg.advance_s hr,v]
  have band {r : K4} (hr : (B).Near (r 2)) : r + v ∈ (B).band := by
    change (B).Wide (r 2 + 0); rw [add_zero]
    exact z.reg.near_wide hr
  rw [same hq,same hq']
  simpa only [add_sub_add_right_eq_sub] using z.vel_lip (band hq) (band hq')

lemma extra_time (hq : (B).Near (q 2)) (t u) :
    size ((B).advance (q,t) - (B).advance (q,u)) ≤ toll h * |t-u| := by
  refine chord z.toll_pos.le (z.advance_curve_lifts hq) ?_ t u
  intro v
  refine ⟨_,z.reg.advance_curve hq v,z.speed ?_⟩
  change (B).Wide ((B).advance _ 2)
  rw [z.reg.advance_p hq]
  exact z.reg.near_wide hq

lemma advance_diff (hq : (B).Near (q 2)) (hq' : (B).Near (q' 2)) (t u) :
    size ((B).advance (q,t) - (B).advance (q',u)) ≤
      toll h * size (q-q') * |t| + size (q-q') + toll h * |t-u| := by
  have r : size ((B).advance (q,t) - (B).advance (q',t)) ≤
      toll h * size (q-q') * |t| + size (q-q') := by
    have h := (Cart.size_add_le _ (q-q')).trans (add_le_add (z.common_time hq hq' t) le_rfl)
    simpa only [sub_add_cancel] using h
  have h := (Cart.size_add_le _ _).trans (add_le_add r (z.extra_time hq' t u))
  simpa only [sub_add_sub_cancel] using h

lemma rewind_lip {k : Leg} (hq : Window h k x q) (hq' : Window h k y q') :
    size (rewind h k q - rewind h k q') ≤ (5 * toll h + 1) * size (q-q') := by
  apply (z.advance_diff (z.window_near hq) (z.window_near hq') _ _).trans
  rw [sub_sub_sub_cancel_left, abs_sub_comm (q' 3), abs_sub_comm k.hinge]
  calc
    _ ≤ toll h * size (q-q') * 4 + size (q-q') + toll h * size (q-q') :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hq.angle
        (mul_nonneg z.toll_pos.le (Cart.size_nonneg _))) le_rfl)
        (mul_le_mul_of_nonneg_left (apply_size (q-q') 3) z.toll_pos.le)
    _ = _ := by ring

lemma moves_lip (m x y) :
    size ((tabs m).moves x - (tabs m).moves y) ≤ toll h * |x-y| := by
  refine chord z.toll_pos.le (z.op m).clipped.shifts.lifts (fun t => ?_) _ _
  have hol : HolAt (tabs m).moves t := ⟨_, (z.op m).clipped.shifts.hol t⟩
  exact ⟨_, hol.hasDifZ _, (z.op m).clipped.speed t⟩

lemma cue_sharp (hq : Window h (m.leg e) x q) (hq' : Window h (m.leg e) y q') :
    size (cue h m e q - cue h m e q') ≤ (6 * toll h + 1) * size (q-q') := by
  have depth : |(A).x (q 2) - (A).x (q' 2)| ≤ size (q-q') := by
    rw [Ann.x,Ann.x,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos z.a_pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) z.reg.a_le).trans (apply_size (q-q') 2)
  let dm := (tabs m).moves ((A).x (q 2)) - (tabs m).moves ((A).x (q' 2))
  have bound : size dm ≤ toll h * size (q-q') :=
    (z.moves_lip m _ _).trans (mul_le_mul_of_nonneg_left depth z.toll_pos.le)
  have mixed (i) (a b) (hab : |a-b| ≤ size dm) :
      |(Wing.sign e * rewind h (m.leg e) q i - a) -
        (Wing.sign e * rewind h (m.leg e) q' i - b)| ≤ (6 * toll h + 1) * size (q-q') := by
    rw [sub_sub_sub_comm,← mul_sub]
    apply (abs_sub _ _).trans
    rw [abs_mul,sign_abs,one_mul]
    apply (add_le_add ((apply_size _ i).trans (z.rewind_lip hq hq')) (hab.trans bound)).trans_eq
    ring
  have pure (i) : |q i - q' i| ≤ (6 * toll h + 1) * size (q-q') :=
    (apply_size (q-q') i).trans (le_mul_of_one_le_left (Cart.size_nonneg _)
      (by linarith only [z.toll_pos]))
  rw [z.cue_eq,z.cue_eq]
  apply prod_size
  · apply vec_size
    intro i; fin_cases i
    · apply mixed 1
      change |dm.2.1| ≤ _
      rw [← Cart.size_k]; exact (first_size _).trans (last_size dm)
    · apply mixed 0
      change |dm.1| ≤ _
      rw [← Cart.size_k]; exact first_size dm
    · change |-(q 2) - -(q' 2)| ≤ _
      rw [neg_sub_neg,abs_sub_comm]
      exact pure 2
  · simp only [Prod.snd_sub,Cart.size_k]
    rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,sign_abs,one_mul]
    exact pure 3

lemma lip_cue (hq : Window h (m.leg e) x q) (hq' : Window h (m.leg e) y q') :
    size (cue h m e q - cue h m e q') ≤ tax h * size (q-q') := by
  apply (z.cue_sharp hq hq').trans
  apply mul_le_mul_of_nonneg_right _ (Cart.size_nonneg _)
  ksolve (dial := z.dial) []

end

lemma red_le : (A).red ≤ 2 := by
  rw [z.reg.red]
  nlinarith only [K.sq_sqrt (by norm_num : (0:K) ≤ 3)]

lemma unit_le : (A).pocketUnit ≤ toll h := by
  rw [Spine.pocketUnit, div_eq_inv_mul]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr z.a_pos.le)
    (z.reg.len_small.le.trans (by norm_num))).trans z.dep

lemma unit_red : (A).pocketUnit * (A).red ≤ toll h := by
  rw [Spine.pocketUnit, div_eq_inv_mul, mul_assoc]
  have u : (A).len * (A).red ≤ 1 :=
    (mul_le_mul z.reg.len_small.le z.red_le z.reg.red_pos.le (by norm_num)).trans (by norm_num)
  exact (mul_le_of_le_one_right (inv_nonneg.mpr z.a_pos.le) u).trans z.dep

lemma pocket_lip [GenericAPI.SizeTheory] (u v : K4) :
    size ((A).pocket u - (A).pocket v) ≤ toll h * size (u-v) := by
  rw [mul_comm]
  have bound (i) {c} (hc : 0 ≤ c) (le : c ≤ toll h) :
      |(u i - v i) * c| ≤ size (u-v) * toll h := by
    rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_mul (apply_size (u-v) i) le hc (Cart.size_nonneg _)
  apply vec_size
  intro i
  fin_cases i <;> simp [Ann.pocket,Ann.atDepth,div_eq_mul_inv,mul_assoc] <;> rw [← sub_mul]
  · exact bound 0 (mul_nonneg z.reg.pocketUnit_pos.le z.reg.red_pos.le) z.unit_red
  · exact bound 1 (mul_nonneg z.reg.pocketUnit_pos.le (by norm_num))
      ((mul_le_of_le_one_right z.reg.pocketUnit_pos.le (by norm_num)).trans z.unit_le)
  · exact bound 2 (inv_nonneg.mpr z.a_pos.le) z.dep
  · exact bound 3 (inv_nonneg.mpr z.a_pos.le) z.dep

lemma entry_lip [ArcTheory] [GenericTheory] [IntegrationTheory]
    {u v : View} (hu : u.Span h) (hv : v.Span h) (lu : u.leg = m.leg e) (lv : v.leg = m.leg e) :
    size (entry u - entry v) ≤ tax h * size (u.q-v.q) := by
  rw [z.entry_eq lu, z.entry_eq lv]
  apply (z.cue_sharp (z.span_lift hu lu) (z.span_lift hv lv)).trans
  have pos : 0 ≤ 6 * toll h + 1 := by linarith only [z.toll_pos]
  apply (mul_le_mul_of_nonneg_left (z.pocket_lip _ _) pos).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Cart.size_nonneg _)
  ksolve (dial := z.dial) []

/-! ## Smoothness -/

variable [ArcTheory]

lemma hol_rewind {k} (hq : Window h k x q) :
    Hol (rewind h k) (disc (fare dw) q) := by
  let f (q : K4) := (q,k.hinge - q 3)
  have p : Price (-0) (k.hinge - q 3) := by
    rw [neg_zero]
    apply (Price.ofNat 4).of_abs_le
    rw [abs_sub_comm]
    exact hq.angle.trans (le_abs_self _)
  refine ((z.reg.advance_rate (le_refl 0)).hol (f q) ⟨z.window_near hq,p⟩).comp
    (f := f) (.pair .id (.sub (.const _) (Hol.id.apply 3))) ?_
  intro r hr
  have hl : High (fare dw) (k.hinge - r 3 - (k.hinge - q 3)) := by
    rw [sub_sub_sub_cancel_left,← neg_sub]
    exact (High.apply hr 3).neg
  apply (High.pair hr hl).mono
  unfold fare
  rw [zero_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by price []) z.weight

omit [ArcTheory] in
lemma hol_moves (m q) :
    Hol (fun r : K4 => (tabs m).moves ((A).x (r 2))) (disc (fare dw) q) := by
  apply ((z.op m).clipped.shifts.hol ((A).x (q 2))).comp
    (.mul (.const _) ((Hol.id.apply 2).sub (.const _)))
  intro r hr
  change High _ ((A).x _ - _)
  rw [Ann.x,Ann.x,← mul_sub, sub_sub_sub_cancel_right]
  have p : Price 0 (A).a := Price.one.of_le z.a_pos.le z.reg.a_le
  simpa using p.mul_high (High.apply hr 2)

lemma hol_cue (hq : Window h (m.leg e) x q) :
    Hol (cue h m e) (disc (fare dw) q) := by
  have u := z.hol_rewind hq
  have v := z.hol_moves m q
  rw [funext (z.cue_eq m e)]
  refine Hol.pair ?_ (.mul (.const _) ((Hol.id.apply 3).sub (.const _)))
  apply hol_pi_iff.mpr
  intro i; fin_cases i
  · exact ((Hol.const (Wing.sign e : K)).mul (u.apply 1)).sub v.snd.fst
  · exact ((Hol.const (Wing.sign e : K)).mul (u.apply 0)).sub v.fst
  · exact (Hol.id.apply 2).neg

lemma entry_hol [GenericAPI.SizeTheory]
    {v : View} (hv : v.Span h) (leg : v.leg = m.leg e) :
    Hol (fun u => entry ⟨m.leg e,u⟩) (disc (dw * s 625) v.q) := by
  refine ((z.hol_cue (z.span_lift hv leg)).comp (f := (A).pocket) ?_ ?_).congr
    (fun {u} _ => (z.entry_eq (v := ⟨m.leg e,u⟩) (m := m) (e := e) rfl).symm)
  · apply hol_pi_iff.mpr
    simp only [Ann.pocket,Ann.atDepth,div_eq_mul_inv]
    intro i; fin_cases i
    · exact ((Hol.id.apply 0).mul (.const _)).mul (.const _)
    · exact ((Hol.id.apply 1).mul (.const _)).mul (.const _)
    · exact (Hol.const _).add ((Hol.id.apply 2).mul (.const _))
    · exact (Hol.id.apply 3).mul (.const _)
  · intro u hu
    change High _ ((A).pocket u - (A).pocket v.q)
    have p : Price (-(dw * s 603)) (toll h) := (z.price_slot _).inv.price
    apply Cart.high_size.mp
    apply High.mono ((p.mul_high (Cart.high_size.mpr hu)).of_abs_le ?_)
    · unfold fare; rw [← mul_neg, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by price []) z.weight
    rw [abs_of_nonneg (Cart.size_nonneg _)]
    exact (z.pocket_lip ..).trans (le_abs_self _)

lemma route_hol (m e) {a} (ha : a ∈ circle h) :
    HolAt (route h m e) a := by
  have lv : HolAt (fun b : Coord K => level A b.1) a :=
    HolAt.mul (.const _) ((HolAt.id.fst.apply 2).neg.sub (.const _))
  have u : HolAt (tabs m).moves (level A a.1) :=
    ⟨_,(z.op m).clipped.shifts.hol _⟩
  have hs : HolAt (fun b : Coord K => (tabs m).moves (level A b.1)) a :=
    HolAt.comp (x := a) (f := fun b : Coord K => level A b.1) (g := (tabs m).moves) u lv
  let arg (b : Coord K) := (source h m e b.1, Wing.sign e * b.2)
  have harg : HolAt arg a := by
    refine HolAt.pair ?_ (.mul (.const _) HolAt.id.snd)
    apply holAt_pi_iff.mpr; intro i; fin_cases i
    · exact (HolAt.const (Wing.sign e : K)).mul ((HolAt.id.fst.apply 1).add hs.fst)
    · exact (HolAt.const (Wing.sign e : K)).mul ((HolAt.id.fst.apply 0).add hs.snd.fst)
    · exact (HolAt.id.fst.apply 2).neg
    · exact HolAt.const (m.leg e).hinge
  have hn : (B).Near (source h m e a.1 2) := z.near (z.base ha.1)
  have hr : HolAt (B).advance (arg a) := z.reg.advance_hol hn _
  apply (hr.comp harg).congr
  filter_upwards [disc_mem_nhdsZ (fare dw)] with b hb
  exact (z.route_eq (a := b) (z.base_disc ha.1 le_rfl (High.fst hb)) m e).symm

omit [ArcTheory] in
lemma route_lifts (m e) : LiftsOn (route h m e) (circle h) := by
  have lv : LiftsOn (fun b : Coord K => level A b.1) (circle h) :=
    LiftsOn.mul (.const _) ((LiftsOn.id.fst.apply 2).neg.sub (.const _))
  have hs : LiftsOn (fun b : Coord K => (tabs m).moves (level A b.1)) (circle h) :=
    (z.op m).clipped.shifts.lifts.comp (f := fun b : Coord K => level A b.1) lv
      (fun _ _ => trivial)
  let arg (b : Coord K) := (source h m e b.1, Wing.sign e * b.2)
  have harg : LiftsOn arg (circle h) := by
    refine LiftsOn.pair ?_ (.mul (.const _) LiftsOn.id.snd)
    apply LiftsOn.pi; intro i; fin_cases i
    · exact (LiftsOn.const (Wing.sign e : K)).mul ((LiftsOn.id.fst.apply 1).add hs.fst)
    · exact (LiftsOn.const (Wing.sign e : K)).mul ((LiftsOn.id.fst.apply 0).add hs.snd.fst)
    · exact (LiftsOn.id.fst.apply 2).neg
    · exact LiftsOn.const (m.leg e).hinge
  refine (z.advance_lifts.comp harg ?_).congr ?_
  · intro b hb
    change (B).Near (source h m e b.1 2)
    exact z.near (z.base hb.1)
  · exact fun b hb => (z.route_eq (a := b) (z.base hb.1) m e).symm

/-! ## Assembly -/

variable [GenericTheory] [IntegrationTheory]

lemma circuit (m e) : Circuit h m (tabs m) e dw where
  cast_entry := z.cast_entry
  entry_cast := z.entry_cast
  bend := z.bend
  swap hef := z.swap hef
  deck := z.cast_deck
  lip := z.entry_lip
  entry_hol := z.entry_hol

lemma script : Script h dw decoder where
  toRig := z.toRig
  hol := z.route_hol
  lifts := z.route_lifts
  circuit := z.circuit
  circleCue := z.circle_cue
  eqCue := z.route_cue
  deckCue := z.deck_cue
  holCue hq := ⟨_,z.hol_cue hq⟩
  lipCue := z.lip_cue
  readCue hq := z.read_cue hq

end Control

@[instance_reducible]
def cinema [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]
    [Geod.Theory] : Cinema where
  camera := camera decoder
  threshold := limitD
  pos := limit_pos
  plays hs := (control hs).script.studio

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.Theatre.cinema

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Theatre
