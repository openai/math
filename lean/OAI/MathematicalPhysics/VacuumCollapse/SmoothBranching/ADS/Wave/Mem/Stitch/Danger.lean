module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Money
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFOffice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeCLog

/-!
# Separation roots

ADS hmem. Geometry and costs for pose change and regularization.

* `Gutters`: no costly near-persistent crossing.
* `Course`: steering a pose motion to track a separation root,
  `OnCourse` for the resulting pair of angles.
* `reef`: a part of a regularized profile kernel coefficient.
  We split so different singularities can be treated using
  different courses.
* `warning`: weight costing all these singularities, also
  for patch errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

/-! ## Simple and persistent -/

abbrev sep (L M : Line) := L.shapeBowl.sep M.shapeBowl
abbrev span (L M : Line) := L.shapeBowl.span M.shapeBowl
abbrev root (L M : Line) := L.shapeBowl.root M.shapeBowl
abbrev Opp (L M : Line) := L.shapeBowl.Opp M.shapeBowl

def Gutters (p : ℝ) (L M : Line) : Prop :=
  Opp L M ∨ Low p (span L M)

variable {L M : Line}

theorem gutters (h : L.With M) (v : L.Valid) : Gutters 0 L M := by
  change Opp L M ∨ Low 0 (K.sqrt ((L.β+M.β)^2 + (L.τ-M.τ)^2))
  rcases h.cases_geom with rfl | e | d
  · right
    rw [← two_mul]
    zprice +sign [v.radius]
  · exact .inl e
  · right
    zprice +sign [d]

theorem Gutters.mono {p q : ℝ} (h : Gutters p L M) (hp : p ≤ q) :
    Gutters q L M :=
  Or.imp_right (fun g => g.mono hp) h

private theorem time_iff (h : L.With M) :
    L.τ = M.τ ↔ High 0 (L.τ-M.τ) := by
  constructor
  · intro e; zprice [e]
  · intro h'
    rcases h.cases_geom with rfl|e|d
    · rfl
    · exact e.1
    · exfalso; zprice [d,h']

private theorem line_pair (h : L.With M) (e : L.τ = M.τ) :
    L = M ∨ Opp L M :=
  h.cases_geom.imp_right (fun g => g.resolve_right (fun d => by zprice [e,d]))

private theorem opp_iff (h : L.With M) (v : L.Valid) :
    Opp L M ↔ L.τ = M.τ ∧ High 0 (L.β+M.β) := by
  constructor
  · rintro ⟨e,d⟩
    refine ⟨e,?_⟩
    rw [show L.β = -M.β from d, neg_add_cancel]
    zprice []
  · rintro ⟨e,d⟩
    exact (line_pair h e).resolve_left (by rintro rfl; rw [← two_mul] at d; zprice [d,v.radius])

private theorem line_iff (h : L.With M) (v : L.Valid) :
    L = M ↔ L.τ = M.τ ∧ ¬ Opp L M :=
  ⟨by
    rintro rfl
    refine ⟨rfl, fun o => ?_⟩
    zprice [show L.β = 0 by linarith only [show L.β = -L.β from o.2],v.radius],
   fun ⟨e,d⟩ => (line_pair h e).resolve_right d⟩

/-! ## Pose stability -/

/-- Motion plus hypotheses for steering the angles. -/
structure Voyage (r m : ℝ) (ℓ : K) (x : K → Fold) : Prop where
  spool : Spool r m ℓ
  easy (t : K) : t ∈ delta → (x t).Easy r m ℓ
  motion : Fold.Motion x (glideCost m)

abbrev pilot (m : ℝ) := tick m 71

structure Oar (m : ℝ) (a : K → Wing) (θ : K → K) : Prop where
  arc : Arc θ
  inc (t : K) : t ∈ delta → Price (pilot m) (θ t - θ 0)
  fixed : (∀ t ∈ delta, θ t = θ 0) ∨ (∀ t ∈ delta, (a t).Uniform)

theorem oar_const {a : K → Wing} (θ : K) : Oar m a (fun _ => θ) :=
  ⟨.const _,fun _ _ => by zprice [],.inl (fun _ _ => rfl)⟩

def Relative (p : ℝ) (y : K → K) : Prop :=
  ∀ t ∈ delta, ∀ ε : K, 0 < ε → High p ((y t - y 0)/(ε + |y 0|))

structure OnCourse (m : ℝ) (x : K → Fold) (z : K → Spin) : Prop where
  left : Oar m (fun t => (x t).a) (fun t => (z t).1)
  right : Oar m (fun t => (x t).b) (fun t => (z t).2)
  root : Relative (pilot m) (fun t => sep (x t).a.L (x t).b.L ((z t).1 - (z t).2))

def Course (m : ℝ) (x : K → Fold) (s : K → Spin) : Prop :=
  ∀ z : Spin, OnCourse m x (fun t => z + s t)

namespace Voyage

variable {x : K → Fold}
variable (v : Voyage r m ℓ x)
include v

local notation "A" => fun t => Wing.L (Fold.a (x t))
local notation "B" => fun t => Wing.L (Fold.b (x t))

variable {t : K}

theorem pilot_pos : 0 < pilot m := by price [v.spool.active]

private theorem time_change (ht : t ∈ delta) :
    High (pilot m) (((A t).τ - (B t).τ) - ((A 0).τ - (B 0).τ)) := by
  rw [sub_sub_sub_comm]
  have a : Price (glideCost m) ((A t).τ - (A 0).τ) := v.motion.aket.time t ht
  have b : Price (glideCost m) ((B t).τ - (B 0).τ) := v.motion.bket.time t ht
  zprice [a,b,v.spool.active]

private theorem radius_change (ht : t ∈ delta) :
    High (pilot m) (((A t).β + (B t).β) - ((A 0).β + (B 0).β)) := by
  rw [add_sub_add_comm]
  have a : Price (glideCost m) ((A t).β - (A 0).β) := v.motion.aket.rad t ht
  have b : Price (glideCost m) ((B t).β - (B 0).β) := v.motion.bket.rad t ht
  zprice [a,b,v.spool.active]

theorem time (ht : t ∈ delta) :
    (A t).τ = (B t).τ ↔ (A 0).τ = (B 0).τ := by
  rw [time_iff (v.easy _ ht).geometry, time_iff (v.easy _ zero_mem_delta).geometry]
  constructor <;> intro h <;> zprice [h,v.time_change ht,v.pilot_pos]

private theorem valid (ht : t ∈ delta) : (A t).Valid :=
  (v.easy _ ht).left.ketEasy.carrier.valid

theorem opp (ht : t ∈ delta) :
    Opp (A t) (B t) ↔ Opp (A 0) (B 0) := by
  rw [opp_iff (v.easy _ ht).geometry (v.valid ht), v.time ht,
    opp_iff (v.easy _ zero_mem_delta).geometry (v.valid zero_mem_delta)]
  apply and_congr_right
  intro _
  constructor <;> intro h <;> zprice [h,v.radius_change ht,v.pilot_pos]

theorem line (ht : t ∈ delta) :
    A t = B t ↔ A 0 = B 0 := by
  rw [line_iff (v.easy _ ht).geometry (v.valid ht), v.time ht, v.opp ht,
    line_iff (v.easy _ zero_mem_delta).geometry (v.valid zero_mem_delta)]

/-! ## Course to follow a separation root -/

omit v in
private theorem sep_def (t θ : K) : sep (A t) (B t) θ =
    ((A t).β+(B t).β)*K.sin (θ/2) - ((A t).τ-(B t).τ)*K.cos (θ/2) := rfl

omit v in
private theorem relative_factor {a : K → K}
    (h : ∀ t ∈ delta, High (pilot m) (a t-a 0)) (ha : Low 0 (a 0))
    (b : K) {y : K → K} (e : ∀ t ∈ delta, y t = a t*b) :
    Relative (pilot m) y := by
  intro t ht ε hp
  rw [e _ ht, e _ zero_mem_delta, ← sub_mul]
  zprice +sign [h t ht,ha,hp]

private theorem steady (h : (A 0).τ = (B 0).τ) (θ : K) :
    Relative (pilot m) (fun t => sep (A t) (B t) θ) := by
  rcases line_pair (v.easy _ zero_mem_delta).geometry h with hl|ho
  · refine relative_factor (a := fun t => (A t).β+(B t).β)
      (fun _ ht => v.radius_change ht) ?_ (K.sin (θ/2)) ?_
    · dsimp only
      rw [← hl, ← two_mul]; zprice [(v.valid zero_mem_delta).radius]
    · intro t ht
      rw [sep_def, (v.time ht).mpr h, sub_self, zero_mul, sub_zero]
  · have e t (ht : t ∈ delta) : sep (A t) (B t) θ = 0 := by
      have b : (A t).β = -(B t).β := ((v.opp ht).mpr ho).2
      rw [sep_def, (v.time ht).mpr h,b]
      ring
    intro t ht ε _
    dsimp only at e ⊢
    rw [e _ ht,e _ zero_mem_delta]; zprice []

private theorem span_change (hs : Low 0 (span (A 0) (B 0))) (ht : t ∈ delta) :
    High (pilot m) (span (A t) (B t) - span (A 0) (B 0)) := by
  let I := fun t => (A t).β+(B t).β
  let J := fun t => (A t).τ-(B t).τ
  let s := fun t => span (A t) (B t)
  have hv : (B 0).Valid := (v.easy _ zero_mem_delta).right.ketEasy.carrier.valid
  have hi : Price 0 (I 0) := (v.valid zero_mem_delta).radius.price.add hv.radius.price
  have hj : Price 0 (J 0) := (v.valid zero_mem_delta).time.sub hv.time
  have di : High (pilot m) (I t - I 0) := v.radius_change ht
  have dj : High (pilot m) (J t - J 0) := v.time_change ht
  have ss t : s t ^ 2 = I t^2 + J t^2 :=
    K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have sn t : 0 ≤ s t := K.sqrt_nonneg _
  have e : (s t - s 0)*(s t + s 0) =
      (I t - I 0)*(I t + I 0) + (J t - J 0)*(J t + J 0) := by
    linear_combination ss t - ss 0
  have hst : High (pilot m) ((s t - s 0)*(s t + s 0)) := by
    rw [e]
    zprice [hi,hj,di,dj,v.pilot_pos]
  change Low 0 (s 0) at hs
  change High (pilot m) (s t - s 0)
  zprice +sign [sn t,sn 0,hst,hs]

variable [CLogTheory]

private theorem moving_course (hd : (A 0).τ ≠ (B 0).τ)
    (hu : (∀ t ∈ delta, (x t).a.Uniform) ∨ (∀ t ∈ delta, (x t).b.Uniform)) :
    ∃ s, Course m x s := by
  have hs := (gutters (v.easy _ zero_mem_delta).geometry (v.valid zero_mem_delta)).resolve_left
    (fun o => hd o.1)
  have ha : Arc A := (LeafPath.line v.motion.aket.arc)
  have hb : Arc B := (LeafPath.line v.motion.bket.arc)
  obtain ⟨_,d,hd,d0,de⟩ := Bowl.root_arc
    (a := fun t => (A t).shapeBowl) (b := fun t => (B t).shapeBowl)
    (ha.2.1.sub hb.2.1) (ha.2.2.add hb.2.2) hs v.pilot_pos.le
    (by rw [zero_add]; exact fun _ ht => v.time_change ht)
    (by rw [zero_add]; exact fun _ ht => v.radius_change ht)
  have cross (θ : K) {c : K → K} (hc : ∀ t, c t = θ+d t) :
      Relative (pilot m) (fun t => sep (A t) (B t) (c t)) := by
    refine relative_factor (a := fun t => span (A t) (B t))
      (fun _ ht => v.span_change hs ht) hs (K.sin (θ/2)) fun t ht => ?_
    rw [hc, sep, Bowl.sep_eq]
    refine congrArg (span (A t) (B t) * ·) ?_
    rw [← KC.phase_im, ← KC.phase_im, sub_div, KC.phase_sub,
      ← (de t ht).2, ← KC.phase_sub]
    congr 2
    ring
  rcases hu with hu|hu
  · refine ⟨fun t => (d t,0),fun z =>
      ⟨⟨(Arc.const z.1).add hd, fun t ht => ?_,.inr hu⟩,oar_const (z.2+0),
       cross (z.1-z.2) (fun t => by simp only [Prod.fst_add, Prod.snd_add]; ring)⟩⟩
    simpa only [Prod.fst_add, add_sub_add_left_eq_sub] using (de t ht).1.price
  · refine ⟨fun t => (0,-d t),fun z =>
      ⟨oar_const (z.1+0),⟨(Arc.const z.2).add hd.neg, fun t ht => ?_,.inr hu⟩,
       cross (z.1-z.2) (fun t => by simp only [Prod.fst_add, Prod.snd_add]; ring)⟩⟩
    simpa only [Prod.snd_add, add_sub_add_left_eq_sub, neg_sub_neg, neg_sub] using
      (de t ht).1.price.neg

/-- Existence of a course. We can even center at the separation
root in case of a moving simple crossing. -/
theorem course : ∃ s, Course m x s := by
  have room (h : ∀ θ : K, Relative (pilot m) (fun t => sep (A t) (B t) θ)) :
      ∃ s, Course m x s := by
    refine ⟨fun _ => 0,fun z => ?_⟩
    simp only [add_zero]
    exact ⟨oar_const _,oar_const _,h _⟩
  by_cases d : (A 0).τ = (B 0).τ
  · exact room (v.steady d)
  rcases v.motion.steer.resolve_left d with e|hu
  · refine room fun θ t ht ε _ => ?_
    obtain ⟨ht,hb⟩ := e t ht
    dsimp only [sep,Bowl.sep, Line.shapeBowl]
    rw [ht,hb]
    zprice []
  exact v.moving_course d hu

end Voyage

/-! ## Danger weights -/

abbrev warning (ℓ : K) (L M : Line) := danger ℓ (root L M)

private theorem wrap_half {p : ℝ} {x : K} (h : Price p (K.sin (x/2))) :
    Price p (wrapAngle x) := by
  rw [show x = x/2 - -(x/2) by ring, price_wrapAngle_sub_iff]
  have e : KC.phase (x/2) - KC.phase (-(x/2)) =
      (K.sin (x/2)+K.sin (x/2)) • KC.I := by ext <;> simp
  rw [e]
  zprice [h]

private theorem hot_half (hl : 0 < ℓ) (x : K) :
    Low 0 ((ℓ + |K.sin (x/2)|) * hot ℓ x) := by
  obtain ⟨p,h⟩ := exists_exact (add_pos_of_pos_of_nonneg hl (abs_nonneg (K.sin (x/2)))).ne'
  have g : Price p (wrapAngle x) := wrap_half (by zprice +sign [h,hl])
  unfold hot
  zprice +sign [g,h,hl]

theorem danger_sin (hl : 0 < ℓ) (a θ : K) :
    Low 0 ((ℓ + |K.sin (θ/2)|) * danger ℓ a θ) := by
  unfold danger
  rw [sub_zero]
  zprice +sign [hot_half hl θ,hot_pos hl θ,hot_pos hl (θ-K.pi),hot_pos hl (θ-a)]

theorem danger_pi (hl : 0 < ℓ) (a θ : K) :
    Low 0 ((ℓ + |K.sin ((θ-K.pi)/2)|) * danger ℓ a θ) := by
  unfold danger
  rw [sub_zero]
  zprice +sign [hot_half hl (θ-K.pi),hot_pos hl θ,hot_pos hl (θ-K.pi),hot_pos hl (θ-a)]

theorem danger_cos (hl : 0 < ℓ) (a θ : K) :
    Low 0 ((ℓ + |K.cos (θ/2)|) * danger ℓ a θ) := by
  have e : K.sin ((θ-K.pi)/2) = -(K.cos (θ/2)) := by
    rw [sub_div, sub_eq_add_neg, K.sin_add]
    simp
  simpa only [e,abs_neg] using danger_pi hl a θ

theorem warning_sep [CLogTheory] (hl : 0 < ℓ) (hp : 0 ≤ m)
    (hs : Low m (span L M)) (θ : K) :
    Low m ((ℓ + |sep L M θ|) * warning ℓ L M θ) := by
  have e : sep L M θ = span L M * K.sin ((θ-root L M)/2) := Bowl.sep_eq _ _ _
  unfold warning danger
  rw [e,sub_zero]
  zprice +sign [hl,hp,hs,hot_half hl (θ-root L M),
    hot_pos hl θ,hot_pos hl (θ-K.pi),hot_pos hl (θ-root L M)]

/-! ## Regularization -/

def coast (k : Fabric) (ε ℓ : K) (L M : Line) : K → K :=
  match k with
  | .flat => flatReg ε ℓ L.shapeBowl M.shapeBowl
  | .through => thruReg ε

open Classical in
/-- Part dependent on pose at a fixed angle. -/
def reef (k : Fabric) (ε ℓ : K) (L M : Line) (θ : K) : K :=
  match k with
  | .flat => (1 - K.cos θ) * -(if Opp L M then K.log ℓ else clipL ε (sep L M θ))
  | .through => 0

def shore (k : Fabric) (ε : K) (θ : K) : K :=
  match k with
  | .flat => (1-K.cos θ) * (roundSin ε θ - 1)
  | .through => thruReg ε θ

section

variable (k : Fabric)

theorem coast_eq (ε ℓ : K) (L M : Line) (θ : K) :
    coast k ε ℓ L M θ = shore k ε θ + reef k ε ℓ L M θ := by
  cases k
  · rw [coast, flatReg, sub_eq_add_neg (roundSin ε θ - 1),mul_add]
    rfl
  · simp [coast,shore,reef]

variable [CLogTheory]

theorem price_roundSin (ε θ : K) : Price 0 (roundSin ε θ) :=
  price_clipL ε _

theorem shore_price (ε θ : K) : Price 0 (shore k ε θ) := by
  cases k
  · rw [shore]
    zprice [Price.cos θ,price_roundSin ε θ]
  · rw [shore,thruReg]
    zprice [Price.cos θ,price_roundSin ε θ,price_roundSin ε (θ-K.pi)]

theorem reef_price (ε ℓ : K) (L M : Line) (θ : K) :
    Price 0 (reef k ε ℓ L M θ) := by
  cases k
  · rw [reef]
    split <;> zprice [Price.cos θ,Price.log ℓ,price_clipL ε (sep L M θ)]
  · rw [reef]; zprice []

theorem coast_price (ε ℓ : K) (L M : Line) (θ : K) :
    Price 0 (coast k ε ℓ L M θ) := by
  rw [coast_eq]
  exact (shore_price ..).add (reef_price ..)

theorem coast_per (ε ℓ : K) (L M : Line) :
    PeriodicAngle (coast k ε ℓ L M) := by
  cases k
  · exact periodic_flatReg _ _ _ _
  · exact periodic_thruReg _

theorem shore_per (ε : K) : PeriodicAngle (shore k ε) := by
  cases k
  · exact ((PeriodicAngle.const 1).sub .cos).mul ((periodic_roundSin _).sub (.const 1))
  · exact periodic_thruReg _

theorem reef_per (ε ℓ : K) (L M : Line) :
    PeriodicAngle (reef k ε ℓ L M) := by
  have e : reef k ε ℓ L M = fun θ => coast k ε ℓ L M θ - shore k ε θ := by
    funext θ; rw [coast_eq]; abel
  rw [e]
  exact (coast_per k ε ℓ L M).sub (shore_per k ε)

variable {ε : K}

private theorem roundSin_lifts (he : 0 < ε) : Lifts (roundSin ε) := by
  unfold roundSin
  simp only [div_eq_mul_inv]
  exact ((LiftsOn.const 2).mul ((LiftsOn.id.mul (.const _)).sin)).post (lifts_clipL he)

theorem shore_lifts (he : 0 < ε) : Lifts (shore k ε) := by
  have h : Lifts (fun θ => 1-K.cos θ) := (LiftsOn.const 1).sub LiftsOn.id.cos
  cases k
  · exact h.mul ((roundSin_lifts he).sub (.const _))
  · exact h.mul (((roundSin_lifts he).sub
      ((LiftsOn.id.sub (.const _)).post (roundSin_lifts he))).sub (.const _))

theorem reef_lifts (he : 0 < ε) (ℓ : K) (L M : Line) :
    Lifts (reef k ε ℓ L M) := by
  cases k
  · have d : Lifts (sep L M) := by
      unfold sep Bowl.sep
      simp only [div_eq_mul_inv]
      exact ((LiftsOn.const _).mul (LiftsOn.id.mul (.const _)).sin).sub
        ((LiftsOn.const _).mul (LiftsOn.id.mul (.const _)).cos)
    unfold reef; dsimp only
    refine ((LiftsOn.const 1).sub LiftsOn.id.cos).mul (.neg ?_)
    by_cases o : Opp L M
    · simp only [ite_eq_left o]
      exact .const _
    · simp only [ite_eq_right o]
      exact d.post (lifts_clipL he)
  · exact .const _

theorem coast_lifts (he : 0 < ε) (ℓ : K) (L M : Line) :
    Lifts (coast k ε ℓ L M) := by
  rw [show coast k ε ℓ L M = _ from funext (coast_eq k ε ℓ L M)]
  exact (shore_lifts k he).add (reef_lifts k he ℓ L M)

theorem Voyage.reef_arc [Rack] {x : K → Fold} (v : Voyage r m ℓ x)
    {z : K → Spin} (c : OnCourse m x z) (he : 0 < ε) :
    Arc (fun t => reef k ε ℓ (x t).a.L (x t).b.L ((z t).1 - (z t).2)) := by
  cases k
  case through => exact .const _
  let θ := fun t => (z t).1 - (z t).2
  have a : Arc θ := c.left.arc.sub c.right.arc
  have b t (ht : t ∈ delta) : Price 0 (θ t - θ 0) := by
    unfold θ; rw [sub_sub_sub_comm]; zprice [c.left.inc t ht,c.right.inc t ht,v.pilot_pos]
  unfold reef; dsimp only
  refine ((Arc.const 1).sub (a.cos b)).mul (.neg ?_)
  by_cases ho : Opp (x 0).a.L (x 0).b.L
  · exact (Arc.const _).congr (fun _ ht => (ite_eq_left ((v.opp ht).mpr ho)).symm)
  have ha : Arc (fun t => θ t /2) := by
    simp only [div_eq_mul_inv]
    exact a.mul (.const _)
  have hb t (ht : t ∈ delta) : Price 0 (θ t /2 - θ 0/2) := by
    rw [← sub_div]
    zprice [b t ht]
  have al : Arc (fun t => (x t).a.L) := LeafPath.line v.motion.aket.arc
  have bl : Arc (fun t => (x t).b.L) := LeafPath.line v.motion.bket.arc
  have hs : Arc (fun t => sep (x t).a.L (x t).b.L (θ t)) :=
    ((al.2.2.add bl.2.2).mul (ha.sin hb)).sub ((al.2.1.sub bl.2.1).mul (ha.cos hb))
  exact (arc_clipL he hs (fun _ ht => (c.root _ ht ε he).mono v.pilot_pos.le)).congr
    (fun _ ht => (ite_eq_right ((v.opp ht).not.mpr ho)).symm)

end

/-! ## Changing angle -/

theorem sep_shift (a : L.Valid) (b : M.Valid) {θ θ' : K} {p : ℝ} (h : Price p (θ-θ')) :
    Price p (sep L M θ - sep L M θ') := by
  dsimp only [sep,Bowl.sep,Line.shapeBowl]
  rw [sub_sub_sub_comm,← mul_sub,← mul_sub]
  have d : Price p (θ/2 - θ'/2) := by rw [← sub_div]; zprice [h]
  zprice [a.radius,a.time,b.radius,b.time,d.sin_sub,d.cos_sub]

namespace Coast

private structure Gap (w : K) (p : ℝ) (x y : K) : Prop where
  left : Price 0 x
  right : Price 0 y
  diff : Price p (w⁻¹ * (x-y))

variable {w x y a b : K} {p : ℝ}

private theorem same (h : Price 0 x) : Gap w p x x :=
  ⟨h,h,by zprice []⟩

private theorem Gap.sub (h : Gap w p x y) (g : Gap w p a b) :
    Gap w p (x-a) (y-b) :=
  ⟨h.left.sub g.left,h.right.sub g.right,by
    rw [sub_sub_sub_comm,mul_sub]
    exact h.diff.sub g.diff⟩

private theorem Gap.mul (h : Gap w p x y) (g : Gap w p a b) :
    Gap w p (x*a) (y*b) :=
  ⟨by zprice [h.left,g.left], by zprice [h.right,g.right], by
    rw [show x*a - y*b = (x-y)*a+y*(a-b) by ring, mul_add]
    zprice [h.diff,g.left,h.right,g.diff]⟩

variable [CLogTheory] {ε : K}

/-- Change of angle within an ℓ-scale. -/
theorem shift (k : Fabric) (hl : 0 < ℓ) (hp : Price p ℓ)
    (he : 0 < ε) (hm : 0 ≤ m) (hL : L.Valid) (hM : M.Valid) (g : Gutters m L M)
    {θ θ' : K} (d : Price p (θ-θ')) (lw : Low 0 (warning ℓ L M θ)) :
    Price (p-m) ((warning ℓ L M θ)⁻¹ *
      (coast k ε ℓ L M θ - coast k ε ℓ L M θ')) := by
  let w := warning ℓ L M θ
  change Low 0 w at lw
  have cg : Gap w (p-m) (1-K.cos θ) (1-K.cos θ') :=
    (same (by zprice [])).sub ⟨Price.cos _,Price.cos _,by zprice [lw,d.cos_sub,hm]⟩
  have clip {x y} (s : Price p (x-y)) (h : Low m ((ℓ+|x|)*w)) :
      Gap w (p-m) (clipL ε x) (clipL ε y) := by
    have c := price_clipL_sub he hp s
    rw [abs_of_pos hl] at c
    exact ⟨price_clipL _ _,price_clipL _ _,by zprice [c,h]⟩
  have rnd {x y} (s : Price p (x-y)) (h : Low 0 ((ℓ + |K.sin (x/2)|)*w)) :
      Gap w (p-m) (roundSin ε x) (roundSin ε y) := by
    have hxy : Price p (x/2-y/2) := by rw [← sub_div]; zprice [s]
    exact clip (by rw [← mul_sub]; zprice [hxy.sin_sub]) (by zprice +sign [h,hl,hm])
  have c := rnd d (danger_sin hl _ _)
  apply Gap.diff
  cases k with
  | through =>
    exact cg.mul ((c.sub
      (rnd (by rw [sub_sub_sub_cancel_right]; exact d) (danger_pi hl _ _))).sub
      (same (by zprice [])))
  | flat =>
    refine cg.mul ((c.sub (same (by zprice []))).sub ?_)
    split
    · exact same (Price.log ℓ)
    next h => exact clip (sep_shift hL hM d) (warning_sep hl hm (g.resolve_left h) _)

end Coast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
