module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.PitchAPI
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.CubeOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Good
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Mask
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pad
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Booth.Pass
import OAI.NumberTheory.Langlands.SceneBounds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Size
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.TurnPath
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Twist
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Vocals
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.WatchOps

/-!
# Interpolation inputs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period
open Real MeasureTheory _root_.Filter Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {E : GField}

/-- One request for interpolation on the given pitches. -/
structure Gig (D : Arena E) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] where
  s : Scene ι E κ
  J : Finset κ
  a : κ
  C : ℝ
  oct : D.Octaves s J a C
  pos : 0 < D.radius s
  A : Lab finiteKit
  z : Watch s.Λ A
  fed : s.Fed z
  b : ℝ
  d : ℝ
  before : s.Before b
  size : s.Size z d
  V : Finset (Post E)
  many : V.Nonempty
  monitors : ∀ j ∈ V, s.Monitor z j.2
  t : ℝ
  time : 0 < t

namespace Gig
variable {D : Arena E} (u : Gig D ι κ)

def scale := u.C * u.d * exp u.b / D.radius u.s

def root := log u.scale

/-- Scene at absolute frequency. -/
def band (r : Dice κ) (y : ℝ) := u.s.pitch u.J u.a r (y - u.root)

def seed (y : ℝ) (r : Dice κ) : State D.gen u.A := D.sit (u.band r y) u.z

def Live (y : ℝ) := D.Crew (u.s.tune u.a (y-u.root)) u.J u.C

def score (x : ℝ) (r : Dice κ) :=
  D.score (u.s.pitch u.J u.a r x) u.z u.V u.t

end Gig
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## A band of a request
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period
open Real MeasureTheory _root_.Filter Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {E : GField}

namespace Gig
variable {D : Arena E} (u : Gig D ι κ)
variable {y : ℝ}

lemma low : ∀ᶠ y in atBot, u.Live y :=
  (tendsto_atBot_add_const_right _ (-u.root) tendsto_id).eventually u.oct.low

lemma high : ∀ᶠ y in atTop, u.Live y :=
  (tendsto_atTop_add_const_right _ (-u.root) tendsto_id).eventually u.oct.high

lemma band_fed (r y) : (u.band r y).Fed u.z := (u.fed.translate _).cube ..

lemma seats (live : u.Live y) (r) : D.Seats (u.band r y) := live.seats r

lemma ticket (live : u.Live y) (r) : D.Ticket (u.band r y) u.z (u.seed y r) :=
  D.seated (u.seats live r) (u.band_fed ..)

lemma scale_pos : 0 < u.scale :=
  div_pos (mul_pos (mul_pos (zero_lt_one.trans_le u.oct.one)
    (zero_lt_one.trans_le u.size.1)) (exp_pos _)) u.pos

open Classical in
lemma early (x : ℝ) : (u.s.tune u.a x).Before (u.b + max x 0) := by
  intro i
  apply add_le_add (u.before i)
  by_cases h : i = u.a
  · simp [h]
  · simp [Pi.single_eq_of_ne h]

lemma height (live : u.Live y) :
    ∫⁻ r, D.price (u.seed y r) ≤
      ENNReal.ofReal (D.radius u.s * max u.scale (exp y)) := by
  apply (live.mean (u.fed.translate _) (u.early _) (u.size.translate _)).trans
  apply ENNReal.ofReal_le_ofReal
  have e : u.C * u.d * exp u.b = D.radius u.s * u.scale :=
    by unfold scale; field_simp [u.pos.ne']
  rw [exp_add,← mul_assoc,e,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ u.pos.le
  rcases le_total (y-u.root) 0 with l|l
  · rw [max_eq_right l,exp_zero,mul_one]
    exact le_max_left ..
  · rw [max_eq_left l,exp_sub,root,exp_log u.scale_pos,mul_div_cancel₀ _ u.scale_pos.ne']
    exact le_max_right ..

open Classical
lemma lo (r y i) :
    (u.band r y).S.lo i = u.s.S.lo i + (if i=u.a then y-u.root else 0) + roll u.J r i :=
  congrArg (fun x => u.s.S.lo i + x + roll u.J r i) (Pi.single_apply ..)
lemma hi (r y i) :
    (u.band r y).S.hi i = u.s.S.hi i + (if i=u.a then y-u.root else 0) + roll u.J r i :=
  congrArg (fun x => u.s.S.hi i + x + roll u.J r i) (Pi.single_apply ..)

lemma near (r) {z δ : ℝ} (le : |y-z| ≤ δ) :
    (u.band r y).S.Near (u.band r z).S δ := by
  refine ⟨rfl,fun i => ?_,fun i => ?_⟩
  · rw [lo,lo,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]
    split <;> simp [le,(abs_nonneg _).trans le]
  · rw [hi,hi,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]
    split <;> simp [le,(abs_nonneg _).trans le]

lemma monitor (r y) (j : Post E) (m : u.s.Monitor u.z j.2) :
    (u.band r y).Monitor u.z j.2 := m.pitch ..

variable [Panel] [D.Good]

lemma seed_norm (live : u.Live y) (r) : dist (u.seed y r) 0 = D.radius u.s := by
  rw [← D.radius_pitch u.s u.J u.a r (y-u.root), ← band, Arena.radius,
      ← (u.ticket live r).norm (u.band_fed ..), sqrt_sq dist_nonneg]

lemma seed_dist {x δ} (lx : u.Live x) (ly : u.Live y) (le : |x-y| ≤ δ) (r) :
    dist (u.seed x r) (u.seed y r) ≤ edge κ D.w δ := by
  obtain ⟨j,m⟩ := u.many
  have h := u.monitor r x j (u.monitors j m)
  have k := u.monitor r y j (u.monitors j m)
  exact (u.ticket lx r).edge_at (u.near r le) (u.ticket ly r) j h.1 (h.even le_rfl) (k.even le_rfl)

lemma continuous_seed (live : u.Live y) : Continuous (u.seed y) :=
  Arena.continuous_row live.seats (u.fed.translate _)

omit [Panel] [D.Good] in
lemma score_abs (x r) : u.score x r = D.score (u.band r (u.root+x)) u.z u.V u.t := by
  unfold band
  rw [add_sub_cancel_left]
  rfl

open scoped Arena in
lemma continuous_score [D.MinorLaw] :
    Continuous fun p : ℝ × Dice κ => u.score p.1 p.2 := by
  simp only [u.score_abs]
  apply continuous_regret
  rintro ⟨j,hj⟩
  have m := u.monitors j hj
  rw [Metric.continuous_iff]
  intro p ε he
  obtain ⟨δ,d,c⟩ := small_edge κ D.w (div_pos (half_pos he) u.time)
  refine ⟨δ,d,fun q h => ?_⟩
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq] at h
  apply (dist_triangle _
    (D.voice (u.band q.2 (u.root+p.1)) u.z u.t j) _).trans_lt
  have a := u.monitor q.2 (u.root+q.1) j m
  have b := u.monitor q.2 (u.root+p.1) j m
  refine lt_of_le_of_lt (add_le_add ((D.booth j a.1).edge_spoken
      (u.near q.2 (δ := δ) (by rw [add_sub_add_left_eq_sub]; exact h.1.le))
      u.time.le (D.voiced j a u.time.le) (D.voiced j b u.time.le))
    (D.voice_cube_dist (s := u.s.tune _ _) j (m.translate _) u.time.le u.J h.2.le)) ?_
  linarith only [(lt_div_iff₀' u.time).mp c]

end Gig

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Echo for one pitch
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period
open Real MeasureTheory _root_.Filter Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {E : GField}

namespace Gig
open Digit Classical
variable {D : Arena E} (u : Gig D ι κ)

private lemma times (r y) {P} (hp : 0 < P) :
    (u.band r (y+P)).S.times P 1 = (u.band r y).S.times P 1 := by
  funext t i
  rw [Sheet.times_sum _ _ hp, Sheet.times_sum _ _ hp]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Sheet.times_single _ hp, ← Sheet.times_single _ hp]
  rw [u.lo,u.lo,u.hi,u.hi]
  split
  · apply congrFun
    apply congrFun
    apply Sheet.times_rotate _ _ _ _ (fun _ => rfl)
    all_goals intro; simp [Sheet.single]; ring
  · rfl

private lemma mono_lo (r) {x y} (h : x ≤ y) (i) :
    (u.band r x).S.lo i ≤ (u.band r y).S.lo i := by
  rw [lo,lo]
  split <;> linarith

private lemma floor :
    ∃ f > 0, ∀ r, ∀ x ≤ 0, ∀ i, f * exp x ≤ exp ((u.band r x).S.lo i) := by
  obtain ⟨m,h⟩ := (Set.finite_range u.s.S.lo).bddBelow
  refine ⟨exp (m - |u.root|),exp_pos _,fun r x hx i => ?_⟩
  rw [← exp_add,exp_le_exp,u.lo]
  have a := h (Set.mem_range_self i)
  have p : 0 ≤ roll u.J r i := by
    rw [roll_apply]; split
    · exact (r i).property.1
    · exact le_rfl
  split <;> linarith [le_abs_self u.root, abs_nonneg u.root]

variable [Panel]

private lemma paths (j : Post E) (g : u.s.Good j.2)
    (split : j.2.val.arFrob ℚ = 1) {x t} (r)
    (shallow : ∀ i, t ≤ logP j.1.val * exp ((u.band r x).S.lo i)) :
    let a := (u.band r x).path D.P j.2
    let b := (u.band r (x + logP j.1.val)).path D.P j.2
    Fr.SubTo t a b ∧ Fr.SubTo t b a := by
  simp only [Scene.path,Scene.θ, split,map_one]
  have hp := logP_pos j.1.val
  have hi (i) := (shallow i).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (u.mono_lo r (le_add_of_nonneg_right hp.le) i)) hp.le)
  have lo := fun t i => (u.band r x).S.fits_base 1 t i shallow
  have up := fun t i => (u.band r (x + logP j.1.val)).S.fits_base 1 t i hi
  rw [u.times _ _ hp] at up
  constructor
  · exact fun t _ => (g.frSplit D.P).subAt fun i => (lo t i).1.trans (up t i).2
  · exact fun t _ => (g.frSplit D.P).subAt fun i => (up t i).1.trans (lo t i).2

variable [D.Good]

open scoped Arena in
private lemma hears (j : Post E) (g : u.s.Good j.2)
    (split : j.2.val.arFrob ℚ = 1) (r)
    {x y} (lx : u.Live x) (la : u.Live (x + logP j.1.val)) (ly : u.Live y)
    {δ} (near : |x + logP j.1.val - y| ≤ δ)
    {t} (ht : 0 < t) (shallow : ∀ i, t ≤ logP j.1.val * exp ((u.band r x).S.lo i))
    {d} (token : D.Token (u.band r x) j u.z t d) :
    dist (D.send j t (u.seed x r)) (D.send j t (u.seed y r)) ≤
    t * (2*√(2*d) + edge κ D.w δ) := by
  have b : (u.band r x).Good j.2 := ⟨g.unram,g.splits⟩
  rw [mul_add,mul_comm t (_ * _),mul_assoc]
  refine (dist_triangle _ (D.send j t (u.seed (x + logP j.1.val) r)) _).trans
    (add_le_add ?_ ?_)
  · refine (u.ticket lx r).echo (Z := (u.band r (x + logP j.1.val)).S)
      (u.band_fed ..) (u.seats lx r) b ht token
      (u.ticket la r) (u.band_fed r (x + logP j.1.val)) (u.seats la r) ?_
    exact fun {_ _ _} => (D.booth j b).pass ht.le (u.paths j g split r shallow)
  · apply ((D.W.sun j).dist_le ..).trans
    rw [dist_dilate _ _ ht.le]
    exact mul_le_mul_of_nonneg_left (u.seed_dist la ly near r) ht.le

lemma echo (sound : D.Acoustic) {ε} (hp : 0 < ε) :
    ∃ δ > 0, ∀ᶠ x in atBot, ∀ r, ∀ η > 0, ∀ᶠ y in atTop,
      Almost (η * exp y) fun (j : Post E) t =>
        j.2.val.arFrob ℚ = 1 → |x + logP j.1.val - y| ≤ δ →
        t ≤ δ * exp x * logP j.1.val →
        dist (D.send j t (u.seed x r)) (D.send j t (u.seed y r)) ≤ t * ε := by
  let d := (ε/4)^2 / 2
  obtain ⟨f,fp,shallow⟩ := u.floor
  obtain ⟨δ,dp,de⟩ := small_edge κ D.w (half_pos hp)
  refine ⟨_,lt_min dp fp,?_⟩
  obtain ⟨Y,far⟩ := eventually_atTop.mp u.high
  obtain ⟨B,bad⟩ := ((eventually_cofinite.mp u.s.good).image fun j => logP j.val).bddAbove
  filter_upwards [u.low,eventually_le_atBot (0:ℝ)] with x live xn
  intro r η ep
  obtain ⟨K,_,h⟩ := sound u.fed (show 0 < d by unfold d; positivity) r
  let b := u.b+max (x-u.root) 0
  have lim : Tendsto (fun y => K*u.C*(y+δ-x+1)*exp b / exp y) atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      (tendsto_exp_neg_atTop_nhds_zero.const_mul (δ-x+1))).const_mul (K*u.C*exp b)
    rw [mul_zero,add_zero,mul_zero] at h
    refine h.congr fun y => ?_
    rw [exp_neg, div_eq_mul_inv]
    ring
  filter_upwards [lim.eventually (ge_mem_nhds ep), u.high,
      eventually_ge_atTop (Y+δ),eventually_ge_atTop 0,
      eventually_gt_atTop (B+δ)] with y le ly yf yp yb
  have q := h (y+δ-x) (by linarith) u.oct.one (u.early (x-u.root)) live
  refine (Almost.mono q ((div_le_iff₀ (exp_pos y)).mp le)).mp ?_
  rintro j t tp tok split near narrow
  have n := (abs_le.mp (near.trans (min_le_left ..)))
  have g : ∀ v : AbovePrime E j.1, u.s.Good v := by
    by_contra h
    have : logP j.1.val ≤ B := bad (Set.mem_image_of_mem _ h)
    linarith only [this,yb,xn,n.1]
  refine (u.hears j (g _) split r live (far _ (by linarith)) ly
    (abs_le.mpr n) tp (fun i => narrow.trans ?_)
    (tok ⟨(g _).unram,(g _).splits⟩ (by linarith))).trans
    (mul_le_mul_of_nonneg_left ?_ tp.le)
  swap
  · rw [show 2*d = (ε/4)^2 by unfold d; ring, sqrt_sq (by positivity)]
    linarith only [de]
  · rw [mul_comm _ (logP j.1.val)]
    apply mul_le_mul_of_nonneg_left _ (logP_pos _).le
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) (exp_pos x).le).trans
      (shallow r _ xn i)

end Gig

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
