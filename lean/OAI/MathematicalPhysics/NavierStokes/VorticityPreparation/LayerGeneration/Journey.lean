module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Layout.VenueForConstruction
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Unroll

/-! # Journeys

A pose is one candidate placement of the world (all of space!),
tagged with depths r, w (data and spectator). Below:

* `Dial`: depth clock.
* `Toll`: coarse bound for global transitions. Cheap times ratio
  of some monotone price clock.
* `Journey`: paths of poses with a dial per depth, whole-space placement
  motion (deployed event), and toll.
* `Leg`: can arrange a journey through geometrically certified
  poses up to cheap deviations, with monotone clocks.

These compose. We need only compose legs/cumulative tolls a bounded
number of times: we make long runs on a single stack into individual
legs with a direct price bound. There's a common mechanism
`unroll_toll` for pricing these and pricing the replay.
-/

open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration

open Set Filter Metric VortexLayer VortexWinding
open scoped Real Topology ContDiff FastVector

open LocalizedVorticity.Lens Unroll

namespace Unroll.Dial
open Layout
variable {p : TierBudgets} {a b x y : ℝ} {f : ℝ → ℝ}

theorem into {I} (hf : Dial f p.geom a b x y) : Clocked f p.geo I :=
  ⟨fun t _ => hf.ge t, hf.smooth,
    fun t _ => (hf.rate t trivial).trans (by bill [hf.ge t])⟩

theorem const (hx : 1 ≤ x) : Dial (fun _ => x) p.geom a b x x :=
  ⟨⟨fun _ _ => hx, contDiff_const, fun t _ => by rw [deriv_const]; bill [hx]⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩

end Unroll.Dial

namespace Layout

/-! ## Static transitions -/

abbrev Placement := R3 → R3

/-- One placement can be carried to another at some price;
typically witnessed by a frozen transition. -/
def Ride (f g : Placement) (P : ℝ) : Prop :=
  ∃ F : Motion, Cost F P ∧ ∀ t x, F t (f x) = g x

namespace Ride
variable {f g k : Placement} {P Q : ℝ}

theorem refl (f) : Ride f f 8 :=
  ⟨_, .refl, fun _ _ => rfl⟩

theorem symm (h : Ride f g P) : Ride g f P := by
  obtain ⟨F, c, e⟩ := h
  exact ⟨_, c.symm, fun t x => by rw [← e t x, F.symm_apply_apply]⟩

theorem trans (h : Ride f g P) (s : Ride g k Q) : Ride f k (P * Q) := by
  obtain ⟨F, c, e⟩ := h
  obtain ⟨G, d, e'⟩ := s
  exact ⟨_, c.trans d, fun t x => by rw [Motion.trans_apply, e, e']⟩

theorem mono (h : Ride f g P) (hp : P ≤ Q) : Ride f g Q := by
  obtain ⟨F, c, e⟩ := h
  exact ⟨_, c.mono hp, e⟩

theorem pre (h : Ride f g P) (u) : Ride (f ∘ u) (g ∘ u) P := by
  obtain ⟨F, c, e⟩ := h
  exact ⟨_, c, fun t x => e t (u x)⟩

theorem ortho (h : Ride f g P) (O : R3 ≃ₗᵢ[ℝ] R3) :
    Ride (O ∘ f) (O ∘ g) (8 * P ^ 2) := by
  obtain ⟨F, c, e⟩ := h
  refine ⟨_, .of_bound (c.bound.conjOrtho O), fun t x => ?_⟩
  rw [Motion.conjOrtho_apply, Function.comp_apply, Function.comp_apply, O.symm_apply_apply, e]

theorem bound (f) {F : Motion} (h : F.Bound P) (t) :
    Ride f (F t ∘ f) (8 * P ^ 2) :=
  ⟨_, .of_bound (h.freeze t), fun _ _ => rfl⟩

theorem add (h : Ride f g P) (o : R3) :
    Ride (fun x => o + f x) (fun x => o + g x) (8 * P ^ 2) := by
  obtain ⟨F, c, e⟩ := h
  refine ⟨_, .of_bound (c.bound.shifted o), fun t x => ?_⟩
  rw [Motion.shifted_apply, add_sub_cancel_left, e, add_comm]

theorem cost (h : Ride f g P) (hs : Function.Surjective f)
    {F : Motion} (e : ∀ t x, F t (f x) = g x) : Cost F P := by
  obtain ⟨G, c, e'⟩ := h
  have : F = G := Motion.ext fun t y => by obtain ⟨x, rfl⟩ := hs y; rw [e, e']
  exact this ▸ c

end Ride

/-! ## Coarse price path

The multiplicative transition price pair is $(P,Q)$:

* transition cost from u to s ≥ u is at most $P θ(s)/θ(u)$;
* total variation factor $θ(b)/θ(a)≤Q$.

The price clock θ is always continuous nondecreasing.
-/

structure Toll (a b P Q : ℝ) (f : ℝ → Placement) (θ : ℝ → ℝ) : Prop where
  one : 1 ≤ P
  pos (t) : 0 < θ t
  cont : Continuous θ
  mono : Monotone θ
  total : θ b / θ a ≤ Q
  ride {u s} : a ≤ u → u ≤ s → s ≤ b →
    Ride (f u) (f s) (P * (θ s / θ u))

namespace Toll
variable {a b c P P' Q Q' : ℝ} {f g h : ℝ → Placement} {θ φ : ℝ → ℝ}

theorem const (hp : 1 ≤ P) (hq : 1 ≤ Q) (hf : ∀ u s, Ride (f u) (f s) P) :
    Toll a b P Q f (fun _ => 1) :=
  ⟨hp, fun _ => zero_lt_one, continuous_const, monotone_const, by simpa,
    fun _ _ _ => by simpa using hf _ _⟩

theorem reverse (hf : Toll a b P Q f θ) :
    Toll a b P Q (fun t => f (a + b - t)) (fun t => (θ (a + b - t))⁻¹) where
  one := hf.one
  pos _ := inv_pos.mpr (hf.pos _)
  cont := (hf.cont.comp (continuous_const.sub continuous_id)).inv₀ fun _ => (hf.pos _).ne'
  mono := fun _ _ h => inv_anti₀ (hf.pos _) (hf.mono (sub_le_sub_left h _))
  total := by simpa [mul_comm, div_eq_mul_inv] using hf.total
  ride _ _ _ := by
    rw [inv_div_inv]
    exact (hf.ride (by linarith) (by linarith) (by linarith)).symm

theorem append (hf : Toll a b P Q f θ) (hg : Toll b c P' Q' g φ)
    (ab : a ≤ b) (bc : b ≤ c) (e : Glue b f g h) :
    ∃ ψ, Toll a c (P * P') (Q * Q') h ψ ∧ ψ c / ψ b ≤ Q' := by
  let k := θ b / φ b
  have hp : 0 < k := div_pos (hf.pos _) (hg.pos _)
  have match_at_b : θ b = k * φ b := (div_mul_cancel₀ _ (hg.pos _).ne').symm
  obtain ⟨ψ, d⟩ := Glue.mk_of_eq (g := fun t => k * φ t) match_at_b
  have pos := d.all hf.pos (fun t => mul_pos hp (hg.pos t))
  have l : ψ b / ψ a ≤ Q := by rw [d.left self_mem_Iic, d.left ab]; exact hf.total
  have r : ψ c / ψ b ≤ Q' := by
    rw [d.right bc, d.right self_mem_Ici, mul_div_mul_left _ _ hp.ne']
    exact hg.total
  have lride {u s} (hu : a ≤ u) (us : u ≤ s) (sb : s ≤ b) :
      Ride (h u) (h s) (P * (ψ s / ψ u)) := by
    rw [d.left sb, d.left (us.trans sb), e.left sb, e.left (us.trans sb)]
    exact hf.ride hu us sb
  have rride {u s} (bu : b ≤ u) (us : u ≤ s) (sc : s ≤ c) :
      Ride (h u) (h s) (P' * (ψ s / ψ u)) := by
    rw [d.right bu, d.right (bu.trans us), e.right bu, e.right (bu.trans us),
      mul_div_mul_left _ _ hp.ne']
    exact hg.ride bu us sc
  refine ⟨ψ, ⟨one_le_mul_of_one_le_of_one_le hf.one hg.one, pos,
    d.cont hf.cont (continuous_const.mul hg.cont),
    d.mono hf.mono (fun _ _ h => mul_le_mul_of_nonneg_left (hg.mono h) hp.le),
    by bill [l, r, pos a, pos b, pos c], fun {u s} hu us sc => ?_⟩, r⟩
  rcases le_total s b with sb | bs
  · exact (lride hu us sb).mono (by bill [hf.one, hg.one, pos u, pos s])
  rcases le_total b u with bu | ub
  · exact (rride bu us sc).mono (by bill [hf.one, hg.one, pos u, pos s])
  · exact ((lride hu ub le_rfl).trans (rride le_rfl bs sc)).mono
      (by bill [hf.one, hg.one, pos u, pos s, pos b])

/-- Change input coordinates. -/
theorem pre (hf : Toll a b P Q f θ) (k : Placement)
    (e : ∀ t ∈ Icc a b, g t = f t ∘ k) :
    Toll a b P Q g θ :=
  { hf with
    ride := fun {u s} hu us sb => by
      rw [e u ⟨hu, us.trans sb⟩, e s ⟨hu.trans us, sb⟩]
      exact (hf.ride hu us sb).pre k }

end Toll

/-! ## Journeys

An n-unit journey has a multiplicative transition price pair
(ordinary, high), with each raised to power n.
-/

theorem Venue.valid (v : Venue) : v.budget.Good :=
  EventAPI.valid _ v.aperture.toGood

def Venue.ordinary (v : Venue) (n : ℕ) := v.p.tierBudget 110100 ^ n

def Venue.high (v : Venue) (n : ℕ) := v.p.tierBudget 250010 ^ n

namespace Venue
attribute [scoped trop_rule] ordinary.eq_1 high.eq_1
end Venue
open scoped Venue

/-- Candidate world placement, tagged with data and spectator depth. -/
@[ext] structure Pose where
  f : Placement
  r : ℝ
  w : ℝ

/-- Sequence of poses with a motion, dials, and a toll. -/
structure Journey (v : Venue) (n : ℕ) (a b : ℝ) (x y : Pose) (J : ℝ → Pose) : Prop where
  stop : (J b).f = y.f
  motion : ∃ F, v.Event a b F ∧ ∀ t, (J t).f = F t ∘ x.f
  r : Dial (fun t => (J t).r) v.p.geom a b x.r y.r
  w : Dial (fun t => (J t).w) v.p.geom a b x.w y.w
  toll : ∃ θ, Toll a b (v.ordinary n) (v.high n) (fun t => (J t).f) θ

namespace Journey
variable {v : Venue} {a b c : ℝ} {m n : ℕ} {x y z : Pose} {J K : ℝ → Pose}

theorem left (p : Journey v m a b x y J) {t} (ht : t ≤ a) : J t = x := by
  refine Pose.ext ?_ (p.r.left _ ht) (p.w.left _ ht)
  obtain ⟨_, e, pos⟩ := p.motion
  rw [pos, e.start t ht]; rfl

theorem right (p : Journey v m a b x y J) {t} (ht : b ≤ t) : J t = y := by
  refine Pose.ext ?_ (p.r.right _ ht) (p.w.right _ ht)
  obtain ⟨_, e, pos⟩ := p.motion
  rw [pos, e.stop t ht, ← pos, p.stop]

theorem all (p : Journey v m a b x y J) {P : Pose → Prop}
    (h : ∀ t ∈ Icc a b, P (J t)) (t) : P (J t) := by
  obtain ⟨_, e, _⟩ := p.motion
  rcases le_total t a with lt | at'
  · simpa [p.left lt, p.left le_rfl] using h a (left_mem_Icc.mpr e.order)
  rcases le_total t b with tb | gt
  · exact h t ⟨at', tb⟩
  simpa [p.right gt, p.right le_rfl] using h b (right_mem_Icc.mpr e.order)

theorem reverse (p : Journey v m a b x y J) :
    Journey v m a b y x (fun t => J (a + b - t)) := by
  obtain ⟨_, h⟩ := p.toll
  obtain ⟨F, e, pos⟩ := p.motion
  refine ⟨by rw [p.left (by simp)], ⟨_, EventAPI.reverse v.valid e, fun t => ?_⟩,
    p.r.reverse, p.w.reverse, _, h.reverse⟩
  rw [← p.stop, pos, pos]
  ext : 1; simp [Motion.back_apply]

theorem hold (v : Venue) (ab : a ≤ b) (hr : 1 ≤ x.r) (hw : 1 ≤ x.w) :
    Journey v 1 a b x x (fun _ => x) :=
  ⟨rfl, ⟨_, EventAPI.refl v.valid ab, fun _ => rfl⟩, .const hr, .const hw, _,
    .const (by bill []) (by bill []) (fun _ _ => (Ride.refl _).mono (by bill []))⟩

theorem join (p : Journey v m a b x y J) (q : Journey v n b c y z K) :
    ∃ L, Journey v (m + n) a c x z L ∧ Glue b J K L := by
  obtain ⟨L, d⟩ := Glue.mk_of_eq ((p.right le_rfl).trans (q.left le_rfl).symm)
  obtain ⟨F, e, l⟩ := p.motion
  obtain ⟨G, e', r⟩ := q.motion
  have ab := e.order
  have bc := e'.order
  refine ⟨L, ⟨by rw [d.right bc, q.stop], ⟨_, EventAPI.seq e e', fun t => ?_⟩,
    p.r.append q.r ab bc (d.map _),
    p.w.append q.w ab bc (d.map _), ?_⟩, d⟩
  · rcases le_total t b with lt | gt
    · rw [e'.left F lt, d.left lt, l]
    · rw [e.right G gt, d.right gt, r, ← p.stop, l]; rfl
  obtain ⟨_, l⟩ := p.toll
  obtain ⟨_, r⟩ := q.toll
  obtain ⟨θ, h, _⟩ := l.append r ab bc (d.map _)
  rw [Venue.ordinary, Venue.high, pow_add, pow_add]
  exact ⟨θ, h⟩

end Journey

/-! ## Legs -/

/-- Near a certified pose, e.g., during a deployed elementary move. -/
def Near (v : Venue) (P : Pose → Prop) (x : Pose) : Prop :=
  ∃ y, P y ∧ Ride y.f x.f (v.p.tierBudget 98010) ∧
    Within (v.p.tierBudget 98010) x.r y.r ∧ Within (v.p.tierBudget 98010) x.w y.w

inductive Trend
| up
| down

namespace Trend

def flip : Trend → Trend
| up => down
| down => up

def On : Trend → (ℝ → ℝ) → Prop
| up => Monotone
| down => Antitone

theorem On.const {i : Trend} {r : ℝ} : i.On (fun _ => r) := by
  cases i <;> exact fun _ _ _ => le_rfl

theorem On.glue {i : Trend} {b f g h} (hf : i.On f) (hg : i.On g)
    (e : Glue b f g h) : i.On h := by
  cases i
  · exact e.mono hf hg
  · exact e.anti hf hg

theorem On.reverse {i : Trend} {f} (hf : i.On f) (z) :
    i.flip.On (fun t => f (z - t)) := by
  cases i <;> exact fun _ _ h => hf (sub_le_sub_left h z)

end Trend

/-- Can travel between two poses, staying near certified poses and with specified
monotonicities for r and w. -/
def Leg (v : Venue) (P : Pose → Prop) (i j : Trend) (n : ℕ)
    (a b : ℝ) (x y : Pose) : Prop :=
  ∃ J, Journey v n a b x y J ∧ (∀ t, Near v P (J t)) ∧
    i.On (fun t => (J t).r) ∧ j.On (fun t => (J t).w)

namespace Leg
variable {v : Venue} {P : Pose → Prop} {i j : Trend} {m n : ℕ}
  {a b c : ℝ} {x y z : Pose}

theorem reverse (p : Leg v P i j m a b x y) :
    Leg v P i.flip j.flip m a b y x :=
  let ⟨_, l, n, r, w⟩ := p
  ⟨_, l.reverse, fun _ => n _, r.reverse _, w.reverse _⟩

theorem trans (p : Leg v P i j m a b x y) (q : Leg v P i j n b c y z) :
    Leg v P i j (m + n) a c x z :=
  let ⟨_, l, pNear, pR, pW⟩ := p
  let ⟨_, r, qNear, qR, qW⟩ := q
  let ⟨_, k, d⟩ := l.join r
  ⟨_, k, d.all pNear qNear, pR.glue qR (d.map _), pW.glue qW (d.map _)⟩

end Leg

/-! ## Hops

For an ordinary cheap motion from one anchor to the next with
no change of depths.
-/

def Venue.Hop (v : Venue) (f g : Placement) : Prop :=
  ∃ F, Free F (v.p.tierBudget 60000) ∧ ∀ x, F 1 (f x) = g x

theorem Venue.Hop.deploy {v : Venue} {f g} (h : v.Hop f g)
    {a b} (dur : (v.p.tierBudget 99000)⁻¹ ≤ b - a) :
    ∃ G, v.Event a b G ∧ (∀ x, G b (f x) = g x) ∧
      ∀ t, (G.freeze t).Bound (v.p.tierBudget 98000) := by
  obtain ⟨F, c, e⟩ := h
  obtain ⟨G, p, eq, cheap⟩ :=
    v.aperture.deploy c.move c.supp (c.cost.bound.mono (by bill [])) dur
  exact ⟨G, p, by rw [eq]; exact e, cheap⟩

theorem Leg.hop {v : Venue} {P : Pose → Prop} {i j} {a b} {x y : Pose}
    (dur : (v.p.tierBudget 99000)⁻¹ ≤ b - a)
    (cost : P x) (hop : v.Hop x.f y.f)
    (same : 1 ≤ x.r ∧ 1 ≤ x.w ∧ x.r = y.r ∧ x.w = y.w) :
    Leg v P i j 1 a b x y := by
  obtain ⟨G, p, e, cheap⟩ := hop.deploy dur
  have r t : Ride x.f (G t ∘ x.f) (v.p.tierBudget 98010) :=
    (Ride.bound _ (cheap t) t).mono (by bill [])
  refine ⟨fun t => ⟨G t ∘ x.f, x.r, x.w⟩,
    ⟨funext e, ⟨G, p, fun _ => rfl⟩,
      same.2.2.1 ▸ Dial.const same.1, same.2.2.2 ▸ Dial.const same.2.1, _,
      .const (by bill []) (by bill [])
        (fun u s => ((r u).symm.trans (r s)).mono (by bill []))⟩,
    fun t => ⟨x, cost, r t, ?_, ?_⟩, .const, .const⟩ <;> dsimp <;> bill [same]

/-! ## Sailing entire stacks

A single journey unit for a whole run on one stack: poses indexed
by i in a discrete interval, placement a fixed input followed by
a roll about a given center. Using `Venue.roll_ride` between the
**anchors** avoids accumulating deployment costs.

Depths are proportional to d(i) or constant; we interpolate a dial D
for d(i), and it pays for the transitions (ratio to a fixed power).
At each time we compare to some i deployed from, or just at a pose.
We don't need to track monotonicity of the *assigned index*.
-/

namespace Venue

variable (v : Venue) {a b : ℝ} {l h : ℕ}

/-! ### Laying out the deployed run -/

theorem descend (f : ℕ → Placement) (le : l ≤ h)
    (dur : ((h : ℝ) - l) * (v.p.tierBudget 99000)⁻¹ ≤ b - a)
    (hop : ∀ i ∈ Ico l h, v.Hop (f (i + 1)) (f i)) :
    ∃ D M, Unroll v.toNeedle (v.p.tierBudget 98000) f v.d l h a b D M := by
  induction h, le using Nat.le_induction generalizing a with
  | base =>
    have ab : a ≤ b := by simpa using dur
    exact ⟨_, _, le_rfl, EventAPI.refl v.valid ab, ⟨.const (v.d_big _), antitone_const⟩,
      fun _ => rfl, fun _ _ =>
        ⟨l, ⟨le_rfl, le_rfl⟩, by bill [], _, Cost.refl.bound.mono (by bill []), fun _ => rfl⟩⟩
  | succ m lm ih =>
    let c := a + (v.p.tierBudget 99000)⁻¹
    rw [Nat.cast_succ] at dur
    obtain ⟨_, _, k⟩ := ih (a := c) (by dsimp [c]; linarith)
      (fun i hi => hop i ⟨hi.1, hi.2.trans (Nat.lt_succ_self _)⟩)
    have dt : (v.p.tierBudget 99000)⁻¹ ≤ c - a := by simp [c]
    obtain ⟨F, p, e, cheap⟩ := (hop m ⟨lm, Nat.lt_succ_self _⟩).deploy dt
    have step : m ≤ m + 1 := Nat.le_succ m
    have d := sweep_drop (sub_pos.mp (lt_of_lt_of_le (by bill []) dt)) (v.d_big m)
      (v.d_le step) (show 0 ≤ v.p.geom by bill []) (by bill [dt, v.d_add m 1])
    refine ⟨_, _, Unroll.seq ⟨step, p, d, e, fun t _ =>
      ⟨_, ⟨step, le_rfl⟩, ?_, _, cheap t, fun _ => rfl⟩⟩ k⟩
    bill [(d.range t).1, (d.range t).2, v.d_add m 1]

/-! ### Paying for arbitrary transitions -/

variable {v} {f : ℕ → Placement} {depth : ℕ → ℝ} {D : ℝ → ℝ} {M : Motion}
  {P Q : ℝ}

private theorem near_level
    (u : Unroll v.toNeedle P f depth l h a b D M) {t} (ht : t ∈ Icc a b) :
    ∃ i ∈ Icc l h, Within P (D t) (depth i) ∧ Ride (f i) (M t ∘ f h) (8 * P ^ 2) := by
  obtain ⟨i, hi, r, F, c, e⟩ := u.factor t ht
  exact ⟨i, hi, r, (show M t ∘ f h = F 0 ∘ f i from funext e).symm ▸ Ride.bound _ c 0⟩

/-- For both the deployed descent and replay: pay between any two
times by routing via assigned levels. Hence (using the between-level
price) can always pay with the depth clock to a fixed power. -/
theorem unroll_toll (u : Unroll v.toNeedle P f depth l h a b D M)
    (hp : 1 ≤ P ∧ P ≤ v.p.geom)
    (price : ∀ i ∈ Icc l h, ∀ j ∈ Icc l h, ∀ A, Within A (depth i) (depth j) →
      Ride (f i) (f j) (v.p.tierBudget 58000 * A ^ 8))
    (cap : (depth h / depth l) ^ 8 ≤ Q) :
    Toll a b (v.ordinary 1) Q (fun t => M t ∘ f h) (fun t => (D t)⁻¹ ^ 8) where
  one := by bill []
  pos t := by bill [u.drop.ge t]
  cont := (u.drop.smooth.continuous.inv₀ (fun t => by bill [u.drop.ge t])).pow _
  mono {s t} st := pow_le_pow_left₀ (by bill [u.drop.ge s])
    (inv_anti₀ (by bill [u.drop.ge t]) (u.drop.anti st)) _
  total := by
    rwa [← div_pow, inv_div_inv, u.drop.left _ le_rfl, u.drop.right _ le_rfl]
  ride {s t} ha st hb := by
    obtain ⟨i, hi, di, ri⟩ := near_level u ⟨ha, st.trans hb⟩
    obtain ⟨j, hj, dj, rj⟩ := near_level u ⟨ha.trans st, hb⟩
    have hd : Within (P ^ 2 * (D s / D t)) (depth i) (depth j) := by
      bill [hp, di, dj, u.drop.ge t, u.drop.anti st]
    exact ((ri.symm.trans (price i hi j hj _ hd)).trans rj).mono
      (by bill [hp, u.drop.ge t, u.drop.anti st])

/-! ### Stack price -/

variable (v)

private theorem roll_cost (ha : Within (v.p.tierBudget 50000) a 1) {i} (hi : v.Short i) (f) :
    Ride f (v.roll a i ∘ f) (v.p.tierBudget 50050 * v.d i ^ 4) := by
  have h := v.twin.roll_bound (fun _ => 0) i
  rw [rollAng_zero_angle, mul_pow, mul_pow, v.d_pow] at h
  change Motion.Bound _ (100 * (v.α i * v.d i ^ 2 * _)) at h
  have g := h.dilate (Q := v.p.tierBudget 50000) (by bill []) (show a ≠ 0 by bill [ha])
    (by bill [ha]) (by bill [ha])
  exact (Ride.bound f g 1).mono (by bill [hi])

theorem roll_ride (ha : Within (v.p.tierBudget 49000) a 1)
    {i j} (hi : v.Short i) (hj : v.Short j) {D} (hd : Within D (v.d i) (v.d j)) :
    Ride (v.roll a i) (v.roll a j) (v.p.tierBudget 50050 * D ^ 4) := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi ⟨hd.2, hd.1⟩ (le_of_not_ge hij)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [v.roll_add (by bill [ha])]
  exact (v.roll_cost (by bill [ha, hi]) (v.shorter hj (Nat.le_add_left k i)) _).mono
    (by bill [hd, v.d_add i k])

theorem replay_toll :
    ∃ θ, Toll v.s v.f (v.ordinary 1) (v.p.tierBudget 220500)
      (fun t => v.M t ∘ v.stack v.is 1) θ := by
  refine ⟨_, unroll_toll v.ok.toUnroll (by bill []) ?_ (by bill [])⟩
  intro i hi j hj A hd
  have eq k : v.stack k 1 = cyc3 ∘ v.roll v.d0 k ∘ cyc3.symm :=
    funext fun x => by simpa using v.roll_stack k (cyc3.symm x)
  have g := v.roll_ride (a := v.d0) (by bill [])
    (v.shorter v.s_short hi.2) (v.shorter v.s_short hj.2)
    (D := A) (by bill [hd])
  rw [eq, eq]
  exact ((g.pre _).ortho cyc3).mono (by bill [hd])

/-! ### Roll lines -/

/-- Placements generated by an ambient stack about a fixed center. -/
def RollLine (f : ℕ → Placement) : Prop :=
  ∃ o : R3, ‖o‖ ≤ v.p.storage ∧
    ∃ r, Within (v.p.tierBudget 49000) r 1 ∧
      ∃ init : Placement, ∀ i x, f i x = o + v.roll r i (init x)

theorem through_zero {f : ℕ → Placement} {r}
    (hr : Within (v.p.tierBudget 49000) r 1) (init : Placement)
    (eq : ∀ i x, f i x = v.roll r i (init x)) :
    v.RollLine f :=
  ⟨0, by rw [norm_zero]; bill [], r, hr, init, fun i x => by rw [eq, zero_add]⟩

theorem move_free (ha : Within (v.p.tierBudget 50000) a 1) :
    Free (v.t.M.dilate a) (v.p.tierBudget 50050) := by
  have g : Free v.t.M (v.p.tierBudget 31000) :=
    ⟨v.twin.move, (Cost.of_bound v.ward.move).mono (by bill []),
      v.twin.supp.mono (closedBall_subset_closedBall (by bill []))⟩
  exact (g.dilate a ⟨by bill [ha], ha⟩).mono (by bill [])

variable {v}

theorem RollLine.ride (line : v.RollLine f) {i j}
    (hi : v.Short i) (hj : v.Short j)
    {P} (hp : Within P (v.d i) (v.d j)) :
    Ride (f i) (f j) (v.p.tierBudget 58000 * P ^ 8) := by
  obtain ⟨o, ho, r, hr, ini, e⟩ := line
  rw [funext (e i), funext (e j)]
  exact (((v.roll_ride hr hi hj hp).pre ini).add o).mono (by bill [hp])

theorem RollLine.hop (line : v.RollLine f) {i} (hi : v.Short i) :
    v.Hop (f (i + 1)) (f i) := by
  obtain ⟨o, ho, r, hr, ini, e⟩ := line
  have rs : Within (v.p.tierBudget 50000) (r * v.α i) 1 := by bill [hr, hi]
  let F := (v.t.M.dilate (r * v.α i)).shifted o
  have m := v.move_free rs
  have free : Free F (v.p.tierBudget 60000) := by
    refine ⟨m.move.shifted o, (Cost.of_bound (m.cost.bound.shifted o)).mono (by bill []),
      m.supp.shifted ?_⟩
    intro x hx
    exact mem_closedBall_zero_iff.mpr ((norm_add_le x o).trans
      (by bill [ho, mem_closedBall_zero_iff.mp hx]))
  refine ⟨_, free.symm, fun x => ?_⟩
  apply (F.bijective 1).injective
  rw [F.apply_symm_apply, e, e, v.roll_add (by bill [hr]), v.roll_one (by bill [rs])]
  rw [Motion.shifted_apply, add_sub_cancel_left, add_comm o]
  rfl

/-! ### Riding with depths -/

/-- Which way should this depth respond on a roll line? -/
inductive Sync (v : Venue) (r : ℕ → ℝ) (trend : Trend) : Prop
| const (k : ℝ) (one : 1 ≤ k) (eq : ∀ i, r i = k)
| ratio (k : ℝ) (one : 1 ≤ k) (eq : ∀ i, r i = k * v.d i) (down : trend = .down)

theorem Sync.dial {r trend} (sync : v.Sync r trend)
    {D} (dial : Drop D v.p.geom a b (v.d h) (v.d l)) :
    ∃ R, Dial R v.p.geom a b (r h) (r l) ∧ trend.On R ∧
      ∀ t i, Within (v.p.tierBudget 98000) (D t)
        (v.d i) → Within (v.p.tierBudget 98010) (R t) (r i) := by
  cases sync with
  | const k hk e =>
    rw [e l, e h]
    exact ⟨_, Dial.const hk, .const, fun _ i _ => by bill [hk, e i]⟩
  | ratio k hk e down =>
    subst trend
    rw [e l, e h]
    refine ⟨fun t => k * D t,
      ⟨⟨fun t _ => by bill [hk, dial.ge t], contDiff_const.mul dial.smooth,
        fun t _ => ?_⟩,
        fun _ ht => by rw [dial.left _ ht], fun _ ht => by rw [dial.right _ ht]⟩,
      fun _ _ ht => mul_le_mul_of_nonneg_left (dial.anti ht) (by bill [hk]),
      fun t i hd => by bill [hk, e i, hd]⟩
    rw [deriv_const_mul _ (dial.diff t), abs_mul]
    bill [hk, dial.ge t, dial.rate t trivial]

/-- Leg along any certified run. Requires positive duration at scale
cash 98990. Traverse backwards by reversing the leg. -/
theorem unwind {P : Pose → Prop} {i j}
    (A : ℕ → Pose) (le : l ≤ h)
    (dur : (v.p.tierBudget 98990)⁻¹ ≤ b - a)
    (high : v.d h ≤ v.p.V ^ 10)
    (cost : ∀ k ∈ Icc l h, P (A k))
    (line : v.RollLine (fun k => (A k).f))
    (syncR : v.Sync (fun k => (A k).r) i)
    (syncW : v.Sync (fun k => (A k).w) j) :
    Leg v P i j 1 a b (A h) (A l) := by
  have hh := v.short high
  have len : (h - l : ℝ) ≤ v.p.keel :=
    (sub_le_self _ (Nat.cast_nonneg _)).trans ((v.le_α _).trans hh.1)
  obtain ⟨D, M, p⟩ := v.descend (fun k => (A k).f) le (a := a) (b := b) (by bill [len, dur])
    (fun k hk => line.hop (v.shorter hh hk.2.le))
  obtain ⟨R, r, m, rn⟩ := syncR.dial p.drop
  obtain ⟨W, w, n, wn⟩ := syncW.dial p.drop
  have toll := unroll_toll p (Q := v.high 1) (by bill [])
    (fun _ hi _ hj _ => line.ride (v.shorter hh hi.2) (v.shorter hh hj.2)) (by bill [high])
  let J t : Pose := ⟨M t ∘ (A h).f, R t, W t⟩
  have j : Journey v 1 a b (A h) (A l) J :=
    ⟨funext p.endpoint, ⟨M, p.event, fun _ => rfl⟩, r, w, _, toll⟩
  refine ⟨J, j, j.all (fun _ ht => ?_), m, n⟩
  obtain ⟨k, hk, ratio, ride⟩ := near_level p ht
  exact ⟨A k, cost k hk, ride.mono (by bill []), rn _ _ ratio, wn _ _ ratio⟩

end Venue
end Layout
end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
