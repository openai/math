module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Contract
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Reserve
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip.Cost
import OAI.MathematicalPhysics.NewtonianGravity.NC.Product

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Lab

open Two Final Filter Metric
open scoped Topology

/-! ## Reservations -/

/-- What needs a grid. Plain jobs: three probes, long, terminals.
Plus one job per possible slider. (We use spare bands for long and
terminal, for uniformity.) -/
abbrev Job (d : ℕ) := Fin 5 ⊕ Fin d

def Job.axis {d : ℕ} : Job d → Option (Fin d)
  | .inl _ => none
  | .inr i => some i

/-- Pair of ports. True for sending. -/
abbrev Ports {d : ℕ} (A : CB.Alphabet d) := Bool → A.Label

variable {d : ℕ} {A : CB.Alphabet d}

/-- Wide positions in an assignment of centers. -/
def spots (f : A.Label → Rn d) (p : Ports A) : PC d :=
  (f (p true), f (p false))

structure Correct (sl : Option (Fin d)) (p : Ports A) : Prop where
  out (f) : A.out (p f) = f
  slide (f) : A.slide (p f) = bif f then sl else none

structure Plan (A : CB.Alphabet d) where
  grid : BandGrid A
  ports : Job d → Detect.Node d → Ports A

structure Plan.Valid (s : Plan A) : Prop where
  grid : s.grid.Valid
  ok (j k) : Correct j.axis (s.ports j k)
  spans (j) : Detect.Spans (fun k => spots s.grid.center (s.ports j k))

/-- A raw call on its ports. -/
structure Ticket (A : CB.Alphabet d) where
  ports : Ports A
  raw : Raw d

/-! ## Common data -/

abbrev route (k : Knobs) := k.lo 40700
abbrev shortRead (k : Knobs) := k.lo 40500
abbrev longRead (k : Knobs) := k.lo 30600

/-- Gaps between the powers used. -/
structure Budget (k : Knobs) (C H : ℕ) : Prop where
  path : k.b * C < route k
  wing : k.b * H < route k
  short : route k < shortRead k
  compact_loss : shortRead k < compact k
  long_loss : longRead k < para k
  sensor : k.b * 6 < compact k
  terminal : compact k < 0.00001 * k.A

/-- Common data for assembling the lab. -/
structure Batch (D : Dim) {A : CB.Alphabet D.d} (E : CB.Engine A) where
  plan : Plan A
  res : BandGrid.Reservation E.score
  k : Knobs
  C : ℕ
  H : ℕ
  N : ℕ
  S : Setup D
  M : ℕ
  P : Plant D.d
  i : ℕ → ℕ

namespace Batch

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} (b : Batch D E)

structure Valid : Prop where
  plan : b.plan.Valid
  res : b.res.Valid b.plan.grid
  budget : Budget b.k b.C b.H
  panel : 10 ≤ b.N
  precision : b.k.thru < b.k.b * b.N
  req : b.P.req = b.res.req
  mass : b.P.p.2 = b.S.w.1
  spin : ∃ j : ℚ, b.P.p.1 = j
  plant : b.P.Valid 12 b.N b.C
  fast : b.P.Fast
  sensitive : b.P.Sensitive 12 b.N
  wings : b.P.Wings 12 b.N b.H
  depth : DepthLaw b.P b.k b.i
  roots : Match.RootSpec
  slots : Compact.SlotTheorem D b.k
  crossing : CrossingAPI
  para (l : Bool → Option (SyncBranch D.d)) (u : PC D.d) :
    (∀ rev, l rev ∈ Wing.choices b.P rev) →
    (∀ rev, Wing.wide b.P (l rev) (Parabolic.pick rev u)) →
    ∃ a X m v, Parabolic.Matched b.k b.M b.P b.i l u a X m v

abbrev ref := b.P.p
abbrev τ (n : ℕ) := b.P.τ (b.i n)
abbrev gauge (n : ℕ) := b.P.gauge (b.i n)
abbrev anchor (n : ℕ) := b.P.work (b.i n)
abbrev W (n : ℕ) := anchorCrossing b.S.idx (b.anchor n)

def term : Ports A := b.plan.ports (.inl 4) 0
def band (f : Bool) := b.plan.grid.center (b.term f)

def lab (T : Call → Ticket A) (axis : Fin D.d) (th : E.score.Tag → Link D.d) (r : ℝ) :
    Lab E where
  ref := b.ref
  τ := b.τ
  s n := b.P.S (b.i n)
  bias n := b.P.bias (b.i n)
  rad := r
  through := th
  raw c := (T c).raw
  port c := (T c).ports
  axis := axis
  term := b.term
  band := b.band

def site (r : Access D.d → ℝ) : TerminalSite D where
  plant := b.P
  depth := b.i
  leg f := b.res.leg (b.term f)
  band := b.band
  rad := r

/-! ## The four subproblems -/

/-- Certification for a short link (physically realized both ways). -/
def Brief (a : Link D.d) : Prop :=
  ∀ f, ∃ r, SlotSpec b.k (compact b.k) b.S.idx b.W b.W (a.move f) r

/-- Through bounds and certification, including also estimates for
the action. -/
structure ThroughReport (l : Lab E) : Prop where
  bounds : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    l.ScaleBounds b.k C n ∧ l.ThroughBounds b.k n
  scale : Parallel (fun _ => l.params) l.s
  bias : Parallel (fun _ => l.params) l.bias
  predict (t) : (l.through t).Predict l.g
  slots (t) : b.Brief (l.through t)

def Throughs : Prop :=
  ∀ (T : Call → Ticket A) axis, ∃ th, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    b.ThroughReport (b.lab T axis th r)

/-- Wide centers (absolute). -/
def center (p : Ports A) : Cross D.d := (b.ref, spots E.score.origin p)

def Permitted (h : ℝ) (t : Ticket A) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ),
    t.raw.Predict b.gauge (closedBall (b.center t.ports) r) ∧
    ∀ᶠ n in atTop,
      t.raw.Bounds b.gauge b.k.b h (closedBall (b.center t.ports) r) n

structure Short (sl : Option (Fin D.d)) (t : Ticket A) : Prop where
  ports : Correct sl t.ports
  ok : b.Permitted (compact b.k) t
  slots : b.Brief t.raw.link

/-- Measurement in isolation of a direct return. -/
def measure (t : Ticket A) (a : Axis D.d) (n : ℕ) (z : Cross D.d) (p : Param) : ℝ :=
  (pairsPC _).symm
    (fderiv ℝ (t.raw.link.iso n).f (t.raw.loc true n z) (p, 0)) a

abbrev test (t : Ticket A) (n : ℕ) :=
  closedBall (b.center t.ports) (size n (-(compact b.k)))

def Sensors : Prop :=
  (∃ t : Fin 3 → Ticket A, (∀ i, b.Short none (t i)) ∧ ∃ axes : Fin 3 → Axis D.d,
    ∀ᶠ n in atTop, ∀ z : Fin 3 → Cross D.d, (∀ i, z i ∈ b.test (t i) n) →
      ∀ p, ‖p‖ ≤ size n (compact b.k) * ‖fun i => measure (t i) (axes i) n (z i) p‖) ∧
  (∃ a t, b.Short (some a) t ∧ ∀ᶠ n in atTop, ∀ z ∈ b.test t n,
    size n (-(compact b.k)) ≤
      |fderiv ℝ (t.raw.yaw b.gauge n) z (0, Pi.single a 1, 0)|)

def Long : Prop :=
  ∃ t : Ticket A, Correct none t.ports ∧ b.Permitted (para b.k) t ∧
    ∃ s, SlotSpec b.k (para b.k) b.S.idx b.W b.W (t.raw.link.move true) s ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      let K := closedBall (b.center t.ports) r
      Slot.Amplified b.k b.M (fun n => t.raw.loc true n '' K) s ∧
      ∀ᶠ n in atTop, ∀ z ∈ K, 2 * size n b.k.ρ ≤ t.raw.clock b.gauge n z

def Terminals : Prop :=
  ∃ r, (b.site r).Spec b.S b.k ∧
    ∀ a : Access D.d, a.Valid b.P → (b.site r).WingSpec a b.S.idx b.k b.W

end Batch
end OAI.MathematicalPhysics.NewtonianGravity.Three.Lab

end

end

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
open Two Final Filter Metric Set NC
open scoped Topology

namespace Batch

public section

/-! ### Elementary power comparisons -/

lemma size_pos (n : ℕ) (x : ℝ) : 0 < size n x :=
  Real.rpow_pos_of_pos (pow_pos zero_lt_two _) _

lemma size_mono (n : ℕ) {x y : ℝ} (h : x ≤ y) : size n x ≤ size n y :=
  Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) h

lemma size_zero (n : ℕ) : size n 0 = 1 := Real.rpow_zero _

lemma size_neg (n : ℕ) (x : ℝ) : size n (-x) = (size n x)⁻¹ :=
  Real.rpow_neg (pow_nonneg zero_le_two _) _

lemma size_small {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => size n (-x)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hx).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

lemma size_gap {x y : ℝ} (h : x < y) (c : ℝ) :
    ∀ᶠ n in atTop, c * size n x < size n y := by
  have lim : Tendsto (fun n => size n (y - x)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr h)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  apply (lim.eventually (eventually_gt_atTop c)).mono
  intro n hn
  apply (lt_div_iff₀ (size_pos n x)).mp
  rw [size, size, ← Real.rpow_sub (pow_pos zero_lt_two _)]
  exact hn

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {b : Batch D E}

lemma tau_pos (b : Batch D E) (n) : 0 < b.τ n :=
  b.P.τ_pos _

lemma Valid.size_le_pow (h : b.Valid) (n m : ℕ) :
    size n (-(b.k.b * m)) ≤ b.τ n ^ m := by
  rw [← neg_mul, size, Real.rpow_mul_natCast (pow_nonneg zero_le_two _)]
  exact pow_le_pow_left₀ (size_pos n _).le (h.depth.scale n).1 _

lemma Valid.pow_le_size (h : b.Valid) (n m : ℕ) :
    b.τ n ^ m ≤ b.P.M ^ m * size n (-(b.k.b * m)) := by
  rw [← neg_mul, size, Real.rpow_mul_natCast (pow_nonneg zero_le_two _), ← mul_pow]
  exact pow_le_pow_left₀ (b.tau_pos n).le (h.depth.scale n).2 _

lemma Valid.width (h : b.Valid) {m : ℕ} (hm : b.k.b * m < route b.k) (n : ℕ) :
    size n (-(route b.k)) ≤ b.τ n ^ m :=
  (size_mono n (neg_le_neg hm.le)).trans (h.size_le_pow n m)

/-! ### Prediction on the depth sequence -/

lemma Valid.depth_pred (h : b.Valid) {ι : Type} (C : Ctx ι) :
    Runs .nc C (b.i ∘ C.n) ∧ C.Poly (b.i ∘ C.n) ∧ RunsR .nc C (b.τ ∘ C.n) :=
  h.depth.predict (n := C.n) (by nc) (by nc)

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]

lemma Valid.parallel (h : b.Valid) {s : ℕ → Set X} {f : ℕ → X → Y}
    (hf : Wing.Fast s f) : Parallel (s ∘ b.i) (f ∘ b.i) := by
  intro ι C x hn hx hm
  obtain ⟨m, hf⟩ := hf
  obtain ⟨hi, pi, -⟩ := h.depth_pred C
  exact hf hi pi hx (((h.depth.tendsto.comp hn).eventually (eventually_ge_atTop m)).and hm)

lemma Valid.uniform (h : b.Valid) {s t : Set X} {f : ℕ → X → Y} (hf : DepthNC f t)
    (hs : s ⊆ t) : Parallel (fun _ => s) (f ∘ b.i) := by
  intro ι C x _ hx hm
  obtain ⟨hi, pi, -⟩ := h.depth_pred C
  exact hf hi pi hx (hm.mono fun _ ha => hs ha)

end

/-! ### Basic port facts -/

lemma Valid.leg (h : b.Valid) {f : Bool} {x : A.Label} (hf : A.out x = f) :
    b.res.leg x ∈ b.P.legs (!f) := by
  have hh := h.res.leg x
  rw [hf] at hh
  cases f <;> simp only [Bool.not_false, Bool.not_true, Stage.legs, h.req] <;> exact hh

lemma Valid.choice (h : b.Valid) {f : Bool} {x : A.Label} (hf : A.out x = f) :
    some (b.res.leg x) ∈ Wing.choices b.P (!f) := by
  intro t ht
  cases Option.some.inj ht
  exact h.leg hf

lemma Valid.wide (h : b.Valid) (x : A.Label) :
    Wing.wide b.P (some (b.res.leg x)) (b.plan.grid.center x) := by
  constructor
  · rw [Stage.R, h.req, h.res.radius]
    exact h.plan.grid.norm x
  · intro t ht
    cases Option.some.inj ht
    exact self_subset_thickening
      (half_pos (h.plant.positive.trans_le h.plant.buffer)) _
      (interior_subset (h.res.leg_dom x))

/-! ### Routing theorem -/

end

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {b : Batch D E}

private def Ends (b : Batch D E) (a : ℕ → Anchor D.d) : Prop :=
  a = b.anchor ∨ ∃ c, a = fun _ => Anchor.base D.d c

private lemma Ends.cut {a : ℕ → Anchor D.d} (ha : b.Ends a) :
    ∃ c, ∀ᶠ n in atTop, (a n).cut = c := by
  rcases ha with rfl | ⟨c, rfl⟩
  · exact ⟨b.P.cut, .of_forall fun _ => rfl⟩
  · exact ⟨c, .of_forall fun _ => rfl⟩

private lemma Ends.weight {a : ℕ → Anchor D.d} (ha : b.Ends a) :
    Compact.FixedWeight (fun n => (a n).prim) := by
  rcases ha with rfl | ⟨c, rfl⟩
  · exact .inl (.of_forall fun _ => rfl)
  · exact .inr (.of_forall fun _ => rfl)

private lemma Ends.scale {a : ℕ → Anchor D.d} (ha : b.Ends a) (h : b.Valid) :
    Parallel (fun _ => b.P.patch) (fun n => (a n).prim.scale) := by
  rcases ha with rfl | ⟨c, rfl⟩
  · exact h.uniform h.fast.S Subset.rfl
  intro ι C x _ _ _
  change RunsR .nc C (fun _ => (1 : ℝ))
  rw [← Rat.cast_one]
  exact RunsR.real_ratCast _

private lemma routed (h : b.Valid)
    {T : ℕ → Trip D.d} {rev : Bool} {s u : ℕ → Set (Loc D.d)} {m : ℕ}
    (ht : Wing.Service b.P m T rev s)
    (hsrc : b.Ends (fun n => (T (b.i n)).src))
    (hdst : b.Ends (fun n => (T (b.i n)).dst))
    (hne : ∀ i, (T i).word ≠ [])
    (hm : b.k.b * m < route b.k)
    (hs : ∀ᶠ n in atTop, Compact.thick (route b.k) u n ⊆ s (b.i n)) :
    Compact.Routed (route b.k) (T ∘ b.i) rev u := by
  have hd : b.Ends (fun n => (T (b.i n)).finish rev) := by
    cases rev
    · exact hdst
    · exact hsrc
  refine ⟨?_, .of_forall (fun _ => hne _), hsrc.cut, hdst.cut, hd.weight, ?_, ?_⟩
  · have hmorph : Tendsto (fun y => (b.i y.1, y.2))
        (wide atTop (Compact.thick (route b.k) u)) (wide atTop s) :=
      tendsto_wide.mpr ⟨h.depth.tendsto.comp wide_fst, eventually_wide.mpr hs⟩
    refine (Trip.Safe.comp ht.safe hmorph).of_le (.of_forall fun y => ?_) (.of_forall fun y => ?_)
    · exact ⟨size_pos _ _, (size_mono _ (neg_nonpos.mpr (b.k.lo_pos _).le)).trans_eq (size_zero _)⟩
    · rw [pow_one]
      exact h.width hm y.1
  · intro ι C x hn hx hu
    obtain ⟨j, hf⟩ := ht.fast
    obtain ⟨hi, pi, -⟩ := h.depth_pred C
    refine hf hi pi (.inl hx) ?_
    filter_upwards [(h.depth.tendsto.comp hn).eventually (eventually_ge_atTop j),
      hn.eventually hs, hu] with a ha sub hmem
    exact ⟨ha, sub hmem⟩
  · intro ι C x hn hx hu
    apply hd.scale h hn hx.fst
    filter_upwards [(h.depth.tendsto.comp hn).eventually ht.params, hn.eventually hs, hu]
      with a hp sub hmem
    exact hp _ (sub hmem)

private lemma of_travel (h : b.Valid)
    {T : ℕ → Trip D.d} {rev : Bool} {s u : ℕ → Set (Loc D.d)}
    (ht : Wing.Travel b.P b.H T rev s)
    (hu : ∀ᶠ n in atTop, u n ⊆ s (b.i n))
    (hsrc : b.Ends (fun n => (T (b.i n)).src))
    (hdst : b.Ends (fun n => (T (b.i n)).dst))
    (hne : ∀ i, (T i).word ≠ []) :
    Compact.Routed (route b.k) (T ∘ b.i) rev u := by
  apply routed h ht.service hsrc hdst hne h.budget.wing
  filter_upwards [hu] with n hn
  exact (thickening_mono (h.width h.budget.wing n) _).trans
    (thickening_subset_of_subset _ hn)

/-- Routed compact leg before or after continuation. -/
public lemma Valid.route_further (h : b.Valid)
    {f rev : Bool} {s u : ℕ → Set (Loc D.d)}
    {t : SyncBranch D.d} {a : Atom D.d}
    (ht : Wing.Travel b.P b.H (Wing.further b.P f (some t) a) rev s)
    (hu : ∀ᶠ n in atTop, u n ⊆ s (b.i n)) :
    Compact.Routed (route b.k) (Wing.further b.P f (some t) a ∘ b.i) rev u := by
  apply of_travel h ht hu
  · cases f
    · exact .inl rfl
    · exact .inr ⟨a.src, rfl⟩
  · cases f
    · exact .inr ⟨a.dst, rfl⟩
    · exact .inl rfl
  · intro i
    cases f
    · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    · exact List.cons_ne_nil _ _

/-- Routed deterministic compact call (both orientations available here).
This works also for any other itinerary starting and ending at work. -/
public lemma Valid.route_work (h : b.Valid)
    {T : ℕ → Trip D.d} {rev : Bool} {s u : ℕ → Set (Loc D.d)}
    (ht : Wing.Travel b.P b.H T rev s)
    (hu : ∀ᶠ n in atTop, u n ⊆ s (b.i n))
    (src : ∀ n, (T (b.i n)).src = b.anchor n)
    (dst : ∀ n, (T (b.i n)).dst = b.anchor n)
    (hne : ∀ i, (T i).word ≠ []) :
    Compact.Routed (route b.k) (T ∘ b.i) rev u :=
  of_travel h ht hu (.inl (funext src)) (.inl (funext dst)) hne

/-- Routed through call, given through track/facts on the appropriate
buffered region. -/
public lemma Valid.route_thru (h : b.Valid)
    {rev : Bool} {r : Set (PC D.d)} {u : ℕ → Set (Loc D.d)}
    {t : SyncBranch D.d}
    (hp : b.P.Path b.C (b.P.thru t) rev (fun _ => r))
    (hf : Trip.FastOn (b.P.thru t) rev (fun _ => b.P.patch ×ˢ r))
    (hu : ∀ᶠ n in atTop, Compact.thick (route b.k) u n ⊆ b.P.patch ×ˢ r) :
    Compact.Routed (route b.k) (b.P.thru t ∘ b.i) rev u := by
  refine routed h (s := fun _ => b.P.patch ×ˢ r) ?_ (.inl rfl) (.inl rfl)
    (fun i => (hp.nontrivial i).resolve_left id)
    h.budget.path hu
  refine ⟨?_, ⟨0, ?_⟩, .of_forall fun _ _ hx => hx.1⟩
  · exact hp.safe.comp (f := id) (tendsto_wide.mpr ⟨tendsto_top, wide_mem⟩)
  intro ι C i x hi pi hx hm
  exact hf hi pi hx (hm.mono fun _ ha => ha.2)

public section

/-! ### From slots to links -/

/-- Link buffered at the "read" exponent. Here `s` gives the centers,
by orientation (true = forward, as in the lab). -/
@[expose] def buffered {d : ℕ} (v : ℝ) (a : ℕ → Arr d) (s : Bool → ℕ → Set (Loc d)) :
    Link d where
  iso := a
  dom f := Compact.thick v (s f)

@[expose] def Readable (b : Batch D E) (v : ℝ) (a : ℕ → Arr D.d)
    (s : Bool → ℕ → Set (Loc D.d)) : Prop :=
  ∀ f, Compact.Read v b.gauge b.gauge (fun n => orient f (a n)) (s f)

variable {s : Bool → ℕ → Set (Loc D.d)} {a : ℕ → Arr D.d} {v w : ℝ}

lemma Readable.bounds (h : b.Readable v a s) (hw : v ≤ w) :
    ∀ᶠ n in atTop, (buffered v a s).Bounds b.gauge w n := by
  filter_upwards [eventually_all.mpr (fun f => (h f).bounds)] with n hn
  have lo := size_mono n (neg_le_neg hw)
  have hi := size_mono n hw
  refine ⟨fun f x hx => (hn f x hx).small.trans hi, ?_⟩
  intro f x hx
  exact ⟨fun _ hy => (hn f x hx).regular _ (ball_subset_ball lo hy),
    ((hn f x hx).bound.shrink lo).mono hi⟩

lemma Readable.predict (h : b.Readable v a s) : (buffered v a s).Predict b.gauge := by
  intro f ι C x hn hx hm
  exact (h f).predict hn hx hm

lemma Valid.short (h : b.Valid)
    {T : ℕ → Trip D.d}
    (src : ∀ n, (T n).src = b.anchor n)
    (dst : ∀ n, (T n).dst = b.anchor n)
    (ht : ∀ f, Compact.Routed (route b.k) T (!f) (s f)) :
    b.Readable (shortRead b.k) (fun n => (T n).go) s ∧
      b.Brief (buffered (shortRead b.k) (fun n => (T n).go) s) := by
  have start f n : (T n).start (!f) = b.anchor n := by
    cases f
    · exact dst n
    · exact src n
  have finish f n : (T n).finish (!f) = b.anchor n := by
    cases f
    · exact src n
    · exact dst n
  have ori f n : (T n).map (!f) = orient f (T n).go := by cases f <;> rfl
  constructor
  · intro f
    have r := (h.slots.short (ht f)).read
    simp only [start, finish, ori] at r
    exact r
  · intro f
    have r := (h.slots.short (ht f)).slot b.S.idx
      (Compact.thick _ (s f)) (.of_forall fun _ => Subset.rfl)
    simp only [start, finish, ori, Bool.not_not] at r
    exact r

end

end Batch
end OAI.MathematicalPhysics.NewtonianGravity.Three.Lab

end
