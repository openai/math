module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Berth
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Panel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.PacketAlgebra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Staff.Primed.DeterminantPricingAndQuietInverse
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Definition

/-!
# Rough data and real coercivity tests

We now work on the real side. Our input data:
`Booking`, a format to cover both coercivity (see `Breach` here)
and unit calls (see Stamp.lean). Besides packet and momentum-law data,
we need regularity/support of a density on physical space, known
through the panel (the placement depending on label and angular offset).
This density is the field to which we apply the projection in the law.

* `Bead.board`: get density estimates from a covector on flat labels.
* `send_bead`: in particular, push a packet by any section.
* `catch_trial`: booking for coercivity. We use the panel depending on
  ticket (high tests: probe-free panel), offset zero.

See [Berth.lean](../Berth.lean) for `Coerces` and `Loaded`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Hold

open Set Filter
open Cargo
open scoped FastNormed FastVector FastPacket Topology ContDiff

variable {p : CostBounds} {c : Camera p} {f : Staff} {v : StaffView} {q : Ticket}
variable {x : R3} {k : Cargo.Field} {t : ℝ} {b : Ang}

/-! ## Common record for both kinds of cargo calls -/

abbrev Fiber := R3 → R3

/-- Flat packet label components to physical density (still at labels). -/
abbrev unpack (v : StaffView) (k : Cargo.Field) (t : ℝ) (z : World) :=
  transp (v.F t z).inverse (k t z)

/-- A physical density and its correspondence with a section at offset $b$. -/
structure Bead (c : Camera p) (v : StaffView) (k : Cargo.Field) (t : ℝ) (b : Ang)
    (m : Fiber) (e : ℝ) : Prop where
  smooth : ContDiff ℝ 1 m
  norm (y) : ‖m y‖ ≤ p.V ^ 50
  deriv (y) : ‖fderiv ℝ m y‖ ≤ p.V ^ 50
  compact : Function.support m ⊆ ChamberPackets.slice (v.y t) b '' cabins c 200
  fits : ∀ x ∈ c.C 800, ‖m (v.y t (x, b)) - unpack v k t (x, b)‖ ≤ e

/-- Data card for both uses. -/
structure Draft where
  q : Ticket
  k : Cargo.Field
  /-- Call physical density in actual section. -/
  m : WallField
  /-- Incident field (zero for coercivity). -/
  w : WallField
  /-- Flat label launch. -/
  launch : Fiber
  /-- Primitive and correspondence error. -/
  fare : ℝ

/-- Projection (on compactly supported momenta). -/
abbrev pn (m : Fiber) := biotSavart 0 (curl m)

namespace Draft

variable (d : Draft)

abbrev car (f : Staff) := d.q.view f
abbrev y (f : Staff) (s : ℝ) (x : R3) := (d.car f).y s (x, 0)
abbrev disc (c : Camera p) (t s : ℝ) (x : R3) := d.q.discount c t s x
abbrev total (s : ℝ) (y : R3) := pn (d.m s) y + d.w s y

/-- Velocity to momentum rate. -/
def turn (f : Staff) (s : ℝ) (x : R3) :=
  cross (((d.car f).F s (x, 0)).inverse (d.total s (d.y f s x)))
    ((d.car f).η (x, 0))

abbrev row (c : Camera p) (f : Staff) (t : ℝ) (x : R3) (s : ℝ) :=
  d.disc c t s x • d.turn f s x

end Draft

/-- Common format. Primitive billed at offset zero;
density launching the velocity (modulo the ambient wind)
also through that section. -/
structure Booking (c : Camera p) (f : Staff) (d : Draft) : Prop
    extends Staff.Primed f c where
  valid : d.q.Valid p
  parcel : Parcel c d.q 100 d.k (p.a 919) (p.x 26)
  funds : (p.x 0.1)⁻¹ ≤ d.fare
  limit : d.fare ≤ 1
  high : d.q.n ≠ 0 → d.launch = 0 ∧ p.V⁻¹ ≤ d.fare
  bead (t : ℝ) : t ∈ f.period → Bead c (d.car f) d.k t 0 (d.m t) d.fare
  wind (t : ℝ) : t ∈ f.period → ∀ y, ‖d.w t y‖ ≤ p.a 955
  charge (t : ℝ) : t ∈ f.period → ∀ x ∈ c.C 800,
    Charge f.a t (d.k t (x, 0) - d.launch x) (d.row c f t x) d.fare

lemma view_panel (g : f.Primed c) (q : Ticket) : f.Panel c (q.view f) := by
  unfold Ticket.view
  split
  · exact g.woven.panel
  · exact g.woven.muted

lemma Booking.panel {d} (g : Booking c f d) : f.Panel c (d.car f) :=
  view_panel g.toPrimed d.q

/-! ## Support, price and movement of a packet -/

section

lemma weight (o : c.Ok) (q : Ticket) : Subrate (q.weight c) := by
  unfold Ticket.weight
  split
  · exact o.weights.law _
  · constructor <;> simp

variable {i : ℝ}

lemma big (o : c.Ok) : c.C 800 ⊆ c.C 1000 :=
  o.C.mono (by norm_num)

lemma work (o : c.Ok) (hx : x ∈ c.C 1000) : c.e x ∈ c.work :=
  mem_closedBall_zero_iff.mpr (o.inside_of_le hx (by norm_num))

lemma fwd (a : f.Panel c v) (hx : x ∈ c.C 1000) (t b) :
    v.Y t (c.e x, b) = v.y t (x, b) :=
  (a.flat t b hx).self_of_nhds

lemma y_norm (o : c.Ok) (a : f.Panel c v) (hx : x ∈ c.C 1000) (t b) :
    ‖v.y t (x, b)‖ ≤ p.a 879 := by
  rw [← fwd a hx]
  exact (a.jet t b _ (work o hx)).norm_le

/-- Packet rates for doing the horizontal tests later. -/
abbrev Pass (c : Camera p) (q : Ticket) (k : Cargo.Field) : Prop :=
  Packet c 2 (q.weight c) (10 * p.M) k (p.a 930) (p.x 40)

variable {A B : ℝ} [p.Ready]

omit [p.Ready] in
lemma pass (o : c.Ok)
    (a : Parcel c q i k B A) (b : B ≤ p.a 930) (r : A ≤ p.x 40) : Pass c q k :=
  (a.raise (by omega)).weaken (weight o _) b r

lemma packet_sharp {n : ℕ} (o : c.Ok)
    (a : Packet c 2 (q.weight c) n k B A)
    (h : n ≤ 10 * p.M) (t β) :
    Sharp p 2 (ChamberPackets.slice (k t) β) (p.a 702 * B) := by
  have j : (n : ℝ) ≤ 10 * p.M := by exact_mod_cast h
  exact ((a.strong (by spend []) (weight o _) β).sharp t).weaken (by spend [j, a.nonneg])

lemma Pass.sharp (f : Pass c q k) (o : c.Ok) (t β) :
    Sharp p 2 (ChamberPackets.slice (k t) β) (p.a 931) :=
  (packet_sharp o f le_rfl t β).weaken (by spend [])

lemma Pass.norm (f : Pass c q k) (o : c.Ok) (t z) : ‖k t z‖ ≤ p.a 931 :=
  (f.sharp o t z.2).norm_le (mem_univ z.1)

lemma Pass.lip (f : Pass c q k) (o : c.Ok) (t z z') :
    ‖k t z - k t z'‖ ≤ p.V ^ 2 * ‖z - z'‖ := by
  have j := Ultra.lip o.toFlatOk (f.ultra t) (B := p.a 931) (by spend [])
    (fun b => (f.sharp o t b).order (by decide)) z' z
  rw [dist_eq_norm, dist_eq_norm] at j
  spend [j]

namespace Booking

variable {d : Draft}

lemma pass (g : Booking c f d) : Pass c d.q d.k :=
  Hold.pass g.ok g.parcel (by spend []) (by spend [])

lemma pos (g : Booking c f d) : 0 < d.fare := by spend [g.funds]

end Booking

end

/-! ## One derivative for moving compact densities -/

section

lemma norm_transp_apply (L : R3 →L[ℝ] R3) (x : R3) : ‖transp L x‖ ≤ ‖L‖ * ‖x‖ :=
  ((transp L).le_opNorm x).trans_eq (by rw [norm_transp])

variable {m y : Fiber}

/-- Get smoothness via local inversion. -/
lemma through
    (j : ContDiffAt ℝ 1 y x)
    (u : (fderiv ℝ y x).IsInvertible)
    (h : ContDiffAt ℝ 1 (m ∘ y) x) :
    ContDiffAt ℝ 1 m (y x) := by
  obtain ⟨L, e⟩ := u
  have d := (j.differentiableAt (by simp)).hasFDerivAt
  rw [← e] at d
  let n : (1 : WithTop ℕ∞) ≠ 0 := by simp

  have v : ContDiffAt ℝ 1 (m ∘ y) (j.localInverse d n (y x)) := by
    rwa [j.localInverse_apply_image d n]
  exact (v.comp _ (j.to_localInverse d n)).congr_of_eventuallyEq
    ((j.hasStrictFDerivAt' d n).eventually_right_inverse.mono (fun _ e => congrArg m e.symm))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma one_jet [p.Ready] {u : R3 → E} {A : ℝ}
    (h : Sharp p 1 u A) (a : A ≤ p.V) (x) :
    JetBoundAt 1 1 1 u x (p.V ^ 2) := by
  have j := h.jetOn x trivial
  exact ((j.scale (a := p.V) (by spend [])).shrink (by spend [])).weaken
    (by rw [pow_one, sq]; exact mul_le_mul_of_nonneg_left a (by spend []))

/-- Also get derivative estimate. -/
lemma pull_back [p.Ready]
    (j : ContDiffAt ℝ 1 y x)
    (u : (fderiv ℝ y x).IsInvertible)
    (i : ‖(fderiv ℝ y x).inverse‖ ≤ p.V)
    (h : JetBoundAt 1 1 1 (m ∘ y) x (p.V ^ 20)) :
    JetBoundAt 1 1 1 m (y x) (p.V ^ 50) := by
  have s := through j u h.smooth
  have d := fderiv_comp x (s.differentiableAt (by simp)) (j.differentiableAt (by simp))
  have e : fderiv ℝ m (y x) = (fderiv ℝ (m ∘ y) x).comp (fderiv ℝ y x).inverse := by
    rw [d, ContinuousLinearMap.comp_assoc, u.self_comp_inverse]
    rfl
  refine ⟨s, ?_⟩
  rw [jetNorm_one, e, max_eq_right zero_le_one, one_mul]
  refine (add_le_add h.norm_le (ContinuousLinearMap.opNorm_comp_le ..)).trans ?_
  spend [h.fderiv_le one_pos le_rfl, i]

end

/-! ## Compact density credentials through a panel -/

section

variable {m z : Fiber}

lemma y_smooth (o : c.Ok) (a : f.Panel c v) (t b) (hx : x ∈ c.C 1000) :
    ContDiffAt ℝ 1 (ChamberPackets.slice (v.y t) b) x :=
  (((a.moves b).good.smooth t).comp o.e).contDiffAt.of_le (by simp)
    |>.congr_of_eventuallyEq (a.flat t b hx).symm

lemma place_closed (o : c.Ok) (a : f.Panel c v) (t b) :
    IsClosed (ChamberPackets.slice (v.y t) b '' cabins c 200) := by
  have s : cabins c 200 ⊆ c.C 1000 := o.cabins_inside (by norm_num) (by norm_num)
  exact ((o.compact.of_isClosed_subset (o.cabins_closed _) s).image_of_continuousOn
    (fun _ hx => (y_smooth o a t b (s hx)).continuousAt.continuousWithinAt)).isClosed

variable [p.Ready]

lemma room (o : c.Ok) (hx : x ∈ cabins c 200) : c.C 800 ∈ 𝓝 x :=
  mem_interior_iff_mem_nhds.mp (o.C.inner ⟨le_rfl, by norm_num⟩ (by norm_num)
    (o.cabins_inside (by norm_num) le_rfl hx))

/-- Send by the inverse-transpose rule. Accuracy need not
be perfect: compare to a nearby packet, not necessarily z itself. -/
lemma Bead.board (o : c.Ok) (a : f.Panel c v)
    {e : ℝ}
    (support : Function.support m ⊆ ChamberPackets.slice (v.y t) b '' cabins c 200)
    (h : ∀ x ∈ cabins c 200, JetBoundAt 1 1 1 z x (p.V ^ 10))
    (eq : ∀ x ∈ c.C 800, m (v.y t (x, b)) = transp (v.F t (x, b)).inverse (z x))
    (close : ∀ x ∈ c.C 800, p.a 879 * ‖z x - k t (x, b)‖ ≤ e) :
    Bead c v k t b m e := by
  let Y := ChamberPackets.slice (v.y t) b
  have all y : JetBoundAt 1 1 1 m y (p.V ^ 50) := by
    by_cases i : y ∈ Y '' cabins c 200
    · obtain ⟨x, hx, rfl⟩ := i
      have xx : x ∈ c.C 1000 := o.cabins_inside (by norm_num) (by norm_num) hx
      have inv := a.trim.inv t (x, b) xx
      have ne := a.det_ne t (x, b) xx
      refine pull_back (y_smooth o a _ _ xx)
        (mat_isInvertible.mpr ne) (inv.trans (by spend [])) ?_
      have j := a.trim.active t b x (o.cabins_mono (by norm_num) hx)
      have u := Staff.Primed.inverseJet (p := p)
        ((j.order (by decide)).weaken (by spend [])) ne inv
      exact ((u.mat_transp.order (by decide)).clm_apply (h _ hx)).weaken
        (by spend []) |>.congr (eventually_of_mem (room o hx) (fun _ h => eq _ h))
    · refine (JetBoundAt.zero_of_notMem ?_).weaken (by spend [])
      exact fun e => i (closure_minimal support (place_closed o a t b) e)

  refine ⟨contDiff_iff_contDiffAt.mpr (fun y => (all y).smooth),
    fun y => (all y).norm_le,
    fun y => ((all y).fderiv_le one_pos le_rfl).trans_eq (div_one _), support, ?_⟩
  intro x hx
  rw [eq x hx, unpack, ← map_sub]
  exact (norm_transp_apply ..).trans ((mul_le_mul_of_nonneg_right
    (a.trim.inv _ _ (big o hx)) (norm_nonneg _)).trans (close _ hx))

end

/-! ## Density sent by any packet -/

/-- Density sent from wall labels by the selected panel. -/
def sent (v : StaffView) (t : ℝ) (b : Ang) (w : Fiber) : Fiber :=
  w ∘ Function.invFun (ChamberPackets.slice (v.Y t) b)

lemma sent_at (a : f.Panel c v) (hx : x ∈ c.C 1000) (w : Fiber) :
    sent v t b w (v.y t (x, b)) = w (c.e x) := by
  rw [← fwd a hx]
  exact congrArg w ((a.moves b).inv_apply t (c.e x))

/-- Compact support through the wall-flat match. -/
lemma sent_support (o : c.Ok) (a : f.Panel c v) {w}
    (h : Function.support w ⊆ c.e '' cabins c 200) :
    Function.support (sent v t b w) ⊆ ChamberPackets.slice (v.y t) b '' cabins c 200 := by
  intro y hy
  obtain ⟨x, hx, e⟩ := h hy
  have j : x ∈ c.C 1000 := o.cabins_inside (by norm_num) (by norm_num) hx
  exact ⟨x, hx, (fwd a j _ _).symm.trans (by
    rw [e]
    exact (a.moves b).apply_inv t y)⟩

/-- Physical density of a packet. -/
def send (c : Camera p) (v : StaffView) (k : Cargo.Field) (t : ℝ) (b : Ang) : Fiber :=
  sent v t b (c.push (ChamberPackets.slice (unpack v k t) b))

lemma velocity_send (a : f.Panel c v) (hx : x ∈ c.C 1000) (k) :
    velocity c v k t (x, b) = pn (send c v k t b) (v.y t (x, b)) := by
  rw [← fwd a hx]
  rfl

/-- Send through any offset. -/
lemma send_bead [p.Ready] {e : ℝ}
    (o : c.Ok) (a : f.Panel c v)
    (h : Pass c q k) (l : Lives (k t) (cabins c 200)) (e0 : 0 ≤ e) :
    Bead c v k t b (send c v k t b) e := by
  refine .board (z := ChamberPackets.slice (k t) b) o a ?_ ?_ ?_ ?_
  · refine sent_support o a ((o.push_support _).trans (image_mono ?_))
    intro x hx
    by_contra n
    apply hx
    rw [ChamberPackets.slice, unpack, l x n, map_zero]
  · intro x _
    exact (one_jet ((h.sharp o t b).order (by decide)) (by spend []) x).weaken (by spend [])
  · intro x hx
    rw [send, sent_at a (big o hx), o.push_e _ (big o hx)]
    rfl
  · intro _ _
    rwa [ChamberPackets.slice, sub_self, norm_zero, mul_zero]

/-! ## Booking for coercivity tests -/

lemma view_live (g : f.Primed c) (q : Ticket) : Lives (q.view f).η (cabins c 100) := by
  have h := g.slate.live.mono (g.ok.cabins_mono (show 0 ≤ 100 from by norm_num))
  unfold Ticket.view
  split
  · exact h
  · have e : mode 0 f.η = f.o.η := g.slate.eta.mean 0
    exact e ▸ h.mode _

/-- Corresponding draft. -/
def trial (c : Camera p) (f : Staff) (q : Ticket) (k : Cargo.Field) : Draft where
  q := q
  k := k
  m t := send c (q.view f) k t 0
  w := 0
  launch := 0
  fare := q.error p

lemma row_trial (g : f.Primed c) (hx : x ∈ c.C 800) (t) :
    (trial c f q k).row c f t x =
      fun s => q.discount c t s x • kick c (q.view f) k s (x, 0) := by
  ext s : 1
  rw [kick, velocity_send (view_panel g q) (big g.ok hx), Draft.row, Draft.turn,
    Draft.total, show (trial c f q k).w = 0 from rfl, Pi.zero_apply, Pi.zero_apply, add_zero]
  rfl

variable [p.Ready]

/-- A booking breaching coercivity (essentially: allow a factor two
and retain what we need of the booking). -/
structure Breach (c : Camera p) (f : Staff) (d : Draft) : Prop where
  booking : Booking c f d
  zero : d.launch = 0
  calm : d.w = 0
  fare : d.fare = d.q.error p
  price : ∀ t z, ‖d.k t z‖ ≤ p.a 899.5
  bad : ∃ t x, t ∈ f.period ∧ x ∈ cabins c 200 ∧ ‖d.q.tariff p‖ ≤ 2 * ‖d.k t (x, 0)‖

/-- If coercivity fails, get a booking witnessing it at offset zero.
Though we also have the Col sampling lemma, doing this on
the real side saves having to manage which phases/offsets reduce. -/
lemma catch_trial (g : f.Primed c) (e : ¬ Coerces c f) :
    ∃ d, Breach c f d := by
  by_contra! n
  apply e
  intro q v k a r
  -- Get a booking (independently of any smallness conclusion).
  have book : Booking c f (trial c f q k) := by
    obtain ⟨lo, hi⟩ : q.error p ∈ Icc ((p.x 0.1)⁻¹) 1 := by
      unfold Ticket.error
      split <;> constructor <;> spend []
    have pos := (show 0 ≤ (p.x 0.1)⁻¹ by spend []).trans lo
    refine
      { toPrimed := g
        valid := v
        parcel := { a with
          toPacket := a.weaken (weight g.ok q) (by spend []) (by spend []) }
        funds := lo
        limit := hi
        high := fun (n : q.n ≠ 0) => ⟨rfl, ?_⟩
        bead := ?_
        wind := fun _ _ _ => norm_zero.trans_le (by spend [])
        charge := ?_ }
    · change _ ≤ q.error p
      rw [Ticket.error, ite_eq_right n]
      spend []
    · intro t _
      exact send_bead g.ok (view_panel g q) (pass g.ok a (by spend []) (by spend []))
        ((a.lives t).mono (g.ok.cabins_mono (by norm_num))) pos
    · intro t ht x hx
      rw [row_trial g hx]
      change Charge _ _ (k t (x, 0) - 0) _ (q.error p)
      rw [sub_zero]
      by_cases n : x ∈ cabins c 100
      · exact r t ht x n
      rw [a.lives t x n]
      simp only [kick, view_live g q x n, cross_zero_right, smul_zero]
      exact ⟨_, intervalIntegrable_const (c := (0 : R3)), fun _ _ => by simpa, by simpa⟩
  -- Now any too-large value would give a breach.
  intro t ht z
  have b : 0 ≤ q.tariff p := by unfold Ticket.tariff; split <;> spend []
  refine ((a.ultra t).sample_value g.ok.toFlatOk (a.cyclic t)
    (B := q.tariff p / 2) ?_ 0 ?_ z).trans (by spend [b])
  · unfold Ticket.tariff; split <;> spend []
  intro x
  by_cases h : x ∈ cabins c 100
  · by_contra! big
    refine n _ ⟨book, rfl, rfl, rfl, ?_, t, x, ht,
      g.ok.cabins_mono (by norm_num) h, ?_⟩
    · intro s y
      exact ((packet_sharp g.ok a.toPacket (by omega) s y.2).norm_le
        (mem_univ y.1)).trans (by spend [])
    · change ‖q.tariff p‖ ≤ _
      rw [Real.norm_of_nonneg b]
      exact ((div_lt_iff₀' (by norm_num)).mp big).le
  rw [a.lives t x h]
  spend [b]

end PressureFeedback.ChamberPackets.Hold

end

end OAI.MathematicalPhysics.NavierStokes
