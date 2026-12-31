module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Four.Regular
public import OAI.MathematicalPhysics.NewtonianGravity.One.EntropyBasic

/-!
# Triple estimates for aim and delay

Paper I X.6–9. We use `Four.Regular` for two comparisons:

* `Leg.aim`. Negative triple energy of order `u²`, fast exterior mode
  x (speed v), perturbed from afar. At distance of order L (in v
  units) from launch, the triple initial data determine that mode
  velocity up to order 1/L (in those units).
* `Delay.pay`. Running backwards with perturbation, with a confinement
  assumption reflecting a gap Q. Get a log Q lower bound (up to
  losses) on weighted time spent in certain regions **in the isolated
  triple**. See “Delay by comparison” below.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Four

open Set Ul
open scoped Gauge Superscripts

variable [World]
variable {M : Three}

/-- Continue `Far` if third vectors approximate predictions to lower order.
Used both in ordinary and regular time. -/
lemma track {z : R → Modes M} {d : R → R} {a b : R}
    (p q : R → E)
    (cp : ∀ t ∈ uIcc a b, UContinuousAt p t)
    (cq : ∀ t ∈ uIcc a b, UContinuousAt q t)
    (size : ∀ t ∈ uIcc a b, 0 < d t ∧ un (p t) ≍₀ d t ∧ un (q t) ≍₀ d t)
    (cx : ∀ t ∈ uIcc a b, UContinuousAt (fun t => (z t).x) t)
    (cz : ∀ t ∈ uIcc a b, UContinuousAt (fun t => (z t).q) t)
    (ini : Far (z a) (d a))
    (step : ∀ t ∈ uIcc a b, (∀ s ∈ uIcc a t, Far (z s) (d s)) →
      un ((z t).x₁ - p t) ≺₀ d t ∧ un ((z t).x₂ - q t) ≺₀ d t) :
    ∀ t ∈ uIcc a b, Far (z t) (d t) := by
  let holds t := 4 * un ((z t).x₁ - p t) ≤ un (p t) ∧ 4 * un ((z t).x₂ - q t) ≤ un (q t)
  let better t := 4 * un ((z t).x₁ - p t) < un (p t) ∧ 4 * un ((z t).x₂ - q t) < un (q t)
  have fence : Fence (min a b) (max a b) holds better := by
    apply Fence.and
    · refine Fence.le (fun t ht => (UContinuousAt.const _).mul ?_) (fun t ht => (cp t ht).un)
      exact (((cx t ht).sub ((UContinuousAt.const _).smul (cz t ht))).sub (cp t ht)).un
    · refine Fence.le (fun t ht => (UContinuousAt.const _).mul ?_) (fun t ht => (cq t ht).un)
      exact (((cx t ht).add ((UContinuousAt.const _).smul (cz t ht))).sub (cq t ht)).un
  have improv t (ht : t ∈ uIcc a b) (g : ∀ s ∈ uIcc a t, Far (z s) (d s)) : better t := by
    unfold better
    trop [step t ht g, size t ht]
  have start : holds a := by
    have h := improv a left_mem_uIcc (by simpa using ini)
    exact ⟨h.1.le, h.2.le⟩
  obtain ⟨t, ht, tr, stop⟩ := fence.cut left_mem_uIcc right_mem_uIcc start
  have far s (hs : s ∈ uIcc a t) : Far (z s) (d s) := by
    have v := size _ (uIcc_subset_uIcc left_mem_uIcc ht hs)
    exact ⟨v.1, by trop [v, (tr s hs).1], by trop [v, (tr s hs).2]⟩
  obtain rfl := stop (improv t ht far)
  exact far

@[expose] public section

/-! ### Negative total energy -/

/-- Internal energy negative of order `u²`. -/
structure Low (z : Modes M) (u : R) : Prop where
  pos : 0 < u
  bp : 0 < z.b
  neg : z.H < 0
  size : z.H ≍₀ u²

/-- Local speed unit for blocks. -/
@[ultra] def Modes.speed (z : Modes M) (u : R) := u + 1 / sqrt z.ρ + un z.y

@[scoped trop_rule]
lemma speed_rule (z : Modes M) (u : R) :
    Trop.Rule (z.speed u) (z.speed u = u + 1 / sqrt z.ρ + un z.y) :=
  Eq.refl _

@[scoped trop_rule]
lemma diam_rule (z : Modes M) : Trop.Rule z.ρ (0 ≤ z.ρ) :=
  (un_nonneg _).trans (le_max_left ..)

variable {u d v : R}

section
variable {z : Modes M} {U S : R}

/-- The speed unit controls the state, in regular variables. -/
lemma Low.tame (e : Low z u) (f : Far z (S / U²)) (p : 0 < U) (unit : z.speed u ≍₀ U) :
    Tame z U S := by
  have sp := f.pos
  have bounds : u ≼₀ U ∧ un z.y ≼₀ U ∧ 1 ≼₀ S := by
    trop [e.pos, f.diam, sp, unit]
  have hot : 1 ≺₀ S → U ≼₀ u ∨ U ≼₀ un z.y := by
    trop [unit, f.diam]
  have pot : std M.a * std M.c / un z.x₁ + std M.b * std M.c / un z.x₂ ≼₀ U² / S := by
    trop [f.fst, f.snd]
  have n := e.neg
  have s := e.size
  unfold Modes.H at n s
  have slow : z.e ≼₀ U² := by trop [s, bounds, pot]
  have neg : 1 ≺₀ S → z.e < 0 ∧ U² ≼₀ z.e := by trop [n, s, pot, hot, p]
  refine ⟨⟨p, e.bp, ?_, slow⟩, f, bounds.2.2, bounds.2.1, neg⟩
  unfold Modes.e at neg
  trop [neg, f.binary]

lemma Modes.ρ_pos (b : 0 < z.b) : 0 < z.ρ := b.trans_le (le_max_left ..)

/-- Control of size on a block, including the local units. -/
structure Stage (z : Modes M) (u₀ U S : R) : Prop extends Tame z U S where
  unit : z.speed u₀ ≍₀ U

lemma Low.stage (e : Low z u) (f : Far z (S / U²)) (p : 0 < U) (unit : z.speed u ≍₀ U) :
    Stage z u U S :=
  ⟨e.tame f p unit, unit⟩

lemma Modes.Nearest.far (n : z.Nearest) (bp : 0 < z.b) : Far z z.ρ := by
  have h : un z.x₁ ≍₀ un z.x₂ := by
    trop [congrArg un z.x₁_sub_x₂, n.1, n.2]
  refine ⟨ρ_pos bp, ?_, ?_⟩ <;> unfold ρ <;> trop [h, n.1]

/-- Size in local units. -/
@[ultra] def Modes.size (z : Modes M) (u : R) := z.ρ * (z.speed u)²

/-- The stage with canonical parameters U and S. -/
lemma Low.canonical (e : Low z u) (f : Far z d) :
    Stage z u (z.speed u) (z.size u) := by
  have p : 0 < z.speed u := by trop [e.pos]
  unfold Modes.size
  exact e.stage (f.resize (by trop [p, Modes.ρ_pos e.bp]) (by trop [p, f.diam])) p (by trop)

/-! ### Fast escape -/

/-- Fast at distance d, with speed of order v. -/
structure Fast (z : Modes M) (d v : R) : Prop extends Far z d where
  vp : 0 < v
  y : un z.y ≍₀ v
  large : 1 ≺₀ d * v²

lemma Fast.tiny (h : Fast z d v) (e : Low z u) : z.b ≺₀ d := by
  trop [(e.canonical h.toFar).b, e.pos, h.y, h.large]

lemma Fast.x_size (h : Fast z d v) (e : Low z u) : un z.x ≍₀ d := by
  have g := h.fst
  unfold Modes.x₁ at g
  trop [g, h.tiny e]

private lemma ballistic (h : Fast z d v) (e : Low z u) {t : R} (sign : 0 ≤ t * inn z.x z.y) :
    un (z.x + t • z.y) ≍₀ d + |t| * v := by
  have id : (un (z.x + t • z.y))² =
      (un z.x)² + 2 * (t * inn z.x z.y) + (un (t • z.y))² := by
    transfer
    rw [norm_add_sq_real, real_inner_smul_right]
  trop [id, sign, h.x_size e, h.y, h.pos, h.vp]

end

namespace Leg
variable {z w : R → Modes M} {r s : R}

/-- Throughout, triple energy low, and perturbations as from beyond
(or at) a distance of order the diameter. -/
structure Good (B : Leg z r) (u : R) : Prop where
  low ⦃t⦄ : t ∈ Icc 0 r → Low (z t) u
  rem ⦃t⦄ : t ∈ Icc 0 r → Remote (z t) (B.P t) (B.F t) (z t).ρ

namespace Good
variable {B : Leg z r} {a b t : R} (g : B.Good u)
include g

private lemma gravity (ht : t ∈ Icc 0 r) (f : Far (z t) d) :
    un (B.P t) ≼₀ (z t).b / d³ ∧ un (B.F t) ≼₀ 1 / d² :=
  f.gravity (g.rem ht) f.diam.2

/-- If the exterior mode is fast, it escapes at least on the side
where ballistic extrapolation is outgoing. -/
lemma escape (ha : a ∈ Icc 0 r) (hb : b ∈ Icc 0 r) (init : Fast (z a) d v)
    (sign : 0 ≤ (b - a) * inn (z a).x (z a).y) :
    Fast (z b) (d + |b - a| * v) v := by
  have inc := uIcc_subset_Icc ha hb
  have dpos := init.pos
  have vp := init.vp
  let far t := Far (z t) (d + |t - a| * v)
  have speed t (ht : t ∈ Icc 0 r) (f : ∀ s ∈ uIcc a t, far s) :
      un ((z t).y - (z a).y) ≺₀ v := by
    suffices h : un ((z t).y - (z a).y) ≼₀ 1 / (d * v) by trop [h, init.large]
    refine ray_bound (fun t => (z t).y) dpos vp (fun s hs => ?_)
    have si := uIcc_subset_Icc ha ht hs
    exact ⟨_, B.dy si, (g.gravity si (f s hs)).2⟩
  have fast t (ht : t ∈ Icc 0 r) (f : ∀ s ∈ uIcc a t, far s) :
      Fast (z t) (d + |t - a| * v) v :=
    ⟨f t right_mem_uIcc, vp, by trop [speed t ht f, init.y],
      by trop [dpos, vp, init.large]⟩
  apply fast b hb
  let p t := (z a).x + (t - a) • (z a).y
  have cp : ∀ t ∈ uIcc a b, UContinuousAt p t := fun _ _ =>
    (UContinuousAt.const _).add ((UContinuousAt.id.sub (.const _)).smul (.const _))
  refine track p p cp cp ?_ (fun t h => (B.dx (inc h)).continuous)
    (fun t h => (B.dq (inc h)).continuous) ?_ ?_
  · intro t ht
    have sign' : 0 ≤ (t - a) * inn (z a).x (z a).y := by
      rcases mem_uIcc.mp ht with h | h
      · trop [sign, sub_nonneg.mpr h.1, sub_le_sub h.2 (le_refl a)]
      · trop [sign, sub_nonpos.mpr h.2, sub_le_sub h.1 (le_refl a)]
    have h := ballistic init (g.low ha) sign'
    exact ⟨by trop [dpos, vp], h, h⟩
  · rw [sub_self, abs_zero, zero_mul, add_zero]
    exact init.toFar
  · intro t ht f
    have ti := inc ht
    have tiny := (fast t ti f).tiny (g.low ti)
    have x : un ((z t).x - p t) ≺₀ d + |t - a| * v := by
      obtain ⟨s, hs, m⟩ := affine (fun t => (z t).x) a t (z a).y
      have si := uIcc_subset_Icc ha ti hs
      have y := speed s si fun r hr => f r (uIcc_subset_uIcc left_mem_uIcc hs hr)
      unfold p
      trop [m (B.dx si), y, dpos, vp]
    rw [Modes.x₁, sub_right_comm, Modes.x₂, add_sub_right_comm]
    trop [x, tiny]

end Good

variable {B : Leg z r} {C : Leg w s} {L τ : R}

/-! ### Forward comparison for the aim -/

/-- Launch going out fast at speed scale v; here L is the length scale
(in v units) over which we'll run the forward comparison. -/
structure Forward (B : Leg z r) (u v d L : R) : Prop extends B.Good u where
  start : Fast (z 0) d v
  sign : 0 ≤ inn (z 0).x (z 0).y
  uv : u ≼₀ v
  size : d * v² ≼₀ L
  pos : 0 < L
  length : r ≍₀ L / v³
  distant ⦃t⦄ : t ∈ Icc 0 r → Remote (z t) (B.P t) (B.F t) (L / v²)

namespace Forward

variable (g : B.Forward u v d L) (c : B.Clock 0)
include g

lemma escape_at {t : R} (ht : t ∈ Icc 0 r) : Fast (z t) (d + t * v) v := by
  have p := sub_nonneg.mpr ht.1
  simpa only [abs_of_nonneg ht.1, sub_zero] using
    g.escape B.zero_mem ht g.start (mul_nonneg p g.sign)

private lemma params : 0 < v ∧ 0 < d ∧ 1 ≺₀ d * v² ∧ d * v² ≼₀ L :=
  ⟨g.start.vp, g.start.pos, g.start.large, g.size⟩

private lemma unit {t : R} (ht : t ∈ Icc 0 r) : (z t).speed u ≍₀ v := by
  have h := g.escape_at ht
  trop [h.diam, h.large, h.y, g.uv, (g.low ht).pos]

private lemma span (h : τ ∈ c.I) :
    c.t τ ≼₀ τ / v² ∧ τ * min (τ²) (1 / v²) ≼₀ c.t τ := by
  have sz t (ht : t ∈ Icc 0 r) : Tame (z t) v ((d + t * v) * v²) := by
    refine (g.low ht).tame ?_ g.start.vp (g.unit ht)
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ g.start.vp.ne')]
    exact (g.escape_at ht).toFar
  have inc t (ht : t ∈ Icc 0 τ) : c.t t ∈ Icc 0 r := c.maps (Icc_subset_Icc_right h.2 ht)
  have pair t (ht : t ∈ Icc 0 τ) : Pair (c.z t) v := (sz _ (inc t ht)).toPair
  rw [show c.t τ = c.t τ - c.t 0 by rw [c.zero, sub_zero]]
  refine ⟨c.forward h pair, c.backward h pair ?_⟩
  intro t ht
  have s := sz _ (inc t ht)
  unfold Clock.P
  trop [(g.gravity (inc t ht) s.toFar).1, s.b, s.big]

private lemma total : c.last * v ≍₀ L := by
  have s := g.span c c.last_mem
  rw [c.final] at s
  trop [s, g.length, g.params]

private lemma safe (h : τ ∈ c.I) : Safe (c.z τ) (c.P τ) (c.F τ) v (d * v² + v * τ) L := by
  have ht := c.maps h
  refine ⟨(g.low ht).tame ?_ g.start.vp (g.unit ht), g.pos,
    by trop [g.total c, g.size, h.1, h.2], g.distant ht⟩
  refine (g.escape_at ht).resize (by trop [g.params, h.1]) ?_
  trop [g.span c h, ht.1, h.1, g.params]

private lemma reset (h : τ ∈ c.I) (len : τ * v ≍₀ L) :
    un ((z r).y - (c.z τ).y) ≼₀ v / L := by
  rw [← show z (c.t c.last) = z r by rw [c.final]]
  change un ((c.z _).y - (c.z τ).y) ≼₀ _
  obtain ⟨s, hs, m⟩ := umvt_id (fun s => (c.z s).y) h.2
  have si : s ∈ c.I := ⟨h.1.trans hs.1, hs.2⟩
  have ok := g.safe c si
  trop [m (c.dy si), ok.fields.2, ok.b, g.params, g.total c, h.1, len, hs.1]

end Forward

/-- Comparing two outgoing launches with the same internal data.
This will give the aim window directly in each fiber (the isolated
triple need not be used here). -/
lemma aim (g : B.Forward u v d L) (g' : C.Forward u v d L)
    (same : z 0 = w 0) :
    un ((z r).y - (w s).y) ≼₀ v / L := by
  obtain ⟨a⟩ := B.clock B.zero_mem
  obtain ⟨b⟩ := C.clock C.zero_mem
  obtain ⟨τ, h, j, len⟩ : ∃ τ ∈ a.I, τ ∈ b.I ∧ τ * v ≍₀ L :=
    let h := le_min a.nonneg b.nonneg
    ⟨_, ⟨h, min_le_left ..⟩, ⟨h, min_le_right ..⟩,
      by trop [g.total a, g'.total b]⟩
  have s := stability h j (fun _ i => g.safe a (Icc_subset_Icc_right h.2 i))
    (fun _ i => g'.safe b (Icc_subset_Icc_right j.2 i)) (Or.inl g.start.large)
  have z : a.z 0 = b.z 0 := by unfold Clock.z; rw [a.zero, b.zero, same]
  rw [z, Modes.gap_self, zero_add] at s
  have c := close_of_gap g.start.vp (g.safe a h).s s
  rw [← sub_add_sub_cancel _ (a.z τ).y, ← sub_sub_sub_cancel_right (a.z τ).y _ (b.z τ).y]
  trop [g.reset a h len, g'.reset b j len, c.y, (g.safe a h).size]

end Leg

/-! ### Ordered charts of a triple -/

abbrev I₃ := Fin 3
abbrev Q₃ := Config I₃ 2
abbrev Z₃ := Phase I₃ 2

/-- Mass triple for the isolated or actual motion. -/
structure Trio where
  m : Mass I₃
  pos : m.Pos

/-- Index for triple charts. -/
abbrev Chart := Equiv.Perm I₃

namespace Trio
variable (T : Trio) (i : Chart)

def weights : Three :=
  ⟨T.m (i 0), T.m (i 1), T.m (i 2), T.pos _, T.pos _, T.pos _⟩

@[ultra] def edge (z : Ul Q₃) (a b : I₃) := z (std a) - z (std b)
@[ultra] def small (z : Ul Q₃) := edge z (i 0) (i 1)
@[ultra] def big (z : Ul Q₃) := edge z (i 2) (i 0) + (T.weights i).β • small i z

/-- Reading the two modes in a given ordering. -/
def chart (z : Ul Z₃) : Modes (T.weights i) :=
  ⟨small i z.fst, small i z.snd, T.big i z.fst, T.big i z.snd⟩

lemma edge₁ (z : Ul Z₃) : edge z.fst (i 2) (i 0) = (T.chart i z).x₁ :=
  (add_sub_cancel_right ..).symm

lemma edge₂ (z : Ul Z₃) : edge z.fst (i 2) (i 1) = (T.chart i z).x₂ := by
  have h : edge z.fst (i 2) (i 1) = edge z.fst (i 2) (i 0) + (T.chart i z).q :=
    (sub_add_sub_cancel ..).symm
  rw [h, T.edge₁]
  apply add_eq_of_eq_sub'
  rw [← neg_sub, Modes.x₁_sub_x₂, neg_neg]

section Labels
omit [World]

/-- Check an undirected property of edges in any one chart. -/
lemma edges {p : I₃ → I₃ → Prop} (flip : ∀ a b, p a b → p b a)
    (h₀ : p (i 0) (i 1)) (h₁ : p (i 2) (i 0)) (h₂ : p (i 2) (i 1)) :
    ∀ a b, a ≠ b → p a b := by
  rw [← i.forall_congr_right]
  intro a
  rw [← i.forall_congr_right]
  intro b h
  have cases3 (x : I₃) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
  rcases cases3 a with rfl | rfl | rfl <;> rcases cases3 b with rfl | rfl | rfl <;>
    first | exact (h rfl).elim | assumption | apply flip; assumption

lemma ne₀ : i 0 ≠ i 1 := i.injective.ne (by decide)
lemma ne₁ : i 2 ≠ i 0 := i.injective.ne (by decide)
lemma ne₂ : i 2 ≠ i 1 := i.injective.ne (by decide)

end Labels

lemma nearest (z : Ul Z₃) : ∃ i, (T.chart i z).Nearest := by
  obtain ⟨i, h⟩ := Finite.exists_min fun i => (T.chart i z).b
  refine ⟨i, ?_, ?_⟩
  · rw [← T.edge₁]
    exact h (((Equiv.swap 0 1).trans (Equiv.swap 1 2)).trans i)
  · rw [← T.edge₂]
    exact h ((Equiv.swap 0 2).trans i)

lemma edge_symm (z : Ul Q₃) (a b : I₃) : edge z a b = -edge z b a := (neg_sub ..).symm

lemma edge_le (z : Ul Z₃) : ∀ a b, a ≠ b → un (edge z.fst a b) ≤ (T.chart i z).ρ := by
  refine edges i ?_ ?_ ?_ ?_
  · intro a b h
    rwa [edge_symm, un_neg]
  · exact le_max_left ..
  · rw [T.edge₁]
    exact (le_max_left ..).trans (le_max_right ..)
  · rw [T.edge₂]
    exact (le_max_right ..).trans (le_max_right ..)

lemma diam (j : Chart) (z : Ul Z₃) : (T.chart i z).ρ = (T.chart j z).ρ := by
  have h i j : (T.chart i z).ρ ≤ (T.chart j z).ρ := by
    refine max_le (T.edge_le j z _ _ (ne₀ i)) (max_le ?_ ?_)
    · rw [← T.edge₁]
      exact T.edge_le j z _ _ (ne₁ i)
    · rw [← T.edge₂]
      exact T.edge_le j z _ _ (ne₂ i)
  exact le_antisymm (h i j) (h j i)

end Trio

/-!
### Delay by comparison with an isolated triple

Paper I X.8–9. Core deterministic lemma `Delay.pay`.

Q is the expansion ratio (gap) from checkpoint to launch, L is the
radius at launch in units u. We run backwards, comparing an isolated
triple Z with the actual triple W. The local cost counts blocks in Z
that are "active": the diameter isn't large, or the exterior speed is
low. Later a volume bound will pay for the weighted time spent by Z in
active states.

Key is to show `log Q` is paid in this way. The block comparison only
needs to last until we have the payment up to polynomial factors of D.
There can't be early termination for a fast exit from the active region:
the comparison is still too good, and we'd get the same kind of escape
in W, contradicting confinement at one of the endpoints.

We implement the iteration with an internal reachability predicate.
We don't need all the block witnesses. We use a geometric counter h;
one step multiplies by D. At each step track the payment so far,
witnessed by a compact set of (time, fee) pairs in the active region.
-/

/-- Motion in a fixed chart on 0 to τ (a sufficiently long horizon in ordinary time).
Both the isolated triple and the actual triple will satisfy this.
Stronger control of perturbations during the initial portion. -/
structure Horizon (z : R → Modes M) (u L τ : R) extends Leg z τ where
  pos : 0 < L
  size : L ≼₀ τ * u³
  good : toLeg.Good u
  distant ⦃t⦄ : t ∈ Icc 0 τ → t * u³ ≺₀ L → Remote (z t) (P t) (F t) (L / u²)

/-- Active states (with fee) in the isolated backward sweep. -/
@[ultra] def Modes.Active (z : Modes M) (u D fee : R) : Prop :=
  z.Nearest ∧
  (z.ρ * u² ≤ D ^ (8 : ℕ) ∨ (un z.y)² * z.ρ ≤ D ^ (8 : ℕ)) ∧
  fee ∈ Icc 0 (z.speed u / z.ρ)

@[ultra] def Trio.Active (T : Trio) (Z : Ul Z₃) (u D fee : R) : Prop :=
  ∃ i, (T.chart i Z).Active u D fee

abbrev Path₃ := R → Ul Z₃

def Trio.atTime (T : Trio) (i : Chart) (Z : Path₃) (t : R) := T.chart i (Z t)

/-- Setting for the delay lower bound (Z supposed to model the isolated
triple, but the perturbation bounds suffice).
`past` captures confinement of the actual triple at the horizon τ.
The powers of D are for slack (further losses in the bound are acceptable). -/
structure Delay (T : Trio) (Z W : Path₃) (u L τ Q D : R) where
  internalZ : Internal Z
  internalW : Internal W
  dp : 0 < D
  big : 1 ≺₀ D
  qp : 0 < Q
  large : 1 ≺₀ Q
  margin : D ^ (10 : ℕ) * Q ≼₀ L
  left (i) : Horizon (T.atTime i Z) u L τ
  right (i) : Horizon (T.atTime i W) u L τ
  past (i) : (T.atTime i W τ).ρ * u² ≼₀ L / sqrt Q
  initial : ∃ i, T.atTime i Z 0 = T.atTime i W 0 ∧
    (T.atTime i Z 0).Nearest ∧ (T.atTime i Z 0).size u ≤ D⁴

end -- public section

variable {u U S A L D τ : R}

section
variable {z w : Modes M} {d : R}

/-! ### Short blocks

Given room, in a stage at local units U with exterior size S (in those units), we can
spend regular duration of order `S/D` (local units). So if we have stages at
two matched times, we can do another block. For duration estimates use
`Regular` (`Leg.Clock.forward` and `backward`). Compare on the two blocks,
with `stability`, giving the discrepancy bound at the new matched times. -/

lemma Far.speed_congr (g : Far z d) (h : Far w d) (p : 0 < u)
    (shift : un (w.y - z.y) ≺₀ z.speed u) : w.speed u ≍₀ z.speed u := by
  trop [p, g.diam, h.diam, shift]

lemma Stage.size (g : Stage z u U S) : z.size u ≍₀ S := by
  unfold Modes.size
  trop [g.diam, g.unit, g.u]

lemma shift_third (q : un (z.q - w.q) ≺₀ d) (x : un (z.x - w.x) ≺₀ d) :
    un (z.x₁ - w.x₁) ≺₀ d ∧ un (z.x₂ - w.x₂) ≺₀ d := by
  unfold Modes.x₁ Modes.x₂
  rw [sub_sub_sub_comm, ← smul_sub, add_sub_add_comm, ← smul_sub]
  trop [q, x]

lemma Stage.transfer_to (g : Stage z u U S) (e : Low w u) (h : Close z w U S A)
    (small : A * S ≺₀ 1) : Stage w u U S := by
  have shift := shift_third (z := z) (w := w) (d := S / U²)
    (by trop [h.q, small, g.params]) (by trop [h.x, small, g.params])
  have f : Far w (S / U²) := ⟨g.pos, by trop [g.fst, shift], by trop [g.snd, shift]⟩
  have y : un (w.y - z.y) ≺₀ z.speed u := by
    rw [← neg_sub, un_neg]
    trop [h.y, g.unit, g.u, small]
  exact e.stage f g.u ((g.speed_congr f e.pos y).trans g.unit)

lemma Close.resize (h : Close z w U S A) {U' S' : R}
    (u : U ≍₀ U') (s : S ≍₀ S') : Close z w U' S' A :=
  ⟨by trop [u, s, h.q], by trop [u, s, h.v], by trop [u, s, h.x],
    by trop [u, s, h.y], by trop [u, h.e], h.k⟩

namespace Leg

variable {ζ : R → Modes M} {r a : R} {B : Leg ζ r}

/-- Short regular time stays in a stage. -/
lemma Good.short (g : B.Good u) (c : B.Clock a)
    (init : Stage (c.z 0) u U S) (h : τ ∈ c.I) (span : τ * U ≺₀ S) :
    Stage (c.z τ) u U S := by
  have par := init.params
  have inc : uIcc 0 τ ⊆ c.I := uIcc_subset_Icc c.zero_mem h
  let far t := Far (c.z t) (S / U²)
  have range t (ht : t ∈ uIcc 0 τ) : t * U ≺₀ S := by
    rw [uIcc_of_le h.1] at ht
    trop [ht.1, ht.2, span]
  have here t (ht : t ∈ uIcc 0 τ) (f : ∀ s ∈ uIcc 0 t, far s) :
      Stage (c.z t) u U S := by
    -- Already under the Far assumption, y changes little.
    have e := g.low (c.maps (inc ht))
    have endf := f t right_mem_uIcc
    refine e.stage endf init.u ((init.speed_congr endf e.pos ?_).trans init.unit)
    obtain ⟨s, hs, m⟩ := umvt_id (fun t => (c.z t).y) (inc ht).1
    have si := Icc_subset_Icc_right (inc ht).2 hs
    have fs : Far (c.z s) _ := f s (Icc_subset_uIcc hs)
    have force : un (c.F s) ≼₀ 1 / (S / U²)² := (g.gravity (c.maps si) fs).2
    trop [m (c.dy si), fs.binary, force, range t ht, par, init.unit]
  apply here τ right_mem_uIcc
  refine track _ _ (fun _ _ => .const _) (fun _ _ => .const _)
    (fun _ _ => ⟨init.pos, init.fst, init.snd⟩)
    (fun _ ht => (c.dx (inc ht)).continuous)
    (fun _ ht => (c.dq (inc ht)).continuous) init.toFar ?_
  intro t ht f
  have all s (hs : s ∈ uIcc 0 t) : s ∈ c.I ∧ Stage (c.z s) u U S :=
    let hu := uIcc_subset_uIcc left_mem_uIcc ht hs
    ⟨inc hu, here s hu fun r hr => f r (uIcc_subset_uIcc left_mem_uIcc hs hr)⟩
  apply shift_third
  · obtain ⟨s, hs, m⟩ := plain (fun t => (c.z t).q) 0 t
    obtain ⟨si, v⟩ := all s hs
    trop [m (c.dq si), range t ht, v.v, par]
  · obtain ⟨s, hs, m⟩ := plain (fun t => (c.z t).x) 0 t
    obtain ⟨si, v⟩ := all s hs
    trop [m (c.dx si), range t ht, v.b, v.y, par]

lemma Clock.onto_prefix (c : B.Clock a) (h : τ ∈ c.I) {t : R}
    (ht : t ∈ Icc a (c.t τ)) : ∃ s ∈ Icc 0 τ, c.t s = t := by
  obtain ⟨s, hs, e, -⟩ := ufirst h.1
    (fun _ hs => (c.dt (Icc_subset_Icc_right h.2 hs)).continuous)
    (fun _ _ => .const t) (c.zero.le.trans ht.1) ht.2
  exact ⟨s, hs, e⟩

end Leg

/-!
### Changing the pair in a triple

For the delay comparison we run a block in a chart determined by a closest
pair at the start, then re-select a closest pair for the next block.
If the old pair doesn't work, all distances are of the unit order at
the local scale, so there is no singularity in the change.
-/

/-- If the block-end chart doesn't already use a closest pair,
all edges are macroscopic at the local scale. -/
lemma Stage.change (g : Stage z u U S) (n : ¬ z.Nearest) :
    S ≍₀ 1 ∧ z.b ≍₀ 1 / U² := by
  unfold Modes.Nearest at n
  trop [n, g.b, g.fst, g.snd, g.params]

/-- In a chart with all edges at the local scale, discrepancy can be read
directly in Cartesian coordinates. -/
structure Cartesian (z w : Modes M) (U A : R) : Prop where
  q : Twin A (1 / U²) z.q w.q
  x : Twin A (1 / U²) z.x w.x
  p : Twin A U z.p w.p
  y : Twin A U z.y w.y

lemma Close.cartesian (h : Close z w U S A) (g : Stage z u U S) (n : ¬ z.Nearest)
    (small : A ≺₀ 1) : Cartesian z w U A := by
  obtain ⟨s, b⟩ := g.change n
  have b' : 1 / U² ≼₀ w.b := by trop [b, h.q, s, small]
  have q : Twin A (1 / U²) z.q w.q :=
    ⟨g.b, by trop [b, h.q, s, small], by trop [h.q, s]⟩
  have v : Twin A (1 / U) z.v w.v :=
    ⟨g.v, by trop [g.v, h.v, s, small], by trop [h.v, s]⟩
  refine ⟨q, ⟨by trop [g.x, s], by trop [g.x, h.x, s, small], by trop [h.x, s]⟩, ?_,
    ⟨g.y, by trop [g.y, h.y, s, small], by trop [h.y, s]⟩⟩
  have eq (z : Modes M) (bp : z.b ≠ 0) : z.p = z.b⁻¹ • z.v := (inv_smul_smul₀ bp _).symm
  rw [eq z g.bp.ne', eq w (by trop [b', g.u])]
  exact ((q.norm.inv b.2 b').smul v).resize (by trop)

lemma Cartesian.close (c : Cartesian z w U A) (b : 1 / U² ≼₀ z.b)
    (small : A ≺₀ 1) : Close z w U 1 A := by
  have b' : 1 / U² ≼₀ w.b := by trop [b, small, c.q.delta]
  have pot : Twin A (U²) (M.m / z.b) (M.m / w.b) := by
    rw [div_eq_mul_inv, div_eq_mul_inv M.m]
    exact ((c.q.norm.inv b b').cmul _ (by trop)).resize (by trop)
  have ps := c.p.norm.sq
  have e : Twin A (U²) z.e w.e := by
    unfold Modes.e
    rw [div_eq_inv_mul, div_eq_inv_mul ((un w.p)²)]
    exact (ps.cmul _ (by trop)).sub pot
  have k : Twin A 1 z.k w.k :=
    (((c.q.inner c.p).smul c.p).resize (by trop)).sub (((ps.sub pot).smul c.q).resize (by trop))
  exact ⟨c.q.delta.trans (by trop), (c.q.norm.smul c.p).delta.trans (by trop),
    c.x.delta.trans (by trop), c.y.delta.trans (by trop), by trop [e.delta],
    k.delta.trans (by trop)⟩

namespace Trio

variable {T : Trio} {i : Chart} {Z W : Ul Z₃}

lemma edge_twin {x y : Ul Q₃} {s : R}
    (q : Twin A s (small i x) (small i y))
    (p : Twin A s (T.big i x) (T.big i y)) (j : Chart) :
    Twin A s (small j x) (small j y) ∧ Twin A s (T.big j x) (T.big j y) := by
  have h₁ : Twin A s (edge x (i 2) (i 0)) (edge y (i 2) (i 0)) := by
    simpa only [big, add_sub_cancel_right] using p.sub (q.csmul (T.weights i).β (by trop))
  have h : ∀ a b, a ≠ b → Twin A s (edge x a b) (edge y a b) := by
    refine edges i ?_ q h₁ ?_
    · intro a b v
      rw [edge_symm x, edge_symm y]
      exact v.neg
    · simpa only [small, edge, sub_add_sub_cancel] using h₁.add q
  have q' := h _ _ (ne₀ j)
  exact ⟨q', (h _ _ (ne₁ j)).add (q'.csmul _ (by trop))⟩

lemma rechart (c : Cartesian (T.chart i Z) (T.chart i W) U A) (j : Chart) :
    Cartesian (T.chart j Z) (T.chart j W) U A := by
  obtain ⟨q, x⟩ := edge_twin (T := T) (i := i) (x := Z.fst) (y := W.fst) c.q c.x j
  obtain ⟨p, y⟩ := edge_twin (T := T) (i := i) (x := Z.snd) (y := W.snd) c.p c.y j
  exact ⟨q, x, p, y⟩

/-- Can re-select nearest pair at the end of a block. -/
lemma reset (g : Stage (T.chart i Z) u U S)
    (h : Close (T.chart i Z) (T.chart i W) U S A)
    (up : 0 < u) (small : A ≺₀ 1) :
    ∃ j, (T.chart j Z).Nearest ∧ (T.chart j Z).speed u ≍₀ U ∧
      (T.chart j Z).size u ≍₀ S ∧ Close (T.chart j Z) (T.chart j W) U S A := by
  by_cases n : (T.chart i Z).Nearest
  · exact ⟨i, n, g.unit, g.size, h⟩
  obtain ⟨s, b⟩ := g.change n
  have all : ∀ a b, a ≠ b → 1 / U² ≼₀ un (edge Z.fst a b) := by
    refine edges i ?_ b.2 ?_ ?_
    · intro a b v
      rwa [edge_symm, un_neg]
    · rw [T.edge₁]; trop [g.fst, s]
    · rw [T.edge₂]; trop [g.snd, s]
  obtain ⟨j, jn⟩ := T.nearest Z
  have c := rechart (h.cartesian g n small) j
  have base : u ≼₀ U := by trop [up, g.unit]
  have d : (T.chart j Z).ρ ≍₀ 1 / U² := by
    rw [T.diam j i]
    trop [g.diam, s]
  have p : (T.chart j Z).speed u ≍₀ U := by trop [up, base, d, c.y.left, g.u]
  exact ⟨j, jn, p, by unfold Modes.size; trop [p, d, s, g.u],
    (c.close (all _ _ (ne₀ j)) small).resize (by trop) s.symm⟩

end Trio

end

/-! ### Leaving room to take a block -/

namespace Horizon
variable {z : R → Modes M} (H : Horizon z u L τ) {a X : R}

/-- Both the elapsed time (u units) and local size S fit in a budget X.
There's still plenty of time and good control left. -/
structure Room (H : Horizon z u L τ) (U S X a : R) : Prop where
  ap : 0 ≤ a
  early : a * u³ ≼₀ X
  init : Stage (z a) u U S
  size : S ≼₀ X
  tiny : X ≺₀ L

include H
lemma up : 0 < u := (H.good.low H.zero_mem).pos

lemma has (ap : 0 ≤ a) (early : a * u³ ≺₀ L) : a ∈ Icc 0 τ :=
  ⟨ap, by trop [early, H.size, H.nonneg]⟩

namespace Room
variable {H} (p : H.Room U S X a)
include p

lemma base : u ≼₀ U := by trop [p.init.unit, H.up]
lemma mem : a ∈ Icc 0 τ := H.has p.ap (p.early.trans_lt p.tiny)

variable {c : H.Clock a} {s : R}

lemma inside (m : s ∈ c.I) (b : s * U ≺₀ S) : Stage (c.z s) u U S :=
  H.good.short c (by unfold Leg.Clock.z; rw [c.zero]; exact p.init) m b

lemma more (m : s ∈ c.I) (b : s * U ≺₀ S) : H.Room U S X (c.t s) := by
  have f := c.forward m fun _ h =>
    (p.inside (Icc_subset_Icc_right m.2 h) (by trop [b, h.1, h.2])).toPair
  rw [c.zero] at f
  exact {p with
    ap := (c.maps m).1
    early := by trop [b, p.base, p.size, p.early, f]
    init := p.inside m b
  }

lemma avail (c : H.Clock a) (m : 0 ≤ s) (b : s * U ≺₀ S) : s ∈ c.I := by
  refine ⟨m, le_of_not_gt fun gt => ?_⟩
  have h := (p.more c.last_mem (by trop [b, gt, c.nonneg])).early
  rw [c.final] at h
  trop [h, H.size, p.tiny]

lemma safe (c : H.Clock a) (b : s * U ≺₀ S) {t} (h : t ∈ Icc 0 s) :
    Safe (c.z t) (c.P t) (c.F t) U (S + U * t) L := by
  have at_t : t * U ≺₀ S := by trop [b, h.1, h.2]
  have q := p.more (p.avail c h.1 at_t) at_t
  have par := p.init.params
  refine ⟨(H.good.low q.mem).tame (q.init.resize (by trop [par, h.1])
    (by trop [at_t])) p.init.u q.init.unit, H.pos, by trop [p.size, p.tiny, at_t], ?_⟩
  exact (H.distant q.mem (q.early.trans_lt q.tiny)).shrink
    (by trop [H.pos, par]) (by trop [p.base, H.up])

lemma duration (c : H.Clock a) (m : 0 ≤ s) (b : s * U ≺₀ S) :
    s * min (s²) (1 / U²) ≼₀ c.t s - a := by
  have back := c.backward (p.avail c m b) (fun _ h => (p.safe c b h).toPair) fun _ h =>
    by trop [(p.safe c b h).fields.1, (p.safe c b h).big]
  rwa [c.zero] at back

/-- Fast at a state with room: hence wide at one endpoint. -/
lemma detect (hot : 1 ≺₀ S / U² * (un (z a).y)²) :
    S / U² ≼₀ (z 0).ρ ∨ un (z a).y * L / u³ ≼₀ (z τ).ρ := by
  have fast : Fast (z a) (S / U²) (un (z a).y) :=
    ⟨p.init.toFar, by trop [hot], by trop, hot⟩
  rcases le_total (inn (z a).x (z a).y) 0 with sign | sign
  · left
    have e := H.good.escape p.mem H.zero_mem fast
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr p.ap) sign)
    trop [e.diam, fast.pos]
  · right
    have e := H.good.escape p.mem H.end_mem fast (mul_nonneg (sub_nonneg.mpr p.mem.2) sign)
    trop [e.diam, fast.pos, H.size, p.early, p.tiny]

end Room
end Horizon

/-! ### Iterating the comparison -/

namespace Delay

open MeasureTheory

/-- Progress h paid for on isolated side by time a. -/
@[ultra] def Credit (T : Trio) (Z : Path₃) (u D h a : R) : Prop :=
  ∃ s : Ul (Set (ℝ × ℝ)), std IsCompact s ∧
    log h ≤ D ^ (6 : ℕ) * std (volume.prod volume).real s ∧
    ∀ w ∈ s, w.fst ∈ Ico 0 a ∧ T.Active (Z w.fst) u D w.snd

/-- Invariant at a matched pair of times, witnessing progress h.
The bounds (for times, size, discrepancy) allow for losses by bounded
factors at each step, by budgeting a factor of D. We'll iterate until
h reaches or exceeds √Q. -/
@[ultra] def Reach (T : Trio) (Z W : Path₃) (u L D : R) (h : R) : Prop :=
  ∃ a b, 0 ≤ a ∧ a * u³ ≤ D⁴ * h ∧ 0 ≤ b ∧ b * u³ ≤ D⁴ * h ∧
    Credit T Z u D h a ∧
    ∃ i,
      let z := T.atTime i Z a
      z.Nearest ∧ z.size u ≤ D⁴ * h ∧
      z.gap (T.atTime i W b) (z.speed u) (z.size u) ≤ h / L²

lemma iterate (p : R → Prop) (hint : Internal (fun h => std (p h))) (stop : R)
    (d : 1 < D) (ini : p 1)
    (step : ∀ h, 1 ≤ h → h < stop → p h → p (h * D)) :
    ∃ h, stop ≤ h ∧ p h := by
  obtain ⟨f, eq⟩ := hint
  have : p = fun h => holds (f h) := by
    funext h
    rw [eq, holds_std]
  rw [this] at ini step ⊢
  transfer [ini, step, d]
  rename_i i
  generalize f.rep i = pReal, stop.rep i = stop, D.rep i = D
  intro p0 pstep pd
  by_contra! fail
  have lt x (h : pReal x) : x < stop := lt_of_not_ge fun e => fail x e h
  have all (n : ℕ) : pReal (D ^ n) := by
    induction n with
    | zero => rw [pow_zero]; exact p0
    | succ n ih =>
      rw [pow_succ]
      exact pstep _ (one_le_pow₀ pd.le) (lt _ ih) ih
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt stop pd
  exact lt_asymm hn (lt _ (all n))

variable {T : Trio} {Z W : Path₃} {Q : R}
variable (g : Delay T Z W u L τ Q D)
include g

lemma pos : 0 < L := (g.left 1).pos

lemma up : 0 < u := (g.left 1).up

lemma start : Reach T Z W u L D 1 := by
  obtain ⟨i, eq, n, s⟩ := g.initial
  have h : 0 * u³ ≤ D⁴ * 1 := by trop
  refine ⟨0, 0, le_rfl, h, le_rfl, h, ?_, i, n, by rwa [mul_one], ?_⟩
  · obtain ⟨_, rfl⟩ := g.internalZ
    transfer
    exact ⟨∅, isCompact_empty, by simp, by simp⟩
  · rw [← eq, Modes.gap_self]
    trop

/-- Pay for a new block by adding a rectangle (on its first half). -/
lemma extend {a b r h : R} (credit : Credit T Z u D h a) (hp : 0 < h) (ap : 0 ≤ a)
    (ab : a < b) (rp : 0 ≤ r)
    (act : ∀ t ∈ Icc a b, ∀ f ∈ Icc 0 r, T.Active (Z t) u D f)
    (gain : D ≤ D ^ (6 : ℕ) * (((b - a) / 2) * r)) :
    Credit T Z u D (h * D) b := by
  obtain ⟨_, rfl⟩ := g.internalZ
  transfer [hp, ap, ab, rp, g.dp, act, gain, credit]
  rename_i w
  generalize h.rep w = h, a.rep w = a, b.rep w = b, D.rep w = D, r.rep w = r
  rintro hp ap ab rp dp act gain ⟨s, k, bound, inside⟩
  let c := (b - a) / 2 + a
  have ac : a ≤ c := le_add_of_nonneg_left (half_pos (sub_pos.mpr ab)).le
  have cb : c < b := add_lt_of_lt_sub_right (half_lt_self (sub_pos.mpr ab))
  let rect := Icc a c ×ˢ Icc 0 r
  have rc : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  refine ⟨s ∪ rect, k.union rc, ?_, ?_⟩
  · have dis : Disjoint s rect :=
      disjoint_left.mpr fun x hx hy => (inside x hx).1.2.not_ge hy.1.1
    rw [measureReal_union' dis k.measurableSet k.measure_lt_top.ne rc.measure_lt_top.ne,
      Real.log_mul hp.ne' dp.ne', mul_add]
    refine add_le_add bound ((Real.log_le_self dp.le).trans ?_)
    unfold rect
    rw [measureReal_prod_prod, Real.volume_real_Icc_of_le ac,
      Real.volume_real_Icc_of_le rp, sub_zero, show c - a = _ from add_sub_cancel_right ..]
    exact gain
  · rintro x (hs | hr)
    · obtain ⟨⟨l, r⟩, ok⟩ := inside x hs
      exact ⟨⟨l, r.trans ab⟩, ok⟩
    · have lt := hr.1.2.trans_lt cb
      exact ⟨⟨ap.trans hr.1.1, lt⟩, act _ ⟨hr.1.1, lt.le⟩ _ hr.2⟩

lemma initial_diam (i) : (T.atTime i W 0).ρ * u² ≼₀ D⁴ := by
  obtain ⟨j, eq, _, h⟩ := g.initial
  have e : (T.atTime i W 0).ρ = (T.atTime j W 0).ρ := T.diam ..
  rw [e, ← eq]
  unfold Modes.size at h
  trop [g.up, h]

/-- Times matched with controlled discrepancy, with room to take
another block. Similar to the time and state conditions of `Reach`:
we don't need the payment, nearest pair condition or exact inequalities
while studying a block. -/
structure Match (i : Chart) (h U S a b : R) : Prop where
  one : 1 ≤ h
  run : h < sqrt Q
  left : (g.left i).Room U S (D⁴ * h) a
  bp : 0 ≤ b
  early : b * u³ ≼₀ D⁴ * h
  near : Close (T.atTime i Z a) (T.atTime i W b) U S (h / L²)

namespace Match
variable {g} {i : Chart} {a b h : R} (k : g.Match i h U S a b)
include k

lemma tiny : h / L² * S ≺₀ 1 / S := by
  trop [k.one, k.run, g.margin, k.left.size, k.left.init.params, g.big]

lemma right : (g.right i).Room U S (D⁴ * h) b := by
  have mem := (g.right i).has k.bp (k.early.trans_lt k.left.tiny)
  refine ⟨k.bp, k.early, ?_, k.left.size, k.left.tiny⟩
  exact k.left.init.transfer_to ((g.right i).good.low mem) k.near
    (by trop [k.tiny, k.left.init.big])

/-- If wide, actual exterior speed is low by the two endpoints. -/
lemma cool (wide : D⁴ ≺₀ S / U² * u²) :
    (un (T.atTime i W b).y)² * (S / U²) ≼₀ D⁴ := by
  refine Gauge.not_lt.mp fun hot => ?_
  rcases k.right.detect (by trop [hot, g.big]) with e | e
  · trop [e, g.initial_diam i, wide]
  trop [e, g.past i, hot, k.right.size, k.right.base, k.one, k.run, g.up, g.pos, g.large]

lemma active (f) (hf : f ∈ Icc 0 (U³ / (S * D))) :
    T.Active (Z a) u D f := by
  have x := k.left.init
  by_cases n : (T.atTime i Z a).Nearest
  · refine ⟨i, ?_⟩
    change (T.atTime i Z a).Active _ _ _
    refine ⟨n, ?_, hf.1, hf.2.trans (by trop [x.unit, x.params, x.diam, g.up, g.big, g.dp])⟩
    by_cases wide : D⁴ ≺₀ S / U² * u²
    · right
      trop [k.cool wide, x.diam, k.near.y, k.tiny, x.params, g.big]
    · left; trop [wide, x.diam, g.big]
  -- If not nearest, the chart must be small.
  obtain ⟨j, nj⟩ := T.nearest (Z a)
  have d : (T.chart j (Z a)).ρ ≍₀ S / U² := by
    rw [T.diam j i]
    exact x.diam
  have small := (x.change n).1
  exact ⟨j, nj, .inl (by trop [small, d, k.left.base, g.big]),
    hf.1, hf.2.trans (by trop [d, small, x.params, g.up, g.big, g.dp])⟩

/-- Move to another match by equal regular durations. -/
lemma move (c : (g.left i).Clock a) (d : (g.right i).Clock b)
    {s} (m : 0 ≤ s) (span : s * U ≺₀ S) :
    g.Match i h U S (c.t s) (d.t s) := by
  have l := k.left.avail c m span
  have r := k.right.avail d m span
  have p := k.right.more r span
  refine ⟨k.one, k.run, k.left.more l span, p.ap, p.early, ?_⟩
  have close := stability l r (fun _ => k.left.safe c span)
    (fun _ => k.right.safe d span) (by trop [span])
  unfold Leg.Clock.z at close
  rw [c.zero, d.zero] at close
  exact (close_of_gap k.left.init.u (by trop [m, k.left.init.params])
    (close.trans (show _ ≼₀ h / L² by trop [k.near.gap, k.one]))).resize
      (by trop) (by trop [span])

/-- With the new payment, re-select the pair; losses fit in the next budgets. -/
lemma reset (paid : Credit T Z u D (h * D) a) :
    Reach T Z W u L D (h * D) := by
  refine ⟨a, b, k.left.ap, by trop [k.left.early, k.one, g.dp, g.big],
    k.bp, by trop [k.early, k.one, g.dp, g.big], paid, ?_⟩
  unfold Trio.atTime
  obtain ⟨j, n, v, s, c⟩ := Trio.reset (Z := Z a) (W := W b) k.left.init k.near g.up
    (by trop [k.tiny, k.left.init.big])
  refine ⟨j, n, by trop [s, k.left.size, k.one, g.dp, g.big], ?_⟩
  have bd := (c.resize v.symm s.symm).gap
  trop [bd, k.one, g.pos, g.dp, g.big]

/-- Advance by one comparison block (regular length S/D in local units).
At all times on the isolated side, still matched, hence active. -/
lemma advance (paid : Credit T Z u D h a) :
    Reach T Z W u L D (h * D) := by
  obtain ⟨c⟩ := (g.left i).clock k.left.mem
  obtain ⟨d⟩ := (g.right i).clock k.right.mem
  have par := k.left.init.params
  obtain ⟨s, sp, len⟩ : ∃ s, 0 ≤ s ∧ s * U ≍₀ S / D :=
    ⟨S / (D * U), by trop [par, g.dp], by trop [par]⟩
  have span : s * U ≺₀ S := by trop [par, len, g.big]
  apply (k.move c d sp span).reset
  have lower : S / (U³ * D³) ≼₀ c.t s - a := by
    trop [k.left.duration c sp span, len, par, g.big]
  have lat : 0 < c.t s - a := by
    trop [lower, par, g.dp, sub_nonneg.mpr (c.zero.ge.trans (c.mono sp))]
  apply g.extend paid (by trop [k.one]) k.left.ap (sub_pos.mp lat)
    (r := U³ / (S * D)) (by trop [par, g.dp])
  · intro t ht
    obtain ⟨_, j, rfl⟩ := c.onto_prefix (k.left.avail c sp span) ht
    exact (k.move c d j.1 (by trop [span, j.1, j.2])).active
  · trop [lower, lat, par, g.dp, g.big]

end Match

lemma step {h} (one : 1 ≤ h) (run : h < sqrt Q)
    (p : Reach T Z W u L D h) : Reach T Z W u L D (h * D) := by
  obtain ⟨a, b, ap, ea, bp, eb, paid, i, n, s, k⟩ := p
  have tiny : D⁴ * h ≺₀ L := by trop [g.margin, one, run, g.big]
  have early := Gauge.of_le ⊥ (by trop [ap, g.up]) ea
  have low := (g.left i).good.low ((g.left i).has ap (early.trans_lt tiny))
  have x := low.canonical (n.far low.bp)
  exact Match.advance (g := g) (i := i) (b := b)
    ⟨one, run, ⟨ap, early, x, Gauge.of_le _ x.s.le s, tiny⟩,
    bp, by trop [bp, eb, g.up], close_of_gap x.u x.s (Gauge.of_le _ (Modes.gap_nonneg ..) k)⟩ paid

/-- Weighted active time pays (up to polynomial factors) the log gap. -/
public lemma pay :
    ∃ C : Cloud (ℝ × ℝ), (∀ w ∈ C.set, 0 ≤ w.fst ∧ T.Active (Z w.fst) u D w.snd) ∧
      log Q ≼₀ D ^ (6 : ℕ) * C.mass := by
  obtain ⟨h, stop, a, b, -, -, -, -, ⟨s, k, bound, inside⟩, -⟩ :=
    iterate (Reach T Z W u L D) (by
      obtain ⟨_, rfl⟩ := g.internalZ
      obtain ⟨_, rfl⟩ := g.internalW
      transfer; trivial) (sqrt Q)
      (by trop [g.dp, g.big]) g.start (fun _ => g.step)
  have qp : 1 < Q := by trop [g.qp, g.large]
  have est : 0 < log Q ∧ log Q / 2 ≤ log h := by
    transfer [stop, qp]
    intro stop qp
    have p := one_pos.trans qp
    rw [← Real.log_sqrt p.le]
    exact ⟨Real.log_pos qp, Real.log_le_log (Real.sqrt_pos_of_pos p) stop⟩
  refine ⟨⟨s, k, (Cloud.measureReal_pos (volume.prod volume) _).mp (by trop [bound, est])⟩,
    fun w hw => ⟨(inside w hw).1.1, (inside w hw).2⟩, ?_⟩
  change _ ≼₀ _ * std Cloud.volR s
  trop [bound, est, Cloud.measureReal_asymp (volume.prod volume) s]

end Delay
end OAI.MathematicalPhysics.NewtonianGravity.One.Four
