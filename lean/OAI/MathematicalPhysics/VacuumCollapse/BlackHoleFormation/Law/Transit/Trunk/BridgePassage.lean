module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transit.Trunk.BridgeSlide

/-!
# Following a signal from the deep chamber

Lift signals to the pulse region, where we have the shift lemma. Up
to pulse entry the lifted signals also work for every other parameter;
this is where we use that the early core is frozen.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transit.Trunk

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Filter Set Physical Pulse SmoothBranching.Ultra Transport SmoothBranching.World
open scoped Topology

/-- Any arrival through E from deep enough must be shallow. Apply
the market bound: the deeper region on section zero trivially satisfies
any required obstruction on a (shallower) collar. -/
lemma shallow [Chamber.API] {ρ c z} (m : Market ρ c) (pr : Premium c z)
    {q : Hy (V 4)} (mq : Ev (q ∈ Chamber.pre c))
    (reach : ∀ n, Ev (Chamber.reach c {q} n)) :
    -c.h.gap q ≺ 1 := by
  refine near_zero_iff.mp (tendsto_order.2 ⟨fun _ l =>
    mq.mono fun k => l.trans (neg_pos.mpr k.2), ?_⟩)
  intro _ l
  obtain ⟨δ, pos, lt⟩ := exists_between l
  obtain ⟨C, _, e⟩ := Chamber.API.compare m pr pos zero_lt_one
  obtain ⟨n, f⟩ := e.exists
  obtain ⟨d, low⟩ := exists_lt (bill c z n - C)
  filter_upwards [reach n] with _ r
  refine lt_of_not_ge fun bad => (lt_sub_iff_add_lt.mp low).not_ge ((f d _).1 ?_ r)
  rintro _ _ _ k rfl
  exact (lt.not_ge (bad.trans k)).elim

variable {a : Hearth} {L : Beacon} {F : ℝ → Ferry}
  {I : Set ℝ} {u : ∀ x, Setup a L (F x)} (h : Trunk I u)

include h

lemma costs {r} (i : r ∈ I) :
    ∃ K, EarlyRecord (u r).scene a.c (u r).seat.panel a.c.T 1 K :=
  let ⟨_, _, g⟩ := h.ready i
  ⟨_, g.record _ (le_max_left _ _) (le_max_right _ _)⟩

@[expose] public def Reached {f : Ferry} (u : Setup a L f) (p : V 4) (y : u.scene.N) :=
  u.scene.h.Causal u.scene.D (u.seat.panel p) y

lemma follow {r} (i : r ∈ I) {T} (t : T ⊆ (u r).scene.D \ (u r).scene.R)
    {p} (hp : p ∈ iCoords)
    (yes : Accepted (u r).scene T ((u r).seat.panel p)) :
    ∃ q ∈ Chamber.pre a.c, q 0 = 0 ∧ Accepted (u r).scene T ((u r).rear q) ∧
      (∀ x ∈ I, Reached (u x) p ((u x).rear q)) ∧
      ∀ n, -p 0 ≤ seam a.c n → Chamber.reach a.c {q} n := by
  obtain ⟨_, r⟩ := h.costs i
  obtain ⟨_, m, g⟩ := yes
  obtain ⟨_, k, le, e, ok⟩ := r.liftArrowI hp (t m) g
  obtain ⟨q, f, time, signal⟩ := r.liftE k (t m) ok
  refine ⟨q, f.right_mem, time, ⟨_, m, signal⟩, ?_,
    fun _ l => ⟨_, q, le.trans l, f, time, rfl⟩⟩
  intro x j
  obtain ⟨_, s⟩ := h.costs j
  exact (s.pushI e).trans (s.pushE f)

lemma good_scene {r} (i : r ∈ I) : (u r).scene.h.GoodOn (u r).scene.D :=
  let ⟨_, _, g⟩ := h.ready i
  g.deck.goodOn.mono g.deck.DA

variable [Lor.PathTheory]

lemma up_loft {y w} {U} (tr : y = w ∨ (loft a).g.Chron U y w)
    (safe : ∀ z ∈ U, z ∈ (loft a).K ∧ 0 < (loft a).q z)
    {r} (i : r ∈ I) {p}
    (got : Reached (u r) p ((u r).seat.future y)) :
    Reached (u r) p ((u r).seat.future w) := by
  rcases tr with rfl | tr
  · exact got
  obtain ⟨_, _, g⟩ := h.ready i
  refine Lor.Causal.trans got (Lor.Chron.causal
    (((g.stairs_portal.mono ?_).chron_fwd tr).mono ?_) (h.good_scene i))
  · exact fun _ m => (safe _ m).1
  · rintro _ ⟨z, j, rfl⟩
    obtain ⟨k, pos⟩ := safe _ j
    exact (u r).scene.E0D ((g.incidence.future k).mpr (neg_pos.mp pos))

attribute [local irreducible] Old.Web.addr

/-- From any successful deep observation, we get:
* a point at the pulse entry, reachable for *all* experiments;
* a very shallow macro landing that can attain the target;
* a ride between the two. -/
public theorem passage [Deck.API] [Old.AddressAPI] [Chamber.API]
    {ρ z} (m : Market ρ a.c) (pr : Premium a.c z)
    {b : Hy ℝ} (i : Ev (b ∈ I))
    {T : Ultra.Family (Set (u b).scene.N)}
    (t : Ev (T ⊆ (u b).scene.D \ (u b).scene.R))
    {p : Hy (V 4)} (hp : Ev (p ∈ iCoords)) (deep : Near atTop (p 0))
    (yes : Ev (Accepted (u b).scene T ((u b).seat.panel p))) :
    ∃ (x : Hy (V 4)) (n : Hy (V 3)) (q : Hy ℝ),
      Ride I F b x n q ∧ Near (𝓝 0) q ∧
      Ev (x 0 = a.b.v ∧ (∀ r ∈ I, Reached (u r) p ((u r).foot.pp x)) ∧
        Landing (u b) n q ∧
        Accepted (u b).scene T ((u b).foot.ff (exitY (F b) n q))) := by
  -- Reach the fold and use the E result to start near the axis.
  obtain ⟨r, qr⟩ := ev_exists.mp (((i.and t).and (hp.and yes)).mono
    fun k => h.follow k.1.1 k.1.2 k.2.1 k.2.2)
  obtain ⟨y, start, _, fold⟩ := h.at_fold i (qr.left.and qr.right.left)
    (shallow m pr qr.left (by
      intro n
      filter_upwards [qr, near_atTop.mp deep (-seam a.c n)] with _ qr l
      exact qr.2.2.2.2 n (neg_le.mp l)))
  -- The old upstairs corridor.
  obtain ⟨U, w, old, all⟩ := through h.old_regular (h.old_trial i t) start (by
    filter_upwards [i, qr, fold] with _ j qr step
    change Accepted (u b).scene T ((u b).seat.future y)
    rw [← step.2 b j]
    exact qr.2.2.1)
  have safe : Ev (∀ z ∈ U, z ∈ (loft a).K ∧ 0 < (loft a).q z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun k =>
      (all z k).1.1.right.and (all z k).2
  obtain ⟨x, _, sx, cut, _⟩ := h.at_cut (all w old.right.left) old.right.right.left
  -- Now the pulse.
  obtain ⟨V, j, new, all⟩ := through h.new_regular (h.new_trial i t) sx (by
    filter_upwards [i, old, cut] with _ j old step
    change Accepted (u b).scene T ((u b).foot.pp x)
    rw [← step.2.2 b j]
    exact old.2.2.2.1)
  have sj := all j new.right.left
  obtain ⟨n, q, deck, scale, _⟩ := h.at_deck sj new.right.right.left
  have small := near_zero_iff.mpr (scale.2.trans_strict (h.new_regular.small sj.1))
  refine ⟨x, n, q, ⟨V, ?_, all⟩, small, ?_⟩
  · filter_upwards [new, deck] with _ new g
    rw [← g.1]
    exact ⟨new.1, new.2.2.2.2⟩
  filter_upwards [qr, fold, old, safe, cut, new, deck] with _ qr fold old safe cut new deck
  refine ⟨cut.1, ?_, deck.2, ?_⟩
  · intro r k
    rw [← cut.2.2 r k]
    apply h.up_loft old.2.2.2.2 safe k
    rw [← fold.2 r k]
    exact qr.2.2.2.1 r k
  · rw [← deck.2.eq, ← deck.1]
    exact new.2.2.2.1

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transit.Trunk
