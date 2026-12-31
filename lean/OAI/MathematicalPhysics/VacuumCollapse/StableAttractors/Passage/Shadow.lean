module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Helm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCompareAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonStretch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Shadowing exits

A reference ray is followed with a ray in the comparison metric ("shadow").
The comparison can be weak, with corrections. Launch directions must match,
but the frequencies are allowed to do anything.

For the reference:

* We need its inner history (through exit) in the comparison region.
* At the launch we require full spatial projection of the fast
  Lagrangian (as one has along a sufficiently early relaunch).

We transfer Projects-tests on bounded parts of both cylinders.
We don't require the correction itself to preserve contact or symplecticity;
we use heavily that it *does* preserve position.

On the whole past tail, full projection of the fast Lagrangian is automatic
by the global freeze hypothesis. This gives the same patch count under transfer.

Here and in the rest of the argument "early" refers to elapsed
inner-cylinder time relative to some reference; in particular the
comparison hypotheses can involve time shifts (`B` on the inner
cylinder and `-B` on the outer). "Past" of an inner launch refers
to all earlier inner times on its ray.

Strategy:

* Work with arbitrary frequency discrepancy (one launch could
  have been obtained by flowing from a different time, the other
  could be normalized). The data `Shadow` only require convergence
  of directions; `cv_turn` compares ray variations in this setting,
  by factoring through normalized launches.
* It suffices that the actual plane can lift every vector in
  the reference (`Lifts`). This is a statement in corrected,
  normalized tangent variables. It propagates along the tour.
  We have it for the fast Lagrangian at launch (by `Sight`) and
  for the vertical plane (the momentum derivative of correction
  is well-behaved). Thus patches of both kinds transfer.
* We allow a separate choice of plane at launch with a lifting
  property. We can then test for global rank along the ray using
  that plane (`travels`). This lets us get from the fast test in
  `Escape` to a vertical test at a suitably early relaunch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set

open Cyl
open Ray Filter Topology

lemma window_between {g : Pair} {s : Side} {u a b t : ℝ} {z : Phase 3}
    (ha : Window g s u a z) (hb : Window g s u b z) (ht : t ∈ Icc a b) :
    Window g s u t z := by
  cases s
  · exact ht.2.trans hb
  · exact le_trans ha ht.1

namespace Patches
variable {n : ℕ} {p q : ℝ → ℝ → Prop} {a b c : ℝ}

lemma one (h : p a b) (n : ℕ) : Patches p n a b := by
  cases n
  · exact h
  · exact Or.inl h

lemma prepend (h : Patches p n b c) (hab : a ≤ b) (hbc : b ≤ c) (hp : p a b) :
    Patches p (n + 1) a c :=
  Or.inr ⟨b, ⟨hab, hbc⟩, hp, h⟩

lemma up (h : Patches p n a b) : Patches p (n + 1) a b := by
  induction n generalizing a with
  | zero => exact one h _
  | succ n ih =>
    rcases h with h | ⟨c, hc, hp, h⟩
    · exact one h _
    · exact Or.inr ⟨c, hc, hp, ih h⟩

lemma mono (h : Patches p n a b) {m : ℕ} (hle : n ≤ m) : Patches p m a b := by
  induction m, hle using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih.up

lemma map (h : Patches p n a b) (hab : a ≤ b)
    (hq : ∀ u v, a ≤ u → u ≤ v → v ≤ b → p u v → q u v) : Patches q n a b := by
  induction n generalizing a with
  | zero => exact hq _ _ le_rfl hab le_rfl h
  | succ n ih =>
    rcases h with h | ⟨c, hc, hp, h⟩
    · exact one (hq _ _ le_rfl hab le_rfl h) _
    · exact Or.inr ⟨c, hc, hq _ _ le_rfl hc.1 hc.2 hp,
        ih h hc.2 (fun u v hu => hq u v (hc.1.trans hu))⟩

end Patches

/-- An exiting ray from time u and phase z; `through` both cylinders. -/
structure Tour (g : Pair) (h : Side → Horizon) (u : ℝ) (z : Phase 3) : Prop where
  world : World g h
  exits : Exits g u z

namespace Tour
open scoped Price
variable {g : Pair} {h : Side → Horizon} {u : ℝ} {z : Phase 3}
  (p : Tour g h u z) {s : Side} {t : ℝ}
include p

lemma good : Cyl.Good 3 g := p.world.good3

lemma inside : len z.1 < 1 := by price only [p.exits.start]

lemma ne : z.2 ≠ 0 := p.exits.seg.flows.ne_start

lemma ball_through (hw : Window g s u t z) : (through g s u t z).1 ∈ ball 1 :=
  p.exits.mem p.good hw

lemma ne_through (hw : Window g s u t z) : (through g s u t z).2 ≠ 0 :=
  freq_pos.mp (p.exits.freq_pos p.good hw)

lemma seg (ht : t ≤ endTime g u z) : Segment (g .inner) u t z (tube 1) :=
  (p.exits.inner_iff p.good).mpr ht

lemma inner_fast (ht : t ≤ endTime g u z) :
    fastAt g h u z .inner t = fastI g h t (through g .inner u t z) :=
  (p.world.attractor _).prop_fast (p.seg ht)

omit p in
lemma self_fast : fastAt g h u z .inner u = fastI g h u z :=
  prop_self

lemma lag (hw : Window g s u t z) :
    IsLag (through g s u t z) (fastAt g h u z s t) :=
  ((p.world.attractor _).isLag_fast u p.inside.le p.ne).transfer p.good p.exits hw

lemma inv_pos : 0 < (freq z)⁻¹ := _root_.inv_pos.mpr (freq_pos.mpr p.ne)

lemma to_dir : Tour g h u (dir z) :=
  ⟨p.world, p.exits.to_dil p.good p.inv_pos⟩

omit p in
lemma of_dir (q : Tour g h u (dir z)) (hn : z.2 ≠ 0) : Tour g h u z := by
  rw [← dil_dir z]
  exact ⟨q.world, q.exits.to_dil q.good (freq_pos.mpr hn)⟩

lemma window : Window g s u t (dir z) ↔ Window g s u t z :=
  p.exits.window_dil p.good p.inv_pos

lemma end_dir : endTime g u (dir z) = endTime g u z :=
  le_antisymm ((p.window (s := .inner)).mp le_rfl) ((p.window (s := .inner)).mpr le_rfl)

lemma birth_dir : birth g u (dir z) = birth g u z :=
  le_antisymm ((p.window (s := .outer)).mpr le_rfl) ((p.window (s := .outer)).mp le_rfl)

lemma dthrough_dir (hw : Window g s u t z) :
    dthrough g s u t (dir z) = dthrough g s u t z := by
  have he : through g s u t (dir z) = dil (freq z)⁻¹ (through g s u t z) :=
    p.exits.through_dil p.good hw p.inv_pos
  rw [dthrough, he, dir_dil p.inv_pos]
  rfl

/-- Differentiate with input normalized before the through-map.
Even at the endpoint of the through window.
We read this identity off the constant-case comparison. -/
lemma through_linear (hw : Window g s u t z) (v : Phase 3) :
    fderiv ℝ (dthrough g s u t) (dir z) (fderiv ℝ dir z v) =
      fderiv ℝ dir (through g s u t z) (fderiv ℝ (through g s u t) z v) := by
  have hc : Ev (∀ _s : Side, Corr.Regular 1 Corr.id) := .all fun _ => Corr.regular_id _
  have hv : Cv (turn Corr.id u z v) (fderiv ℝ dir z v) := by
    simp only [turn, Corr.diff_id _ p.ne]
    exact cv_const
  have hu := Cv.zero_centerC u
  have ht : Cv (t - center s 0) t := by cases s <;> simp [center]
  have f := p.world.fixed
  have hh := p.exits.cv_linear (.all p.good) p.good hu (Cv.constC z)
    (c := fun _ => Corr.id) hc f.inner f.outer (fun _ _ => mem_univ _) ht (.all hw) hv
  exact hh.eq_constC (.all (Corr.diff_id _ (p.ne_through hw) _ _))

lemma through_turn (hw : Window g s u t z) {c : Corr} (hc : Corr.Regular 1 c) (v : Phase 3) :
    turn c t (through g s u t (dir z))
        (fderiv ℝ (through g s u t) (dir z) (fderiv ℝ dir z v)) =
      turn c t (through g s u t z) (fderiv ℝ (through g s u t) z v) := by
  have he : dir (through g s u t (dir z)) = dir (through g s u t z) := p.dthrough_dir hw
  have hw' := p.window.mpr hw
  rw [turn, turn, ← hc.diff_dir _ (p.to_dir.ball_through hw') (p.to_dir.ne_through hw'),
    ← hc.diff_dir _ (p.ball_through hw) (p.ne_through hw), he,
    ← p.through_linear hw, ← p.to_dir.through_linear hw', dir_dir,
    fderiv_dir_dir p.ne]

end Tour

/-- Liftability of a plane, with the convergence considered
in corrected, normalized variables. -/
def Lifts (c : ℋ Corr) (u : ℋ ℝ) (z : ℋ (Phase 3)) (z₀ : Phase 3)
    (L : ℋ Plane) (L₀ : Plane) :=
  ∀ v₀ ∈ L₀, ∃ v : ℋ (Phase 3), Ev (v ∈ L) ∧ Cv (turn c u z v) (fderiv ℝ dir z₀ v₀)

namespace Lifts
variable {c : ℋ Corr} {u : ℋ ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3}
  {L : ℋ Plane} {L₀ : Plane}

lemma projects (hl : Lifts c u z z₀ L L₀)
    (hc : Ev (Corr.Regular 1 c)) (hx : Ev (z.1 ∈ ball 1)) (hn : Ev (z.2 ≠ 0)) (hn₀ : z₀.2 ≠ 0)
    {k : ℕ} (hp : Projects k L₀) : Ev (Projects k L) := by
  obtain ⟨v, hv, hi⟩ := hp
  choose w hw hv' using fun i => hl _ (hv i)
  have hj (i) : Cv (w i).1 (v i).1 := by
    rw [← fderiv_dir_fst hn₀]
    apply (hv' i).fstC.congr_ev
    evt [hc, hx, hn] with hc hx hn
    exact hc.diff_fst _ hx hn _ _
  have ha : Cv (fun i => (w i).1) (fun i => (v i).1) := tendsto_pi_nhds.mpr hj
  have hb : Ev (LinearIndependent ℝ (fun i => (w i).1)) :=
    ha.ev (isOpen_setOfPred_linearIndependent.mem_nhds hi)
  have hm : Ev (∀ i, w i ∈ L) := eventually_all.mpr hw
  evt [hm, hb] with hm hb
  exact ⟨_, hm, hb⟩

end Lifts

section Leg
variable {g : ℋ GField} {c : ℋ Corr} {B : ℋ ℝ} {g₀ : GField}
  {D : Set (ℝ × Phase 3)}
  (m : WeakCmp g c B g₀ D) (hc : Ev (Corr.Regular 1 c))
  {u : ℋ ℝ} {u₀ : ℝ} (hu : Cv (u - B) u₀)
  {z : ℋ (Phase 3)} {z₀ : Phase 3} (hz : Cv (dir z) (dir z₀)) (hn₀ : z₀.2 ≠ 0)
include m hc hu hz hn₀

lemma lifts_vert (hx : Ev (z.1 ∈ ball 1)) (hn : Ev (z.2 ≠ 0)) :
    Lifts c u z z₀ vertPlane vertPlane := by
  intro v hv
  let w := fderiv ℝ dir z₀ v
  have hw : w.1 = 0 := (fderiv_dir_fst hn₀ v).trans hv
  have he : (0, w.2) = w := Prod.ext hw.symm rfl
  have hd := m.cv_vert hc hu hz (dir_ne hn₀) hx (Cv.constC w.2)
  simp only [he] at hd
  refine ⟨dil (freq z) w, .all hw, ?_⟩
  rw [← fderiv_dir_dir hn₀]
  apply hd.congr_ev
  evt [hc, hx, hn] with hc hx hn
  rw [turn, ← hc.diff_dir _ hx hn, ← fderiv_dir_scaled hn,
    ← dil_mul, inv_mul_cancel₀ (freq_pos.mpr hn).ne', dil_one,
    ← hc.diff_dir (z := dir z) _ hx (dir_ne hn) _ w, dir_dir]

variable {t : ℋ ℝ} {t₀ : ℝ} (ht : Cv (t - B) t₀)
  (hs : Ev (Segment g u t z (tube 1))) (hs₀ : Segment g₀ u₀ t₀ z₀ (tube 1))
  (hD : ∀ a ∈ uIcc u₀ t₀, (a, dflow g₀ u₀ a z₀) ∈ D)

omit hn₀
include ht hs hs₀ hD

lemma lifts_prop {L : ℋ Plane} {L₀ : Plane} (hl : Lifts c u z z₀ L L₀) :
    Lifts c t (flow g 0 u t z) (flow g₀ 0 u₀ t₀ z₀)
      (prop g u t z L) (prop g₀ u₀ t₀ z₀ L₀) := by
  rintro _ ⟨v₀, hv₀, rfl⟩
  obtain ⟨v, hv, hc'⟩ := hl _ hv₀
  have hh := m.linear_fixed_full hc hu ht hz hs (fun a ha => by
    rw [(hs₀.flows.mono ha).dflow_dir]
    exact hD a ha) hc'
  rw [hs₀.flows.ddflow_dir, hs₀.flows.ddflow] at hh
  exact ⟨_, hv.mono (fun hv => ⟨_, hv, rfl⟩), hh⟩

lemma projects_vert {k : ℕ} (hp : Projects k (prop g₀ u₀ t₀ z₀ vertPlane)) :
    Ev (Projects k (prop g u t z vertPlane)) :=
  (lifts_prop m hc hu hz ht hs hs₀ hD (lifts_vert m hc hu hz hs₀.flows.ne_start
    (hs.mono fun h => h.start) (hs.mono fun h => h.flows.ne_start))).projects hc
      (hs.mono fun h => h.mem) (hs.mono fun h => h.flows.ne_flow) hs₀.flows.ne_flow hp

end Leg

/-- The fast patch at remote times, i.e., long before the switch. -/
lemma LongView.tail
    {g : ℋ Pair} {h : ℋ (Side → Horizon)} {c : ℋ Corr}
    (l : LongView (g .inner) (h .inner) c)
    {u t : ℋ ℝ} {z : ℋ (Phase 3)} (hy : Ev (Tour g h u z))
    (he : Follows (t - endTime g u z) atBot) :
    Ev (Projects 2 (fastAt g h u z .inner t)) := by
  have hw := (bot_lt he).mono fun h => h.le
  have hs : Ev (Segment (g .inner) t (endTime g u z) (through g .inner u t z) (tube 1)) := by
    evt [hy, hw] with p hw
    exact (p.seg hw).change p.exits.seg
  evt [hy, hw, (l.remote hs he).1] with p hw h
  rw [p.inner_fast hw]
  exact h.proj

section Interval
variable {B a b : ℋ ℝ} {a₀ b₀ : ℝ}
  (ca : Cv (a - B) a₀) (cb : Cv (b - B) b₀)

lemma cv_restore (B : ℋ ℝ) (a : ℝ) : Cv (a + B - B) a :=
  cv_const.congr_ev (.all (add_sub_cancel_right _ _).symm)

include ca cb

/-- Transfer of predicates on compact intervals. -/
lemma ev_Icc {p : ℋ (ℝ → Prop)}
    (h : ∀ t : ℋ ℝ, Ev (t ∈ Icc a b) →
      ∀ t₀ ∈ Icc a₀ b₀, Cv (t - B) t₀ → Ev (p t)) :
    Ev (∀ t ∈ Icc a b, p t) := by
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
  obtain ⟨t₀, ht₀, ct⟩ := ca.betweenC cb ht
  exact h t ht t₀ ht₀ ct

lemma cv_between (hab : Ev (a ≤ b)) {t₀ : ℝ} (ht : t₀ ∈ Icc a₀ b₀) :
    ∃ t : ℋ ℝ, Cv (t - B) t₀ ∧ Ev (t ∈ Icc a b) := by
  rcases ht.1.eq_or_lt with rfl | hlt
  · exact ⟨_, ca, hab.mono fun h => ⟨le_rfl, h⟩⟩
  rcases ht.2.eq_or_lt with rfl | hgt
  · exact ⟨_, cb, hab.mono fun h => ⟨h, le_rfl⟩⟩
  have hm := cv_restore B t₀
  refine ⟨_, hm, ?_⟩
  evt [ca.lt_centerC hm hlt, hm.lt_centerC cb hgt] with ha hb
  exact ⟨ha.le, hb.le⟩

end Interval

/-- Compare to an exiting ray, matching launching phases
projectively after shifting the launch time. -/
structure Shadow (g₀ : Pair) (h₀ : Side → Horizon) (g : ℋ Pair) (h : ℋ (Side → Horizon))
    (c : ℋ (Side → Corr)) (B : ℋ ℝ) (D : Set (ℝ × Phase 3))
    (u₀ : ℝ) (z₀ : Phase 3) (u : ℋ ℝ) (z : ℋ (Phase 3)) : Prop where
  glaze : Glaze g₀ h₀ g h c B D
  exits : Exits g₀ u₀ z₀
  proj : Projects 2 (fastI g₀ h₀ u₀ z₀)
  history (t : ℝ) : t ≤ endTime g₀ u₀ z₀ → (t, dthrough g₀ .inner u₀ t z₀) ∈ D
  time : Cv (u - B) u₀
  phase : Cv (dir z) (dir z₀)
  ne : Ev (z.2 ≠ 0)

namespace Shadow
variable {g₀ : Pair} {h₀ : Side → Horizon} {g : ℋ Pair} {h : ℋ (Side → Horizon)}
  {c : ℋ (Side → Corr)} {B : ℋ ℝ} {D : Set (ℝ × Phase 3)}
  {u₀ : ℝ} {z₀ : Phase 3} {u : ℋ ℝ} {z : ℋ (Phase 3)}
  (q : Shadow g₀ h₀ g h c B D u₀ z₀ u z)
include q

lemma frost : Frost g₀ h₀ g h B := q.glaze.frost

lemma ref : Tour g₀ h₀ u₀ z₀ := ⟨q.glaze.base, q.exits⟩

lemma tour : Ev (Tour g h u z) := by
  evt [q.glaze.worlds, q.ne, q.frost.exits q.time q.phase q.ref.to_dir.exits] with w hn he
  exact Tour.of_dir ⟨w, he⟩ hn

lemma cv_end : Cv (endTime g u z - B) (endTime g₀ u₀ z₀) := by
  rw [← q.ref.end_dir]
  apply (q.frost.cv_endTime q.time q.phase q.ref.to_dir.exits).congr_ev
  evt [q.tour] with p
  rw [p.end_dir]

lemma cv_birth : Cv (birth g u z - center .outer B) (birth g₀ u₀ z₀) := by
  rw [← q.ref.birth_dir]
  apply (q.frost.cv_birth q.time q.phase q.ref.to_dir.exits).congr_ev
  evt [q.tour] with p
  rw [p.birth_dir]

lemma sight : Sight D (g₀ .inner) (h₀ .inner) (g .inner) (h .inner) (c .inner) B u₀ z₀ u z :=
  ⟨q.glaze.view, q.glaze.inner,
    { toHelm := ⟨q.glaze.base.attractor _, q.ref.inside.le, q.ref.ne, q.proj⟩
      history := fun t ht => by
        have hw := ht.trans q.exits.lt.le
        rw [(q.ref.seg hw).flows.dflow_dir]
        exact q.history t hw },
    q.time, q.phase, q.tour.mono (fun p => p.inside.le), q.ne⟩

lemma lifts_fast : Lifts (c .inner) u z z₀ (fastI g h u z) (fastI g₀ h₀ u₀ z₀) :=
  fun _ hv => q.sight.lift hv

lemma lifts_vertical : Lifts (c .inner) u z z₀ vertPlane vertPlane :=
  lifts_vert q.glaze.inner (q.glaze.reg _) q.time q.phase q.ref.ne q.sight.ball q.ne

section Slice
variable (s : Side) {t : ℋ ℝ} {t₀ : ℝ} (ct : Cv (t - center s B) t₀)
  (hw : Ev (Window g s u t z))
include hw

lemma ne_through : Ev ((through g s u t z).2 ≠ 0) := by
  evt [q.tour, hw] with p hw
  exact p.ne_through hw

lemma ball_through : Ev ((through g s u t z).1 ∈ ball 1) := by
  evt [q.tour, hw] with p hw
  exact p.ball_through hw

lemma dir_window : Ev (Window g s u t (dir z)) := by
  evt [q.tour, hw] with p hw
  exact p.window.mpr hw

include ct

lemma window : Window g₀ s u₀ t₀ z₀ :=
  q.ref.window.mp
    (q.frost.cv_through s q.time q.phase q.ref.to_dir.exits ct (q.dir_window s hw)).1

lemma cv : Cv (dthrough g s u t z) (dthrough g₀ s u₀ t₀ z₀) := by
  obtain ⟨hw₀, h⟩ :=
    q.frost.cv_through s q.time q.phase q.ref.to_dir.exits ct (q.dir_window s hw)
  rw [← q.ref.dthrough_dir (q.window s ct hw)]
  apply (h.dirC (q.ref.to_dir.ne_through hw₀)).congr_ev
  evt [q.tour, hw] with p hw
  exact p.dthrough_dir hw

lemma cv_pos : Cv (through g s u t z).1 (through g₀ s u₀ t₀ z₀).1 :=
  (q.cv s ct hw).fstC

lemma cv_turn {v : ℋ (Phase 3)} {v₀ : Phase 3}
    (hv : Cv (turn (c .inner) u z v) (fderiv ℝ dir z₀ v₀)) :
    Cv (turn (c s) t (through g s u t z) (fderiv ℝ (through g s u t) z v))
      (fderiv ℝ dir (through g₀ s u₀ t₀ z₀) (fderiv ℝ (through g₀ s u₀ t₀) z₀ v₀)) := by
  have hh : Cv (turn (c .inner) u (dir z) (fderiv ℝ dir z v)) (fderiv ℝ dir z₀ v₀) := by
    apply hv.congr_ev
    evt [q.tour, q.glaze.reg .inner] with p hc
    exact (hc.diff_dir _ p.inside.le p.ne _ _).symm
  have hD : ∀ a ≤ endTime g₀ u₀ (dir z₀), (a, dthrough g₀ .inner u₀ a (dir z₀)) ∈ D := by
    rw [q.ref.end_dir]
    intro a ha
    rw [q.ref.dthrough_dir (s := .inner) ha]
    exact q.history a ha
  have hc : Ev (∀ s, Corr.Regular 1 (c s)) := by
    evt [q.glaze.reg .inner, q.glaze.reg .outer] with hi ho
    rintro (_ | _) <;> assumption
  have h := q.ref.to_dir.exits.cv_linear q.frost.good3 q.ref.good q.time q.phase hc
    q.glaze.inner q.glaze.outer hD ct (q.dir_window s hw) hh
  rw [dir_dir, q.ref.through_linear (q.window s ct hw)] at h
  apply h.congr_ev
  evt [q.tour, hw, q.glaze.reg s] with p hw hc
  exact p.through_turn hw hc _

variable {L : ℋ Plane} {L₀ : Plane}

lemma lifts_relay (hl : Lifts (c .inner) u z z₀ L L₀) :
    Lifts (c s) t (through g s u t z) (through g₀ s u₀ t₀ z₀)
      (relay g s u t z L) (relay g₀ s u₀ t₀ z₀ L₀) := by
  rintro _ ⟨v₀, hv₀, rfl⟩
  obtain ⟨v, hv, h⟩ := hl _ hv₀
  exact ⟨_, hv.mono (fun h => ⟨_, h, rfl⟩), q.cv_turn s ct hw h⟩

variable {k : ℕ}

lemma projects (hl : Lifts (c .inner) u z z₀ L L₀)
    (hp : Projects k (relay g₀ s u₀ t₀ z₀ L₀)) :
    Ev (Projects k (relay g s u t z L)) :=
  (q.lifts_relay s ct hw hl).projects (q.glaze.reg _) (q.ball_through s hw)
    (q.ne_through s hw) (q.ref.ne_through (q.window s ct hw)) hp

lemma projects_fast (hp : Projects k (fastAt g₀ h₀ u₀ z₀ s t₀)) :
    Ev (Projects k (fastAt g h u z s t)) :=
  q.projects s ct hw q.lifts_fast hp

lemma projects_anchor {a : ℋ ℝ} {a₀ : ℝ} (ca : Cv (a - center s B) a₀)
    (ha : Ev (Window g s u a z))
    (hp : Projects k (prop (g₀ s) a₀ t₀ (through g₀ s u₀ a₀ z₀) vertPlane)) :
    Ev (Projects k (prop (g s) a t (through g s u a z) vertPlane)) := by
  have hw₀ := q.window s ct hw
  have ha₀ := q.window s ca ha
  have hc := q.glaze.reg s
  have hs : Ev (Segment (g s) a t (through g s u a z) (tube 1)) := by
    evt [q.tour, ha, hw] with p ha hw
    exact p.exits.change p.good ha hw
  have hs₀ := q.exits.change q.ref.good ha₀ hw₀
  have cv := q.cv s ca ha
  cases s with
  | outer =>
    exact projects_vert q.glaze.outer hc ca cv ct hs hs₀ (fun _ _ => mem_univ _) hp
  | inner =>
    refine projects_vert q.glaze.inner hc ca cv ct hs hs₀ ?_ hp
    intro v hv
    have hv' : v ≤ endTime g₀ u₀ z₀ := hv.2.trans (max_le ha₀ hw₀)
    rw [dflow, q.exits.flow_change q.ref.good ha₀ hv']
    exact q.history v hv'

end Slice

lemma anchor (s : Side) (v₀ : ℝ) (hv : Window g₀ s u₀ v₀ z₀) :
    ∃ v : ℋ ℝ, Cv (v - center s B) v₀ ∧ Ev (Window g s u v z) := by
  have hm := cv_restore (center s B) v₀
  cases s
  · rcases eq_or_lt_of_le hv with rfl | hlt
    · exact ⟨_, q.cv_end, .all le_rfl⟩
    · exact ⟨_, hm, (hm.lt_centerC q.cv_end hlt).mono fun h => h.le⟩
  · rcases eq_or_lt_of_le hv with rfl | hlt
    · exact ⟨_, q.cv_birth, .all le_rfl⟩
    · exact ⟨_, hm, (q.cv_birth.lt_centerC hm hlt).mono fun h => h.le⟩

section
variable (s : Side) {a b : ℋ ℝ} {a₀ b₀ : ℝ}
  (ca : Cv (a - center s B) a₀) (cb : Cv (b - center s B) b₀)
  (ha : Ev (Window g s u a z)) (hb : Ev (Window g s u b z))
include ca cb ha hb

lemma clear (hc : Clear g₀ h₀ u₀ z₀ s a₀ b₀) : Ev (Clear g h u z s a b) := by
  have hw (t : ℋ ℝ) (ht : Ev (t ∈ Icc a b)) : Ev (Window g s u t z) := by
    evt [ha, hb, ht] with ha hb ht
    exact window_between ha hb ht
  rcases hc with hp | ⟨v₀, hv, hp⟩
  · refine Ev.or_iff.mpr (.inl ?_)
    apply ev_Icc ca cb
    intro t ht t₀ ht₀ ct
    exact q.projects_fast s ct (hw t ht) (hp _ ht₀)
  · obtain ⟨v, cv, hv⟩ := q.anchor s v₀ hv
    refine Ev.or_iff.mpr (.inr (Ev.exists_iff.mpr ⟨v, Ev.and_iff.mpr ⟨hv, ?_⟩⟩))
    apply ev_Icc ca cb
    intro t ht t₀ ht₀ ct
    exact q.projects_anchor s ct (hw t ht) cv hv (hp _ ht₀)

lemma patches (hab : Ev (a ≤ b))
    {n : ℕ} (hp : Patches (Clear g₀ h₀ u₀ z₀ s) n a₀ b₀) :
    Ev (Patches (Clear g h u z s) n a b) := by
  induction n generalizing a a₀ with
  | zero => exact q.clear s ca cb ha hb hp
  | succ n ih =>
    rcases hp with h | ⟨d₀, hd₀, hp, h⟩
    · exact (q.clear s ca cb ha hb h).mono fun h => Patches.one h _
    obtain ⟨d, cd, hd⟩ := cv_between ca cb hab hd₀
    have hw : Ev (Window g s u d z) := by
      evt [ha, hb, hd] with ha hb hd
      exact window_between ha hb hd
    evt [q.clear s ca cd ha hw hp, ih cd hw (hd.mono fun h => h.2) h, hd] with hp hi hd
    exact Or.inr ⟨_, hd, hp, hi⟩

end

lemma gap_nonpos {t : ℋ ℝ} {t₀ : ℝ} (ct : Cv (t - center .outer B) t₀)
    (hw : Ev (birth g u z ≤ t)) (hg : Ev (gapOut g h u z t ≤ 0)) :
    gapOut g₀ h₀ u₀ z₀ t₀ ≤ 0 :=
  q.frost.gap_nonpos .outer ct (q.cv_pos _ ct hw) cv_const hg

variable {n : ℕ} {a : ℋ ℝ} {a₀ : ℝ} {L : ℋ Plane} {L₀ : Plane}

lemma entry (ca : Cv (a - B) a₀) (hl : Lifts (c .inner) u z z₀ L L₀)
    (r : EntryTests g₀ h₀ u₀ z₀ n a₀ L₀) : Ev (EntryTests g h u z n a L) := by
  have he := ca.lt_centerC q.cv_end r.early
  have hw := he.mono fun h => h.le
  have tail : Ev (∀ t ≤ a, Projects 2 (fastAt g h u z .inner t)) := by
    refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
    have hm : Ev (t ≤ endTime g u z) := by
      evt [ht, hw] with hi hw
      exact hi.trans hw
    rcases (time_before ca ht).symm with early | ⟨t₀, ct⟩
    · exact q.glaze.view.tail q.tour (bot_right early q.cv_end)
    exact q.projects_fast .inner ct hm (r.tail _ (ct.le_centerC ca ht))
  have rank : Ev (∀ t ∈ Icc a (endTime g u z), Projects 1 (relay g .inner u t z L)) :=
    ev_Icc ca q.cv_end fun _ ht _ ht₀ ct =>
      q.projects .inner ct (ht.mono fun h => h.2) hl (r.inner _ ht₀)
  evt [q.tour, he, tail, q.patches .inner ca q.cv_end hw (.all le_rfl) hw r.innerPatches,
    rank] with p he tail patches rank
  exact ⟨p.exits, he, tail, patches, rank⟩

variable {e : ℋ ℝ} {e₀ : ℝ}

lemma stop (ce : Cv (e - center .outer B) e₀) (r : Travels g₀ h₀ u₀ z₀ n a₀ e₀ L₀)
    {δ : ℋ ℝ} (hd : Cv δ 0) : Ev (gapOut g h u z e < δ) :=
  q.frost.gap_neg .outer ce
    (q.cv_pos _ ce ((q.cv_birth.lt_centerC ce r.after).mono fun h => h.le)) hd r.gap

/-- Transfer of the through tests, including preservation of
the patch count. -/
lemma travels (ca : Cv (a - B) a₀) (ce : Cv (e - center .outer B) e₀)
    (hl : Lifts (c .inner) u z z₀ L L₀)
    (r : Travels g₀ h₀ u₀ z₀ n a₀ e₀ L₀) :
    Ev (Travels g h u z n a e L) := by
  have ho : Ev (∀ t ∈ Icc (birth g u z) e, 0.2 < len (through g .outer u t z).1 ∧
      Projects 1 (relay g .outer u t z L) ∧
      (gapOut g h u z t ≤ 0 → Projects 2 (relay g .outer u t z L))) := by
    apply ev_Icc q.cv_birth ce
    intro t ht t₀ ht₀ ct
    have hw := ht.mono fun h => h.1
    obtain ⟨hx, hr, hf⟩ := r.outer t₀ ht₀
    simp only [Ev.and_iff, Ev.imp_iff]
    exact ⟨(q.cv_pos _ ct hw).lenC.gt_constC hx, q.projects .outer ct hw hl hr,
      fun hg => q.projects .outer ct hw hl (hf (q.gap_nonpos ct hw hg))⟩
  have ha := q.cv_birth.lt_centerC ce r.after
  have hw := ha.mono fun h => h.le
  evt [q.entry ca hl r.toEntryTests, ha, q.stop ce r cv_const,
    q.patches .outer q.cv_birth ce (.all le_rfl) hw hw r.outerPatches,
    ho] with hi ha hg hp ho
  exact ⟨hi, ha, hg, hp, ho⟩

end Shadow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
