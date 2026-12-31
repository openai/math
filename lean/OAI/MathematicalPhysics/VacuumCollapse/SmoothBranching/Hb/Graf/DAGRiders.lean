module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Graf.DAGNeighbor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT

/-!
# Persistence of the bridge graph

Here we prove the graph continuation assertions of Hb5, given comparison
and local bridge tests. We work with the absolute ultrapower and use
the halo transition lemma of `Neighbor`.

We first study a perturbed ray staying in the disk on one end. Visiting
a bridge halo cofinally forces staying there on an entire tail. With
fixed marked end bridge actually attained, we get this situation; we then
also get uniform approach if the shadow has that end. And, for
classification: unless the ray is in the red case (approach for past
ends, sheet membership for future ends), there will be some bridge
halo visited cofinally. Local results thus force an actual end as well.

A connector between different bridges shows a model connector as a shadow
in the transition. Consequently both ends must be peeled. Finally we
pass isolation, using that a meeting in the disk limits to a meeting with
end labels changed at most in order of reachability (with the connector
issue and possible red-sheet limit taken into account).

We then give the transfer of marked ray geometry. We follow the direct
echo/tail comparison method. In particular:

* Distinctness of marked trajectories: if echo indices are divergent,
  apply the late-time limits on a past end and compare with a finite
  mark.
* Gate isolation: accumulating meetings won't occur out a tail of
  the input (use the first isolation condition with a bridge), nor
  out a tail of the target. In the past-target case use the write
  secant comparison and the angular estimate. And at finite meetings
  use transversality (secants again).

Here as elsewhere the comparison hypotheses are disjunctive; no
derivative convergence for the flow as a function of initial data is
needed here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Graf

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions Ultra.Extensions

open Bichar hiding Phase
open Ultra
open Code Geometry _root_.Filter _root_.Set Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

local notation "Dir" => Bichar.Phase

section

/-! ## Two elementary principles -/

lemma uniform_near {α β : Type*} {l : Filter α} [l.IsCountablyGenerated]
    (f : Hy (β → α)) (p : Hy (β → Prop))
    (h : ∀ x : Hy β, Near l (f x) → Ev (p x)) :
    ∃ U ∈ l, Ev (∀ x, f x ∈ U → p x) := by
  have h' : ∀ y : Hy α, Near l y → Ev (∀ x, y = f x → p x) :=
    fun _ hy => ev_forall.mpr fun x =>
      ev_imp.mpr fun he => h x (hy.congr he)
  obtain ⟨U, hu, he⟩ := exists_set_of_near (fun y => ∀ x, y = f x → p x) h'
  exact ⟨_, hu, he.mono fun h x hx => h _ hx x rfl⟩

lemma pick_near {α β : Type*} {l : Filter α} [l.IsCountablyGenerated]
    (f : Hy (β → α)) (p : Hy (β → Prop))
    (h : ∀ U ∈ l, Ev (∃ x, p x ∧ f x ∈ U)) :
    ∃ x : Hy β, Ev (p x) ∧ Near l (f x) := by
  by_contra hn
  obtain ⟨U, hu, he⟩ := uniform_near (l := l) f (fun x => ¬ p x)
    (fun x hx => ev_not.mpr fun h => hn ⟨x, h, hx⟩)
  obtain ⟨_, he, x, hx, hm⟩ := (he.and (h U hu)).exists_point
  exact he x hm hx

private lemma one_cofinal {α β : Type*} (s : Finset α) (r : β → β → Prop) (b : β)
    (rt : ∀ i j k, r i j → r j k → r i k)
    (rd : ∀ i j, ∃ k, r i k ∧ r j k)
    (p : α → β → Prop) (h : ∀ i, ∃ j, r i j ∧ ∃ x ∈ s, p x j) :
    ∃ x ∈ s, ∀ i, ∃ j, r i j ∧ p x j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h b
  | @insert x s _ ih =>
    by_cases hx : ∀ i, ∃ j, r i j ∧ p x j
    · exact ⟨x, Finset.mem_insert_self .., hx⟩
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    have h' : ∀ k, ∃ j, r k j ∧ ∃ y ∈ s, p y j := by
      intro k
      obtain ⟨a, ha, ha'⟩ := rd i k
      obtain ⟨j, rj, y, hy, py⟩ := h a
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hi j (rt _ _ _ ha rj) py).elim
      · exact ⟨j, rt _ _ _ ha' rj, y, hy, py⟩
    obtain ⟨y, hy, h⟩ := ih h'
    exact ⟨y, Finset.mem_insert_of_mem hy, h⟩

/-! ## Riding out along the ray -/

variable {P R : ℝ} {g : Met} {h : Sheet} {g' : Hy Met} {h' : Hy Sheet}
  {t u : ℝ} {t' u' : Hy ℝ} {e f : Dir} {e' f' : Hy Dir}
  {c : Circuit} {B : Node → Dir} {B' : Hy (Node → Dir)} {x y : Node} {s : End}

/-- Staying in the disk indefinitely (on the indicated end). -/
structure Ride (R : ℝ) (g : Met) (s : End) (t : ℝ) (e : Dir) : Prop where
  state : e ∈ seamSet R
  through {u : ℝ} : signed s t ≤ signed s u → Through g (shell 0 R) t e u

def sample (P : ℝ) (g : Met) (t : ℝ) (e : Dir) (i : ℤ) : Dir := pRay g t e (i * P)

def Late (P : ℝ) (s : End) (t : ℝ) (i : ℤ) : Prop :=
  signed s t ≤ signed s (i * P)

lemma later_plus {i j : ℤ} : End.stable.later i j ↔ i ≤ j := by
  simp [End.later, signed]

lemma later_minus {i j : ℤ} : End.unstable.later i j ↔ j ≤ i := by
  simp [End.later, signed]

lemma later_iff (hp : 0 < P) {i j : ℤ} :
    s.later i j ↔ signed s (i * P) ≤ signed s (j * P) := by
  cases s <;> simp only [End.later, signed, neg_le_neg_iff, mul_le_mul_iff_left₀ hp]

lemma later_trans {i j k : ℤ} (h : s.later i j) (h' : s.later j k) : s.later i k :=
  le_trans h h'

lemma Late.later (hp : 0 < P) {i j} (h : Late P s t i) (h' : s.later i j) : Late P s t j :=
  le_trans h ((later_iff hp).mp h')

lemma later_directed (s : End) (i j : ℤ) : ∃ k, s.later i k ∧ s.later j k :=
  ((s.eventually_later i).and (s.eventually_later j)).exists

lemma eventually_late (hp : 0 < P) (s : End) (t : ℝ) :
    ∀ᶠ i in s.towards, Late P s t i :=
  (tendsto_seams s hp).eventually (late s t)

lemma Ride.chain (r : Ride R g s t e) (per : Function.Periodic g (tx P 0))
    {I : Set ℤ} (h : ∀ i ∈ I, Late P s t i) :
    SeamChain P R g I (sample P g t e) :=
  Graf.chain per (fun i hi j hj => Arc.of_pair (r.through (h i hi)) (r.through (h j hj)))

lemma Ride.move (r : Ride R g s t e) (hu : signed s t ≤ signed s u) :
    Ride R g s u (pRay g t e u) :=
  ⟨state_finish (r.through hu),
    fun hv => (r.through hu).p_iff.mpr (r.through (hu.trans hv))⟩

lemma ride_past [DiskPastAPI] (a : GraphSetup P R g h) (hs : e ∈ seamSet R) :
    Ride R g .unstable t e :=
  ⟨hs, fun hu => disk_past a hs (neg_le_neg_iff.mp hu)⟩

lemma Road.ride [DiskPastAPI] [EndAPI] (d : Road c P R g h B) (hx : x ∈ c.nodes)
    (hs : e ∈ seamSet R) (he : EndsAt g s (B x) t e) :
    Ride R g s t e := by
  cases s with
  | unstable => exact ride_past d.setup hs
  | stable => exact ⟨hs, fun _ => d.whole hx he _⟩

variable {i j : Hy ℤ}

lemma ev_later (hp : 0 < P) (hi : Ev (Late P s t' i)) (hj : Ev (s.later i j)) :
    Ev (Late P s t' j) :=
  (hi.and hj).mono fun h => h.1.later hp h.2

lemma standard_late (hp : 0 < P) (ht : Near (𝓝 t) t') :
    ∀ᶠ i in s.towards, Ev (Late P s t' i) := by
  cases s with
  | stable =>
    filter_upwards [eventually_late hp .stable (t+1)] with i hi
    exact (ht.ev_lt (.const (t+1)) (lt_add_one t)).mono fun h => le_trans h.le hi
  | unstable =>
    filter_upwards [eventually_late hp .unstable (t-1)] with i hi
    exact ((Near.const _).ev_lt ht (sub_one_lt t)).mono fun h => le_trans (neg_le_neg h.le) hi

namespace Trial
variable (d : Trial c P R g h B g' h' B')
include d

lemma span (r : Ev (Ride R g' s t' e')) (hi : Ev (Late P s t' i))
    (hj : Ev (Late P s t' j)) (hle : Ev (i ≤ j)) :
    Span P R g' (sample P g' t' e') i j := by
  refine ⟨hle, ?_⟩
  filter_upwards [r, hi, hj, d.n.setup] with _ r hi hj setup
  refine r.chain (metric_periodic setup.setting) (fun k hk => ?_)
  cases s with
  | stable => exact hi.later d.dag.pos (later_plus.mpr hk.1)
  | unstable => exact hj.later d.dag.pos (later_minus.mpr hk.2)

variable [DiskPastAPI]

lemma shadow (r : Ev (Ride R g' s t' e')) (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e') :
    Ride R g s t e := by
  have hs := r.mono fun r => r.state
  refine ⟨he.closed (compact_state R).isClosed hs, ?_⟩
  intro u hu
  have hv := ht.add (.const (u-t))
  rw [add_sub_cancel] at hv
  refine (d.n.limit ht hv he hs ?_).1
  filter_upwards [r] with _ r
  apply r.through
  cases s
  · exact le_add_of_nonneg_right (sub_nonneg.mpr hu)
  · exact neg_le_neg (add_le_of_nonpos_right (sub_nonpos.mpr (neg_le_neg_iff.mp hu)))

variable [EndAPI]

lemma rider (hx : x ∈ c.nodes) (hs : Ev (e' ∈ seamSet R))
    (hp : Ev (EndsAt g' s (B' x) t' e')) :
    Ev (Ride R g' s t' e') := by
  filter_upwards [hs, hp, d.movesRoad] with _ hs hp m using m.ride hx hs hp

lemma checkpoint (r : Ev (Ride R g' s t' e')) (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e')
    (hx : x ∈ c.nodes) (hp : EndsAt g s (B x) t e)
    {U} (hu : U ∈ 𝓝 (B x)) :
    ∀ᶠ i in s.towards, Ev (Late P s t' i ∧ sample P g' t' e' i ∈ U) := by
  have hn := hp.seam (d.base.closedRay hx)
  filter_upwards [standard_late d.dag.pos ht,
    hn.eventually (eventually_eventually_nhds.mpr hu)] with i hi hm
  have hl := d.n.limit ht (.const _) he (r.mono fun r => r.state)
    ((r.and hi).mono fun h => h.1.through h.2)
  exact hi.and (hl.2.mem hm)

lemma halo (r : Ev (Ride R g' s t' e')) (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e')
    (hx : x ∈ c.nodes) (hp : EndsAt g s (B x) t e) :
    ∃ i : Hy ℤ, Ev (Late P s t' i) ∧ Near (𝓝 (B x)) (sample P g' t' e' i) := by
  refine pick_near (sample P g' t' e') (Late P s t') (fun _ hu => ?_)
  obtain ⟨i, h⟩ := (d.checkpoint r ht he hx hp hu).exists
  exact h.mono fun h => ⟨i, h⟩

end Trial

/-! ## Limiting visits -/

/-- Visits to the halo of one bridge are cofinal on end `s`. -/
def Returns (P : ℝ) (g' : Hy Met) (s : End) (t' : Hy ℝ) (e' : Hy Dir) (b : Dir) : Prop :=
  ∀ i : Hy ℤ, ∃ j : Hy ℤ, Ev (s.later i j) ∧ Near (𝓝 b) (sample P g' t' e' j)

lemma later_ev (i : Hy ℤ) (hp : 0 < P) (t' : Hy ℝ) (s : End) :
    ∃ j : Hy ℤ, Ev (Late P s t' j) ∧ Ev (s.later i j) := by
  have h : Ev (∃ j, Late P s t' j ∧ s.later i j) :=
    .of_forall (((eventually_late hp s t').and (s.eventually_later i)).exists)
  obtain ⟨j, hj⟩ := ev_exists.mp h
  exact ⟨j, hj.left, hj.right⟩

namespace Trial
variable (d : Trial c P R g h B g' h' B')
include d

lemma returns [EndAPI] (hx : x ∈ c.nodes) (hp : Ev (EndsAt g' s (B' x) t' e')) :
    Returns P g' s t' e' (B x) := by
  intro i
  refine pick_near (sample P g' t' e') (s.later i) (fun U hu => ?_)
  filter_upwards [(d.bridge hx).ev (eventually_eventually_nhds.mpr hu), hp, d.round hx]
    with _ hm ha b
  exact ((s.eventually_later i).and ((ha.seam b).eventually hm)).exists

variable [DiskPastAPI] [EndAPI] [CellAPI]

lemma stuck (r : Ev (Ride R g' s t' e')) (hx : x ∈ c.nodes)
    (hret : Returns P g' s t' e' (B x))
    (hi : Ev (Late P s t' i)) (hh : Near (𝓝 (B x)) (sample P g' t' e' i))
    (hj : Ev (s.later i j)) :
    Near (𝓝 (B x)) (sample P g' t' e' j) := by
  obtain ⟨k, hk, hhk⟩ := hret j
  have hl := ev_later d.dag.pos (ev_later d.dag.pos hi hj) hk
  cases s with
  | stable =>
    simp only [later_plus] at hj hk
    exact (d.trace hx hx (d.span r hi hl (ev_trans hj hk)) hh hhk).same rfl j (ev_icc hj hk)
  | unstable =>
    simp only [later_minus] at hj hk
    exact (d.trace hx hx (d.span r hl hi (ev_trans hk hj)) hhk hh).same rfl j (ev_icc hk hj)

lemma forward (r : Ev (Ride R g' s t' e')) (hx : x ∈ c.nodes)
    (hret : Returns P g' s t' e' (B x))
    (hi : Ev (Late P s t' i)) (hh : Near (𝓝 (B x)) (sample P g' t' e' i))
    {U} (hu : U ∈ 𝓝 (B x)) :
    Ev (∀ j, s.later i j → sample P g' t' e' j ∈ U) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hj => (d.stuck r hx hret hi hh hj).mem hu

private lemma uniform (r : Ev (Ride R g' s t' e'))
    (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e')
    (hx : x ∈ c.nodes)
    (hp : Ev (EndsAt g' s (B' x) t' e')) (h₀ : EndsAt g s (B x) t e)
    {U} (hu : U ∈ 𝓝 (B x)) :
    ∃ i : ℤ, Ev (Late P s t' i) ∧ Ev (∀ j, s.later i j → sample P g' t' e' j ∈ U) := by
  obtain ⟨V, hv, hm⟩ := uniform_near (sample P g' t' e')
    (fun i => Late P s t' i → ∀ j, s.later i j → sample P g' t' e' j ∈ U)
    (fun _ hh => ev_imp.mpr fun hi => d.forward r hx (d.returns hx hp) hi hh hu)
  obtain ⟨i, hi⟩ := (d.checkpoint r ht he hx h₀ hv).exists
  exact ⟨i, hi.left, (hm.and hi).mono fun h => h.1 i h.2.2 h.2.1⟩

theorem bundle (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e') (hs : Ev (e' ∈ seamSet R))
    (hx : x ∈ c.nodes)
    (hp : Ev (EndsAt g' s (B' x) t' e')) (h₀ : EndsAt g s (B x) t e) :
    Bundle P s uf @g' @t' @e' (B x) := by
  intro U hu
  have r := d.rider hx hs hp
  obtain ⟨i, hi, hm⟩ := d.uniform r ht he hx hp h₀ hu
  refine ⟨signed s i, ?_⟩
  filter_upwards [r, hi, hm] with _ r hi hm j hj
  exact ⟨(r.through (hi.later d.dag.pos hj)).lives, hm j hj⟩

omit [DiskPastAPI] [EndAPI] [CellAPI] in
private lemma confine (r : Ev (Ride R g' s t' e'))
    (hi : Ev (Late P s t' i)) {b : Dir} {δ}
    (h : Ev (∀ j, s.later i j → sample P g' t' e' j ∈ Metric.ball b δ)) :
    Ev (Confined P R g' b δ (s.tail i) (sample P g' t' e')) := by
  filter_upwards [d.n.setup, r, hi, h] with _ a r hi h
  exact ⟨r.chain (metric_periodic a.setting) (fun _ hj => hi.later d.dag.pos hj), fun hj => h _ hj⟩

lemma returns_end (r : Ev (Ride R g' s t' e')) (hx : x ∈ c.nodes)
    (hret : Returns P g' s t' e' (B x)) :
    Ev (EndsAt g' s (B' x) t' e') := by
  obtain ⟨i, hi, -⟩ := later_ev 0 d.dag.pos t' s
  obtain ⟨j, hj, hh⟩ := hret i
  have hl := ev_later d.dag.pos hi hj
  obtain ⟨δ, hδ, test⟩ := d.test x hx
  have ha := d.forward r hx hret hl hh (Metric.ball_mem_nhds _ hδ)
  have he := (test.half s (d.confine r hl ha)).1
  filter_upwards [r, hl, d.round hx, he] with _ r hl b he
  exact (seam_ends b j (r.through hl).lives).mp he

lemma peeled (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e') (hs : Ev (e' ∈ seamSet R))
    (hx : x ∈ c.nodes)
    (hp : Ev (EndsAt g' s (B' x) t' e')) (h₀ : Peeled g s (B x) t e) :
    Ev (Peeled g' s (B' x) t' e') := by
  obtain ⟨δ, hδ, test⟩ := d.test x hx
  have r := d.rider hx hs hp
  obtain ⟨i, hi, hm⟩ := d.uniform r ht he hx hp h₀.toEndsAt (Metric.ball_mem_nhds _ hδ)
  have hl := (r.and hi).mono fun h => h.1.through h.2
  obtain ⟨hl₀, hf⟩ := d.n.limit ht (.const _) he hs hl
  have hh := (test.half s (d.confine r hi hm)).2 _ hf
    ((seam_peels (d.base.closedRay hx) i hl₀.lives).mpr h₀)
  filter_upwards [hl, hh, d.round hx] with _ hl hh b
  exact (seam_peels b i hl.lives).mp hh

end Trial

/-! ## Finding halos -/

/-- Red end condition. -/
def Red (g : Met) (h : Sheet) (s : End) (t : ℝ) (e : Dir) : Prop :=
  match s with
  | .unstable => h.Approaches g t e
  | .stable => h.defect t e = 0

lemma Arc.sheet (a : Arc R g t e u f) (hv : h.Valid g) (he : h.defect t e = 0) :
    h.defect u f = 0 := by
  rw [← a.eq, phase_eq he, hv.invariant]
  exact hv.raw.defect_phase ..

lemma Arc.red [Sheet.LabelAPI] (a : Arc R g t e u f) (hv : h.Valid g)
    (he : Red g h s t e) : Red g h s u f := by
  cases s with
  | unstable => exact a.approach he
  | stable => exact a.sheet hv he

/-- For the stable side we must in addition deal with the possibility
of a non-red ray limiting to red ones; we need to move until even the
defect is appreciable. -/
def Tint (g' : Hy Met) (h' : Hy Sheet) (s : End) (t' : Hy ℝ) (e' : Hy Dir) : Prop :=
  match s with
  | .unstable => Ev (h'.Approaches g' t' e')
  | .stable => Near (𝓝 0) (h'.defect t' e')

lemma per_g (a : GraphSetup P R g h) : Function.Periodic g (tx P 0) :=
  metric_periodic a.setting

lemma signed_add (s : End) (a b : ℝ) : signed s (a+b) = signed s a + signed s b := by
  cases s <;> simp [signed, add_comm]

lemma Ride.echo (r : Ride R g s t e) (a : GraphSetup P R g h) (i : ℤ) :
    Ride R g s (t + i * P) e := by
  refine ⟨r.state, ?_⟩
  intro u
  obtain ⟨u, rfl⟩ : ∃ v, u = v + i * P := ⟨_, (sub_add_cancel ..).symm⟩
  rw [echo_through (per_g a), signed_add, signed_add]
  intro hu
  exact r.through (le_of_add_le_add_right hu)

lemma untint [Sheet.BasinAPI] (a : Ev (GraphSetup P R g' h')) (i : Hy ℤ)
    (ht : Tint g' h' s (t' + i * P) e') : Tint g' h' s t' e' := by
  cases s <;> unfold Tint at *
  · refine ht.congr ?_
    exact a.mono fun a => echo_defect a.setting.periodic _
  filter_upwards [a, ht] with _ a ht
  have hg : shift (i * P) g' = g' := funext (echo_tx (per_g a) _)
  rwa [← h'.approaches_shift, echo_sheet a.setting.periodic, hg] at ht

private lemma stronger [Sheet.GentleLowAPI] (n : Neighbor P R g h g' h')
    (r : Ev (Ride R g' s t' e')) (h : ¬ Ev (Red g' h' s t' e')) :
    ∃ (u : Hy ℝ) (f : Hy Dir), Ev (signed s t' ≤ signed s u) ∧
      Ev (Arc R g' t' e' u f) ∧ Ev (Ride R g' s u f) ∧ ¬ Tint g' h' s u f := by
  cases s with
  | unstable =>
    exact ⟨t', e', .of_forall le_rfl,
      (r.and n.setup).mono (fun h => Arc.refl h.2.setting.setup _ h.1.state), r, h⟩
  | stable =>
    by_contra hx
    refine h (n.sticks (r.mono fun r => r.state.2)
      (r.mono fun r _ hu => (r.through hu).lives) ?_)
    intro u hu
    by_contra hv
    refine hx ⟨u, _, hu, ?_, ?_, hv⟩
    · exact (r.and hu).mono fun h => ⟨h.1.state.2, h.1.through h.2, rfl⟩
    · exact (r.and hu).mono fun h => h.1.move h.2

lemma Trial.red [DiskPastAPI] [Sheet.RayAPI] [Sheet.LabelAPI] [Sheet.GentleLowAPI]
    (d : Trial c P R g h B g' h' B')
    (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e') (hs : Ev (e' ∈ seamSet R))
    (h : Red g h s t e) : Tint g' h' s t' e' := by
  cases s with
  | stable => exact (d.n.tiny_defect ht he).mpr h
  | unstable => exact (d.n.approach ht he hs h).1

lemma classify_ride (d : DAG c P R g h B) (r : Ride R g s t e) :
    Red g h s t e ∨ ∃ x ∈ c.nodes, EndsAt g s (B x) t e := by
  cases s with
  | unstable => exact d.past _ _ r.state.2 (fun _ hu => r.through (neg_le_neg hu))
  | stable => exact d.future _ _ r.state.2 (fun _ hu => r.through hu)

lemma undo_halo (a : Ev (GraphSetup P R g' h')) {b}
    (hl : Ev (Late P s (t' + j * P) i))
    (hn : Near (𝓝 b) (sample P g' (t' + j * P) e' i)) :
    Ev (Late P s t' (i-j)) ∧ Near (𝓝 b) (sample P g' t' e' (i-j)) := by
  have eq : Ev (i * P = ((i-j : ℤ) : ℝ) * P + j * P) :=
    .of_forall (by intro; rw [Int.cast_sub, sub_mul, sub_add_cancel])
  constructor
  · unfold Late at *
    filter_upwards [eq, hl] with _ eq hl
    rw [eq, signed_add, signed_add] at hl
    exact le_of_add_le_add_right hl
  · refine hn.congr ?_
    filter_upwards [a, eq] with _ a eq
    rw [sample, sample, eq, echo_pRay (per_g a)]

lemma pull_halo (a : Ev (Arc R g' t' e' u' f')) (r : Ev (Ride R g' s u' f'))
    (hl : Ev (Late P s u' i)) {b} (hn : Near (𝓝 b) (sample P g' u' f' i)) :
    Near (𝓝 b) (sample P g' t' e' i) := by
  refine hn.congr ?_
  filter_upwards [a, r, hl] with _ a r hl using (a.motion (r.through hl).lives).symm

namespace Trial
variable (d : Trial c P R g h B g' h' B')
include d
variable [DiskPastAPI] [EndAPI] [Sheet.RayAPI] [Sheet.LabelAPI]
  [Sheet.GentleLowAPI] [Sheet.BasinAPI]

private lemma first_halo (r₀ : Ev (Ride R g' s t' e')) (hn : ¬ Ev (Red g' h' s t' e')) :
    ∃ i : Hy ℤ, Ev (Late P s t' i) ∧
      ∃ x ∈ c.nodes, Near (𝓝 (B x)) (sample P g' t' e' i) := by
  obtain ⟨u, f, htu, a, r, h⟩ := stronger d.n r₀ hn
  obtain ⟨t, j, ht⟩ := recenter d.n.pos u
  have r' : Ev (Ride R g' s (u + j * P) f) :=
    (r.and d.n.setup).mono fun h => h.1.echo h.2 j
  have hs := r.mono fun r => r.state
  obtain ⟨e, -, he⟩ := (compact_state R).exists_near hs
  rcases classify_ride d.dag (d.shadow r' ht he) with hb | ⟨x, hx, hp⟩
  · exact (h (untint d.n.setup j (d.red ht he hs hb))).elim
  obtain ⟨i, hl, hm⟩ := d.halo r' ht he hx hp
  obtain ⟨hl', hm'⟩ := undo_halo d.n.setup hl hm
  exact ⟨i-j, ev_trans htu hl', x, hx, pull_halo a r hl' hm'⟩

lemma returns_some (r : Ev (Ride R g' s t' e')) (hn : ¬ Ev (Red g' h' s t' e')) :
    ∃ x ∈ c.nodes, Returns P g' s t' e' (B x) := by
  refine one_cofinal c.nodes (fun i j : Hy ℤ => Ev (s.later i j)) 0
    (fun _ _ _ h h' => (h.and h').mono fun h => later_trans h.1 h.2) ?_
    (fun x i => Near (𝓝 (B x)) (sample P g' t' e' i)) ?_
  · intro i j
    obtain ⟨k, hk⟩ := ev_exists.mp (show Ev (∃ k, s.later i k ∧ s.later j k) from
      .of_forall (later_directed ..))
    exact ⟨k, hk.left, hk.right⟩
  intro i
  obtain ⟨j, hl, hj⟩ := later_ev i d.dag.pos t' s
  have r' := (r.and hl).mono fun h => h.1.move h.2
  have a : Ev (Arc R g' t' e' (j * P) (sample P g' t' e' j)) :=
    (r.and hl).mono fun h => ⟨h.1.state.2, h.1.through h.2, rfl⟩
  obtain ⟨k, hk, x, hx, hm⟩ := d.first_halo r' (by
    intro h
    apply hn
    filter_upwards [a, h, d.n.setup] with _ a h s using a.symm.red s.setting.valid h)
  refine ⟨k, ?_, x, hx, pull_halo a r' hk hm⟩
  filter_upwards [hj, hk] with _ hj hk using later_trans hj ((later_iff d.dag.pos).mpr hk)

lemma classify [CellAPI] (s : End) :
    Ev (∀ t e, Ride R g' s t e →
      Red g' h' s t e ∨ ∃ x ∈ c.nodes, EndsAt g' s (B' x) t e) := by
  refine ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun r =>
    ev_or.mpr (or_iff_not_imp_left.mpr fun h => ?_)
  obtain ⟨x, hx, hret⟩ := d.returns_some r h
  exact (d.returns_end r hx hret).mono fun h => ⟨x, hx, h⟩

end Trial

/-! ## Connectors -/

lemma seam_unwind (hl : Lives g t e 0) (hu : rad e.2 = 1)
    {b} (he : pRay g t e 0 = b) :
    e = pRay g 0 b t := by
  rw [← he, hl.p_back, normed_eq hu]

namespace Trial
variable (d : Trial c P R g h B g' h' B')
include d
variable [DiskPastAPI] [EndAPI]

lemma whole (hy : y ∈ c.nodes) (hf : Ev (EndsAt g' .stable (B' y) t' e')) :
    Ev (∀ u, Through g' (shell 0 R) t' e' u) :=
  (d.movesRoad.and hf).mono fun h => h.1.whole hy h.2

omit [DiskPastAPI] [EndAPI] in
private lemma whole_chain (hw : Ev (∀ u, Through g' (shell 0 R) t' e' u)) :
    Ev (SeamChain P R g' univ (sample P g' t' e')) := by
  filter_upwards [d.n.setup, hw] with _ s hw
  exact chain (per_g s) (fun _ _ _ _ => Arc.of_pair (hw _) (hw _))

lemma surrounds (hx : x ∈ c.nodes) (hy : y ∈ c.nodes)
    (hp : Ev (EndsAt g' .unstable (B' x) t' e'))
    (hf : Ev (EndsAt g' .stable (B' y) t' e'))
    (k : Hy ℤ) :
    ∃ i j : Hy ℤ, Span P R g' (sample P g' t' e') i j ∧ Ev (k ∈ Icc i j) ∧
      Near (𝓝 (B x)) (sample P g' t' e' i) ∧ Near (𝓝 (B y)) (sample P g' t' e' j) := by
  obtain ⟨i, hi, hhi⟩ := d.returns hx hp k
  obtain ⟨j, hj, hhj⟩ := d.returns hy hf k
  simp only [later_minus, later_plus] at hi hj
  refine ⟨i, j, ⟨ev_trans hi hj, ?_⟩, ev_icc hi hj, hhi, hhj⟩
  exact (d.whole_chain (d.whole hy hf)).mono fun h => h.restrict (subset_univ _)

variable [CellAPI]

private lemma homoclinic (hx : x ∈ c.nodes)
    (hp : Ev (EndsAt g' .unstable (B' x) t' e')) (hf : Ev (EndsAt g' .stable (B' x) t' e'))
    (hu : Ev (rad e'.2 = 1)) :
    Ev (e' = pRay g' 0 (B' x) t') := by
  obtain ⟨δ, hδ, test⟩ := d.test x hx
  have hw := d.whole hx hf
  have hs : Ev (∀ k, dist (sample P g' t' e' k) (B x) < δ) := by
    refine ev_forall.mpr fun k => ?_
    obtain ⟨i, j, s₀, hk, hi, hj⟩ := d.surrounds hx hx hp hf k
    exact ((d.trace hx hx s₀ hi hj).same rfl k hk).mem (Metric.ball_mem_nhds _ hδ)
  have he := test.full (((d.whole_chain hw).and hs).mono fun h => ⟨h.1, fun _ => h.2 _⟩)
  filter_upwards [hw, hu, he] with _ hw hu he
  apply seam_unwind (hw 0).lives hu
  simpa only [sample, Int.cast_zero, zero_mul] using he 0

private lemma peeled_here (hx : x ∈ c.nodes)
    (hp : Ev (EndsAt g' s (B' x) t' e'))
    (hw : Ev (∀ u, Through g' (shell 0 R) t' e' u))
    (he : Near (𝓝 e) (sample P g' t' e' i))
    (h₀ : Peeled g s (B x) 0 e) :
    Ev (Peeled g' s (B' x) t' e') := by
  have ha := hw.all (i * P)
  have hb := d.round hx
  have hp' : Ev (EndsAt g' s (B' x) 0 (sample P g' t' e' i)) := by
    filter_upwards [ha, hb, hp] with _ a b h using (seam_ends b _ a.lives).mpr h
  have hh := d.peeled (.const 0) he (ha.mono fun a => state_finish a) hx hp' h₀
  filter_upwards [ha, hb, hh] with _ a b h using (seam_peels b _ a.lives).mp h

private lemma links :
    Ev (∀ (t : ℝ) (e : Dir), rad e.2 = 1 →
      ∀ x ∈ c.nodes, ∀ y ∈ c.nodes,
        EndsAt g' .unstable (B' x) t e → EndsAt g' .stable (B' y) t e →
        (x = y ∧ e = pRay g' 0 (B' x) t) ∨
        (Adjacent c x y ∧ Peeled g' .unstable (B' x) t e ∧ Peeled g' .stable (B' y) t e)) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun e => ev_imp.mpr fun hu =>
    ev_fin.mpr fun x hx => ev_fin.mpr fun y hy => ev_imp.mpr fun hp => ev_imp.mpr fun hf => ?_
  by_cases eq : x = y
  · subst y
    exact (d.homoclinic hx hp hf hu).mono fun h => .inl ⟨rfl, h⟩
  obtain ⟨i, j, s₀, -, hi, hj⟩ := d.surrounds hx hy hp hf 0
  obtain ⟨k, f, p⟩ := (d.trace hx hy s₀ hi hj).move eq
  have hw := d.whole hy hf
  exact ((d.peeled_here hx hp hw p.center p.connector.past).and
    (d.peeled_here hy hf hw p.center p.connector.future)).mono fun h =>
      .inr ⟨p.connector.edge, h⟩

theorem persist [Sheet.RayAPI] [Sheet.LabelAPI] [Sheet.GentleLowAPI] [Sheet.BasinAPI] :
    Ev (DAG c P R g' h' B') := by
  filter_upwards [d.movesRoad, d.classify .unstable, d.classify .stable, d.links]
    with _ r p f l
  refine ⟨r.env, r.setup.gentle, r.bridge, r.distinct, r.inside, ?_, ?_, l⟩
  · intro t e hu h
    exact p t e ⟨⟨disk.mp (h _ le_rfl).start, hu⟩, fun hv => h _ (neg_le_neg_iff.mp hv)⟩
  · intro t e hu h
    exact f t e ⟨⟨disk.mp (h _ le_rfl).start, hu⟩, fun hv => h _ hv⟩

/-! ## Limits of ends and connectors -/

theorem past [Sheet.RayAPI] [Sheet.LabelAPI] [Sheet.GentleLowAPI]
    (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e')
    (hs : Ev (e' ∈ seamSet R)) (hx : x ∈ c.nodes)
    (hp : Ev (EndsAt g' .unstable (B' x) t' e')) :
    ∃ y ∈ c.nodes, c.Reaches x y ∧ EndsAt g .unstable (B y) t e := by
  have r := d.rider hx hs hp
  rcases classify_ride d.dag (d.shadow r ht he) with ha | ⟨y, hy, hp₀⟩
  · have hna : Ev (¬ h'.Approaches g' t' e') :=
      (d.movesRoad.and hp).mono fun h => h.1.not_approaches hx h.2
    exact (ev_not.mp hna (d.red ht he hs ha)).elim
  obtain ⟨j, hj, hhj⟩ := d.halo r ht he hy hp₀
  obtain ⟨i, hi, hhi⟩ := d.returns hx hp j
  have hl := ev_later d.dag.pos hj hi
  simp only [later_minus] at hi
  exact ⟨y, hy, (d.trace hx hy (d.span r hl hj hi) hhi hhj).reaches hx, hp₀⟩

theorem future (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e')
    (hs : Ev (e' ∈ seamSet R)) (hx : x ∈ c.nodes)
    (hf : Ev (EndsAt g' .stable (B' x) t' e')) :
    h.defect t e = 0 ∨ ∃ y ∈ c.nodes, c.Reaches y x ∧ EndsAt g .stable (B y) t e := by
  have r := d.rider hx hs hf
  rcases classify_ride d.dag (d.shadow r ht he) with hd | ⟨y, hy, hf₀⟩
  · exact .inl hd
  obtain ⟨i, hi, hhi⟩ := d.halo r ht he hy hf₀
  obtain ⟨j, hj, hhj⟩ := d.returns hx hf i
  have hl := ev_later d.dag.pos hi hj
  simp only [later_plus] at hj
  exact .inr ⟨y, hy, (d.trace hy hx (d.span r hi hl hj) hhi hhj).reaches hy, hf₀⟩

theorem connector (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e')
    (hs : Ev (e' ∈ seamSet R)) (hx : x ∈ c.nodes) (hy : y ∈ c.nodes)
    (hp : Ev (EndsAt g' .unstable (B' x) t' e')) (hf : Ev (EndsAt g' .stable (B' y) t' e')) :
    e = pRay g 0 (B x) t ∨ e = pRay g 0 (B y) t ∨
      (EndsAt g .unstable (B x) t e ∧ EndsAt g .stable (B y) t e) := by
  obtain ⟨hl, h⟩ := d.n.limit ht (.const 0) he hs ((d.whole hy hf).all 0)
  have hn : Near (𝓝 (pRay g t e 0)) (sample P g' t' e' 0) := by
    simpa only [sample, Int.cast_zero, zero_mul]
  obtain ⟨i, j, s₀, hk, hi, hj⟩ := d.surrounds hx hy hp hf 0
  have hu := (he.closed (compact_state R).isClosed hs).2
  rcases d.on_trace hx hy s₀ hi hj hk hn with hx | hy | w
  · exact .inl (seam_unwind hl.lives hu hx)
  · exact .inr (.inl (seam_unwind hl.lives hu hy))
  · exact .inr (.inr ⟨(endsAt_pRay hl.lives).mp w.past.toEndsAt,
      (endsAt_pRay hl.lives).mp w.future.toEndsAt⟩)

end Trial

/-! ## Isolation -/

lemma ev_any_fin {X : Type*} {F : Finset X} {p : Hy (X → Prop)}
    (h : Ev (∃ x ∈ F, p x)) : ∃ x ∈ F, Ev (p x) := by
  by_contra h'
  have hall : Ev (∀ x ∈ F, ¬ p x) :=
    ev_fin.mpr fun x hx => ev_not.mpr fun h => h' ⟨x, hx, h⟩
  obtain ⟨_, h, x, hx, hp⟩ := (hall.and h).exists_point
  exact h x hx hp

def Incident (c : Circuit) (g : Met) (B : Node → Dir) (s : End) (t : ℝ) (e : Dir) :=
  ∃ x ∈ c.nodes, EndsAt g s (B x) t e

lemma Incident.echo [EndAPI] (hi : Incident c g B s t e)
    (d : Road c P R g h B) (i : ℤ) : Incident c g B s (t + i * P) e := by
  obtain ⟨x, hx, he⟩ := hi
  exact ⟨x, hx, he.echo (d.closedRay hx) i⟩

lemma Incident.nonred [EndAPI] (hi : Incident c g B s t e)
    (d : Road c P R g h B) (hu : rad e.2 = 1) : h.defect t e ≠ 0 := by
  obtain ⟨x, hx, he⟩ := hi
  simpa only [normed_eq hu] using d.not_sheet hx he

lemma Incident.gap [EndAPI] (hi : Incident c g B .stable t e)
    (d : Road c P R g h B) : h.gap (tx t e.1) < 0 := by
  obtain ⟨x, hx, he⟩ := hi
  exact d.within hx he

namespace Trial
variable (d : Trial c P R g h B g' h' B')
include d
variable [DiskPastAPI] [EndAPI] [CellAPI] [Sheet.RayAPI] [Sheet.LabelAPI] [Sheet.GentleLowAPI]

lemma meet (hiso : Isolated c g B) (ht : Near (𝓝 t) t')
    (he : Near (𝓝 e) e') (hf : Near (𝓝 f) f')
    (hs : Ev (e' ∈ seamSet R)) (hs' : Ev (f' ∈ seamSet R)) (eq : e.1 = f.1)
    (hx : x ∈ c.nodes) (hy : y ∈ c.nodes)
    (hp : Ev (EndsAt g' .unstable (B' x) t' e')) (hb : Ev (EndsAt g' .stable (B' y) t' f'))
    (hor : Ev (Incident c g' B' .stable t' e' ∨ Incident c g' B' .unstable t' f')) :
    c.Reaches x y := by
  have hu := (he.closed (compact_state R).isClosed hs).2
  have hu' := (hf.closed (compact_state R).isClosed hs').2
  obtain ⟨x₀, hx₀, hx₁, hp₀⟩ := d.past ht he hs hx hp
  obtain ⟨hne, hor₀⟩ : h.defect t f ≠ 0 ∧
      (Incident c g B .stable t e ∨ Incident c g B .unstable t f) := by
    rcases ev_or.mp hor with h | h
    · obtain ⟨z, hz, h⟩ := ev_any_fin h
      have hne := (show Incident c g B .unstable t e from ⟨_, hx₀, hp₀⟩).nonred d.base hu
      obtain ⟨_, hw, -, h⟩ := (d.future ht he hs hz h).resolve_left hne
      have hi : Incident c g B .stable t e := ⟨_, hw, h⟩
      refine ⟨fun hd => ?_, .inl hi⟩
      have hg := hi.gap d.base
      rw [eq] at hg
      exact hg.ne (gap_of_defect hd)
    · obtain ⟨z, hz, h⟩ := ev_any_fin h
      obtain ⟨_, hw, -, h⟩ := d.past ht hf hs' hz h
      have hi : Incident c g B .unstable t f := ⟨_, hw, h⟩
      exact ⟨hi.nonred d.base hu', .inr hi⟩
  obtain ⟨y₀, hy₀, hy₁, hb₀⟩ := (d.future ht hf hs' hy hb).resolve_left hne
  exact hx₁.trans ((hiso _ _ _ hu hu' _ hx₀ _ hy₀ hp₀ hb₀ hor₀ eq).trans hy₁)

theorem isolation (hiso : Isolated c g B) : Ev (Isolated c g' B') := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun e => ev_forall.mpr fun f =>
    ev_imp.mpr fun hu => ev_imp.mpr fun hu' =>
      ev_fin.mpr fun x hx => ev_fin.mpr fun y hy =>
        ev_imp.mpr fun hp => ev_imp.mpr fun hb => ev_imp.mpr fun hor => ev_imp.mpr fun eq => ?_
  have hs' : Ev (f ∈ seamSet R) := by
    filter_upwards [hu', d.whole hy hb] with _ hu h using ⟨disk.mp (h t).start, hu⟩
  have hs : Ev (e ∈ seamSet R) := by
    filter_upwards [hu, eq, hs'] with _ hu eq hs using ⟨by rw [eq]; exact hs.1, hu⟩
  obtain ⟨_, i, ht⟩ := recenter d.dag.pos t
  obtain ⟨_, -, he⟩ := (compact_state R).exists_near hs
  obtain ⟨_, -, hf⟩ := (compact_state R).exists_near hs'
  refine ev_const.mpr (d.meet hiso ht he hf hs hs' (he.fst.eq_of_eq hf.fst eq) hx hy
    ((hp.and (d.round hx)).mono fun h => h.1.echo h.2 i)
    ((hb.and (d.round hy)).mono fun h => h.1.echo h.2 i) ?_)
  filter_upwards [hor, d.movesRoad] with _ h a
  exact h.imp (fun h => Incident.echo h a i) (fun h => Incident.echo h a i)

end Trial

/-! ## A continuous-time version of tail control -/

lemma later_time (ht : Near (𝓝 t) t') (hl : Near s.limit u') :
    Ev (signed s t' ≤ signed s u') := by
  cases s with
  | stable =>
    exact ev_trans ((ht.ev_lt (.const _) (lt_add_one t)).mono fun h => h.le)
      (hl.ev (eventually_ge_atTop (t+1)))
  | unstable =>
    exact (ev_trans (a := u') (c := t') (hl.ev (eventually_le_atBot (t-1)))
      (((Near.const _).ev_lt ht (sub_one_lt t)).mono fun h => h.le)).mono fun h => neg_le_neg h

lemma late_add (hl : Near s.limit t') (hu : Near (𝓝 u) u') :
    Near s.limit (t' + u') := by
  cases s with
  | stable => exact Tendsto.atTop_add hl hu
  | unstable => exact Tendsto.atBot_add hl hu

lemma bundle_late {b : Dir} (h : Bundle P s uf @g' @t' @e' b) (hp : 0 < P)
    (hl : Near s.limit (i * P)) :
    Near (𝓝 b) (sample P g' t' e' i) := by
  intro U hu
  obtain ⟨r, hr⟩ := h U hu
  have hm : Ev (r ≤ signed s i) := by
    cases s with
    | stable =>
      exact (hl.ev (eventually_ge_atTop (r * P))).mono fun h =>
        (mul_le_mul_iff_left₀ hp).mp h
    | unstable =>
      exact (hl.ev (eventually_le_atBot (-r * P))).mono fun h =>
        by simpa only [signed, neg_neg] using neg_le_neg ((mul_le_mul_iff_left₀ hp).mp h)
  change Ev (sample P g' t' e' i ∈ U)
  filter_upwards [hr, hm] with _ hr hm using (hr i hm).2

lemma Neighbor.late_echo [DiskPastAPI] (n : Neighbor P R g h g' h')
    (r : Ev (Ride R g' s t' e')) {b} (h : Bundle P s uf @g' @t' @e' b)
    (ht : Near (𝓝 t) t') (hl : Near s.limit u') (hu : Near (𝓝 u) (u' + i * P)) :
    Near (𝓝 (pRay g 0 b u)) (pRay g' t' e' u') := by
  have hj : Near s.limit (((-i : ℤ) : ℝ) * P) :=
    (late_add hl hu.neg).congr (.of_forall (by intro; rw [Int.cast_neg, neg_mul]; abel))
  have hb := bundle_late h n.pos hj
  have a : Ev (Arc R g' 0 (sample P g' t' e' (-i)) (u' + i * P) (pRay g' t' e' u')) := by
    filter_upwards [r, later_time ht hj, later_time ht hl, n.setup] with _ r hj hl env
    have ha := (echo_arc (per_g env) i).mpr (Arc.of_pair (r.through hj) (r.through hl))
    simpa only [sample, Int.cast_neg, neg_mul, neg_add_cancel] using ha
  have hq := (n.limit (.const 0) hu hb (a.mono fun a => a.start)
    (a.mono fun a => a.through)).2
  exact hq.congr (a.mono fun a => a.eq)

/-! ## Persistence of marks: secants

We will use secants for comparing gates and excluding accumulation at the
write. Here is the analytic input: despite weak convergence, the event along
a ray through the interior still converges in C¹ *in its time parameter*.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma secant {f : ℝ → E} {f' : Hy (ℝ → E)}
    (hf : TendsCAt 1 uf @f' f t) (ht : Near (𝓝 t) t') (hu : Near (𝓝 t) u')
    (hne : Ev (u' ≠ t')) :
    Near (𝓝 (deriv f t)) ((u' - t')⁻¹ • (f' u' - f' t')) := by
  have hs : Near (𝓝 0) (u' - t') := by simpa only [sub_self] using hu.sub ht
  simpa only [Near, deriv, smul_eq_mul, mul_one, add_sub_cancel] using
    hf.tendsto_slope ht (tendsto_const_nhds (x := 1))
      (hs.within (hne.mono fun h => sub_ne_zero.mpr h))

lemma jet_velocity {f : ℝ → E} {v} (hf : HasDerivAt f v t) :
    iteratedFDeriv ℝ 1 f t =
      (continuousMultilinearCurryFin1 ℝ ℝ E).symm (ContinuousLinearMap.toSpanSingletonCLE v) := by
  ext
  rw [iteratedFDeriv_one_apply, hf.hasFDerivAt.fderiv]
  rfl

lemma event_cd (hl : Lives g t e u) : ContDiffAt ℝ 1 (event g t e) u := by
  have hi : ContDiffAt ℝ 1 (fun v => (t, e, v)) u :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have h := hl.cd1.comp (g := inputs (ray g)) u hi
  exact contDiffAt_id.tx h.fst

lemma Neighbor.event_near [DiskPastAPI] (n : Neighbor P R g h g' h')
    (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e') (hs : Ev (e' ∈ seamSet R))
    (hi : ∀ v ∈ Icc t u, rad (pRay g t e v).1 < R) :
    TendsCAt 1 uf (fun _ => event g' t' e') (event g t e) u := by
  have b := (n.limit ht (.const u) he hs (n.stay ht (.const u) he hs hi).1).1
  have hj := b.lives.finish
  refine TendsCAt.of_near_jet (event_cd b.lives) fun v hv => ?_
  have a := (n.stay ht hv he hs hi).1
  have r := n.near_ray ht hv he b a
  have z := near_tx hv r.fst
  refine ⟨a.mono fun h => event_cd h.lives, fun k hk => ?_⟩
  have hk : k ≤ 1 := by exact_mod_cast hk
  interval_cases k
  · simp only [iteratedFDeriv_zero_eq_comp]
    exact z.map_nhds (continuousMultilinearCurryFin0 ..).symm.continuous.continuousAt
  · have vi := (((n.metric b.finish).near z).prodMk r.snd).map_nhds
      (cd_tang (n := 0) hj.1.sliced hj.2).continuousAt
    rw [jet_velocity (f := event g t e) b.lives.base_deriv]
    refine ((vi.map_nhds ContinuousLinearMap.toSpanSingletonCLE.continuous.continuousAt).map_nhds
      (continuousMultilinearCurryFin1 ..).symm.continuous.continuousAt).congr ?_
    exact a.mono fun h => (jet_velocity h.lives.base_deriv).symm

lemma match_secant {f₁ f₂ : ℝ → E} {f₁' f₂' : Hy (ℝ → E)}
    (h₁ : TendsCAt 1 uf @f₁' f₁ t) (h₂ : TendsCAt 1 uf @f₂' f₂ t)
    (hd : deriv f₁ t ≠ deriv f₂ t)
    (ht : Near (𝓝 t) t') (hu : Near (𝓝 t) u')
    (a : Ev (f₁' t' = f₂' t')) (b : Ev (f₁' u' = f₂' u')) :
    Ev (u' = t') := by
  by_contra hn
  refine hd ((secant h₁ ht hu (ev_not.mpr hn)).eq_of_eq (secant h₂ ht hu (ev_not.mpr hn)) ?_)
  filter_upwards [a, b] with _ a b using by rw [a, b]

lemma compare_secant {f : ℝ → E} {f' : Hy (ℝ → E)} {g : ℝ → ℝ} {g' : Hy (ℝ → ℝ)}
    (hf : TendsCAt 1 uf @f' f t) (hg : TendsCAt 1 uf @g' g t)
    (hd : 0 < deriv g t)
    (ht : Near (𝓝 t) t') (hu : Near (𝓝 t) u')
    (h : Ev (f' t' = 0 ∧ g' t' = 0))
    (hs : ∀ ε : ℝ, 0 < ε → Ev (|g' u'| < ε * ‖f' u'‖)) :
    False := by
  have hn : Ev (u' ≠ t') := by
    filter_upwards [h, hs 1 one_pos] with _ h hs
    rintro he
    simp [he, h] at hs
  apply hd.not_ge
  have hh (ε : ℝ) (he : 0 < ε) : deriv g t ≤ ε * ‖deriv f t‖ := by
    apply (secant hg ht hu hn).le ((Near.const ε).mul (secant hf ht hu hn).norm)
    filter_upwards [h, hs ε he] with _ h hs
    refine le_trans (le_abs_self _) ?_
    rw [h.1, h.2, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs, smul_eq_mul, abs_mul,
      mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left hs.le (abs_nonneg _)
  let l := 𝓝[>] (0 : ℝ)
  have h := ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const ‖deriv f t‖)
    (show ∀ᶠ ε in l, deriv g t ≤ ε * ‖deriv f t‖ from by
      filter_upwards [self_mem_nhdsWithin] with ε he using hh ε he)
  simpa using h

end

/-! ## A trial with marks -/

structure Ink (c : Circuit) (P R : ℝ) (g : Met) (h : Sheet)
    (src sink : ℝ → V 3) (p : Program)
    (g' : Hy Met) (h' : Hy Sheet) (src' sink' : Hy (ℝ → V 3)) (p' : Hy Program) : Prop where
  d : MarkedGeo c P R g h src sink p
  trial : Trial c P R g h p.bridge g' h' p'.bridge
  poles : MovesPoles P src sink uf @g' @h' @src' @sink'
  marks : MovesMarks c P p uf @g' @p'
  runs : Ev (Etch c P R g' h' src' sink' p')

variable {P R : ℝ} {g : Met} {h : Sheet} {src sink : ℝ → V 3}
  {g' : Hy Met} {h' : Hy Sheet} {src' sink' : Hy (ℝ → V 3)}
  {t u : ℝ} {t' u' : Hy ℝ}
  {c : Circuit} {p : Program} {p' : Hy Program}
  {i j : Terminal} {k : Gate} {w y : Cord} {x : Socket}

lemma Etch.interior [DiskPastAPI] [EndAPI] (e : Etch c P R g h src sink p)
    (hw : w ∈ c.cords) : rad (p.ray w).1 < R := by
  have hg : h.gap (tx (p.time w) (p.along g w (p.time w)).1) ≤ 0 := by
    rcases cord_split hw with ⟨i, hi, rfl⟩ | hl
    · exact e.launch hi
    · exact (e.lands hl _).2.le
  rw [e.self hw] at hg
  exact gap_position e.dag.setting hg

namespace Ink
variable (a : Ink c P R g h src sink p g' h' src' sink' p')
include a

lemma n : Neighbor P R g h g' h' := a.trial.n
lemma compass : Compass P R g h src sink g' h' src' sink' :=
  ⟨a.n, a.d.poles, a.poles⟩

lemma time (hw : w ∈ c.cords) : Near (𝓝 (p.time w)) (p'.time w) := a.marks.time w hw
lemma ray (hw : w ∈ c.cords) : Near (𝓝 (p.ray w)) (p'.ray w) := a.marks.ray w hw
lemma gate (hi : i ∈ c.terms) :
    Near (𝓝 (p.gateTime i.gate)) (p'.gateTime i.gate) := a.time (in_cord hi)

lemma runs_end (hx : x ∈ c.sockets) :
    Ev (EndsAt g' x.side (p'.bridge (x.bridge c)) (p'.time x.cord) (p'.ray x.cord)) :=
  a.runs.mono fun e => (e.marks.socket x hx).toEndsAt

variable [DiskPastAPI] [EndAPI]

lemma state (hw : w ∈ c.cords) : Ev (p'.ray w ∈ seamSet R) :=
  a.runs.mono fun e => ⟨(e.interior hw).le, e.unit hw⟩

lemma bundle [CellAPI] (hx : x ∈ c.sockets) :
    Bundle P x.side uf @g' (fun _ => p'.time x.cord) (fun _ => p'.ray x.cord)
      (p.bridge (x.bridge c)) :=
  have hw := c.mem_sockets.mp hx
  a.trial.bundle (a.time hw) (a.ray hw) (a.state hw)
    (a.d.valid.socket_bridge hx) (a.runs_end hx) (a.d.marks.socket x hx).toEndsAt

lemma start (hw : w ∈ c.cords) :
    TendsCAt 1 uf (fun _ => p'.point g' w) (p.point g w) (p.time w) := by
  refine a.n.event_near (a.time hw) (a.ray hw) (a.state hw) ?_
  simp only [Icc_self, mem_singleton_iff, forall_eq]
  change rad (p.along g w _).1 < R
  rw [(etch a.d).self hw]
  exact (etch a.d).interior hw

lemma tail [CellAPI] (hx : x ∈ c.sockets)
    (hl : Near x.side.limit t') {m : Hy ℤ} (ht : Near (𝓝 t) (t' + m * P)) :
    Near (𝓝 (pRay g 0 (p.bridge (x.bridge c)) t)) (p'.along g' x.cord t') :=
  have hw := c.mem_sockets.mp hx
  a.n.late_echo (a.trial.rider (a.d.valid.socket_bridge hx) (a.state hw)
    (a.runs_end hx)) (a.bundle hx) (a.time hw) hl ht

lemma bounded (hw : w ∈ c.cords) (ht : Near (𝓝 t) t')
    (hl : Ev (Through g' (shell 0 R) (p'.time w) (p'.ray w) t')) :
    p.followsTo g w t ∧ Near (𝓝 (p.along g w t)) (p'.along g' w t') :=
  (a.n.limit (a.time hw) ht (a.ray hw) (a.state hw) hl).imp_left Through.lives

lemma target_motion (hk : k ∈ c.emitters) (ht : Near (𝓝 t) t') :
    p.followsTo g (outCord k) t ∧
      Near (𝓝 (p.along g (outCord k) t)) (p'.along g' (outCord k) t') :=
  a.bounded (out_cord hk) ht (a.runs.mono fun e => (e.lands (lands_out hk) _).1)

variable [Sheet.LabelAPI] [Sheet.RayAPI] [Sheet.GentleLowAPI]

lemma target (hk : k ∈ c.emitters) :
    Ev (h'.Approaches g' (p'.gateTime k) (p'.ray (outCord k)) ∧
      h'.label g' (p'.gateTime k) (p'.ray (outCord k)) ≠ src' (p'.gateTime k) ∧
      h'.label g' (p'.gateTime k) (p'.ray (outCord k)) ≠ sink' (p'.gateTime k)) := by
  have hw := out_cord hk
  have ht := a.time hw
  obtain ⟨ha, h₁, h₂⟩ := a.d.target k hk
  obtain ⟨ha', hl⟩ := a.n.approach ht (a.ray hw) (a.state hw) ha
  exact ha'.and ((hl.ev_ne (a.compass.near_src ht) h₁).and
    (hl.ev_ne (a.compass.near_sink ht) h₂))

lemma red (hk : k ∈ c.emitters) (hl : Near atBot t')
    {m : Hy ℤ} (ht : Near (𝓝 t) (t' + m * P)) :
    Near (𝓝 (h.phase t (src t))) (p'.along g' (outCord k) t') ∧
      ∀ ε : ℝ, 0 < ε →
        Ev (|h'.gap (tx (t' + m * P) (p'.along g' (outCord k) t').1)| <
          ε * dist (angle (p'.along g' (outCord k) t').1) (src' (t' + m * P))) := by
  have hw := out_cord hk
  obtain ⟨ha, h₁, h₂⟩ := a.d.target k hk
  exact a.compass.late_red (a.time hw) (a.ray hw) (a.state hw) ha h₁ h₂ hl ht

end Ink

/-! ## Crossings persist -/

lemma simple_zero {f : ℝ → ℝ} {f' : Hy (ℝ → ℝ)}
    (hf : TendsCAt 1 uf @f' f t) (hz : f t = 0) (hd : 0 < deriv f t) :
    ∃ t' : Hy ℝ, Ev (f' t' = 0) ∧ Near (𝓝 t) t' := by
  have hs : Function.Surjective (fderiv ℝ f t) := by
    intro y
    refine ⟨(y / deriv f t) • 1, ?_⟩
    rw [map_smul]
    exact div_mul_cancel₀ y hd.ne'
  refine pick_near (fun x => x) (fun x => f' x = 0) ?_
  intro U hU
  have h : ∀ᶠ z in uf ×ˢ 𝓝 (f t), ∃ x, @f' z.1 x = z.2 ∧ x ∈ U := by
    rw [← hf.map_eq_of_surjective le_rfl hs, eventually_map]
    exact (tendsto_snd.eventually (eventually_mem_set.mpr hU)).mono fun z h => ⟨_, rfl, h⟩
  rw [hz] at h
  exact (Near.const 0).index_pair.ev h

lemma behind (ha : h.Setting g P 0 R) (hi : p.InputPath g h src R i)
    (ht : t ≤ p.crossTime g h i) :
    rad (p.along g (inCord i) t).1 < R := by
  rcases ht.lt_or_eq with hlt | rfl
  · exact gap_position ha (hi.gap_before hlt).le
  · exact gap_position ha hi.crossing.gap.le

namespace Ink
variable (a : Ink c P R g h src sink p g' h' src' sink' p')
include a
variable [DiskPastAPI] [EndAPI] [DAGAPI]

lemma through (hi : i ∈ c.terms) (ht : Near (𝓝 t) t') (htc : t ≤ p.crossTime g h i) :
    Ev (Through g' (shell 0 R) (p'.time (inCord i)) (p'.ray (inCord i)) t') ∧
    Near (𝓝 (p.along g (inCord i) t)) (p'.along g' (inCord i) t') :=
  have hw := in_cord hi
  a.n.stay (a.time hw) ht (a.ray hw) (a.state hw)
    fun _ hv => behind a.n.env (a.d.behavior hi) (hv.2.trans htc)

lemma gap_curve (hi : i ∈ c.terms) :
    TendsCAt 1 uf (fun _ t => h'.gap (p'.point g' (inCord i) t))
      (fun t => h.gap (p.point g (inCord i) t)) (p.crossTime g h i) := by
  have c := a.d.behavior hi
  have hw := in_cord hi
  refine (a.n.event_near (a.time hw) (a.ray hw) (a.state hw)
    (fun _ hv => behind a.n.env c hv.2)).andThen (a.n.gap_c ?_)
  unfold event
  rw [sp_tx]
  exact gap_ne a.n.valid c.crossing.gap.ge

lemma crosses (hi : i ∈ c.terms) :
    Near (𝓝 (p.crossTime g h i)) (p'.crossTime g' h' i) ∧
    Ev (p'.OnSheet g' h' (inCord i) (p'.crossTime g' h' i)) := by
  have c := a.d.behavior hi
  obtain ⟨t, hz, ht⟩ := simple_zero (a.gap_curve hi) c.crossing.gap c.transverse
  have on : Ev (p'.OnSheet g' h' (inCord i) t) := by
    filter_upwards [hz, (a.through hi ht le_rfl).1] with _ hz hl using ⟨hl.lives, hz⟩
  have he := (a.runs.and on).mono fun h => (h.1.crossing_eq hi h.2).symm
  refine ⟨ht.congr he, ?_⟩
  filter_upwards [he, on] with _ he on using he ▸ on

lemma crossing (hi : i ∈ c.terms) :
    Near (𝓝 (p.along g (inCord i) (p.crossTime g h i)))
      (p'.along g' (inCord i) (p'.crossTime g' h' i)) :=
  (a.through hi (a.crosses hi).1 le_rfl).2

lemma path [Sheet.RayAPI] (hi : i ∈ c.terms) :
    Ev (p'.InputPath g' h' src' R i) := by
  have hn := (a.crossing hi).fst
  have hr := (a.compass.near_red (a.crosses hi).1).fst
  have c := a.d.behavior hi
  by_cases he : i.gate.Emits
  · filter_upwards [a.runs, (a.crosses hi).2, hn.ev_ne hr (c.avoids he c.crossing.lives)]
      with _ e on ne using e.input hi on fun _ => ne
  · filter_upwards [a.runs, (a.crosses hi).2] with _ e on using
      e.input hi on fun h => (he h).elim

end Ink

/-! ## Distinctness -/

lemma late_cases {α : Type*} [LinearOrder α] [TopologicalSpace α] [CompactIccSpace α]
    (y : Hy α) : Near atTop y ∨ Near atBot y ∨ ∃ x, Near (𝓝 x) y := by
  refine or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun h' => ?_
  obtain ⟨b, hb⟩ := not_forall.mp (mt near_atTop.mpr h)
  have g : Near atBot y ↔ ∀ a, Ev (y ≤ a) := near_atTop (α := αᵒᵈ)
  obtain ⟨a, ha⟩ := not_forall.mp (mt g.mpr h')
  have hy : Ev (y ∈ Icc a b) := by
    filter_upwards [ev_not.mpr ha, ev_not.mpr hb] with _ ha hb
        using ⟨le_of_not_ge ha, le_of_not_ge hb⟩
  obtain ⟨x, -, h⟩ := isCompact_Icc.exists_near hy
  exact ⟨x, h⟩

lemma echo_cases (hp : 0 < P) (m : Hy ℤ) :
    Near atTop (m * P) ∨ Near atBot (m * P) ∨ ∃ i : ℤ, Ev (m = i) := by
  rcases late_cases m with h | h | ⟨i, h⟩
  · exact .inl ((tendsto_seams .stable hp).comp h)
  · exact .inr (.inl ((tendsto_seams .unstable hp).comp h))
  · exact .inr (.inr ⟨i, h.open (s := {i}) (isOpen_discrete _) rfl⟩)

variable {m : Hy ℤ}

lemma short_echo (hp : 0 < P) (ht : Near (𝓝 t) t') (hu : Near (𝓝 u) (t' + m * P)) :
    ∃ i : ℤ, Ev (m = i) ∧ u = t + i * P := by
  have hn : Near (𝓝 (u-t)) (m * P) := by simpa using hu.sub ht
  rcases echo_cases hp m with h | h | ⟨i, h⟩
  · exact (not_tendsto_atTop_of_tendsto_nhds hn h).elim
  · exact (not_tendsto_atBot_of_tendsto_nhds hn h).elim
  · exact ⟨i, h, hu.eq_of_eq (ht.add (.const _)) (h.mono fun h => by rw [h])⟩

lemma cord_past (hw : w ∈ c.cords) :
    (∃ x ∈ c.sockets, x.side = .unstable ∧ x.cord = w) ∨ ∃ k ∈ c.emitters, w = outCord k := by
  rcases w with ((i|k) | l)
  · exact .inl ⟨inSock i, c.mem_sockets.mpr hw, rfl, rfl⟩
  · exact .inr ⟨k, by simpa using hw, rfl⟩
  · exact .inl ⟨.link l .unstable, c.mem_sockets.mpr hw, rfl, rfl⟩

/-- Meeting in phase at the mark of `y`, after echo. -/
structure Hit (P : ℝ) (g : Met) (p : Program) (w y : Cord) (m : ℤ) : Prop where
  lives : p.followsTo g w (p.time y + m * P)
  eq : p.along g w (p.time y + m * P) = p.ray y

lemma undo_echo (P t : ℝ) (m : ℤ) : (t + m * P) + ((-m : ℤ) : ℝ) * P = t := by simp

lemma Hit.symm {m : ℤ} (b : Hit P g p w y m) (e : Etch c P R g h src sink p)
    (hw : w ∈ c.cords) (hy : y ∈ c.cords) :
    Hit P g p y w (-m) := by
  have hl : p.followsTo g y ((p.time y + m * P) + ((-m : ℤ) : ℝ) * P) := by
    rw [undo_echo]
    exact e.lives hy
  have s := same e.dag.per b.lives hl (by rw [undo_echo, e.self hy, b.eq])
  obtain ⟨hl, he⟩ := s _ (e.lives hw)
  exact ⟨hl, he.symm.trans (e.self hw)⟩

lemma Hit.through [DiskPastAPI] [EndAPI] {m : ℤ} (b : Hit P g p w y m)
    (e : Etch c P R g h src sink p) (hw : w ∈ c.cords) (hy : y ∈ c.cords) :
    Through g (shell 0 R) (p.time w) (p.ray w) (p.time y + m * P) := by
  rcases le_total (p.time y + m * P) (p.time w) with h | h
  · exact disk_past e.dag.setup ⟨(e.interior hw).le, e.unit hw⟩ h
  · refine of_last e.dag.setting.setup b.lives ?_ h
    change rad (p.along g w _).1 ≤ R
    rw [b.eq]
    exact (e.interior hy).le

namespace Ink
variable (a : Ink c P R g h src sink p g' h' src' sink' p')
include a
variable [DiskPastAPI] [EndAPI]

lemma distinct_crossing [DAGAPI] (hi : i ∈ c.terms) (hj : j ∈ c.terms)
    (h₁ : Ev (p'.OnSheet g' h' (inCord i) t'))
    (h₂ : Ev (p'.OnSheet g' h' (inCord j) (t' + m * P)))
    (he : Ev ((p'.along g' (inCord i) t').1 = (p'.along g' (inCord j) (t' + m * P)).1)) :
    i = j ∨ (i.gate = j.gate ∧ i.gate.kind = .write) := by
  have ht := (a.runs.and h₁).mono fun h => h.1.crossing_eq hi h.2
  have hu := (a.runs.and h₂).mono fun h => h.1.crossing_eq hj h.2
  obtain ⟨r, -, e⟩ := short_echo a.n.pos ((a.crosses hi).1.congr ht) ((a.crosses hj).1.congr hu)
  refine a.d.distinct_crossing i hi j hj r _ (a.d.behavior hi).crossing
    (e ▸ (a.d.behavior hj).crossing) ?_
  rw [← e]
  refine (a.crossing hi).fst.eq_of_eq (a.crossing hj).fst ?_
  filter_upwards [he, ht, hu] with _ he ht hu
  rw [ht, hu, he]

variable [CellAPI] [Sheet.RayAPI] [Sheet.LabelAPI] [Sheet.GentleLowAPI]

private lemma no_hit (hw : w ∈ c.cords) (hy : y ∈ c.cords)
    (b : Ev (Hit P g' p' w y m)) (hm : Near atBot (m * P)) :
    False := by
  have ht : Near atBot (p'.time y + m * P) := Tendsto.add_atBot (a.time hy) hm
  have hu : Near (𝓝 (p.time y)) ((p'.time y + m * P) + ((-m : ℤ) : ℝ) * P) := by
    simp only [undo_echo]
    exact a.time hy
  have e := etch a.d
  have h := (a.ray hy).congr (b.mono fun b => b.eq.symm)
  rcases cord_past hw with ⟨x, hx, hs, rfl⟩ | ⟨k, hk, rfl⟩
  · have ht' : Near x.side.limit (p'.time y + m * P) := by rw [hs]; exact ht
    exact e.not_bridge hy (e.lives hy) (e.valid.socket_bridge hx)
      ((e.self hy).trans (h.unique (a.tail hx ht' hu)))
  · refine e.defect hy (e.lives hy) ?_
    rw [e.self hy, h.unique (a.red hk ht hu).1, e.sheet.defect_phase]

lemma distinct (hw : w ∈ c.cords) (hy : y ∈ c.cords)
    (b : Ev (Hit P g' p' w y m)) : w = y := by
  rcases echo_cases a.n.pos m with h | h | ⟨i, h⟩
  · have r := (b.and a.runs).mono fun b => b.1.symm b.2 hw hy
    exfalso
    apply a.no_hit hy hw r
    simp only [Int.cast_neg, neg_mul]
    exact tendsto_neg_atTop_atBot.comp h
  · exact (a.no_hit hw hy b h).elim
  · have ht : Near (𝓝 (p.time y + i * P)) (p'.time y + m * P) :=
      (a.time hy).add ((Near.const _).congr (h.mono fun h => by rw [h]))
    obtain ⟨hl, hn⟩ := a.bounded hw ht ((b.and a.runs).mono fun b => b.1.through b.2 hw hy)
    exact a.d.distinct w hw y hy i hl (hn.eq_of_eq (a.ray hy) (b.mono fun b => b.eq))

end Ink

/-! ## Gate isolation -/

lemma no_route (i : Terminal) (k : Gate) : ¬ c.Reaches (c.tip i) k.start :=
  fun h => by cases h.of_tip

lemma curve_angle {X : ℝ → V 3} {X' : Hy (ℝ → V 3)}
    (h : TendsCAt 1 uf (fun _ v => tx v (X' v)) (fun v => tx v (X v)) t)
    (hne : X t ≠ 0) :
    TendsCAt 1 uf (fun _ v => angle (X' v)) (fun v => angle (X v)) t := by
  have hp : TendsCAt 1 uf @X' X t := by
    simpa only [id_eq, sp_tx] using h.andThen contDiffAt_id.sp.tendsCAt
  exact hp.andThen (contDiffAt_angle hne).tendsCAt

lemma Etch.pole_direction (e : Etch c P R g h src sink p) (t : ℝ) :
    angle (pRay g 0 p.source t).1 = src t := by
  rw [(e.red t).2, e.sheet.angle_phase, angle_eq]
  exact (Graf.source e.poles).rad t

lemma Etch.write_angle (e : Etch c P R g h src sink p)
    (hi : i ∈ c.terms) (he : i.gate.kind = .write) :
    angle (p.along g (inCord i) (p.gateTime i.gate)).1 = src (p.gateTime i.gate) := by
  have hs : p.along g (inCord i) (p.gateTime i.gate) = _ := e.self (in_cord hi)
  rw [hs, e.marks.write i hi he, e.pole_direction]

lemma tangent {e : Dir} (hl : Lives g t e t) :
    deriv (event g t e) t = tang (g (tx t e.1)) e.2 := by
  unfold event
  rw [hl.base_deriv.deriv, ray_self]

lemma tangent_inj {e f : Dir} (he : Lives g t e t) (hf : Lives g t f t)
    (hu : rad e.2 = 1) (hv : rad f.2 = 1) (hx : e.1 = f.1)
    (hd : deriv (event g t e) t = deriv (event g t f) t) : e = f := by
  rw [tangent he, tangent hf, hx] at hd
  have h := congrArg sp hd
  rw [sp_tang, sp_tang,
    vel_eq_iff hf.start.1.sliced he.start.2 hf.start.2, dir_eq hu, dir_eq hv] at h
  exact Prod.ext hx h

lemma coincide_start (e : Etch c P R g h src sink p) (hi : i ∈ c.terms) (he : i.gate.Emits) :
    p.point g (inCord i) (p.gateTime i.gate) = p.point g (outCord i.gate) (p.gateTime i.gate) := by
  change event g (p.gateTime i.gate) _ (p.gateTime i.gate) =
    event g (p.gateTime i.gate) _ (p.gateTime i.gate)
  rw [event, event, ray_self, ray_self, e.coincides hi he]

lemma gate_tangent (d : MarkedGeo c P R g h src sink p)
    (hi : i ∈ c.terms) (he : i.gate.Emits) :
    deriv (p.point g (inCord i)) (p.gateTime i.gate) ≠
      deriv (p.point g (outCord i.gate)) (p.gateTime i.gate) := by
  have hw := in_cord hi
  have hy := out_cord (emitter hi he)
  have e := etch d
  intro hd
  have eq := tangent_inj (e.lives hw) (e.lives (w := outCord i.gate) hy)
    (e.unit hw) (e.unit hy) (e.coincides hi he) hd
  have h := d.distinct _ hw _ hy 0
  rw [Int.cast_zero, zero_mul, add_zero] at h
  cases h (e.lives hw) ((e.self hw).trans eq)

namespace Ink
variable (a : Ink c P R g h src sink p g' h' src' sink' p')
include a
variable [DiskPastAPI]

lemma source_curve (t : ℝ) : TendsCAt 1 uf @src' src t := by
  have e := etch a.d
  have hs : Near (𝓝 p.source) p'.source := a.marks.source
  have ht : rad p.source.1 < R := e.source.symm ▸ phase_inside a.n.base _ _
  have hu : Ev (p'.source ∈ seamSet R) :=
    ev_state hs ht (a.runs.mono fun e => e.marks.red_unit)
  have hi (v : ℝ) (_ : v ∈ Icc 0 t) : rad (pRay g 0 p.source v).1 < R := by
    rw [(e.red v).2]
    exact phase_inside a.n.base ..
  have hne : (pRay g 0 p.source t).1 ≠ 0 := by rw [(e.red t).2]; exact e.sheet.phase_ne _ _
  have h₀ := curve_angle (X := fun v => (pRay g 0 p.source v).1)
    (X' := fun v => (pRay g' 0 p'.source v).1) (a.n.event_near (.const 0) hs hu hi) hne
  exact h₀.congr ((tendsto_fst.eventually a.runs).mono fun _ e => e.pole_direction _)
    (.of_forall e.pole_direction)

variable [EndAPI]

lemma write_bound [DAGAPI] (hi : i ∈ c.terms) (he : i.gate.kind = .write)
    (ht : Near (𝓝 (p.gateTime i.gate)) t')
    (h : ∀ ε : ℝ, 0 < ε →
      Ev (|h'.gap (p'.point g' (inCord i) t')| <
        ε * dist (angle (p'.along g' (inCord i) t').1) (src' t'))) :
    False := by
  have hi' := a.d.behavior hi
  have hn := gap_ne a.n.valid ((etch a.d).write hi he).gap.ge
  have ha := curve_angle
    (t := p.gateTime i.gate)
    (X := fun v => (p.along g (inCord i) v).1)
    (X' := fun v => (p'.along g' (inCord i) v).1)
    (a.start (in_cord hi)) hn
  have hb := a.gap_curve hi
  have hc := hi'.transverse
  rw [hi'.write he] at hb hc
  refine compare_secant (ha.sub (a.source_curve _)) hb hc (a.gate hi) ht ?_ ?_
  · exact a.runs.mono fun e => ⟨sub_eq_zero.mpr (e.write_angle hi he), (e.write hi he).gap⟩
  · simpa only [dist_eq_norm_sub] using h

variable (hi : i ∈ c.terms) (hk : k ∈ c.emitters)
  (he : Ev ((p'.along g' (inCord i) t').1 =
    (p'.along g' (outCord k) (t' + m * P)).1))
include hi hk he

/-- Input in its past tail. Its bridge shadow would constrain even a
general target with that bridge destination by isolation. -/
private lemma no_tail [CellAPI] (hl : Near atBot t') : False := by
  obtain ⟨v, r, hv⟩ := recenter a.n.pos (t' + m * P)
  have hv' : Near (𝓝 v) (t' + ((m+r : ℤ) : ℝ) * P) := by
    simpa only [Int.cast_add, add_mul, add_assoc] using hv
  have hi₀ := a.tail (in_socket hi) hl hv'
  have hx := a.d.valid.tip_mem hi
  have hy := a.d.valid.start_mem hk
  have hb := a.d.dag.closedRay hx
  have hs : Ev (p'.along g' (outCord k) (t' + m * P) ∈ seamSet R) :=
    a.runs.mono fun e => state_finish (e.lands (lands_out hk) _).1
  obtain ⟨f, hf, hn⟩ := (compact_state R).exists_near hs
  have eq : (pRay g 0 (p.bridge (c.tip i)) v).1 = f.1 := hi₀.fst.eq_of_eq hn.fst he
  have hne : h.defect v f ≠ 0 :=
    fun h => (a.d.dag.inside _ hx v).ne (by rw [eq]; exact gap_of_defect h)
  have he' : Ev (EndsAt g' .stable (p'.bridge k.start) (t' + m * P + r * P)
      (p'.along g' (outCord k) (t' + m * P))) := by
    filter_upwards [a.runs, a.runs_end (out_socket hk)] with _ e h
    exact (h.along (e.lands (lands_out hk) _).1.lives).echo (e.dag.closedRay hy) r
  obtain ⟨z, hz, reach, hz'⟩ := (a.trial.future hv hn hs hy he').resolve_left hne
  exact no_route i k ((a.d.isolated v _ _ (hb.complete v).rad_pRay hf.2 _ hx _ hz
    (hb.end_self ..) hz' (.inl ⟨_, hx, hb.end_self ..⟩) eq).trans reach)

private lemma on_gate (ht : Near (𝓝 t) t')
    (hl : p.followsTo g (inCord i) t)
    (hn : Near (𝓝 (p.along g (inCord i) t)) (p'.along g' (inCord i) t'))
    (hu : Near (𝓝 u) (t' + m * P)) :
    Ev (i.gate = k ∧ t' = p'.gateTime k ∧ m = 0) := by
  obtain ⟨r, hr, rfl⟩ := short_echo a.n.pos ht hu
  obtain ⟨hl', hn'⟩ := a.target_motion hk hu
  obtain ⟨rfl, rfl, rfl⟩ := a.d.isolated_gate i hi k hk r t hl hl' (hn.fst.eq_of_eq hn'.fst he)
  refine (ev_const.mpr rfl).and (Ev.and ?_ hr)
  have hd := (c.mem_emitters.mp hk).2
  refine match_secant (t := p.gateTime i.gate) (a.start (in_cord hi)) (a.start (out_cord hk))
    (gate_tangent a.d hi hd) (a.gate hi) ht (a.runs.mono fun e => coincide_start e hi hd) ?_
  filter_upwards [he, hr] with _ he hr
  rw [hr, Int.cast_zero, zero_mul, add_zero] at he
  exact congrArg (tx t') he

variable [DAGAPI] [Sheet.RayAPI]

/-- A target approaching its red end. A meeting would be accumulating
at a write. But along the input the gap dominates angular separation from
the source; this is impossible by the angular estimate on the target. -/
private lemma no_write [Sheet.LabelAPI] [Sheet.GentleLowAPI]
    (ht : Near (𝓝 t) (t' + m * P + ((-m : ℤ) : ℝ) * P))
    (hl : p.followsTo g (inCord i) t)
    (hn : Near (𝓝 (p.along g (inCord i) t)) (p'.along g' (inCord i) t'))
    (hu : Near atBot (t' + m * P)) :
    False := by
  obtain ⟨hr, hs⟩ := a.red hk hu ht
  simp only [undo_echo] at ht hs
  have c := a.d.behavior hi
  have eq := hn.fst.eq_of_eq hr.fst he
  have hw : i.gate.kind = .write := by_contra fun hd => c.avoids hd hl eq
  have on : p.OnSheet g h (inCord i) t :=
    ⟨hl, by rw [eq]; exact a.n.valid.gap_pt ..⟩
  obtain rfl := (c.onSheet.mp on).trans (c.write hw)
  refine a.write_bound hi hw ht fun ε hε => ?_
  filter_upwards [he, hs ε hε] with _ he hs
  rwa [← he] at hs

lemma isolated_gate [CellAPI] [Sheet.LabelAPI] [Sheet.GentleLowAPI]
    (hl : Ev (p'.followsTo g' (inCord i) t')) :
    Ev (i.gate = k ∧ t' = p'.gateTime k ∧ m = 0) := by
  -- Has to be at most crossing, and cannot be far in past.
  have hc : Ev (t' ≤ p'.crossTime g' h' i) := by
    filter_upwards [a.path hi, a.runs, he, hl] with _ hi e he hl
    refine le_of_not_gt fun h => ?_
    have hp := hi.gap_after hl h
    rw [he, ← echo_gap e.dag.setting.periodic m] at hp
    exact hp.asymm (e.lands (lands_out hk) _).2
  obtain ⟨t, ht⟩ : ∃ t, Near (𝓝 t) t' := by
    rcases late_cases t' with h | h | h
    · exact (not_tendsto_atTop_of_tendsto_nhds (a.crosses hi).1
        (tendsto_atTop_mono' uf hc h)).elim
    · exact (a.no_tail hi hk he h).elim
    · exact h
  have htc := ht.le (a.crosses hi).1 hc
  have hl := ((a.d.behavior hi).through htc).lives
  have hn := (a.through hi ht htc).2
  have ht' : Near (𝓝 t) (t' + m * P + ((-m : ℤ) : ℝ) * P) := by
    simp only [undo_echo]
    exact ht
  rcases late_cases (t' + m * P) with hu | hu | ⟨u, hu⟩
  · -- Target in future tail: its bridge can't meet the input.
    have hx := a.d.valid.tip_mem hi
    have hy := a.d.valid.start_mem hk
    have hb := a.d.dag.closedRay hy
    have hp := (a.d.marks.socket _ (in_socket hi)).toEndsAt.along hl
    have eq := hn.fst.eq_of_eq (a.tail (out_socket hk) hu ht').fst he
    exfalso
    exact no_route i k (a.d.isolated t _ _ hl.rad_pRay (hb.complete t).rad_pRay
      _ hx _ hy hp (hb.end_self ..) (.inr ⟨_, hy, hb.end_self ..⟩) eq)
  · exact (a.no_write hi hk he ht' hl hn hu).elim
  · exact a.on_gate hi hk he ht hl hn hu

end Ink

/-! ## Continuing the marks -/

private lemma app {P Q : Hy Prop} (hf : Ev (P → Q)) (h : Ev P) : Ev Q := h.mp hf

variable [DiskPastAPI] [EndAPI] [CellAPI] [Sheet.RayAPI] [Sheet.LabelAPI] [Sheet.GentleLowAPI]

lemma ink [Sheet.BasinAPI] (d : MarkedGeo c P R g h src sink p)
    (b : Boxed c P g p.bridge) (n : Neighbor P R g h g' h')
    (hp : MovesPoles P src sink uf @g' @h' @src' @sink')
    (hm : MovesMarks c P p uf @g' @p')
    (test : ∀ x ∈ c.nodes, LocalBridge P R g (p.bridge x) g' (p'.bridge x)) :
    Ink c P R g h src sink p g' h' src' sink' p' := by
  have tr : Trial c P R g h p.bridge g' h' p'.bridge :=
    ⟨d.dag, b, n, hm.bridges, test⟩
  refine ⟨d, tr, hp, hm, ?_⟩
  have hn : Near (𝓝 (h.phase 0 (src 0))) p'.source := d.source ▸ hm.source
  have hr := Compass.align ⟨n, d.poles, hp⟩ hn
    (hm.marks.mono fun _ m => ⟨m.red_unit, m.red_lives, m.red_fixed⟩)
  filter_upwards [tr.persist, hp.poles, hr, hm.marks] with _ s p r m using ⟨d.valid, s, p, r, m⟩

theorem Ink.moves [DAGAPI] (a : Ink c P R g h src sink p g' h' src' sink' p') :
    GeoContinues c P R g h p uf @g' @h' @src' @sink' @p' := by
  refine ⟨?_, fun _ hi => (a.crosses hi).1, fun _ hi => a.crossing hi, fun _ hx => a.bundle hx⟩
  have start := (a.runs.and (a.trial.isolation a.d.isolated)).mono fun ⟨e, h⟩ =>
    MarkedGeo.mk e.valid e.dag h e.poles e.source e.marks
  refine app (app (app (app (app start ?_) ?_) ?_) ?_) ?_
  · exact ev_fin.mpr fun _ hk => a.target hk
  · exact ev_fin.mpr fun _ hi => (a.path hi).mono fun h =>
      ⟨_, h.crossing, fun he => h.avoids he h.crossing.lives⟩
  · exact ev_fin.mpr fun _ hi => ev_fin.mpr fun _ hj =>
      ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hl => ev_imp.mpr fun hl' => ev_imp.mpr fun he =>
      ev_const.mpr (a.distinct_crossing hi hj hl hl' he)
  · exact ev_fin.mpr fun _ hw => ev_fin.mpr fun _ hy => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hl => ev_imp.mpr fun he =>
      ev_const.mpr (a.distinct hw hy ((hl.and he).mono fun h => ⟨h.1, h.2⟩))
  · exact ev_fin.mpr fun _ hi => ev_fin.mpr fun _ hk =>
      ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hl => ev_imp.mpr fun _ => ev_imp.mpr fun he =>
      a.isolated_gate hi hk he hl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Graf
