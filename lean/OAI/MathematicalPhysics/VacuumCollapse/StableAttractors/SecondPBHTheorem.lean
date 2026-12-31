module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelRank
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Produce -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Reverse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Rigidity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Prepare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationSpectral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelSystem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelTile -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Finite -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI

-- internal

/-!
# Minimal dark spaces and PBH

V J.

At fixed rates we lexicographically minimize the dimensions of

1. the unstable space,
2. the in-dark space (invisible to forward listeners),
3. the out-dark space (invisible to backward listeners).

Fix the radius of the lobby in this procedure. Allow all periods,
so that a minimizer persists under tiling (suitably selected tile
numbers) and we can work at arbitrarily long periods.

We use no paths, only cubes. At a minimizer the dark spaces persist
at the corners, with continuation of dark vectors with bounds
through mixed differences, by rank and the kernel tests. Thus,
after production of the probe cubes, we meet the richness hypothesis
for rigidity.

Use also the marker variation: again obtaining a minimizer, at which
the marker settles the last homothety freedom and gives forward PBH.
Then we also get rigidity on the adjoint side; we finally invoke the
J6 flux argument.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

-- begin internal

section
namespace PBH

open scoped Accelerate FastAdditive
open Filter

open Beat Station
open Cyl (Rates rad)
open Module (finrank)

variable {c : Source.Config}

abbrev d₀ (s : Station c) := finrank ℝ s.U
abbrev d₁ (R : ℝ) (s : Station c) := finrank ℝ (s.inDark R)
abbrev d₂ (R : ℝ) (s : Station c) := finrank ℝ (s.outDark R)

structure Board (c : Source.Config) where
  b : Rates
  R : ℝ
  total : ℕ
  front : ℕ
  back : ℕ
  min₀ (s : Station c) : Eligible b R s → total ≤ d₀ s
  min₁ (s : Station c) : Eligible b R s → d₀ s = total → front ≤ d₁ R s
  min₂ (s : Station c) : Eligible b R s → d₀ s = total → d₁ R s = front → back ≤ d₂ R s

/-- A minimizer per the file doc. The scoreboard `B` holds fixed rates,
fixed lobby radius and lower bounds; a champion attains the bounds. -/
structure Champion (B : Board c) (s : Station c) : Prop extends Eligible B.b B.R s where
  total : d₀ s = B.total
  front : d₁ B.R s = B.front
  back : d₂ B.R s = B.back

lemma minimize {α : Type} {P : α → Prop} (h : ∃ x, P x) (d : α → ℕ) :
    ∃ n, (∀ x, P x → n ≤ d x) ∧ ∃ x, P x ∧ d x = n := by
  classical
  have h' : ∃ n, ∃ x, P x ∧ d x = n := h.elim fun x hx => ⟨_, x, hx, rfl⟩
  exact ⟨Nat.find h', fun x hx => Nat.find_min' h' ⟨x, hx, rfl⟩, Nat.find_spec h'⟩

lemma select {b : Rates} {R : ℝ} (h : ∃ s : Station c, Eligible b R s) :
    ∃ B : Board c, B.b = b ∧ B.R = R ∧ ∃ s, Champion B s := by
  obtain ⟨n, u, k⟩ := minimize h d₀
  obtain ⟨f, v, l⟩ := minimize k (d₁ R)
  obtain ⟨g, w, s, ⟨⟨hs, hs₀⟩, hs₁⟩, hs₂⟩ := minimize l (d₂ R)
  exact ⟨⟨b, R, n, f, g, u, fun _ x y => v _ ⟨x, y⟩, fun _ x y z => w _ ⟨⟨x, y⟩, z⟩⟩,
    rfl, rfl, s, hs, hs₀, hs₁, hs₂⟩

variable {B : Board c} {s : Station c}

/-! ## Upper semi-continuity and persistence

Transport a constraint cutting out the limiting dark space D to build a
cube of maps M with M(W) ⊆ D and center 1, where W is the varying
dark space. In detail, take P projection onto D. Lift the constraint
`1-P`, giving an operator S with S(W) = 0. Use M = P + S. Lift
using Stringing (Kernel/Concert), so M has moderate differences.

Then all vertices of M are infinitesimally close to the center,
hence invertible. If dark ranks at the corners are also lower
bounded by dim D then we get equality, and any vector x in D
has a continuation `M⁻¹ x` with moderate differences.
-/

namespace Persistence

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
variable {D : Submodule ℝ V} {K : Scale} {δ : ℋ ℝ}
  {q : ℋ (Cube (Station c))} {W : ℋ (Cube (Submodule ℝ V))} {n : Station c → ℕ}

lemma preimage {A : V →L[ℝ] V} (hu : IsUnit A) {E : Submodule ℝ V}
    (ha : ∀ x ∈ E, A x ∈ D)
    (hr : finrank ℝ D ≤ finrank ℝ E) :
    finrank ℝ E = finrank ℝ D ∧ ∀ x ∈ D, Ring.inverse A x ∈ E := by
  let e := (ContinuousLinearEquiv.ofUnit hu.unit).toLinearEquiv
  have r := e.finrank_map_eq E
  have he : E.map e.toLinearMap = D :=
    Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.mpr (fun x => ha x))
      (hr.trans r.ge)
  rw [← he]
  refine ⟨r.symm, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change (Ring.inverse A * A) x ∈ E
  rwa [Ring.inverse_mul_cancel A hu]

lemma propagate (hs : IsStep K δ) (h : Stringing K δ q D n W)
    (hr : Ev (∀ i j, finrank ℝ D ≤ n (q i j))) :
    Ev (∀ i j, n (q i j) = finrank ℝ D) ∧
    ∀ x ∈ D, ∃ b : ℋ (Cube V), CubeModt K δ b ∧
      Ev (b.center = x ∧ ∀ i j, b i j ∈ W i j) := by
  obtain ⟨D', hd⟩ := D.exists_isCompl
  let P := (D.projection D' hd).toContinuousLinearMap
  have hp : D ≤ (1-P).ker := by
    intro x hx
    change x - P x = 0
    exact sub_eq_zero.mpr (Submodule.projection_apply_left hd ⟨x, hx⟩).symm
  obtain ⟨S, hS, e⟩ := h.lift _ hp
  let M : ℋ (Cube (V →L[ℝ] V)) := fun i j => P + S i j
  have mo : CubeModt K δ M := (CubeModt.const P).add hS
  have em : Ev (M.center = 1) := by
    evt [e]
    change P + S.center = 1
    rw [e.1, add_sub_cancel]
  have cv : Cv M.center 1 := tendsto_const_nhds.congr' (em.mono fun eq => eq.symm)
  have u : Ev (∀ i j, IsUnit (M i j)) := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (mo.cv hs cv i j) (Units.isOpen.mem_nhds isUnit_one)
  have carry : Ev (∀ i j, n (q i j) = finrank ℝ D ∧
      ∀ x ∈ D, Ring.inverse (M i j) x ∈ W i j) := by
    evt [u, e, h.rank, hr] with u e ht hr
    intro i j
    rw [← ht]
    refine preimage (u i j) ?_ (by rw [ht]; exact hr i j)
    intro x hx
    have sx : S i j x = 0 := e.2 i j hx
    change P x + S i j x ∈ D
    rw [sx, add_zero]
    exact (D.projectionOnto D' hd x).2
  refine ⟨carry.mono (fun h i j => (h i j).1), fun x hx => ?_⟩
  have mi := mo.post hs cv (contDiffAt_ringInverse ℝ 1)
  refine ⟨_, mi.apply (CubeModt.const x) hs, ?_⟩
  evt [em, carry]
  refine ⟨?_, fun i j => (carry i j).2 x hx⟩
  change Ring.inverse M.center x = x
  rw [em, Ring.inverse_one]; rfl

end Persistence

/-! ## Applying the persistence argument

Package the conclusion on dark vector continuation in terms of
the `Signal` and related conditions needed by rigidity. Goal =
data to be continued (either forward or backward), `Sky` = where
we may listen. Note the forward rank condition in the backward
case: we want the vacuum equation to hold across the cube.
-/

open Wedge

inductive Goal (B : Board c) (s : Station c) : Mode → Dark → Prop where
  | front (x : s.U) : x ∈ s.inDark B.R → Goal B s .forward (s.forward x)
  | back (x : s.U →L[ℝ] ℝ) : B.front = 0 → x ∈ s.outDark B.R → Goal B s .adjoint (s.backward x)

def Sky (B : Board c) (s : Station c) (m : Mode) (D : Drum) (z : Z) :=
  (m = .forward → ForwardSky s B.R z) ∧
  (m = .adjoint → s.BackSky D z)

structure Reading (B : Board c) (s : Station c) (m : Mode) (u : Dark) (K : Scale)
    (δ : ℋ ℝ) (q : ℋ (Cube (Station c))) (v : ℋ (Cube Dark)) (z : Z) : Prop where
  signal : Signal u K δ v z
  linear : rad z.1 < B.R → AllLinear v z
  exterior : m = .adjoint → 0 < hgap s z.1 → AllLinear v z
  tail : m = .forward → s.Fades K δ q z → TailOK s K δ v z

namespace Champion

variable [c.Ready] (h : Champion B s)
include h

lemma finite : FiniteDimensional ℝ s.U := (h.good.system h.lobby).finite

lemma forward_ok : s.inDark B.R = ⊥ ↔ B.front = 0 := by
  let := h.finite
  rw [← h.front, d₁]
  exact Submodule.finrank_eq_zero.symm

/-- Persistence across any cube (`Performance`) based at a minimizer.
Extends `Concert.music` by propagation and continuation for both dark spaces. -/
lemma music {D : Drum} {K : Scale} {δ : ℋ ℝ} {q : ℋ (Cube (Station c))}
    (hp : Performance B.b B.R s D K δ q) :
    Ev (∀ i j, Champion B (q i j)) ∧
    ∀ m u, Goal B s m u → ∃ v, Tuned q v ∧
      ∀ z, Sky B s m D z → Reading B s m u K δ q v z := by
  let := h.finite
  obtain ⟨rd, ⟨_, sf, lf⟩, _, sg, lg⟩ := hp.concert.music
    (hp.eligible.mono fun e i j => h.total.le.trans (B.min₀ _ (e i j)))
  obtain ⟨rf, pf⟩ := Persistence.propagate hp.concert.step sf (by
    evt [hp.eligible, rd] with e rd
    exact fun i j => h.front.le.trans (B.min₁ _ (e i j) ((rd i j).trans h.total)))
  obtain ⟨rg, pg⟩ := Persistence.propagate hp.concert.step sg (by
    evt [hp.eligible, rd, rf] with e rd rf
    exact fun i j => h.back.le.trans (B.min₂ _ (e i j)
      ((rd i j).trans h.total) ((rf i j).trans h.front)))
  have cq : Ev (∀ i j, Champion B (q i j)) := by
    evt [hp.eligible, rd, rf, rg] with e rd rf rg
    exact fun i j => ⟨e i j, (rd i j).trans h.total, (rf i j).trans h.front, (rg i j).trans h.back⟩
  refine ⟨cq, ?_⟩
  -- Read the signal for a continued dark vector.
  rintro _ _ (⟨x, hx⟩ | ⟨x, ok, hx⟩)
  · obtain ⟨b, d, e⟩ := pf x hx
    obtain ⟨v, t, r⟩ := lf x b d e
    refine ⟨v, t, fun z hz => ?_⟩
    obtain ⟨a, b, c⟩ := r z (hz.1 rfl)
    exact ⟨a, b, by simp, fun _ => c⟩
  · obtain ⟨b, d, e⟩ := pg x hx
    obtain ⟨v, t, r⟩ := lg (cq.mono fun c i j => (c i j).forward_ok.mpr ok) x b d e
    refine ⟨v, t, fun z hz => ?_⟩
    obtain ⟨a, b⟩ := r z (hz.2 rfl)
    exact ⟨a, fun h => b (.inl h), fun _ h => b (.inr h), by simp⟩

lemma marked : ∃ s', Champion B s' ∧ s'.NoHomothety := by
  obtain ⟨_, _, _, _, hp, hm⟩ := marker h.toEligible
  apply Ev.const_iff.mp
  evt [(h.music hp).1, hm] with r m
  obtain ⟨i, j, e⟩ := m
  exact ⟨_, r i j, e⟩

end Champion

/-! ## Tiling -/

lemma iso_rank {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃L[ℝ] W) {A : Submodule ℝ V} {B : Submodule ℝ W}
    (h : ∀ x, e x ∈ B ↔ x ∈ A) :
    finrank ℝ B = finrank ℝ A := by
  refine (e.symm.toLinearEquiv.ofSubmodules B A ?_).finrank_eq
  rw [Submodule.map_equiv_eq_comap_symm]
  exact Submodule.ext h

-- Generic to keep the arrowCongr/comp defeq cheap.

lemma dual_rank {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃L[ℝ] W) {A : Submodule ℝ (V →L[ℝ] ℝ)} {B : Submodule ℝ (W →L[ℝ] ℝ)}
    (h : ∀ x : V →L[ℝ] ℝ, x.comp e.symm.toContinuousLinearMap ∈ B ↔ x ∈ A) :
    finrank ℝ B = finrank ℝ A := by
  apply iso_rank (e.arrowCongr (.refl ℝ ℝ))
  intro x
  exact h x

namespace Champion

variable [c.Ready] (h : Champion B s) {m : Mode} {u : Dark}
include h

/-- The tile (assuming control persists) is a minimizer as well;
dark data carries over. -/
lemma tiles {n : ℕ} (hn : 0 < n) (hc : (s.tile n).Controlled)
    (g : Goal B s m u) : Champion B (s.tile n) ∧ Goal B (s.tile n) m u := by
  obtain ⟨e, t⟩ := h.good.tiles h.lobby hn
  constructor
  · exact ⟨⟨h.rates, h.good.tile hn, h.good.tile_enhanced hn h.enhanced, hc, h.lobby.tile h.good hn⟩,
      e.toLinearEquiv.finrank_eq.symm.trans h.total, (iso_rank e t.inDark).trans h.front,
      (dual_rank e t.outDark).trans h.back⟩
  cases g with
  | front x hx =>
    rw [← t.forwardEq]
    exact .front _ ((t.inDark x).mpr hx)
  | back x ok hx =>
    rw [← t.backward]
    exact .back _ ok ((t.outDark x).mpr hx)

/-- Verify the richness hypothesis of beat rigidity by producing
the probe cubes on a sufficiently long repetition (`perform`),
then using continuation to ensure audibility. -/
theorem rich (g : Goal B s m u) : Rich s B.R m u := by
  intro r hr t ht
  have prep := trip_prepares h.good h.lobby hr
  obtain ⟨n, hc, hn, hp⟩ := ((h.good.tile_controlled h.controlled).and_eventually
    ((eventually_gt_atTop (0 : ℕ)).and prep)).exists
  obtain ⟨htile, g'⟩ := h.tiles hn hc g
  obtain ⟨a, ha, hv⟩ := perform htile.toEligible hp (t := t) ht
  refine ⟨a.F, ha.far, a.phase, ha.matched, fun ε hε => ?_⟩
  obtain ⟨K, δ, q, p, fade, wave⟩ := hv ε hε
  obtain ⟨v, tuned, hv⟩ := (htile.music p).2 m u g'
  have read {z} (hz : a.Heard B.R m z) := hv z ⟨hz.forward, hz.back⟩
  -- Repackage tile data for the original station; glass and tails are unchanged.
  have w := wave v tuned
  refine ⟨K, δ, v, p.concert.step, ⟨w.arc, w.probe, w.hit⟩, ?_⟩
  constructor
  · exact fun t ht => (read (ha.listen t ht)).signal
  · exact fun i t ht => (read (ha.probe i t ht).1).signal
  · exact (read (ha.listen r.T ha.lobby_mem)).linear hr.pass.2.2
  · exact fun i => (read (ha.probe i r.T Set.right_mem_uIcc).1).linear (hr.probes i).lobby
  · exact fun hm => (read (ha.listen a.F (ha.far_mem hm))).exterior hm (ha.far hm).2.2
  · intro hm
    obtain ⟨U, nU, t, μ, b, pos, Y, F, eq, d⟩ := (read ha.event).tail hm (fade hm)
    exact ⟨U, nU, t, μ, b, pos, Y, F, eq, d.smooth, d.limit, d.source, d.error⟩

/-! ## Finish -/

lemma forward_mark (mark : s.NoHomothety) : B.front = 0 := by
  apply h.forward_ok.mp
  apply le_bot_iff.mp
  intro b hb
  obtain ⟨v, a, hv, eq, _⟩ := forward_rigidity h.good h.lobby b (h.rich (.front b hb))
  exact mark b v a hv (fun _ hx => eq hx)

theorem pbh : s.PBH B.R := by
  obtain ⟨_, c, m⟩ := h.marked
  have ok := c.forward_mark m
  have pb := h.forward_ok.mpr ok
  exact ⟨pb, reverse h.good h.controlled h.lobby pb fun l hl =>
    adjoint_rigidity h.good h.lobby l pb (h.rich (.back l ok hl))⟩

end Champion

end PBH
end

-- end internal

namespace Station

/-- From an enhanced good controlled station, produce one such at the
same rates with both PBH properties on the ports of some lobby. -/
public theorem exists_PBH : BySchedule (
    ∀ s : Station Ep.cfg, s.Good → s.Enhanced → s.Controlled →
    ∃ u : Station Ep.cfg, u.v = s.v ∧ u.Good ∧ u.Enhanced ∧ u.Controlled ∧
      ∃ R, u.Lobby R ∧ u.PBH R) := /-impl-/ by
  filter_upwards [Ep.ready_by_schedule] with e h s hg he hc
  obtain ⟨_, hl⟩ := hg.exists_lobby he
  obtain ⟨_, eq, _, u, h⟩ := PBH.select ⟨s, rfl, hg, he, hc, hl⟩
  exact ⟨u, h.rates.trans eq, h.good, h.enhanced, h.controlled, _, h.lobby, h.pbh⟩

end Station

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
