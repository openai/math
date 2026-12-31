module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Theory
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Strip
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Shuffle

/-!
# Extending the gauge
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {I : ℕ → Type}
variable {X : World P S} {A : System X}

namespace Gauge

/-- Partial read closure on a zone of edges. -/
structure Ready (u : Gauge A) (B : Set Pair) : Prop where
  le {I : ℕ → Type} {d : Plan P S I} : X.s.zone B I d → u.val d ≤ A.w d
  closed {i j} : Pair.within {i,j} ⊆ B → u.ClosedOn (X.s.zone B) i j

/-- Given gauge on a zone, extend across the edge x-y with that orientation. -/
def addEdge (u : Gauge A) (x y : ℕ) : Gauge A where
  val d := {
    carrier := {z | z ∈ A.w d ∧
      ∀ᶠ r in fresh P S, ∃ a ∈ u.val (X.s.cv x y d r), A.Beam x z a}
    zero_mem' := ⟨Submodule.zero_mem _, Eventually.of_forall fun _ ↦
      ⟨0, Submodule.zero_mem _, System.beam_zero⟩⟩
    add_mem' := by
      rintro z z' ⟨h,b⟩ ⟨h',b'⟩
      refine ⟨Submodule.add_mem _ h h', ?_⟩
      filter_upwards [b,b']
      rintro r ⟨a,ha,b⟩ ⟨a',ha',b'⟩
      exact ⟨_, Submodule.add_mem _ ha ha', b.add b'⟩
    smul_mem' := by
      rintro c z ⟨h,b⟩
      refine ⟨Submodule.smul_mem _ c h, b.mono ?_⟩
      rintro r ⟨a,ha,b⟩
      exact ⟨_, Submodule.smul_mem _ c ha, b.smul c⟩
  }

variable {u : Gauge A} {B B' : Set Pair} {x y : ℕ} {d : Plan P S I}

theorem mem_add {z : A.ambient I} :
    z ∈ (u.addEdge x y).val d ↔ z ∈ A.w d ∧
      ∀ᶠ r in fresh P S, ∃ a ∈ u.val (X.s.cv x y d r), A.Beam x z a :=
  Iff.rfl

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

namespace Ready

variable (hu : u.Ready B)
include hu
variable (ok : A.OK)
include ok

theorem strip_closed (h : Step x y B B') {i j k : ℕ} (he : Pair.within {i,j} ⊆ B')
    (hop : Hop x y i j k) : (u.addEdge x y).ClosedOn (X.s.zone B') i j := by
  intro I J d e hd he' C hc z w hz hw hr
  obtain ⟨hz,b⟩ := mem_add.mp hz
  refine mem_add.mpr ⟨hw, ?_⟩
  filter_upwards [ok.cv h.ne hd.1, ok.cv h.ne he'.1, b, ok.strip h.ne hop hd.1 he'.1 hc hz hw hr]
  rintro r rd re ⟨a,ha,ba⟩ ⟨a',ha',b,hb,ba',bb,C',hc',hr'⟩
  have vd := rd.view.cv_zone ok.space h hd
  have ve := re.view.cv_zone ok.space h he'
  obtain rfl := ok.beam_unique rd (hu.le vd ha) ha' ba ba'
  rw [h.eq] at he
  exact ⟨b,hu.closed (hop.edge he) vd ve hc' ha hb hr',bb⟩

/-- Test the oriented extension at d against a given submodule,
using membership equivalence for transported pairs. -/
theorem test (h : Step x y B B') (hd : X.s.zone B' I d)
    {p : Submodule X.T.target.R (A.ambient I)} (hp : p ≤ A.w d)
    (hb : ∀ r, X.s.View x d (X.s.cv x y d r) →
      X.s.zone B _ (X.s.cv x y d r) → X.s.Exact x d (X.s.net x d r) →
      ∀ z ∈ A.w d, ∀ a ∈ A.w (X.s.cv x y d r), A.Beam x z a →
        (z ∈ p ↔ a ∈ u.val (X.s.cv x y d r))) :
    (u.addEdge x y).val d = p := by
  ext z
  rw [mem_add]
  constructor
  · rintro ⟨hz,b⟩
    obtain ⟨r,s,a,ha,b⟩ := ((ok.cv h.ne hd.1).and b).exists
    have v := s.view.cv_zone ok.space h hd
    exact (hb r s.view v (s.view.cv_exact ok.space) z hz a (hu.le v ha) b).mpr ha
  intro hz
  refine ⟨hp hz, ?_⟩
  filter_upwards [ok.cv h.ne hd.1] with r s
  obtain ⟨a,ha,b⟩ := ok.beam s (hp hz)
  have v := s.view.cv_zone ok.space h hd
  exact ⟨a,(hb r s.view v (s.view.cv_exact ok.space) z (hp hz) a ha b).mp hz,b⟩

theorem same (h : Step x y B B') (hd : X.s.zone B I d) :
    (u.addEdge x y).val d = u.val d := by
  refine hu.test ok h (Space.zone_mono hd h.sub) (hu.le hd)
    (fun r v vc p z hz a ha b ↦ ?_)
  exact ClosedOn.beam (hu.closed (by rw [within_diag]; exact Set.empty_subset _)) hd vc v
    (Space.spin_free h hd.2) p hz ha b

/-- The two orientations agree. Indeed the other orientation respects
reads along the first, hence is tested by conversion in that direction. -/
theorem flip (h : Step x y B B') (hd : X.s.zone B' I d) :
    (u.addEdge x y).val d = (u.addEdge y x).val d := by
  refine hu.test ok h hd (fun _ hz ↦ (mem_add.mp hz).1)
    (fun r v vc p z hz a ha b ↦ ?_)
  rw [← hu.same ok h.flip vc]
  exact ClosedOn.beam (hu.strip_closed ok h.flip h.within (.hit h.flip.ne))
    hd (Space.zone_mono vc h.sub) v Space.spin_local p hz ha b

theorem step (h : Step x y B B') : (u.addEdge x y).Ready B' := by
  refine ⟨fun _ _ hz ↦ (mem_add.mp hz).1, ?_⟩
  intro i j he
  rcases hop_either h.ne i j with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact hu.strip_closed ok h he hk
  intro I J d e hd he' C hc z w hz hw hr
  rw [hu.flip ok h hd] at hz
  rw [hu.flip ok h he']
  exact hu.strip_closed ok h.flip he hk hd he' hc hz hw hr

end Ready

/-- Liminf is enough: only positive closure properties must pass to it.
Thus no coherence condition between zones is needed here. -/
def liminf (g : Finset Pair → Gauge A) : Gauge A where
  val d := {
    carrier := {z | ∀ᶠ a in atTop, z ∈ (g a).val d}
    zero_mem' := Eventually.of_forall fun _ ↦ Submodule.zero_mem _
    add_mem' := fun h k ↦ ((Eventually.and h k).mono
      fun _ p ↦ Submodule.add_mem _ p.1 p.2)
    smul_mem' := fun r _ h ↦ Eventually.mono h fun _ p ↦ Submodule.smul_mem _ r p
  }

variable (ok : A.OK)
include ok

theorem finite (hu : u.RectRule) :
    ∀ a : Finset Pair, ∃ g : Gauge A, g.Ready a ∧ g.Extends u := by
  refine zone_induction (fun B ↦ ∃ g : Gauge A, g.Ready B ∧ g.Extends u) ?_ ?_
  · refine ⟨u, ⟨?_,?_⟩, fun _ _ ↦ rfl⟩
    · intro I d
      rw [Space.zone_empty]
      exact hu.le
    · intro i j h
      rw [Space.zone_empty, within_empty h]
      exact RuleOn.closed hu ok (fun h ↦ h.1.high) _
  · rintro x y B B' h ⟨g,hg,e⟩
    exact ⟨_, hg.step ok h, fun hd hr ↦
      (hg.same ok h (Space.zone_rect hd hr)).trans (e hd hr)⟩

/-- Extension respecting the enlarged class of reads. This uses only the
rectangular unary rule and the stage and transfer assumptions. -/
public theorem lift_closed (hu : u.RectRule) : u.lift.Closed ∧ u.lift.Extends u := by
  refine Classical.epsilon_spec (p := fun g : Gauge A ↦ g.Closed ∧ g.Extends u) ?_
  choose g hg e using finite ok hu
  refine ⟨liminf g, ⟨?_,?_⟩, ?_⟩
  · intro I d hd z hz
    obtain ⟨a,hd,hz⟩ := (hd.eventually_zone.and hz).exists
    exact (hg a).le hd hz
  · intro i j I J d f hd hf C hc z w hz hw hr
    have h : ∀ᶠ a : Finset Pair in atTop, Pair.within {i,j} ⊆ a := by
      simpa only [Finset.coe_insert, Finset.coe_singleton] using eventually_within {i,j}
    change X.s.Good d at hd
    change X.s.Good f at hf
    change ∀ᶠ a in atTop, z ∈ (g a).val d at hz
    change ∀ᶠ a in atTop, w ∈ (g a).val f
    filter_upwards [h,hd.eventually_zone,hf.eventually_zone,hz] with a h hd hf hz
    exact (hg a).closed h hd hf hc hz hw hr
  · intro I d hd hr
    have eq := fun a ↦ e a hd hr
    ext z
    change (∀ᶠ a in atTop, z ∈ (g a).val d) ↔ _
    simp only [eq,eventually_const]

end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
