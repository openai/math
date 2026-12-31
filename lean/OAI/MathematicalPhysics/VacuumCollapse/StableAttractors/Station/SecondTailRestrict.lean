module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelForce
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Branch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.H1.SecondTailIntertwine

-- internal

/-!
# Restriction to a wedge [V H1]

All statements are at a fixed good station with ready config.
The restriction of augmented states is the stage projection
`project t` of the smaller domain; see also `Aug.StateAPI` for its
boundedness and compatibility with snapshots (`holds_project`).
Here are the results using the inclusion of the horizon region:
annihilation of exterior data by the unstable projection, unstable restriction isomorphism,
and choice of common control grids supporting branch comparison.

The implementation files
are `Exterior` (evolution + extinction) and `Intertwine` (projection
identities, control grids, branches).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

open Set Filter
open scoped Topology

open H1 -- internal

open Aug Cyl Wedge Kernel

variable {c : Source.Config} {s : Station c} {D : Drum}

local notation "p" => (s.orbit)
local notation "d" => (s.deckPlay D)

/-- Grid which works unchanged on every deck, with a compatible
readout (factors through the deck stage projection). -/
structure CommonGrid (s : Station c) {n : ℕ} (g : Grid c n) : Prop where
  works : g.Works s.orbit
  deck {D : Drum} (hd : s.Deck D) : g.Works (s.deckPlay D)
  read {D : Drum} (hd : s.Deck D) (v : State c) (hv : v.Has (work c)) (z : X n) :
    g.read ((s.deckPlay D).project 0 v) z = g.read v z

/-- Restriction isomorphism on real unstable spaces. See `resU_val`
for the formula in terms of state restriction, `resU_take` for compatibility
with the unstable projection, `resU_act` for the monodromy intertwining. -/
def Deck.resU [c.Ready] (hd : s.Deck D) : (p).Unstable ≃L[ℝ] (d).Unstable := /-impl-/
  (deck hd).iso

variable [c.Ready]

namespace Good
variable (hs : s.Good)
include hs

/-- Unstable projection kills data vanishing on the open inner horizon region. -/
theorem take_zero (x : Space c (work c))
    (hx : Snap.Agree {y | gap (s.H .inner) ((p).phi (X.cons 0 y)) < 0} x.val.decode 0) :
    (p).take x = 0 := /-impl-/ by
  apply Subtype.ext
  rw [hs.host.dynamics.take, outer_zero hs hx, map_zero]
  rfl

/-- Support outside the inner horizon region is preserved. -/
theorem ret_zero {f : ER.TenF} (hf : Retarded c f) {t : ℝ}
    (hz : ∀ x, x 0 ≤ t → gap (s.H .inner) x < 0 → f x = 0) :
    EqOn ((p).ret f).slots 0 (Iic t) ∧
      ∀ x, x 0 ≤ t → gap (s.H .inner) x ≤ 0 → ((p).ret f).g x = 0 := /-impl-/ by
  obtain ⟨l⟩ := lamp_exists hs
  have h u (hu : u ≤ t) := l.black (t := u) hf (fun x he => hz x (he.trans hu))
  exact ⟨fun u hu => (h u hu).slots, fun x he => (h _ he).g x rfl⟩

/-- Transient sources vanishing on that region also have zero eventual
unstable contribution. -/
theorem retU_zero {f : ER.TenF} (hf : Transient c f)
    (hz : ∀ x, gap (s.H .inner) x < 0 → f x = 0) :
    (p).retU f = 0 := /-impl-/ by
  obtain ⟨l⟩ := lamp_exists hs
  exact H1.retU_zero l hf hz

/-- Transfer stability from a restriction containing the horizon region.
Extension choices may differ. -/
theorem stable_of_restriction {q : Play c} (hq : q.Host)
    (ht : q.Twin {p with D := q.D})
    (hin : ∀ x, gap (s.H .inner) x < 0 → (p).psi x ∈ q.D)
    (hst : q.Stable) :
    s.Stable := /-impl-/
  stable_of hs hq ht hin hst

/-- One grid suffices on every deck. -/
theorem commonGrid (hc : s.Controlled) :
    ∃ n, ∃ g : Grid c n, s.CommonGrid g := /-impl-/ by
  obtain ⟨n, g, hw, hr⟩ := grid hs hc
  exact ⟨n, g, hw _ (zone_refl hs), fun hd => hw _ (deck hd), fun hd => hr _ (deck hd)⟩

end Good

namespace Deck
variable (hd : s.Deck D)
include hd

theorem slice_subset (t : ℝ) : (d).slice t ⊆ (p).slice t := /-impl-/
  Play.Crop.slice (deck hd).sub t

theorem lab_subset (I) : (d).lab I ⊆ (p).lab I := /-impl-/
  Play.Crop.lab (deck hd).sub I

theorem domain_subset : (d).domain ⊆ (p).domain := /-impl-/
  Play.Crop.domain (deck hd).sub

theorem restrict_lin {free I u x} (hx : (p).LinWith free I u x) :
    (d).LinWith free I u x := /-impl-/
  Play.Crop.lin (deck hd).sub hx

theorem restrict_isRun {u x} (hx : (p).IsRun u x) :
    (d).IsRun u x := /-impl-/
  crop_run (deck hd).sub hx

theorem restrict_holds {k} (hk : 5 ≤ k) {t} {a : Snap c ℂ} {v}
    (h : (p).Holds k t a v) :
    (d).Holds k t a ((d).project t v) := /-impl-/
  Play.Crop.holds (deck hd).sub hd.host.stage hk h

theorem restrict_linState {u x t k} (hk : 5 ≤ k)
    (hx : ((p).linSnap u x t).Has ((p).slice t) k) :
    (d).project t ((p).linState u x t) = (d).linState u x t := /-impl-/
  (deck hd).linState hk hx

theorem restrict_mon {k} (hk : Working c k) {x : State c} (hx : x.Has k) :
    (d).project 0 ((p).mon x) = (d).mon ((d).project 0 x) := /-impl-/
  (deck hd).restrict_mon hk hx

theorem resU_val (b : (p).Unstable) : (hd.resU b).val.val = (d).project 0 b.val.val := /-impl-/
  congrArg HScale.Space.val ((deck hd).val b)

theorem resU_act (b : (p).Unstable) : hd.resU ((p).act b) = (d).act (hd.resU b) := /-impl-/
  (deck hd).act b

theorem resU_zpow (i : ℤ) (b : (p).Unstable) :
    hd.resU (((p).act ^ i) b) = ((d).act ^ i) (hd.resU b) := /-impl-/
  (deck hd).zpow i b

/-- Both takes already ignore exterior data (no project on RHS is needed). -/
theorem resU_take (x : Space c (work c)) : hd.resU ((p).take x) = (d).take x := /-impl-/
  (deck hd).take x

theorem resU_part (x : State c) : hd.resU ((p).part x) = (d).part x := /-impl-/
  (deck hd).take _

theorem resU_part_project {x : State c} (hx : x.Has (work c)) :
    hd.resU ((p).part x) = (d).part ((d).project 0 x) := /-impl-/
  (deck hd).part_proj hx

theorem resU_seamU (x : Run c ℝ) (i : ℤ)
    (hx : ((p).linSnap 0 x (i*s.L)).Has ((p).slice (i*s.L)) (work c)) :
    hd.resU ((p).seamU x i) = (d).seamU x i := /-impl-/
  (deck hd).seam x i hx

/-- Continued unstable modes commute with restriction. -/
theorem resU_continued (b : (p).Unstable) :
    (d).Same univ ((d).continued (hd.resU b)) ((p).continued b) := /-impl-/
  (deck hd).continued b

theorem restrict_ret {f} (hf : Retarded c f) :
    (d).Same univ ((d).ret f) ((p).ret f) := /-impl-/
  (deck hd).ret hf

theorem resU_seamU_ret {f} (hf : Retarded c f) (i : ℤ) :
    hd.resU ((p).seamU ((p).ret f) i) = (d).seamU ((d).ret f) i := /-impl-/
  (deck hd).seam_ret hf i

/-- The eventual unstable contribution of a transient source commutes
with restriction. -/
theorem resU_retU {f} (hf : Transient c f) :
    hd.resU ((p).retU f) = (d).retU f := /-impl-/
  (deck hd).retU hf

theorem stable_iff : (d).Stable ↔ s.Stable := /-impl-/
  (deck hd).stable.symm

/-- Restriction of a branch through the full play is a branch through the deck play. -/
theorem restrict_branch {n : ℕ} {g : Grid c n} (hg : s.CommonGrid g) {B} (hB : Box B)
    (b : Branch p g false B) :
    ∃ b' : Branch d g false B,
      (∀ x, b'.knob x = b.knob x) ∧ (∀ x, b'.play x = {b.play x with D := D.wedge}) := /-impl-/
  Branches.branch
    (deck hd).sub hd.good.host hd.host.stage (hg.read hd) hg.works hB b

end Deck

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
