module
public import OAI.NumberTheory.EllipticRank.Engine.Ticket
public import OAI.NumberTheory.EllipticRank.Engine.Generic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor
variable (H)

/-- Generic point of a ticket. -/
def generic (o : Obs G) (E : H.Ticket A) :=
  H.snap o (plug (sample E.g) ⋆ₑ E.x)

theorem generic_mem (E : H.Ticket A) : H.generic o E ∈ H.pts E o :=
  plays_mem E (H.ready_sample o E.ok).plays (H.silent_sample o E.ok)

theorem generic_test (E F : H.Ticket A) :
    H.generic o E ∈ H.pts F o ↔ o.Vanish (H.toll (H.eye A) E F) := by
  have h := (H.ready_sample o E.ok).plays.live E.good
  have v := H.valid_seed o E.ok
  have l := (E.x.onPlug (sample E.g)).mono (seed E.g).socket_in
  have t : v.tag h.good = E.into (sample E.g) :=
    Card.ext ((Board.jobs_only _).trans (seed_job _)) rfl
  rw [generic,snap_mem h,v.hit_iff (H.sense_eye _) h.good l,t,H.toll_into (H.sense_eye _)]

/-- Toll criterion for inclusion. Forward by generic point. Backward: membership
in `E` gives a socket solution; vanishing persists taking this particular socket
and strengthening to the ambient board, giving membership in `F`. -/
theorem pts_le (E F : H.Ticket A) :
    H.pts E o ≤ H.pts F o ↔ o.Vanish (H.toll (H.eye A) E F) := by
  have hr := H.sense_eye A
  refine ⟨fun l => (H.generic_test E F).mp (l (H.generic_mem E)),fun z p m => ?_⟩
  obtain ⟨i,w,g,rfl⟩ := mem_pts.mp m
  have h := w.plays.live E.good
  obtain ⟨D,v,l⟩ := w
  have loc := (E.on_into i).mono l
  rw [snap_mem h,v.hit_iff hr h.good loc.2]
  apply H.toll_shrink hr (E' := E.into i) (E := v.tag h.good)
    (g.knows v loc.1) rfl F
  rw [H.toll_into hr]; exact z

/-- Ticket length. -/
def dim (E : H.Ticket A) := H.width (H.eye A) E

@[legal] theorem legal_dim : Legal (@dim _ _ _ _ H) := by
  change Legal (fun A (E : H.Ticket A) =>
    H.pay _ (E.ok_full (H.sense_eye A)) - H.pay _ E.ok)
  legal

theorem detect (E F : H.Ticket A) (o : Obs G) (l : H.pts E ⊤ ≤ H.pts F ⊤) :
    H.dim E ≤ H.dim F ∧ H.pts E o ≤ H.pts F o ∧
    (H.pts F o ≤ H.pts E o ↔ o.Vanish (H.dim F - H.dim E)) := by
  rw [H.pts_le,vanish_top] at l
  have t := H.skew (H.sense_eye A) F E
  rw [l,sub_zero] at t
  unfold dim
  rw [H.pts_le,H.pts_le,l,t]
  exact ⟨sub_nonneg.mp (t ▸ H.toll_nonneg (H.sense_eye A) F E),by rtrop,Iff.rfl⟩
