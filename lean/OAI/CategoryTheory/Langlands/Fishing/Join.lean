module

public import OAI.CategoryTheory.Langlands.Fishing.Distance

/-!
# Joining replicas
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open NumberTheory.Langlands

open scoped Ac

open WireSys Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

open Meter Sample

theorem merge_compl {x x' y y' : S.pred X} (hx : IsCompl x x') (hy : IsCompl y y')
    (h : Binary y y' x') (h' : Binary y y' x) :
    IsCompl (x ⊔ y) (x' ⊓ y') := by
  constructor
  · rw [disjoint_iff, inf_comm x', ← inf_assoc, h'.symm.projection hy.symm.disjoint]
    exact (hx.disjoint.mono_left inf_le_left).eq_bot
  · rw [codisjoint_iff, ← hx.sup_eq_top]
    apply le_antisymm (hx.sup_eq_top.symm ▸ le_top)
    apply sup_le (le_sup_left.trans le_sup_left)
    exact h.ge.trans (sup_le_sup (inf_le_right.trans le_sup_right) le_rfl)

namespace Buoy

variable {a b : Buoy S X}

def join (h : a.Joint b) : Buoy S X where
  Y := a.Y ⊗ₒ b.Y
  pos := by rw [mass_tensor]; exact mul_pos a.pos b.pos
  p := (a.yes.join b.yes).p
  q := (a.no.meet b.no).p
  compl := merge_compl (a.left _) (b.right _)
    ((b.reads_right _).mp h.symm.2) ((b.reads_right _).mp h.symm.1)

def meet (h : a.Joint b) : Buoy S X where
  Y := a.Y ⊗ₒ b.Y
  pos := by rw [mass_tensor]; exact mul_pos a.pos b.pos
  p := (a.yes.meet b.yes).p
  q := (a.no.join b.no).p
  compl := (merge_compl (a.left _).symm (b.right _).symm
    ((b.reads_right _).mp h.symm.1).symm ((b.reads_right _).mp h.symm.2).symm).symm

theorem Joint.D_no (h : a.Joint b) : a.no.D b.no = a.yes.D b.yes := by
  have h₁ := h.1
  have h₂ := h.symm.2
  unfold Reads at h₁ h₂
  have h₃ := a.add_D_bound b.yes
  rw [b.yes.D_comm, b.yes.D_comm] at h₁ h₃
  linarith [b.add_D_bound a.no]

theorem Reads.join {c} (ha : a.Reads c) (hb : b.Reads c) (h : a.Joint b) :
    (join h).Reads c := by
  have hl : S.mass X ≤ c.D (a.yes.meet b.yes) + c.D (a.no.join b.no) := (meet h).add_D_bound c
  change c.D (a.yes.join b.yes) + c.D (a.no.meet b.no) ≤ _
  unfold Reads at ha hb
  linarith [c.D_submod a.yes b.yes, c.D_submod a.no b.no]

/-- Implications required of a join of any number of replicas. -/
structure Grows (s a : Buoy S X) : Prop where
  reads (c) : s.Reads c → a.Reads c
  upper (c : S.Sample X) : c.D s.yes ≤ c.avg - s.yes.avg → c.D a.yes ≤ c.avg - a.yes.avg

theorem grows_self (a : Buoy S X) : a.Grows a :=
  ⟨fun _ => id, fun _ => id⟩

variable {s : Buoy S X}

theorem Grows.joint_left (ha : s.Grows a) (h : s.Joint b) : a.Joint b :=
  ⟨ha.reads _ h.1, ha.reads _ h.2⟩

theorem Grows.joint (ha : s.Grows a) (hb : s.Grows b) (hs : s.Joint s) : a.Joint b :=
  ha.joint_left (hb.joint_left hs).symm

theorem Grows.join (ha : s.Grows a) (hb : s.Grows b) (h : a.Joint b) :
    s.Grows (join h) where
  reads c hc := (ha.reads _ hc).join (hb.reads _ hc) h
  upper c hc := by
    change c.D (a.yes.join b.yes) ≤ c.avg - (a.yes.join b.yes).avg
    linarith [ha.upper _ hc, hb.upper _ hc, c.D_submod a.yes b.yes,
      D_ge (a.yes.meet b.yes) c, avg_join_add_meet a.yes b.yes]

end Buoy

end OAI.CategoryTheory.Langlands.Fishing
