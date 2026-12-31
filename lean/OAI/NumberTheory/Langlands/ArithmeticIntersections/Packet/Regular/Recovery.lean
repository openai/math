module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Session.LeafCost

/-!
# Recovering an amplified predicate

When a predicate has small comparison cost it can be
approximately recovered by transporting back from the twin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open _root_.Filter Topology

variable {S : Space}

section
variable {I : Ivl S} {D u : Cut S} {g : Sym}

/-- Estimate reverse defect. We don't assume g preserves D. -/
lemma reverse_defect (hu : I.Has u)
    (h : D ≤ I.hi) :
    (D ⊓ (g • u)).gap u ≤ defect g D u + shortfall (g • I) D := by
  have d : D.gap u ≤ shortfall (g • I) D + D.gap (g • u) := by
    calc
      _ ≤ I.hi.gap u := Cut.gap_mono_left h _
      _ = (g • I).hi.gap (g • u) := (gap_smul ..).symm
      _ ≤ _ := by
        generalize hv : g • u = v
        have l := (hu.smul g).1.trans_eq hv
        have k := Cut.gap_triangle (g • I).hi (D ⊔ (g • I).lo) v
        rw [Cut.gap_eq (D ⊔ _) v, sup_assoc,sup_of_le_right l,← Cut.gap_eq] at k
        exact k
  rw [defect,Cut.gap_def,Cut.gap_def,inf_right_comm]
  rw [Cut.gap_def,Cut.gap_def] at d
  linarith only [d]


lemma recovery_estimate (hu : I.Has u) (h : D ≤ I.hi) :
    dist u ((D ⊓ g • u) ⊔ I.lo) ≤
      (shortfall I D + defect g D u) + (defect g D u + shortfall (g • I) D) := by
  rw [dist_eq_gap]
  apply add_le_add
  · refine (Cut.gap_triangle _ ((D ⊓ u) ⊔ I.lo) _).trans (add_le_add ?_ ?_)
    · rw [inf_comm, inf_sup_assoc_of_le _ hu.1, Cut.gap_def,
        ← inf_assoc,inf_idem, ← Cut.gap_def]
      exact Cut.gap_mono_left hu.2 _
    · refine (Cut.gap_sup ..).trans ?_
      rw [Cut.gap_self,add_zero,defect,Cut.gap_def,Cut.gap_def,
        ← inf_assoc,inf_right_comm D u D,inf_idem]
  · rw [Cut.gap_eq,sup_assoc,sup_of_le_right hu.1,← Cut.gap_eq]
    exact reverse_defect hu h

end

namespace Mirror

/-- Trying to recover the left lifted predicate from the twin. -/
def recover {P : Palette S} {g : Sym} {s : Set Wire}
    (M : Mirror P g s) (x : Cut S) :=
  (M.D ⊓ g • M.lift .one x) ⊔ (M.left .one).lo

end Mirror

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι α : Type} {A : Slots G ι S}
variable {h : A.Seams} {p : Leaf A} {g : Sym} {l : Filter α} {b : α → Strip G}

namespace Session

variable (s : Session h p g l b) {x : Cut S}

/-- Individual compatibility. -/
def Reads (s : Session h p g l b) (x : Cut S) :=
  Tiny l (fun i => (s.mirror i).mass) (fun i => (s.mirror i).toll .one x)

lemma recovery (hx : (A.obj p.P).Has x) (easy : s.Reads x) :
    Tiny l (fun i => (s.mirror i).mass)
      (fun i => dist ((s.mirror i).lift .one x) ((s.mirror i).recover x)) :=
  ((s.tiny_loss.add easy).add (Tiny.add easy s.tiny_loss_right)).mono fun i =>
    recovery_estimate ((s.mirror i).has_lift hx) ((s.mirror i).block_le .one)

lemma mass_pos : ∀ᶠ i in l, 0 < (s.mirror i).mass :=
  s.mass.mono fun i e => e.symm ▸ (b i).mass_pos

end Session
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
