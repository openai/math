module

public import OAI.NumberTheory.RankCircuits.NSA.Near
public import OAI.NumberTheory.RankCircuits.NSA.Saturation

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

open NSA Growth TopologicalSpace

abbrev Snapshot := HFin horizonN

variable (A : Type) [MetricSpace A] [SeparableSpace A] [Nonempty A]

@[internal] def printout (i : Snapshot) : Hy A := ★(denseSeq A i.val)

theorem pick_snapshot :
    ∃ f : fixed A ⟶ᵢ Snapshot, ∀ p i,
      hdist p (printout A (f p)) ≤ hdist p (printout A i) := by
  have h := horizonN_gt 0
  standardize with h
  have : Nonempty (Fin _) := ⟨⟨0,h⟩⟩
  exact Classical.skolem.mp fun p => Finite.exists_min (fun i : Fin _ => dist p (denseSeq A i.val))

variable {A}

def snapfilm (A : Type) [MetricSpace A] [SeparableSpace A] [Nonempty A] := (pick_snapshot A).choose

def keepsake (p : Hy A) := printout A (snapfilm A p)

@[legal] theorem legal_keepsake : Legal (keepsake (A:=A)) := by
  unfold keepsake
  legal

theorem keepsake_near {p : Hy A} {a} (h : Near p a) : Near (keepsake p) a := by
  rw [near_iff_hdist,much_iff_std]
  intro ε pos
  obtain ⟨n,k⟩ := (denseRange_denseSeq A).exists_dist_lt a (show 0 < ε/3 by positivity)
  have m := horizonN_gt n
  obtain ⟨i,e⟩ : ∃ i : Snapshot, printout A i = std (denseSeq A n) := by
    standardize with m
    exact ⟨⟨n,m⟩,rfl⟩
  have r : hdist p (keepsake p) ≤ hdist p (printout A i) :=
    (pick_snapshot A).choose_spec p i
  rw [e] at r
  have s := (much_iff_std _).mp h.hdist (ε/3) (by positivity)
  generalize keepsake p = q at *
  standardize with r s
  rw [abs_of_nonneg dist_nonneg] at s ⊢
  linarith [dist_triangle p a (denseSeq A n), dist_triangle q p a, dist_comm q p]

theorem keepsake_ns {p : Hy A} (h : NS p) : NS (keepsake p) :=
  (keepsake_near h.choose_spec).ns

theorem keepsake_dist {p : Hy A} (h : NS p) : hdist (keepsake p) p ≺ 1 := by
  obtain ⟨a,h⟩ := h
  have t := hdist_triangle (keepsake p) (std a) p
  rw [hdist_comm (std a)] at t
  trop only [t,h.hdist,(keepsake_near h).hdist,hdist_nonneg (keepsake p) p]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
