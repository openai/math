module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RouteOps

/-!
# Monicity of attaching a fresh leaf
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {R P S B : Type} [Ring R]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [Turn S] [IsOrderedAddMonoid S]
  [AddCommGroup B] [Lattice B]
  {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S}
  {T Y : Finset ℕ} {K : Set (Twist P S)} {x y : ℕ} {s : S}

lemma Spindle.monic_fresh (h : Spindle a T Y K) (hl : F.Loom t a)
    (c : Job P S) (hc : c.Legal a) (hy : c.payer ∉ T) :
    F.Monic K c.val := by
  by_cases hz : c.val = 0
  · rw [hz, F.monic_iff le_rfl]
    exact fun d => by rw [sub_zero]; exact inf_le_right
  obtain ⟨l, hg, rfl, hsub, -⟩ := h
  have hy' : c.payer ∉ l.used := fun he => hy (hsub he)
  exact (hl.reg ⟨.cons c l,⟨hc,hy',hg⟩,rfl⟩).monic (Job.notMem_cuts hz hy')

lemma Spindle.monic_leaf (h : Spindle a T Y K) (hl : F.Loom t a)
    (hne : x ≠ y) (hy : y ∉ T) (hs : 0 ≤ s) (ha : a y x (turn s)) :
    F.Monic K (seam x y s) := by
  rw [← seam_turn]
  exact h.monic_fresh hl (.edge y x _) ⟨hne.symm,turn_nonneg.mpr hs,ha⟩ hy

lemma LoomTree.monic_leaf (h : LoomTree a T K) (hl : F.Loom t a)
    (hne : x ≠ y) (hy : y ∉ T) (hs : 0 ≤ s) (ha : a y x (turn s)) :
    F.Monic K (seam x y s) :=
  (h.root h.nonempty.choose_spec).monic_leaf hl hne hy hs ha

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
