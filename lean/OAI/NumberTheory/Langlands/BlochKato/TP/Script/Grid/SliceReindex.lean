module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.Actor.SliceActor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridReindex
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Slices of a reindexing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

variable {C : Ac.{0}} [Abel C] {P Q : Type}
  [SemilatticeSup P] [Nonempty P] [SemilatticeSup Q] [Nonempty Q]
  (g : Grid C Q) (j : P → Q) (m : Monotone j)
private theorem rein_send_mem (p : P) (s : Sb ((g.reindex j m).obj p)) (y) :
    y ∈ g.send (p := j p) s ↔
      ∃ x ∈ (g.reindex j m).send s, g.reindexSpace j m x = y := by
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ⟨_,⟨z,h,rfl⟩,reindexSpace_incl ..⟩
  · rintro ⟨_,⟨z,h,rfl⟩,rfl⟩
    exact ⟨z,h,(reindexSpace_incl ..).symm⟩

def reinSlice (S : (g.reindex j m).Slice) : g.Slice :=
  ⟨{y | ∃ x ∈ S, g.reindexSpace j m x = y}, by
    obtain ⟨p,s,rfl⟩ := S.exists_send
    exact ⟨j p, s, fun y => (g.rein_send_mem ..).symm⟩⟩


lemma rein_send {p} (s : Sb ((g.reindex j m).obj p)) :
    g.reinSlice j m ((g.reindex j m).send s) = g.send (p := j p) s :=
  Slice.ext fun _ => (g.rein_send_mem ..).symm

lemma rein_piece (p) :
    g.reinSlice j m ((g.reindex j m).piece p) = g.piece (j p) := by
  rw [← send_top, rein_send]
  exact send_top ..

lemma rein_le {S T} :
    g.reinSlice j m S ≤ g.reinSlice j m T ↔ S ≤ T := by
  obtain ⟨p,s,t,rfl,rfl⟩ := S.exists_send_pair T
  rw [rein_send, rein_send, send_le_send, send_le_send]

lemma rein_inj : Function.Injective (g.reinSlice j m) :=
  fun _ _ e => le_antisymm ((rein_le ..).mp e.le) ((rein_le ..).mp e.ge)

lemma rein_rank [Measured C] (S) :
    (g.reinSlice j m S).rank = S.rank := by
  obtain ⟨p,s,rfl⟩ := S.exists_send
  rw [rein_send, rank_send, rank_send]

lemma rein_sup (S T) : g.reinSlice j m (S ⊔ T) = g.reinSlice j m S ⊔ g.reinSlice j m T := by
  obtain ⟨p,s,t,rfl,rfl⟩ := S.exists_send_pair T
  rw [← send_sup, rein_send, rein_send, rein_send]
  exact send_sup ..

lemma rein_inf (S T) : g.reinSlice j m (S ⊓ T) = g.reinSlice j m S ⊓ g.reinSlice j m T := by
  obtain ⟨p,s,t,rfl,rfl⟩ := S.exists_send_pair T
  rw [← send_inf, rein_send, rein_send, rein_send]
  exact send_inf ..

lemma rein_bot : g.reinSlice j m ⊥ = ⊥ := by
  obtain ⟨p⟩ := ‹Nonempty P›
  rw [← (g.reindex j m).send_bot p, rein_send]
  exact send_bot ..

lemma rein_fin {ι : Type} (s : Finset ι) (f) :
    g.reinSlice j m (s.sup f) = s.sup (fun i => g.reinSlice j m (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact rein_bot ..
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, rein_sup, ih]

lemma rein_image (x S) :
    g.reinSlice j m ((g.onActor j m x).image S) = x.val.image (g.reinSlice j m S) := by
  ext
  constructor
  · rintro ⟨_,⟨z,h,rfl⟩,rfl⟩
    exact ⟨_,⟨z,h,rfl⟩,(reindexSpace_onActor ..).symm⟩
  · rintro ⟨_,⟨z,h,rfl⟩,rfl⟩
    exact ⟨_,⟨z,h,rfl⟩,reindexSpace_onActor ..⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
