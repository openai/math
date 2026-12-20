module

public import OAI.NumberTheory.BSD.C03.Form.Embed
public import OAI.NumberTheory.HeckeWeil.AR.Register
import OAI.NumberTheory.BSD.C03.TorsionStage
import OAI.NumberTheory.BSD.C03.Place.Local
import OAI.NumberTheory.HeckeWeil.AR.Shift

/-!
# Conditional completeness of lattices

Under `A.TorsionComplete`, each cut lattice on a reduction is complete:
re-wrap in the full stage of torsion objects. This gives completeness of
windows. To construct the supremum of a nonempty bounded above set, shift
to make the set nonpositive; in a long enough window take the supremum of
the (bottom-clipped) cuts.

Sup/inf outside their domain of definition are arbitrary.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.BarePlace.Lat

variable {A : AC} [A.TorsionComplete] {v : A.BarePlace} {B : A.Bundle}

private theorem lub_cut (t : ℝ) (S : Set (v.R t B).Cut) : ∃ U, IsLUB S U := by
  let e := A.torSlice.wrapCut (v.vol_red t B.obj)
  refine ⟨e.symm (sSup (e '' S)), ?_, ?_⟩
  · intro U hU
    rw [← e.le_iff_le, e.apply_symm_apply]
    exact le_sSup (Set.mem_image_of_mem _ hU)
  · intro U hU
    rw [← e.le_iff_le, e.apply_symm_apply]
    apply sSup_le
    rintro _ ⟨V,hV,rfl⟩
    exact e.monotone (hU hV)

public theorem lub (S : Set (v.Lat B)) (hb : BddAbove S) (hne : S.Nonempty) :
    ∃ L, IsLUB S L := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨_,u,_,hu⟩ := M.capped
  obtain ⟨K,hK⟩ := hne
  obtain ⟨a,_,ha,_⟩ := (shift K (-u)).capped
  let t := -a
  have ha' : -max t 0 ≤ a := by
    simpa only [t, neg_neg] using neg_le_neg (le_max_left t 0)
  let f (L : v.Lat B) := v.cut t B (shift L (-u))
  obtain ⟨X,hi,lo⟩ := lub_cut t (f '' S)
  refine ⟨shift (v.embed t B X) u, ?_, ?_⟩
  · intro L hL
    apply le_shift_iff.mpr
    rw [v.le_embed_iff]
    exact ⟨le_shift_iff.mp ((hM hL).trans hu), hi ⟨L,hL,rfl⟩⟩
  · intro L hL
    apply shift_le_iff.mpr
    rw [v.embed_le_iff]
    refine ⟨(anchor_mono ha').trans (ha.trans (shift_mono _ (hL hK))), lo ?_⟩
    rintro _ ⟨N,hN,rfl⟩
    exact v.cut_mono t B (shift_mono _ (hL hN))


@[expose] public section

instance : ConditionallyCompleteLattice (v.Lat B) := by
  classical
  let f (S : Set (v.Lat B)) := if h : ∃ L, IsLUB S L then h.choose else 0
  letI : SupSet (v.Lat B) := ⟨f⟩
  apply conditionallyCompleteLatticeOfLatticeOfsSup
  intro S hb hne
  have he := lub S hb hne
  change IsLUB S (f S)
  unfold f
  rw [dite_eq_left he]
  exact he.choose_spec

instance : WindowLat (v.Lat B) where
  strict := inferInstance
  capped := capped

end
end OAI.NumberTheory.BSD.AC.BarePlace.Lat
