module

public import OAI.NumberTheory.Langlands.DG.Stem.Bay.Ticket
public import OAI.NumberTheory.Langlands.DG.Range

/-!
# Fully faithful lifting, including in diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Stem.Bay

open CategoryTheory DGCat Filter


section

variable [RangeLaw.{0}] {C D : DGCat.{0}} [Stable C] [Stable D]
variable (j : Enh C D) [j.h.Full] [j.h.Faithful]
variable {K : Shape}

omit [RangeLaw.{0}] in
private lemma all (X Y) : j.FFIn X Y (fun _ => True) :=
  fun _ _ => (j.ffAt_shift ..).mpr ⟨j.h.map_injective,j.h.map_surjective⟩

lemma post_pair (X Y : Diag K C) :
    Function.Bijective ((j.post K).h.map (X := X) (Y := Y)) :=
  (RangeLaw.post (Horizon.all K) (fun _ _ => all j _ _)).bijective trivial

def post_ff (K : Shape) : (j.post K).h.FullyFaithful := by
  have : (j.post K).h.Full := ⟨fun {_ _} => (post_pair j _ _).2⟩
  have : (j.post K).h.Faithful := ⟨fun {_ _} => (post_pair j _ _).1⟩
  exact Functor.FullyFaithful.ofFullyFaithful _

lemma enters (X : Diag K D) (h : ∀ i, j.h.essImage (X.ob i)) :
    ∃ Y : Diag K C, Nonempty (j.comp Y ≅ X) := by
  choose V e using h
  obtain ⟨Y,m,_⟩ := RangeLaw.lift (Horizon.all K) trivial (X := V)
    (fun _ _ => all j _ _) X (fun i => (e i).some)
  exact ⟨Y,⟨m⟩⟩

end

end OAI.NumberTheory.Langlands.DG.Stem.Bay
