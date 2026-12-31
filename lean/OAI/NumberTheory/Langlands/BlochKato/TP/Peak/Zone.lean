module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Signal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Book

/-! Auxiliary sets of allowable signals for maintaining scene legality. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

structure Zone (A R : Type) [Ring A] where
  good : Signal A R → Prop
  positive : ∀ {f}, good f → f.coeff 0 = 0
  commute : ∀ {f g}, good f → good g → Commute f g
  var : ∀ i, good (X i)
  neg : ∀ {f}, good f → good (-f)
  sub : ∀ {f g}, good f → good g → good (f-g)

variable {S T : Scene ι A R} {Z : Zone A R}

namespace Zone

structure OK (Z : Zone A R) (S : Scene ι A R) : Prop where
  fin : S.Finite
  mem : ∀ ⦃t⦄, t ∈ S → Z.good t.1

/-- Double centralizer. -/
theorem exists_zone (hs : Legal S) (fin : S.Finite) : ∃ Z : Zone A R, Z.OK S := by
  let good (f : Signal A R) := (∀ g, (∀ t ∈ S, Commute t.1 g) → Commute f g) ∧ f.coeff 0 = 0
  have old (t) (ht : t ∈ S) : good t.1 := ⟨fun _ h => h t ht, hs.positive t ht⟩
  have comm {f g} (hf : good f) (hg : good g) : Commute f g :=
    hf.1 g fun t ht => (hg.1 _ fun u hu => hs.commute _ hu _ ht).symm
  let Z : Zone A R := {
    good := good
    positive h := h.2
    commute := comm
    var i := ⟨fun _ _ => central_X i _,positive_X i⟩
    neg h := ⟨fun _ k => (h.1 _ k).neg_left,by simp [h.2]⟩
    sub h l := ⟨fun _ k => (h.1 _ k).sub_left (l.1 _ k),by simp [h.2,l.2]⟩
  }
  exact ⟨Z,fin,old⟩

namespace OK

theorem legal (h : Z.OK S) : Legal S where
  positive _ ht := Z.positive (h.mem ht)
  commute _ ht _ hu := Z.commute (h.mem ht) (h.mem hu)

theorem subset (h : Z.OK S) (k : T ⊆ S) : Z.OK T :=
  ⟨h.fin.subset k, fun _ ht => h.mem (k ht)⟩

theorem empty : Z.OK (∅ : Scene ι A R) :=
  ⟨Set.finite_empty, fun _ => False.elim⟩

theorem union (h : Z.OK S) (k : Z.OK T) : Z.OK (S ∪ T) :=
  ⟨h.fin.union k.fin, fun _ ht => ht.elim (fun a => h.mem a) (fun a => k.mem a)⟩

theorem insert (h : Z.OK S) (d : Offer ι) {f} (hf : Z.good f) :
    Z.OK (insert (f,d) S) := by
  refine ⟨h.fin.insert _,?_⟩
  rintro _ (rfl|ht)
  · exact hf
  · exact h.mem ht

theorem taps (B : Book ι) {f} (hf : Z.good f) : Z.OK (B.taps f) := by
  refine ⟨B.finite _,?_⟩; rintro _ ⟨_,rfl⟩; exact hf

theorem book (h : Z.OK S) (B : Book ι) {f} (hf : Z.good f) : Z.OK (S ∪ B.taps f) :=
  h.union (.taps B hf)

end OK
end Zone

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
