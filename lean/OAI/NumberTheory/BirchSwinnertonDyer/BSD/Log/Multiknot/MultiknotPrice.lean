module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Multiknot.Multiknot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPBatch

/-!

# Multiknot prices

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Multiknot
open CategoryTheory

variable {R : Type*} [Ring R] {I : Type} {L : Plot R} {b : Budget I}

private lemma either {m n : I → Shape} {x y z : CMat R m n}
    (hx : L.Good b x) (hy : L.Good b y) (h : ∀ i, z i = x i ∨ z i = y i) :
    L.Good b z := by
  let A (t : Bool) := {i | z i = (cond t x y) i}
  apply Plot.Good.cover A
  · intro i
    rcases h i with l|r
    · exact ⟨true,l⟩
    · exact ⟨false,r⟩
  · rintro (_|_)
    · exact (hy.comp _).congr (fun i => Eq.symm i.property)
    · exact (hx.comp _).congr (fun i => Eq.symm i.property)

variable {ι : Type}

lemma good_ply {X Y : I → Raw R} {u : ∀ i, Y i ⟶ Y i}
    (hx : L.Good b (VP.pmatrix X)) (hu : L.Good b (VP.matrices u)) :
    L.Good b (VP.pmatrix (fun i => ply (X i) (u i))) := by
  have g := hx.kron hu
  refine either g (.zero g.row g.col) (fun i => ?_)
  change (weave _ _).matrix = _ ∨ (weave _ _).matrix = _
  unfold weave
  split
  · exact .inl rfl
  · exact .inr rfl

private lemma sigma [Finite ι] {X : (Σ _ : I, ι) → Raw R}
    (h : ∀ j, L.Good b (VP.pmatrix (fun i => X ⟨i,j⟩))) :
    L.Good (b.comp Sigma.fst) (VP.pmatrix X) := by
  let A (j : ι) := {p : Σ _ : I, ι | p.2 = j}
  apply Plot.Good.cover A (fun p => ⟨_,rfl⟩)
  intro j
  have e : (Subtype.val : A j → _) = (fun i => ⟨i.val.1,j⟩) :=
    funext (fun ⟨⟨i,k⟩,hk⟩ => by change k = j at hk; subst k; rfl)
  rw [e]
  exact (h j).comp (fun i : A j => i.val.1)

variable [Fintype ι] [DecidableEq ι] {X : I → ι → Raw R} {Y : I → Raw R}
variable {e : ∀ i, ι → (Y i ⟶ Y i)}

lemma good_sum
    (hx : ∀ j, L.Good b (VP.pmatrix (fun i => X i j)))
    (hu : ∀ j, L.Good b (VP.matrices (fun i => e i j))) :
    L.Good b (VP.pmatrix (fun i => sum (X i) (e i))) :=
  (sigma (X := fun p : Σ _ : I, ι => ply (X p.1 p.2) (e p.1 p.2))
      (fun j => good_ply (hx j) (hu j))).diag (Budget.Fits.const b _)

lemma tame_blade (h : L.Good b (VP.pmatrix (fun i => sum (X i) (e i)))) (j : ι) :
    Knot.Tame L b (fun i => blade (X i) (e i) j) := by
  have d : b.Fits (fun i => (X i j).shape * (Y i).shape) := by
    apply h.row.of_le
    intro i
    exact Fintype.card_le_of_injective (fun x => ⟨j,x⟩) (by intro x y h; cases h; rfl)
  exact ⟨.test h.row d (fun r u v => h.entry_reindex r .rfl u (fun k => ⟨j,v k⟩)),
    .test d h.col (fun r u v => h.entry_reindex r .rfl (fun k => ⟨j,u k⟩) v)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Multiknot
