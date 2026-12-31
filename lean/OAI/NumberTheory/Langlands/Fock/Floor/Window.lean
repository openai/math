module

public import OAI.NumberTheory.Langlands.Fock.Dressing
public import OAI.NumberTheory.Langlands.Fock.Scalars.Scalar
public import OAI.NumberTheory.Langlands.Fock.Panel

/-!
# One finite convolution window

The positive grades available at a window are all nonempty subgrades.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock.Floor

open scoped Ac

abbrev Seat := Option Grade

def grade : Seat → Grade := fun i => i.elim ∅ id

variable (w : Grade)

def openP : Seat → Prop
  | none => True
  | some u => u.Nonempty ∧ u ⊆ w

lemma openP.grade_sub {i} (h : openP w i) : grade i ⊆ w := by
  cases i with
  | none => exact Finset.empty_subset w
  | some u => exact h.2

lemma grade_unique {i j} (h : openP w i) (k : openP w j) (e : grade i = grade j) :
    i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some u => exact (k.1.ne_empty e.symm).elim
  | some u =>
    cases j with
    | none => exact (h.1.ne_empty e).elim
    | some v => exact congrArg some e

instance : Finite (Subtype (openP w)) :=
  Finite.of_injective (fun i => (⟨_, Finset.mem_powerset.mpr (openP.grade_sub w i.property)⟩ :
    w.powerset)) (fun _ _ e => Subtype.ext (grade_unique w (Subtype.property _)
      (Subtype.property _) (congrArg Subtype.val e)))

def openM (s : Spot) : Prop := s.u ⊆ w

instance : Finite (Subtype (openM w)) := by
  let f (s : Subtype (openM w)) : w.powerset × w :=
    (⟨_, Finset.mem_powerset.mpr s.property⟩, ⟨_, s.property s.val.mem⟩)
  apply Finite.of_injective f
  rintro ⟨⟨u,b,h⟩,a⟩ ⟨⟨u',b',h'⟩,a'⟩ e
  simp only [f, Prod.mk.injEq, Subtype.mk.injEq, Sum.inr.injEq] at e
  obtain ⟨rfl,rfl⟩ := e; rfl

variable (V : Ac.{0}) (P : Grade → Ac.{0}) (M : Grade → ℕ → Ac.{0})

@[instance_reducible] def payload : Seat → Ac.{0}
  | none => V
  | some u => P u

instance [Abel V] [∀ u, Abel (P u)] : ∀ i, Abel (payload V P i)
  | none => inferInstanceAs (Abel V)
  | some u => inferInstanceAs (Abel (P u))

instance [QLinear V] [∀ u, QLinear (P u)] : ∀ i, QLinear (payload V P i)
  | none => inferInstanceAs (QLinear V)
  | some u => inferInstanceAs (QLinear (P u))

/-- Passive finite window. -/
abbrev Loft := panel (payload V P) (openP w)

/-- Active finite window. -/
abbrev Deck := panel (spotted M) (openM w)

noncomputable section

abbrev post (u) : AF (P u) (Loft w V P) := mark (payload V P) (openP w) (some u)

abbrev loftV : AF V (Loft w V P) := mark (payload V P) (openP w) none

abbrev dock (s) : AF (spotted M s) (Deck w M) := mark _ _ s

lemma post_empty (X) : IsZeroA (post w V P ∅ X) :=
  mark.out (fun h => h.1.ne_empty rfl) _

lemma loftV_exact [Abel V] [∀ u, Abel (P u)] : (loftV w V P).Exact :=
  mark.exact (P := payload V P) _

lemma post_exact [Abel V] [∀ u, Abel (P u)] (u) : (post w V P u).Exact :=
  mark.exact (P := payload V P) _

lemma dock_exact [∀ u b, Abel (M u b)] (s) : (dock w M s).Exact :=
  mark.exact _

variable {V} [Abel V] [QLinear V] (S : Scalars V)

abbrev point := loftV w V P S.one

abbrev posts := extra (point w P S) (cells (post w V P))

lemma posts_gen : Generates (posts w P S) := by
  intro p a h X
  apply mark.build a
  rintro ⟨(_|u),q⟩
  · exact S.gen _ (a.af (loftV w V P)) (fun _ => h none) _
  · exact h (some ⟨u,_⟩)

lemma dock_gen : Generates (cells (dock w M)) := by
  intro p a h X
  apply mark.build a
  exact fun i => h ⟨_,_⟩

lemma dock_basis [∀ u b, QLinear (M u b)] :
    Basis (cells (dock w M)) (Cell (dock w M)) := by
  apply Basis.of_scalar (dock_gen w M)
  rintro ⟨s,X⟩ ⟨t,Y⟩ f hf
  by_cases e : s = t
  · subst t
    obtain ⟨g,rfl⟩ := mark.full f
    exact ⟨1, _, Cell.mk _, (one_smul ..).symm⟩
  exact (hf (mark.apart e f)).elim

lemma posts_basis [∀ u, QLinear (P u)] :
    Basis (posts w P S) (Extra (point w P S) (cells (post w V P)) (Cell (post w V P))) := by
  apply Basis.of_scalar (posts_gen w P S)
  rintro (_|⟨u,X⟩) (_|⟨v,Y⟩) f hf
  · have k : ∃ g, (loftV w V P).map g = f :=
      mark.full (P := payload V P) (h := openP w) (i := none) (X := S.one) (Y := S.one) f
    obtain ⟨g,rfl⟩ := k
    obtain ⟨q,rfl⟩ := S.endo g
    exact ⟨q, _, Extra.unit, by rw [AF.map_qsmul, AF.map_aid]; rfl⟩
  · exact (hf (mark.apart (by simp) f)).elim
  · exact (hf (mark.apart (by simp) f)).elim
  · by_cases e : u = v
    · subst v
      have k : ∃ g, (post w V P u).map g = f := mark.full f
      obtain ⟨g,rfl⟩ := k
      exact ⟨1, _, Extra.pos (Cell.mk _), (one_smul ..).symm⟩
    exact (hf (mark.apart (by simpa using e) f)).elim

end
end OAI.NumberTheory.Langlands.Fock.Floor
