module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Palette
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports

/-!
# Support of generated predicates

And rotation lemmas for permutation and passive extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

variable {S : Space} {P : Palette S} {a b c : Shape} {I J : Ivl S} {X Y R : Cut S}

open _root_.Filter

theorem smul_rot (g : Sym) (X : Cut S) : g • rot X = rot (g • X) := by
  obtain ⟨a,e,p,rfl⟩ := X.exists_place
  rw [rot,rot,rekey_place,smul_place,smul_place,rekey_place]
  congr 1
  apply Frame.ext
  intro i
  change Key.rename g (spin (e i)) = spin (Key.rename g (e i))
  generalize e i = k
  cases k using Key.cases
  · rename_i k; cases k using Key.cases <;> rfl
  · rfl

theorem rot_inf (X Y : Cut S) : rot (X ⊓ Y) = rot X ⊓ rot Y := rekey_inf ..

theorem gap_rot (X Y : Cut S) : (rot X).gap (rot Y) = X.gap Y := by
  rw [rot,rot,Cut.gap,Cut.gap, ← rekey_inf, rk_rekey, rk_rekey]

private theorem rekey_id (X : Cut S) : X.rekey (Function.Embedding.refl _) = X := by
  obtain ⟨a,e,p,rfl⟩ := X.exists_place
  rw [rekey_place]
  rfl

theorem rot_tensor (X : Cut S) (b : Y.Bare) :
    rot (X ⊗ᵤ Y) = rot X ⊗ᵤ Y := by
  rw [rot,rot,rekey_tensor_of spinEmb (Function.Embedding.refl _) _ X.in_keys b,
    rekey_id]
  exact fun k _ _ hl => spinEmb_add k hl


/-- A bare base product and a common local support. -/
structure Bound (P : Palette S) (s : Set Wire) : Prop where
  bare : P.base.Bare
  loc : Local s
  base : Supports s P.base
  seed {X : Cut S} : P.seed X → Supports s X

variable {s : Set Wire}

theorem Bound.arr (p : Bound P s) (a : Shape) : Supports s (P.arr a) := by
  induction a with
  | one => exact p.base
  | join a b h k => exact h.prodI k

theorem Bound.gen (p : Bound P s) (x : Gen P a X) : Supports s X := by
  induction x with
  | seed x => exact p.seed x
  | lo a => exact (p.arr a).loK
  | hi a => exact (p.arr a).hiK
  | sup _ _ h k => exact h.supK k
  | inf _ _ h k => exact h.infK k
  | prod _ _ h k => exact h.prodK k
  | ident a => exact (p.arr a).identK
  | rev _ h => exact h.revK
  | dom _ h => exact h.domK
  | rotate _ h => exact h.map rot fun g => (smul_rot ..).symm
  | limit _ hl h =>
    intro g hg
    exact (isClosed_eq (Cut.isometry_smul g).continuous continuous_id).mem_of_tendsto hl
      (.of_forall fun n => h n g hg)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
