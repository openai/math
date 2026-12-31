module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Flow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Basic

/-!
# Free seed for completion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Thicket

open Set
open scoped ENNReal

variable (E : Point) (κ : Cardinal.{0})

abbrev asSeed (X : Type) [MulAction E.M X] [Nonempty X] : Seed where
  M := E.M
  D := X
  h := E.h
  laws := {
    mono := fun _ _ _ _ => E.h_mono
    self := fun a => Stable.h_self a
    empty := fun _ => E.h_empty_right
    inter := fun a _ _ => Stable.h_inter a _ _
    union := fun _ _ _ => E.h_le.mpr (by
      rintro _ (h|h)
      · exact (E.le_h h _).trans (le_max_left ..)
      · exact (E.le_h h _).trans (le_max_right ..))
    preimage := fun _ _ f => Equivar.h_preimage f _ _
    chain := by
      intro α β _ _ A U B T a b _ _ na nb fin
      have e : E.Equivar (Seed.split (D := X) (ι := α) (κ := β)) := fun _ _ => rfl
      rw [e.h_preimage, image_preimage_eq _ (fun p => ⟨Sum.elim p.1 p.2,rfl⟩)]
      exact Stable.h_chain a b na nb T fin
  }

/-- Free action on a large enough generating set: generators for
κ, price thresholds and pairs. -/
inductive D
  | label (m : E.M) (i : κ.out)
  | mark (m : E.M) (r : ℝ≥0∞)
  | pair (m : E.M) (a b : D)

instance : Nonempty (D E κ) := ⟨.mark 1 0⟩

def D.move (m : E.M) : D E κ → D E κ
  | .label n i => .label (m*n) i
  | .mark n r => .mark (m*n) r
  | .pair n a b => .pair (m*n) a b

instance : MulAction E.M (D E κ) where
  smul := D.move E κ
  one_smul x := by change D.move E κ 1 x = x; cases x <;> simp [D.move]
  mul_smul m n x := by
    change D.move E κ _ x = D.move E κ m (D.move E κ n x)
    cases x <;> simp [D.move,mul_assoc]

abbrev free : Seed := asSeed E (D E κ)

/-- Local chart: read an element from D. -/
structure Chart (X : Type) [MulAction E.M X] where
  f : D E κ → X
  eq : E.Equivar f

variable {X : Type} [MulAction E.M X]

def Chart.ofGen (label : κ.out → X) (mark : ℝ≥0∞ → X) (pair : D E κ → D E κ → X) :
    Chart E κ X where
  f
    | .label m i => m • label i
    | .mark m r => m • mark r
    | .pair m a b => m • pair a b
  eq m x := by cases x <;> exact mul_smul ..

variable [Nonempty X]

instance : Nonempty (Chart E κ X) := ⟨.ofGen E κ Classical.ofNonempty
  Classical.ofNonempty Classical.ofNonempty⟩

theorem covers_pair (g : D E κ → D E κ → X) :
    ∃ c : Chart E κ X, ∀ a b, g a b ∈ range c.f :=
  ⟨.ofGen E κ Classical.ofNonempty Classical.ofNonempty g,fun a b => ⟨.pair 1 a b,one_smul ..⟩⟩

theorem surj (h : Cardinal.mk X ≤ κ) :
    ∃ c : Chart E κ X, Function.Surjective c.f := by
  obtain ⟨g⟩ := (Cardinal.le_def X κ.out).mp (h.trans_eq κ.mk_out.symm)
  refine ⟨.ofGen E κ (Function.invFun g) Classical.ofNonempty Classical.ofNonempty,fun x =>
    ⟨.label 1 (g x), (one_smul ..).trans (Function.leftInverse_invFun g.injective x)⟩⟩

theorem priced (A B : Set X) :
    ∃ c : Chart E κ X, E.h (c.f ⁻¹' A) (c.f ⁻¹' B) = E.h A B := by
  have (r : ℝ≥0∞) : ∃ x : X, r < E.h A B →
      x ∈ A ∧ r < E.cost {m | m • x ∈ B} := by
    by_cases h : r < E.h A B
    · obtain ⟨x,h⟩ := lt_iSup_iff.mp h
      obtain ⟨a,g⟩ := lt_iSup_iff.mp h
      exact ⟨x,fun _ => ⟨a,g⟩⟩
    · exact ⟨Classical.ofNonempty,fun g => (h g).elim⟩
  choose x hx using this
  let c := Chart.ofGen E κ Classical.ofNonempty x Classical.ofNonempty
  refine ⟨c,le_antisymm (c.eq.h_preimage_le ..) ?_⟩
  rw [c.eq.h_preimage]
  by_contra! h
  let r := E.h (c.f '' (c.f ⁻¹' A)) B
  obtain ⟨a,g⟩ := hx r h
  have e : c.f (.mark 1 r) = x r := one_smul ..
  have m : x r ∈ c.f '' (c.f ⁻¹' A) := ⟨_,mem_preimage.mpr (e.symm ▸ a),e⟩
  exact g.not_ge (E.le_h m B)

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Thicket
