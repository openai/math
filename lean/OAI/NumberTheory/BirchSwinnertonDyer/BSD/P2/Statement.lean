module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wire.Marker
public import OAI.NumberTheory.BirchSwinnertonDyer.OnRect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.EntropyLaw


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory SharedCat

structure Joint (u : Factorial) where
  C : Type 1
  [cat : SmallCategory C]
  [ab : Abelian C]
  [lin : Linear ℚ C]
  [tensor : MonoidalCategory C]
  [sym : SymmetricCategory C]
  [exact_tensor : TensorExact C]
  [length : Length C]
  [mult : Length.Multiplicative C]
  [complete : Length.Complete C]

  W : Wire C
  standard : W.Standard

  admits : Pencil → Prop
  /-- The additional flags. Indexed by *all* slots, not just admitted
  pencils (can use trivial flags in irrelevant slots). -/
  j (p : Pole) : JetIndex → Score (Subobject (W.obj p))
  restricts : W.Restricts j
  nonneg (p) (i : JetIndex) : 0 ≤ j p i
  upper (p) (i : JetIndex) : j p i ≤ Score.const i.1.a

  displays {ι : Type} [Finite ι] (s : ι ↪ PencilSlot) :
    (∀ i, admits (s i).P) → ∀ p,
      W.Displays (fun i => (s i).P) p (fun i x => j p ⟨s i, x⟩)
        u (fun i => (s i).a) 1

  entropy {ι : Type} [Finite ι] [Nonempty ι] (R : ι → Pole) :
    EntropyLaw (W.onRect j R)

namespace Joint

attribute [instance] cat ab lin tensor sym exact_tensor length mult complete


variable {u : Factorial} (J : Joint u)

/-- Threshold readout. -/
noncomputable abbrev marks {ι : Type} (s : ι → PencilSlot) (p : Pole) :=
  J.W.mark (fun i => (s i).P) p (fun i x => J.j p ⟨s i, x⟩)

lemma law {ι : Type} [Finite ι] (s : ι ↪ PencilSlot)
    (h : ∀ i, J.admits (s i).P) (p)
    (e : Term (Marker (fun i => (s i).P))) (t) :
    size ((e.eval (J.marks s p)).level t) =
      reference u (fun i => (s i).P) (fun i => (s i).a) p.width e t :=
  (J.displays s h p e t).trans (one_mul _)

end Joint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
