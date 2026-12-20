module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Plant
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Shape

/-!
# Combining origins

For each layout we have seed slots (tuple of multiplicity indices). We take
an equivariant product of the one-atom seeds; respecting multiplication of
these slot sets. This gives new origins.

We define the **core** physical coordinate system (without assignments):
row A × seed slots. With A later playing the role of a spine, it will
receive physical displays of logical points, with the seed slots explicitly
separated off.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR C02 Mark Exp Layout

section

/-- Realize a given row permutation. -/
def realize {F : Frame} [Full F] (A B : F) (f : ∀ ω, F.L A ω ≃ F.L B ω) :
    A ⟶ᵍ B :=
  (Full.realize A B f).choose

lemma eval_realize {F : Frame} [Full F] (A B : F) (f : ∀ ω, F.L A ω ≃ F.L B ω)
    (ω) : F.eval (realize A B f) ω = f ω :=
  (Full.realize A B f).choose_spec ω

end

variable {F : Frame} [Copies F] {τ : Type}

abbrev nursery (F : Frame) [Copies F] (D : τ → Slots) (L : Layout τ) :
    Mark.frame F τ :=
  F.copy (seeds D L) ⌢ₘ L

abbrev core (D : τ → Slots) (A : F) (L : Layout τ) : Mark.frame F τ :=
  (A ▣ F.copy (seeds D L)) ⌢ₘ L

def swingRow (F : Frame) [Copies F] (D : τ → Slots) {L M} (h : Hom L M) :
    F.copy (seeds D L) ⟶ᵍ F.copy (seeds D M) :=
  F.perm _ _ (carry D h)

def joinRow (F : Frame) [Copies F] (D : τ → Slots) (L M : Layout τ) :
    F.copy (seeds D L) ▣ F.copy (seeds D M) ⟶ᵍ F.copy (seeds D (L ++ₗ M)) :=
  F.fuse _ _ ≫ᵍ F.perm _ _ (Layout.pack L M (fun t => D t))

def swing (F : Frame) [Copies F] (D : τ → Slots) {L M} (h : Hom L M) :
    nursery F D L ⟶ᵍ nursery F D M :=
  (swingRow F D h, h)

def merge (F : Frame) [Copies F] (D : τ → Slots) (L M : Layout τ) :
    nursery F D L ▣ nursery F D M ⟶ᵍ nursery F D (L ++ₗ M) :=
  (joinRow F D L M, .refl _)

def coreGate (D : τ → Slots) {A B : F} {L M}
    (g : A ⟶ᵍ B) (h : Hom L M) :
    core D A L ⟶ᵍ core D B M :=
  (g ⊠ᵍ swingRow F D h, h)

def coreZip (D : τ → Slots) (A B : F) (L M : Layout τ) :
    core D A L ▣ core D B M ⟶ᵍ core D (A ▣ B) (L ++ₗ M) :=
  (F.shuffle .. ≫ᵍ F.id _ ⊠ᵍ joinRow F D L M, .refl _)

def coreArray (D : τ → Slots) (I : Slots) (A : F) (L : Layout τ) :
    core D (F.copy I ▣ A) L ⟶ᵍ (I ▤ core D A L) :=
  (F.assoc .., .refl _)

/-- The expanded register displaying a leaf. -/
@[instance_reducible] def twig (F : Frame) [Copies F] (D : τ → Slots) (t : τ) :
    Exp.frame F D :=
  have : Subsingleton (assignments (.one t)) :=
    ⟨fun _ _ => Hom.ext _ _ fun _ => Subsingleton.elim _ _⟩
  let e : Words D (.one t) ≃ D t :=
    { toFun := fun x => x ()
      invFun := fun a _ => a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ⟨F.unit, some (.one t), F.unit, F.copy (D t) ▣ F.unit,
    .decorated (Encoding.unit _ _)
      (fun ω => (Equiv.prodComm ..).trans <|
        ((e.trans (F.write _ ω)).prodCongr (Equiv.refl _)).trans F.pack)⟩

variable [Full F] {D : τ → Slots}

/-- Physical display register. -/
abbrev face (X : Exp.frame F D) : Mark.frame F τ :=
  X.phys ⌢ₘ X.lay

abbrev heart (X : Exp.frame F D) := core D X.spine X.lay

/-- Identify core and physical. -/
def fit (X : Exp.frame F D) : heart X ⟶ᵍ face X :=
  (realize _ _ (fun ω =>
    F.pack.symm.trans
      (((Equiv.refl _).prodCongr (F.write _ ω).symm).trans (X.place ω))), .refl _)

variable {σ : Type 1} {S : Signals F}

structure Grove (r : σ → Meter S τ) (D : τ → Slots) where
  y (L : Layout τ) : Family r (nursery F D L)
  capped (L a) : Capped (y L a)
  empty (a) : y .empty a = 0
  twist {L M} (h : Hom L M) (a) : swing F D h ▷ᵍ y L a = y M a
  join (L M a) : merge F D L M ▷ᵍ (y L a ⊗ᵍ y M a) = y (L ++ₗ M) a

variable {r : σ → Meter S τ}

/-- Desired origin in each physical display. -/
def Grove.apex (g : Grove r D) (X : Exp.frame F D) : Family r (face X) :=
  fun a => fit X ▷ᵍ paste (A := X.spine) 0 (g.y X.lay a)

class Combining : Prop where
  combine {F : Frame} [Copies F] [Full F] {S : Signals F}
    {τ : Type} {σ : Type 1} {r : σ → Meter S τ}
    (k : Fixed r) (D : τ → Slots) (seed : ∀ t, Family r (leaf F D t))
    (hf : ∀ t, k.has (seed t)) (hc : ∀ t a, Capped (seed t a)) :
    ∃ g : Grove r D, (∀ L, k.has (g.y L)) ∧ ∀ t, g.apex (twig F D t) = seed t

end OAI.NumberTheory.BSD.RADCOM.Enlarge
