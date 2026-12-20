module

public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import OAI.NumberTheory.BSD.C06.XP.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

/-- Induction on a Bool-indexed family to reduce to one presented by two values.
Useful e.g. to prove a property by `rfl` on the latter. -/
@[elab_as_elim]
def boolCases {α : Bool → Sort*} {motive : (∀ i, α i) → Sort*}
    (mk : ∀ a b, motive (Bool.rec a b)) (x : ∀ i, α i) : motive x :=
  have e : Bool.rec (x false) (x true) = x := funext (by rintro (_|_) <;> rfl)
  e ▸ mk _ _

open ShaFiniteness Stage AG

namespace AG.Line.Setup

variable {ι : Type} {P : ι → Type} {X : ι → Space} {Y : Space}

/-- Pull back all factor pencils. -/
def combine (p : ∀ i, Hom Y (X i)) (s : ∀ i, Setup (X i) (P i)) :
    Setup Y (Sigma P) where
  d z := ((s z.1).d z.2).pull (p z.1)
  pen z := ((s z.1).pen z.2).pull (p z.1)

variable {X₁ X₂ : Space} {P₁ P₂ : Type}

/-- Binary version of `combine`. -/
def combine₂ (p : Hom Y X₁) (q : Hom Y X₂) (s : Setup X₁ P₁) (t : Setup X₂ P₂) :
    Setup Y (Sigma (Bool.rec P₁ P₂)) :=
  combine (X := Bool.rec X₁ X₂) (Bool.rec p q) (Bool.rec s t)

theorem good_combine_bool {P : Bool → Type} {X : Bool → Space}
    (p : ∀ i, Hom Y (X i)) (s : ∀ i, Setup (X i) (P i)) :
    (combine p s).Good ↔ (combine₂ (p false) (p true) (s false) (s true)).Good := by
  cases X using boolCases
  cases P using boolCases
  cases p using boolCases
  cases s using boolCases
  exact Iff.rfl

end AG.Line.Setup

namespace LexMod

variable {ι : Type} [Finite ι] {X : ι → Space} {Y X₁ X₂ : Space}

section

variable (K : Type) [CommRing K] [∀ i, Over K (X i)] [Over K Y]

structure ProductOK (p : ∀ i, AG.Hom Y (X i)) : Prop where
  kunneth : HomKunneth K p
  setups : ∃ (P : ι → Type) (s : ∀ i, Line.Setup (X i) (P i)),
    (∀ i, (s i).Good) ∧ (Line.Setup.combine p s).Good

def ProductOK₂ [Over K X₁] [Over K X₂] (p : AG.Hom Y X₁) (q : AG.Hom Y X₂) : Prop :=
  letI : ∀ i, Over K (Bool.rec X₁ X₂ i) := Bool.rec ‹_› ‹_›
  ProductOK (X := Bool.rec X₁ X₂) K (Bool.rec p q)

theorem productOK_bool {X : Bool → Space} [o : ∀ i, Over K (X i)]
    (p : ∀ i, AG.Hom Y (X i)) :
    ProductOK K p ↔ ProductOK₂ K (p false) (p true) := by
  cases X using boolCases
  cases o using boolCases
  cases p using boolCases
  exact Iff.rfl

end

section

variable (p : ∀ i, AG.Hom Y (X i))

abbrev splitVB (U : ∀ i, VB (X i)) := VB.prodTensor fun i => (U i).pull (p i)

abbrev splitHom {U V : ∀ i, VB (X i)} (f : ∀ i, U i ⟶ᵥ V i) :
    splitVB p U ⟶ᵥ splitVB p V :=
  VB.Hom.prodTensor fun i => (f i).pull (p i)

structure SplitCogen : Prop where
  embed (W : VB Y) :
    ∃ U, ∃ (n : ℕ) (f : W ⟶ᵥ VB.pi (fun _ : Fin n => splitVB p U)), f.Inj

structure SplitDense : Prop extends SplitCogen p where
  induction {U V} (P : (splitVB p U ⟶ᵥ splitVB p V) → Prop)
    (pure : ∀ f, P (splitHom p f))
    (add : ∀ a b, P a → P b → P (a + b)) (a) : P a

end

section

variable {T : LexChart} {C : Stage}
variable (p : ∀ i, AG.Hom T.X (X i)) (G H : LexMod T C)

structure DenseFor : Prop extends SplitCogen p where
  natural {U V}
    (u : G.on (splitVB p U) ⟶ₒ H.on (splitVB p U))
    (v : G.on (splitVB p V) ⟶ₒ H.on (splitVB p V))
    (pure : ∀ f, v ∘ₒ G.hom (splitHom p f) = H.hom (splitHom p f) ∘ₒ u)
    (a) : v ∘ₒ G.hom a = H.hom a ∘ₒ u

variable {p G H}

theorem SplitDense.denseFor (h : SplitDense p) : DenseFor p G H where
  toSplitCogen := h.toSplitCogen
  natural u v pure := h.induction _ pure fun a b ha hb => by
    rw [hom_add, hom_add, Obj.Hom.comp_add, Obj.Hom.add_comp, ha, hb]

end

section

variable (p : AG.Hom Y X₁) (q : AG.Hom Y X₂)

abbrev splitVB₂ (U : VB X₁) (V : VB X₂) := (U.pull p).tensor (V.pull q)

abbrev splitHom₂ {U U' : VB X₁} {V V' : VB X₂} (f : U ⟶ᵥ U') (g : V ⟶ᵥ V') :
    splitVB₂ p q U V ⟶ᵥ splitVB₂ p q U' V' := (f.pull p).tensor (g.pull q)

structure SplitCogen₂ : Prop where
  embed (W : VB Y) :
    ∃ U V, ∃ (n : ℕ) (f : W ⟶ᵥ VB.pi (fun _ : Fin n => splitVB₂ p q U V)), f.Inj

structure SplitDense₂ : Prop extends SplitCogen₂ p q where
  induction {U U' V V'} (P : (splitVB₂ p q U V ⟶ᵥ splitVB₂ p q U' V') → Prop)
    (pure : ∀ f g, P (splitHom₂ p q f g))
    (add : ∀ a b, P a → P b → P (a + b)) (a) : P a

end

end LexMod
end OAI.NumberTheory.BSD
