module

public import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.DepthBasic
public import OAI.NumberTheory.Langlands.DepthCuts
public import OAI.NumberTheory.Langlands.AcBasic

/-!
# A window category

Full abelian subcategory killed at a fixed depth; inherits measure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Depths

open scoped Ac

variable (C : Ac) [Abel C] [Depths C] (w : ℝ)

def winFull : FullSub C where
  mem := Killed w
  zero := killed_zero w
  add := Killed.bip

instance : (winFull C w).Stable :=
  FullSub.stable_of_chosen _
    (fun _ h _ ↦ Killed.sub h _)
    (fun _ _ h ↦ Killed.quot h _)

def Win : Ac := (winFull C w).cat

namespace Win

instance : Abel (Win C w) :=
  inferInstanceAs (Abel (winFull C w).cat)

instance [QLinear C] : QLinear (Win C w) :=
  inferInstanceAs (QLinear (winFull C w).cat)

variable {C w}

def incl : AF (Win C w) C := (winFull C w).incl

theorem killed (X : Win C w) : Killed w (incl X) := X.2

variable (C w)

theorem incl_exact : (incl (C := C) (w := w)).Exact :=
  (winFull C w).incl_exact

theorem incl_full : (incl (C := C) (w := w)).Full :=
  (winFull C w).incl_full

theorem incl_faithful : (incl (C := C) (w := w)).Faithful :=
  (winFull C w).incl_faithful


instance [Measured C] : Measured (Win C w) where
  len := {
    toFun := fun X ↦ len C (incl X)
    zero := (len C).zero
    add := fun h ↦ (len C).add ((incl_exact _ _) h)
    nonneg := fun _ ↦ (len C).nonneg _
  }
  faithful X := len_faithful C (incl X)

variable {C w} {X Y : Win C w}

theorem incl_len [Measured C] (X : Win C w) :
    len _ (incl X) = len _ X := rfl

def liftMap (f : Mor (incl X) (incl Y)) : Mor X Y := f

def liftIso (e : IsoA (incl X) (incl Y)) : IsoA X Y :=
  ⟨liftMap e.hom, liftMap e.inv, e.hom_inv, e.inv_hom⟩

@[simp]
theorem incl_liftMap (f : Mor (incl X) (incl Y)) : incl.map (liftMap f) = f := rfl

@[simp]
theorem incl_liftIso_hom (e : IsoA (incl X) (incl Y)) :
    incl.map (liftIso e).hom = e.hom := rfl

variable {A : Ac}

def lift (F : AF A C) (h : ∀ X, Killed w (F X)) : AF A (Win C w) :=
  (winFull C w).lift F h

@[simp]
theorem lift_incl (F : AF A C) (h : ∀ X, Killed w (F X)) :
    (lift F h).seq incl = F := rfl


theorem lift_exact [Abel A] {F : AF A C} (h : ∀ X, Killed w (F X))
    (he : F.Exact) : (lift F h).Exact := by
  intro _ _ _ _ _ hS
  exact ⟨(he hS).monic, (he hS).exact, (he hS).epic⟩

variable {w' : ℝ}

def widen (h : w ≤ w') : AF (Win C w) (Win C w') :=
  lift incl fun X ↦ (killed X).mono h

variable (C) (h : w ≤ w')

@[simp]
theorem widen_incl : (widen (C := C) h).seq incl = incl := rfl

theorem widen_exact : (widen (C := C) h).Exact :=
  lift_exact _ (incl_exact _ _)

theorem widen_full : (widen (C := C) h).Full :=
  fun _ _ f ↦ ⟨f, rfl⟩

theorem widen_faithful : (widen (C := C) h).Faithful :=
  fun _ _ _ _ hf ↦ hf

variable {C}

theorem widen_len [Measured C] (X : Win C w) :
    len _ (widen h X) = len _ X := rfl

end Win

end OAI.NumberTheory.Langlands.Depths
