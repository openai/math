module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Page
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Power
public import OAI.NumberTheory.HeckeWeil.G.Stage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Stage

open OAI.NumberTheory.BSD.RADCOM.BookData Information

variable {P : Type} {ν : P → ℝ} (T : Stage ν)

/-- Pages and permutation gates for every power of a distinguished register. -/
structure Pages where
  bit : T.F
  perm {n} : Equiv.Perm (Wire n) → (powReg bit n ⟶ᵍ powReg bit n)
  perm_refl (n) :
    perm (Equiv.refl (Wire n)) = T.F.id _
  perm_trans {n} (g f : Equiv.Perm (Wire n)) :
    perm (g.trans f) = perm g ≫ᵍ perm f
  perm_par {n m k} (h : n + m = k) (g : Equiv.Perm (Wire n)) (f : Equiv.Perm (Wire m)) :
    perm (Wire.par h g f) =
      (powGlue bit n m k h)⁻¹ᵍ ≫ᵍ perm g ⊠ᵍ perm f ≫ᵍ powGlue bit n m k h
  perm_swap {n m k} (h : n + m = k) (h' : m + n = k) :
    perm (Wire.swap h h') =
      (powGlue bit n m k h)⁻¹ᵍ ≫ᵍ T.F.swap _ _ ≫ᵍ powGlue bit m n k h'
  page (n) : Page (Wire n) (T.X (powReg bit n)) (fun x => T.h x = 0)
  perm_read {n} {α : Type} (g : Equiv.Perm (Wire n)) {f : Wire n → α} (hf : Uniform f) :
    perm g ▷ᵍ (page n).read (f ∘ g) = (page n).read f
  read_pad {n m k} {α : Type} (h : n + m = k) {f : Wire n → α} (hf : Uniform f) :
    (page k).read (Wire.pad h f) = powGlue bit n m k h ▷ᵍ ((page n).read f ⊗ᵍ 0)

def Paged : Prop := Nonempty T.Pages

end OAI.NumberTheory.HeckeWeil.G.Stage
