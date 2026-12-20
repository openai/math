module
public import OAI.NumberTheory.BSD.C10.Twins.Device.Mask
public import OAI.NumberTheory.BSD.C10.Scan.Tens
public import OAI.NumberTheory.BSD.C10.Mold.Direct

/-!
# Combining masks

We keep the shifts verbatim for copies, even in the case of zero copies.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Mask

open ShaFiniteness Stage

variable {G : PhaseGroup} {I : Type}
variable {D : Deck G} {X Y : I → D.A.N.Obj}
variable (K : Mask D X) (L : Mask D Y)
variable (κ : Type) [Finite κ]

def tens : Mask D (fun i => X i ⊗ₒ Y i) :=
  fun i j => (K i j).tens (L i j)

@[simp] theorem tens_apply (i j) : K.tens L i j = (K i j).tens (L i j) := rfl

def copies : Mask D (fun i => D.A.N.pi (fun _ : κ => X i)) :=
  fun i j => (K i j).copies κ

@[simp] theorem copies_apply (i j) : K.copies κ i j = (K i j).copies κ := rfl

namespace Good

variable {K L} (h : K.Good)
include h

theorem tens (h' : L.Good) : (K.tens L).Good :=
  fun i j => (h i j).tens (h' i j)

theorem copies : (K.copies κ).Good :=
  fun i j => (h i j).copies _

theorem tr_tens (h' : L.Good) (z) :
    (K.tens L).tr z = (K.tr z).tens (L.tr z) :=
  ext fun i j => (h i j).tr_tens (h' i j) _

theorem tr_copies (z) :
    (K.copies κ).tr z = (K.tr z).copies κ :=
  ext fun i j => (h i j).tr_copies ..

end Good
end OAI.NumberTheory.BSD.C10.Mask
