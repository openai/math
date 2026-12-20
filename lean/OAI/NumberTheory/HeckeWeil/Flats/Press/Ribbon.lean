module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Index

/-! Tape for variable-width payloads.

Given widths `w` and an injective layout of their bits in scratch, produce a `Tape` of
assignments (`page w`); `tape_get` reads a value using the `w i` bits there.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Ribbon

/-- Recode bits as bounded number. -/
def codec (n : ℕ) : Bits n ≃ Fin (2 ^ n) :=
  Fintype.equivOfCardEq (by simp [Bits])

/-- Read number from first `n` bits. -/
def parse (n : ℕ) (f : ℕ → Bool) := (codec n (fun i => f i.val)).val

lemma parse_eq (n : ℕ) {f g} (h : ∀ i < n, f i = g i) : parse n f = parse n g :=
  congrArg (fun x => (codec n x).val) (funext fun i => h _ i.isLt)

variable {I : Type} [Fintype I] (w : I → ℕ)

/-- Bit vectors correspond to assignments. -/
def pack : ((Σ i, Fin (w i)) → Bool) ≃ ↥(page w) where
  toFun bits :=
    ⟨fun i => (codec _ (fun j => bits ⟨i, j⟩)).val, mem_page.mpr fun _ => Fin.isLt _⟩
  invFun p r := (codec _).symm ⟨p.1 r.1, mem_page.mp p.2 _⟩ r.2
  left_inv bits := by funext r; simp
  right_inv p := Subtype.ext (funext fun i => congrArg Fin.val
    ((codec _).apply_symm_apply ⟨p.1 i, mem_page.mp p.2 _⟩))

variable {c : Scale} (loc : I → ℕ → SiteBit c)

/-- Distinct scratch bit per payload bit. -/
def Injective : Prop :=
  ∀ i j, ∀ a < w i, ∀ b < w j, loc i a = loc j b → i = j ∧ a = b

/-- Tape of assignments using bit layout. -/
def tape (inj : Injective w loc) : Tape c ↥(page w) where
  I := Σ i, Fin (w i)
  project := pack w
  loc := {
    toFun r := loc r.1 r.2
    inj' := by
      rintro ⟨i, a⟩ ⟨j, b⟩ e
      obtain ⟨rfl, h⟩ := inj i j _ a.isLt _ b.isLt e
      rw [Fin.ext h]
  }

variable (inj : Injective w loc)

lemma tape_fee : (tape w loc inj).fee = ∑ i, w i := by simp [tape, Tape.fee]

lemma tape_get (u) (i) : ((tape w loc inj).get u).val i =
    parse (w i) (fun a => u (loc i a).1 (loc i a).2) := rfl

end OAI.NumberTheory.HeckeWeil.Flats.Press.Ribbon
