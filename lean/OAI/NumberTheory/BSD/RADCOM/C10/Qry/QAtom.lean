module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Term

/-!
# Singleton atom over a desk
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
variable {I : Type}

theorem Ind.clean_atom (v : Ind I) (k : ℕ) : (v.atom k).Clean :=
  fun j => Empty.elim j

namespace Desk

variable (d : Desk)

/-- One individual, querying over a desk. -/
@[instance_reducible]
def qatom (v : Ind d.I) (k : ℕ) : Atom d.I :=
  { v.atom k with spr := d.P, tint := pinTint d.paint }

def qatomJoint [Finite I] (f : I ↪ d.I) (v : Ind I) (k : ℕ) :
    d.Joint f (v.atom k) (d.qatom (v.map f) k) where
  desk := {
    spr := .refl _
    ind := show Empty ↪ Unit from Function.Embedding.ofIsEmpty
    cols := (PinEmb.refl d.P).compat
    verts x := Empty.elim x
    edges x := Empty.elim x }
  atomEmb := {
    spr := show Empty ↪ d.P.J from Function.Embedding.ofIsEmpty
    ind := .refl _
    cols := QMat.ext fun _ j => Empty.elim j
    verts _ := rfl
    edges _ _ := rfl }
  desk_colors := ⟨fun _ => rfl, fun x => Empty.elim x⟩
  atom_colors := ⟨fun x => Empty.elim x, fun _ => rfl⟩
  split := by
    constructor
    · exact fun _ j => Empty.elim j
    · exact fun j => Or.inl ⟨j, rfl⟩
  surj := Function.surjective_id

end Desk

namespace Kit

variable (s : Kit)

theorem panel_indAtom [Fintype I] (v : Ind I) (k : ℕ) :
    s.panel (v.atom k) = s.full v k := by
  have : IsEmpty (v.atom k).spr.J := inferInstanceAs (IsEmpty Empty)
  have : Unique (v.atom k).K := inferInstanceAs (Unique Unit)
  rw [panel, plate, pinWindows, Finset.univ_eq_empty, Finset.ten_empty, one_mul,
    tray, Finset.univ_unique, Finset.ten_singleton]
  rfl

theorem board_qatom (d : Desk) (v : Ind d.I) (k : ℕ) :
    s.board d.shade (d.qatom v k) = d.board s * s.full v k := by
  have h : s.tray d.atom = 1 := by
    have : IsEmpty d.atom.K := inferInstanceAs (IsEmpty Empty)
    rw [tray, Finset.univ_eq_empty, Finset.ten_empty]
  have : Unique (d.qatom v k).K := inferInstanceAs (Unique Unit)
  rw [board, Desk.board, board, panel, panel, h, mul_one, tray, Finset.univ_unique,
    Finset.ten_singleton, ← mul_assoc]
  rfl

end Kit
end OAI.NumberTheory.BSD.RADCOM.C10
