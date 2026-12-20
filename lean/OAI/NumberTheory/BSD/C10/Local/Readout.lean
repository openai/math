module

public import OAI.NumberTheory.BSD.C10.Local.Sites
public import OAI.NumberTheory.BSD.C05.Sep.PermCost
public import OAI.NumberTheory.BSD.C11.B.QDegree

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR
variable {C M : Stage} {pos row : Type}

/-- Intersection length of copies with row-wise permuted copies. -/
def permLen [Finite row] {b : row → C.Obj}
    {col : Type} [Finite col] (σ : row → Equiv.Perm col)
    (U V : (C.pi b).Cut) : ℝ :=
  len (Cut.pi (fun _ : col => U) ⊓ (ctrlReindex b σ).hom.map (Cut.pi (fun _ => V)))

variable [M.Full] [Fintype row]
variable [C.Tensor] [C.Full] [Fintype pos]

structure Readout (s : Sites C) (L : Letter C pos row) (b : row → M.Obj) where
  read : L.Family s → (M.pi b).Cut
  read_bot : read ⊥ = ⊥
  read_top : read ⊤ = ⊤
  read_inf {U V} : L.Adm s U → L.Adm s V → read (U ⊓ V) = read U ⊓ read V
  read_sup {U V} : L.Adm s U → L.Adm s V → read (U ⊔ V) = read U ⊔ read V
  read_mask (S : Set row) :
    read (fun θ => (sectors (L.rowObj s θ)).mask S) = (sectors b).mask S
  len_read {U} (h : L.Adm s U) :
    len (read U) = s.noise.E (fun θ => len (U θ)) / L.mass s
  permLen_read {U V} (h : L.Adm s U) (h' : L.Adm s V)
      {col : Type} [Finite col] (σ : row → Equiv.Perm col) :
    permLen σ (read U) (read V) = s.noise.E (fun θ => permLen σ (U θ) (V θ)) / L.mass s

def Letter.der (L : Letter C pos row) (s : Sites C) (i : pos × Bool) (U : L.Family s) : ℝ :=
  s.noise.D i (fun θ => len (U θ)) / L.mass s

namespace Readout

variable {s : Sites C} {L : Letter C pos row} {b : row → M.Obj}
variable (R : Readout s L b)

attribute [simp] read_bot read_top

lemma read_mono {U V} (h : L.Adm s U) (h' : L.Adm s V) (hle : U ≤ V) :
    R.read U ≤ R.read V := by
  rw [← inf_eq_left, ← R.read_inf h h', inf_eq_left.mpr hle]

variable [M.Tensor] (g : M.Obj)

def padded (U : L.Family s) : ((M.pi b) ⊗ₒ g).Cut := R.read U |>.tens ⊤

structure Estimates (D : QDegree (pos × Bool) ((M.pi b) ⊗ₒ g).Cut) : Prop where
  reg {U} (h : L.Adm s U) : D.reg (R.padded g U)
  diag (i) {U} (h : L.Adm s U) :
    L.der s i U - L.der s i ⊤ * len (R.read U) ≤ (D.d (R.padded g U)).diag i

end Readout
end OAI.NumberTheory.BSD.C10
