module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width

/-!
# Mixed domains

On a finite set `m` of marker variables and a disjoint finite set
`u` of auxiliary or unrestricted variables, `mixedDom m u tail`
allows arbitrary cross and unrestricted blocks but requires the
marker block to be strictly above the given lower bound `tail`
(projected to `m`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

def mixedDom (m u : Finset ℕ) (tail : HMat ℕ) : Set (HMat ℕ) :=
  {W | W.Width (m ∪ u) ∧ (W-tail).PosDefOn m}

theorem mem_mixedDom {m u : Finset ℕ} {tail W : HMat ℕ} :
    W ∈ mixedDom m u tail ↔ W.Width (m ∪ u) ∧ (W-tail).PosDefOn m := Iff.rfl

variable {ι : Type*} [Fintype ι]

/-- A diagonal collection of widths. -/
def diagWidth (y : ι → ℕ) (a : ι → ℚ) : HMat ℕ :=
  ∑ i, a i • (QMat.unitRow (y i)).sq

/-- The same width collection with centers t, pairing each marker y with
an auxiliary mark r. -/
def centerWidth (y r : ι → ℕ) (a t : ι → ℚ) : HMat ℕ :=
  ∑ i, a i • (QMat.unitRow (y i) - t i • QMat.unitRow (r i)).sq

@[simp] theorem centerWidth_zero (y r : ι → ℕ) (a : ι → ℚ) :
    centerWidth y r a 0 = diagWidth y a := by simp [centerWidth, diagWidth]

namespace C13

/-- Coordinate names for the simultaneous translation. -/
structure Marks (d : ℕ) where
  /-- Vertical markers. -/
  Y : Fin d → ℕ
  /-- Horizontal markers. -/
  Z : Fin d → ℕ
  /-- Vertical auxiliary. -/
  vl : ℕ
  /-- Reference quartets. -/
  mu : Fin d → Fin 4 → ℕ

namespace Marks

variable {d : ℕ} (M : Marks d)

/-- Distinguished elements of the reference quartets. -/
def vr (i : Fin d) : ℕ := M.mu i 0

def Ys : Finset ℕ := Finset.univ.image M.Y
def Zs : Finset ℕ := Finset.univ.image M.Z
def refs : Finset ℕ := Finset.univ.image (Function.uncurry M.mu)
def markers : Finset ℕ := M.Ys ∪ M.Zs
def free : Finset ℕ := {M.vl} ∪ M.refs
def all : Finset ℕ := M.markers ∪ M.free

/-- Distinct marks of color E. -/
structure Valid : Prop where
  y : Function.Injective M.Y
  z : Function.Injective M.Z
  yz : Disjoint M.Ys M.Zs
  mu : Function.Injective (Function.uncurry M.mu)
  notMem : M.vl ∉ M.refs
  disjoint : Disjoint M.markers M.free
  color : ∀ j ∈ M.all, color j = .E

def diag (a w : Fin d → ℚ) : HMat ℕ :=
  diagWidth M.Y a + diagWidth M.Z w

def center (a w t : Fin d → ℚ) : HMat ℕ :=
  centerWidth M.Y (fun _ => M.vl) a t + centerWidth M.Z M.vr w t

@[simp] theorem center_zero (a w : Fin d → ℚ) :
    M.center a w 0 = M.diag a w := by simp [center, diag]

def tail (ta tw : ℚ) : HMat ℕ := M.diag (fun _ => ta) (fun _ => tw)

def dom (ta tw : ℚ) : Set (HMat ℕ) :=
  mixedDom M.markers M.free (M.tail ta tw)

end Marks
end C13
end OAI.NumberTheory.BSD.RADCOM
