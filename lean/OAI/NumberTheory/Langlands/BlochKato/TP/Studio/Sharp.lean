module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Clear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Width
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Catalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pole.Basic
public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Sharp rectangular systems

Input for the signed-null rectangle theorem.
Arbitrary baseline widths and volume normalization: convenient for
reapplying after twists in any direction. Only the pairwise sharp
properties are assumed (at every spectator box).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open RR

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

instance : Fuel (Pole K) := ⟨Pole.width.toAddMonoidHom⟩

variable (K) in
structure Rectangular (E : Point) where
  A : Type
  [add : AddCommGroup A]
  [module' : Module E.R A]
  W : (ℕ →₀ Pole K) → Submodule E.R A
  t : Weight

attribute [instance] Rectangular.add Rectangular.module'

namespace Rectangular

variable {E : Point} (X : Rectangular K E)

/-- Baseline shifted by a box. -/
def weight (d : ℕ →₀ Pole K) : Weight := X.t.atBox d

theorem weight_w (d i) : (X.weight d).w i = X.t.w i + Pole.width (d i) := rfl

theorem weight_zero : X.weight 0 = X.t := X.t.atBox_zero

theorem weight_add (d a) : X.weight (d+a) = (X.weight d).atBox a := X.t.atBox_add d a

/-- Kernel for a family of tests (e.g. `X.J i j (c.Test p) d`). -/
def J (i j : ℕ) (te : Pole K → Pole K → Prop) (d : ℕ →₀ Pole K) :
    Submodule E.R X.A :=
  X.W d ⊓ ⨅ x, ⨅ y, ⨅ (_ : te x y),
    (X.W (d - Finsupp.single i x) ⊔ X.W (d - Finsupp.single j y))

theorem le_J {i j te d} {a : Submodule E.R X.A} :
    a ≤ X.J i j te d ↔ a ≤ X.W d ∧ ∀ x y, te x y →
      a ≤ X.W (d - Finsupp.single i x) ⊔ X.W (d - Finsupp.single j y) := by
  simp only [J,le_inf_iff,le_iInf_iff]

def duet (i j : ℕ) : (Bool → Pole K) →+ ℕ →₀ Pole K where
  toFun p := Finsupp.single i (p false) + Finsupp.single j (p true)
  map_zero' := by simp
  map_add' p q := by simp only [Pi.add_apply,Finsupp.single_add]; rw [add_add_add_comm]

theorem duet_def (i j : ℕ) (p : Bool → Pole K) :
    duet i j p = Finsupp.single i (p false) + Finsupp.single j (p true) := rfl

/-- Two-axis family based at `d`. -/
def plane (i j : ℕ) (d : ℕ →₀ Pole K) (p : Bool → Pole K) :=
  X.W (d + duet i j p)

theorem plane_z (c : Catalog (Profile K) (Pole K)) (i j d f p) :
    c.z (X.plane i j d) f p = X.J i j (c.Test f) (d + duet i j p) := by
  unfold Catalog.z plane J
  simp only [map_sub,duet_def, Pi.single_eq_same, Pi.single_eq_of_ne Bool.false_ne_true,
    Pi.single_eq_of_ne (Ne.symm Bool.false_ne_true), Finsupp.single_zero, add_zero, zero_add, add_sub_assoc]

/-- Bare rectangular law. -/
structure Rect : Prop where
  clear : Clear E X.A
  inf (d e) : X.W (d ⊓ e) = X.W d ⊓ X.W e
  stone (d) : E.Stone (X.W d)
  length (d) : E.length (X.W d) = ENNReal.ofReal (X.weight d).vol

/-- Sharp rectangular law at every pair (both orientations). -/
structure OK (c : Catalog (Profile K) (Pole K)) : Prop extends X.Rect where
  width : c.width = Pole.width
  sharp {i j} (ne : i ≠ j) (d : ℕ →₀ Pole K) :
    (X.weight d).w i = 0 → (X.weight d).w j = 0 →
    c.Sharp (X.plane i j d) (c.z (X.plane i j d))
      (fun U => (E.length U).toReal) ((X.weight d).coeff {i,j})

def slide (b : ℕ →₀ Pole K) : Rectangular K E where
  A := X.A
  W d := X.W (b+d)
  t := X.weight b

theorem slide_weight (b d) : (X.slide b).weight d = X.weight (b+d) :=
  (X.weight_add b d).symm

variable {X} {c : Catalog (Profile K) (Pole K)}

theorem Rect.mono (h : X.Rect) : Monotone X.W :=
  fun d e l => inf_eq_left.mp (by rw [← h.inf, inf_of_le_left l])

theorem Rect.finite (h : X.Rect) (d) : E.length (X.W d) ≠ ⊤ := by
  rw [h.length]; exact ENNReal.ofReal_ne_top

theorem Rect.slide (h : X.Rect) (b) : (X.slide b).Rect where
  clear := h.clear
  inf d e := by change X.W (b + _) = X.W _ ⊓ X.W _; rw [add_inf,h.inf]
  stone d := h.stone _
  length d := by rw [slide_weight]; exact h.length _

theorem OK.slide (h : X.OK c) (b) : (X.slide b).OK c where
  toRect := h.toRect.slide b
  width := h.width
  sharp {i j} ne d := by
    have e : (X.slide b).plane i j d = X.plane i j (b+d) := by
      funext p; exact congrArg X.W (add_assoc ..).symm
    rw [slide_weight,e]
    exact h.sharp ne _

end Rectangular

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
