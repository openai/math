module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadCane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysValid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysCount

/-!
# Beat data and sparse marker tables

The low expansion collects beats for each fixed ink; at the high
precision stage of the junction (ADS dstations) we also use sparse
ink sets. The latter account for the DC modulation in their beat
frequencies: thus a phase correction has high-price derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

section

variable [Request] [Design] [Forecast] [Zoom]

open scoped ZoomCalc.Tablet

namespace Params
variable (p : Params)

/-- Lower end of a range of beat widths (absolute units). -/
abbrev firstBand := p.fy (1.1 * p.b')

/-- Beat width used at redo (absolute units). -/
abbrev lastBand := p.fy (2 * p.b')

/-- Sleeve at raw exponent `r`. -/
def Misted {A : Type} [Zero A] (r : ℝ) (f : K4 → A) : Prop :=
  ∀ X, f X ≠ 0 → Price (p.fy r) (p.α * X 2)

end Params

namespace Book
variable (b : Book) (s : Stage)
variable {A T : Type} [Arcs A] [Reps A T] [Zero A] [SMul KC A]

/-- Data at fixed ink, with modulation (including DC) left out.
Sleeve exponent `r` is raw; beat width `l` absolute. -/
structure Spray (r l : ℝ) (m : Ink b.Wave) (f : Beat → K4 → A) : Prop where
  lifts : Lifts (Function.uncurry f)
  allowed (u : Beat) : f u ≠ 0 → s.Allows l u
  cane (u : Beat) : b.Cane s m (s.sound u) (f u)
  stored (u : Beat) : s.Misted r (f u)

end Book

namespace Book

/-- Sparsity of an ink table: support is covered by a small liftable set. -/
def Sparse {A : Type} [Zero A] (b : Book) (s : Stage) (h : Ink b.Wave → A) : Prop :=
  ∃ I : Set (Ink b.Wave), Lifts (· ∈ I) ∧
    (∃ r, Price (-s.fy 20) (r : K) ∧ TabBound I r) ∧ ∀ m, h m ≠ 0 → m ∈ I

end Book

namespace Speed
variable {b : Book} (v : Speed b) (s : Stage)

/-- Temporal frequency offset in redo tables. -/
def dent (m : Ink b.Wave) (u : Beat) : K :=
  v.dc m.word + s.sound u

/-- Redo marker table, allowed at all **local** inks within budget for
hard modes, but requiring the zero ink for soft. -/
structure Trellis (k : ℕ) (r : ℝ) (h : Ink b.Wave → Beat → MF) : Prop where
  lifts : Lifts (fun (q : Ink b.Wave × Beat × K4) => h q.1 q.2.1 q.2.2)
  cane (m u) : b.Cane s m (v.dent s m u) (h m u)
  stored (m u) : s.Misted r (h m u)
  support (m u) : h m u ≠ 0 →
    m.card ≤ k ∧ b.Local s m ∧ ((b.charge m.word).2 = 0 → m = 0) ∧ s.Allows s.lastBand u
  real (m u) : bar (h m u) = h m.flip (-u)
  sym (m u) : SymF (h m u)
  sparse : b.Sparse s h

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [SMul KC A]

/-- Mount low data. -/
def pour (m : Ink b.Wave) (f : Beat → K4 → A) (X : K4) : A :=
  KC.phase (v.phase s m.word (s.frame.t X)) • ∫ᶻ u, f u X ∂s.beats

/-- Mount data that already incorporate DC. -/
def pourDC (m : Ink b.Wave) (f : Beat → K4 → A) (X : K4) : A :=
  KC.phase (v.swing s m.word (s.frame.t X)) • ∫ᶻ u, f u X ∂s.beats

/-- Sum redo table. -/
def sumAll (k : ℕ) (h : Ink b.Wave → Beat → K4 → A) (X : K4) : A :=
  ∫ᶻ m, v.pourDC s m (h m) X ∂Ink.countZ b.Wave k

end Speed

/-! ## Monotonicities -/

section
variable {p : Params} {s : Stage} {b : Book} {v : Speed b} {r r' l l' : ℝ} {k k' : ℕ}
variable {A B : Type} [Zero A] [Zero B]

theorem Params.Misted.mono {f : K4 → A} (h : p.Misted r f) (hr : r' ≤ r) :
    p.Misted r' f :=
  fun X hX => (h X hX).mono (mul_le_mul_of_nonneg_left hr p.weight_pos.le)

theorem Speed.Trellis.mono {h : Ink b.Wave → Beat → MF} (H : v.Trellis s k r h)
    (hk : k ≤ k') (hr : r' ≤ r) : v.Trellis s k' r' h :=
  { H with
    stored m u := (H.stored m u).mono hr
    support m u hm := ⟨(H.support m u hm).1.trans hk, (H.support m u hm).2⟩ }

theorem Book.Sparse.mono {h : Ink b.Wave → A} {g : Ink b.Wave → B}
    (H : b.Sparse s h) (hsub : ∀ m, h m = 0 → g m = 0) : b.Sparse s g :=
  let ⟨I, hl, ht, hw⟩ := H
  ⟨I, hl, ht, fun m hm => hw m (mt (hsub m) hm)⟩

theorem Book.Spray.mono {T : Type} [Arcs A] [Reps A T] [SMul KC A]
    {m} {f : Beat → K4 → A} (h : b.Spray s r l m f)
    (hr : r' ≤ r) (hl : l ≤ l') : b.Spray s r' l' m f :=
  { h with
    stored u := (h.stored u).mono hr
    allowed u hu := ⟨(h.allowed u hu).1, (h.allowed u hu).2.mono (neg_le_neg hl)⟩ }

end

/-! ## Linearity -/

namespace Speed

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable {b : Book} (v : Speed b) (s : Stage) (k : ℕ) (m : Ink b.Wave)
variable {A B : Type}
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Module KC A]

section

variable (f g : Beat → K4 → A) (X : K4)

@[simp] theorem pour_zero : v.pour s m (fun _ _ => (0 : A)) X = 0 := by
  simp [pour]

theorem pour_add :
    v.pour s m (fun u Y => f u Y + g u Y) X =
      v.pour s m f X + v.pour s m g X := by
  simp only [pour, smul_add, integralZ_add]

theorem pour_neg :
    v.pour s m (fun u Y => - f u Y) X = - v.pour s m f X := by
  simp only [pour, smul_neg, integralZ_neg]

theorem pour_sub :
    v.pour s m (fun u Y => f u Y - g u Y) X =
      v.pour s m f X - v.pour s m g X := by
  simp only [pour, smul_sub, integralZ_sub]

variable [IsScalarTower K KC A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [Module KC B] [IsScalarTower K KC B]

theorem map_pour (L : A →ₗ[KC] B) :
    L (v.pour s m f X) = v.pour s m (fun u Y => L (f u Y)) X := by
  simp only [pour, map_smul]
  rw [← L.restrictScalars_apply K, map_integralZ]
  rfl

end

section

variable (f g : Beat → K4 → A) (X : K4)

@[simp] theorem pourDC_zero : v.pourDC s m (fun _ _ => (0 : A)) X = 0 := by
  simp [pourDC]

theorem pourDC_add :
    v.pourDC s m (fun u Y => f u Y + g u Y) X =
      v.pourDC s m f X + v.pourDC s m g X := by
  simp only [pourDC, smul_add, integralZ_add]

theorem pourDC_neg :
    v.pourDC s m (fun u Y => - f u Y) X = - v.pourDC s m f X := by
  simp only [pourDC, smul_neg, integralZ_neg]

theorem pourDC_sub :
    v.pourDC s m (fun u Y => f u Y - g u Y) X =
      v.pourDC s m f X - v.pourDC s m g X := by
  simp only [pourDC, smul_sub, integralZ_sub]

variable [IsScalarTower K KC A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [Module KC B] [IsScalarTower K KC B]

theorem map_pourDC (L : A →ₗ[KC] B) :
    L (v.pourDC s m f X) = v.pourDC s m (fun u Y => L (f u Y)) X := by
  simp only [pourDC, map_smul]
  rw [← L.restrictScalars_apply K, map_integralZ]
  rfl

end

section

variable (f g : Ink b.Wave → Beat → K4 → A) (X : K4)

@[simp] theorem sumAll_zero : v.sumAll s k (fun _ _ _ => (0 : A)) X = 0 := by
  simp [sumAll]

theorem sumAll_add :
    v.sumAll s k (fun i u Y => f i u Y + g i u Y) X =
      v.sumAll s k f X + v.sumAll s k g X := by
  simp only [sumAll, pourDC_add, integralZ_add]

theorem sumAll_neg :
    v.sumAll s k (fun i u Y => - f i u Y) X = - v.sumAll s k f X := by
  simp only [sumAll, pourDC_neg, integralZ_neg]

theorem sumAll_sub :
    v.sumAll s k (fun i u Y => f i u Y - g i u Y) X =
      v.sumAll s k f X - v.sumAll s k g X := by
  simp only [sumAll, pourDC_sub, integralZ_sub]

variable [IsScalarTower K KC A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [Module KC B] [IsScalarTower K KC B]

theorem map_sumAll (L : A →ₗ[KC] B) :
    L (v.sumAll s k f X) = v.sumAll s k (fun i u Y => L (f i u Y)) X := by
  simp only [sumAll]
  rw [← L.restrictScalars_apply K, map_integralZ]
  simp only [LinearMap.restrictScalars_apply, map_pourDC]

end

end Speed

/-! ## API for synthesis -/

namespace Speed

variable {b : Book} (v : Speed b) (s : Stage)

/-- Take off DC. -/
def rinse (m : Ink b.Wave) (f : MF) : MF :=
  fun X => KC.phase (-(v.dc m.word * s.frame.t X)) • f X

structure PourReport (m : Ink b.Wave) (f : Beat → MF) : Prop where
  uniform : UniformZ s.bandR (v.pour s m f)
  price {p : ℝ} {X} : (∀ u, Price p (f u X)) → Price (p - s.fy 1) (v.pour s m f X)
  sym : (∀ u, SymF (f u)) → SymF (v.pour s m f)
  bar : bar (v.pour s m f) = v.pour s m.flip (fun u => bar (f (-u)))

structure TrellisReport (k : ℕ) (r : ℝ) (h : Ink b.Wave → Beat → MF) : Prop where
  rinsed (m) : b.Spray s r s.lastBand m (fun u => v.rinse s m (h m u))
  lifts : Lifts (fun z : Ink b.Wave × K4 => v.pourDC s z.1 (h z.1) z.2)
  uniform : UniformZ s.bandR (v.sumAll s k h)
  real : bar (v.sumAll s k h) = v.sumAll s k h
  sym : SymF (v.sumAll s k h)
  price {p : ℝ} {X} : (∀ m u, Price p (h m u X)) → Price (p - s.fy 30) (v.sumAll s k h X)

structure Garden : Prop where
  pour {m : Ink b.Wave} {f : Beat → MF} {r l} :
    0.1 * s.w ≤ r → l ≤ s.lastBand → m.card ≤ s.shelves →
    b.Spray s r l m f → v.PourReport s m f
  trellis {k r} {h : Ink b.Wave → Beat → MF} :
    0.1 * s.w ≤ r → k ≤ s.shelves → v.Trellis s k r h → v.TrellisReport s k r h
  rinse (m : Ink b.Wave) (f : Beat → MF) :
    v.pour s m (fun u => v.rinse s m (f u)) = v.pourDC s m f
  cane_rinse {m : Ink b.Wave} {u} {f : MF} :
    m.card ≤ s.shelves → s.Allows s.lastBand u →
    (b.Cane s m (s.sound u) (v.rinse s m f) ↔ b.Cane s m (v.dent s m u) f)

end Speed

end

class TrellisTheory : Prop where
  garden [Request] [Design] [Forecast] [Zoom] {b : Book} {s : Stage} {v : Speed b} {l} :
    s.Valid → b.Valid s → v.Valid s l → l ≤ s.lastBand → v.Garden s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
