module

public import OAI.NumberTheory.BSD.C10.Stage.Region
public import OAI.NumberTheory.BSD.C10.Stage.Floor
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open Function
open scoped Quaternion Matrix Topology

/-- Location constant on each auxiliary group support. -/
def PConfig.Split (p : PConfig) {α : Type*} (loc : p.A → α) : Prop :=
  ∀ i j k, loc (p.cfg.auxEmb i j) = loc (p.cfg.auxEmb i k)

variable {I : Idx} {Ω : Sample}

/-- A stage. -/
structure XStage (I : Idx) (Ω : Sample) where
  p : PConfig
  /-- Variation coefficient. -/
  B : Matrix p.A I ℍ
  /-- Covariance at zero. -/
  X : Ω → QHerm p.A
  cont : Continuous X
  ok : ∀ x, p.OK (X x)

namespace XStage

variable (s t : XStage I Ω)

abbrev A := s.p.A
abbrev cfg := s.p.cfg

/-- Covariance at parameter Z. -/
def varX (Z : QHerm I) (x : Ω) : QHerm s.A :=
  s.X x + Z.cong s.B

def Legal (Z : QHerm I) : Prop :=
  ∀ x, s.p.OK (s.varX Z x)

/-- Embedding into a stage. -/
@[ext] structure Emb where
  emb : s.p.Emb t.p
  B : t.B.submatrix emb.anc id = s.B
  X : ∀ x, (t.X x).submatrix emb.anc = s.X x

/-- Splitting constraint on a stage. -/
structure Split (R : Region I Ω) (loc : s.A → R.Index) : Prop where
  split : s.p.Split loc
  B : R.Mat loc R.site (fun _ => s.B)
  X : R.Herm loc s.X

theorem split_whole (loc : s.A → Unit) : s.Split (.whole I Ω) loc :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, .whole, .whole⟩

attribute [fun_prop] XStage.cont

@[fun_prop] theorem continuous_varX :
    Continuous (fun p : QHerm I × Ω => s.varX p.1 p.2) := by
  unfold varX
  fun_prop

@[fun_prop] theorem continuous_varX_right (Z : QHerm I) :
    Continuous (s.varX Z) :=
  s.cont.add continuous_const

@[simp] theorem varX_zero (x : Ω) : s.varX 0 x = s.X x := by
  simp [varX]

theorem varX_add (Z W : QHerm I) (x : Ω) :
    s.varX (Z + W) x = s.varX Z x + W.cong s.B := by
  rw [varX, QHerm.cong_add, ← add_assoc]; rfl

theorem varX_mono {Z W : QHerm I} (h : Z ≤ W) (x : Ω) :
    s.varX Z x ≤ s.varX W x :=
  add_le_add le_rfl (QHerm.cong_le h _)

@[simp] theorem legal_zero : s.Legal 0 := by
  intro x
  simpa only [varX_zero] using s.ok x

theorem Legal.mono {s : XStage I Ω} {Z W} (h : s.Legal Z) (e : Z ≤ W) : s.Legal W :=
  fun x => (h x).mono (s.varX_mono e x)

theorem legal_of_nonneg {Z} (h : 0 ≤ Z) : s.Legal Z :=
  s.legal_zero.mono h

theorem Legal.eventually {s : XStage I Ω} {Z} (h : s.Legal Z) :
    ∀ᶠ W in 𝓝 Z, s.Legal W :=
  Ω.eventually_all_nhds (P := fun W x => s.p.OK (s.varX W x)) fun x =>
    (s.continuous_varX.tendsto (Z, x)).eventually (h x).eventually

theorem isOpen_legal : IsOpen {Z | s.Legal Z} :=
  isOpen_iff_mem_nhds.mpr fun _ h => Legal.eventually h

/-- Shift the parameter origin. -/
@[implicit_reducible] def shift (Z : QHerm I) (h : s.Legal Z) : XStage I Ω where
  p := s.p
  B := s.B
  X := s.varX Z
  cont := s.continuous_varX_right Z
  ok := h

section
variable (Z : QHerm I) (h : s.Legal Z)

@[simp] theorem shift_p : (s.shift Z h).p = s.p := rfl
@[simp] theorem shift_B : (s.shift Z h).B = s.B := rfl
@[simp] theorem shift_X : (s.shift Z h).X = s.varX Z := rfl

theorem shift_varX (W : QHerm I) (x : Ω) :
    (s.shift Z h).varX W x = s.varX (Z + W) x :=
  (s.varX_add Z W x).symm

theorem shift_legal (W : QHerm I) :
    (s.shift Z h).Legal W ↔ s.Legal (Z + W) := by
  simp only [Legal, shift_varX, shift_p]

end

namespace Emb

def refl : s.Emb s where
  emb := .id _
  B := rfl
  X _ := rfl

@[simp] theorem refl_emb : (refl s).emb = .id _ := rfl

variable {s t} {u v : XStage I Ω}

abbrev hom (f : s.Emb t) := f.emb.hom
abbrev anc (f : s.Emb t) := f.emb.anc

def trans (f : s.Emb t) (g : t.Emb u) : s.Emb u where
  emb := f.emb.trans g.emb
  B := by
    rw [← f.B, ← g.B]; rfl
  X x := by
    rw [← f.X, ← g.X]; rfl

@[simp] theorem trans_emb (f : s.Emb t) (g : t.Emb u) :
    (f.trans g).emb = f.emb.trans g.emb := rfl

@[simp] theorem refl_hom (s : XStage I Ω) : (refl s).hom = s.cfg.id := rfl
@[simp] theorem refl_anc (s : XStage I Ω) : (refl s).anc = .refl _ := rfl

@[simp] theorem trans_hom (f : s.Emb t) (g : t.Emb u) :
    (f.trans g).hom = f.hom.trans g.hom := rfl
@[simp] theorem trans_anc (f : s.Emb t) (g : t.Emb u) :
    (f.trans g).anc = f.anc.trans g.anc := rfl

@[simp] theorem refl_trans (f : s.Emb t) : (refl s).trans f = f := rfl
@[simp] theorem trans_refl (f : s.Emb t) : f.trans (refl t) = f := rfl

theorem trans_assoc (f : s.Emb t) (g : t.Emb u) (h : u.Emb v) :
    (f.trans g).trans h = f.trans (g.trans h) := rfl

theorem varX (f : s.Emb t) (Z : QHerm I) (x : Ω) :
    (t.varX Z x).submatrix f.anc = s.varX Z x := by
  unfold XStage.varX
  rw [← f.B, ← f.X]
  rfl

theorem legal (f : s.Emb t) {Z} (h : t.Legal Z) :
    s.Legal Z := by
  intro x
  rw [← f.varX]
  exact f.emb.ok_submatrix (h x)

def shift (f : s.Emb t) (Z) (h : t.Legal Z) :
    (s.shift Z (f.legal h)).Emb (t.shift Z h) where
  emb := f.emb
  B := f.B
  X := f.varX Z

@[simp] theorem shift_emb (f : s.Emb t) (Z) (h : t.Legal Z) :
    (f.shift Z h).emb = f.emb := rfl
@[simp] theorem shift_hom (f : s.Emb t) (Z) (h : t.Legal Z) :
    (f.shift Z h).hom = f.hom := rfl
@[simp] theorem shift_anc (f : s.Emb t) (Z) (h : t.Legal Z) :
    (f.shift Z h).anc = f.anc := rfl

end Emb
end XStage
end OAI.NumberTheory.BSD.C10
