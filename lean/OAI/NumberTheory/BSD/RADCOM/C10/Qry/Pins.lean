module

public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs
public import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

/-- Query matrix on anchors `I`, column indices `J` bundled in. -/
structure Pins (I : Type) where
  J : Type
  [fin : Fintype J]
  mat : QMat I J

attribute [instance] Pins.fin

variable {I I' I'' I''' : Type}

/-- Empty list of pins. -/
@[instance_reducible]
def Pins.empty (I : Type) : Pins I := ⟨Empty, 0⟩

/-- Change anchors along an embedding, padding queries by zero. -/
@[instance_reducible]
def Pins.map (P : Pins I) [Finite I] (f : I ↪ I') : Pins I' :=
  ⟨P.J, (QMat.select f).adj * P.mat⟩

/-- Bare precision after installing. -/
def Pins.base (P : Pins I) [Finite I] : HMat I := 1 - P.mat.cov

structure Pins.Legal (P : Pins I) [Finite I] (X : HMat I) : Prop where
  base_pos : P.base.PosDef
  above : ∃ Y : HMat I, P.base.mat * Y.mat = 1 ∧ (X - Y).PosDef

/-- Embedding of anchors and pins, preserving query columns by zero extension. -/
@[ext] structure PinEmb (P : Pins I) (P' : Pins I') [Finite I] where
  anc : I ↪ I'
  pin : P.J ↪ P'.J
  compat : P'.mat * (QMat.select pin).adj = (QMat.select anc).adj * P.mat

variable {P : Pins I} {P' : Pins I'} {P'' : Pins I''} {P''' : Pins I'''}

@[local simp] theorem select_emb_refl (A : Type) [Finite A] :
    QMat.select (Function.Embedding.refl A) = 1 := rfl

def Pins.mapEmb (P : Pins I) [Finite I] (f : I ↪ I') : PinEmb P (P.map f) :=
  ⟨f, .refl _, by
    change (QMat.select f).adj * P.mat * (1 : QMat P.J P.J).adj = _
    rw [QMat.adj_one, QMat.mul_one]⟩

namespace PinEmb

variable [Finite I]

/-- New columns independent on new anchors: there is `R` zero on old coordinates
reading their coefficients, expressed as `R * P'.mat` the complementary coordinate
projector. -/
def Free (e : PinEmb P P') : Prop :=
  ∃ R : QMat P'.J I', R * (QMat.select e.anc).adj = 0 ∧
    R * P'.mat = 1 - (QMat.select e.pin).adj * QMat.select e.pin

def refl (P : Pins I) : PinEmb P P := ⟨.refl _, .refl _, by simp⟩

@[simp] theorem refl_anc (P : Pins I) : (refl P).anc = .refl _ := rfl
@[simp] theorem refl_pin (P : Pins I) : (refl P).pin = .refl _ := rfl

/-- A pin-bijective embedding is free. -/
theorem free_of_surjective (e : PinEmb P P') (h : Function.Surjective e.pin) : e.Free := by
  classical
  have heu : (QMat.select e.pin).adj * QMat.select e.pin =
      QMat.diagId (Finset.univ : Finset P'.J) :=
    QMat.adj_mul_select e.pin.injective (by simp [Set.range_eq_univ.mpr h])
  have : QMat.diagId (Finset.univ : Finset P'.J) = 1 :=
    QMat.ext fun i j => by simp [QMat.one_apply]
  exact ⟨0, by simp, by rw [heu, this]; simp⟩

theorem free_refl (P : Pins I) : (refl P).Free :=
  free_of_surjective _ Function.surjective_id

variable [Finite I']

def trans (e : PinEmb P P') (f : PinEmb P' P'') : PinEmb P P'' :=
  ⟨e.anc.trans f.anc, e.pin.trans f.pin, by
    change _ * (QMat.select (f.pin ∘ e.pin)).adj = (QMat.select (f.anc ∘ e.anc)).adj * _
    rw [← QMat.select_mul, ← QMat.select_mul, QMat.adj_mul, QMat.adj_mul,
      ← QMat.mul_assoc, f.compat, QMat.mul_assoc, e.compat, QMat.mul_assoc]⟩

@[simp] theorem trans_refl (e : PinEmb P P') : e.trans (.refl P') = e := rfl
omit [Finite I'] in
@[simp] theorem refl_trans (e : PinEmb P P') : (refl P).trans e = e := rfl

theorem trans_assoc [Finite I''] (e : PinEmb P P') (f : PinEmb P' P'') (g : PinEmb P'' P''') :
    (e.trans f).trans g = e.trans (f.trans g) := rfl

@[simp] theorem trans_anc (e : PinEmb P P') (f : PinEmb P' P'') :
    (e.trans f).anc = e.anc.trans f.anc := rfl

@[simp] theorem trans_pin (e : PinEmb P P') (f : PinEmb P' P'') :
    (e.trans f).pin = e.pin.trans f.pin := rfl

theorem Free.trans {e : PinEmb P P'} {f : PinEmb P' P''} (he : e.Free) (hf : f.Free) :
    (e.trans f).Free := by
  obtain ⟨R, hR, hP⟩ := he
  obtain ⟨S, hS, hQ⟩ := hf
  let U := (QMat.select f.pin).adj
  let T := U * (R * QMat.select f.anc)
  have hA : T * (QMat.select f.anc).adj = U * R := by
    unfold T
    rw [QMat.mul_assoc, QMat.mul_assoc, QMat.select_mul_adj f.anc.injective, QMat.mul_one]
  refine ⟨T + (1 - T * P''.mat) * S, ?_, ?_⟩
  · change (_ : QMat P''.J I'') * (QMat.select (f.anc ∘ e.anc)).adj = 0
    rw [← QMat.select_mul, QMat.adj_mul, ← QMat.mul_assoc, QMat.add_mul,
      hA, QMat.mul_assoc _ S, hS, QMat.mul_zero, add_zero, QMat.mul_assoc, hR, QMat.mul_zero]
  · have hB : (1 - T * P''.mat) * U =
        U * ((QMat.select e.pin).adj * QMat.select e.pin) := by
      rw [QMat.sub_mul, QMat.one_mul, QMat.mul_assoc, f.compat, ← QMat.mul_assoc T,
        hA, QMat.mul_assoc U, hP, QMat.mul_sub, QMat.mul_one, sub_sub_cancel]
    change _ = 1 - (QMat.select (f.pin ∘ e.pin)).adj * QMat.select (f.pin ∘ e.pin)
    rw [QMat.add_mul, QMat.mul_assoc _ S, hQ, QMat.mul_sub, QMat.mul_one,
      ← add_sub_assoc, add_sub_cancel, ← QMat.mul_assoc, hB, ← QMat.select_mul, QMat.adj_mul]
    simp only [U, QMat.mul_assoc]

end PinEmb

theorem Pins.free_mapEmb [Finite I] (P : Pins I) (f : I ↪ I') : (P.mapEmb f).Free :=
  PinEmb.free_of_surjective _ Function.surjective_id

end OAI.NumberTheory.BSD.RADCOM.C10
