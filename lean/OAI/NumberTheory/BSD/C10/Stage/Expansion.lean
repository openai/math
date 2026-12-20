module

public import OAI.NumberTheory.BSD.C10.Stage.Power
public import OAI.NumberTheory.BSD.C10.Query.Fresh

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.XStage
open scoped Quaternion Matrix

variable {I : Idx} {Ω : Sample}

/-- Expansion of a stage by a clean array of fresh probes. -/
structure Expansion (s : XStage I Ω) (D : Idx) (R : Matrix I D ℍ)
    (T : Matrix D I ℍ) (b : ℝ) where
  stage : XStage I Ω
  emb : s.Emb stage
  fresh : D ↪ stage.A
  clean : emb.emb.Fresh fresh
  B : stage.B.submatrix fresh id = T
  cross : ∀ x, (stage.X x).off emb.anc fresh = s.B * R
  diag : ∀ x, (stage.X x).submatrix fresh = b • 1

namespace Expansion

variable {b : ℝ}

section
variable {D : Idx} {R : Matrix I D ℍ} {T : Matrix D I ℍ}
variable {s t : XStage I Ω} (e : s.Expansion D R T b)

lemma varX_cross (Z : QHerm I) (x : Ω) :
    (e.stage.varX Z x).off e.emb.anc e.fresh = s.B * (R + Z.m * Tᴴ) := by
  change (e.stage.X x).off e.emb.anc e.fresh
    + (e.stage.B.submatrix e.emb.anc id) * Z.m * (e.stage.B.submatrix e.fresh id)ᴴ = _
  rw [e.cross, e.emb.B, e.B, Matrix.mul_assoc, Matrix.mul_add]

lemma varX_diag (Z : QHerm I) (x : Ω) :
    (e.stage.varX Z x).submatrix e.fresh = b • 1 + Z.cong T := by
  change (e.stage.X x).submatrix e.fresh + Z.cong (e.stage.B.submatrix e.fresh id) = _
  rw [e.diag, e.B]

@[implicit_reducible]
def pre (f : t.Emb s) : t.Expansion D R T b where
  stage := e.stage
  emb := f.trans e.emb
  fresh := e.fresh
  clean := e.clean.pre _
  B := e.B
  cross x := by
    rw [← f.B]
    exact congrArg (Matrix.submatrix · f.anc id) (e.cross x)
  diag := e.diag

@[implicit_reducible]
def push (f : e.stage.Emb t) : s.Expansion D R T b where
  stage := t
  emb := e.emb.trans f
  fresh := e.fresh.trans f.anc
  clean := e.clean.post _
  B := (congrArg (Matrix.submatrix · e.fresh id) f.B).trans e.B
  cross x := by
    rw [← e.cross x, ← f.X]
    rfl
  diag x := (congrArg (QHerm.submatrix · e.fresh) (f.X x)).trans (e.diag x)

lemma pre_stage (f : t.Emb s) : (e.pre f).stage = e.stage := rfl
lemma pre_emb (f : t.Emb s) : (e.pre f).emb = f.trans e.emb := rfl
lemma pre_fresh (f : t.Emb s) : (e.pre f).fresh = e.fresh := rfl

lemma push_stage (f : e.stage.Emb t) : (e.push f).stage = t := rfl
lemma push_emb (f : e.stage.Emb t) : (e.push f).emb = e.emb.trans f := rfl
lemma push_fresh (f : e.stage.Emb t) :
    (e.push f).fresh = e.fresh.trans f.anc := rfl

end

section
variable {s : XStage I Ω} (e : s.Expansion I 1 0 b)

lemma cross_one (x : Ω) :
    (e.stage.X x).off e.emb.anc e.fresh = s.B := by
  rw [e.cross, Matrix.mul_one]

lemma varX_cross_one (Z : QHerm I) (x : Ω) :
    (e.stage.varX Z x).off e.emb.anc e.fresh = s.B := by
  simp [varX_cross]

lemma varX_diag_of_zero (Z : QHerm I) (x : Ω) :
    (e.stage.varX Z x).submatrix e.fresh = b • 1 := by
  rw [varX_diag, add_eq_left]
  apply QHerm.ext
  simp [QHerm.cong]

end

section
variable {s : XStage .unit Ω} (e : s.Expansion .unit 1 0 b)

/-- Expand every letter by one fresh probe. -/
@[implicit_reducible]
def pow (I : Idx) : (s.pow I).Expansion I 1 0 b where
  stage := e.stage.pow I
  emb := e.emb.pow I
  fresh := ⟨fun i => (i, e.fresh ()), fun _ _ h => congrArg Prod.fst h⟩
  clean := {
    apart := fun _ j h => e.clean.apart () j.2 (congrArg Prod.snd h)
    aux := fun _ j k h => e.clean.aux () j.2 k (congrArg Prod.snd h)
  }
  B := by
    apply Matrix.ext
    intro i j
    change (e.stage.pow I).B (i, e.fresh ()) j = 0
    have h : e.stage.B (e.fresh ()) () = 0 :=
      congrArg (fun m => m () ()) e.B
    rw [pow_B_apply, h, ite_self]
  cross x := by
    rw [Matrix.mul_one]
    apply Matrix.ext
    rintro ⟨i,u⟩ j
    change ((e.stage.pow I).X x).m (i, e.emb.anc u) (j, e.fresh ()) = _
    rw [pow_X_apply, pow_B_apply, ← e.cross_one (x i)]
    rfl
  diag x := by
    apply QHerm.ext
    apply Matrix.ext
    intro i j
    change ((e.stage.pow I).X x).m (i, e.fresh ()) (j, e.fresh ()) =
      b • (1 : Matrix I I ℍ) i j
    have h : (e.stage.X (x i)).m (e.fresh ()) (e.fresh ()) =
        b • (1 : Matrix Unit Unit ℍ) () () :=
      congrArg (fun m => m.m () ()) (e.diag (x i))
    simp [pow_X_apply, h, Matrix.one_apply, smul_ite]

lemma pow_stage : (e.pow I).stage = e.stage.pow I := rfl
lemma pow_emb : (e.pow I).emb = e.emb.pow I := rfl
lemma pow_fresh (i : I) : (e.pow I).fresh i = (i, e.fresh ()) := rfl

end

end Expansion
end OAI.NumberTheory.BSD.C10.XStage
