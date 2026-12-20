module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Law
import OAI.NumberTheory.BSD.RADCOM.Cat.Basic

/-!
# Elementary PP term API
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

variable {s : Kit} {I I' I'' : Type} [Fintype I] [Fintype I'] [Fintype I'']
  {P R Q : Pins I} {P' : Pins I'} {P'' : Pins I''}
  {Y Z : s.N.Ob} {f : s.N.Arr}

namespace Term

theorem eval_map (U : Term s P Y) (c : Ctx P) (hf : f :ₒ Y ⟶ Z) :
    (U.map Z f).eval c = ((c.board s).id * f).map (U.eval c) := by
  change ((c.board s).id * (Z.id ⊚ f ⊚ Y.id)).map (U.eval c) = _
  rw [Arr.comp_id hf.src, Arr.id_comp hf.tgt]

theorem eval_comap (U : Term s P Y) (c : Ctx P) (hf : f :ₒ Z ⟶ Y) :
    (U.comap Z f).eval c = c.core s * Z.full ⊓ ((c.board s).id * f).comap (U.eval c) := by
  change _ ⊓ ((c.board s).id * (Y.id ⊚ f ⊚ Z.id)).comap (U.eval c) = _
  rw [Arr.comp_id hf.src, Arr.id_comp hf.tgt]

@[simp] theorem lift_refl (U : Term s P Y) : U.lift (.refl P) = U := rfl

theorem lift_lift (e : PinEmb P P') (f : PinEmb P' P'') (U : Term s P Y) :
    (U.lift e).lift f = U.lift (e.trans f) := rfl

@[simp] theorem lift_bot (e : PinEmb P P') : (⊥ : Term s P Y).lift e = ⊥ := rfl

@[simp] theorem lift_top (e : PinEmb P P') : (⊤ : Term s P Y).lift e = ⊤ := rfl

@[simp] theorem lift_inf (e : PinEmb P P') (U V : Term s P Y) :
    (U ⊓ V).lift e = U.lift e ⊓ V.lift e := rfl

@[simp] theorem lift_sup (e : PinEmb P P') (U V : Term s P Y) :
    (U ⊔ V).lift e = U.lift e ⊔ V.lift e := rfl

@[simp] theorem lift_extCut (e : PinEmb P P') (u) :
    (extCut s P Y u).lift e = extCut s P' Y u := rfl

@[simp] theorem lift_amp (e : PinEmb P P') (U : Term s P Y) :
    (U.amp Z).lift e = (U.lift e).amp Z := rfl

@[simp] theorem lift_cast (e : PinEmb P P') (U : Term s P Y) (h : Y = Z) :
    (U.cast h).lift e = (U.lift e).cast h := rfl

@[simp] theorem lift_map (e : PinEmb P P') (U : Term s P Y) :
    (U.map Z f).lift e = (U.lift e).map Z f := rfl

@[simp] theorem lift_comap (e : PinEmb P P') (U : Term s P Y) :
    (U.comap Z f).lift e = (U.lift e).comap Z f := rfl

/-- Left-amplification. -/
def lamp (U : Term s P Y) (W : s.N.Ob) : Term s P (W * Y) :=
  (U.amp W).map _ (Y.swap W)

section Exit

/-- Image via a joint pin exit, making the target external. -/
def exit (U : Term s Q Y) (t : PinSplit P R Q) (α : R.J ↪ ℕ) (W : s.N.Ob) (p : s.N.Arr) :
    Term s P (W * Y) :=
  (U.demote t α).map _ (p * Y.id)

/-- Kernel on U of a joint pin exit. -/
def ker (U : Term s Q Y) (t : PinSplit P R Q) (α : R.J ↪ ℕ) (p : s.N.Arr) :
    Term s Q Y :=
  U ⊓ t.promote α ((⊥ : Term s P (p.tgt * Y)).comap _ (p * Y.id))

theorem ker_le (U : Term s Q Y) (t : PinSplit P R Q) (α : R.J ↪ ℕ) (p : s.N.Arr) :
    U.ker t α p ≤ U := inf_le_left

end Exit

end Term

namespace PinSplit.Pair

variable [s.PPLaw] {t : PinSplit P R Q} {α : R.J ↪ ℕ} {c : Ctx P} {d : Ctx Q}

theorem eval_exit (j : t.Pair α c d) (U : Term s Q Y)
    (hf : f :ₒ s.plate R (pinTint α) ⟶ Z) :
    (U.exit t α Z f).eval c = ((c.board s).id * f * Y.id).map (U.eval d) := by
  rw [Term.exit, Term.eval_map _ _ ?_, j.eval_demote, mul_assoc]
  constructor
  · rw [Tensor.src_mul, hf.src]; rfl
  · rw [Tensor.tgt_mul, hf.tgt]; rfl

theorem eval_ker (j : t.Pair α c d) (U : Term s Q Y)
    (hf : f.src = s.plate R (pinTint α)) :
    (U.ker t α f).eval d = U.eval d ⊓ ((c.board s).id * f * Y.id).ker := by
  have h := (U.demote t α).eval_le c
  rw [j.eval_demote] at h
  rw [Term.ker, Term.eval_inf, j.eval_promote, Term.eval_comap _ _ ?_, Term.eval_bot,
    mul_assoc, inf_comm (_ ⊓ _) (d.core s * Y.full), ← inf_assoc,
    inf_eq_left.mpr (U.eval_le d), ← inf_assoc, inf_eq_left.mpr h]
  · rfl
  · constructor
    · rw [Tensor.src_mul, hf]; rfl
    · rw [Tensor.tgt_mul]; rfl

end PinSplit.Pair

end OAI.NumberTheory.BSD.RADCOM.C10
