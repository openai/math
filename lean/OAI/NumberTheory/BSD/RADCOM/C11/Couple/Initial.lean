module
public import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Pi
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.WordMake
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Fine
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.AmpleFacts
public import OAI.NumberTheory.BSD.RADCOM.C11.World.SamplePlanes
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.WordMetric
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeEmbed

/-!
# Initial word families

From array power actions, integral on words,
and letter gauge isometries.
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet WordEnd C11EC AG

variable {C : Sheet} [C.Tensor] [C.Linear KB] {W : C.Ob}
variable {I J : Type}
  [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]

namespace PiData

variable {P : PiData W}

private def pull {A B : Type} (e : B → A) : (A → KB) →ₐ[KB] (B → KB) where
  toFun a := a ∘ e
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private def rows (h : P.power.Functorial) (I : Type)
    [Fintype I] [DecidableEq I] [Nonempty I] : RowActor P.point I where
  A := (I → P.Ω) → KB
  ff := Space.FF.spec_pi (fun _ => LR.of KB KB)
  act := P.power.acts I
  row i := pull (fun w => w i)
  single := by
    intro _ i a
    change (P.power.acts I _).arr = (P.power.act a).arr
    let e : Unit ≃ I := ⟨fun _ => i, fun _ => (), fun _ => rfl,
      fun _ => Subsingleton.elim ..⟩
    have k := h.rename e (fun w => (a : P.Ω → KB) (w ()))
    rw [W.wordRename_unique e, h.unary] at k
    rw [Arr.id_comp (P.power.acts I _).on.tgt,
      Arr.comp_id ((P.power.act a).on.src.trans (W.word_unique I).symm)] at k
    exact k

private def maps (h : P.power.Functorial) (e : I → J)
    (f : (W.word I).End →ₐ[KB] (W.word J).End)
    (hf : ∀ a, P.power.acts J (fun w => a (w ∘ e)) = f (P.power.acts I a)) :
    (rows h I).Map (rows h J) e f where
  φ := pull (fun w => w ∘ e)
  act a := hf a
  row _ := AlgHom.ext fun _ => rfl

private def wordActor [C.Compatible KB] (h : P.power.Functorial) : WordActor P.point where
  rows := rows h
  rename e := maps h _ _ fun a => (renameAlg_iff KB e).mpr (h.rename e a)
  left e := maps h _ _ fun a => (leftAlg_iff KB e).mpr (h.left e a)
  right e := maps h _ _ fun a => (rightAlg_iff KB e).mpr (h.right e a)

theorem Valid.plane {β : Beta} {s : Sample C β} {P : PiData s.W}
    (p : P.Valid s.raw.words) : P.Valid s.plane.words where
  functorial := p.functorial
  integral := {
    letter x a := by rw [s.plane_words_letter]; exact p.integral.letter _ _
    word x a := by rw [s.plane_words]; exact p.integral.word _ _ }
  iso x t := by rw [s.plane_words_letter]; exact p.iso _ _

namespace Valid
variable [C.Ab] [C.Rectangle] [C.Length] [Chart.FreeTheory]
variable {U : Type} {w : Words W U} (p : P.Valid w) (hw : w.Law)
include p hw

theorem integral_point (x : U) :
    P.point.Integral (w.letter x).free W.familyBase :=
  fun a => (hw.law_letter x).embed_integral.mpr (p.integral.letter x a)

variable [AmpleFacts]

theorem fine (x : U) : P.point.Fine (w.letter x) :=
  GaugeOp.fine_of_integral (hw.law_letter x) (AmpleFacts.presentable _)
    (p.integral_point hw x) (fun t => (p.iso x t).toIntegral)

theorem extend [C.Compatible KB] :
    ∃ Q : WordOps W, Q.Extends P.point ∧ Q.Valid w ∧ Q.Integral w := by
  let r := wordActor p.functorial
  have int : r.ops.Integral w := by
    intro I _ _ _ x a
    exact (hw.law x).embed_integral.mpr (p.integral.word x a)
  refine ⟨r.ops, r.extends_ops, WordOps.valid_of_fine ?_, int⟩
  intro I _ _ _ x
  refine GaugeOp.fine_of_integral (hw.law x) (AmpleFacts.presentable _) (int x) ?_
  intro t
  change (w.chart x).Integral _ _ ((r.rows I).point.arrow t)
  rw [RowActor.arrow]
  exact hw.diag_integral fun i => (p.iso (x i) _).toIntegral

end Valid
end PiData
end OAI.NumberTheory.BSD.RADCOM.C11
