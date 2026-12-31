module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips.Pile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Connection
import OAI.NumberTheory.Langlands.FiniteArrowSums

/-!
# Token-level port shift
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open Analysis.Langlands

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)
open scoped Ac NNReal
open Clips

variable {C : Ac.{0}} [Tensor C] {H : Type} [Zero H] {good : C → Prop}
variable (p : Scene C H good)
variable {L I : Type} [Finite L] [Finite I]

section Cipher
variable {A B X Y : Ports C} {J K : Type} [Finite J] [Finite K]

theorem dictionary {U : Format (H × ℝ) J} {V : Format (H × ℝ) K}
    {F : Format (H × ℝ) I} {t u x y z w s}
    (h : Cipher p.toPrice good A X U t x y) (k : Cipher p.toPrice good B Y V u z w)
    {f : L → I → Mor X.obj Y.obj} (hf : Legal good X Y F s f) :
    p.token A B (U.prod (F.prod V)) (fun i => t i.1 + (s i.2.1 + -u i.2.2))
      (fun l i => x i.1 ≫ₐ f l i.2.1 ≫ₐ w i.2.2)
    = p.token X Y F s f := by
  have hin : Legal good A X U t (fun _ : L => x) :=
    ⟨h.read.source, h.read.target, h.read.scores, fun _ => h.read.runs⟩
  have hout : Legal good Y B V (-u) (fun _ : L => w) :=
    ⟨k.write.source, k.write.target, k.write.scores, fun _ => k.write.runs⟩
  have legal := hin.seq (hf.seq hout)
  simp only [Pi.neg_apply] at legal
  refine p.probe_ext fun a => ?_
  rw [mul_comm, mul_comm _ (p.ofTrial a), Scene.ofTrial_eq, ← p.token_tensor a.legal legal,
    ← p.token_tensor a.legal hf, p.price_token (a.legal.tensor legal),
    p.price_token (a.legal.tensor hf), wExtend_inj]
  have ha := Cipher.spectator p.law a.legal.source h
  have hb := Cipher.spectator p.law a.legal.target k
  rw [← Cipher.dictionary p.law ha hb (a.legal.tensor hf).total]

  symm
  let e : a.I × J × I × K ≃ J × (a.I × I) × K :=
    ⟨fun t => (t.2.1, (t.1, t.2.2.1), t.2.2.2), fun t => (t.2.1.1, t.1, t.2.1.2, t.2.2),
     fun _ => rfl, fun _ => rfl⟩
  refine p.law.reindex (a.legal.tensor legal).total e ?_ ?_ ?_
  · simp [e, and_assoc, and_left_comm]
  · simp [e, add_assoc, add_left_comm]
  · rintro ⟨i, j, g, k⟩
    change (aid _ ⊗ₐ x j) ≫ₐ (∑ᶠ l, a.f l i ⊗ₐ f l g) ≫ₐ (aid _ ⊗ₐ w k) = _
    simp_rw [Mor.finsum_seq, Mor.seq_finsum, tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]

end Cipher

variable {A B : Bank} {X : A.Cells C} {Y : B.Cells C}
  (P : Piles A X) (Q : Piles B Y)
  (R : Piles A X) (T : Piles B Y)
  {r : A.pos → ℝ} {t : B.pos → ℝ}
  {F : Format (H × ℝ) I} {s : I → ℝ} {u : A.Weights} {v : B.Weights}

/-- Specification of switching, including the legal-process condition. -/
theorem boosted_token (h : P.Fitting p.toPrice good 0) (k : Q.Fitting p.toPrice good 0)
    (i : R.Fitting p.toPrice good u) (j : T.Fitting p.toPrice good v)
    {f : L → I → Mor P.obj Q.obj}
    (hf : Legal good (P.ports r) (Q.ports t) F s f) :
    Legal good (R.ports r) (T.ports t) F s (fun l => switch P Q R T (f l)) ∧
    p.token (P.ports r) (Q.ports t)
      ((A.pinsAt H r).prod (F.prod (B.pinsAt H t)))
      (A.charge B u v s) (fun l => stamp P.base Q.base (f l)) =
    p.token (R.ports r) (T.ports t) F s (fun l => switch P Q R T (f l)) := by
  have legal : Legal good (R.ports r) (T.ports t) F s (fun l => switch P Q R T (f l)) :=
    ⟨fun b => (i b).obj, fun b => (j b).obj, hf.scores,
     fun l g => (switch_runs ..).2 (hf.runs l g)⟩
  refine ⟨legal, ?_⟩
  rw [← dictionary p (P.cipher R p.law h i r) (Q.cipher T p.law k j t) legal]
  unfold Bank.charge
  refine congrArg _ (funext fun l => funext fun z => ?_)
  rw [switch, Mor.seq_assoc, Mor.seq_assoc, Q.out, ← Mor.seq_assoc, P.into]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
