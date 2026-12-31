module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Query.CBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC.CountableEC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Along
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BackWire

/-! A limiting passage fixing the query -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty

open scoped Ac
open Bundle

variable {R : Arith} (q : Query R)

open Filter

theorem Query.loop [LimitsAPI] [DiagonalAPI] {Λ} (h : EC R Λ) :
    ∃ (p : Passage UFrame.omega (fun _ => R) R)
      (a : Bridge p (fun _ => q.P) q.P) (b : Bridge p (fun _ => q.W) q.W),
      (a.tensor b).Cut (fun _ => q.X) q.X := by
  let := h.full
  obtain ⟨_, _, _, l, m, d, F, _⟩ := h.exists_loop UFrame.omega
  apply (eventually_const (f := F.l)).mp
  let B := q.P.tensor q.W
  filter_upwards [F.isoC q.P.obj, F.isoC q.W.obj, F.isoC B.obj,
    F.mulC q.P.obj q.W.obj, F.round_square B, F.round_cut q.X] with r ep ew eb mu square fix
  let D := d.passAlong r.toMap r.strong (reg_of_coherent R)
  refine ⟨_, (D.bridge q.P).via ep.iso, (D.bridge q.W).via ew.iso, ?_⟩
  have mul : ((m.seq r.toMap).tc.mul q.P.obj q.W.obj).trans eb.iso =
      ep.iso.tensor ew.iso := by
    apply IsoA.ext
    rwa [← Mor.seq_assoc] at mu
  have g := (D.cut (q.P.tensor q.W) q.X).via (D := B) eb.iso
  rw [eb.iso_hom, square, fix, D.tensor, Bridge.via_via, mul] at g
  rw [← Bridge.via_tensor]
  exact g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty
