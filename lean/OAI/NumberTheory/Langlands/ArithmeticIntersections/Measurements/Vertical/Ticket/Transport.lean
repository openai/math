module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ticket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.FullBlend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-!
# Moving and blending ticket prices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N M L : Type} [Finite L]

namespace Ticket

variable [Process] [Helpers] {c : LocalScene p N} {t : ℝ} {f : L → M} {m : ℕ}

lemma blend [Nontrivial N] (z : Ticket c t f m)
    {ι : Type} [Finite ι] (w : Weight ι) (b : ι → ℝ) :
    c.D.Blend w (z.price (w.bary b)) (fun i => z.price (b i)) :=
  (blend_bill_full w b _ z.good z.live.isOpen).shift (w.bary_const _).symm

variable [Finite M] (e : Equiv.Perm Var)

private lemma bill_transport {K : Kit c.s p N M} (hK : K.Good) :
    bill c (((K.shift t).pull f).rename e) .one =
      (c.D.vert t (bill c K .one)).pull f := by
  have h1 := bill_rename (c := c) ((hK.shift t).pull f) Stamp.legal_one e
  rw [show (Stamp.one : Stamp c.s p N L).rename e = .one from by
    simp [Stamp.rename,Stamp.one]] at h1
  have h2 := bill_vertical (c := c) hK Stamp.legal_one t
  rw [Stamp.vertical,Stamp.move_one,Stamp.retime_nil rfl] at h2
  rw [h1,← h2]
  simpa only [Stamp.pull_one] using bill_pull (c := c) (hK.shift t) Stamp.legal_one f

lemma transport {z : Ticket c 0 (id : M → M) m} {y : Ticket c t f m}
    (hk : y.kit = ((z.kit.shift t).pull f).rename e)
    (hs : y.signal = fun l => MvPolynomial.rename e (z.signal (f l)))
    (ho : y.offset = z.offset) (b) :
    y.price b = (c.D.vert t (z.price b)).pull f := by
  have he : y.finalKit b = (((z.finalKit b).shift t).pull f).rename e := by
    rw [finalKit,hk,hs,finalKit,Kit.shift_add_stock,shift_full,
      Kit.pull_add,pull_full,Kit.rename_add,rename_full]
    simp
  rw [price,price,he,bill_transport e (z.good_final b),Scene.vert_shift,Probe.pull_shift,ho]

end Ticket

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
