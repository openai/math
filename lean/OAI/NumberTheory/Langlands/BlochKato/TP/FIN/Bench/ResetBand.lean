module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.RayPass
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Stripe.StripeLink
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Node.Handle.Arpeggio

/-! Restoring to VX loses no band representatives. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP Filter Function
open scoped NNReal DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

namespace Bench

variable (Q : Bench A p I)

/-- Band surjectivity in a square with tail surjectivity. -/
lemma pass_onto {R : Type} [Ring R] {B C D E : Stripe R} {a b c d e₁ e₂ e₃ e₄}
    (ma : B.Maps C e₁ a) (mb : C.Maps E e₂ b) (mc : B.Maps D e₃ c) (md : D.Maps E e₄ d)
    (h : b.comp a = d.comp c)
    (x : Surjective (B.pass C a)) (y : Injective (D.pass E d))
    (t : Surjective (b.cycles 0)) (k : Surjective E.ink) :
    Surjective (B.pass D c) := by
  intro v
  obtain ⟨u,hu⟩ := k (D.pass E d v)
  obtain ⟨z,rfl⟩ := t u
  obtain ⟨w,hw⟩ := x (C.ink z)
  exact ⟨w, y (by rw [← pass_sq ma mb mc md h,hw,mb.pass_ink,hu])⟩

abbrev bow : Tuner := .pure arch

variable (n : ℕ) (t : ℝ≥0)

abbrev stripCap (N : Node K A.E.R) : Stripe A.E.R :=
  ⟨_,_, ((N.up (Q.pole t).property).cap bow N.x).f n⟩

lemma readCap (N : Node K A.E.R) :
    (Q.stripe n (Q.pole t) N).Maps (Q.stripCap n t N)
      ((N.eval Q.cold bow N.x).f n) ((N.eval (Q.hot t) bow N.x).f n) :=
  congrArg (fun f => LiftChain.Hom.f f n)
    ((N.up (Q.pole t).property).eval bow N.x).symm


variable {N : Node K A.E.R} {T : Finset ℕ}

lemma readCap_bijective (m : N.Handle p T) :
    Bijective ((Q.stripe n (Q.pole t) N).pass (Q.stripCap n t N)
      ((N.eval (Q.hot t) bow N.x).f n)) := by
  let ℓ := (Q.D : ℝ) + t
  have pos : 0 ≤ ℓ := add_nonneg Q.D.2 t.2
  have one : Q.cold - Q.hot t = Finsupp.single bow.v (ℓ * bow.gain) := by
    change Q.cold - (Q.cold - _ - _) = Finsupp.single arch ((_+_) * 1)
    rw [mul_one,Finsupp.single_add]
    abel
  have time : Q.cold bow.v - Q.hot t bow.v = ℓ * bow.gain := by
    rw [← Finsupp.sub_apply, one, Finsupp.single_eq_same]
  exact ((Q.readCap n t N).of_short (m.up_inj (Q.pole t).property _) (m.cap_inj (Q.pole t).property _ _)
    ((N.window (Q.hot t) bow N.x ℓ pos).f n)
    (m.slot_short Q.hot_le_cold bow pos one n)
    (m.cap_short Q.hot_le_cold bow n pos time)).bijective

lemma readCap_ink (m : N.Handle p T) : Surjective (Q.stripCap n t N).ink :=
  (((Q.stripCap n t N).short (m.cap_inj (Q.pole t).property _ _)).ses_cycles 0
    (m.cap_pure _ _ m.axis _ _ (by decide))).surj


lemma restore_onto (g : Q.Held) (x : ↥Q.J)
    (onto : Surjective (((Q.restore x (Q.hot t)).tail bow x).f n)) :
    Surjective ((Q.stripe n (Q.pole t) (Q.vm x)).pass (Q.Vstripe n (Q.pole t) x)
      ((Q.restore x (Q.hot t)).slot.f n)) := by
  have beam : Moves Q.hot_le_cold Q.hot_le_cold
      (Q.restore x Q.cold) (Q.restore x (Q.hot t)) :=
    Q.fits_restore x _ _ Q.hot_le_cold Q.hot_le_cold
  have mb : (Q.stripCap n t (Q.vm x)).Maps (Q.stripCap n t (Q.vx x))
      (((Q.restore x Q.cold).cap bow x).f n)
      (((Q.restore x (Q.hot t)).cap bow x).f n) :=
    congrArg (fun a => (Beam.cap a bow x).f n) (Eq.symm beam)
  have mc : (Q.stripe n (Q.pole t) (Q.vm x)).Maps (Q.Vstripe n (Q.pole t) x)
      ((Q.restore x Q.cold).slot.f n) ((Q.restore x (Q.hot t)).slot.f n) :=
    beam.at_n n
  exact pass_onto (Q.readCap n t _) mb mc (Q.readCap n t _)
    (congrArg (fun f => LiftChain.Hom.f f n) ((Q.restore x (Q.hot t)).eval bow x))
    (Q.readCap_bijective n t (g.vm x)).2
    (Q.readCap_bijective n t (g.vx x)).1 onto (Q.readCap_ink n t (g.vx x))

end Bench
end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
