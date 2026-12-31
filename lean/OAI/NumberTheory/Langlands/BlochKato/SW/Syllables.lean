module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Pigment
import OAI.NumberTheory.Langlands.BlochKato.SW.Ledger

/-!
# Billing faces

A moment calculation per cable: lives only at own patch.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Analysis.Langlands

open _root_.MeasureTheory Filter Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

namespace Seat

def count (s : Seat) (D : Deck) (C : Reel K) (k : ℕ) (j) :=
  D.total fun a (z : a.X C k) => a.fee j (a.y z) * s.depth a z

namespace Nice
variable {s : Seat} {D : Deck} (h : s.Nice D)
  {C : Reel K} {k : ℕ}

include h

lemma only {b : Patch} (e : s.patch = b) (j) :
    s.count D C k j = ∫ z, b.fee j (b.y z) * s.depth b z ∂b.μ C k := by
  refine D.total_single (e ▸ h.mem) (fun a ne => funext fun z => ?_)
  rw [depth_off (fun hz => ne (hz.1.trans e)),mul_zero]
  rfl

lemma axis_count {i p} (e : s.patch = .axis i p) (j) :
    s.count D C k j = if i = j then logPrime p * s.τ 0 else 0 := by
  rw [h.only e]
  simp [h.axis_depth,axisDepth,e,Patch.fee,Patch.μ]
  split <;> simp
  exact Or.inl (phaseMeasure_real_univ ..)

lemma rel_count (e : s.patch = .rel) {f : Age (C.G k)} (hf : ∀ z, f z = s.depth .rel z) (j) :
    s.count D C k j = if j then Age.V f else Age.H f := by
  rw [h.only e]
  simp only [← hf]
  cases j
  · simp [Patch.fee,Patch.μ,Age.H_def]
  · rw [ite_eq_left rfl,Age.V_def]
    rfl

lemma product {f : Age (C.G k)} (hf : ∀ z, f z = s.depth .rel z) :
    Age.H f * Age.V f = s.count D C k false * s.count D C k true := by
  cases e : s.patch with
  | rel => simp [h.rel_count e hf]
  | axis i p =>
    have : f = 0 := by
      ext z
      exact (hf z).trans (depth_off (fun hz => by cases hz.1.trans e))
    cases i <;> simp [this,h.axis_count e]

end Nice
end Seat

variable {n : ℕ} {B : Movie K n 1} {r : Roll K} {k : ℕ}
  {T : Type} [Fintype T] {H : Hall B T} {E : Engine (B.C.surface r k)}

lemma Drum.Fits.pay {d : Drum T} {f : Ages B T}
    (hd : d.Fits H r f) (h : H.Sound) (v : UnitSpeed B E.X k) :
    d.pay n = ∑ c : Cable T, E.face (f k c.1) (Speaker B k) := by
  rw [Drum.pay,Drum.value,Drum.spec,← mul_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Engine.face,v.speaker, Age.Score.I_self,mul_div_cancel_left₀ _ two_ne_zero,
    (h.seat c.1).product (hd.rel k c.1),
    ← hd.mom k, ← hd.mom k, ← hd.q k,mul_comm]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.SW
