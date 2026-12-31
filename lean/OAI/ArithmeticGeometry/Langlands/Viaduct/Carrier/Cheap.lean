module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Hull
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Cheap sequences and existential refund
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith} {V T : R.Bundle}


variable {ι κ : Type} {l : Filter ι} {x : ι → V.Cut} {y : ι → T.Cut}

structure Cheap (l : Filter ι) (x : ι → V.Cut) : Prop where
  paid : ∀ᶠ i in l, Paid (x i)
  fee_lim : Tendsto (fun i => fee (x i)) l (𝓝 0)

lemma Cheap.pull (hx : Cheap l x) {f : κ → ι} {l' : Filter κ} (hf : Tendsto f l' l) :
    Cheap l' (fun i => x (f i)) :=
  ⟨hf.eventually hx.paid, hx.fee_lim.comp hf⟩

lemma Cheap.east (hx : Cheap l x) (ht : T.Neutral) :
    Cheap l (fun i => east T (x i)) where
  paid := hx.paid.mono (fun _ h => h.east T)
  fee_lim := by
    have g := hx.fee_lim.mul_const T.rank
    rw [zero_mul] at g
    exact g.congr' (hx.paid.mono (fun _ h => (h.fee_east ht).symm))

lemma Cheap.north (hx : Cheap l x) (ht : T.Neutral) :
    Cheap l (fun i => north T (x i)) where
  paid := hx.paid.mono (fun _ h => h.north T)
  fee_lim := by
    have g := hx.fee_lim.mul_const T.rank
    rw [zero_mul] at g
    exact g.congr' (hx.paid.mono (fun _ h => (h.fee_north ht).symm))

lemma Cheap.sup (hv : V.Neutral) (hx : Cheap l x) {z : ι → V.Cut} (hz : Cheap l z) :
    Cheap l (fun i => x i ⊔ z i) where
  paid := (hx.paid.and hz.paid).mono (fun _ h => h.1.sup h.2)
  fee_lim := by
    have g := hx.fee_lim.add hz.fee_lim
    rw [add_zero] at g
    apply squeeze_zero' (.of_forall fun _ => fee_nn hv _) _ g
    exact (hx.paid.and hz.paid).mono (fun _ h => h.1.fee_sup h.2 hv)

lemma cheapJoint [Fintype κ] (hv : V.Neutral) {x : ι → κ → V.Cut}
    (hx : ∀ k, Cheap l (fun i => x i k)) : Cheap l (fun i => joint (x i)) := by
  have z : Tendsto (fun i => ∑ k, fee (x i k)) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun k _ => (hx k).fee_lim)
  have p : ∀ᶠ i in l, ∀ k, Paid (x i k) :=
    eventually_all.mpr fun k => (hx k).paid
  exact ⟨p.mono (fun _ h => .joint h), squeeze_zero' (.of_forall fun _ => fee_nn hv _)
    (p.mono (fun _ h => fee_joint hv h)) z⟩

/-- An upper envelope with given limit. -/
def Hood (l : Filter ι) (a : ι → ℝ) (b : ℝ) : Prop :=
  ∃ c : ι → ℝ, Tendsto c l (𝓝 b) ∧ a ≤ᶠ[l] c

/-- EC interface for cheap sequences. -/
class Refund (R : Arith) : Prop where
  back {V : R.Bundle} {ι : Type} [Countable ι] [Infinite ι]
      (u : UFrame ι) [u.CI] (hv : V.Neutral) {b : ι → V.Cut}
      (h : Cheap u.f b) (c : V.Cut)
      (hgap : Tendsto (fun i => slack (c ⊔ b i)) u.f (𝓝 0))
      {κ : Type} [Finite κ] (x : κ → V.Cut) (r : κ → ℝ)
      (hp : ∀ k, Paid (x k))
      (hr : ∀ k, Hood u.f (fun i => fee (x k ⊓ b i)) (r k)) :
    ∃ z : V.Cut, V.Clear z ∧ c ⊔ z = ⊤ ∧ ∀ k, fee (x k ⊓ z) ≤ r k

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
