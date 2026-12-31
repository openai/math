module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Line
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidOp
import OAI.Analysis.Langlands.FourierBasic

/-!
# Strip multipliers

Basic algebra. Requirement: for a set U of weights, one spatial operator on all
tilted rapid classes (each with tilt interval within U), preserving the class and
multiplying transforms. Key is a *single* operator, since identities will be
evaluated on different lines.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Analysis.Langlands

open Real (exp)
open scoped ContDiff

variable {a δ : ℝ} {f g : ℝ → ℂ} {z : ℂ}

theorem Rapid.integrable_lt (hf : Rapid (tilt a δ) f) (h : 0 < δ) (hz : z.re = a) :
    LaplaceIntegrable f z := by
  subst a
  exact hf.li h le_rfl

theorem Rapid.lt_add (hf : Rapid (tilt a δ) f) (hg : Rapid (tilt a δ) g)
    (h : 0 < δ) (hz : z.re = a) :
    laplace (f + g) z = laplace f z + laplace g z :=
  laplace_add (hf.integrable_lt h hz) (hg.integrable_lt h hz)

theorem Rapid.lt_sub (hf : Rapid (tilt a δ) f) (hg : Rapid (tilt a δ) g)
    (h : 0 < δ) (hz : z.re = a) :
    laplace (f - g) z = laplace f z - laplace g z :=
  laplace_sub (hf.integrable_lt h hz) (hg.integrable_lt h hz)

theorem Rapid.eq_of_lt (hf : Rapid (tilt a δ) f) (hg : Rapid (tilt a δ) g)
    (h : 0 < δ) (e : ∀ z : ℂ, z.re = a → laplace f z = laplace g z) :
    f = g := by
  have hb := (hf.sub hg).ofVert h le_rfl (j := 0) (C := 0)
    (fun z hz => by rw [hf.lt_sub hg h hz, e z hz]; simp)
  funext x
  simpa [sub_eq_zero] using hb.le x

/-- Three lines used by tilt. -/
structure Strips (U : Set ℝ) (a δ : ℝ) : Prop where
  pos : 0 < δ
  center : a ∈ U
  plus : a + δ ∈ U
  minus : a - δ ∈ U

def Acts (U : Set ℝ) (m : ℂ → ℂ) (F : (ℝ → ℂ) → ℝ → ℂ) : Prop :=
  ∀ ⦃a δ⦄, Strips U a δ → ∀ ⦃f⦄, Rapid (tilt a δ) f →
    Rapid (tilt a δ) (F f) ∧ ∀ ⦃z : ℂ⦄, z.re = a →
      laplace (F f) z = m z * laplace f z

def Multiplier (U : Set ℝ) (m : ℂ → ℂ) : Prop :=
  ∃ F, Acts U m F

namespace Multiplier

variable {U V : Set ℝ} {m n : ℂ → ℂ}

theorem restrict (h : Multiplier U m) (hV : V ⊆ U) : Multiplier V m := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, fun _ _ s => hF ⟨s.pos, hV s.center, hV s.plus, hV s.minus⟩⟩

theorem congr (h : Multiplier U m) (e : ∀ z : ℂ, z.re ∈ U → m z = n z) : Multiplier U n := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F, ?_⟩
  intro a δ s f hf
  refine ⟨(hF s hf).1, ?_⟩
  intro z hz
  rw [(hF s hf).2 hz, e z (hz.symm ▸ s.center)]

theorem const (c : ℂ) : Multiplier U (fun _ => c) := by
  refine ⟨fun f x => c * f x, ?_⟩
  intro a δ s f hf
  exact ⟨hf.const_mul c, fun _ _ => laplace_const_mul ..⟩

theorem coord : Multiplier U (fun z => z) := by
  refine ⟨fun f => -deriv f, ?_⟩
  intro a δ s f hf
  refine ⟨hf.deriv.neg, ?_⟩
  intro z hz
  subst a
  refine (laplace_neg ..).trans ?_
  have e := hf.lt_iter s.pos le_rfl 1
  rw [iteratedDeriv_one, pow_one] at e
  rw [e, neg_mul, neg_neg]

theorem add (h : Multiplier U m) (k : Multiplier U n) :
    Multiplier U (fun z => m z + n z) := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, hG⟩ := k
  refine ⟨fun f => F f + G f, ?_⟩
  intro a δ s f hf
  obtain ⟨h₁, e₁⟩ := hF s hf
  obtain ⟨h₂, e₂⟩ := hG s hf
  refine ⟨h₁.add h₂, ?_⟩
  intro z hz
  rw [h₁.lt_add h₂ s.pos hz, e₁ hz, e₂ hz, add_mul]

theorem mul (h : Multiplier U m) (k : Multiplier U n) :
    Multiplier U (fun z => m z * n z) := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, hG⟩ := k
  refine ⟨fun f => F (G f), ?_⟩
  intro a δ s f hf
  obtain ⟨h₁, e₁⟩ := hG s hf
  obtain ⟨h₂, e₂⟩ := hF s h₁
  refine ⟨h₂, ?_⟩
  intro z hz
  rw [e₂ hz, e₁ hz, mul_assoc]

theorem sub (h : Multiplier U m) (k : Multiplier U n) :
    Multiplier U (fun z => m z - n z) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using h.add ((const (-1)).mul k)

theorem prod {ι : Type*} (S : Finset ι) {m : ι → ℂ → ℂ}
    (h : ∀ i, Multiplier U (m i)) : Multiplier U (fun z => ∏ i ∈ S, m i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const (U := U) 1
  | @insert i S hi ih =>
    simpa only [Finset.prod_insert hi] using (h i).mul ih

end Multiplier
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
