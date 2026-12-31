module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphHorizon

/-!
# Communication in chambers

* `Release`: Timelike access to the rim from the disk.
* `Flash`: Timelike access from the inner subannulus and to the outer subannulus,
  when the target (resp. source) lies on a sufficiently long causal path.

Notice the through-path hypothesis in `Flash`. For example, a low point `p` can
reach a later cross-section of every through path, even when that path is merely
causal — no split graph or strict loop is needed. The path should be defined
through the whole time window centered on `p`; one cannot just shift `p`
arbitrarily far back in time assuming a finite through-path hypothesis on a
fixed window.

These tests are used both at stations and on finite chambers. We will show:
they are local-window open tests; they are guaranteed in spherical models by
the angular travel budget in the neck; and the signal hypotheses of the
merger can be deduced. This strengthens and unifies several signal arguments,
cf. (Ae1.1), (Ah4.1), (Xa1–2), (Ii).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal

set_option autoImplicit false

open Set Graph

def txDisk (I : Set ℝ) : Set (V 4) := {p | p 0 ∈ I ∧ sp p ∈ disk}

def Release (g : V 4 → Mat 4 4) (I : Set ℝ) (D : ℝ) : Prop :=
  ∀ ⦃p⦄, p ∈ txDisk I → rad (sp p) < rim → p 0 + D ∈ I →
    ∃ q : V 4, rad (sp q) = rim ∧ q 0 < p 0 + D ∧ (Lor.ofSlice g).Chron (txDisk I) p q

structure Flash (g : V 4 → Mat 4 4) (I : Set ℝ) (D low high : ℝ) : Prop where
  send {p q a} :
    p ∈ chamber I → rad (sp p) ≤ low →
    (Lor.ofSlice g).Causal (chamber I) a q →
    a 0 + D ≤ p 0 → p 0 + D ≤ q 0 →
    (Lor.ofSlice g).Chron (chamber I) p q
  deliver {p q b} :
    q ∈ chamber I → high ≤ rad (sp q) →
    (Lor.ofSlice g).Causal (chamber I) p b →
    p 0 + D ≤ q 0 → q 0 + D ≤ b 0 →
    (Lor.ofSlice g).Chron (chamber I) p q

def HasRelease (g : V 4 → Mat 4 4) : Prop :=
  ∃ D > 0, Release g univ D

def HasFlash (g : V 4 → Mat 4 4) (low high : ℝ) : Prop :=
  ∃ D > 0, Flash g univ D low high

variable {g : V 4 → Mat 4 4} {I : Set ℝ} {D D' low high : ℝ}

lemma Release.of_le (r : Release g I D) (hI : I.OrdConnected) (h₀ : 0 ≤ D) (h : D ≤ D') :
    Release g I D' := by
  intro p hp hr ht
  have h₁ := add_le_add (le_refl (p 0)) h
  obtain ⟨q, hq, hqt, c⟩ := r hp hr (hI.out hp.1 ht ⟨le_add_of_nonneg_right h₀, h₁⟩)
  exact ⟨q, hq, hqt.trans_le h₁, c⟩

lemma Flash.of_le (f : Flash g I D low high) (h : D ≤ D') : Flash g I D' low high := by
  have step {a b : ℝ} (e : a + D' ≤ b) := le_trans (add_le_add le_rfl h) e
  exact ⟨fun hp hr c h₁ h₂ => f.send hp hr c (step h₁) (step h₂),
    fun hq hr c h₁ h₂ => f.deliver hq hr c (step h₁) (step h₂)⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal
