module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Gaze.Optic

/-!
# Marker wires and rank saturation

Visible markers (`Claim`) guarantee mass lower bounds. With matching
mass upper bound equality ensues (`Seal`), and hence **isomorphism**
after transfer. In packets we use wire claims on each mode and mass
upper bound only on the packet. `Insertion` (via coefficient injection)
lets us conclude seals both on the packet and the individual modes.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Gaze

open scoped ENNReal

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

/-- Source is fully visible; its length meets a weight lower bound. -/
structure Claim (g : Gaze E X) (L : Type) [AddCommGroup L] [Module E.R L]
    (w : ℕ) : Prop where
  connects : ∃ f : L →ₗ[E.R] X, g.Wire f
  weighs : w ≤ E.length L

/-- Saturated marker wire. -/
structure Seal (g : Gaze E X) (L : Type) [AddCommGroup L] [Module E.R L]
    (w : ℕ) : Prop extends g.Claim L w where
  exact_mass : g.mass = w

section

variable {g : Gaze E X} {L : Type} [AddCommGroup L] [Module E.R L] {w : ℕ}

lemma Claim.mass_bound (h : g.Claim L w) : w ≤ g.mass :=
  h.weighs.trans h.connects.choose_spec.le

lemma Claim.mono (h : g.Claim L w) {v : ℕ} (le : v ≤ w) : g.Claim L v :=
  ⟨h.connects, (Nat.cast_le.mpr le).trans h.weighs⟩

lemma Claim.seal (h : g.Claim L w) (le : g.mass ≤ w) : g.Seal L w :=
  ⟨h, le.antisymm h.mass_bound⟩

lemma Seal.exact_length (h : g.Seal L w) : E.length L = w :=
  le_antisymm (h.connects.choose_spec.le.trans h.exact_mass.le) h.weighs

theorem Seal.iso_any {I : Type} {u : Ultrafilter I} {κ}
    (h : g.Seal L w) {f : L →ₗ[E.R] X} (hf : g.Wire f)
    (T : Point.Transfer (fun _ ↦ E) u (fun _ ↦ 1) κ)
    (hx : ∀ᶠ i in u, Cardinal.mk X ≤ κ i)
    (hl : ∀ᶠ i in u, Cardinal.mk L ≤ κ i) :
    Function.Bijective (g.see T ∘ₗ T.lin fun _ ↦ f) :=
  g.wire_iso T hx (by rw [h.exact_mass]; simp) hf (h.exact_mass.le.trans h.weighs) hl

end

variable {ι : Type} {Z : ι → Type}
  [∀ i, AddCommGroup (Z i)] [∀ i, Module E.R (Z i)]

/-- Insertion into the packet: a linear map reflecting and preserving
invisibility. -/
@[expose] def Insertion (g : Gaze E X) (p : ∀ i, Gaze E (Z i)) : Prop :=
  ∃ f : (∀ i, Z i) →ₗ[E.R] X,
    ∀ d z, f z ∈ g.ker d ↔ ∀ i, z i ∈ (p i).ker d

namespace Insertion

variable [Fintype ι] {g : Gaze E X} {p : ∀ i, Gaze E (Z i)}

theorem sum_le (h : g.Insertion p) :
    ∑ i, (p i).mass ≤ g.mass := by
  obtain ⟨f, block⟩ := h
  rw [← g.mass_eq_sum p f block]
  exact g.pull_mass_le f

variable {L : ι → Type} [∀ i, AddCommGroup (L i)] [∀ i, Module E.R (L i)] {w : ι → ℕ}

theorem claim (h : g.Insertion p) (a : ∀ i, (p i).Claim (L i) (w i)) :
    g.Claim (∀ i, L i) (∑ i, w i) := by
  obtain ⟨f, block⟩ := h
  choose m hm using fun i ↦ (a i).connects
  refine ⟨⟨f ∘ₗ LinearMap.piMap m, ?_⟩, ?_⟩
  · rw [Wire, g.mass_eq_sum (fun i ↦ (p i).pull (m i)), E.length_pi]
    · exact Finset.sum_le_sum fun i _ ↦ hm i
    · exact fun d z ↦ block d (LinearMap.piMap m z)
  rw [Nat.cast_sum, E.length_pi]
  exact Finset.sum_le_sum fun i _ ↦ (a i).weighs

theorem seals (h : g.Insertion p) (a : ∀ i, (p i).Claim (L i) (w i))
    (bound : g.mass ≤ ↑(∑ i, w i)) :
    g.Seal (∀ i, L i) (∑ i, w i) ∧ ∀ i, (p i).Seal (L i) (w i) := by
  classical
  refine ⟨(h.claim a).seal bound, fun i ↦ (a i).seal ?_⟩
  have H := h.sum_le.trans bound
  rw [Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at H
  exact (ENNReal.add_le_add_iff_right (by simp)).mp
    ((add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ (a j).mass_bound)).trans H)

end Insertion

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Gaze
