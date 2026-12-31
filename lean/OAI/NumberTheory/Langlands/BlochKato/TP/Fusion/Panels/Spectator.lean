module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Fusion.Glue
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart.Twins
public import Mathlib.Order.ModularLattice
import Mathlib.Tactic.LinearCombination

/-!
# Pulling sums in spectator directions

Fix a spectator coordinate; all other aspects of the plate are invisible.
Suppose W, P, Q each satisfy the unary rectangle laws in the spectator,
and P,Q are subfamilies of W. Then P+Q pulls to a smaller context
by intersecting W there. We assume the pole space admits disjoint increments.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Fusion

variable {U L : Type} [Lattice L]
variable [AddCommGroup U] [Lattice U] [Module ℝ U]

/-- Unary rectangle family. -/
structure Panels (D : Length L) (A : Pad.Chart U) (P : U → L) : Prop where
  ok (u) : D.ok (P u)
  meet (u v) : P (u ⊓ v) = P u ⊓ P v
  dims : ∃ r : ℝ, ∀ u, D.d (P u) = max (A.width u) 0 * r

namespace Panels

variable {D : Length L} {A : Pad.Chart U} {W P Q : U → L}

theorem mono (p : Panels D A P) : Monotone P :=
  fun _ _ h => inf_eq_left.mp ((p.meet ..).symm.trans (congrArg _ (inf_eq_left.mpr h)))

theorem same (w : Panels D A W) (p : Panels D A P) (h : P ≤ W)
    {z : U} (hz : A.width z ≤ 0) : P z = W z := by
  refine D.eq (p.ok z) (w.ok z) (h z) ?_
  obtain ⟨_,wd⟩ := w.dims
  obtain ⟨_,pd⟩ := p.dims
  rw [wd,pd,max_eq_right hz,zero_mul,zero_mul]

variable [IsOrderedAddMonoid U]

theorem crt (p : Panels D A P) {z a b : U} (hz : A.width z = 0) (h : a ⊓ b = 0) :
    P (z+a) ⊔ P (z+b) = P (z+a+b) := by
  have ha := h.ge.trans inf_le_left
  have hb := h.ge.trans inf_le_right
  refine D.eq (D.sup (p.ok _) (p.ok _)) (p.ok _)
    (sup_le (p.mono (le_add_of_nonneg_right hb))
      (p.mono (add_le_add (le_add_of_nonneg_right ha) le_rfl))) ?_
  obtain ⟨_,pd⟩ := p.dims
  have eq := D.valuation (p.ok (z+a)) (p.ok (z+b))
  have wa : 0 ≤ A.width a := by simpa using A.mono ha
  have wb : 0 ≤ A.width b := by simpa using A.mono hb
  rw [← p.meet, ← add_inf, h, add_zero] at eq
  simp only [pd, map_add, hz, zero_add, max_self, zero_mul, max_eq_left wa,
    max_eq_left wb, max_eq_left (add_nonneg wa wb)] at eq ⊢
  exact le_of_eq ((add_mul ..).trans eq.symm)

variable [PosSMulMono ℝ U] [IsModularLattice L]

theorem pull (w : Panels D A W) (p : Panels D A P) (q : Panels D A Q)
    (pw : P ≤ W) (qw : Q ≤ W) (twin : A.Twins) (u v : U) :
    (P v ⊔ Q v) ⊓ W u ≤ P u ⊔ Q u := by
  let F := fun x => P x ⊔ Q x
  have mono : Monotone F := fun _ _ h => sup_le_sup (p.mono h) (q.mono h)
  change F v ⊓ W u ≤ F u
  have step (b x : U)
      (g : ∀ s : ℝ, 0 ≤ s → ∃ a, a ⊓ b = 0 ∧ A.width a = s) :
      F (x+b) ⊓ W x ≤ F x := by
    rcases le_total (A.width x) 0 with hx|hx
    · exact inf_le_right.trans ((w.same p pw hx).ge.trans le_sup_left)
    obtain ⟨a,h,ha⟩ := g _ hx
    obtain ⟨z,rfl⟩ : ∃ z, x = z + a := ⟨_, (sub_add_cancel ..).symm⟩
    have hz : A.width z = 0 := by rw [map_add] at ha; linear_combination -ha
    have le : F (z+a+b) ≤ F (z+a) ⊔ W (z+b) := by
      unfold F
      rw [← p.crt hz h, ← q.crt hz h, sup_sup_sup_comm]
      exact sup_le_sup le_rfl (sup_le (pw _) (qw _))
    refine (inf_le_inf le le_rfl).trans ?_
    rw [sup_inf_assoc_of_le _ (show F (z+a) ≤ W (z+a) from sup_le (pw _) (qw _)),
      inf_comm, ← w.meet, ← add_inf, h, add_zero,
      ← w.same p pw hz.le]
    exact sup_le le_rfl ((p.mono (le_add_of_nonneg_right (h.ge.trans inf_le_left))).trans le_sup_left)
  obtain ⟨a,b,_,_,hab,ha,hb,hf,hg⟩ := twin.split (le_sup_right (a := v-u))
  have vle : v ≤ u+a+b := by rw [add_assoc, ← hab]; exact sub_le_iff_le_add'.mp le_sup_left
  have g := step b (u+a) (Pad.Chart.resize hb hg)
  have e := step a u (Pad.Chart.resize ha hf)
  refine le_trans (le_inf ?_ inf_le_right) e
  exact (inf_le_inf (mono vle)
    (w.mono (le_add_of_nonneg_right (ha.ge.trans inf_le_right)))).trans g

end Panels
end OAI.NumberTheory.Langlands.BlochKato.TP.Fusion
