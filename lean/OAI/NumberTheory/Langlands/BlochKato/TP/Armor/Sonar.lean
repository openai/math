module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay
import Mathlib.Tactic.Abel

/-!
# Combining joint detections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {K L : Set D} {r s t : D} {N : ℕ}

private lemma join_monic {a b : D} (ha : F.Monic K a) (hb : F.Monic K b) :
    F.Monic K (a+b) := by
  refine ⟨add_nonneg ha.nonneg hb.nonneg, fun d => ?_⟩
  have he : d - (a+b) ≤ d-b := by
    gcongr; exact le_add_of_nonneg_left ha.nonneg
  intro x y h
  apply ha.inj_of he (by apply le_of_eq; abel)
  apply hb.inj
  rw [up_up, up_up]
  exact h

/-- A stable property of slots which is jointly detecting, even after
base change (up to paying a fixed regular fee at the original slot). -/
structure Sonar (F : Fabric R D) (K : Set D) (P : Set D → Prop) : Prop where
  mono {L M} : F.Covers L M → P L → P M
  probe : ∃ a, ∃ h : F.Monic K a,
    ∀ {L}, F.Covers K L → ∀ {G : Fabric R D} {r} {f g : G.Op F L r},
      (∀ {M} (c : F.Covers L M), P M → f.restrict c = g.restrict c) →
      f.pay (le_add_of_nonneg_right h.nonneg) = g.pay (le_add_of_nonneg_right h.nonneg)


namespace Sonar
variable {P Q : Set D → Prop}

lemma detect (h : Sonar F K P) {f g : G.Op F K r}
    (e : ∀ {M} (c : F.Covers K M), P M → f.restrict c = g.restrict c) : f = g := by
  obtain ⟨a,ha,d⟩ := h.probe
  exact ha.pay_inj _ le_rfl (d (Covers.refl F K) e)

lemma and (hp : Sonar F K P) (hq : Sonar F K Q) :
    Sonar F K (fun M => P M ∧ Q M) where
  mono c h := ⟨hp.mono c h.1, hq.mono c h.2⟩
  probe := by
    obtain ⟨a,ha,da⟩ := hp.probe
    obtain ⟨b,hb,db⟩ := hq.probe
    refine ⟨b+a, join_monic hb ha, ?_⟩
    intro L hl G r f g e
    have hb' : r ≤ r+b := le_add_of_nonneg_right hb.nonneg
    apply congrArg (Op.payAdd (add_assoc r b a).le)
      (a₁ := (f.pay hb').pay (le_add_of_nonneg_right ha.nonneg))
      (a₂ := (g.pay hb').pay (le_add_of_nonneg_right ha.nonneg))
    apply da hl
    intro M c hm
    rw [Op.restrict_pay, Op.restrict_pay]
    apply db (hl.trans c)
    intro N cn hn
    rw [Op.restrict_restrict, Op.restrict_restrict]
    exact e _ ⟨hp.mono cn hm, hn⟩


lemma top (F : Fabric R D) (K) : Sonar F K (fun _ => True) where
  mono _ _ := trivial
  probe := by
    refine ⟨0, (Waive.zero F K).monic, ?_⟩
    intro L _ G r f g e
    have eq := e (Covers.refl F L) trivial
    rw [Op.restrict_refl, Op.restrict_refl] at eq
    rw [eq]

lemma all {ι : Type*} [Finite ι] {A : ι → Set D → Prop}
    (h : ∀ i, Sonar F K (A i)) : Sonar F K (fun M => ∀ i, A i M) := by
  classical
  have hs (s : Finset ι) : Sonar F K (fun M => ∀ i ∈ s, A i M) := by
    induction s using Finset.induction with
    | empty => simpa using top F K
    | @insert i s _ ih => simpa using (h i).and ih
  let := Fintype.ofFinite ι
  simpa using hs Finset.univ

end Sonar

