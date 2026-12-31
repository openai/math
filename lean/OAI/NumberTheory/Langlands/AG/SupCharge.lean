module

public import OAI.NumberTheory.Langlands.AG.ChowCharge
public import OAI.NumberTheory.Langlands.AG.SupCarries

/-!
# Supported operations and charge
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space locus
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]
variable {X Y T : Space k}
variable {i : Y ⟶ X} {s t : Set X.Pt}

abbrev SupOp.ch (s : Set X.Pt) : WK s →ₗ[ℚ] SupOp s :=
  charge (incl s) s

variable [ChargeAPI k] [BMLaws (Space k)]

lemma Carries.send_charge (h : Carries i s) (x : WK s) :
    h.send (charge i s x) = SupOp.ch s x := by
  change (charge i s x).post _ h.map_incl = _
  have : WK.enlarge .rfl x = x := by
    induction x using WK.inductionOn <;> simp [*]
  rw [charge_post h (of_closed h.closed) _ _ .rfl, this]

lemma SupOp.pull_ch (hs : IsClosed s) (f : T ⟶ X) {s'} (e : ptMap f ⁻¹' s = s')
    (x : WK s) :
    pull f e (ch s x) = ch s' (WK.pull f e.subset x) := by
  subst s'; exact charge_base (Carries.of_closed hs) (EO.change f rfl) x

lemma SupOp.enlarge_ch (hs : IsClosed s) (ht : IsClosed t) (h : s ⊆ t) (x : WK s) :
    enlarge h (ch s x) = ch t (WK.enlarge h x) :=
  charge_post (Carries.of_closed hs) (Carries.of_closed ht) _ (sub_incl h) h x

variable [CycleAPI k]

lemma Carries.ch_bijective_iff (h : Carries i s) :
    Function.Bijective (SupOp.ch s) ↔ Function.Bijective (charge i s) := by
  rw [show ⇑(SupOp.ch s) = h.send ∘ charge i s from funext fun x => (h.send_charge x).symm]
  exact Function.Bijective.of_comp_iff' h.bijective_send _

lemma SupOp.mult_ch (hs : IsClosed s) (ht : IsClosed t) (x : WK s) (y : WK t) :
    mult .rfl (ch s x) (ch t y) = ch (s ∩ t) (WK.mul .rfl x y) := by
  have hi := Carries.of_closed hs
  have hj := Carries.of_closed (ht.preimage (continuous_ptMap (incl s)))
  have hc := (pull_ch ht (incl s) rfl y).trans (hj.send_charge _).symm
  rw [← (hi.comp ht hj).send_charge, charge_mul hi ht hj rfl, hi.send_mult ht hj rfl _ _ _ _ hc,
    hi.send_charge]

end OAI.NumberTheory.Langlands.AG
