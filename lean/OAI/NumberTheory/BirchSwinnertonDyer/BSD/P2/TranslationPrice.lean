module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Beacon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawPrice

/-!
# Sounder charges via numerical RR
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P3 QSlot
open scoped ENNReal NNReal

variable {I P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]

local notation "T" => Twist I P Seam

variable [Fintype I] [LinearOrder I]
variable [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

attribute [local instance] Abelian.hasFiniteBiproducts


variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A} {c : ℝ}


namespace SlotStat.Agrees

variable {b : SlotStat (Twist I P Seam)} (h : b.Agrees Finset.univ [] c)
include h

lemma gates {vs} {ps : List (Cut T)}
    (g : Gates Twist.rectangleHom vs ps) (n : vs.Nodup) :
    b.Agrees (vs.toFinsetᶜ) ps (c * (ps.map ticket).prod) := by
  induction g with
  | nil => simpa
  | @cons i x vs ps gi g ih =>
    obtain ⟨u,eq⟩ := gi
    change x = unaryCut i u at eq
    subst x
    simp only [List.nodup_cons] at n
    have e : ((i::vs).toFinset)ᶜ = vs.toFinsetᶜ.erase i := by
      ext j; simp
    rw [e, List.map_cons, List.prod_cons, ticket_unary, mul_comm (mass _), ← mul_assoc]
    exact (ih n.2).root (by simpa using n.1) u


lemma window_agrees (p : Nat.Primes) {i j : I} (ij : Twins i j) (s : ℝ≥0) :
    b.Agrees {j} [window p i s] (c * (s * Real.log p.val)) := by
  have e : Finset.univ.erase i = {j} := by
    ext k; rcases ij.cases k with rfl|rfl <;> simp [ij.ne,ij.ne.symm]
  rw [← e, window_eq_unary]
  have k := h.root (Finset.mem_univ i) (windowPole P p s)
  rwa [show mass (windowPole P p s).val = s * Real.log p.val from by
    rw [Sounder.windowPole_pinCut, RefinesPole.mass_pinCut]] at k

lemma contact_agrees (p : Nat.Primes) {i j : I} (ij : Twins i j)
    {E : Cut Seam} (hE : E.val.Compact) (s : ℝ≥0) :
    b.Agrees ∅ (contactCuts p i j E s) (c * (s * Real.log p.val) * mass (rev E.val)) := by
  have k := (h.window_agrees p ij s).leaf (i := j) (j := i)
    (by simp) (by simp [ij.ne]) (revCut E)
    (Profile.Compact.toParent hE.transpose)
  simpa using k

end SlotStat.Agrees

namespace Priced

variable [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
variable (h : Priced X (LocalLen.weigh Q) c)
include h

theorem sounder (sh : ((atlas P).rays I Seam).IsSheaf X) : Sounder X Q c where
  sheaf := sh
  frame := h.frame
  gauge _ := h.finite_slot
  cost_window p _ _ ij s d hc :=
    (h.len_slot_of_concentrated (h.frame.regular_single sh _) hc).trans
      ((h.agrees.window_agrees p ij s).rr_singleton d)
  cost_contact p _ _ ij _ hE s d _ :=
    (h.len_slot (h.frame.regular_contact sh (.seam ij.ne _ (windowPole P p s))) d).trans
      ((h.agrees.contact_agrees p ij hE s).at_empty d).betti

omit [HasExactColimitsOfShape (Cut ℝ) C] h in
theorem len_read [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I T C} {Q : C ⥤ A} {c : ℝ}
    [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (h : Priced X (LocalLen.weigh Q) c) (S : Sounder X Q c) {ps} (rp : Regular X ps) (d : T) :
    SharedCat.len (S.read ps rp d) = ((LocalLen.weigh Q).slotStat (RΓ X)).betti ps d 0 :=
  h.len_slot rp d


theorem beacon (S : Sounder X Q c) : S.Beacon where
  flat := by
    intro vs ps g n all d
    have k := h.agrees.gates g n
    rw [show vs.toFinsetᶜ = ∅ by ext; simp [all]] at k
    rw [h.len_read, (k.at_empty d).betti]
  still := by
    intro vs ps g n one x y w
    have k := h.agrees.gates g n
    have z (d : T) : d.seam.NullOn (vs.toFinsetᶜ : Finset I) :=
      .of_subsingleton (by simpa)
    rw [h.len_read,h.len_read,k.betti_zero_null (z x),k.betti_zero_null (z y)]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [w i (by simpa using hi)]

end Priced
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
