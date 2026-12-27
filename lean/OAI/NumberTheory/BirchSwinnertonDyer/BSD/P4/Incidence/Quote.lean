module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlaceAtlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Pay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SingleChart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TranslationPrice

/-!
# Measuring pinned slots

Evaluate on the arch chart, then measure. Identify with priced
section lengths for fully pinned regular slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat QSlot Grid
open scoped ENNReal Cut

open RefinesPole
variable {C A : Type*} [Category* C] [Abelian C] [Category* A] [Abelian A] [LengthInf A]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {I P : Type} [Fintype I] [LinearOrder I]
variable [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
local notation "T" => Twist I P Seam
variable {Q : C ⥤ A} [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
variable {F : Sh I (Twist I P Seam) C} {c : ℝ} {ps : List (Cut (Twist I P Seam))} {p : Nat.Primes}

def arch : Chart I :=
  ⟨fun _ => ⟨{false}, by simp⟩⟩

abbrev post (I : Type) (Q : C ⥤ A) : (Chart I ⥤ C) ⥤ A :=
  (evaluation _ _).obj arch ⋙ Q

structure Account (F : Sh I T C) (Q : C ⥤ A)
    [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] (c : ℝ) : Prop where
  sheaf : ((atlas P).rays I Seam).IsSheaf F
  price : Priced F (LocalLen.weigh Q) c

namespace Account

variable (h : Account F Q c)
include h

omit [HasExactColimitsOfShape (Cut ℝ) C] [PoleSite P] in
lemma deck : Deck F := ⟨h.price.frame, _, h.sheaf⟩

omit h in
def Pinned (p : Nat.Primes) (F : Sh I T C) (ps : List (Cut T)) : Prop :=
  ∀ i : I, ∃ a : Cut ℝ, Killed (QSlot F ps) (unaryCut i (pinCut P (.finite p) a))

lemma chart (hp : Pinned p F ps) (d : T) :
    IsIso (Γπ (QSlot F ps) d arch) := by
  refine chart_all (h.sheaf.qslot _) _ _ fun w => ?_
  let a (i : I) : Cut T := unaryCut i (pinCut P (place false) w)
  have each i : UnitCut (QSlot F ps) (a i) :=
    let ⟨_,k⟩ := hp i
    h.deck.unit_apart (apart_pinCut _ (by simp [place]) _ _) k
  have total : UnitCut (QSlot F ps) (∑ i, a i) :=
    Finset.sum_induction a (UnitCut _) (fun _ _ => UnitCut.add) (.zero _) (fun i _ => each i)
  apply total.map_iso
  have eq (i : I) : ((arch : Chart I) i).toFinset = {false} := by
    ext; simp [arch]
  change d + _ = d + ((atlas P).rays I Seam).bump arch w.val
  rw [RayData.bump_eq]
  simp only [eq, Finset.sum_singleton]
  exact congrArg (d+·) (map_sum Nonneg.coeAddMonoidHom a _)

lemma unpaid (hp : Pinned p F ps) {a : Cut T} {d : T} (z : fee (post I Q) F ps d a = 0) :
    Q.map (inc (Γ (QSlot F ps)) a d) = 0 := by
  have k : Q.map ((inc (QSlot F ps) a d).app arch) = 0 := (erk_eq_zero _).mp z
  have := h.chart hp d
  rw [← cancel_mono (Q.map (Γπ _ d arch)), zero_comp, ← Q.map_comp,
      inc, Γ_map_π, Q.map_comp, k, comp_zero]

private lemma size_eq (hp : Pinned p F ps) (r : Regular F ps) {D : ℝ}
    (u : ((LocalLen.weigh Q).slotStat (RΓ F)).Agrees ∅ ps D) (d : T) :
    size (post I Q) F ps d = ENNReal.ofReal D := by
  have := h.chart hp d
  refine (elen_iso (Q.mapIso (asIso (Γπ _ d arch)).symm)).trans ?_
  rw [h.price.elen_slot r, (u.at_empty d).betti]

variable {x : I}

omit h in
/-- A list of pins at p on all but axis x. -/
def Pins (p : Nat.Primes) (x : I) (ps : List (Cut T)) : Prop :=
  (∃ vs, Gates Twist.rectangleHom vs ps ∧ vs.Nodup ∧ ∀ i, i ∈ vs ↔ i ≠ x) ∧
  ∀ i, i ≠ x →
    ∃ a ∈ ps, ∃ b, a ≤ unaryCut i (pinCut P (.finite p) b)

omit [Fintype I] [Mass P ℝ] [Apart P] [Controls P] [RefinesPole P] [PoleSite P] in
omit h [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C] in
lemma Pins.pinned (t : Pins p x ps) {qs} (r : ∀ p ∈ ps, Killed (QSlot F qs) p)
    {b} (k : Killed (QSlot F qs) (unaryCut x (pinCut P (.finite p) b))) :
    Pinned p F qs := by
  intro i
  by_cases e : i = x
  · subst i; exact ⟨_, k⟩
  obtain ⟨a,ha,b',l⟩ := t.2 i e
  exact ⟨_,(r a ha).mono l⟩

-- Cost of imposing a nearly pin-filling incident edge is small.
lemma quote (t : Pins p x ps) {z : I} (ne : x ≠ z)
    (X : Cut P) {b} (l : X ≤ pinCut P (.finite p) b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (d : T) (L : Cut Seam), L.val.Compact →
      Killed (QSlot F (seamCut x z L::ps)) (unaryCut x X) →
      ∀ ε : ℝ, mass X.val - ε ≤ mass L.val →
        fee (post I Q) F (unaryCut x X::ps) d (seamCut x z L) ≤ ENNReal.ofReal (M * ε) := by
  obtain ⟨vs,g,n,hv⟩ := t.1
  have s := h.price.agrees.gates g n
  rw [show vs.toFinsetᶜ = {x} by ext; simp [hv]] at s
  refine ⟨_,s.nonneg,fun d L hc k ε he => ?_⟩
  have nx : (x::vs).Nodup := by simp [n,hv]
  have rx : Regular F (unaryCut x X::ps) :=
    h.price.frame.gates_regular h.sheaf (.cons ⟨_, rfl⟩ g) nx
  have rl : Regular F (seamCut x z L::ps) := by
    apply h.deck.regular_forest
    refine ⟨x::vs, fun i => if i = x then 1 else 0, nx, .cons ?_ ?_⟩
    · exact .edge z (by simp [ne.symm]) ⟨_,hc,rfl⟩
    · exact List.Forall₂.imp (fun _ _ m => .mark m) g
  have lift : (unaryCut x X : Cut T) ≤ unaryCut x (pinCut P (.finite p) b) :=
    (Twist.unaryHom _).monotone' l
  have sx := h.size_eq
    (t.pinned (killed_of_subset _ (by simp)) ((killed F List.mem_cons_self).mono lift))
    rx (by simpa using s.root (Finset.mem_singleton_self x) X) d
  have sl := h.size_eq
    (t.pinned (killed_of_subset _ (by simp)) (k.mono lift)) rl
    (by
      simpa using s.leaf (Finset.mem_singleton_self x)
        (show z ∉ ({x} : Finset I) from by simp [ne.symm]) L hc.toParent) d
  have bill := fee_add_size (post I Q) F (unaryCut x X::ps) d (seamCut x z L)
  rw [size_res (qs := seamCut x z L::ps) _ _ _ _ d, sl, sx] at bill
  · apply (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    rw [add_comm, bill]
    refine le_trans ?_ ENNReal.ofReal_add_le
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp he) s.nonneg
  · simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨killed _ List.mem_cons_self,k,fun a ha => killed _ (by simp [ha])⟩
  · exact killed_of_subset _ (List.cons_subset_cons _ (by simp))

end Account
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
