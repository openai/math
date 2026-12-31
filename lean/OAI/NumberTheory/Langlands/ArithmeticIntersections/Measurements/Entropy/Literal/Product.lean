module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Basic

/-!
# K products of independent pads
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Literal

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue}
variable {I L M : Type} [Finite L] [Finite M]

section
variable (p : Pad V L) (e : M ≃ L)

private lemma pad_bij_price (q i) :
    ((p.pull e).pack q i).price = (p.pack q i).price :=
  Probe.price_pull_equiv e _

lemma pad_bij_nice (h : p.Nice) : (p.pull e).Nice :=
  ⟨h.ok.pull _, fun q i => (h.nonneg q i).trans_eq (pad_bij_price p e q i).symm⟩

lemma pad_bij_rate : (p.pull e).rate = p.rate := by
  simp only [Pad.rate,PF.Samples.price,pad_bij_price]

lemma pad_bij_avg (q) : (p.pull e).avg q = p.avg q := by
  unfold Pad.avg Pad.heat
  congr 1
  funext
  simp only [pad_bij_price]

lemma pad_bij_loss (q) : (p.pull e).loss q = p.loss q := by
  simp [Pad.loss,pad_bij_rate,pad_bij_avg]

end

variable {X : I → Type} [∀ i, Finite (X i)]

/-- Stack a family of independent pads, given the product coordinates. -/
def stacked (e : L ≃ ∀ i, X i) (g : ∀ i, Pad V (X i)) : Pad V L :=
  ⨆ i, (g i).pull fun x => e x i

variable [Finite I]

lemma stacked_bij (e : L ≃ ∀ i, X i) (g : ∀ i, Pad V (X i)) (f : M ≃ L) :
    (stacked e g).pull f = stacked (f.trans e) g := by
  simp only [stacked,pad_pull_iSup,pad_pull_comp]
  rfl


lemma stacked_split [DecidableEq I] (e : L ≃ ∀ i, X i)
    (g : ∀ i, Pad V (X i)) (i : I) :
    stacked e g = ((g i).both
      (stacked (X := fun j : {j // j ≠ i} => X j) (Equiv.refl _) (fun j => g j))).pull
        (e.trans (Equiv.piSplitAt i X)) := by
  have split (f : I → Pad V L) :
      (⨆ j, f j) = f i ⊔ ⨆ j : {j // j ≠ i}, f j := by
    refine le_antisymm (iSup_le fun j => ?_)
      (sup_le (le_iSup _ _) (iSup_le fun _ => le_iSup _ _))
    by_cases h : j = i
    · exact h ▸ le_sup_left
    · exact le_sup_of_le_right (le_iSup (fun j : {j // j ≠ i} => f j) ⟨j,h⟩)
  simp only [stacked,Pad.both,Pad.pull_sup,pad_pull_comp,pad_pull_iSup]
  exact split _

omit [VerticalSystem] in
lemma finsum_split {A : Type*} [AddCommMonoid A] (u : I → A) (i) :
    ∑ᶠ j, u j = u i + ∑ᶠ j : {j // j ≠ i}, u j := by
  classical
  cases nonempty_fintype I
  simpa only [finsum_eq_sum_of_fintype] using Fintype.sum_eq_add_sum_subtype_ne u i


private lemma stacked_spec (e : L ≃ ∀ i, X i) (g : ∀ i, Pad V (X i))
    (h : ∀ i, (g i).Nice) :
    (stacked e g).Nice ∧
    (stacked e g).rate = ∑ᶠ i, (g i).rate ∧
    ∀ p, (stacked e g).avg p = ∑ᶠ i, (g i).avg p := by
  classical
  induction hn : Nat.card I using Nat.strongRecOn generalizing I L with
  | ind n ih =>
    cases isEmpty_or_nonempty I with
    | inl _ =>
      let b : L ≃ Unit := e.trans ⟨fun _ => (),fun _ j => isEmptyElim j,
        fun _ => funext fun j => isEmptyElim j, fun _ => rfl⟩
      rw [show stacked e g = (⊥ : Pad V Unit).pull b by simp [stacked]]
      cases nonempty_fintype I
      refine ⟨pad_bij_nice _ _ Pad.nice_unit, ?_,?_⟩
      · rw [pad_bij_rate]; simp [finsum_eq_sum_of_fintype]
      · intro; rw [pad_bij_avg]; simp [finsum_eq_sum_of_fintype]
    | inr hi =>
      obtain ⟨i⟩ := hi
      have hlt : Nat.card {j // j ≠ i} < n := by
        cases nonempty_fintype I
        rw [← hn,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt (x := i) (by simp)
      obtain ⟨nice,rate,avg⟩ := ih _ hlt (X := fun j : {j // j ≠ i} => X j)
        (Equiv.refl _) (fun j => g j) (fun j => h j) rfl
      rw [stacked_split e g i]
      refine ⟨pad_bij_nice _ _ ((h i).both nice), ?_,fun _ => ?_⟩
      · rw [pad_bij_rate,(h i).rate_both nice,rate]
        symm; exact finsum_split _ i
      · rw [pad_bij_avg,(h i).avg_both nice,avg]
        symm; exact finsum_split _ i


section
variable (e : L ≃ ∀ i, X i) (g : ∀ i, Pad V (X i)) (h : ∀ i, (g i).Nice)
include h

lemma stacked_nice : (stacked e g).Nice := (stacked_spec e g h).1

lemma stacked_rate : (stacked e g).rate = ∑ᶠ i, (g i).rate := (stacked_spec e g h).2.1

lemma stacked_avg (p) : (stacked e g).avg p = ∑ᶠ i, (g i).avg p := (stacked_spec e g h).2.2 p

lemma stacked_loss (p) : (stacked e g).loss p = ∑ᶠ i, (g i).loss p := by
  cases nonempty_fintype I
  simp only [Pad.loss,stacked_rate _ _ h,stacked_avg _ _ h,finsum_eq_sum_of_fintype,
    Finset.sum_sub_distrib]

end

/-! ## Recipes -/

namespace Step

variable {u : I → Bundle V} (s : Step u)

def incoming : Quiver V s.frame.C s.L :=
  ∑ᶠ i, (u i).file.q.send (s.slot i) (s.pr i) (s.offset i)

lemma file_q : s.file.q = s.incoming + s.outputs := rfl

lemma outputs_eq : s.outputs = s.added.send s.extra id 0 := rfl


lemma realizes_slot {ρ} (h : s.frame.Realizes ρ) (i) :
    (u i).file.A.Realizes (ρ ∘ s.slot i) :=
  fun a b e => h (s.slot i a) (s.slot i b) (Frame.Parallel.earlier i e)

lemma realizes_extra {ρ} (h : s.frame.Realizes ρ) :
    s.tail.Realizes (ρ ∘ s.extra) :=
  fun a b e => h (s.extra a) (s.extra b) e

lemma slot_lt_extra {ρ} (h : s.frame.Realizes ρ) (i a b) :
    ρ (s.slot i a) < ρ (s.extra b) :=
  h _ _ trivial

omit [Finite I] in
lemma pr_surjective (i) : Function.Surjective (s.pr i) := by
  classical
  intro x
  refine ⟨s.proj.symm (Function.update (fun _ => Classical.ofNonempty) i x), ?_⟩
  simp [pr]

lemma y_port (i) :
    (s.pass i (u i).port).y = Dial.wire s.extra (s.pos i) := by
  simp [pass,offset]

lemma x_port (i) : (s.pass i (u i).port).x = 0 := by
  simp [pass,(u i).axial]

lemma incoming_le : s.incoming ≤ s.file.q := by
  rw [s.file_q]
  exact le_self_add

lemma outputs_le : s.outputs ≤ s.file.q := by
  rw [s.file_q]
  exact le_add_self


lemma pass_le (i) :
    (u i).file.q.send (s.slot i) (s.pr i) (s.offset i) ≤ s.incoming := by
  rw [incoming,finsum_split _ i]
  exact le_self_add

lemma pass_incoming (i) {r} (m : r ∈ (u i).file.q) :
    s.pass i r ∈ s.incoming :=
  Multiset.mem_of_le (s.pass_le i) (Quiver.mem_send _ _ _ _ m)

lemma pass_mem (i) {r} (m : r ∈ (u i).file.q) :
    s.pass i r ∈ s.file.q :=
  Multiset.mem_of_le s.incoming_le (s.pass_incoming i m)

lemma write_output {r} (m : r ∈ s.added) : s.write r ∈ s.outputs :=
  Multiset.mem_map.mpr ⟨_,m,rfl⟩

lemma write_mem {r} (m : r ∈ s.added) : s.write r ∈ s.file.q :=
  Multiset.mem_of_le s.outputs_le (s.write_output m)

lemma ports_le : s.ports ≤ s.incoming := by
  cases nonempty_fintype I
  simp only [ports,incoming,finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [pass] using (Quiver.mem_send (s.slot i) (s.pr i) (s.offset i) _ (u i).mem)

lemma separates (h : ∀ i, (u i).file.q.Separates) : s.file.q.Separates :=
  fun _ _ k => s.proj.injective (funext fun i => h i _ _ fun _ m => k _ (s.pass_mem i m))

lemma board_outputs (σ) : s.outputs.board σ = s.added.board (σ ∘ s.extra) := by
  simp [outputs_eq,Quiver.board_send,pad_pull_id]


lemma board_incoming (σ) :
    s.incoming.board σ = stacked s.proj fun i =>
      ((u i).file.q.board (σ ∘ s.slot i)).vert (s.offset i σ) := by
  simp only [incoming,Quiver.board_finsum,Quiver.board_send,Pad.vert_pull]
  rfl

/-- Outputs idle when fresh scales are zero, even versus just incoming ports. -/
lemma outputs_idle [Kit V] {σ} (h : σ ∘ s.extra = 0) :
    s.outputs.board σ ≤ s.ports.board σ := by
  rw [board_outputs,h]
  refine (Kit.idle s.reads).trans ?_
  rw [axis_iSup]
  apply iSup_le
  intro i
  have m : s.pass i (u i).port ∈ s.ports :=
    Quiver.mem_finsum.mpr ⟨i,Multiset.mem_singleton_self _⟩
  refine le_trans ?_ (Quiver.le_board _ m σ)
  convert (s.pass i (u i).port).axis_le (s.x_port i) σ using 2
  · rfl
  rw [s.y_port,Dial.wire_apply,h,map_zero]

lemma board_idle [Kit V] {σ} (h : σ ∘ s.extra = 0) :
    s.file.q.board σ = s.incoming.board σ := by
  rw [file_q,Quiver.board_add]
  exact sup_eq_left.mpr ((s.outputs_idle h).trans (Quiver.board_mono _ _ s.ports_le σ))


end Step

lemma Generated.separates {special : File V → Prop}
    {F : File V} (h : Generated special F)
    (sep : ∀ F, special F → F.q.Separates) :
    F.q.Separates := by
  induction h with
  | ordinary => assumption
  | special _ hs => exact sep _ hs
  | step _ s _ ih => exact s.separates ih

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
