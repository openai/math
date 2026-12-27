module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Motion

/-!
# A cost-closed archimedean hull
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable (R : Realization)

variable {R} {s t : Set (Word R)} {x y : End R.W.arch}

section
set_option backward.isDefEq.respectTransparency true

/-- The archimedean cost closure, using only the tame inputs. -/
def hut (s : Set (Word R)) : Subalgebra ℝ (End R.W.arch) :=
  (Algebra.adjoin ℝ (arch R '' {x | x ∈ s ∧ x.asHom.IsTame})).topologicalClosure

theorem hut_closed (s : Set (Word R)) : IsClosed (hut s : Set (End R.W.arch)) :=
  Subalgebra.isClosed_topologicalClosure _

theorem mem_hut {f : Word R} (hf : f ∈ s) (ht : f.asHom.IsTame) :
    arch R f ∈ hut s :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin ⟨f,⟨hf,ht⟩,rfl⟩)

theorem hut_le {A : Subalgebra ℝ (End R.W.arch)}
    (c : IsClosed (A : Set (End R.W.arch)))
    (h : ∀ f ∈ s, f.asHom.IsTame → arch R f ∈ A) : hut s ≤ A :=
  Subalgebra.topologicalClosure_minimal (Algebra.adjoin_le (by
    rintro _ ⟨f,⟨a,b⟩,rfl⟩; exact h _ a b)) c

theorem hut_mono : Monotone (hut (R := R)) :=
  fun _ _ k => hut_le (hut_closed _) fun _ hf => mem_hut (k hf)

theorem hut_induction (P : End R.W.arch → Prop) (hx : x ∈ hut s)
    (arch_mem : ∀ f ∈ s, f.asHom.IsTame → P (arch R f))
    (scalar : ∀ a : ℝ, P (algebraMap ℝ _ a))
    (add : ∀ {x y}, P x → P y → P (x + y))
    (mul : ∀ {x y}, P x → P y → P (x * y))
    (c : IsClosed {x | P x}) : P x :=
  let A : Subalgebra ℝ (End R.W.arch) :=
    { carrier := {x | P x}
      mul_mem' := mul
      add_mem' := add
      algebraMap_mem' := scalar }
  hut_le (A := A) c arch_mem hx

theorem hut_comm (hx : x ∈ hut s) (h : ∀ f ∈ s, Commute (arch R f) y) : Commute x y :=
  hut_induction (Commute · y) hx (fun f hf _ => h f hf) (Algebra.commutes · y)
    Commute.add_left Commute.mul_left (isClosed_eq (by fun_prop) (by fun_prop))

end

theorem hut_comm_hut (hx : x ∈ hut s) (hy : y ∈ hut t)
    (h : ∀ f ∈ s, ∀ g ∈ t, Commute f g) : Commute x y :=
  hut_comm hx fun f hf => (hut_comm hy fun g hg => (h f hf g hg).symm.map _).symm

theorem hut_move (γ : R.Γ) (hx : x ∈ hut s) (h : ∀ f ∈ s, moveWord γ f ∈ t) :
    R.archAction.oper γ x ∈ hut t :=
  hut_le (A := (hut t).comap (R.archAction.oper γ).toAlgHom)
    ((hut_closed t).preimage (continuous_arch γ))
    (fun f hf ht => mem_hut (h f hf) (Word.tame_move γ ht)) hx

theorem hut_fixed (γ : R.Γ) (hx : x ∈ hut s) (h : ∀ f ∈ s, moveWord γ f = f) :
    R.archAction.oper γ x = x := by
  refine hut_induction (fun x => R.archAction.oper γ x = x) hx
    (fun f hf _ => congrArg (arch R) (h f hf)) (R.archAction.oper γ).commutes
    (fun {_ _} hx hy => by rw [map_add,hx,hy]) (fun {_ _} hx hy => by rw [map_mul,hx,hy])
    (isClosed_eq (continuous_arch γ) continuous_id)

theorem hut_paint (hx : x ∈ hut s) (h : ∀ f ∈ s, Standard f) : R.paint.Operator x :=
  hut_le (A := R.paint.algebra) R.paint.operator_isClosed (fun f hf _ => h f hf) hx

/-- Countably directed union. -/
theorem hut_of_iUnion {ι : Type*} (s : ι → Set (Word R))
    (d : ∀ c : Set ι, c.Countable → ∃ j, ∀ i ∈ c, s i ⊆ s j)
    (hx : x ∈ hut (⋃ i, s i)) : ∃ i, x ∈ hut (s i) := by
  have fuse {x y : End R.W.arch} (hx : ∃ i, x ∈ hut (s i)) (hy : ∃ i, y ∈ hut (s i)) :
      ∃ i, x ∈ hut (s i) ∧ y ∈ hut (s i) := by
    obtain ⟨a,hx⟩ := hx
    obtain ⟨b,hy⟩ := hy
    obtain ⟨j,h⟩ := d {a,b} (by simp)
    exact ⟨j,hut_mono (h a (by simp)) hx,hut_mono (h b (by simp)) hy⟩
  refine hut_induction (fun x => ∃ i, x ∈ hut (s i)) hx ?_ ?_ ?_ ?_ ?_
  · intro f hf ht
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hf
    exact ⟨i,mem_hut hi ht⟩
  · exact fun a => let ⟨j,_⟩ := d ∅ Set.countable_empty; ⟨j,Subalgebra.algebraMap_mem _ _⟩
  · exact fun hx hy => let ⟨j,a,b⟩ := fuse hx hy; ⟨j,add_mem a b⟩
  · exact fun hx hy => let ⟨j,a,b⟩ := fuse hx hy; ⟨j,mul_mem a b⟩
  · rw [← isSeqClosed_iff_isClosed]
    intro u v h lim
    choose i hi using (show ∀ n, ∃ i, u n ∈ hut (s i) from h)
    obtain ⟨j,hj⟩ := d _ (Set.countable_range i)
    exact ⟨j,(hut_closed _).mem_of_tendsto lim <| .of_forall fun n =>
      hut_mono (hj _ (Set.mem_range_self n)) (hi n)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
