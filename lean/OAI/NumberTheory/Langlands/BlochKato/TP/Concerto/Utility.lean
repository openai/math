module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Defs

/-! Solutions under changes of active vertices and tests. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Concerto

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)
variable {S T : Finset ℕ} {t t' : C.Test} {z : C.Score}

theorem horizontal_move {x y} {e : C.Edge x y} {u v} (h : C.Horizontal e u v) (m : E.M) :
    C.Horizontal e (m • u) (m • v) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun k => ?_)
  unfold costGear
  simpa only [mul_smul,mem_ofPred_eq,Pi.smul_apply] using E.valid.residual m
    {m | (m • u k, m • v (C.lag e k)) ∈ C.gear e k}

theorem plays_move (h : C.Plays S t z) (m : E.M) : C.Plays S t (m • z) :=
  ⟨fun x hx => by simp [h.1 _ hx],
    fun x hx y hy _ h' => C.horizontal_move (h.2 _ hx _ hy _ h') m⟩

theorem solution_iff :
    C.Solution S t z ↔ (∀ x ∈ S, z x ∈ (C.tune x).tame) ∧ C.Plays S t z :=
  ⟨fun h => ⟨fun x _ => C.stage_eval h.1 x,h.2⟩,
    fun h => ⟨ACloud.pi_tame_finite _ S _ h.1 h.2.1,h.2⟩⟩

theorem plays_keep (h : C.Plays T t z) (st : S ⊆ T) : C.Plays S t (C.keep S z) := by
  refine ⟨fun x hx => ite_eq_right hx, fun x hx y hy e he => ?_⟩
  simpa only [keep_apply,ite_eq_left hx,ite_eq_left hy] using h.2 x (st hx) y (st hy) e he

theorem solution_keep (h : C.Solution T t z) (st : S ⊆ T) :
    C.Solution S t (C.keep S z) := by
  rw [C.solution_iff]
  refine ⟨fun x hx => ?_,C.plays_keep h.2 st⟩
  rw [keep_apply,ite_eq_left hx]
  exact C.stage_eval h.1 x

theorem plays_keep_self (h : C.Plays S t z) : C.keep S z = z := by
  funext x
  rw [keep_apply]
  split
  · rfl
  · exact (h.1 _ ‹_›).symm

theorem recovers_refl (S : Finset ℕ) (t) : C.Recovers S S t :=
  ⟨fun _ h => C.solution_keep h (by simp),fun _ h _ k e =>
      (C.plays_keep_self h.2).symm.trans (e.trans (C.plays_keep_self k.2)),
    fun _ h => ⟨_,h,C.plays_keep_self h.2⟩⟩

variable {C}

theorem Recovers.trans {U} (ut : C.Recovers U T t)
    (ts : C.Recovers T S t) (st : S ⊆ T) : C.Recovers U S t := by
  have e : C.keep S ∘ C.keep T = C.keep S := by
    funext z x
    by_cases hx : x ∈ S
    · simp [keep_apply,hx,st hx]
    · simp [keep_apply,hx]
  simpa only [e,Recovers] using Set.BijOn.comp ts ut

theorem recovers_of_insert (st : S ⊆ T)
    (step : ∀ V, S ⊆ V → V ⊆ T → ∀ x ∈ T, x ∉ V → C.Recovers (insert x V) V t) :
    C.Recovers T S t := by
  suffices ∀ U : Finset ℕ, U ⊆ T → C.Recovers (U ∪ S) S t by
    simpa [Finset.union_eq_left.mpr st] using this T (by simp)
  intro U
  induction U using Finset.induction_on with
  | empty => intro _; simp [C.recovers_refl]
  | @insert x U hx ih =>
    rw [Finset.insert_union, Finset.insert_subset_iff]
    rintro ⟨xT,uT⟩
    by_cases h : x ∈ U ∪ S
    · rw [Finset.insert_eq_of_mem h]
      exact ih uT
    · have sb : S ⊆ U ∪ S := Finset.subset_union_right
      exact (step _ sb (Finset.union_subset uT st) x xT h).trans (ih uT) sb

theorem Ready.hall_eq (h : C.Ready S t) (h' : C.Ready S t')
    (same : ∀ z, C.Solution S t z ↔ C.Solution S t' z) :
    C.hall S t = C.hall S t' := by
  ext r z
  rw [h.ball,h'.ball]
  exact ⟨fun w => ⟨w.1,((same _).mp ⟨C.stage.bounded w.1,w.2⟩).2⟩,
    fun w => ⟨w.1,((same _).mpr ⟨C.stage.bounded w.1,w.2⟩).2⟩⟩

def Recovers.equiv (r : C.Recovers T S t) (big : C.Ready T t) (small : C.Ready S t) :
    (C.hall T t).tame ≃ₗ[E.R] (C.hall S t).tame :=
  LinearEquiv.ofBijective
    (((C.keep S).comp (C.hall T t).tame.subtype).codRestrict _
      (fun z => small.tame.mpr (r.1 (big.tame.mp z.property))))
    ⟨fun z z' e => Subtype.ext (r.2.1 (big.tame.mp z.property) (big.tame.mp z'.property)
      (congrArg Subtype.val e)),
     fun z => by
       obtain ⟨u,h,e⟩ := r.2.2 (small.tame.mp z.property)
       exact ⟨⟨u,big.tame.mpr h⟩,Subtype.ext e⟩⟩
end Concerto

end OAI.NumberTheory.Langlands.BlochKato.TP
