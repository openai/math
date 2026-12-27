module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Size
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PackPool

/-!
# A model and axis choices for the arithmetic recurrence

Extends the integral context with width equality, sequence of axes
and spare axis; also a fresh pool. These choices are used simultaneously.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

structure Basin extends Context where
  width : R.b = b₀
  axis : ℕ ↪ ℝ
  mono : StrictMono axis
  live : ∀ n, axis n ∈ model.axes
  spare : ℝ
  spare_live : spare ∈ model.axes
  spare_fresh : spare ∉ Set.range axis
  choice : Pool toContext
  choice_free : Disjoint choice.active (insert spare (Set.range axis))

namespace Basin

variable (B : Basin)

theorem spare_ne (n : ℕ) : B.spare ≠ B.axis n :=
  fun e => B.spare_fresh ⟨_,e.symm⟩

theorem range_axis_subset : Set.range B.axis ⊆ B.model.axes := by
  rintro _ ⟨n,rfl⟩
  exact B.live n

/-- Uncountable supply yields increasing axes. -/
theorem increasing {s : Set ℝ} (h : ¬ s.Countable) :
    ∃ f : ℕ → s, StrictMono f := by
  obtain ⟨x, hx⟩ : ∃ x : s, ∀ q : ℚ, (q:ℝ) < x → ∃ y : s, y < x ∧ (q:ℝ) < y := by
    by_contra! hn
    choose g hg hg' using hn
    have hm : StrictMono g := by
      intro x y hxy
      exact_mod_cast (hg x).trans_le (hg' y x hxy)
    exact h hm.injective.countable
  obtain ⟨q,hq⟩ := exists_rat_lt (x : ℝ)
  obtain ⟨y,hy,-⟩ := hx q hq
  let : NoMaxOrder (Set.Iio x) := ⟨by
    intro z
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (z.val : ℝ) < x from z.property)
    obtain ⟨z',hz,lt⟩ := hx q hq'
    exact ⟨⟨z',hz⟩, hq.trans lt⟩⟩
  obtain ⟨f,hf,-⟩ := Nat.exists_strictMono' (⟨y,hy⟩ : Set.Iio x)
  exact ⟨fun n => (f n).val, hf⟩

/-- Complete the context, with axes avoiding a specified countable
set even after spreads. -/
@[instance_reducible] def avoided (C : Context) (h : C.R.b = b₀) {s : Set ℝ} (hs : s.Countable) :
    { B : Basin // Disjoint (B.model.spread (insert B.spare (Set.range B.axis))) s ∧
      Disjoint B.choice.supp s } :=
  let t := {x ∈ C.model.axes | Disjoint (C.model.pool x) s}
  have ht : ¬ t.Countable := by
    intro hf
    refine C.model.not_countable_axes (Set.Countable.mono ?_
      (hf.union (Pool.countable_blocked C hs)))
    intro x hx
    by_cases e : Disjoint (C.model.pool x) s
    · exact Or.inl ⟨hx,e⟩
    · exact Or.inr ⟨hx,e⟩
  let f := (increasing ht).choose
  have hf : StrictMono f := (increasing ht).choose_spec
  let r : ℝ := f 0
  let g : ℕ ↪ ℝ :=
    ⟨fun n => f (n+1), fun _ _ h' => Nat.succ_injective (hf.injective (Subtype.ext h'))⟩
  let p := insert r (Set.range g)
  have hP : ∃ P : Pool C, Disjoint P.supp (p ∪ s) :=
    Pool.exists_disjoint C (((Set.countable_range _).insert _).union hs)
  ⟨{ toContext := C
     width := h
     axis := g
     mono := fun _ _ l => hf (Nat.succ_lt_succ l)
     live := fun n => (f (n+1)).property.1
     spare := r
     spare_live := (f 0).property.1
     spare_fresh := by
       rintro ⟨n,e⟩
       have : r < g n := hf (Nat.zero_lt_succ _)
       exact this.ne' e
     choice := hP.choose
     choice_free := hP.choose_spec.mono hP.choose.active_subset_supp Set.subset_union_left },
   by
     change Disjoint (C.model.spread p) s ∧ Disjoint hP.choose.supp s
     refine ⟨Set.disjoint_left.mpr ?_,hP.choose_spec.mono_right Set.subset_union_right⟩
     intro x hx
     obtain ⟨y,hy,hxy⟩ := C.model.mem_spread.mp hx
     have : Disjoint (C.model.pool y) s := by
       rcases hy with rfl | ⟨n,rfl⟩
       · exact (f 0).property.2
       · exact (f (n+1)).property.2
     exact Set.disjoint_left.mp this hxy⟩

/-- Complete any nominal context to a Basin. -/
@[instance_reducible] def ofContext (C : Context) (h : C.R.b = b₀) : Basin :=
  (avoided C h Set.countable_empty).val

/-- The context is kept literally, so ambient choices are unchanged. -/
@[simp] theorem ofContext_toContext (C : Context) (h : C.R.b = b₀) :
    (ofContext C h).toContext = C := rfl

end Basin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
