module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.Fair

/-!
# Transfinite construction on a schedule
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
open Filter MeasureTheory
open scoped Topology ENNReal

open Cardinal MeasurableSpace

variable {Ω J I : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

private def cyl (b : I → Set Ω) (s : Finset (I × Bool)) : Set Ω :=
  ⋂ x ∈ s, if x.2 then b x.1 else (b x.1)ᶜ

private def Request (μ : Measure Ω) (A : Set Ω) (b : I → Set Ω) (X : Set Ω) :=
  (∀ u, ∫ x in cyl b u, sign X x ∂μ = 0) ∧
  ((∫ x, sign X x * sign A x ∂μ) = 0 →
    ∃ B, MeasurableSet[generateFrom (Set.range b)] B ∧ A =ᵐ[μ] B)

variable {s : J → Ω → ℝ}

private lemma choose_bit (hs : Stock μ s) (unc : ℵ₀ < #J) (hi : #I < #J)
    {A : Set Ω} (ha : MeasurableSet A) (b : I → Set Ω) (mb : ∀ i, MeasurableSet (b i)) :
    ∃ X : {X : Set Ω // MeasurableSet X}, Request μ A b X.val := by
  have ht : #(Finset (I × Bool)) < #J := by
    cases finite_or_infinite (I × Bool)
    · exact mk_le_aleph0.trans_lt unc
    · rw [mk_finset_of_infinite]
      simpa using mul_lt_of_lt unc.le hi ((mk_le_aleph0 (α := Bool)).trans_lt unc)
  have hm : generateFrom (Set.range b) ≤ mΩ := by
    apply generateFrom_le
    rintro _ ⟨i, rfl⟩
    exact mb i
  have me u : MeasurableSet[generateFrom (Set.range b)] (cyl b u) := by
    refine u.measurableSet_biInter (fun x _ => ?_)
    have h := measurableSet_generateFrom (Set.mem_range_self (f := b) x.1)
    split
    · exact h
    · exact h.compl
  obtain ⟨X, mx, hx⟩ := hit hs unc hm ht _ me ha
  exact ⟨⟨X, mx⟩, hx⟩

variable [LinearOrder I]

omit mΩ in
private lemma cyl_restrict (b : I → Set Ω) (i) (s : Finset I) (h : ∀ j ∈ s, j < i)
    (v : I → Bool) :
    ∃ t, cyl (fun j : Set.Iio i => b j) t = ⋂ j ∈ s, if v j then b j else (b j)ᶜ := by
  classical
  refine ⟨s.attach.image (fun j : ↥s => (⟨j, h _ j.property⟩, v j)), ?_⟩
  ext x
  simp only [cyl, Set.mem_iInter]
  constructor
  · intro hx j hj
    exact hx _ (Finset.mem_image_of_mem _ (s.mem_attach ⟨j, hj⟩))
  · intro hx k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    exact hx _ j.property

variable [WellFoundedLT I]

/-- An agenda of measurable targets repeats a representative of each event
uncountably often. -/
theorem construct (hs : Stock μ s) (unc : ℵ₀ < #J) (hi : ∀ i : I, #(Set.Iio i) < #J)
    (A : I → Set Ω) (ma : ∀ i, MeasurableSet (A i))
    (rep : ∀ D, MeasurableSet D → ∃ E, MeasurableSet E ∧ D =ᵐ[μ] E ∧
      ¬ {i | A i = E}.Countable) :
    ∃ b : I → Set Ω, Fair μ b := by
  let Ev := {X : Set Ω // MeasurableSet X}
  have step (i) (p : ∀ j : I, j < i → Ev) :
      ∃ x : Ev, Request μ (A i) (fun j : Set.Iio i => (p _ j.property).val) x.val :=
    choose_bit hs unc (hi i) (ma i) _ fun _ => (p _ _).property
  choose next spec using step
  let g : I → Ev := wellFounded_lt.fix next
  let b i := (g i).val
  have mb i : MeasurableSet (b i) := (g i).property
  have ok i : Request μ (A i) (fun j : Set.Iio i => b j) (b i) := by
    have eq : b i = (next i fun j _ => g j).val :=
      congrArg Subtype.val (wellFounded_lt.fix_eq next i)
    rw [eq]
    exact spec i (fun j _ => g j)
  have halves i : Halve μ b i := by
    intro t h v
    obtain ⟨u, e⟩ := cyl_restrict b i t h v
    rw [← e]
    exact (ok i).1 u
  refine ⟨b, mb, halve_prob mb halves, ?_⟩
  intro D md
  obtain ⟨E, me, de, many⟩ := rep D md
  have small := (stock_of_halve mb halves).countable (sign_mem me)
  obtain ⟨i, ei, hi⟩ : ∃ i, A i = E ∧ ∫ x, sign (b i) x * sign E x ∂μ = 0 := by
    by_contra! h
    exact many (small.mono (fun i him => h i him))
  subst E
  obtain ⟨X, mx, ax⟩ := (ok i).2 hi
  refine ⟨X, generateFrom_mono ?_ _ mx, de.trans ax⟩
  rintro _ ⟨j, rfl⟩
  exact Set.mem_range_self _

/-- Maharam criterion: an orthogonal family of signs as large as the
space (uncountable) suffices to find as many generating fair bits. -/
theorem generation [LinearOrder J] [WellFoundedLT J] (hs : Stock μ s)
    (unc : ℵ₀ < #J) (hi : ∀ i : J, #(Set.Iio i) < #J)
    (h : #(Lp ℝ 2 μ) ≤ #J) : ∃ b : J → Set Ω, Fair μ b := by
  have : Infinite J := infinite_iff.mpr unc.le
  have he : #(Lp ℝ 2 μ × J) ≤ #J := by
    simpa using (mul_le_mul_left h (#J)).trans (mul_eq_self unc.le).le
  obtain ⟨e⟩ := (le_def _ _).mp he
  let val (x : Lp ℝ 2 μ) : Set Ω := {a | x a = 1}
  have mv x : MeasurableSet (val x) :=
    measurableSet_eq_fun (Lp.stronglyMeasurable x).measurable measurable_const
  let A i := val (Function.invFun e i).1
  refine construct hs unc hi A (fun _ => mv _) (fun D md => ?_)
  let x := (sign_mem (μ := μ) md).toLp _
  refine ⟨val x, mv x, ?_, ?_⟩
  · filter_upwards [(sign_mem (μ := μ) md).coeFn_toLp] with a ha
    change (a ∈ D) = (x a = 1)
    by_cases hx : a ∈ D <;> norm_num [x, ha, sign, hx]
  · let f : J → {i | A i = val x} := fun j => ⟨e (x, j), by
      simp [A, Function.leftInverse_invFun e.injective (x, j)]⟩
    intro hf
    have inj : Function.Injective f := fun _ _ hij =>
      congrArg Prod.snd (e.injective (congrArg Subtype.val hij))
    exact unc.not_ge ((mk_le_of_injective inj).trans
      (mk_le_aleph0_iff.mpr hf))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
