module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Finsupp
public import OAI.NumberTheory.Langlands.MP
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Order-indiscernible placements

Ultrafilter on placement data for epochs indexed by ℝ. Raw times have
order-indiscernible joint laws: finite ordered samples have the law of the
ordered product of a fixed free ultrafilter on ℝ. Time gaps between successive
samples tend to infinity. To keep cardinality of the index set down to continuum
we use placements of finite support.

We construct this by requiring a conditional law against *any* tests involving
the preceding coordinates. Finite satisfiability follows by placing the relevant
coordinates in order.

We also consider times recentered so epoch zero lies at time zero; then we only
claim indiscernibility on translation-invariant tests.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Filter

/-- Index set of placements. -/
abbrev Place := ℝ →₀ ℝ

open Cardinal in
theorem place_small : #Place ≤ 𝔠 := by simp [Place, mk_real]

/-- Free shift law on ℝ. -/
private def free : UFrame ℝ := ⟨Ultrafilter.of atTop⟩

private structure Test where
  i : ℝ
  p : Place → ℝ → Prop
  dep {a b : Place} : (∀ j < i, a j = b j) → p a = p b

private def Pass (a : Place) (t : Test) : Prop :=
  t.p a (a t.i) ↔ ∀ᶠ x in free.f, t.p a x

private theorem exists_pass (s : Finset Test) :
    ∃ a, ∀ t ∈ s, Pass a t := by
  suffices ∀ u : Finset ℝ, ∃ a, ∀ t ∈ s, t.i ∈ u → Pass a t by
    obtain ⟨a, ha⟩ := this (s.image Test.i)
    exact ⟨a, fun t ht => ha t ht (Finset.mem_image_of_mem _ ht)⟩
  intro u
  induction u using Finset.induction_on_max with
  | empty => exact ⟨0, by simp⟩
  | insert i u hi ih =>
    obtain ⟨a, ha⟩ := ih
    have : ∀ᶠ x in free.f, ∀ t ∈ s, (t.p a x ↔ ∀ᶠ y in free.f, t.p a y) := by
      rw [eventually_all_finset]
      intro t _
      by_cases h : ∀ᶠ y in free.f, t.p a y
      · exact h.mono fun _ h' => iff_of_true h' h
      · exact (Ultrafilter.eventually_not.mpr h).mono fun _ h' => iff_of_false h' h
    obtain ⟨x, hx⟩ := this.exists
    refine ⟨a.update i x, ?_⟩
    intro t ht h
    rcases Finset.mem_insert.mp h with he | hu
    · subst i
      unfold Pass
      rw [t.dep (b := a), Finsupp.update_apply, ite_eq_left rfl]
      · exact hx t ht
      intro j hj
      rw [Finsupp.update_apply, ite_eq_right hj.ne]
    · have hti := hi t.i hu
      unfold Pass
      rw [t.dep (b := a), Finsupp.update_apply, ite_eq_right hti.ne]
      · exact ha t ht hu
      intro j hj
      rw [Finsupp.update_apply, ite_eq_right (hj.trans hti).ne]

private def sample (s : Finset Test) : Place := (exists_pass s).choose

/-- The placement ultrafilter. -/
def orderFrame : UFrame Place :=
  ⟨(Ultrafilter.of atTop).map sample⟩

private theorem conditional (i : ℝ) (p : Place → ℝ → Prop)
    (hp : ∀ a b : Place, (∀ j < i, a j = b j) → p a = p b) :
    ∀ᶠ a : Place in orderFrame.f, (p a (a i) ↔ ∀ᶠ x in free.f, p a x) := by
  let t : Test := ⟨i, p, hp _ _⟩
  change ∀ᶠ s : Finset Test in (Ultrafilter.of atTop).toFilter, Pass (sample s) t
  apply Ultrafilter.of_le
  filter_upwards [eventually_finset_mem_atTop t] with s hs
  exact (exists_pass s).choose_spec t hs

private theorem gap {i j : ℝ} (h : i < j) :
    Tendsto (fun a : Place => a j - a i) orderFrame.f atTop := by
  rw [tendsto_atTop]
  intro r
  have := conditional j (fun a x => r ≤ x - a i) (fun a b he => by rw [he _ h])
  filter_upwards [this] with a ha
  apply ha.mpr
  apply Ultrafilter.of_le
  filter_upwards [eventually_ge_atTop (r + a i)] with x hx
  exact le_sub_iff_add_le.mpr hx

instance : orderFrame.CI :=
  ⟨_, tendsto_nat_floor_atTop.comp (gap zero_lt_one)⟩

variable {κ : Type} [LinearOrder κ] {e e' : κ → ℝ}

private theorem indisc_aux (he : StrictMono e) (he' : StrictMono e')
    (p : (κ → ℝ) → Prop) (s : Finset κ)
    (hp : ∀ a b : κ → ℝ, (∀ i ∈ s, a i = b i) → (p a ↔ p b)) :
    (∀ᶠ a : Place in orderFrame.f, p (a ∘ e)) ↔ ∀ᶠ a : Place in orderFrame.f, p (a ∘ e') := by
  induction s using Finset.induction_on_max generalizing p with
  | empty => exact eventually_congr (Eventually.of_forall fun a => hp _ _ (by simp))
  | insert i s hi ih =>
    let q (x : κ → ℝ) := ∀ᶠ z in free.f, p (Function.update x i z)
    have un (e : κ → ℝ) (he : StrictMono e) :
        (∀ᶠ a : Place in orderFrame.f, p (a ∘ e)) ↔ ∀ᶠ a : Place in orderFrame.f, q (a ∘ e) := by
      have h := conditional (e i) (fun a z => p (Function.update (a ∘ e) i z))
        (fun a b hab => by
          funext z
          apply propext
          apply hp
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · simp
          · simp [(hi _ hj).ne, hab _ (he (hi _ hj))])
      apply eventually_congr
      filter_upwards [h] with a ha
      change p (Function.update _ _ ((a ∘ e) i)) ↔ _ at ha
      rwa [Function.update_eq_self] at ha
    rw [un e he, un e' he']
    apply ih
    intro a b hab
    apply eventually_congr
    apply Eventually.of_forall
    intro z
    apply hp
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp
    · simp [(hi _ hj).ne, hab _ hj]

/-- Recentered placement time. -/
def clock (a : Place) (i : ℝ) : ℝ := a i - a 0

@[simp]
theorem clock_zero (a : Place) : clock a 0 = 0 := sub_self _

theorem clock_gap {i j : ℝ} (h : i < j) :
    Tendsto (fun a => clock a j - clock a i) orderFrame.f atTop := by
  simpa [clock] using gap h

/-- Translation-invariant functions of finite ordered samples of the clock have
sample-independent law. -/
theorem clock_indisc [Finite κ] {α : Type*} (he : StrictMono e) (he' : StrictMono e')
    (f : (κ → ℝ) → α)
    (hf : ∀ (a : κ → ℝ) (c : ℝ), f (fun i => a i + c) = f a) :
    orderFrame.f.map (fun a => f (clock a ∘ e)) = orderFrame.f.map (fun a => f (clock a ∘ e')) := by
  have un (e : κ → ℝ) : (fun a => f (clock a ∘ e)) = (fun a : Place => f (a ∘ e)) := by
    funext a
    simp only [Function.comp_def, clock, sub_eq_add_neg]
    exact hf (a ∘ e) _
  rw [un, un]
  ext s
  let := Fintype.ofFinite κ
  exact indisc_aux he he' (fun x => f x ∈ s) Finset.univ (by
    intro a b hab
    have : a = b := funext fun i => hab i (Finset.mem_univ _)
    rw [this])

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
end
end

/-!
## Folding profiles onto the time line

To add epochs we translate and add single profiles. Mass adds. Joins are
preserved eventually, since supports then separate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Langlands

open Packet Filter

variable {G ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Pure time shift. -/
def pureTime (t : ℝ) : TimeGroup G := (Multiplicative.ofAdd t, 1)

/-- Place each profile at its epoch's time and add. -/
def merge (a : ι → ℝ) (f : MP G ι) : Profile G :=
  f.sum fun i p => p.right (pureTime (a i))

theorem mass_merge [CompactSpace G] (a : ι → ℝ) (f : MP G ι) :
    (merge a f).mass = f.mass := by
  simp [merge, Finsupp.mass, Finsupp.sum, Profile.mass_sum]

set_option backward.isDefEq.respectTransparency.types false in
theorem merge_single (a : ι → ℝ) (i : ι) (f : Profile G) :
    merge a (.single i f) = f.right (pureTime (a i)) := by
  simp [merge]

theorem merge_mapDomain (a : ι → ℝ) (e : κ → ι) (f : MP G κ) :
    merge a (f.mapDomain e) = merge (a ∘ e) f := by
  unfold merge
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

set_option backward.isDefEq.respectTransparency.types false in
theorem merge_right (a : ι → ℝ) (c : ℝ) (f : MP G ι) :
    merge (fun i => a i + c) f = (merge a f).right (pureTime c) := by
  have eq (t : ℝ) : pureTime (t + c) = (pureTime t * pureTime c : TimeGroup G) := by
    simp [pureTime]
  simp only [merge, Finsupp.sum, eq, Profile.right_mul]
  ext
  simp

private theorem le_merge (a : ι → ℝ) (f : MP G ι) (i : ι) :
    (f i).right (pureTime (a i)) ≤ merge a f := by
  by_cases hi : i ∈ f.support
  · unfold merge Finsupp.sum
    apply Finset.single_le_sum _ hi
    exact fun _ _ => bot_le
  · rw [Finsupp.notMem_support_iff.mp hi, Profile.right_zero]
    exact bot_le

private theorem apart (f g : Profile G) {i j : ℝ} (h : i < j) :
    ∀ᶠ a in orderFrame.f, ∀ x,
      f.right (pureTime (clock a i)) x = 0 ∨ g.right (pureTime (clock a j)) x = 0 := by
  let t : TimeGroup G → ℝ := fun z => z.1.toAdd
  have ht : Continuous t := by unfold t; fun_prop
  obtain ⟨u, hu⟩ := f.hasCompactSupport.bddAbove_image ht.continuousOn
  obtain ⟨v, hv⟩ := g.hasCompactSupport.bddBelow_image ht.continuousOn
  filter_upwards [(clock_gap h).eventually (eventually_gt_atTop (u - v))] with a ha x
  simp only [Profile.right_apply]
  by_contra! h
  have h1 := hu (Set.mem_image_of_mem t (subset_closure h.1))
  have h2 := hv (Set.mem_image_of_mem t (subset_closure h.2))
  simp [t, pureTime] at h1 h2
  linarith

private theorem merge_le_iff (f : MP G ℝ) :
    ∀ᶠ a in orderFrame.f, ∀ g, merge (clock a) f ≤ g ↔
      ∀ i, (f i).right (pureTime (clock a i)) ≤ g := by
  let q (a : Place) (i : ℝ) := (f i).right (pureTime (clock a i))
  have : ∀ᶠ a in orderFrame.f, ∀ i ∈ f.support, ∀ j ∈ f.support, i < j →
      ∀ x, q a i x = 0 ∨ q a j x = 0 := by
    simp only [eventually_all_finset, eventually_all]
    exact fun i _ j _ h => apart _ _ h
  filter_upwards [this] with a ha g
  refine ⟨fun h i => (le_merge _ _ i).trans h, fun h x => ?_⟩
  unfold merge Finsupp.sum
  rw [Profile.sum_apply]
  change ∑ i ∈ _, q a i x ≤ _
  by_cases hz : ∀ i ∈ f.support, q a i x = 0
  · rw [Finset.sum_eq_zero hz]
    exact g.nonneg x
  push Not at hz
  obtain ⟨i, hi, hx⟩ := hz
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact h i x
  intro j hj hne
  rcases hne.lt_or_gt with hl|hl
  · exact (ha j hj i hi hl x).resolve_right hx
  · exact (ha i hi j hj hl x).resolve_left hx

theorem merge_sup (f g : MP G ℝ) :
    ∀ᶠ a in orderFrame.f, merge (clock a) (f ⊔ g) = merge (clock a) f ⊔ merge (clock a) g := by
  filter_upwards [merge_le_iff f, merge_le_iff g, merge_le_iff (f ⊔ g)] with a hf hg hs
  exact eq_of_forall_ge_iff fun h => by simp [hs, hf, hg, forall_and]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
end
end
