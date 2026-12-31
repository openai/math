module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs

/-!
# Compactness and gluing in zoom calculus

Think of `DetectOn s P` as expressing relative openness and `LiftsOn f s`
as continuity. Compact domains (`CompactZ`) allow elimination of quantifiers
and closed selection. Also `LiftsOn.glue_approx`, gluing along a cover even
if on each piece we only have a liftable approximant.

Infrastructure for the reflecting argument; like `Lift` itself, this
need not correspond to a specific lemma of the manuscript.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

open Ultra

variable {A B R S : Type} [Reps A R] [Reps B S]
  {s : Set A} {t : Set B}

/-! ## Quantifying detectable conditions -/

namespace DetectOn

/-- Only need to detect `Q` on the relatively closed part where `P` fails. -/
theorem orElse {P Q : A → Prop} (hp : DetectOn s P) (hq : DetectOn {x ∈ s | ¬ P x} Q) :
    DetectOn s (fun x => P x ∨ Q x) := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  refine ⟨fun n x => p n x ∨ q n x, fun a ha _ hx => ?_⟩
  simp only [ev_or, exists_or, ← hp ha hx]
  by_cases h : P a
  · exact iff_of_true (.inl h) (.inl h)
  · rw [hq ⟨ha, h⟩ hx]

theorem imp {P Q : A → Prop} (hp : DetectOn s (fun x => ¬ P x))
    (hq : DetectOn {x ∈ s | P x} Q) :
    DetectOn s (fun x => P x → Q x) :=
  (hp.orElse (hq.mono fun _ h => ⟨h.1, not_not.mp h.2⟩)).congr
    fun _ _ => imp_iff_not_or.symm

variable {P : A × B → Prop}

theorem forall_compactZ (h : DetectOn (s ×ˢ t) P) (ht : CompactZ t) :
    DetectOn s (fun a => ∀ b ∈ t, P (a, b)) :=
  let ⟨_, ht⟩ := ht
  h.forall_compact _ (fun _ => ht.sound) fun _ hb => (ht.complete hb).imp fun _ => And.symm

theorem exists_compactZ (h : DetectOn (s ×ˢ t) P) (ht : CompactZ t) :
    DetectOn s (fun a => ∃ b ∈ t, P (a, b)) :=
  let ⟨_, ht⟩ := ht
  h.exists_compact _ (fun _ => ht.sound) fun _ hb => (ht.complete hb).imp fun _ => And.symm

open Filter in
/-- Existential over the whole space. Add countably many tests for moderateness. -/
theorem exists_cart [Zoom]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S] (h : DetectOn (s ×ˢ Set.univ) P) :
    DetectOn s (fun a => ∃ b, P (a, b)) := by
  obtain ⟨d, hd⟩ := h
  let c := RepsCart.coord (A := B) (R := S)
  let ok : Hy ((Cart.Index B → ℕ) → S → Prop) :=
    fun n y => ∀ i, |c y i| ≤ stepR (-n i)
  refine of_tests (ι := (Cart.Index B → ℕ) × ℕ)
    (fun j x => ∃ y, ok j.1 y ∧ d j.2 (x, y)) fun a ha x hx => ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    obtain ⟨y, hy⟩ := exists_reads b
    obtain ⟨m, hm⟩ := (hd ⟨ha, Set.mem_univ _⟩ (hx.pair hy)).mp hb
    have bound (i : Cart.Index B) : ∃ n : ℕ, Ev (|c y i| ≤ stepR (-n)) := by
      obtain ⟨p, hp⟩ := moderate_iff.mp (RepsCart.reads_iff.mp hy i).moderate
      obtain ⟨n, hn⟩ := exists_nat_gt (-p)
      exact ⟨n, (hp.and (stepR_lt (neg_lt.mp hn))).mono fun e => e.1.trans e.2.le⟩
    choose n hn using bound
    have hg : Ev (ok n y) := eventually_all.mpr hn
    exact ⟨(n, m), ev_exists.mpr ⟨y, hg.and hm⟩⟩
  · rintro ⟨j, hj⟩
    obtain ⟨y, hy⟩ := ev_exists.mp hj
    choose v hv using fun i =>
      (moderate_iff.mpr ⟨_, hy.left.mono fun h => h i⟩).exists_value
    have hb : Reads (Cart.coord (A := B) |>.symm v) y :=
      RepsCart.reads_iff.mpr (by simp only [LinearEquiv.apply_symm_apply]; exact hv)
    exact ⟨_, (hd ⟨ha, Set.mem_univ _⟩ (hx.pair hb)).mpr ⟨_, hy.right⟩⟩

end DetectOn

/-! ## Countable compactness -/

namespace CompactZ

variable {ι : Type*} [Countable ι] {P : ι → A → Prop}

open Filter in
theorem countable_inter (hs : CompactZ s) (h : ∀ i, DetectOn s (fun x => ¬ P i x))
    (hfin : ∀ F : Finset ι, ∃ x ∈ s, ∀ i ∈ F, P i x) :
    ∃ x ∈ s, ∀ i, P i x := by
  classical
  rcases isEmpty_or_nonempty ι with hempty | hne
  · obtain ⟨_, hx, _⟩ := hfin ∅
    exact ⟨_, hx, fun i => isEmptyElim i⟩
  obtain ⟨u, hu⟩ := hs
  choose d hd using h
  obtain ⟨e, he⟩ := exists_surjective_nat (ι × ℕ)
  let test : Hy (ℕ → R → Prop) := fun n x => x ∈ u ∧ ¬ d (e n).1 (e n).2 x
  have hfip (n : ℕ) : Ev (∃ x, ∀ k ≤ n, test k x) := by
    obtain ⟨a, ha, ha'⟩ := hfin ((Finset.Iic n).image fun k => (e k).1)
    obtain ⟨x, hx, hr⟩ := hu.complete ha
    refine ev_exists.mpr ⟨x, (eventually_all_finite (Set.finite_Iic n)).mpr fun k hk =>
      hx.and (ev_not.mpr fun hbad => ?_)⟩
    exact (hd _ ha hr).mpr ⟨_, hbad⟩
      (ha' _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr hk)))
  obtain ⟨x, hx⟩ := sat test hfip
  obtain ⟨a, ha, hr⟩ := hu.sound (hx 0).left
  refine ⟨a, ha, fun i => of_not_not fun hbad => ?_⟩
  obtain ⟨k, hk⟩ := (hd i ha hr).mp hbad
  obtain ⟨n, hn⟩ := he (i, k)
  exact ev_not.mp (hx n).right (by simpa only [hn] using hk)

theorem finite_subcover (hs : CompactZ s) (h : ∀ i, DetectOn s (P i))
    (hc : ∀ x ∈ s, ∃ i, P i x) :
    ∃ F : Finset ι, ∀ x ∈ s, ∃ i ∈ F, P i x := by
  by_contra! hfip
  obtain ⟨x, hx, hbad⟩ := hs.countable_inter (by simpa only [not_not]) hfip
  obtain ⟨i, hi⟩ := hc x hx
  exact hbad i hi

theorem uniform_cover [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (hs : CompactZ s) (h : ∀ i, DetectOn s (P i))
    (hm : ∀ x ∈ s, Monotone (fun i => P i x)) (hc : ∀ x ∈ s, ∃ i, P i x) :
    ∃ i, ∀ x ∈ s, P i x := by
  obtain ⟨F, hF⟩ := hs.finite_subcover h hc
  obtain ⟨j, hj⟩ := F.exists_le
  refine ⟨j, fun x hx => ?_⟩
  obtain ⟨i, hi, hp⟩ := hF x hx
  exact hm x hx (hj i hi) hp

end CompactZ

/-! ## Closed selection -/

variable {P : A × B → Prop}

open Filter in
/-- A condition on a compact domain, relatively closed jointly with
parameters. We can render some witness (if one exists) from parameters.
This does not by itself give a liftable selection! With `Reads a x`, the
particular witness can depend on `x` as well as `a`. -/
theorem CompactZ.pick_closed [Nonempty S] (ht : CompactZ t)
    (h : DetectOn (s ×ˢ t) (fun p => ¬ P p)) :
    ∃ g : Hy (R → S), ∀ ⦃a⦄, a ∈ s → (∃ b ∈ t, P (a, b)) →
      ∀ ⦃x : Hy R⦄, Reads a x → ∃ b ∈ t, P (a, b) ∧ Reads b (g x) := by
  obtain ⟨u, hu⟩ := ht
  obtain ⟨d, hd⟩ := h
  let test : Hy (R → ℕ → S → Prop) := fun x n y => y ∈ u ∧ ¬ d n (x, y)
  let g : Hy (R → S) := fun x => Render.pick UIdx.index (test x)
  refine ⟨g, fun a ha hex x hx => ?_⟩
  have hg (n : ℕ) : Ev (test x n (g x)) := by
    obtain ⟨b, hb, hp⟩ := hex
    obtain ⟨y, hy, hr⟩ := hu.complete hb
    refine Render.pick_ev (fun k => ev_index (k + 1)) (P := test x) (fun k =>
      ev_exists.mpr ⟨y, (eventually_all_finite (Set.finite_Iic k)).mpr fun _ _ =>
        hy.and (ev_not.mpr fun hbad => ?_)⟩) n
    exact (hd ⟨ha, hb⟩ (hx.pair hr)).mpr ⟨_, hbad⟩ hp
  obtain ⟨b, hb, hr⟩ := hu.sound (hg 0).left
  refine ⟨b, hb, of_not_not fun hbad => ?_, hr⟩
  obtain ⟨n, hn⟩ := (hd ⟨ha, hb⟩ (hx.pair hr)).mp hbad
  exact ev_not.mp (hg n).right hn

/-- A function lifts if we can lift it after finding any witness to a closed
condition on a compact domain. In particular this is a way to use uniqueness
of solutions (or at least uniqueness of a desired observable). -/
theorem LiftsOn.of_compact_closed {C T : Type} [Reps C T] [Nonempty T]
    {f : A → C} (ht : CompactZ t) (h : DetectOn (s ×ˢ t) (fun p => ¬ P p))
    (hc : ∀ a ∈ s, ∃ b ∈ t, P (a, b))
    (hf : LiftsOn (fun p => f p.1) {p ∈ s ×ˢ t | P p}) :
    LiftsOn f s := by
  by_cases hs : s.Nonempty
  · have : Nonempty S := by
      obtain ⟨a, ha⟩ := hs
      obtain ⟨b, _⟩ := hc a ha
      obtain ⟨x, _⟩ := exists_reads b
      exact ⟨@x ⟨0⟩⟩
    obtain ⟨g, hg⟩ := ht.pick_closed h
    obtain ⟨q, hq⟩ := hf
    refine ⟨fun x => q (x, g x), fun a ha _ hx => ?_⟩
    obtain ⟨_, hb, hp, hr⟩ := hg ha (hc a ha) hx
    exact hq ⟨⟨ha, hb⟩, hp⟩ (hx.pair hr)
  · exact ⟨fun _ => Classical.ofNonempty, fun a ha => (hs ⟨a, ha⟩).elim⟩

/-! ## Approximate gluing -/

/-- Search a countable detectable cover for a piece containing the input.
Same construction as in `LiftsOn.glue`. -/
theorem DetectOn.search_cover {ι : Type*} [Countable ι] [Nonempty ι] {Q : ι → A → Prop}
    (h : ∀ i, DetectOn s (Q i)) (hc : ∀ a ∈ s, ∃ i, Q i a) :
    ∃ find : Hy (R → ι), ∀ ⦃a⦄, a ∈ s → ∀ ⦃x : Hy R⦄, Reads a x →
      ∃ i, Q i a ∧ Ev (find x = i) := by
  choose d hd using h
  obtain ⟨e, he⟩ := exists_surjective_nat (ι × ℕ)
  let t : Hy (R → ℕ → Prop) := fun x n => d (e n).1 (e n).2 x
  refine ⟨fun x => (e (Render.search (t x))).1, fun a ha x hx => ?_⟩
  have ht : ∃ n, Ev (t x n) := by
    obtain ⟨i, hi⟩ := hc a ha
    obtain ⟨k, hk⟩ := (hd i ha hx).mp hi
    obtain ⟨n, hn⟩ := he (i, k)
    exact ⟨n, by simpa only [t, hn] using hk⟩
  obtain ⟨n, hn, hs⟩ := Render.search_ev ht
  exact ⟨_, (hd _ ha hx).mpr ⟨_, hn⟩, hs.mono fun h => by simp only [h]⟩

variable [Zoom] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  {f : A → B}

/-- To lift `f`, it suffices to have a raw procedure to any target accuracy,
i.e. which models some value within the tolerance. The value can depend on
the representative. -/
theorem LiftsOn.of_raw_approx
    (h : ∀ p, ∃ q : Hy (R → S), ∀ ⦃a⦄, a ∈ s → ∀ ⦃x : Hy R⦄, Reads a x →
      ∃ b, Reads b (q x) ∧ Price p (b - f a)) :
    LiftsOn f s := by
  choose q hq using fun n : ℕ => h n
  refine ⟨fun x => Render.limit (stepR 1) (fun n => stepR n) (fun n => q n x),
    fun a ha x hx => ?_⟩
  choose b hb hp using fun n => hq n ha hx
  exact Render.limit_reads_basic (fun _ => exists_nat_ge _) hb hp

/-- Glue liftable approximants over countable detectable covers, which can
even change with the target accuracy. No direct compatibility of the
approximants is needed. -/
theorem LiftsOn.glue_approx (ι : Type*) [Countable ι]
    (h : ∀ p, ∃ Q : ι → A → Prop, (∀ i, DetectOn s (Q i)) ∧
      (∀ a ∈ s, ∃ i, Q i a) ∧
      ∀ i, ∃ g, LiftsOn g {a ∈ s | Q i a} ∧
        ∀ a ∈ s, Q i a → Price p (g a - f a)) :
    LiftsOn f s := by
  refine of_raw_approx fun p => ?_
  obtain ⟨Q, hd, hc, hg⟩ := h p
  rcases isEmpty_or_nonempty ι with hempty | hne
  · exact ⟨fun _ => 0, fun a ha => isEmptyElim (hc a ha).choose⟩
  obtain ⟨find, hf⟩ := DetectOn.search_cover hd hc
  choose g hl hp using hg
  let q : Hy (ι → R → S) := fun i => (hl i).model
  refine ⟨fun x => q (find x) x, fun a ha x hx => ?_⟩
  obtain ⟨i, hi, he⟩ := hf ha hx
  have hr : Reads (g i a) (q i x) := (hl i).models ⟨ha, hi⟩ hx
  exact ⟨_, hr.congr (he.mono fun h => by simp only [h]), hp i a ha hi⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
