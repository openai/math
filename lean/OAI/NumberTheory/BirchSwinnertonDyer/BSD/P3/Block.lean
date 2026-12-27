module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Place

/-!
# Blocks for the phase reader

At step `n` take product events using the first `n` tests from countable bases.
Products form nested finite partitions with clopen place factor and Borel time
factor within the standard window. Eventually their closures read inside elements
of any prescribed open cover.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter TopologicalSpace Topology

namespace BSD.P3
open Phase P2

namespace PhaseBlock

variable {p : Nat.Primes}

lemma basisSeq {X : Type} [Nonempty X] [TopologicalSpace X] [SecondCountableTopology X]
    {B : Set (Set X)} (h : IsTopologicalBasis B) :
    ∃ b : ℕ → Set X, (∀ i, b i ∈ B) ∧
      ∀ x U, U ∈ 𝓝 x → ∃ i, x ∈ b i ∧ b i ⊆ U := by
  obtain ⟨s, hs, hc, hb⟩ := h.exists_countable
  have : Nonempty s := by
    obtain ⟨u, hu, -⟩ := hb.mem_nhds_iff.mp
      (Filter.univ_mem (f := 𝓝 (Classical.ofNonempty : X)))
    exact ⟨⟨u, hu⟩⟩
  have := hc.to_subtype
  obtain ⟨b, hb'⟩ := exists_surjective_nat s
  refine ⟨fun i => b i, fun i => hs (b i).property, fun x U hU => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hb.mem_nhds_iff.mp hU
  obtain ⟨i, hi⟩ := hb' ⟨u, hu⟩
  exact ⟨i, by beta_reduce; rw [hi]; exact hu'⟩

def ttest : ℕ → Set ℝ := (basisSeq (X := ℝ) isTopologicalBasis_opens).choose

def gtest : ℕ → Set GQ := (basisSeq isTopologicalBasis_isClopen).choose

lemma isOpen_ttest (i : ℕ) : IsOpen (ttest i) :=
  (basisSeq (X := ℝ) isTopologicalBasis_opens).choose_spec.1 i

lemma isClopen_gtest (i : ℕ) : IsClopen (gtest i) :=
  (basisSeq isTopologicalBasis_isClopen).choose_spec.1 i

def tcode (n : ℕ) (t : ℝ) : Set (Fin n) := {i | t ∈ ttest i}

def pcode (n : ℕ) (w : PhasePlace p) : Set (Fin n) := {i | w.transport ∈ gtest i}

end PhaseBlock

open PhaseBlock

@[ext]
structure PhaseBlock (p : Nat.Primes) (n : ℕ) where
  tc : Set (Fin n)
  pc : Set (Fin n)
  ht : ∃ t ∈ Ico 0 (period p), tcode n t = tc
  hp : ∃ w : PhasePlace p, pcode n w = pc

namespace PhaseBlock

variable {p : Nat.Primes} {n m : ℕ}

instance : Fintype (PhaseBlock p n) := by
  classical
  exact Fintype.ofInjective (fun B => (B.tc, B.pc)) fun _ _ h =>
    PhaseBlock.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

def of (n : ℕ) (t : ℝ) (w : PhasePlace p) (h : t ∈ Ico 0 (period p)) : PhaseBlock p n :=
  ⟨_, _, ⟨_, h, rfl⟩, ⟨w, rfl⟩⟩

def times (B : PhaseBlock p n) : Set ℝ :=
  Ico 0 (period p) ∩ {t | tcode n t = B.tc}

lemma measurableSet_times (B : PhaseBlock p n) : MeasurableSet B.times := by
  refine measurableSet_Ico.inter ?_
  simp only [Set.ext_iff, _root_.Set.ofPred_forall, tcode, _root_.Set.mem_ofPred_eq]
  apply MeasurableSet.iInter
  intro i
  by_cases h : i ∈ B.tc
  · simpa [h] using (isOpen_ttest i).measurableSet
  · simp only [h, iff_false]; exact (isOpen_ttest i).measurableSet.compl

def places (B : PhaseBlock p n) : Clopens (PhasePlace p) :=
  ⟨{w | pcode n w = B.pc}, by
    simp only [Set.ext_iff, _root_.Set.ofPred_forall, pcode, _root_.Set.mem_ofPred_eq]
    apply isClopen_iInter_of_finite
    intro i
    have H := (isClopen_gtest i).preimage (PhasePlace.continuous_transport (p := p))
    by_cases h : i ∈ B.pc
    · simp only [h, iff_true]; exact H
    · simp only [h, iff_false]; exact H.compl⟩

lemma nonempty_times (B : PhaseBlock p n) : B.times.Nonempty := B.ht
lemma nonempty_places (B : PhaseBlock p n) : (B.places : Set (PhasePlace p)).Nonempty := B.hp

lemma times_subset_window (B : PhaseBlock p n) : B.times ⊆ Ico 0 (period p) :=
  inter_subset_left

def event (B : PhaseBlock p n) : Set (ℝ × PhasePlace p) :=
  B.times ×ˢ B.places

lemma nonempty_event (B : PhaseBlock p n) : B.event.Nonempty :=
  B.nonempty_times.prod B.nonempty_places

lemma measurableSet_event (B : PhaseBlock p n) : MeasurableSet B.event :=
  B.measurableSet_times.prod B.places.isClopen.isOpen.measurableSet

lemma mem_event_of (n : ℕ) (t : ℝ) (w : PhasePlace p) (h : t ∈ Ico 0 (period p)) :
    (t,w) ∈ (of n t w h).event :=
  ⟨⟨h, rfl⟩, rfl⟩

lemma eq_of_mem {x : ℝ × PhasePlace p} {B C : PhaseBlock p n}
    (hb : x ∈ B.event) (hc : x ∈ C.event) : B = C :=
  PhaseBlock.ext (hb.1.2.symm.trans hc.1.2) ((show pcode n x.2 = B.pc from hb.2).symm.trans hc.2)

lemma pairwiseDisjoint_event :
    Pairwise (Function.onFun Disjoint (event (p := p) (n := n))) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hb hc => h (eq_of_mem hb hc)

lemma iUnion_event :
    ⋃ B : PhaseBlock p n, B.event = Ico 0 (period p) ×ˢ univ := by
  ext x
  rw [mem_iUnion]
  exact ⟨fun ⟨_,h⟩ => ⟨h.1.1, trivial⟩, fun h => ⟨_, mem_event_of n x.1 x.2 h.1⟩⟩

def phases (B : PhaseBlock p n) : Set (Phase p) :=
  Phase.read '' (closure B.times ×ˢ B.places)

lemma closure_times_subset (B : PhaseBlock p n) : closure B.times ⊆ Icc 0 (period p) :=
  closure_minimal (B.times_subset_window.trans Ico_subset_Icc_self) isClosed_Icc

lemma isCompact_phases (B : PhaseBlock p n) : IsCompact B.phases := by
  let := PhasePlace.compactSpace p
  exact ((isCompact_Icc.of_isClosed_subset isClosed_closure B.closure_times_subset).prod
    B.places.isClopen.isClosed.isCompact).image continuous_read

lemma read_mem {B : PhaseBlock p n} {x} (h : x ∈ B.event) : read x ∈ B.phases :=
  ⟨x, ⟨subset_closure h.1, h.2⟩, rfl⟩

lemma nonempty_phases (B : PhaseBlock p n) : B.phases.Nonempty :=
  B.nonempty_event.elim fun _ h => ⟨_, read_mem h⟩

def lower (B : PhaseBlock p m) (h : n ≤ m) : PhaseBlock p n where
  tc := Fin.castLE h ⁻¹' B.tc
  pc := Fin.castLE h ⁻¹' B.pc
  ht := by
    obtain ⟨t, ht, he⟩ := B.ht
    exact ⟨t, ht, by rw [← he]; rfl⟩
  hp := by
    obtain ⟨w, he⟩ := B.hp
    exact ⟨w, by rw [← he]; rfl⟩

@[simp] lemma lower_self (B : PhaseBlock p n) : B.lower le_rfl = B := rfl

@[simp] lemma lower_lower {k} (B : PhaseBlock p m) (h : n ≤ m) (h' : k ≤ n) :
    (B.lower h).lower h' = B.lower (h'.trans h) := rfl

lemma times_lower (B : PhaseBlock p m) (h : n ≤ m) : B.times ⊆ (B.lower h).times :=
  fun _ ht => ⟨ht.1, congrArg (fun s => Fin.castLE h ⁻¹' s) ht.2⟩

lemma places_lower (B : PhaseBlock p m) (h : n ≤ m) : B.places ≤ (B.lower h).places :=
  fun w hw => congrArg (fun s => Fin.castLE h ⁻¹' s) (show pcode m w = B.pc from hw)

lemma event_lower (B : PhaseBlock p m) (h : n ≤ m) : B.event ⊆ (B.lower h).event :=
  prod_mono (B.times_lower h) (B.places_lower h)

lemma phases_lower (B : PhaseBlock p m) (h : n ≤ m) : B.phases ⊆ (B.lower h).phases :=
  image_mono (prod_mono (closure_mono (B.times_lower h)) (B.places_lower h))

lemma iUnion_lower_event (B : PhaseBlock p n) (h : n ≤ m) :
    ⋃ (C : PhaseBlock p m) (_ : C.lower h = B), C.event = B.event := by
  refine Subset.antisymm (iUnion₂_subset fun C e => e ▸ C.event_lower h) (fun x hx => ?_)
  have hc := mem_event_of m x.1 x.2 (B.times_subset_window hx.1)
  exact mem_iUnion₂.mpr ⟨_, eq_of_mem (event_lower _ h hc) hx, hc⟩

lemma eventually_small (U : Phase p → Set (Phase p)) (hU : ∀ q, U q ∈ 𝓝 q) :
    ∀ᶠ n in atTop, ∀ B : PhaseBlock p n, ∃ q, B.phases ⊆ U q := by
  -- Work in the chart; choose product neighborhoods covering a compactum.
  have loc (x : ℝ × GQ) : ∃ i j, x ∈ ttest i ×ˢ gtest j ∧
      closure (ttest i) ×ˢ gtest j ⊆ chart p ⁻¹' U (chart p x) := by
    obtain ⟨u, hu, v, hv, h⟩ :=
      mem_nhds_prod_iff.mp ((continuous_chart (p := p)).continuousAt (x := x) (hU _))
    obtain ⟨u', hu', hcl, hsub⟩ := exists_mem_nhds_isClosed_subset hu
    obtain ⟨i, hi, hi'⟩ := (basisSeq isTopologicalBasis_opens).choose_spec.2 _ _ hu'
    obtain ⟨j, hj, hj'⟩ := (basisSeq isTopologicalBasis_isClopen).choose_spec.2 _ _ hv
    exact ⟨i, j, ⟨hi, hj⟩, (prod_mono ((closure_minimal hi' hcl).trans hsub) hj').trans h⟩
  choose i j hmem hcov using loc
  have hK : IsCompact (Icc 0 (period p) ×ˢ (univ : Set GQ)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨s, _, hs⟩ := hK.elim_nhds_subcover (fun x => ttest (i x) ×ˢ gtest (j x)) fun x _ =>
    ((isOpen_ttest _).prod (isClopen_gtest _).isOpen).mem_nhds (hmem x)
  have : ∀ᶠ n in atTop, ∀ x ∈ s, i x < n ∧ j x < n :=
    (eventually_all_finset s).mpr fun x _ => (eventually_gt_atTop _).and (eventually_gt_atTop _)
  filter_upwards [this] with n hn
  intro B
  obtain ⟨⟨t,w⟩, ⟨ht,ht'⟩, hw⟩ := B.nonempty_event
  change tcode n t = B.tc at ht'
  change pcode n w = B.pc at hw
  obtain ⟨x, hx, hi, hj⟩ := mem_iUnion₂.mp
    (hs (a := (t,w.transport)) ⟨Ico_subset_Icc_self ht, trivial⟩)
  obtain ⟨hi',hj'⟩ := hn x hx
  have sub : B.times ⊆ ttest (i x) := by
    intro y hy
    change (⟨i x, hi'⟩ : Fin n) ∈ tcode n y
    rw [hy.2, ← ht']
    exact hi
  refine ⟨chart p x, ?_⟩
  rintro _ ⟨⟨y,z⟩, ⟨hy,hz⟩, rfl⟩
  apply hcov x (a := (y,z.transport))
  refine ⟨closure_mono sub hy, ?_⟩
  change (⟨j x, hj'⟩ : Fin n) ∈ pcode n z
  rw [show pcode n z = B.pc from hz, ← hw]
  exact hj

end PhaseBlock

end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
