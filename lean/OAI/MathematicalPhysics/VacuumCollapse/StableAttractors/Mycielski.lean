module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.CompactOpen

/-!
# Simultaneous genericity on Cantor sets

If a tuple condition is residual, there is a residual set of continuous
families indexed by Cantor space such that *all* tuples formed from distinct
indices satisfy the condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mycielski

set_option autoImplicit false

open Set Function Filter Topology

variable {X : Type*} [TopologicalSpace X] {I : Type*}

/-- Reindexing into a subproduct is open: through every point there's
a continuous global section. -/
private lemma projection_open {J : Type*} {e : I → J} (h : Injective e) :
    IsOpenMap (fun x : J → X ↦ x ∘ e) := by
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  let s : (I → X) → J → X := fun y ↦ extend e y x
  have cs : Continuous s := continuous_pi fun j ↦ by
    simp only [s, Function.extend]
    split
    · exact continuous_apply _
    · exact continuous_const
  have hs : s (x ∘ e) = x := funext fun j ↦ by
    simp only [s, Function.extend, comp_apply]
    split
    · rename_i hj
      rw [Classical.choose_spec hj]
    · rfl
  apply mem_of_superset ((hS.preimage cs).mem_nhds (show s (x ∘ e) ∈ S from hs.symm ▸ hx))
  intro y hy
  exact ⟨s y, hy, funext (h.extend_apply y x)⟩

private lemma dense_inter [Finite I] {U : I → Set X}
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) :
    Dense (⋂ i, U i) := by
  suffices ∀ s : Set I, s.Finite → Dense (⋂ i ∈ s, U i) by simpa using this _ finite_univ
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s _ _ ih =>
    rw [biInter_insert]
    exact (hd a).inter_of_isOpen_left ih (ho a)

private abbrev Label := ℕ → Bool

private def clip (n : ℕ) : C(Label, Fin n → Bool) :=
  ⟨fun x i ↦ x i, continuous_pi fun i ↦ continuous_apply i.val⟩

private noncomputable def step (n : ℕ) : C((Fin n → Bool) → X, C(Label, X)) :=
  ⟨fun x ↦ (ContinuousMap.homeoFnOfDiscrete.symm x).comp (clip n),
    (ContinuousMap.continuous_precomp (clip n)).comp
      ContinuousMap.homeoFnOfDiscrete.symm.continuous⟩

/-- Step families (ones depending on only finitely many bits) are dense.
To see continuity under truncation, insert another bitstring as a mask. -/
private lemma dense_step {U : Set C(Label, X)} (hu : IsOpen U) (hne : U.Nonempty) (m : ℕ) :
    ∃ n, m ≤ n ∧ (step n ⁻¹' U).Nonempty := by
  obtain ⟨f, hf⟩ := hne
  let g : C(Label × Label, X) :=
    ⟨fun z ↦ f (fun i ↦ z.1 i && z.2 i), f.continuous.comp (continuous_pi fun i ↦
      (continuous_of_discreteTopology (f := fun p : Bool × Bool ↦ p.1 && p.2)).comp
        (f := fun z : Label × Label ↦ (z.1 i, z.2 i))
        (((continuous_apply i).comp continuous_fst).prodMk
          ((continuous_apply i).comp continuous_snd)))⟩
  have he : g.curry (fun _ ↦ true) = f := by
    ext x; change f (fun i ↦ true && x i) = _
    simp
  let seq : ℕ → Label := fun n i ↦ decide (i < n)
  have ht : Tendsto seq atTop (𝓝 fun _ ↦ true) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop i] with n hn
      exact (decide_eq_true hn).symm
  have hu' := (hu.preimage g.curry.continuous).mem_nhds (show g.curry _ ∈ U from he.symm ▸ hf)
  obtain ⟨n, hn, hg⟩ := ((eventually_ge_atTop m).and (ht.eventually hu')).exists
  let x (b : Fin n → Bool) := f (fun i ↦ if h : i < n then b ⟨i,h⟩ else false)
  have : step n x = g.curry (seq n) := by
    ext b
    change f (fun i ↦ if _h : i < n then b i else false) =
      f (fun i ↦ decide (i < n) && b i)
    congr 1
    ext i
    by_cases h : i < n <;> simp [h]
  exact ⟨n, hn, x, show step n x ∈ U from this.symm ▸ hg⟩

variable [Finite I]

private lemma step_test (m : ℕ) {S : Set (I → X)} (ho : IsOpen S) (hd : Dense S) :
    ∀ᶠ f : C(Label, X) in residual _, ∀ t : I → Label, Injective (clip m ∘ t) → f ∘ t ∈ S := by
  apply residual_of_dense_open
  · have hc : IsCompact {t : I → Label | Injective (clip m ∘ t)} := by
      have : Continuous (fun t : I → Label ↦ clip m ∘ t) :=
        continuous_pi fun i ↦ (clip m).continuous.comp (continuous_apply i)
      exact ((isClosed_discrete {u : I → _ | Injective u}).preimage this).isCompact
    let T : C(C(Label, X) × (I → Label), I → X) :=
      ⟨fun z ↦ z.1 ∘ z.2, continuous_pi fun i ↦
        continuous_fst.eval ((continuous_apply i).comp continuous_snd)⟩
    exact (ContinuousMap.isOpen_setOfPred_mapsTo hc ho).preimage T.curry.continuous
  · apply dense_iff_inter_open.mpr
    intro U hu he
    obtain ⟨n, hn, hne⟩ := dense_step hu he m
    have : Dense (⋂ e : I ↪ (Fin n → Bool), (fun x ↦ x ∘ e) ⁻¹' S) :=
      dense_inter
        (fun e ↦ ho.preimage (continuous_pi fun i ↦ continuous_apply (e i)))
        (fun e ↦ hd.preimage (projection_open e.injective))
    obtain ⟨x, hx, h⟩ := this.inter_open_nonempty _ (hu.preimage (step n).continuous) hne
    refine ⟨step n x, hx, fun t ht ↦ ?_⟩
    exact mem_iInter.mp h ⟨clip n ∘ t, fun _ _ heq ↦ ht (funext fun j ↦
      congrFun heq (Fin.castLE hn j))⟩

/-- A residual condition on finite tuples transfers to all distinct-index
tuples from a generic continuous Cantor family. -/
public theorem generic_family {P : (I → X) → Prop} (h : ∀ᶠ x in residual _, P x) :
    ∀ᶠ f : C((ℕ → Bool), X) in residual _, ∀ t, Injective t → P (f ∘ t) := by
  obtain ⟨S, ho, hd, hc, sub⟩ := mem_residual_iff.mp h
  have := hc.to_subtype
  apply (eventually_countable_forall.mpr fun s : S ↦ eventually_countable_forall.mpr
    fun m ↦ step_test m (ho s s.2) (hd s s.2)).mono
  intro f hf t ht
  have hm : ∀ᶠ m in atTop, Injective (clip m ∘ t) := by
    unfold Injective
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ ↦ e
    · obtain ⟨k, hk⟩ := not_forall.mp (mt funext (ht.ne e))
      filter_upwards [eventually_gt_atTop k] with m hm heq
      exact (hk (congrFun heq ⟨k,hm⟩)).elim
  obtain ⟨m, hm⟩ := hm.exists
  exact sub fun s hs ↦ hf ⟨s,hs⟩ m t hm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mycielski
