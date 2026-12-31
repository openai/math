module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Selection

A finite-measure version of analytic uniformization sufficient here.
We construct a right inverse a.e. for a continuous map from Baire space by
following the measurable hulls of cylinder images.
-/

@[expose] public section

noncomputable section

open Set Filter _root_.Topology TopologicalSpace _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Geometry.PlaneColoring.Cover

section
variable {X : Type*} [MeasurableSpace X]

lemma hull_minimal (μ : Measure X) [IsFiniteMeasure μ] {A B : Set X}
    (h : A ⊆ B) (hB : MeasurableSet B) : toMeasurable μ A ≤ᵐ[μ] B := by
  rw [ae_le_set]
  let C := toMeasurable μ A ∩ B
  have hs : A ⊆ C := subset_inter (subset_toMeasurable _ _) h
  have hm := (measurableSet_toMeasurable μ A).inter hB
  rw [show toMeasurable μ A \ B = toMeasurable μ A \ C by ext; simp [C]]
  rw [measure_sdiff inter_subset_left hm.nullMeasurableSet (measure_ne_top _ _),
    measure_toMeasurable, tsub_eq_zero_of_le (measure_mono hs)]

lemma choose_nat (U : ℕ → Set X) (hU : ∀ k, MeasurableSet (U k)) :
    ∃ k : X → ℕ, Measurable k ∧ ∀ x ∈ ⋃ j, U j, x ∈ U (k x) := by
  classical
  let P k x := x ∈ U k ∨ x ∉ ⋃ j, U j
  have h (x) : ∃ k, P k x := by
    by_cases hx : x ∈ ⋃ j, U j
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      exact ⟨k,Or.inl hk⟩
    · exact ⟨0,Or.inr hx⟩
  exact ⟨fun x => Nat.find (h x),
    Measurable.find (p := P) (f := fun k _ => k) (fun _ => measurable_const)
      (fun k => (hU k).union (MeasurableSet.iUnion hU).compl) h,
    fun x hx => (Nat.find_spec (h x)).resolve_right (not_not.mpr hx)⟩

variable [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]

lemma right_inverse_ae (μ : Measure X) [IsFiniteMeasure μ] {f : (ℕ → ℕ) → X}
    (hf : Continuous f) :
    ∃ g : X → (ℕ → ℕ), Measurable g ∧ ∀ᵐ x ∂μ, x ∈ range f → f (g x) = x := by
  let s (n : ℕ) (a : Fin n → ℕ) : Set X := f '' {p | ∀ i : Fin n, p i = a i}
  let H n a := toMeasurable μ (s n a)
  have hm (n a) : MeasurableSet (H n a) := measurableSet_toMeasurable _ _
  let child (n : ℕ) (a : Fin n → ℕ) (k : ℕ) : Fin (n+1) → ℕ := Fin.snoc a k
  have hgood : ∀ᵐ x ∂μ, ∀ n a, x ∈ H n a →
      x ∈ closure (s n a) ∧ x ∈ ⋃ k, H (n+1) (child n a k) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun a => ?_
    apply hull_minimal μ (A := s n a) (B := closure (s n a) ∩ ⋃ k, H (n+1) (child n a k))
    · refine subset_inter subset_closure ?_
      rintro _ ⟨p,hp,rfl⟩
      apply mem_iUnion.mpr
      refine ⟨p n, subset_toMeasurable _ _ ?_⟩
      refine ⟨p,?_,rfl⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [child]
      · simpa [child] using hp j
    · exact isClosed_closure.measurableSet.inter (MeasurableSet.iUnion fun _ => hm _ _)
  choose k hk hk' using fun n a =>
    choose_nat (fun k => H (n+1) (child n a k)) (fun _ => hm _ _)
  let P (n : ℕ) : X → Fin n → ℕ :=
    Nat.rec (fun _ _ => 0) (fun n p x => child n (p x) (k n (p x) x)) n
  have hp (n) : Measurable (P n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have h : Measurable (fun t : X × (Fin n → ℕ) => child n t.2 (k n t.2 t.1)) :=
        measurable_from_prod_countable_left fun a =>
          (measurable_of_countable (child n a)).comp (hk n a)
      exact h.comp (measurable_id.prodMk ih)
  let g (x : X) (n : ℕ) := P (n+1) x (Fin.last n)
  refine ⟨g, measurable_pi_iff.mpr (fun n =>
    (measurable_pi_iff.mp (hp (n+1))) (Fin.last n)), ?_⟩
  filter_upwards [hgood] with x hx hx'
  have hp' (n) : x ∈ H n (P n x) := by
    induction n with
    | zero =>
      obtain ⟨p, rfl⟩ := hx'
      exact subset_toMeasurable _ _ ⟨p, fun i => Fin.elim0 i, rfl⟩
    | succ n ih =>
      exact hk' n (P n x) x (hx _ _ ih).2
  have hg (n : ℕ) (i : Fin n) : g x i = P n x i := by
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      refine Fin.lastCases rfl (fun j => ?_) i
      change g x j = child n (P n x) (k n (P n x) x) j.castSucc
      simpa [child] using ih j
  by_contra hn
  obtain ⟨U,V,hU,hV,hgx,hxV,hd⟩ := t2_separation hn
  obtain ⟨_, ⟨q,n,rfl⟩, hq, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders _).exists_subset_of_mem_open
      (show g x ∈ f ⁻¹' U from hgx) (hU.preimage hf)
  obtain ⟨_, hv, p, hp, rfl⟩ := mem_closure_iff.mp (hx n _ (hp' n)).1 V hV hxV
  refine disjoint_right.mp hd hv (hsub ?_)
  intro i hi
  exact (hp ⟨i,hi⟩).trans ((hg n ⟨i,hi⟩).symm.trans (hq i hi))

end

variable {X : Type*} [TopologicalSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X]

lemma analytic_null {A : Set X} (hA : AnalyticSet A) (μ : Measure X) [IsFiniteMeasure μ] :
    NullMeasurableSet A μ := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f,hf,rfl⟩
  · exact .empty
  obtain ⟨g,hg,hr⟩ := right_inverse_ae μ hf
  refine (measurableSet_eq_fun (hf.measurable.comp hg) measurable_id).nullMeasurableSet.congr ?_
  filter_upwards [hr] with x hx
  exact propext ⟨fun h => ⟨_,h⟩, hx⟩

lemma analytic_select {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Nonempty Y] {A : Set (X × Y)} (hA : AnalyticSet A)
    (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ k : X → Y, Measurable k ∧ ∀ᵐ x ∂μ, (∃ y, (x,y) ∈ A) → (x,k x) ∈ A := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f,hf,rfl⟩
  · exact ⟨fun _ => Classical.ofNonempty, measurable_const, by simp⟩
  obtain ⟨g,hg,hr⟩ := right_inverse_ae μ hf.fst
  refine ⟨_, hf.snd.measurable.comp hg, ?_⟩
  filter_upwards [hr] with x hx
  rintro ⟨y,a,ha⟩
  exact ⟨g x, Prod.ext (hx ⟨a, congrArg Prod.fst ha⟩) rfl⟩

end OAI.Geometry.PlaneColoring.Cover
