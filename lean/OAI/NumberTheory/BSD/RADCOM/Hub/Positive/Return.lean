module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Positive.Signature
import OAI.NumberTheory.BSD.RADCOM.Hub.Positive.Scale

/-!
# Positive diagram lemma, part III

Return a large diagram into a rich one by successively assigning
batches of variables. At each stage maintain that every finite
part is satisfiable over the current assignments.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Positive.Theory
open Cardinal Set Language
universe u

variable {μ : Cardinal.{u}} {X Y : Type u} {L : Language.{u}} {T : Theory L}

def Local (D : L.Diagram X) (R : L.Diagram Y) (p : Set Y) (g : Y → X) : Prop :=
  ∀ A ⊆ R, A.Finite → ∃ h : Y → X, EqOn h g p ∧ MapsTo (L.map h) A D

variable {D : L.Diagram X} {R : L.Diagram Y} {p q : Set Y} {g : Y → X}

lemma Local.fits (h : Local D R p g) (hd : T.Consistent D) : T.Fits D R p g := by
  intro A hA hfin
  obtain ⟨f,he,hm⟩ := h A hA hfin
  exact ⟨X,D,id,f, hd,fun _ ha => by rw [map_id]; exact ha, hm,he⟩

lemma Local.global (h : Local D R Set.univ g) : MapsTo (L.map g) R D := by
  intro a ha
  obtain ⟨f,he,hm⟩ := h {a} (singleton_subset_iff.mpr ha) (finite_singleton _)
  rw [← show f = g from funext (fun x => he (mem_univ x))]
  exact hm (mem_singleton _)

lemma glue {I : Type u} [LinearOrder I] [Nonempty I]
    {s : I → Set Y} (hs : Monotone s)
    {f : I → Y → X} (h : ∀ i, Local D R (s i) (f i))
    (he : ∀ i j, i < j → EqOn (f j) (f i) (s i)) :
    ∃ f' : Y → X, (∀ i, EqOn f' (f i) (s i)) ∧ Local D R (⋃ i, s i) f' := by
  classical
  let r (y : Y) : I := Classical.epsilon fun i => y ∈ s i
  let f' (y : Y) := f (r y) y
  have hf (i) : EqOn f' (f i) (s i) := by
    intro y hy
    rcases lt_trichotomy i (r y) with e|e|e
    · exact he _ _ e hy
    · rw [e]
    · exact (he _ _ e (Classical.epsilon_spec (p := fun j => y ∈ s j) ⟨i,hy⟩)).symm
  let u := ⋃ i, s i
  refine ⟨f',hf,?_⟩
  intro A hA hfin
  obtain ⟨t,ht,htA⟩ := finite_support hfin
  obtain ⟨_,⟨i,rfl⟩,hi⟩ :=
    hs.directed_le.directedOn_range.exists_mem_subset_of_finite_of_subset_sUnion
      (range_nonempty s) (show (t ∩ u).Finite from ht.inter_of_left u) inter_subset_right
  obtain ⟨k,hk,hm⟩ := h i A hA hfin
  let k' (y : Y) := if y ∈ u then f' y else k y
  have heq : EqOn k' k t := by
    intro y hy
    unfold k'
    split
    · rename_i h
      exact ((hf i).trans hk.symm) (hi ⟨hy,h⟩)
    · rfl
  refine ⟨k',fun _ hy => ite_eq_left hy, ?_⟩
  intro a ha
  rw [htA heq ha]
  exact hm ha

/-- Realize one more batch q in a way that can be continued:
shrink R preserving finite patterns up to renaming over q,
then use richness. -/
lemma step {s s' : Set X} (hr : T.Rich D s s')
    (hk : ℵ₀ ≤ #s) (hc : L.cost ≤ #s) (hq : #q ≤ #s)
    (hg : MapsTo g p s) (fits : T.Fits D R p g) :
    ∃ f : Y → X, EqOn f g p ∧ MapsTo f q s' ∧ Local D R q f := by
  obtain ⟨A,hA,hsmall,hcap⟩ := thin R q hk hq hc
  obtain ⟨f,hf,hm,hout⟩ := hr A p g hsmall hg
    (fun B hB => fits B (hB.trans hA))
  refine ⟨f,hf,fun y _ => hout y, ?_⟩
  intro B hB hfin
  obtain ⟨j,hj,hBA⟩ := hcap B hB hfin
  refine ⟨f ∘ j,fun _ hy => congrArg f (hj hy),?_⟩
  intro a ha
  rw [map_comp]
  exact hm (hBA ha)

variable (S : Scale μ X)

lemma realize (hc : L.cost ≤ μ) (hd : T.Consistent D)
    (hr : ∀ i, T.Rich D (S.s i) (S.t i))
    (hy : #Y ≤ #X) (hp : #p ≤ μ) (fits : T.Fits D R p g) :
    ∃ f : Y → X, MapsTo (L.map f) R D ∧ EqOn f g p := by
  obtain ⟨m,hm⟩ := S.bound (fun y : p => g y) hp
  let I := Ici m
  have : Nonempty I := ⟨⟨m,le_rfl⟩⟩
  have : Nonempty (Y → X) := ⟨g⟩
  obtain ⟨e⟩ := hy
  -- Batches exhaust all variables.
  let batch (i : I) := p ∪ e ⁻¹' S.s i
  have sub (i : I) : p ⊆ batch i := subset_union_left
  have mono : Monotone batch := fun _ _ h =>
    union_subset_union (Subset.refl _) (preimage_mono (S.mono h))
  have cover : (⋃ i, batch i) = Set.univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨i,hi⟩ := S.cover (e y)
    exact mem_iUnion.mpr ⟨⟨max m i, le_max_left ..⟩, Or.inr (S.mono (le_max_right ..) hi)⟩
  -- Recursively assign.
  let P (i : I) (f : Y → X) :=
    EqOn f g p ∧ MapsTo f (batch i) (S.t i) ∧ Local D R (batch i) f
  refine (build P (fun j a b => EqOn b a (batch j)) ?_).elim ?_
  · intro i f hf he
    have hk := S.infinite.trans (S.large i)
    have hc' := hc.trans (S.large i)
    have hq : #(batch i) ≤ #(S.s i) :=
      (mk_union_le ..).trans (add_le_of_le hk (hp.trans (S.large i))
        (mk_preimage_of_injective _ _ e.injective))
    rcases isEmpty_or_nonempty (Iio i) with _|_
    · have hg : MapsTo g p (S.s i) :=
        fun _ hy => S.mono i.2 (hm ⟨_,hy⟩)
      obtain ⟨u,hu⟩ := step (hr i) hk hc' hq hg fits
      exact ⟨u,hu,isEmptyElim⟩
    · obtain ⟨k,hk',hl⟩ := glue
        (s := fun j : Iio i => batch j) (fun _ _ h => mono h)
        (fun j => (hf j).2.2) he
      have hmap : MapsTo k (⋃ j : Iio i, batch j) (S.s i) := by
        intro y hy
        obtain ⟨j,hj⟩ := mem_iUnion.mp hy
        rw [hk' j hj]
        exact S.later (show j.1.1 < i.1 from j.2) ((hf j).2.1 hj)
      obtain ⟨u,hu,hmap',hl'⟩ := step (hr i) hk hc' hq hmap (hl.fits hd)
      have eq (j : Iio i) := (hu.mono (subset_iUnion (fun j : Iio i => batch j) j)).trans (hk' j)
      let j : Iio i := Classical.ofNonempty
      exact ⟨u, ⟨((eq j).mono (sub j)).trans (hf j).1,hmap',hl'⟩, eq⟩
  · rintro f ⟨hf,he⟩
    obtain ⟨u,hu,hl⟩ := glue mono (fun i => (hf i).2.2) he
    rw [cover] at hl
    let i : I := Classical.ofNonempty
    exact ⟨u,hl.global,((hu i).mono (sub i)).trans (hf i).1⟩

lemma saturated (hc : L.cost ≤ μ) (hd : T.Consistent D)
    (hr : ∀ i, T.Rich D (S.s i) (S.t i)) {ν : Cardinal} (hle : ν ≤ μ) :
    T.Saturated D ν where
  consistent := hd
  infinite := S.infinite.trans S.big
  big := hle.trans S.big
  power := (power_le_power_left
    (aleph0_pos.trans_le (S.infinite.trans S.big)).ne' hle).trans S.power
  realize R p g hy hp := by
    rintro ⟨Z,E,f,h,hE,hf,hh,he⟩
    exact realize S hc hd hr hy (hp.trans hle)
      (fun _ ha _ => ⟨Z,E,f,h,hE,hf, fun _ hb => hh (ha hb),he⟩)

public theorem positiveLemma : PositiveLemma.{u} where
  exists_sat {L} T {X} _ {D} hd μ := by
    let k := max (max L.cost #X) (max ℵ₀ μ)
    obtain ⟨Y,⟨S⟩⟩ := Scale.exists_scale (μ := k) <| le_max_of_le_right (le_max_left ..)
    have hc : L.cost ≤ k := le_max_of_le_left (le_max_left ..)
    obtain ⟨E,f,hf,hE,hr⟩ := extend_rich S (le_max_of_le_left (le_max_right ..)) hd hc
    exact ⟨Y,E,f,saturated S hc hE hr (le_max_of_le_right (le_max_right ..)),hf⟩

end OAI.NumberTheory.BSD.RADCOM.Positive.Theory
