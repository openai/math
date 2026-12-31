module

public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Support

/-!
Gluing and locally finite sums.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Set Filter Topology

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {ι : Type*}

namespace Raw

lemma regular_zero (x : X) : Regular (0 : Raw X) x :=
  (0 : Form X).regular x

/-- Glue local expressions. -/
lemma glue {s : ι → Set X} (a : ι → Raw X)
    (hs : ∀ i, IsOpen (s i)) (hc : ∀ x, ∃ i, x ∈ s i)
    (ha : ∀ i x, x ∈ s i → Regular (a i) x)
    (he : ∀ i j x, x ∈ s i → x ∈ s j → Agree (a i) (a j) x) :
    ∃ b : Form X, ∀ i x, x ∈ s i → Agree b.raw (a i) x := by
  choose r hr using hc
  let g : Raw X := fun n p z => a (r (p z)) n p z
  have hg (i x) (hx : x ∈ s i) : Agree g (a i) x := by
    rintro _ _ _ rfl hp
    exact he _ _ _ (hr _) hx rfl hp
  have h (x) : Regular g x := by
    apply (ha _ _ (hr x)).congr
    filter_upwards [(hs _).mem_nhds (hr x)] with _ hy using (hg _ _ hy).symm
  refine ⟨g.form h, fun i x hx => Agree.trans ?_ (hg i x hx)⟩
  exact fun _ _ _ _ hp => g.form_ev _ hp

/-- Extension by zero off a closed set. -/
lemma extension {s K : Set X} (a : Raw X)
    (hs : IsOpen s) (hK : IsClosed K) (hKs : K ⊆ s)
    (ha : ∀ x ∈ s, Regular a x)
    (hz : ∀ x ∈ s, x ∉ K → Agree a 0 x) :
    ∃ b : Form X, b.supp ⊆ K ∧ ∀ x ∈ s, Agree b.raw a x := by
  classical
  let g : Raw X := fun n p z => if p z ∈ s then a n p z else 0
  have gs (x) (hx : x ∈ s) : Agree g a x := by
    rintro _ _ _ rfl _
    exact ite_eq_left hx
  have go (x) (hx : x ∉ K) : Agree g 0 x := by
    by_cases hx' : x ∈ s
    · exact (gs _ hx').trans (hz _ hx' hx)
    rintro _ _ _ rfl _
    exact ite_eq_right hx'
  have h (x) : Regular g x := by
    by_cases hx : x ∈ K
    · apply (ha _ (hKs hx)).congr
      filter_upwards [hs.mem_nhds (hKs hx)] with _ hy using (gs _ hy).symm
    · apply (regular_zero x).congr
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with _ hy using (go _ hy).symm
  have e (x) : Agree (g.form h).raw g x :=
    fun _ _ _ _ hp => g.form_ev _ hp
  refine ⟨_, Form.supp_subset hK ?_, fun x hx => (e x).trans (gs _ hx)⟩
  exact fun x hx => (e x).trans (go x hx)

end Raw

omit [PlotSpace X] in
lemma locFinite_finset {s : ι → Set X} (h : LocallyFinite s) (x : X) :
    ∃ u : Finset ι, ∀ᶠ y in 𝓝 x, ∀ i ∉ u, y ∉ s i := by
  obtain ⟨t, ht, hf⟩ := h x
  refine ⟨hf.toFinset, ?_⟩
  filter_upwards [ht] with y hy
  exact fun i hi hiy => hi (hf.mem_toFinset.mpr ⟨y,hiy,hy⟩)

namespace Form

private def sumRaw (a : ι → Form X) : Raw X :=
  fun _ p z => ∑ᶠ i, (a i).ev p z

variable {a : ι → Form X}

private lemma sumRaw_agree {x} (u : Finset ι) (h : ∀ i ∉ u, Agree (a i) 0 x) :
    Raw.Agree (sumRaw a) (∑ i ∈ u, a i).raw x := by
  intro _ p z e hp
  refine Eq.trans ?_ (ev_sum p z u a).symm
  refine finsum_eq_sum_of_support_subset _ ?_
  intro i hi
  by_contra hn
  exact hi (h i hn e hp)

variable (h : LocallyFinite (fun i => (a i).supp))

include h in
private lemma sumRaw_regular (x : X) : Raw.Regular (sumRaw a) x := by
  obtain ⟨u, hu⟩ := locFinite_finset h x
  apply ((∑ i ∈ u, a i).regular x).congr
  filter_upwards [hu] with y hy
  exact (sumRaw_agree u (fun i hi => off_supp (hy i hi))).symm

/-- Locally finite sum. -/
@[no_expose] def lsum : Form X :=
  (sumRaw a).form (sumRaw_regular h)

lemma ev_lsum {n} {p : V n → X} {z} (hp : Plot p z) :
    (lsum h).ev p z = ∑ᶠ i, (a i).ev p z :=
  (sumRaw a).form_ev _ hp

lemma agree_lsum {x} (u : Finset ι) (hx : ∀ i ∉ u, Agree (a i) 0 x) :
    Agree (lsum h) (∑ i ∈ u, a i) x :=
  fun _ _ _ e hp => (ev_lsum h hp).trans (sumRaw_agree u hx e hp)

lemma lsum_mem_band {P : ℕ → ℕ → Prop} (ha : ∀ i, a i ∈ band X P) :
    lsum h ∈ band X P := by
  intro _ p z hp
  obtain ⟨u, hu⟩ := locFinite_finset h (p z)
  rw [agree_lsum h u (fun i hi => off_supp (hu.self_of_nhds i hi)) rfl hp]
  exact mem_band.mp ((band X P).sum_mem fun i _ => ha i) hp

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
