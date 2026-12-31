module

public import OAI.Geometry.PlaneColoring.Fan.Model
public import OAI.Geometry.PlaneColoring.Cover.BlockerProperties

/-! # Extending compatible samples to full phases -/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Fan
open Set Filter _root_.Topology

variable {H : Cover}

@[simp] lemma shift_zero (θ : ℝ) (t) : shift θ t 0 = θ := by simp [shift]

lemma continuous_shift (θ : ℝ) (t) : Continuous (shift θ t) := by
  cases t <;> unfold shift <;> simp <;> fun_prop

lemma shift_tendsto (θ : ℝ) (t) : Tendsto (shift θ t) (𝓝[>] 0) (𝓝 θ) := by
  simpa [ContinuousWithinAt] using (continuous_shift θ t).continuousWithinAt (x := 0) (s := Ioi 0)

lemma isOpenMap_shift (θ : ℝ) (t) : IsOpenMap (shift θ t) := by
  cases t
  · exact (isOpenMap_add_left θ).comp (isOpenMap_neg ℝ)
  · exact isOpenMap_add_left θ

def Generic (U : Ultrafilter ℝ) : Prop :=
  (U : Filter ℝ) ≤ 𝓝[>] 0 ∧ ∀ A, IsOpen A → Dense A → A ∈ (U : Filter ℝ)

/-- Build a generic infinitesimal subject to simultaneous open constraints. -/
lemma exists_generic {ι : Type*} (p : ι → ℝ → Prop) (s : Set ι)
    (ho : ∀ i, IsOpen {ε | p i ε})
    (hf : ∀ u, u.Finite → u ⊆ s → ∃ᶠ ε in 𝓝[>] 0, ∀ i ∈ u, p i ε) :
    ∃ U, Generic U ∧ ∀ i ∈ s, ∀ᶠ ε in (U : Filter ℝ), p i ε := by
  let I := {u : Set ι // u.Finite ∧ u ⊆ s} × {A : Set ℝ // IsOpen A ∧ Dense A}
  let l (i : I) := 𝓝[>] 0 ⊓ 𝓟 {ε | (∀ j ∈ i.1.1, p j ε) ∧ ε ∈ i.2.1}
  have : (⨅ i, l i).NeBot := by
    apply iInf_neBot_of_directed
    · rintro ⟨⟨u, hu, hu'⟩, A, a, ha⟩ ⟨⟨v, hv, hv'⟩, B, b, hb⟩
      refine ⟨⟨⟨_, hu.union hv, union_subset hu' hv'⟩, _, a.inter b,
        ha.inter_of_isOpen_left hb a⟩, ?_, ?_⟩
      · exact inf_le_inf le_rfl <| principal_mono.mpr
          fun ε h => ⟨fun j hj => h.1 j (.inl hj), h.2.1⟩
      · exact inf_le_inf le_rfl <| principal_mono.mpr
          fun ε h => ⟨fun j hj => h.1 j (.inr hj), h.2.2⟩
    · rintro ⟨⟨u, hu, hu'⟩, A, -, ha⟩
      apply frequently_iff_neBot.mp
      intro bad
      obtain ⟨x, hx, hx', ne⟩ := ((hf u hu hu').and_eventually
        (eventually_mem_nhdsWithin.and (eventually_eventually_nhdsWithin.mpr bad))).exists
      rw [isOpen_Ioi.nhdsWithin_eq hx'] at ne
      have e : ∀ᶠ y in 𝓝 x, ∀ i ∈ u, p i y :=
        (eventually_all_finite hu).mpr fun i hi => (ho i).mem_nhds (hx i hi)
      exact mem_closure_iff_frequently.mp (ha x) <| (e.and ne).mono fun _ h h' => h.2 ⟨h.1,h'⟩
  let U := Ultrafilter.of (⨅ i, l i)
  have hU (i) : (U : Filter ℝ) ≤ l i := (Ultrafilter.of_le _).trans (iInf_le _ i)
  let i0 : I :=
    ⟨⟨∅, finite_empty, empty_subset s⟩, univ, isOpen_univ, dense_univ⟩
  refine ⟨U, ⟨(hU i0).trans inf_le_left, fun A a ha => ?_⟩, fun j hj => ?_⟩
  · exact mem_of_superset
      (le_principal_iff.mp ((hU ⟨i0.1, A,a,ha⟩).trans inf_le_right)) fun _ h => h.2
  · let ij : I := ⟨⟨_, finite_singleton j, singleton_subset_iff.mpr hj⟩, i0.2⟩
    exact mem_of_superset (le_principal_iff.mp ((hU ij).trans inf_le_right))
      fun _ h => h.1 j rfl

lemma Generic.reading {U} (h : Generic U) (H : Cover) (x : ℂ) (θ : ℝ) (t : Bool) :
    ∃ p, ∀ᶠ ε in (U : Filter ℝ), H.Reading x (shift θ t ε) p := by
  have he : ∀ᶠ ε in (U : Filter ℝ), H.Regular x (shift θ t ε) :=
    h.2 _ ((H.isOpen_regular x).preimage (continuous_shift θ t))
      ((H.dense_regular x).preimage (isOpenMap_shift θ t))
  simp only [← Ultrafilter.frequently_iff_eventually]
  apply frequently_exists.mp
  exact he.frequently.mono fun _ e => ⟨_, e.reading⟩

variable {α : ℝ}

lemma Simultaneous.realize {t} {f} {s : Set (ℂ × ℤ)}
    (h : ∀ u, u.Finite → u ⊆ s → Simultaneous H α t f u) :
    ∃ U, Generic U ∧ ∀ x k, (x,k) ∈ s →
      ∀ᶠ ε in (U : Filter ℝ), H.Reading x (shift (α + k) t ε) (f x k) := by
  let p (z : ℂ × ℤ) ε := H.Reading z.1 (shift (α + z.2) t ε) (f z.1 z.2)
  have ho (z) : IsOpen {ε | p z ε} :=
    isOpen_iff_mem_nhds.mpr fun _ he => (continuous_shift _ _).continuousAt.eventually
      (Cover.Reading.eventually he)
  obtain ⟨U, hu, he⟩ := exists_generic p s ho h
  exact ⟨U, hu, fun x k => he (x,k)⟩

theorem Phase.exists_extend (f : Bool → ℂ → ℤ → Palette) (s : Bool → Set (ℂ × ℤ))
    (h : ∀ t u, u.Finite → u ⊆ s t → Simultaneous H α t (f t) u) :
    ∃ p : Phase H, p.α = α ∧ ∀ t x k, (x,k) ∈ s t → p.read t x k = f t x k := by
  choose U hu he using fun t => Simultaneous.realize (h t)
  choose g hg using fun t x (k : ℤ) => (hu t).reading H x (α + k) t
  refine ⟨⟨α,g,?_⟩,rfl,?_⟩
  · intro t a ha
    apply Frequently.filter_mono _ (hu t).1
    exact ((eventually_all_finite ha).mpr fun z _ => hg t z.1 z.2).frequently
  · intro t x k hm
    obtain ⟨_, a, b⟩ := ((hg t x k).and (he t x k hm)).exists
    exact a.eq.symm.trans b.eq

lemma Phase.exists_angle (H : Cover) (α : ℝ) : ∃ p : Phase H, p.α = α := by
  have h := Phase.exists_extend (H := H) (α := α) (fun _ _ _ => ∅) (fun _ => ∅)
    (fun _ _ _ hu => (Eventually.of_forall (fun _ _ hz => (hu hz).elim)).frequently)
  exact h.imp fun _ => And.left

lemma Phase.realize (p : Phase H) (t : Bool) :
    ∃ U, Generic U ∧ ∀ x (k : ℤ),
      ∀ᶠ ε in (U : Filter ℝ), H.Reading x (shift (p.α + k) t ε) (p.read t x k) := by
  obtain ⟨U,hu,he⟩ := Simultaneous.realize (s := univ) fun u h _ => p.sync t u h
  exact ⟨U, hu, fun x k => he x k trivial⟩

def Phase.ultra (p : Phase H) (t : Bool) := (p.realize t).choose

lemma Phase.generic (p : Phase H) (t : Bool) : Generic (p.ultra t) :=
  (p.realize t).choose_spec.1

lemma Phase.reading (p : Phase H) (t : Bool) (x) (k : ℤ) :
    ∀ᶠ ε in (p.ultra t : Filter ℝ), H.Reading x (shift (p.α + k) t ε) (p.read t x k) :=
  (p.realize t).choose_spec.2 x k

lemma Phase.cluster (p : Phase H) (t : Bool) (x) (k : ℤ) :
    Cluster H x (p.α + k) t (p.read t x k) :=
  (p.reading t x k).frequently.filter_mono (p.generic t).1

lemma ray_shift_congr {θ θ'} (h : ray θ = ray θ') (t ε) :
    ray (shift θ t ε) = ray (shift θ' t ε) := by rw [shift, shift, ray_add, ray_add, h]

lemma Cluster.congr {x θ θ' t p} (h : Cluster H x θ t p) (e : ray θ = ray θ') :
    Cluster H x θ' t p :=
  h.mono fun _ hr => hr.congr_ray (ray_shift_congr e.symm _ _)

lemma Cluster.letter {x θ t p} (h : Cluster H x θ t p) : H.Letter x p := by
  obtain ⟨_,hr⟩ := h.exists
  exact hr.letter

lemma Phase.read_congr (p : Phase H) (t : Bool) (x) {k k' : ℤ}
    (e : ray (p.α + k) = ray (p.α + k')) : p.read t x k = p.read t x k' := by
  obtain ⟨_,a,b⟩ := ((p.reading t x k).and (p.reading t x k')).exists
  rw [← a.eq, ← b.eq, ray_shift_congr e]

lemma Frame.reading {l} (f : Frame H l) (x d t) :
    ∀ᶠ ε in ((f.phase (D.j d)).ultra t : Filter ℝ),
      H.Reading x (shift (f.angle d) t ε) (f.sample x d t) := by
  simpa only [Int.cast_natCast, Frame.angle, Frame.sample]
    using (f.phase d.j).reading t x d.k.toNat

lemma Frame.cluster {l} (f : Frame H l) (x d t) :
    Cluster H x (f.angle d) t (f.sample x d t) :=
  (f.reading x d t).frequently.filter_mono ((f.phase d.j).generic t).1

end OAI.Geometry.PlaneColoring.Fan
