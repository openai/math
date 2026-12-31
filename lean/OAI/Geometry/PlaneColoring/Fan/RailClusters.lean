module

public import OAI.Geometry.PlaneColoring.Fan.Model.ProofVertex

/-! # Reading clusters on rails -/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Fan

open Set Filter _root_.Topology

variable {H : Cover} {x : ℂ} {θ : ℝ} {t : Bool} {p : Palette}

def walk (x : ℂ) (θ : ℝ) (t : Bool) (ε : ℝ) := x + ray (shift θ t ε)

@[simp] lemma walk_zero (x θ t) : walk x θ t 0 = x + ray θ := by simp [walk]

lemma continuous_walk (x θ t) : Continuous (walk x θ t) :=
  continuous_const.add (continuous_ray.comp (continuous_shift ..))

lemma tendsto_walk (x θ t) :
    Tendsto (walk x θ t) (𝓝[>] 0) (𝓝 (x + ray θ)) :=
  (walk_zero x θ t) ▸ (continuous_walk x θ t).continuousWithinAt

lemma ray_shift_eventually_ne (θ t) (z : ℂ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ray (shift θ t ε) ≠ z := by
  by_cases e : ray θ = z
  · subst z
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 6)] with ε h
    intro eq
    rcases h with ⟨lo,hi⟩
    have ea := ray_inj (by
      apply abs_lt.mpr; rw [shift]
      split <;> constructor <;> linarith) eq
    rw [shift] at ea; split at ea <;> linarith
  · exact ((continuous_ray.tendsto _).comp (shift_tendsto θ t)).eventually
      (eventually_ne_nhds e)

lemma Cluster.freq (h : Cluster H x θ t p) :
    ∃ᶠ φ in 𝓝 θ, H.Reading x φ p := by
  intro hn; exact h ((shift_tendsto θ t).eventually hn)

lemma cluster_or (h : ∃ᶠ φ in 𝓝 θ, H.Reading x φ p) :
    Cluster H x θ false p ∨ Cluster H x θ true p := by
  by_cases hr : H.Reading x θ p
  · exact .inl ((shift_tendsto θ false).eventually hr.eventually).frequently
  by_contra! hn
  obtain ⟨a,ha,an⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (not_frequently.mp hn.1)
  obtain ⟨b,hb,bn⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (not_frequently.mp hn.2)
  have he : ∀ᶠ φ in 𝓝 θ, φ ∈ Ioo (θ-a) (θ+b) :=
    Ioo_mem_nhds (sub_lt_self θ ha) (lt_add_of_pos_right _ hb)
  obtain ⟨φ,hφ,lo,hi⟩ := (h.and_eventually he).exists
  rcases lt_trichotomy φ θ with lt|rfl|gt
  · exact an (show θ-φ ∈ Ioo 0 a by constructor <;> linarith)
      (by rwa [show shift θ false (θ-φ) = φ by simp [shift]])
  · contradiction
  · exact bn (show φ-θ ∈ Ioo 0 b by constructor <;> linarith)
      (by simpa [shift] using hφ)

lemma eventual_cluster (H : Cover) (x θ t) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p, H.Reading x (shift θ t ε) p → Cluster H x θ t p := by
  apply eventually_all.mpr
  intro p
  by_cases h : Cluster H x θ t p
  · exact .of_forall fun _ _ => h
  exact (not_frequently.mp h).mono fun _ hn hr => False.elim (hn hr)

lemma live_of_reading {φ} (h : H.Reading x φ p) : H.Live (x + ray φ) p := by
  have he : ∀ᶠ φ' in 𝓝 φ, x + ray φ' ∈ H.locus p :=
    h.eventually.mono fun _ hr => show p ⊆ _ from le_of_eq hr.eq.symm
  obtain ⟨K, -, hc, hnt, hK, hk⟩ := LocalGeometry.unit_arc_continuum he
  exact H.live_on_common_set hc hnt hK hk.self_of_nhds

lemma Cluster.live (h : Cluster H x θ t p) : H.Live (x + ray θ) p := by
  apply (H.isClosed_live _).mem_of_frequently_of_tendsto _ (tendsto_walk x θ t)
  exact h.mono fun _ hr => live_of_reading hr

lemma edge_of_reading {φ} {a b} (h : H.Reading x φ p) (ne : a ≠ b)
    (hs : ({a,b} : Palette) ⊆ p) : H.Edge (x + ray φ) a b := by
  have he : ∀ᶠ φ' in 𝓝 φ, x + ray φ' ∈ H a ∩ H b := by
    filter_upwards [h.eventually] with _ hr
    constructor <;> rw [← H.mem_M,hr.eq] <;> apply hs <;> simp
  obtain ⟨K,hco,hc,hnt,hK,hk⟩ := LocalGeometry.unit_arc_continuum he
  exact H.edge_of_presubset ne hco hc hnt hK hk.self_of_nhds

namespace Rail

def Y (H : Cover) (x : ℂ) (θ : ℝ) (t : Bool) (a : Color) :=
  ∃ p, Cluster H x θ t p ∧ a ∈ p

def Core (H : Cover) (x : ℂ) (θ : ℝ) (t : Bool) (a : Color) :=
  ∀ p, Cluster H x θ t p → a ∈ p

def Edge (H : Cover) (x : ℂ) (θ : ℝ) (t : Bool) (a b : Color) :=
  ∃ p, Cluster H x θ t p ∧ ({a,b} : Palette) ⊆ p

def E (H : Cover) (x : ℂ) (θ : ℝ) (t : Bool) (p : Palette) :=
  p.card = 2 ∧ ∃ q, Cluster H x θ t q ∧ p ⊆ q

variable {a b : Color}

lemma Y.freq (h : Y H x θ t a) : ∃ᶠ ε in 𝓝[>] (0 : ℝ), walk x θ t ε ∈ H a := by
  obtain ⟨p,hp,ha⟩ := h
  exact hp.mono fun ε hr => by rwa [walk, ← H.mem_M,hr.eq]

lemma Y.end_mem (h : Y H x θ t a) : a ∈ H.M (x + ray θ) := by
  obtain ⟨p,hp,ha⟩ := h
  exact hp.live.1 ha

lemma core_iff : Core H x θ t a ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ), walk x θ t ε ∈ H a := by
  constructor
  · intro h
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_eventually_nhdsWithin.mpr (eventual_cluster H x θ t)] with ε hε he
    rw [isOpen_Ioi.nhdsWithin_eq hε] at he
    apply (H.closed a).mem_of_frequently_of_tendsto _ ((continuous_walk x θ t).tendsto ε)
    have freq := mem_closure_iff_frequently.mp
      ((H.dense_regular x).preimage (isOpenMap_shift θ t) ε)
    exact (freq.and_eventually he).mono fun _ hj =>
      H.mem_M.mp (h _ (hj.2 _ (Cover.Regular.reading hj.1)))
  · intro he p hp
    obtain ⟨_,hr,hm⟩ := (hp.and_eventually he).exists
    rw [← hr.eq]
    exact H.mem_M.mpr hm

lemma Core.component (h : Core H x θ t a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), walk x θ t ε ∈ connectedComponentIn (H a) (x + ray θ) := by
  have he := core_iff.mp h
  obtain ⟨r,hr,hw⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hz : x + ray θ ∈ H a :=
    (H.closed a).mem_of_frequently_of_tendsto he.frequently (tendsto_walk ..)
  let K := walk x θ t '' Ico 0 r
  have hc : IsPreconnected K :=
    isPreconnected_Ico.image _ (continuous_walk ..).continuousOn
  have hm : x + ray θ ∈ K := ⟨0,⟨le_rfl,hr⟩,walk_zero ..⟩
  have hs : K ⊆ H a := by
    rintro _ ⟨ε,⟨lo,hi⟩,rfl⟩
    rcases lo.eq_or_lt with rfl|lt
    · rwa [walk_zero]
    exact hw ⟨lt,hi⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < r from hr)] with ε hε
  exact hc.subset_connectedComponentIn hm hs ⟨ε,⟨hε.1.le,hε.2⟩,rfl⟩

lemma Edge.freq (h : Edge H x θ t a b) (ne : a ≠ b) :
    ∃ᶠ ε in 𝓝[>] (0 : ℝ), H.Edge (walk x θ t ε) a b := by
  obtain ⟨_,hp,hs⟩ := h
  exact hp.mono fun _ hr => edge_of_reading hr ne hs

lemma Edge.end_edge (h : Edge H x θ t a b) (ne : a ≠ b) :
    H.Edge (x + ray θ) a b :=
  (H.isClosed_edge a b).mem_of_frequently_of_tendsto (h.freq ne) (tendsto_walk ..)

lemma E_iff : E H x θ t p ↔ PairHas p (Edge H x θ t) := by
  constructor
  · rintro ⟨c,e⟩
    obtain ⟨_,_,ne,rfl⟩ := Finset.card_eq_two.mp c
    exact ⟨_,_,ne,rfl,e⟩
  · intro h
    refine ⟨h.card,?_⟩
    obtain ⟨_,_,_,rfl,e⟩ := h; exact e

end Rail

namespace Frame

variable {l} (f : Frame H l) {d : D}

lemma sample_rot_disjoint (hd : d.ok l) (x : ℂ) (t : Bool) :
    Disjoint (f.sample x d t) (f.sample x d.rot t) := by
  have hr := f.reading x d.rot t
  rw [D.j_rot] at hr
  obtain ⟨ε,h,h'⟩ := ((f.reading x d t).and hr).exists
  rw [← h'.eq]
  apply h.disjoint_ray
  rw [ray_shift_congr (f.ray_angle_rot hd),
    show shift (f.angle d + 1) t ε = shift (f.angle d) t ε + 1 by unfold shift; ring,
    dist_ray_add_one]

lemma sample_translated {x y : ℂ} (hxy : dist x y = 1) (d : D) (t : Bool) :
    Disjoint (f.sample x d t) (f.sample y d t) := by
  obtain ⟨ε,⟨h,h'⟩,ne,ne'⟩ := (((f.reading x d t).and (f.reading y d t)).and
    (((f.phase d.j).generic t).1
      ((ray_shift_eventually_ne (f.angle d) t (x-y)).and
        (ray_shift_eventually_ne (f.angle d) t (y-x))))).exists
  rw [← h'.eq]
  apply h.disjoint
  · rwa [dist_add_right]
  · intro e; apply ne; rw [← e]; abel
  · intro e; apply ne'
    rw [two_smul] at e
    linear_combination (norm := abel) -e

end Frame
end OAI.Geometry.PlaneColoring.Fan
