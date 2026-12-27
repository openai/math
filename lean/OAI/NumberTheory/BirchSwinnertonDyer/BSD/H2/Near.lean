module

public import OAI.NumberTheory.BirchSwinnertonDyer.Loose

/-!
# Tightness relative to a point
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open Set _root_.Filter Filter Topology

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w : X} {r s t : ℝ}


omit [Loose X] in
lemma Bound.near (h : Bound x y) : Near x y :=
  subset_closure (show y ∈ {z | Bound x z} from h)

omit [Loose X] in
lemma Near.approx (h : Near x y) {ε : ℝ} (hε : 0 < ε) : ∃ z, Bound x z ∧ dist y z < ε :=
  Metric.mem_closure_iff.mp h ε hε

lemma Near.tendsto_crop (h : Near x y) : Tendsto (fun t => crop x t y) atTop (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨z,hz,hz'⟩ := h.approx (half_pos hε)
  filter_upwards [hz.crop_eventually] with t ht
  have h₁ := dist_crop_right x t y z
  rw [ht] at h₁
  exact (dist_triangle _ z _).trans_lt (by rw [dist_comm z]; linarith only [h₁,hz'])

lemma near_iff_tendsto_crop : Near x y ↔ Tendsto (fun t => crop x t y) atTop (𝓝 y) :=
  ⟨Near.tendsto_crop, fun h =>
    mem_closure_of_tendsto h <| Eventually.of_forall fun _ => bound_crop ..⟩

lemma near_iff_closure : Near x y ↔ (x,y) ∈ closure {p : X × X | Bound p.1 p.2} := by
  constructor
  · intro h
    exact mem_closure_of_tendsto (tendsto_const_nhds.prodMk_nhds h.tendsto_crop)
      (Eventually.of_forall fun _ => bound_crop ..)
  intro h
  rw [Near, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨⟨z,w⟩,hb,hzw⟩ := Metric.mem_closure_iff.mp h (ε/3) (by positivity)
  rw [Prod.dist_eq, max_lt_iff] at hzw
  change dist x z < _ ∧ dist y w < _ at hzw
  change Bound z w at hb
  obtain ⟨t,ht⟩ := hb.crop_eventually.exists
  refine ⟨crop x t w, bound_crop .., (dist_triangle _ w _).trans_lt ?_⟩
  have hh := dist_crop_left x z t w
  rw [ht, dist_comm] at hh
  linarith only [hh,hzw.1,hzw.2]

lemma isClosed_near : IsClosed {p : X × X | Near p.1 p.2} := by
  simp_rw [near_iff_closure]
  exact isClosed_closure

omit [Loose X] in
lemma isClosed_near_right (x : X) : IsClosed {y | Near x y} := isClosed_closure

lemma Near.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f g : ι → X}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y))
    (h : ∀ᶠ i in l, Near (f i) (g i)) : Near x y :=
  isClosed_near.mem_of_tendsto (hf.prodMk_nhds hg) h

omit [Loose X] in
@[refl] lemma Near.refl (x : X) : Near x x := (Bound.refl x).near

@[symm] lemma Near.symm (h : Near x y) : Near y x :=
  Near.of_tendsto h.tendsto_crop tendsto_const_nhds
    (Eventually.of_forall fun _ => (bound_crop ..).symm.near)

omit [Loose X] in
lemma Bound.trans_near (h : Bound x y) (k : Near y z) : Near x z :=
  closure_mono (s := {w | Bound y w}) (t := {w | Bound x w})
    (fun _ hw => h.trans hw) k

@[trans] lemma Near.trans (h : Near x y) (k : Near y z) : Near x z :=
  Near.of_tendsto h.symm.tendsto_crop tendsto_const_nhds
    (Eventually.of_forall fun _ => (bound_crop ..).symm.trans_near k)

lemma Near.shift_right (h : Near x y) (t : ℝ) : Near x (shift t y) :=
  h.trans (bound_shift _ _).near

lemma Near.sup_pair (h : Near x y) (k : Near z w) : Near (x ⊔ z) (y ⊔ w) :=
  mem_closure_of_tendsto (h.tendsto_crop.sup_nhds k.tendsto_crop) <|
    Eventually.of_forall fun _ => (bound_crop ..).sup_pair (bound_crop ..)

lemma Near.inf_pair (h : Near x y) (k : Near z w) : Near (x ⊓ z) (y ⊓ w) :=
  mem_closure_of_tendsto (h.tendsto_crop.inf_nhds k.tendsto_crop) <|
    Eventually.of_forall fun _ => (bound_crop ..).inf_pair (bound_crop ..)

lemma Near.sup (h : Near x y) (k : Near x z) : Near x (y ⊔ z) := by simpa using h.sup_pair k
lemma Near.inf (h : Near x y) (k : Near x z) : Near x (y ⊓ z) := by simpa using h.inf_pair k

lemma Near.of_between (h : Near w x) (k : Near w z) (l : x ≤ y) (u : y ≤ z) : Near w y := by
  refine h.trans ?_
  simpa [l,u] using (h.symm.trans k).inf_pair (Near.refl y)

lemma Tight.of_point (x : X) (h : ∀ y, Near x y) : Tight X :=
  ⟨fun y z => (h y).symm.trans (h z)⟩

lemma Tight.of_dense {s : Set X} (hs : Dense s) (h : ∀ x ∈ s, ∀ y ∈ s, Near x y) :
    Tight X := by
  refine ⟨fun x y => ?_⟩
  have hc : (x,y) ∈ closure (s ×ˢ s) := (hs.prod hs) (x,y)
  exact closure_minimal (s := s ×ˢ s) (t := {p | Near p.1 p.2})
    (fun _ hp => h _ hp.1 _ hp.2) isClosed_near hc

open OrderDual

omit [Loose X] in
@[simp] lemma near_toDual_iff : Near (toDual x) (toDual y) ↔ Near x y := by
  rw [Near, Near, Metric.mem_closure_iff, Metric.mem_closure_iff]
  simp only [_root_.Set.mem_ofPred_eq, ← toDual.exists_congr_right, bound_toDual_iff]
  rfl

omit [Loose X] in
instance [Tight X] : Tight Xᵒᵈ where
  near x y := (near_toDual_iff (x := ofDual x) (y := ofDual y)).mpr (near _ _)

lemma Near.map_of_bound {Y : Type*} [Lattice Y] [Shifted Y] [MetricSpace Y]
    (f : X → Y) (cf : Continuous f)
    (bf : ∀ ⦃a b⦄, Bound a b → Bound (f a) (f b))
    (h : Near x y) : Near (f x) (f y) :=
  mem_closure_of_tendsto ((cf.tendsto _).comp h.tendsto_crop)
    (Eventually.of_forall fun _ => bf (bound_crop ..))

lemma Near.map {Y : Type*} [Lattice Y] [Shifted Y] [MetricSpace Y]
    (f : X → Y) (cf : Continuous f) (mf : Monotone f)
    (sf : ∀ t x, f (shift t x) = shift t (f x))
    (h : Near x y) : Near (f x) (f y) :=
  h.map_of_bound f cf (fun _ _ => Bound.map f mf sf)

lemma Near.tendsto_inf (h : Near x y) :
    Tendsto (fun t => y ⊓ shift t x) atTop (𝓝 y) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
    (tendsto_iff_dist_tendsto_zero.mp h.tendsto_crop)
  rw [dist_comm, dist_comm (crop ..)]
  exact dist_inf_nearest y inf_le_right

lemma Near.tendsto_sup (h : Near x y) :
    Tendsto (fun t => y ⊔ shift (-t) x) atTop (𝓝 y) :=
  (near_toDual_iff.mpr h).tendsto_inf

lemma near_of_edges (hs : Tendsto (fun t => y ⊔ shift (-t) x) atTop (𝓝 y))
    (hi : Tendsto (fun t => y ⊓ shift t x) atTop (𝓝 y)) : Near x y := by
  rw [near_iff_tendsto_crop, tendsto_iff_dist_tendsto_zero]
  rw [tendsto_iff_dist_tendsto_zero] at hs hi
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun t => dist (y ⊔ shift (-t) x) y + dist (y ⊓ shift t x) y)
    (fun t => ?_) (by simpa using hs.add hi)
  exact (dist_triangle _ (y ⊓ shift t x) _).trans (add_le_add (dist_inf_right_le ..) le_rfl)

lemma Near.eq_of_vol (h : Near x y) (hle : x ≤ y) (hv : vol x = vol y) : x = y := by
  refine tendsto_nhds_unique ?_ h.tendsto_inf
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have l : x ≤ y ⊓ shift t x := le_inf hle (le_shift_self ht x)
  refine Bound.eq_of_vol ?_ l (le_antisymm (vol_mono l) ((vol_mono inf_le_left).trans_eq hv.symm))
  exact Bound.of_window (show shift 0 x ≤ _ by simpa using l) inf_le_right

lemma Near.gap_eq_zero (h : Near x y) : gap x y = 0 ↔ x ≤ y :=
  ⟨fun k => sup_eq_right.mp <|
    (h.symm.sup (Near.refl _)).eq_of_vol le_sup_right (sub_eq_zero.mp k).symm |>.symm,
    gap_of_le⟩

lemma vol_strictMono [Tight X] : StrictMono (vol : X → ℝ) :=
  fun _ _ h => lt_of_le_of_ne (vol_mono h.le) fun e => h.ne ((near _ _).eq_of_vol h.le e)

lemma gap_eq_zero [Tight X] : gap x y = 0 ↔ x ≤ y := (near _ _).gap_eq_zero

lemma Near.modular (h : Near x y) (l : x ≤ y) (z : X) :
    (x ⊔ z) ⊓ y = x ⊔ (z ⊓ y) := by
  have k : x ⊔ (z ⊓ y) ≤ (x ⊔ z) ⊓ y :=
    sup_le (le_inf le_sup_left l) (inf_le_inf le_sup_right le_rfl)
  have a : Near x (x ⊔ (z ⊓ y)) :=
    (Near.refl x).of_between h le_sup_left (k.trans inf_le_right)
  have b : Near x ((x ⊔ z) ⊓ y) :=
    (Near.refl x).of_between h (le_inf le_sup_left l) inf_le_right
  refine ((a.symm.trans b).eq_of_vol k ?_).symm
  have u := vol_modular (x ⊔ z) y
  have v := vol_modular x (z ⊓ y)
  rw [sup_right_comm x z y, sup_eq_right.mpr l, sup_comm y] at u
  rw [← inf_assoc, inf_right_comm x z y, inf_eq_left.mpr l] at v
  linarith only [u,v,vol_modular z y,vol_modular x z]

theorem isModularLattice [Tight X] : IsModularLattice X :=
  ⟨fun y _ h => ((near _ _).modular h y).le⟩

lemma crop_inf_sup (x y : X) (ht : 0 ≤ t) :
    crop x t y = (y ⊓ shift t x) ⊔ shift (-t) x := by
  have h : Near (shift (-t) x) (shift t x) :=
    (bound_shift _ _).near.symm.trans (bound_shift _ _).near
  rw [crop, sup_comm, h.modular (monotone_shift_left _ (neg_le_self ht)), sup_comm]

lemma crop_toDual (x y : X) (ht : 0 ≤ t) :
    crop (toDual x) t (toDual y) = toDual (crop x t y) := by
  rw [crop_inf_sup x y ht, crop, shift_toDual, shift_toDual, neg_neg]
  rfl

lemma crop_crop (x y : X) (hs : 0 ≤ s) (hst : s ≤ t) :
    crop x s (crop x t y) = crop x s y := by
  have h : Near (shift (-s) x) (shift t x) :=
    (bound_shift _ _).near.symm.trans (bound_shift _ _).near
  have e := h.modular (monotone_shift_left _ ((neg_le_self hs).trans hst)) (y ⊔ shift (-t) x)
  rw [crop, crop, crop, sup_comm (_ ⊓ _), ← e, inf_assoc,
    inf_eq_right.mpr (monotone_shift_left _ hst), sup_left_comm,
    sup_eq_left.mpr (monotone_shift_left _ (neg_le_neg hst))]

variable [CompleteSpace X]

theorem exists_isLUB_mono {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {f : ι → X} (hf : Monotone f) (hb : BddAbove (range f)) :
    ∃ x, IsLUB (range f) x ∧ Tendsto f atTop (𝓝 x) := by
  obtain ⟨y,hy⟩ := hb
  have h : Cauchy (map f atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    let g i := dist (f i) y ^ 2
    have gb : BddBelow (range g) := ⟨0, by rintro _ ⟨i,rfl⟩; exact sq_nonneg _⟩
    obtain ⟨i,hi⟩ := exists_lt_of_ciInf_lt
      (show iInf g < iInf g + (ε/2)^2 from lt_add_of_pos_right _ (by positivity))
    refine ⟨Metric.ball (f i) (ε/2), ?_, ?_⟩
    · refine mem_map.mpr ((eventually_ge_atTop i).mono fun j hij => ?_)
      change dist (f j) (f i) < ε/2
      rw [dist_comm, ← sq_lt_sq₀ dist_nonneg (by positivity)]
      have p : dist (f i) (f j)^2 + g j ≤ g i :=
        dist_sq_add_of_le (hf hij) (hy (mem_range_self j))
      linarith only [p,hi,ciInf_le gb j]
    · intro a ha b hb
      exact (dist_triangle _ (f i) _).trans_lt
        ((add_lt_add (Metric.mem_ball.mp ha) (by rw [dist_comm]; exact hb)).trans_eq
          (add_halves ε))
  obtain ⟨x,hx⟩ := CompleteSpace.complete h
  change Tendsto f atTop (𝓝 x) at hx
  refine ⟨x, ⟨?_,?_⟩, hx⟩
  · rintro _ ⟨i,rfl⟩
    exact ge_of_tendsto hx ((eventually_ge_atTop i).mono fun _ hij => hf hij)
  · intro a ha
    exact le_of_tendsto' hx fun i => ha (mem_range_self i)

theorem exists_isGLB_anti {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {f : ι → X} (hf : Antitone f) (hb : BddBelow (range f)) :
    ∃ x, IsGLB (range f) x ∧ Tendsto f atTop (𝓝 x) :=
  letI : CompleteSpace Xᵒᵈ := (inferInstance : CompleteSpace X)
  exists_isLUB_mono (X := Xᵒᵈ) (f := fun i => toDual (f i)) hf hb

theorem loose_exists_isLUB {s : Set X} (hs : s.Nonempty) (hb : BddAbove s) :
    ∃ x, IsLUB s x := by
  let ι := (upperBounds s)ᵒᵈ
  let f (i : ι) := (ofDual i).val
  have : IsDirectedOrder ι :=
    ⟨fun i j =>
      ⟨toDual ⟨f i ⊓ f j, fun _ h => le_inf ((ofDual i).property h) ((ofDual j).property h)⟩,
       inf_le_left, inf_le_right⟩⟩
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := hb
  have : Nonempty ι := ⟨toDual ⟨b,hb⟩⟩
  obtain ⟨x,hx,_⟩ := exists_isGLB_anti (f := f) (fun _ _ h => h)
    ⟨a, by rintro _ ⟨i,rfl⟩; exact (ofDual i).property ha⟩
  have e : range f = upperBounds s := Subtype.range_coe
  rw [e] at hx
  exact ⟨x,isGLB_upperBounds.mp hx⟩

theorem loose_exists_isGLB {s : Set X} (hs : s.Nonempty) (hb : BddBelow s) :
    ∃ x, IsGLB s x :=
  letI : CompleteSpace Xᵒᵈ := (inferInstance : CompleteSpace X)
  loose_exists_isLUB (X := Xᵒᵈ) (s := s) hs hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
