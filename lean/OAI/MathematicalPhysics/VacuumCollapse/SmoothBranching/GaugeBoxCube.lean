module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeInterpolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps

/-!
# Flattening and operations for box and cube gauges

* Cubes of functions with `cube` bounds: to estimate the `box` bound,
  merge the box with a disjoint box testing the `cube` index.
  This is an exact criterion, `Gauge.Valid.flatten_iff`, as is the
  asymptotic version `EvValid.flatten_iff`.
* `Gauge.Valid.cube_interpolate` for interpolating `cube` indices.
* `Ultra.Faces.bilinear` for graded bounds.
* `box_bilinear`, `cube_bilinear` and variants for applying bilinear maps,
  as well as application of varying operators and scalar multiplication.
* `box_of_tiny`, `cube_of_tiny`, `flatten_of_tiny`: test tiny mesh only!
* `box_cap_iff`: uncapped length formulation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll

open Ultra Finset

/-! ## Merge boxes -/

namespace Ultra.Box

/-- Union of boxes; intended for boxes with disjoint axes. -/
def merge (b c : Box) : Box where
  axes := b.axes ∪ c.axes
  len i := if i ∈ b.axes then b.len i else c.len i
  pos i := by split; exact b.pos i; exact c.pos i
  le_one i := by split; exact b.le_one i; exact c.le_one i

/-- Forget all bits outside this box. -/
def crop (b : Box) {α : Sort*} (x : Cu α) [CIdx] : α :=
  vertex (bits ∩ b.axes) x

variable {α : Sort*} {b c : Box} {s t : Finset ℕ} {i : ℕ}

@[simp] theorem axes_merge : (b.merge c).axes = b.axes ∪ c.axes := rfl

theorem len_merge_left (hi : i ∈ b.axes) : (b.merge c).len i = b.len i := ite_eq_left hi

theorem len_merge_right (hd : Disjoint b.axes c.axes) (hi : i ∈ c.axes) :
    (b.merge c).len i = c.len i :=
  ite_eq_right (disjoint_right.mp hd hi)

theorem dim_merge (hd : Disjoint b.axes c.axes) : (b.merge c).dim = b.dim + c.dim :=
  card_union_of_disjoint hd

theorem mesh_merge (hd : Disjoint b.axes c.axes) : (b.merge c).mesh = max b.mesh c.mesh := by
  refine le_antisymm ((mesh_le_iff _).mpr ⟨b.mesh_nonneg.trans (le_max_left ..), ?_⟩)
    (max_le (mesh_mono subset_union_left (fun _ hi => (len_merge_left hi).ge))
      (mesh_mono subset_union_right (fun _ hi => (len_merge_right hd hi).ge)))
  intro i hi
  rcases mem_union.mp hi with hi | hi
  · rw [len_merge_left hi]; exact (b.len_le_mesh hi).trans (le_max_left ..)
  · rw [len_merge_right hd hi]; exact (c.len_le_mesh hi).trans (le_max_right ..)

theorem step_merge (hd : Disjoint b.axes c.axes) (hs : s ⊆ b.axes) (ht : t ⊆ c.axes) :
    (b.merge c).step (s ∪ t) = b.step s * c.step t := by
  rw [step_union _ (hd.mono hs ht)]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun _ hi => len_merge_left (hs hi))
    (prod_congr rfl fun _ hi => len_merge_right hd (ht hi))

theorem vertex_crop (x : Cu α) :
    vertex s (b.crop x) = vertex (s ∩ b.axes) x := rfl

theorem crop_eq (x : Cu α) : b.At (b.crop x = x) := by
  intro _ hs
  beta_reduce
  rw [crop, inter_eq_left.mpr hs, vertex_bits]

theorem crop_at {p : Cu Prop} (h : b.At p) [CIdx] : b.crop p :=
  h.vertex inter_subset_right

theorem crop_pull (x : Cu α) [CIdx] : b.crop x = (Face.full b.axes).pull x := by
  rw [Face.pull, Face.map_full]
  rfl

/-- `b` occurs as a block of axes in `c`. -/
structure Block (b c : Box) : Prop where
  axes : b.axes ⊆ c.axes
  len : ∀ i ∈ b.axes, c.len i = b.len i

theorem block_merge_left (b c : Box) : b.Block (b.merge c) :=
  ⟨subset_union_left, fun _ hi => len_merge_left hi⟩

theorem block_merge_right (hd : Disjoint b.axes c.axes) : c.Block (b.merge c) :=
  ⟨subset_union_right, fun _ hi => len_merge_right hd hi⟩

theorem Block.fits (h : b.Block c) : (Face.full b.axes).Fits c b :=
  ⟨Face.full_in Subset.rfl, h.axes, fun i hi => (h.len i hi).ge⟩

variable {E : Type*} [SeminormedAddCommGroup E]

theorem Block.N_crop (h : b.Block c) (x : Cu E) : c.N (b.crop x) = b.N x := by
  have he : c.At (b.crop x = (Face.full b.axes).pull x) := fun _ _ => crop_pull x
  exact le_antisymm
    ((c.N_congr he).le.trans (h.fits.N_le x))
    ((b.N_congr (crop_eq x)).ge.trans
      (c.N_mono b h.axes (fun i hi => (h.len i hi).le) _))

theorem Block.osc_crop (h : b.Block c) (x : Cu E) : c.osc (b.crop x) = b.osc x := by
  rw [← N_sub_vertex, ← b.N_sub_vertex, vertex_crop, empty_inter]
  exact h.N_crop (x - vertex ∅ x)

theorem Aff.crop {x : Cu E} {r : ℝ} (hx : b.Aff r x) (h : b.Block c) (hr : 0 ≤ r) :
    c.Aff r (b.crop x) := by
  obtain ⟨z,v,hv,hx⟩ := hx
  refine ⟨z, fun i => if i ∈ b.axes then v i else 0, fun i _ => ?_, ?_⟩
  · beta_reduce
    split
    · rename_i hi
      rw [h.len i hi]
      exact hv i hi
    · rw [norm_zero]
      exact mul_nonneg hr (c.pos i).le
  · intro _ _
    beta_reduce
    rw [Box.crop, hx.vertex_eq inter_subset_right, vertex_affCu, affCu, ← sum_filter,
      filter_mem_eq_inter]

end Ultra.Box

namespace Gauge.Valid

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {p : Gauge E} {b c : Box} {x : Cu E} {r : ℝ}

theorem box_crop_iff (hp : p.Valid) (h : b.Block c) :
    p.box c (b.crop x) r ↔ p.box b x r :=
  ⟨fun hx => box_congr (hp.box_grow hx h.axes (fun i hi => (h.len i hi).le)) (Box.crop_eq x),
   fun hx => box_congr (hp.box_pull hx h.fits) (fun _ _ => (Box.crop_pull x).symm)⟩

end Gauge.Valid

/-! ## Mixed differences on merged boxes -/

namespace Ultra.Box

variable {b c : Box} {s t m n : Finset ℕ}

theorem subset_merge (hs : s ⊆ b.axes) (ht : t ⊆ c.axes) :
    s ∪ t ⊆ (b.merge c).axes :=
  union_subset (hs.trans subset_union_left) (ht.trans subset_union_right)

theorem split_merge (hs : s ⊆ (b.merge c).axes) :
    ∃ u ⊆ b.axes, ∃ v ⊆ c.axes, s = u ∪ v := by
  refine ⟨s ∩ _, inter_subset_right, s ∩ _, inter_subset_right, ?_⟩
  exact (inter_eq_left.mpr hs).symm.trans (inter_union_distrib_left s b.axes c.axes)

variable {α : Type*} {F : Type*}

theorem vertex_merge (hd : Disjoint b.axes c.axes) (hs : s ⊆ b.axes) (ht : t ⊆ c.axes)
    (x : Cu (α → F)) (y : Cu α) :
    vertex (s ∪ t) (b.crop x (c.crop y)) = (vertex s x) (vertex t y) := by
  change (vertex ((s ∪ t) ∩ _) x) (vertex ((s ∪ t) ∩ _) y) = _
  rw [union_inter_distrib_right, union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left ht),
    disjoint_iff_inter_eq_empty.mp (hd.mono_left hs), union_empty, empty_union,
    inter_eq_left.mpr hs, inter_eq_left.mpr ht]

variable [AddCommGroup F]

theorem cdif_shift_merge (hd : Disjoint b.axes c.axes)
    (hs : s ⊆ b.axes) (ht : t ⊆ c.axes) (hm : m ⊆ b.axes) (hn : n ⊆ c.axes)
    (x : Cu (α → F)) (y : Cu α) :
    cdif (s ∪ t) (cshift (m ∪ n) (b.crop x (c.crop y))) =
      cdif t (cshift n ((cdif s (cshift m x)) y)) := by
  rw [union_comm s, ← cdif_cder (hd.symm.mono ht hs)]
  apply cdif_congr
  refine onCube_iff.mpr fun v hv => ?_
  change cdif s (cshift v (cshift (m ∪ n) (b.crop x (c.crop y)))) =
    (cdif s (cshift m x)) (vertex (v ∪ n) y)
  rw [cdif_apply]
  apply cdif_congr
  refine onCube_iff.mpr fun u hu => ?_
  change vertex ((u ∪ v) ∪ (m ∪ n)) (b.crop x (c.crop y)) =
    (vertex (u ∪ m) x) (vertex (v ∪ n) y)
  rw [union_union_union_comm]
  exact vertex_merge hd (union_subset (hu.trans hs) hm) (union_subset (hv.trans ht) hn) x y

theorem cdif_merge (hd : Disjoint b.axes c.axes)
    (hs : s ⊆ b.axes) (ht : t ⊆ c.axes) (x : Cu (α → F)) (y : Cu α) :
    cdif (s ∪ t) (b.crop x (c.crop y)) = cdif t ((cdif s x) y) := by
  simpa only [union_empty, cshift_empty] using
    cdif_shift_merge hd hs ht (empty_subset _) (empty_subset _) x y

end Ultra.Box

namespace Gauge.Valid

variable {F : Type*} [AddCommGroup F] [Module ℝ F]
variable {p : Gauge F} (hp : p.Valid) {b c : Box} {r : ℝ}
include hp

theorem box_shift_cdif_iff {x : Cu F} :
    p.box b x r ↔ ∀ s ⊆ b.axes, ∀ m ⊆ b.axes, p (cdif s (cshift m x)) (r * b.step s) := by
  refine ⟨fun hx _ hs _ hm => hp.box_cdif (hp.box_shift hx hm) hs, ?_⟩
  intro h
  refine hp.box_cdif_iff.mpr fun f hf => ?_
  rw [Face.cdif_pull Subset.rfl]
  exact h _ hf.axes _ hf.anchor

theorem box_merge_iff {α : Type*} {x : Cu (α → F)} {y : Cu α}
    (hd : Disjoint b.axes c.axes) :
    p.box (b.merge c) (b.crop x (c.crop y)) r ↔
      ∀ s ⊆ b.axes, ∀ m ⊆ b.axes,
        p.box c ((cdif s (cshift m x)) y) (r * b.step s) := by
  simp only [hp.box_shift_cdif_iff]
  constructor
  · intro h s hs m hm t ht n hn
    have := h _ (Box.subset_merge hs ht) _ (Box.subset_merge hm hn)
    rwa [Box.step_merge hd hs ht, ← mul_assoc,
      Box.cdif_shift_merge hd hs ht hm hn x y] at this
  · intro h u hu v hv
    obtain ⟨s,hs,t,ht,rfl⟩ := Box.split_merge hu
    obtain ⟨m,hm,n,hn,rfl⟩ := Box.split_merge hv
    rw [Box.step_merge hd hs ht, ← mul_assoc, Box.cdif_shift_merge hd hs ht hm hn x y]
    exact h s hs m hm t ht n hn

/-! ## Testing on fresh axes -/

variable {E : Type*} [SeminormedAddCommGroup E]
variable {k : ℕ} {S : Set E}

/-- When testing a cube gauge it's enough to use boxes disjoint from a
prescribed finite set of axes. -/
theorem cube_fresh_iff (s : Finset ℕ) {f : E → F} :
    p.cube k S f r ↔ 0 ≤ r ∧ ∀ c : Box, Disjoint s c.axes → c.dim ≤ k →
      ∀ y : Cu E, c.Aff 1 y → c.At (y ∈ S) → p.box c (f y) r := by
  refine ⟨fun h => ⟨h.1, fun c _ => (hp.cube_box_iff.mp h).2 c⟩, ?_⟩
  induction k using Nat.strong_induction_on generalizing S f r with
  | h k ih =>
    rintro ⟨hr,h⟩
    have base : 0 ≤ r ∧ ∀ z ∈ S, p (f z) r :=
      ⟨hr, fun z hz => of_const_box (h (Box.unit ∅) (disjoint_empty_right _)
        (Nat.zero_le k) z (Box.aff_empty rfl z) (fun _ _ => hz))⟩
    cases k with
    | zero => exact cube_zero_iff.mpr base
    | succ k =>
      refine cube_succ_iff.mpr ⟨base, ?_⟩
      rintro a l ⟨hl,h1⟩ ha
      refine ih k (Nat.lt_succ_self k) ⟨mul_nonneg hr hl.le, ?_⟩
      intro c hc hd y hy hs
      obtain ⟨i, hi⟩ := exists_notMem (s ∪ c.axes)
      obtain ⟨hi, hi'⟩ := notMem_union.mp hi
      have test := h (c.extend i l hl h1) (disjoint_insert_right.mpr ⟨hi, hc⟩)
        (by rw [Box.dim_extend hi']; exact Nat.succ_le_succ hd)
        (cjoin i y (y+a)) (hy.extend_cjoin hi' (show ‖a‖ ≤ 1*l by rwa [one_mul])
          (fun _ _ => rfl))
        ((onCube_cjoin hi' y (y+a) (· ∈ S)).mpr ⟨fun _ hj => (hs hj).1, fun _ hj => (hs hj).2⟩)
      have e₀ : c.At (f (cjoin i y (y+a)) = f y) :=
        fun _ hj => congrArg f (cjoin_zero hi' y (y+a) hj)
      have e₁ : c.At (cshift {i} (f (cjoin i y (y+a))) = f (y+a)) :=
        fun _ hj => congrArg f (cjoin_one hi' y (y+a) hj)
      exact ((hp.box_extend_faces_iff hi' e₀ e₁).mp test).2.2

/-! ## Flattening -/

variable {x : Cu (E → F)}

/-- Test a box of functions by testing a single (merged) box of values. -/
theorem flatten_iff :
    (p.cube k S).box b x r ↔
      0 ≤ r ∧ ∀ c : Box, Disjoint b.axes c.axes → c.dim ≤ k →
        ∀ y : Cu E, c.Aff 1 y → c.At (y ∈ S) →
          p.box (b.merge c) (b.crop x (c.crop y)) r := by
  constructor
  · intro hx
    refine ⟨((hp.cube k S).box b).nonneg hx, ?_⟩
    intro c hd hk y hy ht
    refine (hp.box_merge_iff hd).mpr fun s hs m hm => ?_
    have h := (hp.cube k S).box_shift_cdif_iff.mp hx s hs m hm
    exact (hp.cube_box_iff.mp h).2 c hk y hy ht
  · rintro ⟨hr,h⟩
    refine (hp.cube k S).box_shift_cdif_iff.mpr fun s hs m hm => ?_
    refine (hp.cube_fresh_iff b.axes).mpr ⟨mul_nonneg hr (b.step_nonneg _), ?_⟩
    intro c hd hk y hy ht
    exact (hp.box_merge_iff hd).mp (h c hd hk y hy ht) s hs m hm

end Gauge.Valid

namespace Gauge

variable {E F : Type*} [SeminormedAddCommGroup E] [AddCommGroup F] [Module ℝ F]
variable {p : Gauge F} {b : Box} {k : ℕ} {S : Set E} {x : Cu (E → F)} {r : ℝ}

/-- The cube and box constructions commute exactly. -/
theorem box_cube_flip :
    (p.cube k S).box b x r ↔ (p.box b).cube k S (fun z => x z) r := by
  let g : E → Cu F := fun z => x z
  let L (f : Face) : Cu F →+ F :=
    { toFun := fun w => b.coeff f.axes (f.pull w)
      map_zero' := by
        change b.coeff _ 0 = _
        rw [Box.coeff, cdif_zero, smul_zero]
      map_add' := by
        intro v w
        change b.coeff _ (f.pull v + f.pull w) = _
        rw [Box.coeff, cdif_add, smul_add]
        rfl }
  have h (f : Face) :
      p.cube k S (b.coeff f.axes (f.pull x)) r ↔
        (p.pull (L f)).cube k S g r := by
    have e : b.coeff f.axes (f.pull x) = fun z => L f (g z) := by
      funext z
      rw [Box.coeff, Pi.smul_apply, cdif_apply]
      rfl
    rw [e, cube_pull_iff (L f)]
  constructor
  · intro hx
    refine ⟨(box_vertex hx (empty_subset _)).1, ?_⟩
    intro c hd y hy hs f hf
    exact ((h f).mp (hx f hf)).2 c hd y hy hs
  · intro hx f hf
    refine (h f).mpr ⟨hx.1, ?_⟩
    intro c hd y hy hs
    exact hx.2 c hd y hy hs f hf

end Gauge

namespace Ultra

variable {E F : Hy (Type*)} {p : Family (Gauge F)} {b c : Hy Box}
variable {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} {r : Hy ℝ}
variable [∀ [UIdx], AddCommGroup F] [∀ [UIdx], Module ℝ F]

theorem GBound.box_crop {x : Family (Cu F)} (hx : GBound R (p.box b) x r)
    (hp : EvValid p) (h : Ev (b.Block c)) :
    GBound R (p.box c) (b.crop x) r :=
  hx.map (filter_all _i => fun _ => ((¡hp).box_crop_iff ¡h).mpr)

theorem EvValid.box_crop_iff (hp : EvValid p) {x : Family (Cu F)} (h : Ev (b.Block c)) :
    GBound R (p.box c) (b.crop x) r ↔ GBound R (p.box b) x r :=
  ⟨fun hx => hx.map (filter_all _i => fun _ => ((¡hp).box_crop_iff ¡h).mp),
   fun hx => hx.box_crop hp h⟩

variable [∀ [UIdx], SeminormedAddCommGroup E]
variable {k : Hy ℕ} {S : Family (Set E)} {x : Family (Cu (E → F))}

theorem gbound_box_cube_flip :
    GBound R ((p.cube k S).box b) x r ↔ GBound R ((p.box b).cube k S) (fun z => x z) r := by
  simp only [GBound, Gauge.box_cube_flip]

theorem GBound.flatten (hx : GBound R ((p.cube k S).box b) x r) (hp : EvValid p)
    (hd : Ev (Disjoint b.axes c.axes)) (hk : Ev (c.dim ≤ k))
    {y : Family (Cu E)} (hy : Ev (c.Aff 1 y)) (hs : Ev (c.At (y ∈ S))) :
    GBound R (p.box (b.merge c)) (b.crop x (c.crop y)) r :=
  hx.map (filter_all _i => fun _ h => ((¡hp).flatten_iff.mp h).2 c ¡hd ¡hk y ¡hy ¡hs)

variable {y : Family (Cu E)} {f : Hy Face}

omit [∀ [UIdx], SeminormedAddCommGroup E] in
theorem GBound.merge_face_cdif [GRel R B]
    (h : GBound R (p.box (b.merge c)) (b.crop x (c.crop y)) r)
    (hp : EvValid p) (hd : Ev (Disjoint b.axes c.axes)) (hf : Ev (f.In b.axes)) :
    GBound R (p.box c) ((Ultra.cdif f.axes (f.pull x)) y) (r * b.step f.axes) := by
  obtain ⟨_,h,h'⟩ := h
  refine ⟨_, ?_, GRel.mul_left h' .rfl⟩
  filter_upwards [h,hp,hd,hf] with _ h hp hd hf
  simp only [Face.cdif_pull Subset.rfl]
  exact (hp.box_merge_iff hd).mp h _ hf.axes _ hf.anchor

theorem EvValid.cube_fresh_iff [GRel R B] (hp : EvValid p) {g : Family (E → F)}
    (s : Hy (Finset ℕ)) :
    GBound R (p.cube k S) g r ↔
      ∀ c : Hy Box, Ev (Disjoint s c.axes) → Ev (c.dim ≤ k) →
        ∀ y : Family (Cu E), Ev (c.Aff 1 y) → Ev (c.At (y ∈ S)) →
          GBound R (p.box c) (g y) r := by
  refine ⟨fun hx _ _ hm _ => hx.cube_box hp hm, fun h => ?_⟩
  obtain ⟨t, ht, ht', ha⟩ := gbound_uniform (R := R)
    (fun z : Box × Cu E => Disjoint s z.1.axes ∧ z.1.dim ≤ k ∧
      z.1.Aff 1 z.2 ∧ z.1.At (z.2 ∈ S))
    (fun z => p.box z.1) (fun z => g z.2) (fun _ => r)
    (filter_all _i => fun _ _ => (¡hp).box _)
    (fun z hz => h z.1 (hz.mono fun h => h.1) (hz.mono fun h => h.2.1) z.2
      (hz.mono fun h => h.2.2.1) (hz.mono fun h => h.2.2.2))
  exact ⟨_, filter_all _i => ((¡hp).cube_fresh_iff s).mpr
    ⟨mul_nonneg (¡ht').le (abs_nonneg _), fun c hd hm y hy hs => (¡ha) (c,y) ⟨hd,hm,hy,hs⟩⟩,
    GRel.scale ht r⟩

theorem EvValid.flatten_iff [GRel R B] (hp : EvValid p) :
    GBound R ((p.cube k S).box b) x r ↔
      ∀ c : Hy Box, Ev (Disjoint b.axes c.axes) → Ev (c.dim ≤ k) →
        ∀ y : Family (Cu E), Ev (c.Aff 1 y) → Ev (c.At (y ∈ S)) →
          GBound R (p.box (b.merge c)) (b.crop x (c.crop y)) r := by
  refine ⟨fun hx _ hd hk _ => hx.flatten hp hd hk, fun h => ?_⟩
  refine (hp.cube k S).box_cdif_iff.mpr fun f hf =>
    (hp.cube_fresh_iff b.axes).mpr fun c hd hk y hy hs =>
      (h c hd hk y hy hs).merge_face_cdif hp hd hf

end Ultra

/-! ## Interpolating cube bounds -/

namespace Gauge.Valid

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup F] [Module ℝ F] {p : Gauge F}
variable {m n k : ℕ} {S T : Set E} {f : E → F} {A B θ : ℝ}

theorem cube_interpolate_on (hp : p.Valid)
    (ha : p.cube m S f A) (hb : p.cube (m+n) S f B)
    (hS : Convex ℝ S) (hT : Convex ℝ T)
    (hTS : ∀ x ∈ T, Metric.closedBall x (n * (1/(n+1))) ⊆ S)
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hk : k ≤ (n : ℝ)*θ) :
    p.cube (m+k) T f ((interpC n + 1) * (A^(1-θ) * B^θ)) := by
  obtain ⟨g,e,a⟩ := hp.exists_cube_space ha
  have b := ((hp.cube_space_iff e).mp hb).2
  have sub : T ⊆ S := fun x hx => hTS x hx (Metric.mem_closedBall_self (by positivity))
  exact (hp.cube_space_iff (e.mono sub)).mpr
    ⟨mul_nonneg (add_nonneg (interpC_pos n).le zero_le_one)
      (mul_nonneg (Real.rpow_nonneg ha.1 _) (Real.rpow_nonneg hb.1 _)),
      a.interpolate_rpow b zero_le_one ha.1 hb.1 hS hT hTS hθ hk⟩

theorem cube_interpolate (hp : p.Valid)
    (ha : p.cube m Set.univ f A) (hb : p.cube (m+n) Set.univ f B)
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hk : k ≤ (n : ℝ)*θ) :
    p.cube (m+k) Set.univ f ((interpC n + 1) * (A^(1-θ) * B^θ)) :=
  hp.cube_interpolate_on ha hb convex_univ convex_univ (fun _ _ => Set.subset_univ _) hθ hk

end Gauge.Valid

namespace Ultra

variable {b : Budget} {m n k : Hy ℕ}

theorem Budget.PowClosed.interp (hn : b.PowClosed n) : interpC n ≲[b] 1 := by
  have h := hn.cast.add .rfl
  rw [show (fun [UIdx] => interpC n) =
    (fun [UIdx] => (n+1) * (2*((n+1) * (n+1 : ℝ)))^n) by
      funext; rw [interpC, pow_two]]
  exact h.mul_left (hn ((Budget.Bound.const 2).mul_left (h.mul_left h)))

variable {E F : Hy (Type*)}
variable [∀ [UIdx], SeminormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
variable [∀ [UIdx], AddCommGroup F] [∀ [UIdx], Module ℝ F]
variable {p : Family (Gauge F)} {S T : Family (Set E)} {f : Family (E → F)}
variable {A B θ : Hy ℝ} {R : Hy ℝ → Hy ℝ → Prop} [hr : GRel R b]

include hr

theorem EvValid.cube_interpolate_on (hp : EvValid p) (hn : b.PowClosed n)
    (ha : GBound R (p.cube m S) f A) (hb : GBound R (p.cube (m+n) S) f B)
    (hS : Ev (Convex ℝ S)) (hT : Ev (Convex ℝ T))
    (hTS : Ev (∀ x ∈ T, Metric.closedBall x (n * (1/(n+1))) ⊆ S))
    (hθ : Ev (θ ∈ Set.Icc (0:ℝ) 1)) (hk : Ev (k ≤ (n : ℝ)*θ)) :
    GBound R (p.cube (m+k) T) f (|A|^(1-θ) * |B|^θ) := by
  obtain ⟨c, hc, hc0, ha⟩ := (hp.cube m S).out ha
  obtain ⟨d, hd, hd0, hb⟩ := (hp.cube (m+n) S).out hb
  have h : R ((interpC n+1) * (c+d)) 1 :=
    GRel.pre ((hn.interp.add .rfl).mul_left .rfl) (GRel.add hc hd)
  refine ⟨_, ?_, GRel.scale h _⟩
  filter_upwards [hp, ha, hb, hc0, hd0, hS, hT, hTS, hθ, hk] with
    _ hp ha hb hc hd hS hT hTS hθ hk
  have h' := hp.cube_interpolate_on
    ((hp.cube m S).mono ha (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hd.le) (abs_nonneg _)))
    ((hp.cube (m+n) S).mono hb (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hc.le) (abs_nonneg _)))
    hS hT hTS hθ hk
  rw [mul_assoc, abs_of_nonneg (by positivity)]
  rwa [Real.mul_rpow (add_pos hc hd).le (abs_nonneg _),
    Real.mul_rpow (add_pos hc hd).le (abs_nonneg _), mul_mul_mul_comm,
    ← Real.rpow_add (add_pos hc hd), sub_add_cancel, Real.rpow_one] at h'

theorem EvValid.cube_interpolate (hp : EvValid p) (hn : b.PowClosed n)
    (ha : GBound R (p.cube m Set.univ) f A) (hb : GBound R (p.cube (m+n) Set.univ) f B)
    (hθ : Ev (θ ∈ Set.Icc (0:ℝ) 1)) (hk : Ev (k ≤ (n : ℝ)*θ)) :
    GBound R (p.cube (m+k) Set.univ) f (|A|^(1-θ) * |B|^θ) :=
  hp.cube_interpolate_on hn ha hb (.of_forall (by intro _; exact convex_univ))
    (.of_forall (by intro _; exact convex_univ))
    (.of_forall (fun _ _ => Set.subset_univ _)) hθ hk

end Ultra

/-! ## Graded product rule -/

namespace Ultra

variable {E F G : Hy (Type*)}
variable [∀ [UIdx], AddCommGroup E] [∀ [UIdx], AddCommGroup F] [∀ [UIdx], AddCommGroup G]
variable {k : ℕ} {s : Hy (Finset ℕ)}
variable {P : LevelFamily E} {Q : LevelFamily F} {T : LevelFamily G}
variable {x : Family (Cu E)} {y : Family (Cu F)} {L : Family (E → F → G)}

/-- Applying a bilinear map with bounds compatible with the grading. -/
theorem Faces.bilinear (hx : Faces P s x) (hy : Faces Q s y)
    (hp : FaceLevels k s P) (hq : FaceLevels k s Q) (ht : FaceLevels k s T)
    (hs : Std k s.card) (hL : Ev (Biadditive L))
    (h : ∀ u v : Hy (Finset ℕ), Ev (u ⊆ s) → Ev (v ⊆ s) → Ev (Disjoint u v) →
      ∀ (a : Family E) (b : Family F), P u a → Q v b → T (u ∪ v) (L a b)) :
    Faces T s (L x y) := by
  intro f hf
  have hd := hs.subset_card hf.axes
  have h1 : T f.axes (∑ t ∈ f.axes.powerset, L (cdif t (f.pull x))
      (cdif (f.axes \ t) (cshift t (f.pull y)))) := by
    apply (ht.disk hf.axes).sum hd.powerset_card
    intro t ht'
    have hsub := ht'.mono mem_powerset.mp
    have hc : Ev (f.axes \ t ⊆ f.axes) := by
      apply Ev.of_forall; intro _; exact sdiff_subset
    exact ht.congr
      (h _ _ (hsub.subset_fin hf.axes) (hc.subset_fin hf.axes)
        (.of_forall (by intro _; exact disjoint_sdiff)) _ _
        ((hx.restrict hp hf).coeff (hp.subset hf.axes) hsub)
        ((hy.restrict hq hf).shift_coeff (hq.subset hf.axes) hsub hc))
      (hsub.mono fun h => union_sdiff_of_subset h) (.of_forall rfl)
  exact ht.eq h1 (hL.mono fun hL => (cdif_bilinear hL _ (f.pull x) (f.pull y)).symm)

end Ultra

/-! ## Bilinear estimates -/

namespace Gauge.Valid

variable {E F G : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
variable [Module ℝ G] {b : Box} {r : Gauge G} {L : E → F → G}
variable {x : Cu E} {y : Cu F} {a c d : ℝ}

/-- Termwise product rule estimate, for more general bilinear estimates
(e.g. tame bounds). It suffices to pair differences at disjoint sets of axes. -/
theorem box_bilinear_of (hr : r.Valid) (hL : Biadditive L) (hd : 0 ≤ d)
    (h : ∀ s ⊆ b.axes, ∀ t ⊆ b.axes, Disjoint s t →
      ∀ m ⊆ b.axes, ∀ n ⊆ b.axes,
        r (L (cdif s (cshift m x)) (cdif t (cshift n y))) (d * (b.step s * b.step t))) :
    r.box b (L x y) (2^b.dim * d) := by
  refine hr.box_shift_cdif_iff.mpr fun u hu m hm => ?_
  change r (cdif u (L (cshift m x) (cshift m y))) _
  rw [cdif_bilinear hL]
  refine hr.mono (hr.sum (b := fun _ => d * b.step u) ?_) ?_
  · intro s hs
    have hs' := (mem_powerset.mp hs)
    rw [← b.step_mul_sdiff hs']
    simp only [cshift_cshift]
    exact h s (hs'.trans hu) _ (sdiff_subset.trans hu) disjoint_sdiff m hm _
      (union_subset (hs'.trans hu) hm)
  · rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
    gcongr
    · exact b.step_nonneg _
    · norm_num
    · exact card_le_card hu

variable [Module ℝ E] [Module ℝ F] {p : Gauge E} {q : Gauge F}

theorem box_bilinear (hp : p.Valid) (hq : q.Valid) (hr : r.Valid)
    (hx : p.box b x a) (hy : q.box b y c)
    (hL : Biadditive L) (h : (p.op (q.op r)) L d) :
    r.box b (L x y) (2^b.dim * (d * a * c)) := by
  apply hr.box_bilinear_of hL
    (mul_nonneg (mul_nonneg h.1 ((hp.box b).nonneg hx)) ((hq.box b).nonneg hy))
  intro s hs t ht _ m hm n hn
  rw [mul_mul_mul_comm, mul_assoc d]
  exact (h.2 (hp.box_shift_cdif_iff.mp hx s hs m hm)).2
    (hq.box_shift_cdif_iff.mp hy t ht n hn)

variable {X : Type*} [SeminormedAddCommGroup X]
variable {k : ℕ} {S : Set X} {f : X → E} {g : X → F}

theorem cube_bilinear (hp : p.Valid) (hq : q.Valid) (hr : r.Valid)
    (hf : p.cube k S f a) (hg : q.cube k S g c)
    (hL : Biadditive L) (h : (p.op (q.op r)) L d) :
    r.cube k S (fun z => L (f z) (g z)) (2^k * (d * a * c)) := by
  have hd := mul_nonneg (mul_nonneg h.1 hf.1) hg.1
  refine hr.cube_box_iff.mpr ⟨mul_nonneg (by positivity) hd, ?_⟩
  intro b hb z hz hS
  exact (hr.box b).mono (hp.box_bilinear hq hr
    ((hp.cube_box_iff.mp hf).2 b hb z hz hS)
    ((hq.cube_box_iff.mp hg).2 b hb z hz hS) hL h)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hb) hd)

end Gauge.Valid

namespace Ultra.EvValid

variable {E F G : Hy (Type*)}
variable [∀ [UIdx], AddCommGroup E] [∀ [UIdx], AddCommGroup F] [∀ [UIdx], AddCommGroup G]
variable [∀ [UIdx], Module ℝ G] {r : Family (Gauge G)}
variable {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [hR : GRel R B]
variable {b : Hy Box} {L : Family (E → F → G)}
variable {x : Family (Cu E)} {y : Family (Cu F)} {a c d : Hy ℝ}
include hR

theorem box_bilinear_of (hr : EvValid r) (hd : B.PowClosed b.dim)
    (hL : Ev (Biadditive L))
    (h : ∀ s t : Hy (Finset ℕ), Ev (s ⊆ b.axes) → Ev (t ⊆ b.axes) → Ev (Disjoint s t) →
      ∀ m n : Hy (Finset ℕ), Ev (m ⊆ b.axes) → Ev (n ⊆ b.axes) →
        GBound R r (L (cdif s (cshift m x)) (cdif t (cshift n y))) (d * (b.step s * b.step t))) :
    GBound R (r.box b) (L x y) d := by
  obtain ⟨c,hc,hc0,h⟩ := hr.uniform
    (fun z : Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ =>
      z.1 ⊆ b.axes ∧ z.2.1 ⊆ b.axes ∧ Disjoint z.1 z.2.1 ∧
        z.2.2.1 ⊆ b.axes ∧ z.2.2.2 ⊆ b.axes)
    (fun z => L (cdif z.1 (cshift z.2.2.1 x)) (cdif z.2.1 (cshift z.2.2.2 y)))
    (fun z => d * (b.step z.1 * b.step z.2.1))
    (fun z hz => h _ _ (hz.mono fun h => h.1) (hz.mono fun h => h.2.1)
      (hz.mono fun h => h.2.2.1) _ _ (hz.mono fun h => h.2.2.2.1) (hz.mono fun h => h.2.2.2.2))
  refine ⟨_, ?_, GRel.pre (hd.two_pow.mul_left .rfl) (GRel.scale hc _)⟩
  filter_upwards [hr, hL, hc0, h] with _ hr hL hc h
  apply hr.box_bilinear_of hL (mul_nonneg hc.le (abs_nonneg _))
  intro s hs t ht hst m hm n hn
  rw [mul_assoc, ← abs_of_nonneg (mul_nonneg (b.step_nonneg s) (b.step_nonneg t)), ← abs_mul]
  exact h (s,t,m,n) ⟨hs,ht,hst,hm,hn⟩

variable [∀ [UIdx], Module ℝ E] [∀ [UIdx], Module ℝ F]
variable {p : Family (Gauge E)} {q : Family (Gauge F)}
variable (hp : EvValid p) (hq : EvValid q) (hr : EvValid r)
include hp hq hr

theorem box_bilinear (hd : B.PowClosed b.dim)
    (hL : Ev (Biadditive L)) (h : GBound R (p.op (q.op r)) L d)
    (hx : x ≲g[B, p.box b] a) (hy : y ≲g[B, q.box b] c) :
    GBound R (r.box b) (L x y) (d * a * c) := by
  obtain ⟨_,h,h'⟩ := h
  obtain ⟨_,hx,ha⟩ := hx
  obtain ⟨_,hy,hc⟩ := hy
  exact ⟨_, filter_all _i => (¡hp).box_bilinear ¡hq ¡hr ¡hx ¡hy ¡hL ¡h,
    GRel.pre (hd.two_pow.mul_left .rfl) (GRel.mul_left (GRel.mul_left h' ha) hc)⟩

theorem box_bilinear_left (hd : B.PowClosed b.dim)
    (hL : Ev (Biadditive L)) (h : L ≲g[B, p.op (q.op r)] d)
    (hx : GBound R (p.box b) x a) (hy : y ≲g[B, q.box b] c) :
    GBound R (r.box b) (L x y) (d * a * c) := by
  obtain ⟨_,h,h'⟩ := h
  obtain ⟨_,hx,ha⟩ := hx
  obtain ⟨_,hy,hc⟩ := hy
  exact ⟨_, filter_all _i => (¡hp).box_bilinear ¡hq ¡hr ¡hx ¡hy ¡hL ¡h,
    GRel.pre (hd.two_pow.mul_left .rfl) (GRel.mul_left (GRel.mul_right h' ha) hc)⟩

theorem box_bilinear_right (hd : B.PowClosed b.dim)
    (hL : Ev (Biadditive L)) (h : L ≲g[B, p.op (q.op r)] d)
    (hx : x ≲g[B, p.box b] a) (hy : GBound R (q.box b) y c) :
    GBound R (r.box b) (L x y) (d * a * c) := by
  obtain ⟨_,h,h'⟩ := h
  obtain ⟨_,hx,ha⟩ := hx
  obtain ⟨_,hy,hc⟩ := hy
  exact ⟨_, filter_all _i => (¡hp).box_bilinear ¡hq ¡hr ¡hx ¡hy ¡hL ¡h,
    GRel.pre (hd.two_pow.mul_left .rfl) (GRel.mul_right (h'.mul ha) hc)⟩

variable {X : Hy (Type*)} [∀ [UIdx], SeminormedAddCommGroup X]
variable {k : Hy ℕ} {S : Family (Set X)} {f : Family (X → E)} {g : Family (X → F)}

theorem cube_bilinear (hd : B.PowClosed k)
    (hL : Ev (Biadditive L)) (h : GBound R (p.op (q.op r)) L d)
    (hf : f ≲g[B, p.cube k S] a) (hg : g ≲g[B, q.cube k S] c) :
    GBound R (r.cube k S) (fun z => L (f z) (g z)) (d * a * c) := by
  obtain ⟨_,h,h'⟩ := h
  obtain ⟨_,hf,ha⟩ := hf
  obtain ⟨_,hg,hc⟩ := hg
  exact ⟨_, filter_all _i => (¡hp).cube_bilinear ¡hq ¡hr ¡hf ¡hg ¡hL ¡h,
    GRel.pre (hd.two_pow.mul_left .rfl) (GRel.mul_left (GRel.mul_left h' ha) hc)⟩

theorem cube_bilinear_left (hd : B.PowClosed k)
    (hL : Ev (Biadditive L)) (h : L ≲g[B, p.op (q.op r)] d)
    (hf : GBound R (p.cube k S) f a) (hg : g ≲g[B, q.cube k S] c) :
    GBound R (r.cube k S) (fun z => L (f z) (g z)) (d * a * c) := by
  obtain ⟨_,h,h'⟩ := h
  obtain ⟨_,hf,ha⟩ := hf
  obtain ⟨_,hg,hc⟩ := hg
  exact ⟨_, filter_all _i => (¡hp).cube_bilinear ¡hq ¡hr ¡hf ¡hg ¡hL ¡h,
    GRel.pre (hd.two_pow.mul_left .rfl) (GRel.mul_left (GRel.mul_right h' ha) hc)⟩

theorem cube_bilinear_right (hd : B.PowClosed k)
    (hL : Ev (Biadditive L)) (h : L ≲g[B, p.op (q.op r)] d)
    (hf : f ≲g[B, p.cube k S] a) (hg : GBound R (q.cube k S) g c) :
    GBound R (r.cube k S) (fun z => L (f z) (g z)) (d * a * c) := by
  obtain ⟨_,h,h'⟩ := h
  obtain ⟨_,hf,ha⟩ := hf
  obtain ⟨_,hg,hc⟩ := hg
  exact ⟨_, filter_all _i => (¡hp).cube_bilinear ¡hq ¡hr ¡hf ¡hg ¡hL ¡h,
    GRel.pre (hd.two_pow.mul_left .rfl) (GRel.mul_right (h'.mul ha) hc)⟩

omit hp hq

theorem box_bilinear_coeff (hd : B.PowClosed b.dim)
    (hL : Ev (Biadditive L))
    (hhom : Ev (∀ (a c : ℝ) u v, L (a • u) (c • v) = (a*c) • L u v))
    (h : ∀ s t : Hy (Finset ℕ), Ev (s ⊆ b.axes) → Ev (t ⊆ b.axes) → Ev (Disjoint s t) →
      ∀ m n : Hy (Finset ℕ), Ev (m ⊆ b.axes) → Ev (n ⊆ b.axes) →
        GBound R r (L (b.coeff s (cshift m x)) (b.coeff t (cshift n y))) d) :
    GBound R (r.box b) (L x y) d := by
  refine hr.box_bilinear_of hd hL fun s t hs ht hst m n hm hn => ?_
  rw [show (fun [UIdx] => d * (b.step s * b.step t)) =
    (fun [UIdx] => (b.step s * b.step t) * d) from funext fun _ => mul_comm _ _]
  refine (hr.smul .rfl (h s t hs ht hst m n hm hn)).congr ?_
  filter_upwards [hhom] with _ hhom
  rw [← hhom, Box.step_smul_coeff, Box.step_smul_coeff]

end Ultra.EvValid

/-! ## Reduction to faces of tiny mesh -/

namespace Ultra

theorem Box.mesh_achieved {b : Box} (hb : b.axes.Nonempty) :
    ∃ i ∈ b.axes, b.len i = b.mesh := by
  obtain ⟨i,hi,h⟩ := b.axes.exists_max_image b.len hb
  exact ⟨i,hi,(b.len_le_mesh hi).antisymm (b.mesh_le_iff.mpr ⟨(b.pos i).le,h⟩)⟩

variable {k : ℕ} {B : Budget} {b : Hy Box}

theorem mesh_dichotomy :
    b.mesh ≺[B] 1 ∨ ∃ i : Hy ℕ, Ev (i ∈ b.axes) ∧ 1 ≲[B] b.len i := by
  by_cases hb : 1 ≲[B] b.mesh
  · right
    have h : Ev (∃ i ∈ b.axes, b.len i = b.mesh) := by
      filter_upwards [hb.nz (.of_forall one_ne_zero)] with _ h
      exact Box.mesh_achieved (nonempty_iff_ne_empty.mpr (mt Box.mesh_empty h))
    obtain ⟨i, hi⟩ := ev_exists'.mp h
    exact ⟨i, hi.mono fun h => h.1, hb.trans (.of_abs_le (hi.mono fun h => by rw [h.2]))⟩
  · exact .inl hb

namespace EvValid

variable {R : Hy ℝ → Hy ℝ → Prop} [hR : GRel R B]
variable {E : Hy (Type*)} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
variable {p : Family (Gauge E)} {x : Family (Cu E)} {r : Hy ℝ}
variable (hp : EvValid p)
include hR hp

/-- In testing all faces, it's enough to test ones of tiny mesh. -/
theorem box_of_tiny_cdif (hB : Local k B.ok) (hd : Std k b.dim)
    (h : ∀ f : Hy Face, Ev (f.In b.axes) → (f.box b).mesh ≺[B] 1 →
      GBound R p (cdif f.axes (f.pull x)) (r * b.step f.axes)) :
    GBound R (p.box b) x r := by
  have hl := hp.boxFaceLevels (R := R) hB b r
  refine hp.box_faces_iff.mpr (Faces.induct hl.loc hd ?_)
  intro f hf hx
  rcases mesh_dichotomy (B := B) (b := f.box b) with hm | ⟨i,hi,hwide⟩
  · exact h f hf hm
  have he : Ev (f.axes.erase i ⊂ f.axes) := hi.mono erase_ssubset
  have hk : GBound R p (cdif f.axes (f.pull x)) (r * b.step (f.axes.erase i)) :=
    hx.lower (hl.trunc _) hd f hf _ (he.mono fun h => h.1) (he.mono card_lt_card)
  apply hk.trans
  have hw := hwide.mul (Budget.Bound.refl (b.step (f.axes.erase i)))
  simp only [one_mul] at hw
  refine (Budget.Bound.refl _).mul (hw.trans (.of_abs_le ?_))
  filter_upwards [hi] with _ hi
  change i ∈ f.axes at hi
  change |b.len i * _| ≤ _
  rw [← Box.step_insert _ (notMem_erase _ _), insert_erase hi]

theorem box_of_tiny (hB : Local k B.ok) (hd : Std k b.dim)
    (h : ∀ f : Hy Face, Ev (f.In b.axes) → (f.box b).mesh ≺[B] 1 →
      GBound R (p.box (f.box b)) (f.pull x) r) :
    GBound R (p.box b) x r :=
  hp.box_of_tiny_cdif hB hd fun f hf hm => (h f hf hm).cdif hp .subset_fin_rfl

/-- The box bound with lengths capped at one amounts to bounds on
all faces using the uncapped lengths. -/
theorem box_cap_iff (hB : Local k B.ok) (hd : Std k b.dim) {L : Hy (ℕ → ℝ)}
    (hL : Ev (∀ i ∈ b.axes, b.len i = min 1 (L i))) :
    GBound R (p.box b) x r ↔ Faces (fun t z => GBound R p z (r * ∏ i ∈ t, L i)) b.axes x := by
  constructor
  · intro hx f hf
    apply (hx.face_cdif hp hf).trans
    apply Budget.Bound.mul .rfl
    apply Budget.Bound.of_le (.of_forall (b.step_nonneg _))
    filter_upwards [hf.axes, hL] with _ hs hL
    exact prod_le_prod₀ (fun _ _ => (b.pos _).le) fun i hi => (hL i (hs hi)).le.trans
      (min_le_right ..)
  · refine fun hx => hp.box_of_tiny_cdif hB hd fun f hf hm => (hx f hf).trans ?_
    apply Budget.Bound.of_abs_le
    filter_upwards [hf.axes, hL, hm.strict.lt] with _ hs hL hm
    rw [abs_one, abs_of_nonneg (f.box b).mesh_nonneg] at hm
    have e : b.step f.axes = ∏ i ∈ f.axes, L i := by
      apply prod_congr rfl
      intro i hi
      have hlt : b.len i < 1 := lt_of_le_of_lt ((f.box b).len_le_mesh hi) hm
      rcases le_total 1 (L i) with h | h
      · exact (hlt.ne ((hL i (hs hi)).trans (min_eq_left h))).elim
      · exact (hL i (hs hi)).trans (min_eq_right h)
    rw [e]

variable {X : Hy (Type*)} [∀ [UIdx], SeminormedAddCommGroup X]
variable {m : Hy ℕ} {S : Family (Set X)} {g : Family (X → E)}

theorem cube_of_tiny_cdif_fresh (hB : Local k B.ok) (hm : Std k m)
    (s : Hy (Finset ℕ))
    (h : ∀ c : Hy Box, Ev (Disjoint s c.axes) → Ev (c.dim ≤ m) → c.mesh ≺[B] 1 →
      ∀ y : Family (Cu X), Ev (c.Aff 1 y) → Ev (c.At (y ∈ S)) →
        GBound R p (cdif c.axes (g y)) (r * c.step c.axes)) :
    GBound R (p.cube m S) g r := by
  refine (hp.cube_fresh_iff s).mpr fun c hd hc y hy hs =>
    hp.box_of_tiny_cdif hB (hm.of_le hc) fun f hf ht =>
      h (f.box c) ?_ ?_ ht (f.pull y) ?_ ?_
  · filter_upwards [hd, hf] with _ hd hf using hd.mono_right hf.axes
  · filter_upwards [hc, hf] with _ hc hf using (card_le_card hf.axes).trans hc
  · filter_upwards [hy, hf] with _ hy hf using hy.face_box hf
  · filter_upwards [hs, hf] with _ hs hf using fun _ _ => hf.pull hs

theorem cube_of_tiny_cdif (hB : Local k B.ok) (hm : Std k m)
    (h : ∀ c : Hy Box, Ev (c.dim ≤ m) → c.mesh ≺[B] 1 →
      ∀ y : Family (Cu X), Ev (c.Aff 1 y) → Ev (c.At (y ∈ S)) →
        GBound R p (cdif c.axes (g y)) (r * c.step c.axes)) :
    GBound R (p.cube m S) g r :=
  hp.cube_of_tiny_cdif_fresh hB hm ∅ fun c _ => h c

theorem cube_of_tiny (hB : Local k B.ok) (hm : Std k m)
    (h : ∀ c : Hy Box, Ev (c.dim ≤ m) → c.mesh ≺[B] 1 →
      ∀ y : Family (Cu X), Ev (c.Aff 1 y) → Ev (c.At (y ∈ S)) →
        GBound R (p.box c) (g y) r) :
    GBound R (p.cube m S) g r :=
  hp.cube_of_tiny_cdif hB hm fun c hc ht y hy hs =>
    (h c hc ht y hy hs).cdif hp .subset_fin_rfl

/-- Tiny test boxes suffice in flattening; no restriction on original box. -/
theorem flatten_of_tiny (hB : Local k B.ok) (hm : Std k m)
    {z : Family (Cu (X → E))}
    (h : ∀ c : Hy Box, Ev (Disjoint b.axes c.axes) → Ev (c.dim ≤ m) → c.mesh ≺[B] 1 →
      ∀ y : Family (Cu X), Ev (c.Aff 1 y) → Ev (c.At (y ∈ S)) →
        GBound R (p.box (b.merge c)) (b.crop z (c.crop y)) r) :
    GBound R ((p.cube m S).box b) z r :=
  (hp.cube m S).box_cdif_iff.mpr fun _ hf =>
    hp.cube_of_tiny_cdif_fresh hB hm b.axes fun c hd hc ht y hy hs =>
      ((h c hd hc ht y hy hs).merge_face_cdif hp hd hf).cdif hp .subset_fin_rfl

end EvValid
end Ultra

/-! ## Operators -/

namespace Gauge.Valid

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {p : Gauge E} {q : Gauge F} (hp : p.Valid)
variable {b : Box} {c d : ℝ} {x : Cu E}

include hp

theorem box_apply (hq : q.Valid) {f : Cu (E → F)}
    (hf : (p.op q).box b f c) (hx : p.box b x d)
    (ha : b.At (∀ u v, f (u+v) = f u + f v)) :
    q.box b (f x) (2^b.dim * (c * d)) := by
  let L : (E →+ F) →ₗ[ℝ] (E → F) :=
    { toFun := fun l => l
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g : Cu (E →+ F) := AddMonoidHom.mk' (b.crop f) (b.crop_at ha)
  have he : b.At (L g = f) := Box.crop_eq f
  have hg : ((p.op q).pull L).box b g c :=
    (box_pull_iff L).mpr (box_congr hf (fun _ h => (he h).symm))
  have hq' : ((p.op q).pull L).Valid := (hp.op hq).pull (map_add L) (map_smul L)
  have hL : Biadditive (fun (g : E →+ F) (a : E) => L g a) :=
    ⟨fun _ _ _ => rfl, fun g => map_add g⟩
  have hop : (((p.op q).pull L).op (p.op q)) L 1 :=
    ⟨zero_le_one, fun _ _ h => by rw [one_mul]; exact h⟩
  have hb := hq'.box_bilinear hp hq hg hx hL hop
  rw [one_mul] at hb
  exact box_congr hb (fun _ h => congrFun (he h) _)

variable {X : Type*} [SeminormedAddCommGroup X]
variable {k : ℕ} {S : Set X} {y : X → E}

theorem cube_apply_op (hq : q.Valid) {f : X → E → F}
    (hf : (p.op q).cube k S f c) (hy : p.cube k S y d)
    (ha : ∀ z ∈ S, ∀ u v, f z (u+v) = f z u + f z v) :
    q.cube k S (fun z => f z (y z)) (2^k * (c * d)) := by
  have hd := mul_nonneg hf.1 hy.1
  refine hq.cube_box_iff.mpr ⟨mul_nonneg (by positivity) hd, ?_⟩
  intro b hb x hx hs
  exact (hq.box b).mono (hp.box_apply hq
    (((hp.op hq).cube_box_iff.mp hf).2 b hb x hx hs)
    ((hp.cube_box_iff.mp hy).2 b hb x hx hs)
    (fun _ h => ha _ (hs h)))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hb) hd)

theorem op_smul_one :
    (ofNorm.op (p.op p)) (fun (a : ℝ) x => a • x) 1 := by
  refine ⟨zero_le_one, ?_⟩
  intro a r ha
  change |a| ≤ r at ha
  rw [one_mul]
  exact ⟨(abs_nonneg _).trans ha, fun _ _ hx => hp.mono (hp.smul a hx)
    (mul_le_mul_of_nonneg_right ha (hp.nonneg hx))⟩

theorem box_smul {a : Cu ℝ} (ha : ofNorm.box b a c) (hx : p.box b x d) :
    p.box b (a • x) (2^b.dim * (c * d)) := by
  simpa only [one_mul] using
    ofNorm_valid.box_bilinear hp hp ha hx biadditive_smul hp.op_smul_one

theorem cube_smul {a : X → ℝ} (ha : ofNorm.cube k S a c) (hy : p.cube k S y d) :
    p.cube k S (fun z => a z • y z) (2^k * (c * d)) := by
  simpa only [one_mul] using
    ofNorm_valid.cube_bilinear hp hp ha hy biadditive_smul hp.op_smul_one

end Gauge.Valid

namespace Ultra.EvValid

variable {E F : Hy (Type*)} {p : Family (Gauge E)} {q : Family (Gauge F)}
variable {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [hR : GRel R B] {c d : Hy ℝ}
include hR

section

variable {G : Hy (Type*)} {t : Family (Gauge G)}
variable {x : Family E} {y : Family F} {z : Family G} {m : Hy ℕ}

private theorem lift_left (hd : B.PowClosed m)
    (hx : GBound R p x c) (hy : y ≲g[B, q] d)
    (h : Ev (∀ a b, p x a → q y b → t z (2^m * (a*b)))) :
    GBound R t z (c*d) := by
  obtain ⟨_,hx,hx'⟩ := hx
  obtain ⟨_,hy,hy'⟩ := hy
  exact ⟨_, filter_all _i => (¡h) _ _ ¡hx ¡hy,
    GRel.pre (hd.two_pow.mul_left .rfl) (GRel.mul_left hx' hy')⟩

private theorem lift_right (hd : B.PowClosed m)
    (hx : x ≲g[B, p] c) (hy : GBound R q y d)
    (h : Ev (∀ a b, p x a → q y b → t z (2^m * (a*b)))) :
    GBound R t z (c*d) := by
  obtain ⟨_,hx,hx'⟩ := hx
  obtain ⟨_,hy,hy'⟩ := hy
  exact ⟨_, filter_all _i => (¡h) _ _ ¡hx ¡hy,
    GRel.pre (hd.two_pow.mul_left .rfl) (GRel.mul_right hx' hy')⟩

end

variable [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
variable [∀ [UIdx], AddCommGroup F] [∀ [UIdx], Module ℝ F]
variable (hp : EvValid p)
include hp

section

variable {b : Hy Box} {x : Family (Cu E)} {f : Family (Cu (E → F))} {a : Family (Cu ℝ)}

theorem box_apply_left (hq : EvValid q) (hd : B.PowClosed b.dim)
    (hf : GBound R ((p.op q).box b) f c) (hx : x ≲g[B, p.box b] d)
    (ha : Ev (b.At (∀ u v, f (u+v) = f u + f v))) :
    GBound R (q.box b) (f x) (c * d) :=
  lift_left hd hf hx (filter_all _i => fun _ _ hf hx => (¡hp).box_apply ¡hq hf hx ¡ha)

theorem box_apply_right (hq : EvValid q) (hd : B.PowClosed b.dim)
    (hf : f ≲g[B, (p.op q).box b] c) (hx : GBound R (p.box b) x d)
    (ha : Ev (b.At (∀ u v, f (u+v) = f u + f v))) :
    GBound R (q.box b) (f x) (c * d) :=
  lift_right hd hf hx (filter_all _i => fun _ _ hf hx => (¡hp).box_apply ¡hq hf hx ¡ha)

theorem box_smul_left (hd : B.PowClosed b.dim)
    (ha : GBound R (Gauge.ofNorm.box b) a c) (hx : x ≲g[B, p.box b] d) :
    GBound R (p.box b) (a • x) (c * d) :=
  lift_left hd ha hx (filter_all _i => fun _ _ => (¡hp).box_smul)

theorem box_smul_right (hd : B.PowClosed b.dim)
    (ha : a ≲g[B, Gauge.ofNorm.box b] c) (hx : GBound R (p.box b) x d) :
    GBound R (p.box b) (a • x) (c * d) :=
  lift_right hd ha hx (filter_all _i => fun _ _ => (¡hp).box_smul)

end

variable {X : Hy (Type*)} [∀ [UIdx], SeminormedAddCommGroup X] {k : Hy ℕ} {S : Family (Set X)}
variable {x : Family (X → E)} {f : Family (X → E → F)} {a : Family (X → ℝ)}

theorem cube_apply_op_left (hq : EvValid q) (hd : B.PowClosed k)
    (hf : GBound R ((p.op q).cube k S) f c) (hx : x ≲g[B, p.cube k S] d)
    (ha : Ev (∀ z ∈ S, ∀ u v, f z (u+v) = f z u + f z v)) :
    GBound R (q.cube k S) (fun z => f z (x z)) (c * d) :=
  lift_left hd hf hx (filter_all _i => fun _ _ hf hx => (¡hp).cube_apply_op ¡hq hf hx ¡ha)

theorem cube_apply_op_right (hq : EvValid q) (hd : B.PowClosed k)
    (hf : f ≲g[B, (p.op q).cube k S] c) (hx : GBound R (p.cube k S) x d)
    (ha : Ev (∀ z ∈ S, ∀ u v, f z (u+v) = f z u + f z v)) :
    GBound R (q.cube k S) (fun z => f z (x z)) (c * d) :=
  lift_right hd hf hx (filter_all _i => fun _ _ hf hx => (¡hp).cube_apply_op ¡hq hf hx ¡ha)

theorem cube_smul_left (hd : B.PowClosed k)
    (ha : GBound R (Gauge.ofNorm.cube k S) a c) (hx : x ≲g[B, p.cube k S] d) :
    GBound R (p.cube k S) (fun z => a z • x z) (c * d) :=
  lift_left hd ha hx (filter_all _i => fun _ _ => (¡hp).cube_smul)

theorem cube_smul_right (hd : B.PowClosed k)
    (ha : a ≲g[B, Gauge.ofNorm.cube k S] c) (hx : GBound R (p.cube k S) x d) :
    GBound R (p.cube k S) (fun z => a z • x z) (c * d) :=
  lift_right hd ha hx (filter_all _i => fun _ _ => (¡hp).cube_smul)

end Ultra.EvValid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
