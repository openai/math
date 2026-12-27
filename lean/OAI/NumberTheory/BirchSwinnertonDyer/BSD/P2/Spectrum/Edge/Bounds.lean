module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Trail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Test

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]

variable {Op : Type v} [Ring Op] [Algebra ℚ Op]
variable {M : Arena Op} {D : Market Op d}

open Ops Space Layer
variable {X : Space M D} {Y : Layer X}

/-!
# Confinement and accuracy estimates
-/

namespace Layer

/-- Two expressions of cost ≤ k (order ≥ −k), matching at margin r. -/
structure Close (Y : Layer X) (c r k : ℝ) (x x' : X.A) : Prop where
  left : Y.V c x (-k)
  right : Y.V c x' (-k)
  err : Y.V c (x-x') (r-k)

variable {c r s k l : ℝ} {x x' y y' : X.A}

theorem V.close (h : Y.V c x (-k)) : Y.Close c r k x x :=
  ⟨h,h,by simp⟩

@[simp] theorem close_zero : Y.Close c r k 0 0 := v_zero.close

theorem Close.mono (h : Y.Close c r k x x') (hl : k ≤ l) : Y.Close c r l x x' :=
  ⟨h.left.mono (neg_le_neg hl), h.right.mono (neg_le_neg hl),
    h.err.mono (sub_le_sub_left hl _)⟩

theorem Close.add (h : Y.Close c r k x x') (g : Y.Close c r k y y') :
    Y.Close c r k (x+y) (x'+y') :=
  ⟨h.left.add g.left, h.right.add g.right, by rw [add_sub_add_comm]; exact h.err.add g.err⟩

theorem Close.smul (h : Y.Close c r k x x') (a : ℚ) :
    Y.Close c r k (a • x) (a • x') :=
  ⟨h.left.smul _, h.right.smul _, by rw [← smul_sub]; exact h.err.smul _⟩

theorem Close.mul (h : Y.Close c r k x x') (g : Y.Close c r l y y') :
    Y.Close c r (k+l) (x*y) (x'*y') := by
  refine ⟨by rw [neg_add]; exact h.left.mul g.left,
    by rw [neg_add]; exact h.right.mul g.right, ?_⟩
  rw [show x*y - x'*y' = (x-x')*y + x'*(y-y') by ring]
  exact ((h.err.mul g.left).mono (by linarith)).add ((h.right.mul g.err).mono (by linarith))

theorem close_one : Y.Close c r 0 1 1 := V.close (by rw [neg_zero]; exact v_one)

theorem Close.pow (h : Y.Close c r k x x') (n : ℕ) :
    Y.Close c r (n*k) (x^n) (x'^n) := by
  induction n with
  | zero => simp [close_one]
  | succ n ih => rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul h

variable {ι : Type*} {f f' : ι → X.A}

theorem close_sum {t : Finset ι}
    (h : ∀ i ∈ t, Y.Close c r k (f i) (f' i)) :
    Y.Close c r k (∑ i ∈ t, f i) (∑ i ∈ t, f' i) := by
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

open Finsupp (degree)

theorem close_mpow {m : ι →₀ ℕ} (h : ∀ i ∈ m.support, Y.Close c r k (f i) (f' i)) :
    Y.Close c r (degree m * k) (mpow f m) (mpow f' m) := by
  refine exp_induct_on m h ?_ (fun m i hi ih => ?_)
  · simp [close_one]
  rw [mpow_add, mpow_add, mpow_single, mpow_single, map_add, Finsupp.degree_single,
    Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact ih.mul hi

theorem close_num {n} {p : MvPolynomial ι ℚ}
    (hk : 0 ≤ k) (hp : p.totalDegree ≤ n)
    (hx : Y.V c x 0) (h : ∀ i ∈ p.vars, Y.Close c r k (f i) (f' i)) :
    Y.Close c r (n*k) (num x f n p) (num x f' n p) := by
  rw [num_apply, num_apply]
  refine close_sum (fun m hm => Close.smul ?_ _)
  have hm' := close_mpow (m := m)
    (fun i hi => h i ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨_,hm,hi⟩))
  have hx' (j : ℕ) : Y.Close c r 0 (x^j) (x^j) := V.close (by simpa using hx.pow_zero j)
  refine ((hx' _).mul hm').mono ?_
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((MvPolynomial.le_totalDegree hm).trans hp)) hk

theorem v_num {n} {p : MvPolynomial ι ℚ}
    (hk : 0 ≤ k) (hp : p.totalDegree ≤ n)
    (hx : Y.V c x 0) (h : ∀ i, Y.V c (f i) (-k)) :
    Y.V c (num x f n p) (-(n*k)) :=
  (close_num (r := 0) hk hp hx fun i _ => (h i).close).left

theorem near_part {P : Page d} {R : Cell d}
    (h : ∀ C ∈ R, Y.V c (x - X.proj P C x) r) :
    Y.V c (x - X.part P R x) r := by
  induction R using Finset.induction with
  | empty => simp
  | insert C R hc ih =>
    have h₁ := (ih (fun C' hh => h C' (Finset.mem_insert_of_mem hh))).proj P C
    rw [map_sub] at h₁
    rw [part_insert hc]
    simpa using V.add (h C (Finset.mem_insert_self ..)) h₁

end Layer

namespace Space

variable {P : Page d} {R S : Cell d} {C : Cut d} {x y : X.A}

theorem part_kill (hc : C ∈ R) (h : X.proj P C x = 0) : X.part P R x = 0 := by
  rw [← (in_part _ hc).fix, proj_part, h, map_zero]

theorem part_comm : X.part P R (X.part P S x) = X.part P S (X.part P R x) := by
  induction R using Finset.induction with
  | empty => simp
  | insert _ _ hc ih => rw [part_insert hc, part_insert hc, ih, ← proj_part]

/-- Erasure lemma. To evaluate a part of `y*x`, one can erase parts of `x`
that are guaranteed not to contribute. -/
theorem erase_in
    (h : ∀ C ∈ S, ∃ a b : ℝ, ⟨C.u,a⟩ ∈ R ∧ X.Conf P y ⟨-C.u,b⟩ ∧ a+b < C.b) :
    X.part P R (y*x) = X.part P R (y * X.part P S x) := by
  induction S using Finset.induction with
  | empty => simp
  | insert C S hc ih =>
    rw [part_insert hc, ih (fun z hz => h z (Finset.mem_insert_of_mem hz))]
    rw [← sub_eq_zero, ← map_sub, ← mul_sub]
    obtain ⟨a,b,ha,hb,hlt⟩ := h C (Finset.mem_insert_self ..)
    apply part_kill ha
    apply Conf.kill_lt (a := -(b + -C.b)) _ (by linarith)
    rw [neg_neg]
    exact hb.mul (conf_rest (C := C))

end Space

section
variable {ι : Type*} [Fintype ι] {e : ι → Dir d} {a b : ι → ℝ} {x : X.A}

/-- Make a cell from arrays of directions and bounds. -/
def cage (e : ι → Dir d) (a : ι → ℝ) : Cell d :=
  Finset.univ.image (fun i => ⟨e i,a i⟩)

omit [Fintype d] in
theorem all_cage {p : Cut d → Prop} :
    (∀ C ∈ cage e a, p C) ↔ ∀ i, p ⟨e i,a i⟩ := by simp [cage]

@[simp] theorem in_cage {P : Page d} :
    X.In P x (cage e a) ↔ ∀ i, X.Conf P x ⟨e i,a i⟩ := all_cage

theorem conf_cage (i : ι) :
    X.Conf mainPage (X.part mainPage (cage e a) x) ⟨e i,a i⟩ :=
  in_cage.mp in_part i

theorem erase_cage {y : X.A}
    (h : ∀ i, ∃ c, X.Conf mainPage y ⟨-e i,c⟩ ∧ a i + c < b i) :
    X.part mainPage (cage e a) (y*x) =
      X.part mainPage (cage e a) (y * X.part mainPage (cage e b) x) := by
  refine erase_in (all_cage.mpr fun i => ?_)
  obtain ⟨c,hc⟩ := h i
  exact ⟨a i, c, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hc⟩

/-- Comparison of a pair of nested cage projections using individual
slabs. -/
theorem slab_cage {c r}
    (hab : a ≤ b)
    (h : ∀ i, Y.V c (X.proj mainPage ⟨e i,b i⟩ x - X.proj mainPage ⟨e i,a i⟩ x) r) :
    Y.V c (X.part mainPage (cage e b) x - X.part mainPage (cage e a) x) r := by
  let z := X.part mainPage (cage e b) x
  have hn (i) : Y.V c (z - X.proj mainPage ⟨e i,a i⟩ z) r := by
    have := (h i).part mainPage (cage e b)
    rwa [map_sub, ← proj_part, ← proj_part, (conf_cage i).fix] at this
  have := near_part (x := z) (all_cage.mpr hn)
  dsimp [z] at this
  rwa [part_comm, In.fix (in_cage.mpr fun i => (conf_cage i).mono (hab i))] at this

end

/-! ## Polytopal approximation in packet coordinates -/

abbrev Body (d : Type) := Foot (Plane d)

@[ext] structure Axis (d : Type) [Fintype d] where
  f : Plane d →L[ℝ] ℝ
  ne : f ≠ 0
  abs (x) : |f x| ≤ ‖x‖

namespace Axis

variable (i : Axis d)

instance : Neg (Axis d) := ⟨fun i => ⟨-i.f, neg_ne_zero.mpr i.ne,
  fun x => by simpa using i.abs x⟩⟩
@[simp] lemma neg_f : (-i).f = -i.f := rfl

instance : InvolutiveNeg (Axis d) where
  neg_neg i := by apply Axis.ext; simp

def radial : Axis d where
  f := .fst ℝ _ _
  ne h := by simpa using DFunLike.congr_fun h (1,0)
  abs := fun x => le_max_left ..

def lateral (j : d) : Axis d where
  f := (ContinuousLinearMap.proj j).comp (.snd ℝ _ _)
  ne h := by simpa using DFunLike.congr_fun h (0, fun _ => 1)
  abs x := (norm_le_pi_norm x.2 j).trans (le_max_right ..)

@[simp] lemma radial_f (x : Plane d) : radial.f x = x.1 := rfl
@[simp] lemma lateral_f (j : d) (x : Plane d) : (lateral j).f x = x.2 j := rfl

lemma bound (x) : i.f x ≤ ‖x‖ := le_trans (le_abs_self _) (i.abs x)

end Axis

variable {s t : Body d} {x : Plane d}

def edge (s : Body d) (i : Axis d) : ℝ :=
  if s.pts.Nonempty then sSup (i.f '' s.pts) else -1

lemma edge_empty (hs : ¬s.pts.Nonempty) (i) : edge s i = -1 := _root_.ite_eq_right hs

lemma edge_max (hs : s.pts.Nonempty) (i) : ∃ x ∈ s.pts, i.f x = edge s i := by
  rw [edge, _root_.ite_eq_left hs]
  exact (s.compact.image i.f.continuous).sSup_mem (hs.image _)

lemma le_edge (hx : x ∈ s.pts) (i : Axis d) : i.f x ≤ edge s i := by
  rw [edge, _root_.ite_eq_left ⟨_,hx⟩]
  exact le_csSup (s.compact.image i.f.continuous).bddAbove (Set.mem_image_of_mem _ hx)

lemma edge_mono (hs : s.pts.Nonempty) (hst : s ≤ t) (i) : edge s i ≤ edge t i := by
  obtain ⟨x,hx,h⟩ := edge_max hs i
  rw [← h]; exact le_edge (Foot.mono hst hx) i

lemma edge_sum (hs : s.pts.Nonempty) (ht : t.pts.Nonempty) (i) :
    edge s i + edge t i ≤ edge (s+t) i := by
  obtain ⟨x,hx,h⟩ := edge_max hs i
  obtain ⟨y,hy,h'⟩ := edge_max ht i
  rw [← h, ← h', ← map_add]
  exact le_edge (s := s+t) (x := x+y) ⟨x,hx,y,hy,rfl⟩ i

lemma edge_pos (b : Band d) : edge b.toFoot (-Axis.radial) < 0 := by
  by_cases hs : b.pts.Nonempty
  · obtain ⟨x,hx,h⟩ := edge_max hs (-Axis.radial)
    rw [← h]; simpa using b.pos x hx
  · rw [edge_empty hs]; norm_num

theorem of_edges (h : ∀ i : Axis d, i.f x ≤ edge s i) : x ∈ s.pts := by
  by_cases hs : s.pts.Nonempty
  · by_contra hx
    obtain ⟨f,c,hf,hc⟩ := geometric_hahn_banach_closed_point s.convex s.compact.isClosed hx
    have hf' : f ≠ 0 := fun e => by
      obtain ⟨y,hy⟩ := hs; simpa [e] using (hf y hy).trans hc
    have hp : 0 < ‖f‖ := norm_pos_iff.mpr hf'
    let i : Axis d := ⟨‖f‖⁻¹ • f, smul_ne_zero (by positivity) hf', fun y => by
      rw [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity),
        inv_mul_le_iff₀ hp]
      exact f.le_opNorm y⟩
    obtain ⟨y,hy,e⟩ := edge_max hs i
    refine (h i).not_gt ?_
    rw [← e]
    exact mul_lt_mul_of_pos_left ((hf y hy).trans hc) (by positivity : 0 < ‖f‖⁻¹)
  · have a := h Axis.radial; have b := h (-Axis.radial)
    simp [edge_empty hs] at a b
    linarith

abbrev Window (d : Type) [Fintype d] := Finset (Axis d)

namespace Window

def core (w : Window d) :=
  insert Axis.radial (w ∪ Finset.univ.image Axis.lateral)

def list (w : Window d) := w.core ∪ w.core.image Neg.neg

lemma core_sub (w : Window d) : w.core ⊆ w.list := Finset.subset_union_left
lemma sub (w : Window d) : w ⊆ w.list := by
  intro i hi; apply w.core_sub; simp [core, hi]

lemma mono : Monotone (list (d := d)) := by
  intro u v h
  have h' : u.core ⊆ v.core := Finset.insert_subset_insert _ (Finset.union_subset_union h le_rfl)
  exact Finset.union_subset_union h' (Finset.image_subset_image h')

abbrev Face (w : Window d) := ↥w.list

def radial (w : Window d) : Face w := ⟨Axis.radial, w.core_sub (by simp [core])⟩
def lateral (w : Window d) (j : d) : Face w :=
  ⟨Axis.lateral j, w.core_sub (by simp [core])⟩

@[simp] lemma radial_val (w : Window d) : w.radial.val = Axis.radial := rfl
@[simp] lemma lateral_val (w : Window d) (j : d) : (w.lateral j).val = Axis.lateral j := rfl

variable {w w' : Window d}

def Face.flip (i : Face w) : Face w := ⟨-i.val, by
  rcases i with ⟨i,hi⟩
  rcases Finset.mem_union.mp hi with h|h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  exact w.core_sub (by simpa)⟩

@[simp] lemma Face.flip_val (i : Face w) : i.flip.val = -i.val := rfl

lemma norm_le {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i : Face w, i.val.f x ≤ r) : ‖x‖ ≤ r := by
  have key (i : Face w) : ‖i.val.f x‖ ≤ r :=
    abs_le'.mpr ⟨h i, h i.flip⟩
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hr]
  exact ⟨key w.radial, fun j => key (w.lateral j)⟩

/-- Polyhedron given by support inequalities with slack δ. -/
def outer (w : Window d) (s : Body d) (δ : ℝ) : Set (Plane d) :=
  {x | ∀ i : Face w, i.val.f x ≤ edge s i.val + δ}

lemma outer_closed (w : Window d) (s) (δ) : IsClosed (w.outer s δ) := by
  rw [outer, _root_.Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le i.val.f.continuous continuous_const

lemma outer_convex (w : Window d) (s) (δ) : Convex ℝ (w.outer s δ) := by
  rw [outer, _root_.Set.ofPred_forall]
  exact convex_iInter fun i => convex_halfSpace_le i.val.f.isLinear _

lemma outer_compact (w : Window d) (s) (δ) : IsCompact (w.outer s δ) := by
  obtain ⟨z,hz⟩ := (Set.finite_range (fun i : Face w => edge s i.val + δ)).bddAbove
  refine (isCompact_closedBall (0 : Plane d) (max z 0)).of_isClosed_subset
    (w.outer_closed ..) (fun x hx => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  refine norm_le (w := w) (le_max_right ..) (fun i => ?_)
  exact (hx i).trans (le_max_of_le_left (hz (Set.mem_range_self i)))

lemma outer_mono (h : w' ≤ w) {δ δ' : ℝ} (hd : δ ≤ δ') :
    w.outer s δ ⊆ w'.outer s δ' :=
  fun _ hx i => (hx ⟨_,mono h i.prop⟩).trans (by gcongr)

/-- As windows grow and slack shrinks, points approximating both
bodies approximate their intersection. -/
lemma capture {U} (h : IsOpen U) (hu : s.pts ∩ t.pts ⊆ U) :
    ∃ (w : Window d) (δ : ℝ), 0 < δ ∧ w.outer s δ ∩ w.outer t δ ⊆ U := by
  let f (i : Window d × {δ : ℝ // 0 < δ}) :=
    (i.1.outer s i.2 ∩ i.1.outer t i.2) \ U
  by_contra! he
  have : Nonempty {δ : ℝ // 0 < δ} := ⟨⟨1,one_pos⟩⟩
  have hd : Directed (· ⊇ ·) f := by
    intro i j
    refine ⟨(i.1 ⊔ j.1, ⟨min i.2 j.2, lt_min i.2.prop j.2.prop⟩), ?_, ?_⟩
    · exact Set.sdiff_subset_sdiff_left (Set.inter_subset_inter
        (outer_mono le_sup_left (min_le_left ..)) (outer_mono le_sup_left (min_le_left ..)))
    · exact Set.sdiff_subset_sdiff_left (Set.inter_subset_inter
        (outer_mono le_sup_right (min_le_right ..)) (outer_mono le_sup_right (min_le_right ..)))
  have hc (i) : IsCompact (f i) :=
    ((outer_compact ..).inter (outer_compact ..)).diff h
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed f hd
    (fun i => Set.not_subset.mp (he i.1 _ i.2.prop)) hc (fun i => (hc i).isClosed)
  simp only [Set.mem_iInter] at hx
  refine (hx (⊥,⟨1,one_pos⟩)).2 (hu ⟨of_edges (fun i => ?_),of_edges (fun i => ?_)⟩)
  · exact le_of_forall_pos_le_add fun δ hδ =>
      (hx ({i},⟨δ,hδ⟩)).1.1 ⟨i,sub _ (by simp)⟩
  · exact le_of_forall_pos_le_add fun δ hδ =>
      (hx ({i},⟨δ,hδ⟩)).1.2 ⟨i,sub _ (by simp)⟩

lemma capture_meet {ε : ℝ} (he : 0 < ε) (s t : Body d) :
    ∃ (w : Window d) (δ : ℝ), 0 < δ ∧ ∀ v, w ≤ v →
      v.outer s δ ∩ v.outer t δ ⊆ v.outer (s ⊓ t) ε := by
  obtain ⟨w,δ,hd,hw⟩ := capture (s := s) (t := t) Metric.isOpen_thickening
    (Metric.self_subset_thickening he _)
  refine ⟨w,δ,hd, fun v hv x hx i => ?_⟩
  obtain ⟨y,hy,hxy⟩ := Metric.mem_thickening_iff.mp
    (hw (a := x) ⟨outer_mono hv le_rfl hx.1, outer_mono hv le_rfl hx.2⟩)
  calc
    i.val.f x = i.val.f y + i.val.f (x-y) := by rw [map_sub]; ring
    _ ≤ _ := add_le_add (le_edge (s := s ⊓ t) hy _)
      ((i.val.bound _).trans (by rw [← dist_eq_norm]; exact hxy.le))

end Window

/-! ## Frame changes -/

/-- Desired standard unit displacement (scaled by mesh denominator).
Zero in the t₀ case. -/
def tick : Option d → Plane d
  | none => 0
  | some j => (Dir.coord j).w

omit [Fintype d] in section

@[simp] lemma tick_none : tick (none : Option d) = 0 := rfl

@[simp] lemma tick_fst (j : Option d) : (tick j).1 = 0 := by cases j <;> rfl

@[simp] lemma tick_snd (j i : d) :
    (tick (some j)).2 i = if j = i then 1 else 0 := by
  simp [tick, Dir.coord, Pi.single_apply, eq_comm]

end

lemma tick_norm (j : Option d) : ‖tick j‖ ≤ 1 := by
  cases j <;> simp [tick, Dir.coord, Prod.norm_def, Pi.norm_single]

lemma sum_tick (f : d → ℝ) : ∑ j, f j • tick (some j) = (0,f) := by
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

lemma dir_ext {u v : Dir d} (h : ∀ x, u x = v x) : u = v := by
  have h' (w : Dir d) : w u.w = w v.w := by
    rw [← Dir.dot_w, ← Dir.dot_w, dot_symm, dot_symm w.w]; exact h _
  exact Dir.ext (Prod.ext (by simpa using h' Dir.r)
    (funext fun j => by simpa using h' (Dir.coord j)))

structure Frame (d : Type) where
  coord : Plane d ≃ₗ[ℝ] Plane d
  fst : ∀ x, (coord x).1 = x.1

attribute [simp] Frame.fst

namespace Frame

variable (e : Frame d) {w : Window d}

lemma dir_exists (i : w.Face) : ∃ u : Dir d, ∀ x, u x = i.val.f (e.coord x) := by
  let v : Plane d := (i.val.f (e.coord (1,0)), fun j => i.val.f (e.coord (tick (some j))))
  have h (x) : dot v x = i.val.f (e.coord x) := by
    have :
        x.1 • (1,0) + ∑ j, x.2 j • tick (some j) = x := by
      rw [sum_tick]; ext <;> simp
    simpa only [dot, v, map_add, map_sum, map_smul, smul_eq_mul, mul_comm] using
      congrArg (fun y => i.val.f (e.coord y)) this
  refine ⟨⟨v, fun he => i.val.ne (ContinuousLinearMap.ext fun y => ?_)⟩,h⟩
  simpa [he] using (h (e.coord.symm y)).symm

def dir (i : w.Face) := (e.dir_exists i).choose

@[simp] lemma dir_apply (i : w.Face) (x) : e.dir i x = i.val.f (e.coord x) :=
  (e.dir_exists i).choose_spec x

@[simp] lemma dir_flip (i : w.Face) : e.dir i.flip = -e.dir i :=
  dir_ext (fun _ => by simp)

@[simp] lemma dir_radial : e.dir w.radial = Dir.r :=
  dir_ext (fun _ => by simp)

end Frame

/-! ## Frame cages -/

def drift (J : ℕ) : Plane d := (0,fun _ => J)

omit [Fintype d] in
@[simp] lemma drift_fst (J : ℕ) : (drift (d := d) J).1 = 0 := rfl

lemma drift_norm (J : ℕ) : ‖drift (d := d) J‖ ≤ J := by
  simp [Prod.norm_def, drift, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg J)]

/-- Caging a body with drift and slack. -/
def target (w : Window d) (e : Frame d) (J k : ℕ) (δ : ℝ) (s : Body d) : Cell d :=
  cage e.dir (fun i : w.Face => edge s i.val + k * i.val.f (drift J) + δ)

def tent (R : Cell d) (z : Plane d) : Prop := ∀ C ∈ R, C.u z ≤ C.b

variable {P : Page d} {R : Cell d} {C : Cut d} {f : X.A}

lemma tent_region {z} {a} (h : z ∈ region a R) : tent R z :=
  fun _ hc => (h.2 _ hc).le

lemma Space.In.tent_zero (h : X.In P f R) (ha : X.aug f ≠ 0) : tent R 0 := by
  intro C hc
  rw [Dir.apply_zero]
  exact (h C hc).2 ha

lemma Space.In.of_tent (h : X.In P f R) (he : ∀ z, tent R z → C.u z ≤ C.b) :
    X.Conf P f C :=
  h.bound (fun z hz => he z (tent_region hz)) (fun ha => by simpa using he 0 (h.tent_zero ha))

lemma Space.In.dead (h : X.In P f R) (he : ∀ z, ¬tent R z) : f = 0 :=
  h.vanish (by_contra fun h' => he 0 (h.tent_zero h')) (fun z hz => he z (tent_region hz))

variable {w : Window d} {e : Frame d} {J k : ℕ} {δ : ℝ}

lemma tent_target {z} :
    tent (target w e J k δ s) z ↔ e.coord z - (k : ℝ) • drift J ∈ w.outer s δ := by
  rw [tent, target, all_cage]
  refine forall_congr' fun i => ?_
  simp only [Frame.dir_apply, map_sub, map_smul, smul_eq_mul]
  constructor <;> intro h <;> linarith

lemma empty_target (hs : ¬s.pts.Nonempty) (hd : δ < 1)
    (h : X.In P f (target w e J k δ s)) : f = 0 := by
  apply h.dead
  intro z hz
  have a := tent_target.mp hz w.radial
  have b := tent_target.mp hz w.radial.flip
  simp [edge_empty hs] at a b
  linarith

lemma meet_target {ε} (hw : w.outer s δ ∩ w.outer t δ ⊆ w.outer (s ⊓ t) ε)
    (h : X.In P f (target w e J k δ s)) (h' : X.In P f (target w e J k δ t)) :
    X.In P f (target w e J k ε (s ⊓ t)) := by
  have h'' : X.In P f (target w e J k δ s ∪ target w e J k δ t) := fun C hc =>
    (Finset.mem_union.mp hc).elim (h C) (h' C)
  refine fun C hc => h''.of_tent fun z hz => ?_
  have hs := tent_target.mp (fun _ hh => hz _ (Finset.mem_union_left _ hh))
  have ht := tent_target.mp (fun _ hh => hz _ (Finset.mem_union_right _ hh))
  exact tent_target.mpr (hw ⟨hs,ht⟩) C hc

lemma slack_target (h : X.In P f (target w e J k δ s)) {ε} (hd : δ ≤ ε) :
    X.In P f (target w e J k ε s) :=
  in_cage.mpr (fun i => (in_cage.mp h i).mono (by gcongr))

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
