module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single.Compose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameSpheres

/-!
# Single-scale calculus: quantization

We analyze quantization on either space. The main task is to check
the kernel criterion in a chart, given that each cell contribution
is expressed quite exactly by a kernel in the cell's own chart.
After Poisson summation, this is a local comparison of principal
kernels under change of coordinates. The translation estimate is
checked at the same time, with base regularity spent on it.

We also give kernel approximation results for this calculus (including
in exponential step coordinates), and conclude the proof of `SnapAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped FastInstances.Normed
open Filter MeasureTheory

open scoped RealArith Ultra.Auction Ultra.Grow
variable {b : Budget} {A p r : Hy ℝ} {m n k : ℕ} {E : Type} [NormedAddCommGroup E]
variable {I J : Type} [Fintype I] [Fintype J] {d : Page}

def full (p : ℝ) (a : d.Sym I J) : d.Sym I J := fun x ξ => a x (p⁻¹ • ξ)

section
variable [Period]

def scaled (p : ℝ) (X : d.Op I J) (x y : d.M) :=
  (p^d.dim)⁻¹ • kernel d X x y

/-- Normalized contribution from a cell using a square-partition bump g. -/
def chip (t : d.Chart) (g : d.Vec → ℝ) (p : ℝ) (a : d.Sym I J) (x y : d.M) :=
  (p^d.dim)⁻¹ • cellKernel d t g g (full p a) x y

variable {t : d.Chart} {g : d.Vec → ℝ} {p : ℝ} {a : d.Sym I J}

/-! ## Reduction to the single cell

We treat both mesh and single chart quantization. We give a condition
on the kernel that will allow all estimates to be made on a single
`chip`: for any comparison of errors at two samples, some chart
contribution suffices to control it. In the mesh case this is a
simple consequence of summing and noting that only boundedly many
cells can contribute at two outputs.
-/

structure Sample (d : Page) (I J : Type) where
  x : d.M
  y : d.M
  factor : ℝ
  target : Matrix J I ℂ

namespace Sample

variable (s : Sample d I J)

def FitsTarget (a : d.Sym I J) : Prop := a s.x = 0 → s.target = 0

def error (p : ℝ) (X : d.Op I J) :=
  s.factor • scaled p X s.x s.y - s.target

def piece (t : d.Chart) (g : d.Vec → ℝ) (p : ℝ) (a : d.Sym I J) :=
  s.factor • chip t g p a s.x s.y - d.weight t g s.x ^ 2 • s.target

lemma piece_zero (h : d.weight t g s.x = 0) : s.piece t g p a = 0 := by
  simp [piece, chip, cellKernel, h]

end Sample

structure Reduce (g : d.Vec → ℝ) (p : ℝ) (X : d.Op I J) (a : d.Sym I J) : Prop where
  reg : RegularKernel d X
  gap {s u : Sample d I J} (hs : s.FitsTarget a) (hu : u.FitsTarget a) :
    ∃ t, ‖s.error p X - u.error p X‖ ≤ 20 * ‖s.piece t g p a - u.piece t g p a‖

variable {X : d.Op I J}

lemma reduce_one (hr : RegularKernel d X) (h : kernel d X = cellKernel d t g g (full p a))
    (hm : ∀ x, d.weight t g x ≠ 1 → a x = 0) :
    Reduce g p X a := by
  have e {s : Sample d I J} (hs : s.FitsTarget a) : s.error p X = s.piece t g p a := by
    unfold Sample.error Sample.piece scaled chip
    rw [h]
    by_cases f : d.weight t g s.x = 1
    · rw [f, one_pow, one_smul]
    · rw [hs (hm _ f), smul_zero]
  refine ⟨hr, fun hs hu => ⟨t, ?_⟩⟩
  rw [e hs, e hu]
  exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)

/-- The implant for a cell with auxiliary cap χ. -/
def acell (t : d.Chart) (g χ : d.Vec → ℝ) (a : d.Sym I J) :=
  d.implant t g g (torLeft (d.toTor t χ a))

omit [Fintype I] [Fintype J] in
lemma quant_sum (p : ℝ) (a : d.Sym I J) :
    snapQuant d p a =
      ∑ i, acell (d.meshChart i) d.mesh meshCap (full p a) := by
  unfold snapQuant
  rw [LinearMap.comp_apply]
  change d.left (full p a) = _
  cases d <;> simp only [Page.left, sleftRaw, leftRaw, LinearMap.sum_apply] <;> rfl

omit [Period] in
lemma sparse {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → E) (s : Finset ι) (hs : s.card ≤ 20)
    (hv : ∀ i, i ∉ s → v i = 0) :
    ∃ i, ‖∑ j, v j‖ ≤ 20 * ‖v i‖ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ h => hv j h)]
  refine ⟨i, (norm_sum_le_of_le _ (fun j _ => hi j (Finset.mem_univ _))).trans ?_⟩
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (norm_nonneg _)

lemma weight_ne {x : d.M} (h : d.weight t g x ≠ 0) :
    d.valid t x ∧ g (d.focus t x) ≠ 0 := by
  rw [d.weight_def] at h
  split at h
  · exact ⟨‹_›, h⟩
  · exact False.elim (h rfl)

variable [LocalGeoAPI]

lemma sparse_at [PaneAPI] (x : d.M) :
    ∃ s : Finset d.Tile, s.card ≤ 10 ∧
      ∀ i, i ∉ s → d.weight (d.meshChart i) d.mesh x = 0 := by
  have f : ∀ i, d.weight (d.meshChart i) d.mesh x ≠ 0 →
      ‖d.focus (d.meshChart i) x‖ ≤ 1/8 := by
    intro i h
    exact le_of_not_ge (fun g => (weight_ne h).2 (d.mesh_eq_zero g))
  cases d with
  | space =>
    exact ⟨Finset.univ, by change (Finset.univ : Finset Bool).card ≤ 10; decide,
      fun i h => False.elim (h (Finset.mem_univ _))⟩
  | cyl =>
    let s : Finset Pane := {i | arc x.1 (mark i) ≤ 1}
    have h : s.card ≤ 5 := by
      have k := mark_count x.1 (r := 1) zero_le_one
      norm_num at k
      exact_mod_cast k
    refine ⟨s ×ˢ (Finset.univ : Finset Bool), ?_, ?_⟩
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
      omega
    · intro i hi
      by_contra hn
      have g : ‖(meshChart i).focus x 0‖ ≤ 1/8 :=
        (norm_le_pi_norm ..).trans (f i hn)
      simp only [meshChart, Patch.focus, vecT_zero, Real.norm_eq_abs, abs_div] at g
      refine hi (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩)
      unfold arc
      norm_num at g
      linarith only [g]

omit [Period] in
lemma meshCap_inCube : InCube (meshCap (n := m)) :=
  fun _ g => meshCap_eq_zero ((by norm_num : (1:ℝ)/4 ≤ 25/64).trans g.le)

variable [KernelAPI]

lemma one_mesh (ha : CellDecay d (full p a)) (t : d.Chart) :
    let X := acell t d.mesh meshCap (full p a)
    RegularKernel d X ∧ kernel d X = cellKernel d t d.mesh d.mesh (full p a) := by
  have s : InCube d.mesh := fun _ g => d.mesh_eq_zero
    ((by norm_num : (1:ℝ)/8 ≤ 25/64).trans g.le)
  have e : d.mesh * meshCap = d.mesh := by
    funext x
    rw [Pi.mul_apply]
    rcases le_total (1/8) ‖x‖ with h | h
    · rw [d.mesh_eq_zero h, zero_mul]
    · rw [meshCap_eq_one (h.trans (by norm_num)), mul_one]
  have c := d.contDiff_mesh.continuous
  have g := kernel_implant t s s meshCap_inCube c c contDiff_meshCap.continuous ha
  rw [e] at g
  exact g

lemma mesh_exact (ha : CellDecay d (full p a)) :
    RegularKernel d (snapQuant d p a) ∧
      kernel d (snapQuant d p a) =
        ∑ i, cellKernel d (d.meshChart i) d.mesh d.mesh (full p a) := by
  rw [quant_sum, kernel_sum]
  exact ⟨.sum fun _ _ => (one_mesh ha _).1,
    Finset.sum_congr rfl fun _ _ => (one_mesh ha _).2⟩

lemma mesh_reduce [PaneAPI] (ha : CellDecay d (full p a)) :
    Reduce d.mesh p (snapQuant d p a) a := by
  obtain ⟨hr, hk⟩ := mesh_exact ha
  refine ⟨hr, ?_⟩
  have e (s : Sample d I J) : s.error p (snapQuant d p a) =
      ∑ i, s.piece (d.meshChart i) d.mesh p a := by
    simp only [Sample.error, Sample.piece, scaled, chip, hk,
      Finset.sum_apply, Finset.smul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_smul, d.sum_mesh, one_smul]
  intro s u _ _
  rw [e, e, ← Finset.sum_sub_distrib]
  obtain ⟨v,hv,ev⟩ := sparse_at s.x
  obtain ⟨w,hw,ew⟩ := sparse_at u.x
  classical
  obtain ⟨i,hi⟩ := sparse
    (fun i => s.piece (d.meshChart i) d.mesh p a - u.piece (d.meshChart i) d.mesh p a)
    (v ∪ w) ((Finset.card_union_le ..).trans (Nat.add_le_add hv hw)) (by
      intro j g
      rw [Finset.mem_union, not_or] at g
      rw [s.piece_zero (ev j g.1), u.piece_zero (ew j g.2), sub_self])
  exact ⟨_,hi⟩

lemma cell_reduce (ha : CellDecay d (full p a))
    (hm : ∀ x, d.weight t meshCap x ≠ 1 → a x = 0) :
    let K := cellKernel d t meshCap meshCap (full p a)
    Reduce meshCap p (kernelOp d K) a ∧ kernel d (kernelOp d K) = K := by
  obtain ⟨χ,cχ,hχ,uχ⟩ := exists_cube_cap (n := d.dim) (show (1:ℝ)/4 < 25/64 by norm_num)
  have e : meshCap * χ = meshCap := by
    funext x
    rw [Pi.mul_apply]
    rcases le_total (1/4) ‖x‖ with h | h
    · rw [meshCap_eq_zero h, zero_mul]
    · rw [hχ _ h, mul_one]
  intro K
  have g := kernel_implant t meshCap_inCube meshCap_inCube (fun x h => uχ x h.le)
    contDiff_meshCap.continuous contDiff_meshCap.continuous cχ.continuous ha
  rw [e] at g
  have k : kernelOp d K = acell t meshCap χ (full p a) :=
    (congrArg (kernelOp d) g.2.symm).trans g.1.eq
  rw [k]
  exact ⟨reduce_one g.1 g.2 hm, g.2⟩

omit [LocalGeoAPI] [KernelAPI] [Fintype I] [Fintype J] in
lemma entry_null (h : RegularKernel d X) (j : J) (i : I)
    (hz : ∀ x y, kernel d X x y j i = 0) :
    X.entry j i = 0 := by
  have e : kernel d (X.cell j i) = 0 :=
    funext fun _ => funext fun _ => Matrix.ext fun _ _ => (kernel_cell ..).trans (hz _ _)
  have k : X.cell j i = 0 := by
    rw [← (((regularKernel_iff_cell ..).mp h) j i).eq, e]
    exact map_zero (kernelOpLin d)
  exact MatOp.ext fun l k' => congrArg (fun T => T.get (l,()) (k',())) k

omit [Period] [LocalGeoAPI] [KernelAPI] in
lemma entry_tsum {ι : Type} {f : ι → Matrix J I ℂ} (h : Summable f) (j : J) (i : I) :
    (∑' k, f k) j i = ∑' k, f k j i :=
  (Matrix.entryLinearMap ℂ ℂ j i).toContinuousLinearMap.map_tsum h

lemma mesh_entry (ha : CellDecay d (full p a)) (j : J) (i : I)
    (h : ∀ x ξ, a x ξ j i = 0) :
    (snapQuant d p a).entry j i = 0 := by
  obtain ⟨hr,hk⟩ := mesh_exact ha
  refine entry_null hr j i fun x y => ?_
  rw [hk, Finset.sum_apply, Finset.sum_apply, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  unfold cellKernel
  rw [Matrix.smul_apply, entry_tsum (ha.summable ..)]
  simp only [Matrix.smul_apply, full, h, smul_zero, tsum_zero]

end

variable {a : Hy (d.Sym I J)} {X : Hy (d.Op I J)}
variable {t s : Hy d.Chart} {g : Hy (d.Vec → ℝ)}

/-- Uniform Fleet. -/
abbrev Wash (b : Budget) (A : Hy ℝ) (n : ℕ) (a : Hy (d.Sym I J)) :=
  ∀ x : Hy d.M, Fleet b A n (a x)

lemma thin {n' : ℕ} (ha : Wash b A n a) (h : n' ≤ n) :
    Wash b A n' a := fun x => (ha x).lower h

section
variable [HPeriod]

lemma decay [KernelAPI] (ha : Wash b A n a) (hn : 5 ≤ n)
    (hc : Ev (Continuous (Function.uncurry a))) (he : Ev (d.Per a))
    (hp : Ev (1 ≤ p)) :
    Ev (CellDecay d (full p a)) := by
  have g (x : Hy d.M) (ξ : Hy d.Vec) :
      ‖full p a x ξ‖ ≲[b] A*p^5/(1+‖ξ‖)^5 := by
    refine (((ha x).lower hn).val _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [hp]
  obtain ⟨C,_,_,h⟩ := uni (b := b) (Function.uncurry (full p a))
    (fun w => A*p^5/(1+‖w.2‖)^5) (fun w => g w.1 w.2)
  filter_upwards [hc,he,h] with _ hc he h
  refine ⟨(d.per_iff _).mpr (fun x y e => ?_), ?_, C*|A*p^5|, fun x ξ => ?_⟩
  · unfold full
    rw [(d.per_iff _).mp he x y e]
  · exact hc.comp (continuous_fst.prodMk (continuous_snd.const_smul p⁻¹))
  · refine (h (x,ξ)).trans ?_
    rw [abs_div, abs_of_pos (by positivity : 0 < (1+‖ξ‖)^5), ← mul_div_assoc]

lemma reduce_gap (h : Ev (Reduce g p X a)) {s u : Hy (Sample d I J)}
    (hs : Ev (s.FitsTarget a)) (hu : Ev (u.FitsTarget a))
    (hq : ∀ t : Hy d.Chart, ‖s.piece t g p a - u.piece t g p a‖ ≲[b] A) :
    ‖s.error p X - u.error p X‖ ≲[b] A := by
  obtain ⟨t,ht⟩ := ev_exists.mp
    ((h.and (hs.and hu)).mono fun g => g.1.gap g.2.1 g.2.2)
  exact (b_le ht).trans (by ugrow [hq t])

lemma reduce_val (h : Ev (Reduce g p X a)) {s : Hy (Sample d I J)}
    (hs : Ev (s.FitsTarget a)) (hq : ∀ t : Hy d.Chart, ‖s.piece t g p a‖ ≲[b] A) :
    ‖s.error p X‖ ≲[b] A := by
  let u : Hy (Sample d I J) := ⟨s.x,s.y,0,0⟩
  refine b_congr ?_ (reduce_gap (u := u) h hs (.of_forall (fun _ => rfl)) ?_)
  · exact .of_forall (by intro; simp [u,Sample.error])
  · intro t
    exact b_congr (.of_forall (by intro; simp [u,Sample.piece])) (hq t)

end

/-! ## Cell decay and leading approximation via Poisson summation -/

def roll (t : d.Chart) (u : d.Vec) (f : d.Vec → E) (ξ : d.Vec) :=
  f (d.freq t u *ᵥ ξ)

section
variable [NormedSpace ℂ E] [LocalGeoAPI]

lemma roll_fleet {f : Hy (d.Vec → E)} (hf : Fleet b A n f)
    {u : Hy d.Vec} (hu : Wide u) (t : Hy d.Chart) :
    Fleet b A n (roll t u f) :=
  ((refr_freq b t).tame hu).feed hf

lemma roll_eq (t : d.Chart) (u : d.Vec) (f : d.Vec → E) (z) :
    kernelIFT (roll t u f) z =
      d.half t u ^ 2 • kernelIFT f ((d.cot t u)ᵀ *ᵥ z) := by
  have h := principal_eq t (fun _ => f) u z
  unfold principal at h
  exact h

end

section
variable [Period]

lemma chip_eq (t : d.Chart) (g : d.Vec → ℝ) (p : ℝ) (a : d.Sym I J) (x y : d.M) :
    chip t g p a x y =
      (d.weight t g x / d.half t (d.focus t x) *
        (d.weight t g y / d.half t (d.focus t y))) •
        weave p (roll t (d.focus t x) (a x)) (d.focus t x - d.focus t y) := by
  simp only [chip, cellKernel, full, weave, roll, Matrix.mulVec_smul]
  rw [smul_comm]

attribute [irreducible] chip

end

lemma wide_gap {x y : Hy (V m)} (hx : Wide x) (hy : Wide y) :
    Ev (‖x-y‖ ≤ 25/32) :=
  (hx.and hy).mono fun g => (norm_sub_le ..).trans
    ((add_le_add g.1 g.2).trans (by norm_num))

section
variable [HPeriod] {x y : Hy d.M}

structure Center (t : Hy d.Chart) (x : Hy d.M) : Prop where
  valid : Ev (d.valid t x)
  wide : Wide (d.focus t x)

lemma weight_center (hg : Bump b 1 g) (h : Ev (d.weight t g x ≠ 0)) : Center t x := by
  have f := h.mono fun h => weight_ne h
  refine ⟨f.mono (fun f => f.1), ?_⟩
  exact (f.and hg.inCube).mono fun k => le_of_not_gt (fun u => k.1.2 (k.2 _ u))

lemma weight_bound (hg : Bump b 1 g) (t : Hy d.Chart) (x : Hy d.M) :
    d.weight t g x ≲[b] 1 := by
  apply Budget.Bound.trans _
    ((hg.jet (d.focus t x) 0).val)
  apply Budget.Bound.of_abs_le
  apply Ev.of_forall
  intro
  rw [d.weight_def]
  split <;> simp

variable [LocalGeoAPI] [BaseAPI]

lemma focus_distance (hx : Center t x) (y : Hy d.M) :
    Ev (d.cdist (d.pt t (d.focus t x)) y = d.cdist x y) := by
  filter_upwards [hx.valid] with _ hx
  rw [d.cdist_comm, d.cdist_comm x]
  exact (d.per_cdist y).eq_of_cdist d (d.pt_focus _ hx)

lemma chip_bound (ha : Wash b A (n+16) a) (hg : Bump b 1 g) (hp : Ev (1 ≤ p))
    (t : Hy d.Chart) (x y : Hy d.M) :
    ‖chip t g p a x y‖ ≲[b] A * dust n (p*d.cdist x y) := by
  simp only [chip_eq]
  by_cases ez : Ev (d.weight t g x * d.weight t g y = 0)
  · refine b_zero' ?_
    filter_upwards [ez] with _ e
    rw [div_mul_div_comm, e, zero_div, zero_smul]
  have h := (ev_not.mpr ez).mono fun g => mul_ne_zero_iff.mp g
  have hx := weight_center hg (h.mono fun h => h.1)
  have hy := weight_center hg (h.mono fun h => h.2)
  have dxy : dust n (p*‖d.focus t x - d.focus t y‖) ≲[b] dust n (p*d.cdist x y) := by
    refine (dust_pt b n hp t hx.wide hy.wide).2.trans (.of_ev_eq ?_)
    filter_upwards [focus_distance hx (d.pt t (d.focus t y)), focus_distance hy x] with _ u v
    rw [u, d.cdist_comm x, v, d.cdist_comm]
  have w := weave_bound (roll_fleet (ha x) hx.wide t) (dim_le d) hp
    (by norm_num) (wide_gap hx.wide hy.wide)
  refine (b_smul .rfl w).trans ?_
  unfold dust at *
  ugrow [dxy, weight_bound hg t x, weight_bound hg t y,
    half_bound b t hx.wide, half_bound b t hy.wide]

lemma reduce_swift (h : Ev (Reduce g p X a))
    (ha : Wash b A (n+16) a) (hg : Bump b 1 g) (hp : Ev (1 ≤ p)) :
    Swift d b A p n X where
  reg := h.mono Reduce.reg
  bound x y := by
    have f : ‖scaled p X x y‖ ≲[b] A * dust n (p*d.cdist x y) := by
      refine b_congr ?_ (reduce_val (s := ⟨x,y,1,0⟩) h (.of_forall (fun _ => rfl)) ?_)
      · exact .of_forall (by intro; simp [Sample.error])
      · intro t
        simpa only [Sample.piece, one_smul, smul_zero, sub_zero] using chip_bound ha hg hp t x y
    simp only [scaled, norm_smul, Real.norm_eq_abs, dust] at f
    have hp' : Ev (p^d.dim ≠ 0) := (pos hp).mono fun g => (pow_pos g _).ne'
    ugrow [f,hp']

end

/-! ## Two-chart overlap

Here s is the chart in which we are testing and t is the chart of
the contributing cell. We test up to radius 1/4. The relation used
for nearness (`≺[b] 1` on distances) is an equivalence relation,
and closed under interpolation.
-/

abbrev Close (b : Budget) (x y : Hy E) := ‖x-y‖ ≺[b] 1

namespace Close

variable {x y z : Hy E}

lemma of_eq (b : Budget) (h : Ev (x = y)) : Close b x y := by
  unfold Close
  have k : Ev (‖x-y‖ = 0) := h.mono fun h => by rw [h, sub_self, norm_zero]
  ugrow [k]

lemma refl (b : Budget) (x : Hy E) : Close b x x := of_eq b (.of_forall rfl)

lemma symm (h : Close b x y) : Close b y x := by simpa only [Close, norm_sub_rev] using h

lemma trans (h : Close b x y) (g : Close b y z) : Close b x z := by
  unfold Close at *
  have t : Ev (‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖) := .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  ugrow [t,h,g]

lemma segment [NormedSpace ℝ E] (h : Close b x y) (hz : Ev (z ∈ segment ℝ x y)) :
    Close b x z := by
  have g := segment_gap b hz
  exact Close.symm (fun f => h.symm (f.trans g.1))

end Close

abbrev Tiny (b : Budget) (x : Hy E) := ‖x‖ ≺[b] 1

lemma tiny_segment [NormedSpace ℝ E] {x y : Hy E} (h : Tiny b x)
    (g : Ev (y ∈ segment ℝ x 0)) : Tiny b y := by
  have hx : Close b x 0 := by simpa only [Close,sub_zero] using h
  have hy := (hx.segment g).symm.trans hx
  simpa only [Close,sub_zero] using hy

lemma tiny_close {v : Hy E} (h : Tiny b v) (x : Hy E) : Close b x (x-v) := by
  simpa only [Close, sub_sub_cancel] using h

abbrev Quarter (x : Hy (V m)) := Ev (‖x‖ ≤ 1/4)

lemma quarter_wide {x : Hy (V m)} (h : Quarter x) : Wide x :=
  h.mono (fun g => g.trans (by norm_num))

lemma wide_close {x y : Hy (V m)} (h : Close b x y) (hx : Quarter x) : Wide y := by
  have g : Ev (‖x-y‖ ≤ 1/8) := by
    by_contra hn
    apply h
    ugrow [ev_not.mpr hn]
  filter_upwards [hx,g] with _ hx g
  have i := norm_sub_le x (x-y)
  rw [sub_sub_cancel] at i
  exact i.trans ((add_le_add hx g).trans (by norm_num))

variable {x y v z : Hy d.Vec}

section
variable [HPeriod]

def Tube (b : Budget) (s t : Hy d.Chart) (x : Hy d.Vec) : Prop :=
  ∀ y : Hy d.Vec, Close b x y → Wide y ∧ Center t (d.pt s y)

lemma Tube.wide (h : Tube b s t x) : Wide x := (h x (Close.refl b x)).1

lemma Tube.center (h : Tube b s t x) : Center t (d.pt s x) :=
  (h x (Close.refl b x)).2

lemma Tube.move (h : Tube b s t x) (g : Close b x y) : Tube b s t y :=
  fun z f => h z (g.trans f)

lemma Tube.sub (h : Tube b s t x) (g : Tiny b v) : Tube b s t (x-v) :=
  h.move (tiny_close g x)

variable [LocalGeoAPI]

lemma tube_weight [BaseAPI] (hg : Bump b 1 g) (hx : Quarter x)
    (h : Ev (d.weight t g (d.pt s x) ≠ 0)) :
    Tube b s t x := by
  intro y u
  have w := wide_close u hx
  obtain ⟨c,hc,f⟩ := hg.supp
  have uv : Ev (‖d.focus t (d.pt s x)‖ ≤ c) :=
    (h.and f).mono fun g => le_of_not_gt fun k => (weight_ne g.1).2 (g.2 _ k)
  rcases near_or_far b t hc.le hc uv (d.pt s y) with e | e
  · exact ⟨w,e.mono (fun g => g.1), e.mono (fun g => g.2.le)⟩
  · have f := focus_distance (weight_center hg h) (d.pt s y)
    exact False.elim (u ((e.trans (.of_ev_eq f)).trans
      (cdist_pt b s (quarter_wide hx) w).1))

end

/-! ## Model for chart comparison

Write `u(x)` for the transition s→t. We compare two choices for
the argument of an inverse transform:

* `p (u(x)-u(y))`, converted to frame displacement by t at u(x);
* `p (x-y)`, converted by s at x.

At fixed z = p(x-y), the former is `axis s t z (v,x)`, v = x-y.
This expression is regular in (v,x), and by the transformation law
the second choice is exactly its specialization at v=0.
-/

def frameArg (s : d.Chart) (x : d.Vec) := mv (d.cot s x)ᵀ

lemma frameArg_apply (s : d.Chart) (x z : d.Vec) :
    frameArg s x z = (d.cot s x)ᵀ *ᵥ z := rfl

lemma frameArg_tempered [LocalGeoAPI] (b : Budget) (s : Hy d.Chart) (hx : Wide x) :
    Tempered b (frameArg s x) := by
  refine tempered_mv (N := (d.freq s x)ᵀ) ?_ ?_ (.of_forall ?_)
  · simp only [Matrix.norm_transpose]
    exact (d.jet_cot s b hx 0).val
  · simp only [Matrix.norm_transpose]
    exact (d.jet_freq s b hx 0).val
  · intro
    rw [← Matrix.transpose_mul, d.cot_freq, Matrix.transpose_one]

lemma frameArg_jet [LocalGeoAPI] (b : Budget) (s : Hy d.Chart) (hx : Wide x) :
    AllJetAt b 1 (frameArg s) x := by
  let T := Matrix.transposeLinearEquiv (Fin d.dim) (Fin d.dim) ℝ ℝ
  exact fun _ => ((d.jet_cot s b hx _).map T.toLinearMap.toContinuousLinearMap).map mv

section
variable [Period] (s t : d.Chart)

def through (x : d.Vec) := d.focus t (d.pt s x)

def axis (z : d.Vec) (w : d.Vec × d.Vec) :=
  frameArg t (through s t w.2) (chord (through s t) (w.2,w.2-w.1) z)

end

section
variable [NormedSpace ℝ E]
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma all_pull (L : E →L[ℝ] F) {f : Hy (F → G)} {x : Hy E} (h : AllJetAt b A f (L x)) :
    AllJetAt b A (fun y => f (L y)) x :=
  h.comp_centered (fun _ => jetAt_centered_clm (.const _))

abbrev sndL (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContinuousLinearMap.snd ℝ E E

abbrev subL (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  sndL E - ContinuousLinearMap.fst ℝ E E

end

section
variable [HPeriod] [LocalGeoAPI]

lemma through_jet (h : Tube b s t x) : AllJetAt b 1 (through s t) x :=
  d.jet_transition s t b h.wide h.center.valid h.center.wide

lemma axis_diag (h : Tube b s t x) (z : Hy d.Vec) :
    Ev (axis s t z (0,x) = frameArg s x z) := by
  filter_upwards [h.center.valid, h.center.wide] with _ hv hw
  unfold axis through
  simp only [frameArg_apply, sub_zero, chord_diag]
  rw [← jac_flat_mulVec, Matrix.mulVec_mulVec, d.jac_transition s t hv hw]

lemma through_seg (h : Tube b s t x) (hv : Tiny b v)
    (w : Hy d.Vec) (hw : Ev (w ∈ segment ℝ x (x-v))) :
    AllJetAt b 1 (through s t) w :=
  through_jet (h.move ((tiny_close hv x).segment hw))

lemma axis_disp (h : Tube b s t x) (hv : Tiny b v) (p : Hy ℝ) :
    Ev (axis s t (p • v) (v,x) =
      frameArg t (through s t x) (p • (through s t x - through s t (x-v)))) := by
  have g : Ev (∀ w ∈ segment ℝ x (x-v), ContDiffAt ℝ 1 (through s t) w) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hw =>
      by simpa only [Nat.cast_one] using (through_seg h hv _ hw 1).cd
  filter_upwards [g] with _ g
  unfold axis
  rw [← chord_apply_sub g, sub_sub_cancel, map_smul]

lemma axis_jet (h : Tube b s t x) (hv : Tiny b v) (z : Hy d.Vec) :
    AllJetAt b ‖z‖ (axis s t z) (v,x) := by
  have f := all_pull (x := (v,x)) (sndL _) ((through_jet h).comp_left
    (frameArg_jet b t h.center.wide))
  have g := all_pull (x := (v,x)) ((sndL _).prod (subL _))
    (AllJetAt.chord (through_seg h hv))
  have k := f.clm_apply (g.clm_apply (AllJetAt.const (c := z) .rfl))
  simp only [one_mul] at k
  exact k

omit [LocalGeoAPI] in
lemma tube_slot (h : Tube b s t x) (hv : Tiny b v) (w : Hy (d.Vec × d.Vec))
    (hw : Ev (w ∈ segment ℝ (v,x) (0,x))) :
    Tube b s t w.2 ∧ Tiny b w.1 := by
  have g := hw.mono fun g => segment_slot g
  exact ⟨h.move (Close.of_eq b (g.mono fun g => g.2.symm)),
    tiny_segment hv (g.mono fun g => g.1)⟩

lemma axis_far (h : Tube b s t x) (hv : Tiny b v) (z : Hy d.Vec) :
    ‖z‖ ≲[b] ‖axis s t z (v,x)‖ := by
  have l : ‖z‖ ≲[b] ‖axis s t z (0,x)‖ :=
    ((frameArg_tempered b s h.wide).lower z).trans
      (norm_ev b ((axis_diag h z).mono fun e => e.symm))
  have g := mvt (y := (v,x)) (x := (0,x)) (fun w hw => by
    obtain ⟨hw,hv⟩ := tube_slot h hv w hw
    exact axis_jet hw hv z 1)
  have i : Ev (‖axis s t z (0,x)‖ ≤ ‖axis s t z (0,x) - axis s t z (v,x)‖ +
      ‖axis s t z (v,x)‖) := .of_forall (norm_le_norm_sub_add ..)
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, zero_sub, sub_self, norm_zero,
    norm_neg, max_eq_left (norm_nonneg _)] at g
  unfold Tiny at hv
  ugrow [l,g,i,hv]

end

lemma jet_big [NormedSpace ℝ E] {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Hy (E → F)} {g : Hy (F → G)}
    {x : Hy E} {B : Hy ℝ} (h : JetAt b 2 A f x) (i : JetAt b 2 B g (f x))
    (ha : Ev (0 ≤ A)) :
    JetAt b 2 (B * (1+A)^2) (fun y => g (f y)) x := by
  refine JetAt.of_bound (B := (Nat.factorial 2:ℝ) * jnorm 2 g (f x) *
    max 1 (jnorm 2 f x) ^ 2) (by aprice [h.bound,i.bound,ha]) ?_
  filter_upwards [h.cd,i.cd] with _ h i
  exact ⟨i.comp x h, jnorm_comp i h⟩

section
variable [NormedSpace ℝ E] [HPeriod] [LocalGeoAPI]

lemma axis_fleet (h : Tube b s t x) (hv : Tiny b v) {f : Hy (d.Vec → E)}
    (hf : Fleet b A (n+2) f) (z : Hy d.Vec) :
    JetAt b 2 (A * dust n ‖z‖) (fun w => f (axis s t z w)) (v,x) := by
  have g : JetAt b 2 (A * dust (n+2) ‖z‖) f (axis s t z (v,x)) := by
    refine ((hf _).of_le (.of_forall (by omega))).mono ?_
    simpa only [dust, div_eq_mul_inv] using bound_with_tail (A := A)
      .rfl (enn _) (enn _) (le_rfl (a := n+2)) (by ugrow [axis_far h hv z])
  refine (jet_big (axis_jet h hv z 2) g (enn _)).mono ?_
  simp only [dust, pow_add]
  ugrow []

end

section
variable [Period] (s t : d.Chart) (g : d.Vec → ℝ)

def headAmp (x : d.Vec) :=
  d.half s x * g (through s t x) * d.half t (through s t x)
def tailAmp (x : d.Vec) :=
  d.half s x * g (through s t x) * (d.half t (through s t x))⁻¹

variable [NormedSpace ℝ E]

/-- Comparison family depending on a fixed profile f (in kernel
variables). Evaluated at (0,x) this models the principal target.
Evaluated at (v,x), where v is the actual displacement used to
define z, this models the principal from the other chart. -/
def model (f : d.Vec → E) (z : d.Vec) (w : d.Vec × d.Vec) :=
  (headAmp s t g w.2 * tailAmp s t g (w.2-w.1)) • f (axis s t z w)

def remainder (p : ℝ) (v : d.Vec) (f : d.Vec → E) (x : d.Vec) :=
  model s t g f (p • v) (v,x) - model s t g f (p • v) (0,x)

lemma remainder_sub (p : ℝ) (v : d.Vec) (f f' : d.Vec → E) (x : d.Vec) :
    remainder s t g p v f x - remainder s t g p v f' x =
      remainder s t g p v (f-f') x := by
  unfold remainder model
  simp only [Pi.sub_apply, smul_sub]
  rw [sub_sub_sub_comm]

end

section
variable [HPeriod] [LocalGeoAPI]

lemma amp_jet (h : Tube b s t x) (hg : Bump b 1 g) :
    AllJetAt b 1 (headAmp s t g) x ∧ AllJetAt b 1 (tailAmp s t g) x := by
  have j := through_jet h
  have c := (d.jet_half s b h.wide).mul (j.comp_left (hg.jet _))
  have a := c.mul (j.comp_left (d.jet_half t b h.center.wide))
  have e := c.mul (j.comp_left (d.jet_half_inv t b h.center.wide))
  simp only [one_mul] at a e
  exact ⟨a,e⟩

variable [NormedSpace ℝ E] {f : Hy (d.Vec → E)}

lemma model_jet (h : Tube b s t x) (hv : Tiny b v) (hg : Bump b 1 g)
    (hf : Fleet b A (n+2) f) (z : Hy d.Vec) :
    JetAt b 2 (A * dust n ‖z‖) (model s t g f z) (v,x) := by
  have a := all_pull (x := (v,x)) (sndL _) (amp_jet h hg).1
  have c := all_pull (x := (v,x)) (subL _) (amp_jet (h.sub hv) hg).2
  exact (((a.mul c) 2).smul (axis_fleet h hv hf z) (.const _)).mono (by ugrow [])

variable [CompleteSpace E]

lemma remainder_jet (h : Tube b s t x) (hv : Tiny b v) (hg : Bump b 1 g)
    (hp : Ev (1 ≤ p)) (hf : Fleet b A (n+3) f) :
    JetAt b 1 (A/p * dust n (p*‖v‖)) (remainder s t g p v f) x := by
  have i (w : Hy (d.Vec × d.Vec)) (hw : Ev (w ∈ segment ℝ (v,x) (0,x))) :
      JetAt b 2 (A * dust (n+1) (p*‖v‖)) (model s t g f (p • v)) w := by
    obtain ⟨hw, hv⟩ := tube_slot h hv w hw
    exact (model_jet hw hv hg hf (p • v)).mono (.mul .rfl (dust_scale b _ hp _).1)
  refine (JetAt.comp_sub_centered (f := fun x => (v,x)) (g := fun x => (0,x))
    (jet_slot_diff b 1 v 0 x) (jet_slot ..) (jet_slot ..) i (.const _)).mono ?_
  simp only [sub_zero, dust, pow_succ]
  ugrow [hp]

lemma remainder_link (hs : SnapRange b p r) (hv : Tiny b v) (hg : Bump b 1 g)
    {u : Hy (d.Vec → d.Vec → E)} (hu : Panel b A r (n+3) k u)
    {x : Hy (Bool → d.Vec)} (hw : Close b (x false) (x true))
    (hx : Tube b s t (x false)) {w : Hy d.Vec} (h : Ev (x true - x false = w)) :
    Link b k (tilt p r w) (A * (r/p) * dust n (p*‖v‖))
      (fun i => remainder s t g p v (u (x i)) (x i)) := by
  have tx : ∀ i, Tube b s t (x i) := Bool.rec hx (hx.move hw)
  refine ⟨fun i => ?_, fun _ => ?_⟩
  · exact (remainder_jet (tx i) hv hg hs.hp (hu.fleet (tx i).wide)).val.trans (by ugrow [hs.hr])
  · refine b_congr (.of_forall (sub_add_sub_cancel _
      (remainder s t g p v (u (x false)) (x true)) _).symm) (b_add ?_ ?_)
    · exact b_congr (.of_forall (remainder_sub ..))
        ((remainder_jet (tx true) hv hg hs.hp (hu.lip (tx true).wide hx.wide)).val.trans
          (by ugrow [norm_ev b h, tilt_cost b hs.hp r w, hs.hr]))
    · exact (mvt (fun _ g => remainder_jet (hx.move (hw.segment g)) hv hg hs.hp
        (hu.fleet hx.wide))).trans (by ugrow [norm_ev b h, tilt_cost b hs.hp r w, hs.hr])

end

/-! ## Matching

Apply model comparison to the actual cell piece of a chart test.
Work first inside an overlap tube with tiny displacements:
`spot_error` just controls nonzero images in Poisson summation, and
these errors are small enough to require no separate translation
estimate. The flexible model remainder then gives the Link estimate
on this tube (`spot_tube`). Finally, remove overlap and smallness
assumptions by easy bounds, and sum up using `Reduce`.
-/

/-- Chart test sample. Displacement v. -/
def probe (s : d.Chart) (p : ℝ) (a : d.Sym I J) (v x : d.Vec) : Sample d I J :=
  ⟨d.pt s x, d.pt s (x-v), d.half s x * d.half s (x-v),
    principal s a x (p • v)⟩

section
variable [Period]

def spot (s t : d.Chart) (g : d.Vec → ℝ) (p : ℝ) (a : d.Sym I J) (v x : d.Vec) :=
  (probe s p a v x).piece t g p a

lemma probe_error (s : d.Chart) (p : ℝ) (a : d.Sym I J) (v x : d.Vec) (X : d.Op I J) :
    (probe s p a v x).error p X = block s p X x (x-v) - principal s a x (p • v) := by
  simp only [probe, Sample.error, scaled, block, chartKernel]
  rw [smul_comm]

omit [Period] in
lemma probe_fits (s : d.Chart) (p : ℝ) (a : d.Sym I J) (v x : d.Vec) :
    (probe s p a v x).FitsTarget a := by
  simp only [probe, Sample.FitsTarget, principal]
  intro h
  unfold kernelIFT Page.chartSym
  simp [h]

end

section
variable [HPeriod] [LocalGeoAPI]

omit [LocalGeoAPI] in
lemma tube_amp (h : Tube b s t x) (g : Hy (d.Vec → ℝ)) :
    Ev (d.weight t g (d.pt s x) = g (through s t x)) := by
  filter_upwards [h.center.valid] with _ hx
  rw [d.weight_def, ite_eq_left hx]
  rfl

lemma model_diag (h : Tube b s t x) (g : Hy (d.Vec → ℝ)) (a : Hy (d.Sym I J)) (z : Hy d.Vec) :
    Ev (model s t g (kernelIFT (a (d.pt s x))) z (0,x) =
      (d.weight t g (d.pt s x))^2 • principal s a x z) := by
  filter_upwards [axis_diag h z, tube_amp h g] with _ e w
  simp only [model, sub_zero, headAmp, tailAmp, e, frameArg_apply,
    principal_eq, w, smul_smul]
  congr 1
  have hp := d.half_pos t (through s t x)
  field_simp

lemma model_shift (h : Tube b s t x) (hv : Tiny b v) (p : Hy ℝ) (g : Hy (d.Vec → ℝ))
    (f : Hy (d.Vec → Matrix J I ℂ)) :
    Ev (model s t g (kernelIFT f) (p • v) (v,x) =
      (tailAmp s t g x * tailAmp s t g (x-v)) •
      kernelIFT (roll t (through s t x) f) (p • (through s t x - through s t (x-v)))) := by
  filter_upwards [axis_disp h hv p] with _ e
  simp only [model, e, frameArg_apply, roll_eq, smul_smul]
  congr 1
  have hp := d.half_pos t (through s t x)
  unfold headAmp tailAmp
  field_simp

lemma spot_error (h : Tube b s t x) (hv : Tiny b v)
    (ha : Wash b A (n+16) a) (hg : Bump b 1 g) (hp : Ev (1 ≤ p)) :
    ‖spot s t g p a v x - remainder s t g p v (kernelIFT (a (d.pt s x))) x‖ ≲[b]
      A / p^2 * dust n (p*‖v‖) := by
  have hy := h.sub hv
  let f : Hy (d.Vec → Matrix J I ℂ) := roll t (through s t x) (a (d.pt s x))
  have hf : Fleet b A (n+16) f := roll_fleet (ha _) h.center.wide t
  let w : Hy d.Vec := through s t x - through s t (x-v)
  have hw : Ev (‖w‖ ≤ 25/32) := wide_gap h.center.wide hy.center.wide
  have e := weave_error hf (dim_le d) hp (by norm_num) hw
  refine (b_congr ?_ (b_smul (c := tailAmp s t g x * tailAmp s t g (x-v)) .rfl e)).trans ?_
  · filter_upwards [model_diag h g a (p • v), model_shift h hv p g (a (d.pt s x)),
        tube_amp h g, tube_amp hy g] with _ e u hx hy
    simp only [spot, probe, Sample.piece, remainder, chip_eq, smul_smul, u, e,
      sub_sub_sub_cancel_right, smul_sub, hx, hy, f, w, through]
    congr 2
    unfold tailAmp through
    ring
  · have l {x : Hy d.Vec} (h : Tube b s t x) : tailAmp s t g x ≲[b] 1 := by
      have l := ((amp_jet h hg).2 0).val
      simp only [Real.norm_eq_abs] at l
      ugrow [l]
    have wgt : 1 + p*‖v‖ ≲[b] p := by unfold Tiny at hv; ugrow [hv,hp]
    simp only [pow_add, dust]
    aprice [wgt.pow n, hp, l h, l hy]

omit [HPeriod] [LocalGeoAPI] in
lemma Link.close {δ B : Hy ℝ} {x y : Hy (Bool → E)} (h : Link b k δ A y)
    (g : ∀ i, ‖x i - y i‖ ≲[b] B) (f : B ≲[b] A) (f' : B ≲[b] A * δ) :
    Link b k δ A x :=
  ((Link.tight g f (fun _ => f')).add h).congr (fun _ => .of_forall (sub_add_cancel ..))

lemma spot_tube (ha : Profile d b A r (n+16) k a) (hg : Bump b 1 g) (hs : SnapRange b p r)
    {x : Hy (Bool → d.Vec)} (hv : Tiny b v)
    (hw : Close b (x false) (x true)) (hx : Tube b s t (x false))
    {w : Hy d.Vec} (h : Ev (x true - x false = w)) :
    Link b k (tilt p r w) (A * (r/p) * dust n (p*‖v‖))
      (fun i => spot s t g p a v (x i)) := by
  have u := (panel (ha.lower (by omega)) s).transform_panel (n := n+3) hs.hr (dim_le d)
  unfold transform at u
  have rem := remainder_link hs hv hg u hw hx h
  have tx : ∀ i, Tube b s t (x i) := Bool.rec hx (hx.move hw)
  exact rem.close (fun i => spot_error (tx i) hv ha.fleet hg hs.hp)
    (by ugrow [hs.hp, hs.hr]) (by ugrow [hs.hp, hs.hr, tilt_small b hs.hp r w])

variable [BaseAPI]

lemma spot_vanish (hg : Bump b 1 g) (qx : Quarter x) (hx : ¬ Tube b s t x) :
    Ev (spot s t g p a v x = 0) := by
  have g : Ev (d.weight t g (d.pt s x) = 0) := by
    by_contra hn
    exact hx (tube_weight hg qx (ev_not.mpr hn))
  exact g.mono (fun e => Sample.piece_zero _ e)

lemma spot_bound (ha : Profile d b A r (n+16) k a) (hg : Bump b 1 g) (hp : Ev (1 ≤ p))
    (s t : Hy d.Chart) (hx : Wide x) (hy : Wide (x-v)) :
    ‖spot s t g p a v x‖ ≲[b] A * dust n (p*‖v‖) := by
  simp only [spot, Sample.piece, probe]
  apply b_sub
  · refine (b_smul .rfl (chip_bound ha.fleet hg hp t _ _)).trans ?_
    have g := (dust_pt b n hp s hx hy).1
    simp only [sub_sub_cancel] at g
    ugrow [g, half_bound b s hx, half_bound b s hy]
  · have f := fleet_val (principal_fleet (ha.lower (show n+8 ≤ n+16 by omega)) s hx)
      (p • v)
    exact (b_smul .rfl f).trans (by ugrow [weight_bound hg t (d.pt s x), dust_scale b n hp v])

variable {x : Hy (Bool → d.Vec)} {w : Hy d.Vec}

lemma spot_close (ha : Profile d b A r (n+18) k a) (hg : Bump b 1 g)
    (hs : SnapRange b p r) (s t : Hy d.Chart)
    (hx : ∀ i, Quarter (x i)) (hy : ∀ i, Quarter (x i - v))
    (h : Ev (x true - x false = w)) (hw : Close b (x false) (x true)) :
    Link b k (tilt p r w) (A * (r/p) * dust n (p*‖v‖))
      (fun i => spot s t g p a v (x i)) := by
  by_cases far : 1 ≲[b] ‖v‖
  · have d : A * dust (n+2) (p*‖v‖) ≲[b] A * (r/p)^2 * dust n (p*‖v‖) :=
      dust_spend (j := 2) (pnn hs.hp v) le_rfl (by ugrow [far,hs.hp,hs.hr])
    exact Link.tight (fun i => spot_bound (n := n+2) ha hg hs.hp s t
        (quarter_wide (hx i)) (quarter_wide (hy i)))
      (by ugrow [d, err_small hs]) (fun _ => by ugrow [d, tilt_small b hs.hp r w])
  · by_cases c : Tube b s t (x false)
    · exact spot_tube (ha.lower (by omega)) hg hs far hw c h
    · have f : ∀ i, ¬ Tube b s t (x i) := Bool.rec c (fun g => c (g.move hw.symm))
      exact Link.zero' fun i => spot_vanish hg (hx i) (f i)

lemma spot_link (ha : Profile d b A r (n+18) k a) (hg : Bump b 1 g)
    (hs : SnapRange b p r) (s t : Hy d.Chart)
    (hx : ∀ i, Quarter (x i)) (hy : ∀ i, Quarter (x i - v))
    (h : Ev (x true - x false = w)) :
    Link b k (tilt p r w) (A * (r/p) * dust n (p*‖v‖))
      (fun i => spot s t g p a v (x i)) := by
  by_cases far : 1 ≲[b] ‖x true - x false‖
  · refine Link.tight ?_ .rfl ?_
    · intro i
      exact (spot_close (x := fun _ => x i) ha hg hs s t (fun _ => hx i) (fun _ => hy i)
        (.of_forall (sub_self _)) (Close.refl b _)).val true
    · intro _
      ugrow [tilt_cost b hs.hp r w, far.trans (norm_ev b h), hs.hr]
  · exact spot_close ha hg hs s t hx hy h (Close.symm far)

lemma reduce_pair (e : Ev (Reduce g p X a))
    (ha : Profile d b A r (n+18) k a) (hg : Bump b 1 g)
    (hs : SnapRange b p r) (s : Hy d.Chart)
    {y : Hy (Bool → d.Vec)} (h : Pair (1/4) w v x y) :
    Link b k (tilt p r w) (A * (r/p) * dust n (p*‖v‖))
      (fun i => block s p X (x i) (y i) - principal s a (x i) (p • v)) := by
  have hy (i) : Quarter (x i - v) := by
    filter_upwards [h.disp i, h.right.norm i] with _ d hi
    rwa [← d, sub_sub_cancel]
  have l (t : Hy d.Chart) := spot_link ha hg hs s t h.left.norm hy h.left.shift
  let u : Hy (Bool → Sample d I J) := fun i => probe s p a v (x i)
  have f (i) : Ev ((u i).FitsTarget a) := .of_forall (probe_fits _ _ _ _ _)
  have ll : Link b k (tilt p r w) (A * (r/p) * dust n (p*‖v‖))
      (fun i => (u i).error p X) :=
    ⟨fun i => reduce_val e (f i) (fun t => (l t).val i),
     fun hk => reduce_gap e (f true) (f false) (fun t => (l t).gap hk)⟩
  refine ll.congr fun i => ?_
  filter_upwards [h.disp i] with _ d
  simp only [u, probe_error, ← d, sub_sub_cancel]

lemma reduce_snap (e : Ev (Reduce g p X a))
    (ha : Profile d b A r (n+18) k a) (hg : Bump b 1 g) (hs : SnapRange b p r) :
    Snap d b A p r n k X a := by
  refine linked (reduce_swift e (thin ha.fleet (by omega)) hg hs.hp)
    (ha.lower (by omega)) ?_
  intro s c hc _ _ _ _ h
  exact reduce_pair e ha hg hs s (h.widen (hc.le.trans (by norm_num)))

end

/-! ## Quantization theorem -/

section
variable [HPeriod] [LocalGeoAPI] [KernelAPI]

lemma decay_profile (ha : Profile d b A r n k a) (hn : 5 ≤ n) (hp : Ev (1 ≤ p)) :
    Ev (CellDecay d (full p a)) :=
  decay ha.fleet hn ((continuous_per ha).mono And.left) ((continuous_per ha).mono And.right) hp

lemma quant_entry (ha : Profile d b A r n k a) (hn : 5 ≤ n) (hp : Ev (1 ≤ p)) :
    Ev (∀ j i, (∀ x ξ, a x ξ j i = 0) → (snapQuant d p a).entry j i = 0) :=
  (decay_profile ha hn hp).mono fun h => mesh_entry h

variable [BaseAPI]

lemma snap_of_chip (ha : Profile d b A r (n+64) k a) (hs : SnapRange b p r)
    (t : Hy d.Chart) (hm : Ev (∀ x, d.weight t meshCap x ≠ 1 → a x = 0)) :
    let K : Hy (d.M → d.M → Matrix J I ℂ) :=
      cellKernel d t meshCap meshCap (full p a)
    Snap d b A p r n k (kernelOp d K) a ∧ Ev (kernel d (kernelOp d K) = K) := by
  have f := ((decay_profile ha (by omega) hs.hp).and hm).mono fun g => cell_reduce g.1 g.2
  exact ⟨reduce_snap (f.mono And.left) (ha.lower (by omega)) (bump_meshCap b) hs,
    f.mono And.right⟩

variable [PaneAPI]

lemma swift_quant (ha : Wash b A (n+32) a) (hc : Ev (Continuous (Function.uncurry a)))
    (he : Ev (d.Per a)) (hp : Ev (1 ≤ p)) :
    Swift d b A p n (snapQuant d p a) :=
  reduce_swift ((decay ha (by omega) hc he hp).mono mesh_reduce)
    (thin ha (by omega)) (d.bump_mesh b) hp

lemma snap_quant (ha : Profile d b A r (n+18) k a) (hs : SnapRange b p r) :
    Snap d b A p r n k (snapQuant d p a) a :=
  reduce_snap ((decay_profile ha (by omega) hs.hp).mono mesh_reduce) ha (d.bump_mesh b) hs

end

lemma quantAPI [BaseAPI] [PaneAPI] [LocalGeoAPI] [KernelAPI] : SnapAPI.Quant where
  quant ha := snap_quant (ha.lower (by omega))
  swift_quant := swift_quant
  quant_entry := quant_entry
  of_cell := snap_of_chip

/-! ## Frozen approximation for general Snap operators

For this we also want the leading estimate on the larger
1/4 cube. We already know it for our quantization. Subtracting
this model, we have zero principal symbol, hence a global
kernel gain, enough even for this larger test.
-/

section
variable [HPeriod] [LocalGeoAPI] [KernelAPI]

lemma torus_summable (ha : Profile d b A r n k a) (hp : Ev (1 ≤ p)) (hn : 5 ≤ n) :
    Ev (∀ s y z, Summable (fun j => osc j z • d.chartSym s a y (p⁻¹ • freq j))) := by
  filter_upwards [decay_profile ha hn hp] with _ h s y z
  simp only [Page.chartSym, Matrix.mulVec_smul]
  exact h.summable s (d.pt s y) y z

variable [BaseAPI] [PaneAPI]

lemma quant_quarter (ha : Profile d b A r (n+18) k a) (hs : SnapRange b p r)
    (s : Hy d.Chart) (hx : Quarter x) (hy : Quarter y) :
    ‖block s p (snapQuant d p a) x y - principal s a x (p • (x-y))‖ ≲[b]
      A * (r/p) * dust n (p*‖x-y‖) := by
  have i := (decay_profile ha (by omega) hs.hp).mono mesh_reduce
  have h : Pair (1/4) 0 (x-y) (fun _ => x) (fun _ => y) :=
    ⟨⟨fun _ => hx,.of_forall (sub_self _)⟩,
     ⟨fun _ => hy,.of_forall (sub_self _)⟩, fun _ => .of_forall rfl⟩
  exact (reduce_pair i ha (d.bump_mesh b) hs s h).val true

lemma snap_quarter (h : Snap d b A p r (n+23) k X a) (hs : SnapRange b p r)
    (s : Hy d.Chart) (hx : Quarter x) (hy : Quarter y) :
    ‖block s p X x y - principal s a x (p • (x-y))‖ ≲[b]
      A * (r/p) * dust n (p*‖x-y‖) := by
  have g := snap_sub (snap_lower h hs.hp (by omega)) (snap_quant (n := n+5) h.profile hs)
    (by omega)
  have w := snap_gain (n := n)
    (snap_congr g (.of_forall rfl) (.of_forall (sub_self _))) hs (by omega)
  exact b_congr (.of_forall (by intro; rw [block_sub, sub_add_sub_cancel]))
    (b_add (block_bound w hs.hp s (quarter_wide hx) (quarter_wide hy))
      (quant_quarter (h.profile.lower (by omega)) hs s hx hy))

lemma torus_normed (h : Snap d b A p r (n+23) k X a) (hs : SnapRange b p r)
    (s : Hy d.Chart) (hx : Quarter x) (hy : Quarter y) (hz : Quarter z) :
    ‖block s p X x z - weave p (d.chartSym s a y) (x-z)‖ ≲[b]
      A * (r/p + r*‖x-y‖) * dust n (p*‖x-z‖) := by
  have g := snap_quarter h hs s hx hz
  have xw := quarter_wide hx
  have yw := quarter_wide hy
  have l := fleet_val
    ((principal_panel (n := n) (h.profile.lower (by omega)) hs.hr s).lip xw yw) (p • (x-z))
  have f : Fleet b A (n+16) (d.chartSym s a y) :=
    (chart_fleet h.profile s yw).lower (by omega)
  have gap := wide_gap xw (quarter_wide hz)
  have j : ‖weave p (d.chartSym s a y) (x-z) - principal s a y (p • (x-z))‖ ≲[b]
      A/p^(n+8) := by
    unfold principal; exact weave_error f (dim_le d) hs.hp (by norm_num) gap
  refine b_congr ?_ (b_sub (b_add (g.trans ?_) (l.trans ?_)) (j.trans ?_))
  · exact .of_forall (by intro; rw [Pi.sub_apply, sub_add_sub_cancel, sub_sub_sub_cancel_right])
  · ugrow [hs.hp,hs.hr]
  · ugrow [hs.hp,hs.hr,dust_scale b n hs.hp (x-z)]
  · have w : 1 + p*‖x-z‖ ≲[b] p := by ugrow [gap,hs.hp]
    simp only [pow_add, dust]
    aprice [w.pow n,hs.hp,hs.hr]

lemma snap_torus (h : Snap d b A p r (n+64) k X a) (hs : SnapRange b p r)
    (s : Hy d.Chart) (x y z : Hy d.Vec)
    (hx : Quarter x) (hy : Quarter y) (hz : Quarter z) :
    ‖chartKernel d s X x z -
      ∑' j, osc j (x-z) • d.chartSym s a y (p⁻¹ • freq j)‖ ≲[b]
      A * (r/p + r * ‖x-y‖) * p ^ d.dim / (1 + p * ‖x-z‖)^n := by
  have g := torus_normed (n := n) (snap_lower h hs.hp (by omega)) hs s hx hy hz
  simp only [block, weave, ← smul_sub, norm_smul, Real.norm_eq_abs, dust] at g
  have pp : Ev (0 < p^d.dim) := hs.ppos.mono fun g => pow_pos g _
  ugrow [g, pp]

end

/-! ## Exponential coordinates

We transfer the leading estimate to exponential steps. Geometric
input:

1. Densities bounded, Lipschitz approximation at 0.
2. Distance lower bound on the exponential ball (and its counterpart
   for the time interval).
3. Linearization of chart coordinates of a short step
   (`step_coords`).

Thus for short steps, in the leading profile we can match the argument
up to quadratic error; the cost of doing so is controlled by
`fleet_tiny`. For large steps only tail estimates are needed.
-/

lemma sinc_gap {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.sinc x ≤ 2 * x := by
  rcases hx.eq_or_lt with e | g
  · simp [← e]
  rcases le_total x 1 with h|h
  · rw [sub_le_comm, Real.sinc_of_ne_zero g.ne', le_div_iff₀ g]
    have f := (abs_le.mp (Real.sin_bound (x := x) (by rwa [abs_of_nonneg hx]))).1
    rw [abs_of_nonneg hx] at f
    rarith [f, pow_le_pow_of_le_one hx h (show 2 ≤ 5 by decide),
      pow_le_pow_of_le_one hx h (show 2 ≤ 3 by decide), sq_nonneg x]
  · rarith [h, Real.neg_one_le_sinc x]

lemma rad_three (v : V 3) : rad v ≤ 2 * ‖v‖ :=
  (rad_le _).trans (mul_le_mul_of_nonneg_right
    (by rw [Real.sqrt_le_iff]; norm_num) (norm_nonneg _))

lemma spatial_density (v : V 3) :
    |Page.spatialDensity v| ≤ 1 ∧ |Page.spatialDensity v - 1| ≤ 8*‖v‖ := by
  rw [Page.spatialDensity]
  split
  · have h := Real.abs_sinc_le_one (rad v)
    have f := sq_le_sq.mpr (h.trans (le_abs_self _))
    rw [one_pow] at f
    refine ⟨(abs_of_nonneg (sq_nonneg _)).le.trans f, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr f)]
    rarith [sinc_gap (rad_nonneg v), rad_three v, sq_nonneg (Real.sinc (rad v)-1)]
  · rename_i h
    refine ⟨by norm_num, ?_⟩
    rw [zero_sub, abs_neg, abs_one]
    rarith [not_lt.mp h, Real.two_le_pi, rad_three v]

lemma space_norm (v : V 4) : ‖space v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => norm_le_pi_norm v i.succ

lemma norm_split {R : ℝ} {v : V 4} (h : |v 0| ≤ R) (g : ‖space v‖ ≤ R) : ‖v‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans g)).mpr
    (Fin.cases h (fun i => (norm_le_pi_norm (space v) i).trans g))

lemma density [Period] (v : d.Vec) :
    |d.density v| ≤ 1 ∧ |d.density v - 1| ≤ 8*‖v‖ := by
  cases d
  · exact spatial_density v
  simp only [Page.density]
  split
  · have h := spatial_density (space v)
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left (space_norm v) (by norm_num))⟩
  · rename_i h
    refine ⟨by norm_num, ?_⟩
    rw [zero_sub, abs_neg, abs_one]
    rarith [not_lt.mp h, show |v 0| ≤ ‖v‖ from norm_le_pi_norm v 0, four_le_len]

lemma spatial_step_le {v : V 3} (hv : Page.spatialDensity v ≠ 0) (x : S3) :
    ‖v‖ ≤ 4 * dist x (S3.exp v * x) := by
  have g : rad v < Real.pi := by_contra fun h => hv (ite_eq_right h)
  have c := S3.chord_right (S3.exp v) 1 x
  rw [one_mul, S3.val_one] at c
  have f := (S3.chord_exp_ge v g.le).trans (c.ge.trans (rad_le _))
  rw [show Real.sqrt (4:ℕ) = 2 from Real.sqrt_eq_cases.mpr (Or.inl ⟨by norm_num,by norm_num⟩)] at f
  rw [dist_comm]
  change ‖v‖ ≤ 4 * ‖(S3.exp v * x).1 - x.1‖
  rarith [f, norm_le_rad v]

lemma step_le [Period] {v : d.Vec} (hv : d.density v ≠ 0) (x : d.M) :
    ‖v‖ ≤ 4 * d.cdist x (d.step v x) := by
  cases d
  · exact spatial_step_le hv x
  simp only [Page.density] at hv
  split at hv
  · rename_i h
    simp only [Page.cdist, cdist, Page.step]
    apply norm_split
    · rw [arc_comm, arc, add_sub_cancel_left, fold_self h]
      exact le_trans (le_max_left _ _) (le_mul_of_one_le_left
        ((abs_nonneg _).trans (le_max_left _ _)) (by norm_num))
    · exact (spatial_step_le hv x.2).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  · exact False.elim (hv rfl)

lemma im_exp (v : V 3) :
    ‖imQ (S3.exp v).1 - v‖ ≤ 4 * ‖v‖^2 := by
  change ‖S3.xyz _ - v‖ ≤ _
  rw [S3.xyz_exp, show Real.sinc (rad v) • v - v = (Real.sinc (rad v) - 1) • v by
    rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
  have g : |Real.sinc (rad v) - 1| ≤ 4 * ‖v‖ := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sinc_le_one _))]
    rarith [sinc_gap (rad_nonneg v), rad_three v]
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right g (norm_nonneg _)

lemma exp_dist_le (v : V 3) :
    dist (S3.exp v) 1 ≤ 2 * ‖v‖ :=
  le_trans (show dist _ _ ≤ rad ((S3.exp v).1 - oneQ) from norm_le_rad _)
    ((S3.chord_exp_le v).trans (rad_three v))

lemma spatial_coords [LocalGeoAPI] (s : Hy SPatch) {x v : Hy (V 3)}
    (hx : Wide x) (hv : Tiny b v) :
    ∃ y : Hy (V 3), Ev (s.pt y = S3.exp v * s.pt x) ∧
      ‖(s.cot x)ᵀ *ᵥ (y-x) - v‖ ≲[b] ‖v‖^2 := by
  obtain ⟨C,_,ε,hε,h⟩ := SPatch.loc_mul
  have e : Ev (dist (S3.exp v) 1 ≤ 2*‖v‖) := .of_forall (exp_dist_le v)
  have a : Ev (dist (S3.exp v) 1 ≤ ε) := by
    by_contra f
    apply hv
    ugrow [ev_not.mpr f,hε,e]
  have f := (hx.and a).mono fun g => h s x g.1 _ g.2
  refine ⟨_, f.mono (fun g => s.pt_loc g.1), ?_⟩
  have n : Ev (0 ≤ dist (S3.exp v) 1) := .of_forall dist_nonneg
  exact b_congr (.of_forall (sub_add_sub_cancel ..).symm) (b_add
    ((b_le (f.mono And.right)).trans (by ugrow [e,n]))
    ((b_le (.of_forall (im_exp v))).trans (by ugrow [])))

lemma cyl_frame (s : Patch) (x z : V 4) :
    (s.cot x)ᵀ *ᵥ z =
      vecT (8 * z 0) ((s.sp.cot (space x))ᵀ *ᵥ space z) := by
  funext i
  simp only [Matrix.mulVec, Patch.cot, Patch.block]
  rw [dotProduct, Fin.sum_univ_succ]
  cases i using Fin.cases <;>
    simp only [Matrix.transpose_apply, Matrix.of_apply, vecT_zero, vecT_succ,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rfl

lemma cyl_frame_gap (s : Patch) (x v : V 4) (w : V 3) :
    ‖(s.cot x)ᵀ *ᵥ (vecT (x 0 + v 0 / 8) w - x) - v‖ ≤
      ‖(s.sp.cot (space x))ᵀ *ᵥ (w-space x) - space v‖ := by
  have f (u z : V 4) : space (u-z) = space u - space z := rfl
  rw [cyl_frame, f, space_vecT]
  apply norm_split
  · rw [Pi.sub_apply, vecT_zero, Pi.sub_apply, vecT_zero, add_sub_cancel_left,
      mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0), sub_self, abs_zero]
    exact norm_nonneg _
  · rw [f, space_vecT]

lemma step_coords [LocalGeoAPI] (s : Hy d.Chart) (hx : Wide x) (hv : Tiny b v) :
    ∃ y : Hy d.Vec, Ev (d.pt s y = d.step v (d.pt s x)) ∧
      ‖frameArg s x (y-x) - v‖ ≲[b] ‖v‖^2 := by
  cases d
  · exact spatial_coords s hx hv
  change Hy Patch at s
  have f : ‖space v‖ ≲[b] ‖v‖ := b_le (.of_forall (space_norm _))
  have hx' : Wide (space x) := hx.mono fun h => (space_norm _).trans h
  obtain ⟨w,e,h⟩ := spatial_coords s.sp hx' (show Tiny b (space v)
    from fun g => hv (g.trans f))
  refine ⟨vecT (x 0 + v 0 / 8) w, ?_,
    (b_le (.of_forall (cyl_frame_gap s x v w))).trans (h.trans (f.pow 2))⟩
  filter_upwards [e] with _ g
  simp only [Page.pt, Patch.pt, Page.step, space_vecT, vecT_zero, g]
  congr 1
  ring

lemma tiny_compare {v w : Hy E} (hv : Tiny b v) (g : ‖w-v‖ ≲[b] ‖v‖^2) :
    ‖w‖ ≐[b] ‖v‖ := by
  have i : Ev (‖w‖ ≤ ‖w-v‖ + ‖v‖) := .of_forall (norm_le_norm_sub_add ..)
  have j : Ev (‖v‖ ≤ ‖w-v‖ + ‖w‖) := .of_forall (by
    intro; rw [norm_sub_rev]; exact norm_le_norm_sub_add ..)
  unfold Tiny at hv
  constructor
  · ugrow [i,g,hv]
  · ugrow [j,g,hv]

lemma fleet_tiny [NormedSpace ℝ E] {f : Hy (V m → E)}
    (hf : Fleet b A (n+2) f) (hs : SnapRange b p r)
    {v w : Hy (V m)} (hv : Tiny b v) (g : ‖w-v‖ ≲[b] ‖v‖^2) :
    ‖f (-(p • w)) - f (-(p • v))‖ ≲[b]
      A * (r/p) * dust n (p*‖v‖) := by
  have h := fleet_lip hf (by omega) (-(p • w)) (-(p • v))
  simp only [norm_neg, ← neg_sub', ← smul_sub, norm_smul, Real.norm_eq_abs] at h
  have nv := pnn hs.hp v
  have i : dust (n+2) (min (|p| * ‖w‖) (|p| * ‖v‖)) ≲[b] dust (n+2) (p*‖v‖) :=
    dust_mono (.of_forall (by intro; positivity)) nv (by aprice [tiny_compare hv g]) le_rfl
  apply h.trans
  have s : A * (|p| * ‖w-v‖) * dust (n+2) (p*‖v‖) ≲[b]
      A * (r/p) * dust n (p*‖v‖) :=
    dust_spend (j := 2) nv le_rfl (by ugrow [hs.hp,hs.hr,g])
  unfold dust at *
  ugrow [i,s]

lemma to_quarter {x y : Hy (V m)} (hx : Ev (‖x‖ ≤ 1/16)) (h : Close b y x) :
    Quarter y := by
  have g : Ev (‖y-x‖ ≤ 1/8) := by
    by_contra f
    apply h
    ugrow [ev_not.mpr f]
  exact (hx.and g).mono fun e => (norm_le_norm_sub_add y x).trans
    ((add_le_add e.2 e.1).trans (by norm_num))

section
variable [HPeriod]

lemma density_bound (b : Budget) (v : Hy d.Vec) : d.density v ≲[b] 1 :=
  .of_abs_le (.of_forall ((density v).1.trans (le_abs_self _)))

lemma step_weight [LocalGeoAPI] (s : Hy d.Chart) (hx : Wide x) (hy : Wide y)
    (h : ‖y-x‖ ≲[b] ‖v‖) :
    d.density v * d.half s x ^ 2 - d.half s x * d.half s y ≲[b] ‖v‖ := by
  have m := mvt (fun _ hz => d.jet_half s b (wide_segment hx hy hz) 1)
  have i : Ev (|d.density v - 1| ≤ 8*‖v‖) := .of_forall (density v).2
  have f : Ev (d.density v * d.half s x ^ 2 - d.half s x * d.half s y =
      (d.density v - 1)*d.half s x ^ 2 - d.half s x * (d.half s y - d.half s x)) :=
    .of_forall (by intro; ring)
  simp only [Real.norm_eq_abs] at m
  ugrow [m,h,i,f,half_bound b s hx]

lemma step_scaled [LocalGeoAPI] (h : Swift d b A p n X) (hp : Ev (1 ≤ p))
    (q : Hy d.M) (v : Hy d.Vec) :
    ‖d.density v • scaled p X q (d.step v q)‖ ≲[b] A * dust n (p*‖v‖) := by
  by_cases e : Ev (d.density v = 0)
  · exact b_zero' (e.mono fun g => by rw [g,zero_smul])
  have i : Ev (‖v‖ ≤ 4*d.cdist q (d.step v q)) :=
    (ev_not.mpr e).mono fun g => step_le g q
  have c : Ev (0 ≤ d.cdist q (d.step v q)) := .of_forall (d.cdist_nonneg ..)
  have f : dust n (p*d.cdist q (d.step v q)) ≲[b] dust n (p*‖v‖) :=
    dust_mono ((hp.and c).mono fun g => mul_nonneg (zero_le_one.trans g.1) g.2)
      (pnn hp v) (by ugrow [hp,i,c]) le_rfl
  simp only [scaled, norm_smul, Real.norm_eq_abs]
  unfold dust at *
  ugrow [h.bound q (d.step v q), f, density_bound b v]

end

lemma step_identity [Period] [LocalGeoAPI]
    (s : d.Chart) (X : d.Op I J) (a : d.Sym I J) (p : ℝ)
    (x y v : d.Vec) :
    let q := d.pt s x
    let f := kernelIFT (a q)
    let w := frameArg s x (y-x)
    (d.half s x * d.half s y) •
      (d.density v • scaled p X q (d.pt s y) - f (-(p • v))) =
    d.density v • ((block s p X x y - principal s a x (p • (x-y))) +
      d.half s x ^ 2 • (f (-(p • w)) - f (-(p • v)))) +
    (d.density v * d.half s x ^ 2 - d.half s x * d.half s y) • f (-(p • v)) := by
  intro q f w
  have e : principal s a x (p • (x-y)) = d.half s x ^ 2 • f (-(p • w)) := by
    rw [principal_eq, ← frameArg_apply, map_smul, ← neg_sub y x, map_neg, smul_neg]
  have g : block s p X x y = (d.half s x * d.half s y) • scaled p X q (d.pt s y) :=
    by rw [block, chartKernel, smul_comm]; rfl
  rw [e,g, smul_sub _ (f _) _, sub_add_sub_cancel, smul_sub, smul_sub, sub_smul,
    mul_smul (d.density v), sub_add_sub_cancel, smul_comm _ (d.density v)]

section
variable [HPeriod] [LocalGeoAPI] [BaseAPI] [PaneAPI] [KernelAPI]

lemma step_near (h : Snap d b A p r (n+23) k X a) (hs : SnapRange b p r)
    (s : Hy d.Chart) (hx : Ev (‖x‖ ≤ 1/16)) (hv : Tiny b v) :
    ‖d.density v • scaled p X (d.pt s x) (d.step v (d.pt s x)) -
      kernelIFT (a (d.pt s x)) (-(p • v))‖ ≲[b] A * (r/p) * dust n (p*‖v‖) := by
  have xq : Quarter x := hx.mono fun g => g.trans (by norm_num)
  have xw := quarter_wide xq
  obtain ⟨y,e,g⟩ := step_coords s xw hv
  have t := tiny_compare hv g
  have f := frameArg_tempered b s xw
  have hi := (f.lower (y-x)).trans t.1
  have lo : ‖v‖ ≲[b] ‖x-y‖ := by
    have i : Ev (‖x-y‖ = ‖y-x‖) := .of_forall (norm_sub_rev _ _)
    exact t.2.trans ((b_apply f.upper .rfl).trans (by ugrow [i]))
  have yq := to_quarter hx (show Close b y x from fun j => hv (j.trans hi))
  have yw := quarter_wide yq
  have xh := half_bound b s xw
  have yh := half_bound b s yw
  have n0 := pnn hs.hp v
  have d0 : dust n (p*‖x-y‖) ≲[b] dust n (p*‖v‖) :=
    dust_mono (pnn hs.hp (x-y)) n0 (by ugrow [hs.hp,lo]) le_rfl
  have c := (snap_quarter h hs s xq yq).trans (.mul .rfl d0)
  have hf := fleet_ift (n := n+2)
    ((h.profile.fleet (d.pt s x)).lower (by omega)) (dim_le d)
  suffices k' : ‖(d.half s x * d.half s y) •
      (d.density v • scaled p X (d.pt s x) (d.step v (d.pt s x)) -
        kernelIFT (a (d.pt s x)) (-(p • v)))‖ ≲[b] A * (r/p) * dust n (p*‖v‖) by
    simp only [norm_smul, Real.norm_eq_abs] at k'
    ugrow [xh,yh,k']
  refine b_congr ?_ (b_add
    ((b_smul (density_bound b v) (b_add c
      ((b_smul (xh.1.pow 2) (fleet_tiny hf hs hv g)).trans (by ugrow [])))).trans (by ugrow []))
    ((b_smul (step_weight s xw yw hi) (fleet_val hf (-(p • v)))).trans ?_))
  · filter_upwards [e] with _ e
    rw [← e]
    exact step_identity ..
  · have pay : (‖v‖*A)*dust (n+2) (p*‖v‖) ≲[b] A * (r/p) * dust n (p*‖v‖) :=
      dust_spend (j := 2) n0 le_rfl (by ugrow [hs.hp,hs.hr])
    simp only [norm_neg]
    ugrow [pay,dust_scale b (n+2) hs.hp v]

lemma step_all (h : Snap d b A p r (n+23) k X a) (hs : SnapRange b p r)
    (q : Hy d.M) (v : Hy d.Vec) :
    ‖d.density v • scaled p X q (d.step v q) - kernelIFT (a q) (-(p • v))‖ ≲[b]
      A * (r/p) * dust n (p*‖v‖) := by
  by_cases far : 1 ≲[b] ‖v‖
  · have s := step_scaled (snap_lower (n' := n+1) h hs.hp (by omega)).swift hs.hp q v
    have f := fleet_ift (n := n+1) ((h.profile.fleet q).lower (by omega)) (dim_le d)
    exact (b_sub s ((fleet_val f (-(p • v))).trans (.mul .rfl
      (by simp only [norm_neg]; exact (dust_scale b _ hs.hp v).1)))).trans
      (dust_spend (j := 1) (pnn hs.hp v) le_rfl (by ugrow [far,hs.hp,hs.hr]))
  · obtain ⟨s,x,hx,e⟩ := cover q
    refine b_congr ?_ (step_near h hs s hx far)
    filter_upwards [e] with _ e
    rw [e]

lemma snap_step (h : Snap d b A p r (n+64) k X a) (hs : SnapRange b p r)
    (x : Hy d.M) (z : Hy d.Vec) :
    ‖stepKernel d p X x z - kernelIFT (a x) z‖ ≲[b]
      A * (r/p) / (1 + ‖z‖)^n := by
  have f := step_all (n := n) (snap_lower h hs.hp (by omega)) hs x (-(p⁻¹ • z))
  refine b_congr ?_ (f.trans (.of_ev_eq ?_))
  · filter_upwards [hs.ppos] with _ hp
    rw [stepKernel, scaled, smul_neg, smul_inv_smul₀ hp.ne', neg_neg,
      smul_smul, div_eq_mul_inv]
  · filter_upwards [hs.ppos] with _ hp
    rw [dust, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hp.le,
      mul_inv_cancel_left₀ hp.ne']
    rfl

end

lemma approxAPI [BaseAPI] [PaneAPI] [LocalGeoAPI] [KernelAPI] : SnapAPI.Approx where
  step := snap_step
  torus := snap_torus
  torus_summable := torus_summable

/-- The single-scale calculus. -/
theorem makeSnap [BaseAPI] [PaneAPI] [LocalGeoAPI] [KernelAPI] [SymbolAlg] : SnapAPI where
  fourier := fourierAPI
  profiles := profilesAPI
  profileKernels := kernelsAPI
  basic := basicAPI
  gain := gainAPI
  ops := opsAPI
  comm := commAPI
  quant := quantAPI
  approx := approxAPI

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Single.makeSnap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single
