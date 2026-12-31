module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Continuing the swap — reduction to grafting on a compact set

Compare PRS VI.C.2 (finite continuation after stopping), VI.G–H (regular resolution).
We can do replacement/restoration on any smaller lens and then continue over a *fixed*
finite stretch. It is just the baseline geometry we continue. Thus we can afford to
reset the gauge completely and even change the background tails; other parts of the
argument will handle emissions on the new baseline.

Here we specify the compact graft problem (`SmallGraft`), allowing empty inner region
so that we can also use it for smoothing right through a regular core. Then:

* reduce a general compact graft to one inside a small box;
* use it for continuing a swap and for the final smoothing, keeping track of low
  convergence and high regularity.

See `of_smallGraft` for the result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect.Graft

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter Cyl
open scoped Topology _root_.ContDiff

variable {B K H U J : Set (V 4)} {T : ℝ}

/-! ## Compact graft specification -/

@[expose] public section

def IsCap (K : Set (V 4)) : Prop := K = ∅ ∨ ∃ T, K = cap T

def box : Set (V 4) := {x | |x 0| < 0.01 ∧ rad (sp x) < 0.01}

/-- Work on `B \ H`: from a convergent proposal on a neighborhood of
its protected part, seek a sequence of solutions there. The proposal has high
regularity, even if converging only in the low order. High target `n` can be infinite. -/
structure Problem (m : ℕ) (n : ℕ∞ω) (B K H U J : Set (V 4))
    (g : Fabric) (f : ℕ → Fabric) : Prop where
  hm : 12 ≤ m
  mn : ↑m ≤ n
  hn : n ≤ ∞
  outer : IsCap B
  protectedCap : IsCap K
  kb : K ⊆ interior B
  hole : IsOpen H
  hk : closure H ⊆ interior K
  openU : IsOpen U
  openJ : IsOpen J
  inU : B \ H ⊆ U
  inJ : (B \ H) ∩ K ⊆ J
  ju : J ⊆ U
  ref : Clear (↑m + 64) g U
  temp : ∀ x ∈ frontier B ∪ frontier K, Tempered g x
  replacement : ∀ i, Clear (n + 64) (f i) J
  convergence : TendsCOn (↑m + 64) atTop f g J

def Solvable (m : ℕ) (n : ℕ∞ω) (B K H : Set (V 4)) (g : Fabric) (f : ℕ → Fabric) : Prop :=
  ∃ d : ℕ → Fabric, TendsCOn m atTop d g (B \ H) ∧
    ∀ᶠ i in atTop, Clear n (d i) (B \ H) ∧ EqOn (d i) (f i) ((B \ H) ∩ K)

def SmallGraft : Prop :=
  ∀ {m n B K H U J g f}, Problem m n B K H U J g f → B ⊆ box →
    Solvable m n B K H g f

theorem cap_shape : IsCap (cap T) := .inr ⟨T, rfl⟩

theorem IsCap.compact (h : IsCap K) : IsCompact K := by
  rcases h with rfl | ⟨_, rfl⟩
  · exact isCompact_empty
  · exact isCompact_cap

theorem filled_in : filled T ⊆ interior (cap T) :=
  interior_maximal filled_subset_cap isOpen_filled

theorem IsCap.rim_ne (h : IsCap K) {x : V 4} (hx : x ∈ frontier K) : x ≠ 0 := by
  rcases h with rfl | ⟨_, rfl⟩
  · simp at hx
  · rintro rfl
    exact hx.2 (filled_in zero_mem_filled)

theorem open_box : IsOpen box :=
  (isOpen_lt (continuous_apply _).abs continuous_const).inter
    (isOpen_lt (continuous_rad.comp (spCLM 3).continuous) continuous_const)

theorem IsCap.rimCompact (h : IsCap K) : IsCompact (frontier K) :=
  h.compact.of_isClosed_subset isClosed_frontier h.compact.isClosed.frontier_subset

theorem evTemp {g : Fabric} {f : ℕ → Fabric} {n : ℕ∞ω} (hK : IsCompact K)
    (h0 : ∀ x ∈ K, x ≠ 0) (hs : ∀ x ∈ K, Sliced (met g x))
    (ht : ∀ x ∈ K, Tempered g x) (hc : TendsCOn n atTop f g K) :
    ∀ᶠ i in atTop, ∀ x ∈ K, Tempered (f i) x :=
  hK.eventually_all fun x hx =>
    (ht x hx).eventually (h0 x hx) (hs x hx) tendsto_snd (hc x hx).tendsto

end

/-! ## Scaling -/

variable {m : ℕ} {n : ℕ∞ω} {g : Fabric} {f : ℕ → Fabric} {x : V 4}

open scoped Matrix.Norms.Elementwise in
theorem rescaleClear [CurvatureAPI] (h : Clear n g U) (hn : 2 ≤ n) (k : ℤ) :
    Clear n (g ∘ dy k) (dy k ⁻¹' U) := by
  refine ⟨fun _ hx => (h.cd _ hx).comp _ (contDiff_dy k).contDiffAt,
    fun _ hx => h.sliced _ hx, fun x hx => ?_⟩
  have hg : Coord.IsMetricAt 2 (met g) (dy k x) := by
    refine ⟨?_, .of_forall (met_symm g), (h.sliced _ hx).det_ne⟩
    exact EAlg.mat.contDiff.contDiffAt.comp _ ((h.cd _ hx).of_le hn)
  let a : ℝ := 2 ^ k
  have ha : a ≠ 0 := by unfold a; positivity
  have j (y : V 4) : jacmat (dy k) y = a • 1 := by
    let L := a • ContinuousLinearMap.id ℝ (V 4)
    change jacmat L y = _
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [jacmat_mulVec, L.fderiv, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have d : (jacmat (dy k) x).det ≠ 0 := by rw [j]; simp [ha]
  have p : Coord.pullback (dy k) (met g) = (a * a) • met (g ∘ dy k) := by
    funext y
    simp [Coord.pullback, pull, j, mul_smul, met]
  rw [← Coord.ricci_smul (mul_ne_zero ha ha), ← p,
    CurvatureAPI.ricci_pullback hg (contDiff_dy k).contDiffAt d,
    Coord.pullback, h.vac _ hx, pull, mul_zero, zero_mul]

theorem IsCap.pre (h : IsCap K) (k : ℤ) : IsCap (dy k ⁻¹' K) := by
  rcases h with rfl | ⟨T, rfl⟩
  · left; rfl
  · right; exact ⟨T - shift k, by ext; simpa using dy_mem_cap (T := T - shift k) k⟩

theorem rescaleLimit (h : TendsCOn n atTop f g U) (k : ℤ) :
    TendsCOn n atTop (fun i => f i ∘ dy k) (g ∘ dy k) (dy k ⁻¹' U) :=
  fun _ hx => (contDiff_dy k).contDiffAt.tendsCAt.andThen (h _ hx)

def zoom (k : ℤ) : V 4 ≃ₜ V 4 where
  toFun := dy k
  invFun := dy (-k)
  left_inv := dy_neg_dy k
  right_inv := dy_dy_neg k
  continuous_toFun := (contDiff_dy (m := ∞) _).continuous
  continuous_invFun := (contDiff_dy (m := ∞) _).continuous

theorem Problem.zoomed [CurvatureAPI] (h : Problem m n B K H U J g f) (k : ℤ) :
    Problem m n (zoom k ⁻¹' B) (zoom k ⁻¹' K) (zoom k ⁻¹' H)
      (zoom k ⁻¹' U) (zoom k ⁻¹' J) (g ∘ dy k) (fun i => f i ∘ dy k) where
  hm := h.hm
  mn := h.mn
  hn := h.hn
  outer := h.outer.pre k
  protectedCap := h.protectedCap.pre k
  kb := by
    rw [← Homeomorph.preimage_interior]; exact preimage_mono h.kb
  hole := h.hole.preimage (zoom k).continuous
  hk := by
    rw [← Homeomorph.preimage_closure, ← Homeomorph.preimage_interior]
    exact preimage_mono h.hk
  openU := h.openU.preimage (zoom k).continuous
  openJ := h.openJ.preimage (zoom k).continuous
  inU := preimage_mono h.inU
  inJ := preimage_mono h.inJ
  ju := preimage_mono h.ju
  ref := rescaleClear h.ref (le_trans (by decide) le_add_self) k
  temp := by
    rw [← Homeomorph.preimage_frontier, ← Homeomorph.preimage_frontier]
    exact fun _ hx => (h.temp _ hx).dy_pull
  replacement i := rescaleClear (h.replacement i) (le_trans (by decide) le_add_self) k
  convergence := rescaleLimit h.convergence k

theorem Solvable.zoomed [CurvatureAPI] (h : Solvable m n B K H g f) (hn : 2 ≤ n) (k : ℤ) :
    Solvable m n (dy k ⁻¹' B) (dy k ⁻¹' K) (dy k ⁻¹' H)
      (g ∘ dy k) (fun i => f i ∘ dy k) := by
  obtain ⟨d, hd, he⟩ := h
  refine ⟨fun i => d i ∘ dy k, rescaleLimit hd k, he.mono ?_⟩
  exact fun _ hi => ⟨rescaleClear hi.1 hn k, fun _ hx => hi.2 hx⟩

theorem zoomZero : TendsCAt n atBot dy (fun _ => 0) x := by
  have ht : Tendsto shift atBot atBot :=
    (tendsto_intCast_atBot_iff.mpr tendsto_id).atBot_mul_const' (Real.log_pos (by norm_num))
  have he : Tendsto (fun k : ℤ => (2 : ℝ) ^ k) atBot (𝓝 0) := by
    simpa only [Function.comp_def, exp_shift] using Real.tendsto_exp_atBot.comp ht
  have : (fun x : V 4 => (0 : ℝ) • x) = (fun _ => 0) := by simp
  rw [← this]
  exact (tendsCAt_const he).smul tendsCAt_id

theorem Problem.solve [CurvatureAPI] (h : Problem m n B K H U J g f)
    (hs : SmallGraft) : Solvable m n B K H g f := by
  have hb : (0 : V 4) ∈ box := by norm_num [box]
  have : ∀ᶠ k in atBot, ∀ x ∈ B, dy k x ∈ box :=
    h.outer.compact.eventually_all fun x _ =>
      (zoomZero (n := 0) (x := x)).tendsto.eventually (open_box.mem_nhds hb)
  obtain ⟨k, hk⟩ := this.exists
  have hb' : zoom (-k) ⁻¹' B ⊆ box := fun x hx => by
    simpa using hk (dy (-k) x) hx
  have hn : 2 ≤ n := le_trans (by exact_mod_cast ((by decide : 2 ≤ 12).trans h.hm)) h.mn
  have he (s : Set (V 4)) : dy k ⁻¹' (zoom (-k) ⁻¹' s) = s := by
    ext
    simp [zoom]
  simpa only [he, Function.comp_def, dy_neg_dy] using
    (hs (h.zoomed (-k)) hb').zoomed hn k

/-! ## Continuing a swap

Use compact grafting with the stop proposal on an inner band. The stitch
agrees with that proposal on a smaller filled lens (preserving information
about all sufficiently small scales), and converges on the punctured outer
lens. If proposal is regular at the center we have continued on the filled
lens. If tempered on the punctured lens the continuation also is: on the
exterior this uses stability of strict tests on a *fixed compact set*.
-/

variable {S R : ℝ}

theorem frontier_lens (h : R < T) : frontier (cap R) ⊆ lens T :=
  fun _ hx => ⟨cap_shape.rim_ne hx, (isClosed_cap.frontier_subset hx
    (cap_shape.rim_ne hx)).trans_lt h⟩

/-- Check clear by local agreement. -/
theorem clearHere (h : ∀ x ∈ U, ∃ d J, Clear n d J ∧ x ∈ J ∧ d =ᶠ[𝓝 x] g) :
    Clear n g U := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x hx <;> obtain ⟨d, J, hd, hx, he⟩ := h x hx
  · exact (hd.cd x hx).congr_of_eventuallyEq he.symm
  · rw [met, ← he.eq_of_nhds]; exact hd.sliced x hx
  · have hm : met d =ᶠ[𝓝 x] met g := he.mono fun _ h => congrArg EAlg.mat h
    exact (Coord.ricci_congr hm).symm.trans (hd.vac x hx)

theorem extend [CurvatureAPI] (hs : SmallGraft)
    (hm : 12 ≤ m) (mn : ↑m ≤ n) (hn : n ≤ ∞)
    (hg : Sound (↑m + 64) g (lens T)) (hR : R < T) (hS : S ≤ T)
    (hf : ∀ i, Clear (n + 64) (f i) (lens S))
    (hc : TendsCOn (↑m + 64) atTop f g (lens S)) :
    ∃ (d : ℕ → Fabric) (A : ℝ),
      TendsCOn m atTop d g (lens R) ∧
      (∀ i, EqOn (f i) (d i) (filled A)) ∧
      ∀ᶠ i in atTop,
        (Sound n (f i) (lens S) → Sound n (d i) (lens R)) ∧
        (Clear n (f i) (filled S) → Clear n (d i) (filled R)) := by
  classical
  obtain ⟨D, hD⟩ := exists_lt (min R S)
  obtain ⟨hDR, hDS⟩ := lt_min_iff.mp hD
  obtain ⟨A, hA⟩ := exists_lt D
  have cl : closure (filled A) ⊆ filled D :=
    (closure_minimal filled_subset_cap isClosed_cap).trans (cap_subset_filled hA)
  let E := cap R \ filled A
  have ne (x : V 4) (hx : x ∈ E) : x ≠ 0 := fun h => hx.2 (by rw [h]; exact zero_mem_filled)
  have sub : E ⊆ lens T := fun _ hx => ⟨ne _ hx, (hx.1 (ne _ hx)).trans_lt hR⟩
  have problem : Problem m n (cap R) (cap D) (filled A) (lens T) (lens S) g f := by
    refine ⟨hm, mn, hn, cap_shape, cap_shape, (cap_subset_filled hDR).trans filled_in,
      isOpen_filled, cl.trans filled_in, isOpen_lens, isOpen_lens, sub,
      ?_, lens_mono hS, hg.toClear, ?_, hf, hc⟩
    · exact fun _ hx => ⟨ne _ hx.1, (hx.2 (ne _ hx.1)).trans_lt hDS⟩
    · exact fun x hx => hg.tempered x
        (union_subset (frontier_lens hR) (frontier_lens (hDR.trans hR)) hx)
  obtain ⟨p, hp, he⟩ := problem.solve hs
  have ht : ∀ᶠ i in atTop, ∀ x ∈ E, Tempered (p i) x :=
    evTemp (isCompact_cap.diff isOpen_filled) ne (hg.mono sub).sliced
      (hg.mono sub).tempered hp
  let d (i : ℕ) := (filled A).piecewise (f i) (p i)
  have core (i : ℕ) : EqOn (f i) (d i) (filled A) :=
    fun _ hx => (piecewise_eq_of_mem _ _ _ hx).symm
  have inside : ∀ᶠ i in atTop, EqOn (f i) (d i) (filled D) := by
    refine he.mono fun i hi x hx => ?_
    by_cases hx' : x ∈ filled A
    · exact core i hx'
    · exact (hi.2 ⟨⟨filled_subset_cap (filled_mono hDR.le hx), hx'⟩,
        filled_subset_cap hx⟩).symm.trans (piecewise_eq_of_notMem _ _ _ hx').symm
  have outside (i : ℕ) : EqOn (p i) (d i) (filled A)ᶜ :=
    fun _ hx => (piecewise_eq_of_notMem _ _ _ hx).symm
  have away (x) (hx : x ∉ filled D) : (filled A)ᶜ ∈ 𝓝 x :=
    mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds
      (show x ∉ closure (filled A) from fun h => hx (cl h))) (compl_subset_compl.mpr subset_closure)
  have outE (x) (hx : x ∈ filled R) (hd : x ∉ filled D) : x ∈ E :=
    ⟨filled_subset_cap hx, mem_of_mem_nhds (away x hd)⟩
  have inS (x) (hx : x ∈ lens R) (hd : x ∈ filled D) : x ∈ lens S :=
    lens_mono hDS.le ⟨hx.1, mem_filled.mp hd hx.1⟩
  refine ⟨d, A, ?_, core, ?_⟩
  · intro x hx
    by_cases hd : x ∈ filled D
    · refine ((hc x (inS x hx hd)).of_le le_self_add).congr ?_ .rfl
      filter_upwards [tendsto_fst.eventually inside,
        tendsto_snd.eventually (isOpen_filled.mem_nhds hd)] with z hi hz using hi hz
    · refine (hp x (outE x (lens_subset_filled hx) hd)).congr ?_ .rfl
      filter_upwards [tendsto_snd.eventually (away x hd)] with z hz using outside _ hz
  · filter_upwards [he, ht, inside] with i hi hti hfi
    have patch (L W : Set (V 4)) (sub : L ⊆ filled R) (gl : ∀ x ∈ L, x ∈ filled D → x ∈ W)
        (hw : Clear n (f i) W) : Clear n (d i) L := by
      refine clearHere fun x hx => ?_
      by_cases hd : x ∈ filled D
      · exact ⟨_, _, hw, gl x hx hd, hfi.eventuallyEq_of_mem (isOpen_filled.mem_nhds hd)⟩
      · exact ⟨_, _, hi.1, outE x (sub hx) hd, (outside i).eventuallyEq_of_mem (away x hd)⟩
    constructor
    · intro hw
      refine ⟨patch _ _ lens_subset_filled inS hw.toClear, fun x hx => ?_⟩
      by_cases hd : x ∈ filled D
      · exact (hw.tempered x (inS x hx hd)).congr (hfi hd)
      · have hx' := outE x (lens_subset_filled hx) hd
        exact (hti x hx').congr (outside i hx'.2)
    · exact patch _ _ Subset.rfl (fun _ _ hd => filled_mono hDS.le hd)

/-! ### Keeping track of the arc -/

variable {d : ℕ → Fabric} {A : Fabric}

theorem asym_eq {g' : Fabric} (h : Asym n g A) (he : EqOn g g' (filled R)) :
    Asym n g' A := by
  intro x hx
  refine (h x hx).congr ?_ .rfl
  filter_upwards [(zoomZero (n := 0) (x := x)).tendsto.eventually
    (filled_mem_nhds_zero (T := R))] with z hz using sub_left_inj.mpr (he hz)

/-- More generally than exact agreement near the center, we can tolerate
smooth errors (small in unzoomed norms even through the center). -/
theorem retain {j : ℕ → ℕ} {k : ℕ → ℤ}
    (he : TendsCAt n atTop (fun i => d i - f i) 0 0)
    (hj : Tendsto j atTop atTop) (hk : Tendsto k atTop atBot)
    (h : TendsCOn n atTop (fun i => f (j i) ∘ dy (k i)) A X) :
    TendsCOn n atTop (fun i => d (j i) ∘ dy (k i)) A X := by
  intro x hx
  have := ((zoomZero (x := x)).reindex hk).andThen (he.reindex hj)
  simpa [Function.comp_def] using this.add (h x hx)

theorem quiet (he : ∀ i, EqOn (f i) (d i) (filled R)) :
    TendsCAt n atTop (fun i => d i - f i) 0 0 := by
  have h : TendsCAt n atTop (fun _ : ℕ => (0 : Fabric)) 0 0 :=
    contDiffAt_const.tendsCAt
  refine h.congr ?_ .rfl
  filter_upwards [tendsto_snd.eventually (filled_mem_nhds_zero (T := R))]
    with z hz using (sub_eq_zero.mpr (he _ hz).symm).symm

theorem deep_retain (he : TendsCAt n atTop (fun i => d i - f i) 0 0)
    (h : Deep n f) : Deep n d := by
  intro j hj k hk
  obtain ⟨φ, Z, hφ, hc, hg⟩ := h j hj k hk
  exact ⟨φ, Z, hφ,
    retain he (hj.comp hφ.tendsto_atTop) (hk.comp hφ.tendsto_atTop) hc, hg⟩

theorem track_retain {p : ℕ} {W : unitInterval → Fabric}
    (he : TendsCAt n atTop (fun i => d i - f i) 0 0) (hp : 0 < p) (h : Track p n W f) :
    Track p n W d :=
  h.imp fun _ hs => ⟨hs.1, fun j hj k hk a ha =>
    retain he hj (hk.atBot_mul_const' (Int.natCast_pos.mpr hp)) (hs.2 j hj k hk a ha)⟩

/-! ## Smoothing a fill

Once we have the (possibly finite-regularity) fills by continuation, make
a second application, to each one separately. The interior to preserve
is now empty, so we can go to arbitrary high regularity. It doesn't
matter that we have no uniform bounds near zero. We can make all the
errors very small through the center, so as above we retain deep compactness.
-/

/-- A single regular fill admits smooth approximants. -/
theorem smoothOne [CurvatureAPI] (hs : SmallGraft)
    (hm : 12 ≤ m) (hg : Clear (↑m + 64) g (filled T)) (hR : R < T)
    (ht : ∀ x ∈ frontier (cap R), Tempered g x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Fabric, Clear ∞ d (filled R) ∧
      ∀ k ≤ m, ∀ x ∈ filled R, ‖iteratedFDeriv ℝ k (d - g) x‖ < ε := by
  have prob : Problem m ∞ (cap R) ∅ ∅ (filled T) ∅ g 0 := by
    refine ⟨hm, WithTop.coe_le_coe.mpr le_top, le_rfl, cap_shape, .inl rfl, empty_subset _, isOpen_empty,
      by simp, isOpen_filled, isOpen_empty, sdiff_subset.trans (cap_subset_filled hR),
      inter_subset_right, empty_subset _, hg, by simpa, ?_, fun _ hx => hx.elim⟩
    exact fun i => ⟨fun _ hx => hx.elim, fun _ hx => hx.elim, fun _ hx => hx.elim⟩
  obtain ⟨p, hp, he⟩ := prob.solve hs
  rw [sdiff_empty] at hp he
  have hz : TendsCOn m atTop (fun i => p i - g) 0 (cap R) := by
    intro x hx
    simpa using! (hp x hx).sub (hp x hx).contDiffAt.tendsCAt
  have ev (k : ℕ) (hk : k ≤ m) :
      ∀ᶠ i in atTop, ∀ x ∈ cap R, ‖iteratedFDeriv ℝ k (p i - g) x‖ < ε := by
    refine isCompact_cap.eventually_all fun x hx => ?_
    exact ((hz x hx).tendsto_jet k (by exact_mod_cast hk)).norm.eventually
      (gt_mem_nhds (by simpa))
  obtain ⟨i, hi, he'⟩ := (he.and ((eventually_all_finite (finite_Iic m)).mpr ev)).exists
  exact ⟨p i, hi.1.mono filled_subset_cap, fun k hk x hx => he' k hk x (filled_subset_cap hx)⟩

theorem smoothMany [CurvatureAPI] (hs : SmallGraft) (hm : 12 ≤ m)
    (hf : ∀ i, Clear (↑m + 64) (f i) (filled T)) (hR : R < T)
    (ht : ∀ i x, x ∈ frontier (cap R) → Tempered (f i) x) :
    ∃ d : ℕ → Fabric, (∀ i, Clear ∞ (d i) (filled R)) ∧
      TendsCOn m atTop (fun i => d i - f i) 0 (filled R) := by
  obtain ⟨ε, _, hε, hε'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose d hd he using fun i => smoothOne hs hm (hf i) hR (ht i) (hε i)
  refine ⟨d, hd, fun x hx => ⟨contDiffAt_const, fun hk _ => ?_, fun k hk => ?_⟩⟩
  · filter_upwards [tendsto_snd.eventually (isOpen_filled.mem_nhds hx)] with z hz
    exact ((hd z.1).cd z.2 hz |>.of_le (hk.trans (WithTop.coe_le_coe.mpr le_top))).sub
      (((hf z.1).cd z.2 (filled_mono hR.le hz)).of_le (hk.trans le_self_add))
  · simp only [iteratedFDeriv_zero, Pi.zero_apply]
    refine squeeze_zero_norm' ?_ (hε'.comp tendsto_fst)
    filter_upwards [tendsto_snd.eventually (isOpen_filled.mem_nhds hx)] with z hz
      using (he z.1 k (by exact_mod_cast hk) z.2 hz).le

/-! ## Conclusion -/

theorem tail {P : ℕ → Prop} (h : ∀ᶠ i in atTop, P i) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ i, P (φ i) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  exact ⟨fun i => i + n, tendsto_add_atTop_nat n, fun _ => hn _ (Nat.le_add_left ..)⟩

public theorem of_smallGraft [CurvatureAPI] (hs : SmallGraft) : SwapAPI where
  advance := by
    intro L H p W stops hp m hm hh T g hg ha R hR
    obtain ⟨S, hS, f, hf, ha', hc, ht⟩ := stops m (by omega) hh T g hg ha
    let a := m - L - 64
    let b := H - L - 64
    have al : (↑a : ℕ∞ω) + 64 ≤ ↑(m - L : ℕ) := by
      exact_mod_cast (show a + 64 ≤ m - L by omega)
    have bl : (↑b : ℕ∞ω) + 64 ≤ ↑(H - L : ℕ) := by
      exact_mod_cast (show b + 64 ≤ H - L by omega)
    obtain ⟨d, A, hd, he, hev⟩ :=
      extend hs (m := a) (n := b) (by omega)
        (Nat.cast_le.mpr (by omega)) (WithTop.coe_le_coe.mpr le_top)
        (hg.of_le (al.trans (Nat.cast_le.mpr (by omega)))) hR hS.le
        (fun i => (hf i).toClear.of_le bl) (hc.of_le al)
    obtain ⟨φ, hφ, heφ⟩ := tail hev
    refine ⟨d ∘ φ, fun i => ?_, fun i => ?_, ?_, ?_⟩
    · exact ((heφ i).1 ((hf _).of_le (le_self_add.trans bl))).of_le
        (Nat.cast_le.mpr (by omega))
    · exact (asym_eq (ha' _) (he (φ i))).of_le (Nat.cast_le.mpr (by omega))
    · exact fun x hx => ((hd x hx).reindex hφ).of_le (Nat.cast_le.mpr (by omega))
    · exact ((track_retain (quiet he) hp ht).comp_tendsto hφ).of_le (Nat.cast_le.mpr (by omega))
  resolve := by
    intro L H W fills m hm hh T g hg ha R hR
    obtain ⟨S, hS, f, hf, hc, hf'⟩ := fills m (by omega) hh T g hg ha
    obtain ⟨R', hr, hr'⟩ := exists_between hR
    let a := m - L - 64
    have al : (↑a : ℕ∞ω) + 64 ≤ ↑(m - L : ℕ) := by
      exact_mod_cast (show a + 64 ≤ m - L by omega)
    have bl : (↑a : ℕ∞ω) + 64 ≤ ↑(H - L : ℕ) :=
      al.trans (Nat.cast_le.mpr (by omega))
    obtain ⟨d, A, hd, he, hev⟩ :=
      extend hs (m := a) (by omega) le_rfl (WithTop.coe_le_coe.mpr le_top)
        (hg.of_le (al.trans (Nat.cast_le.mpr (by omega)))) hr' hS.le
        (fun i => ((hf i).mono lens_subset_filled).of_le bl) (hc.of_le al)
    -- The fills need not be tempered near the center. But we do have the tests
    -- on the particular outer level for the smoothing application.
    have ht : ∀ᶠ i in atTop, ∀ x ∈ frontier (cap R), Tempered (d i) x :=
      evTemp cap_shape.rimCompact (fun _ => cap_shape.rim_ne)
        (hg.mono (frontier_lens hR)).sliced (hg.mono (frontier_lens hR)).tempered
        (hd.mono (frontier_lens hr))
    obtain ⟨φ, hφ, heφ⟩ := tail (hev.and ht)
    let b := a - 64
    have hba : (↑b : ℕ∞ω) + 64 ≤ a := by exact_mod_cast (show b + 64 ≤ a by omega)
    have high (i) : Clear (↑b + 64) (d (φ i)) (filled R') :=
      ((heφ i).1.2 ((hf _).of_le (le_self_add.trans bl))).of_le hba
    obtain ⟨p, pp, pe⟩ := smoothMany hs (m := b) (by omega) high hr (fun i => (heφ i).2)
    refine ⟨p, pp, ?_, ?_⟩
    · intro x hx
      have : TendsCAt b atTop p g x := by
        have hd' := ((hd x (lens_mono hr.le hx)).reindex hφ).of_le (le_self_add.trans hba)
        simpa only [Pi.sub_apply, Pi.zero_apply, sub_add_cancel, zero_add] using (pe x (lens_subset_filled hx)).add hd'
      exact this.of_le (Nat.cast_le.mpr (by omega))
    · have dd := deep_retain (quiet he) hf'
      exact deep_retain ((pe 0 zero_mem_filled).of_le (Nat.cast_le.mpr (by omega)))
        ((dd.comp_tendsto hφ).of_le (Nat.cast_le.mpr (by omega)))

/-! ## Further cap geometry for the small graft

Straight timelike steps back toward the launch stay in a cap
provided it passes the strict tests on the boundary. This is used
for uniqueness inside a protected cap and for propagation of
the gauge constraint through a region between caps. Only away
from the launch needs checking: no smoothness of the entire cap
boundary is required.
-/

open PDE

open scoped _root_.Matrix in
theorem clockPos {b : Bool} {u w : V 4}
    (hs : Sliced (met g (into b u))) (ht : Tempered g (into b u))
    (hr : rad (sp u) ≤ 0.125)
    (hv : let v := jacmat (into b) u *ᵥ w
          (Cone.ofSlice (met g (into b u))).time (if b then -v else v)) :
    0 < w 0 := by
  have good : (ori .i (PRS.face b g) u).Good := by
    cases b
    · rw [ori_false]; exact (hs.good.pull (jac_into_det _ _)).scale (Real.exp_pos _)
    · rw [ori_true]; exact (hs.good.reverse.pull (jac_into_det _ _)).scale (Real.exp_pos _)
  have time : (ori .i (PRS.face b g) u).time w := by
    cases b
    · rw [ori_false]; exact hv
    · rw [ori_true]; exact hv
  simpa using (ht b u rfl hr).1 w (good.causal_of_time time) (good.ne_zero time)

theorem slope_pos {z : ℝ → ℝ} {a : ℝ} (hz : HasDerivAt z a 0) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), z 0 < z t := by
  filter_upwards [self_mem_nhdsWithin,
    hz.tendsto_slope_zero_right.eventually (lt_mem_nhds ha)] with t ht hz
  have : 0 < t⁻¹ * (z (0 + t) - z 0) := hz
  rwa [mul_pos_iff_of_pos_left (inv_pos.mpr (show 0 < t from ht)), sub_pos, zero_add] at this

open scoped _root_.Matrix in
theorem inward {b : Bool} {z : ℝ → V 4} {v : V 4}
    (hx : x ∈ cap T) (hx0 : x ≠ 0) (hs : Sliced (met g x)) (ht : Tempered g x)
    (hb : ∀ᶠ y in 𝓝 x, side b y) (he : z 0 = x) (hz : HasDerivAt z v 0)
    (hv : (Cone.ofSlice (met g x)).time (if b then -v else v)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ cap T := by
  subst x
  have side0 := hb.self_of_nhds
  have hp := side0.mem_port hx0
  let p := outof b ∘ z
  let w := fderiv ℝ (outof b) (z 0) v
  have dp : HasDerivAt p w 0 :=
    ((contDiffAt_outof hp).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 hz
  have agree : into b ∘ p =ᶠ[𝓝 0] z := by
    filter_upwards [hz.continuousAt.eventually ((isOpen_port b).mem_nhds hp)] with t ht
    exact into_outof ht
  have center : into b (p 0) = z 0 := into_outof hp
  have speed : jacmat (into b) (p 0) *ᵥ w = v := by
    rw [jacmat_mulVec]
    exact ((diff_into b (p 0)).hasFDerivAt.comp_hasDerivAt 0 dp).unique
      (hz.congr_of_eventuallyEq agree)
  have hw : 0 < w 0 := by
    refine clockPos (b := b) (u := p 0) (g := g)
      (by rwa [center]) (by rwa [center]) (side0.rad_le hx0) ?_
    rwa [center, speed]
  filter_upwards [slope_pos (hasDerivAt_pi.mp dp 0) hw,
    (hz.continuousAt.eventually hb).filter_mono nhdsWithin_le_nhds] with t ht hb'
  intro hne
  refine le_trans ?_ (hx hx0)
  rw [logSize_eq hne hb', logSize_eq hx0 side0]
  exact neg_le_neg ht.le

theorem IsCap.step (h : IsCap K) (hx : x ∈ K) (hx0 : x 0 ≠ 0)
    (ht : x ∈ frontier K → Sliced (met g x) ∧ Tempered g x) :
    SliceStep 0 (met g) K x := by
  by_cases hi : x ∈ interior K
  · have := mem_interior_iff_mem_nhds.mp hi
    exact (lt_or_gt_of_ne hx0.symm).imp (fun l => ⟨l, .of_mem_nhds this⟩)
      (fun r => ⟨r, .of_mem_nhds this⟩)
  have hf : x ∈ frontier K := ⟨subset_closure hx, hi⟩
  obtain ⟨hs, htemp⟩ := ht hf
  have ne := h.rim_ne hf
  rcases h with rfl | ⟨T, rfl⟩
  · exact hx.elim
  have hc := (continuous_apply (0 : Fin 4)).tendsto x
  have ray (v : V 4) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  rcases lt_or_gt_of_ne hx0 with h | h
  · refine .inr ⟨h, fun v hv ht' => ?_⟩
    have hb : ∀ᶠ y in 𝓝 x, side false y :=
      (hc.eventually (gt_mem_nhds h)).mono fun _ l => le_of_lt l
    exact inward hx ne hs htemp hb (by simp) ((ray v).const_add x)
      ((Cone.ofSlice_time _ _).mpr ⟨ht', hv⟩)
  · refine .inl ⟨h, fun v hv ht' => ?_⟩
    have hb : ∀ᶠ y in 𝓝 x, side true y :=
      (hc.eventually (lt_mem_nhds h)).mono fun _ l => le_of_lt l
    refine inward hx ne hs htemp hb (by simp) ((ray v).const_sub x) ?_
    simpa using (Cone.ofSlice_time _ _).mpr ⟨ht', hv⟩

public theorem IsCap.depends (h : IsCap K)
    (ht : ∀ x ∈ frontier K, Sliced (met g x) ∧ Tempered g x) :
    Depends (met g) K {x | x 0 = 0} :=
  .compact h.compact 0 fun x hx => or_iff_not_imp_right.mpr fun h0 => h.step hx h0 (ht x)

public theorem IsCap.depends_diff (h : IsCap K) (hh : IsOpen H)
    (ht : ∀ x ∈ frontier K, Sliced (met g x) ∧ Tempered g x) :
    Depends (met g) (K \ H) ({x | x 0 = 0} ∪ closure H) := by
  refine .compact (h.compact.diff hh) 0 fun x hx => or_iff_not_imp_right.mpr fun h0 => ?_
  have away : Hᶜ ∈ 𝓝 x :=
    mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds
      (show x ∉ closure H from fun h' => h0 (.inr h'))) (compl_subset_compl.mpr subset_closure)
  exact (h.step hx.1 (fun he => h0 (.inl he)) (ht x)).imp
    (fun hp => ⟨hp.1, hp.2.inter (.of_mem_nhds away)⟩)
    (fun hp => ⟨hp.1, hp.2.inter (.of_mem_nhds away)⟩)

/-- Spatial disks to use for preparation of constraint data.

Prepare all launches up to radius 0.2 (about a center c), preserving
exact data up to radius a. Choose a so all launches under the
protected cap are strictly inside, and the correction cutoff vanishes
on this disk. If there is no protected cap we can start marching
from a disk to one side.
-/
public theorem IsCap.disks (h : IsCap K) (hk : K ⊆ box) {χ : V 4 → ℝ}
    (zero : ∀ x ∈ K, χ =ᶠ[𝓝 x] 0)
    (far : ∀ x, rad (sp x) ∈ Icc 0.02 0.1 → χ x = 0) :
    ∃ (c : V 3) (a : ℝ), 0 < a ∧ a < 0.2 ∧
      (∀ y, tx 0 y ∈ K → rad (y - c) < a) ∧
      (∀ y, rad (y - c) < a → χ (tx 0 y) = 0) ∧
      (∀ y, tx 0 y ∈ box → rad (y - c) < 0.2) := by
  have small (y : V 3) (hy : tx 0 y ∈ box) : rad y < 0.01 := by
    simpa using hy.2
  have size (r : ℝ) (hr : 0 ≤ r) : ∃ y : V 3, rad y = r := by
    refine ⟨Pi.single 0 r, ?_⟩
    simp [rad, Real.sqrt_mul_self hr]
  rcases h with rfl | ⟨T, rfl⟩
  · obtain ⟨c, hc⟩ := size 0.06 (by norm_num)
    refine ⟨c, 0.01, by norm_num, by norm_num, by simp, fun y hy => ?_, fun y hy => ?_⟩
    · have h' := abs_rad_sub_rad_le y c
      rw [hc, abs_le] at h'
      apply far
      rw [sp_tx]
      constructor <;> linarith only [hy, h'.1, h'.2]
    · refine (rad_sub_le y c).trans_lt ?_
      rw [hc]
      exact (add_lt_add_left (small y hy) _).trans (by norm_num)
  let r := Real.exp T * 0.125
  have rim (y : V 3) : tx 0 y ∈ cap T ↔ rad y ≤ r := by
    rw [rim_mem_cap (tx_zero 0 y), sp_tx]
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 0.2 := by
    obtain ⟨y, hy⟩ := size r hr.le
    exact hy ▸ (small _ (hk ((rim y).mpr hy.le))).trans (by norm_num)
  have ev : ∀ᶠ a in 𝓝 r, ∀ y : V 3, rad y ≤ 0.2 → rad y < a → χ (tx 0 y) = 0 := by
    refine (isCompact_rad_le _).eventually_all fun y _ => ?_
    rcases le_or_gt (rad y) r with hy | hy
    · have ct : Continuous (fun z : V 3 => tx 0 z) :=
        (txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)
      filter_upwards [((ct.tendsto y).comp tendsto_snd).eventually
        (zero _ ((rim y).mpr hy))] with z hz _ using hz
    · filter_upwards [tendsto_fst.eventually_lt
        ((continuous_rad.tendsto y).comp tendsto_snd) hy] with z hz hh
      exact (hh.asymm hz).elim
  have range : ∀ᶠ a in 𝓝[>] r, r < a ∧ a < 0.2 := Ioo_mem_nhdsGT hr'
  obtain ⟨a, ⟨ha, ha'⟩, hz⟩ := (range.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨0, a, hr.trans ha, ha', ?_⟩
  simp only [sub_zero]
  exact ⟨fun y hy => ((rim y).mp hy).trans_lt ha,
    fun y hy => hz y (hy.trans ha').le hy, fun y hy => (small y hy).trans (by norm_num)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect.Graft
