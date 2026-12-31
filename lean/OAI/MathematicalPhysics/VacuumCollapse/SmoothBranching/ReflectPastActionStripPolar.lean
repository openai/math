module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastActionStripRuler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptySlab
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Strip calculus in Cartesian coordinates

We use a single chart on the physical hemisphere (Cartesian form of the
polar coordinates). This file bridges weighted directional-derivative
bounds and conormal-box estimates there. Also some utility lemmas for
slabs, charts and jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ADS.Action.Strip
open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Auction

open Ultra _root_.Filter _root_.Set
open scoped FastInstances FastInstances.Normed
open scoped Real _root_.ContDiff Topology
sb_fix_matrix

section

variable {I J : Set ℝ} {p : ESU}

def ρ (x : V 4) : ℝ := rad (space x)

def plate (I : Set ℝ) : Set (V 4) :=
  {x | x 0 ∈ I ∧ ρ x ≤ π / 2}

def core (I : Set ℝ) : Set (V 4) :=
  {x | x 0 ∈ I ∧ ρ x < π / 2}

/-- A fixed compact set containing the various short plates. -/
abbrev dish := plate (Icc (-1) 1)

lemma half_iff : p ∈ ESU.half ↔ ESU.chi p ≤ π / 2 :=
  Real.arccos_le_pi_div_two.symm

lemma half_lt : π / 2 < π := half_lt_self Real.pi_pos

lemma halfSrc (h : p ∈ ESU.half) : ESU.chi p < π :=
  (half_iff.mp h).trans_lt half_lt

lemma halfEL (h : p ∈ ESU.half) : ESU.exp (ESU.log p) = p :=
  ESU.exp_log (halfSrc h)

lemma fstLog : ESU.log p 0 = p.1 := vecT_zero _ _

lemma mapsLog : MapsTo ESU.log (iSlab I) (plate I) :=
  fun _ h => ⟨fstLog.symm ▸ (show _ from h.1), (ESU.rad_log (halfSrc h.2)).trans_le
    (half_iff.mp h.2)⟩

variable {x : V 4}

lemma source (hx : x ∈ plate I) : ρ x < π := hx.2.trans_lt half_lt

lemma halfLE (hx : x ∈ plate I) : ESU.log (ESU.exp x) = x :=
  ESU.log_exp (source hx)

lemma mapsExp : MapsTo ESU.exp (plate I) (iSlab I) :=
  fun _ hx => ⟨hx.1, half_iff.mpr ((ESU.chi_exp (source hx).le).trans_le hx.2)⟩

lemma compactISlab (h : IsCompact I) : IsCompact (iSlab I) :=
  (h.prod isCompact_univ).of_isClosed_subset
    ((h.isClosed.preimage continuous_fst).inter
      (show IsClosed ESU.half by
        rw [show ESU.half = {p | ESU.chi p ≤ π / 2} by ext; exact half_iff]
        exact isClosed_le ESU.continuous_chi continuous_const))
    fun _ hx => ⟨hx.1, trivial⟩

lemma compactPlate (h : IsCompact I) : IsCompact (plate I) := by
  have e : ESU.log '' iSlab I = plate I :=
    subset_antisymm mapsLog.image_subset fun _ hx => ⟨_, mapsExp hx, halfLE hx⟩
  rw [← e]
  exact (compactISlab h).image_of_continuousOn fun _ hx =>
    (ESU.cdAt_log (k := 1) (halfSrc hx.2)).continuousAt.continuousWithinAt

lemma compactDish : IsCompact dish := compactPlate isCompact_Icc

lemma plate_mono (h : I ⊆ J) : plate I ⊆ plate J :=
  fun _ hx => ⟨h hx.1, hx.2⟩

lemma core_plate (h : I ⊆ J) : core I ⊆ plate J :=
  fun _ hx => ⟨h hx.1, hx.2.le⟩

lemma continuous_ρ : Continuous ρ :=
  continuous_rad.comp (ESU.cm_space (k := 1)).continuous

lemma openCore (h : IsOpen I) : IsOpen (core I) :=
  (h.preimage (continuous_apply 0)).inter (isOpen_lt continuous_ρ continuous_const)

lemma convexPlate (h : Convex ℝ I) : Convex ℝ (plate I) := by
  intro x hx y hy a b ha hb hab
  refine ⟨h hx.1 hy.1 ha hb hab, (rad_add_le (a • space x) (b • space y)).trans ?_⟩
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  apply (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
    (mul_le_mul_of_nonneg_left hy.2 hb)).trans
  rw [← add_mul, hab, one_mul]

lemma denseCore {s t : ℝ} (h : s < t) : plate (Icc s t) ⊆ closure (core (Ioo s t)) := by
  intro x hx
  obtain ⟨c,hc⟩ := Set.nonempty_Ioo.mpr h
  have sub : openSegment ℝ (vecT c 0) x ⊆ core (Ioo s t) := by
    refine (openSegment_subset_iff ℝ).mpr fun a b ha hb hab => ⟨?_, ?_⟩
    · rw [Pi.add_apply, Pi.smul_apply, vecT_zero, Pi.smul_apply, ← interior_Icc]
      exact (convex_Icc _ _).combo_interior_self_mem_interior
        (by rwa [interior_Icc]) hx.1 ha hb.le hab
    change rad (a • space (vecT c 0) + b • space x) < _
    rw [space_vecT, smul_zero, zero_add, rad_smul, abs_of_pos hb]
    exact (mul_le_mul_of_nonneg_left hx.2 hb.le).trans_lt <|
      mul_lt_of_lt_one_left Real.pi_div_two_pos (by linarith)
  apply closure_mono sub
  rw [closure_openSegment]
  exact right_mem_segment ℝ _ _

/-! ## The two frame-change matrices -/

open scoped Matrix.Norms.Elementwise

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Express a field on `ESU` in Cartesian coordinates. -/
abbrev read (f : ESU → F) := f ∘ ESU.exp

lemma tendsExp : Tendsto ESU.exp (𝓝 x) (𝓝 (ESU.exp x)) :=
  (ESU.cd_exp (k := 1) x).continuousAt

lemma cd_read {k : ℕ∞ω} {f : ESU → F} (hf : CmAt ESU k f (ESU.exp x)) :
    ContDiffAt ℝ k (read f) x :=
  cmAt_flat_iff.mp (hf.comp (M := flat 4) x (ESU.cd_exp x))

def co (x : V 4) : Mat 4 4 :=
  frJac (flat 4) ESU (fun _ => 1) ESU.coframe ESU.exp x

def fr (x : V 4) : Mat 4 4 :=
  frJac ESU (flat 4) ESU.frame (fun _ => 1) ESU.log (ESU.exp x)

lemma cd_co : ContDiffAt ℝ ∞ co x :=
  cmAt_flat_iff.mp ((ESU.cd_exp (k := ∞) x).frJac (isDFrame_flat _) ESU.isDFrame (by simp))

lemma chi_lt (hx : ρ x < π) : ESU.chi (ESU.exp x) < π :=
  (ESU.chi_exp hx.le).trans_lt hx

lemma cd_fr (hx : ρ x < π) : ContDiffAt ℝ ∞ fr x :=
  cd_read ((ESU.cdAt_log (k := ∞) (chi_lt hx)).frJac
    ESU.isDFrame (isDFrame_flat _) (by simp))

lemma frame_read {f : ESU → F} (hf : CmAt ESU 1 f (ESU.exp x)) (hx : ρ x < π) (i : Fin 4) :
    read (Ederiv i f) x = fderiv ℝ (read f) x ((fr x).col i) := by
  have h := frD_chart ESU.frame hf ESU.isChart_log (chi_lt hx) i
  rw [show ESU.logChart (ESU.exp x) = x from ESU.log_exp hx] at h
  rw [fr, frJac, Matrix.one_mul]
  exact h

lemma diff_read {f : ESU → F} (hf : CmAt ESU 1 f (ESU.exp x)) (hx : ρ x < π) :
    fderiv ℝ (read f) x = frAssemble (co x) (fun i => read (Ederiv i f) x) := by
  rw [co, frJac, Matrix.mul_one]
  refine ((hasMDerivAt_assemble_chart (f := f) (z := x) ESU.isChart_log hx).mp ?_).fderiv
  change HasMDerivAt ESU f
    (frAssemble (ESU.coframe _) (fun i => Ederiv i f (ESU.exp x))) (ESU.exp x)
  rw [ESU.isDFrame.assemble]
  exact hf.hasMDerivAt le_rfl

end

open scoped Matrix.Norms.Elementwise

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {b : Budget} {k : ℕ} {A B : Hy ℝ}

open ContinuousLinearMap in
lemma assembleJet {m p : ℕ} {U : Hy (G → Mat p m)} {W : Hy (G → Fin p → F)}
    {z : Hy G} (hU : JetAt b k A U z)
    (hW : ∀ i, JetAt b k B (fun t => W t i) z) :
    JetAt b k (B * A) (fun t => frAssemble (U t) (W t)) z := by
  have h : JetAt b k B (fun t => ∑ i,
      (proj i : V p →L[ℝ] ℝ).smulRight (W t i)) z := JetAt.sum fun i _ =>
    (hW i).map (smulRightL ℝ (V p) F (proj i))
  exact h.bilinear (compL ℝ _ _ _) (hU.map (matCL p m).toContinuousLinearMap) (.const ..)

def col (i : Fin 4) : Mat 4 4 →L[ℝ] V 4 :=
  (LinearMap.toContinuousLinearMap {
    toFun := fun M => M.col i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl })

variable {x : Hy (V 4)} {f : Hy (ESU → F)}

/-- Regularity assumption for measurements. -/
abbrev Fine (x : Hy (V 4)) (f : Hy (ESU → F)) :=
  Ev (CmAt ESU ∞ f (ESU.exp x))

lemma Fine.der (hf : Fine x f) (i) : Fine x (Ederiv i f) :=
  hf.mono fun h => h.frD ESU.isDFrame i (by simp)

lemma Fine.cd (hf : Fine x f) : Ev (ContDiffAt ℝ ∞ (read f) x) :=
  hf.mono fun h => cd_read h

lemma Fine.around (hf : Fine x f) (hx : Ev (x ∈ dish)) :
    Ev (∀ᶠ y in 𝓝 x, CmAt ESU 1 f (ESU.exp y) ∧ ρ y < π) :=
  (hx.and hf).mono fun ⟨hx',hf'⟩ =>
    (tendsExp.eventually ((hf'.of_le (by simp)).eventually ESU.reg (by simp))).and
      ((isOpen_lt continuous_ρ continuous_const).eventually_mem (source hx'))

lemma kInf : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma frJet (hx : Ev (x ∈ dish)) : JetAt b k 1 fr x :=
  .of_compact compactDish (fun _ hy => (cd_fr (source hy)).of_le kInf) hx

lemma coJet (hx : Ev (x ∈ dish)) : JetAt b k 1 co x :=
  .of_compact compactDish (fun _ _ => cd_co.of_le kInf) hx

lemma shiftJet (hx : Ev (x ∈ dish)) (hf : Fine x f)
    {X : Hy (G → V 4)} {z : Hy G} (he : Ev (X z = x)) (hj : JetAt b k 1 X z) :
    JetAt b k A (fderiv ℝ (read f) ∘ X) z ↔
      ∀ i, JetAt b k A (read (Ederiv i f) ∘ X) z := by
  have hn : Ev (∀ᶠ t in 𝓝 z, CmAt ESU 1 f (ESU.exp (X t)) ∧ ρ (X t) < π) :=
    ((hj.cd.and he).and (hf.around hx)).mono fun ⟨⟨hd,he'⟩,hs⟩ =>
      hd.continuousAt.eventually (he'.symm ▸ hs)
  constructor
  · intro h i
    have hc := (hj.ruMap (frJet hx) he).map (col i)
    exact ((h.clm_apply hc (.const ..)).mono (by aprice [])).congr <|
      hn.mono fun ht => ht.mono fun _ h' => frame_read h'.1 h'.2 i
  · intro h
    have hc := assembleJet (hj.ruMap (coJet hx) he)
      (W := fun t i => read (Ederiv i f) (X t)) h
    exact (hc.mono (by aprice [])).congr <|
      hn.mono fun ht => ht.mono fun _ h' => diff_read h'.1 h'.2

open Ruler

structure Spot (b : Budget) (q : Hy (V 4 → ℝ)) (l w : Hy ℝ) (x : Hy (V 4)) : Prop where
  here : Ev (x ∈ dish)
  box : ∃ v : Hy (V 4), ∃ τ : Hy (V 4 × ℝ → ℝ), BoxOK b q v τ l w x

variable {q : Hy (V 4 → ℝ)} {l w : Hy ℝ}

namespace Spot

variable (h : Spot b q l w x)
include h

lemma posL : Ev (0 < l) := by obtain ⟨_,_,hb⟩ := h.box; exact hb.scales.left

lemma pos : Ev (0 < w) := by obtain ⟨_,_,hb⟩ := h.box; exact hb.scales.right

lemma thin : w ≲[b] l := by obtain ⟨_,_,hb⟩ := h.box; exact hb.thin

lemma small : l ≲[b] 1 := by obtain ⟨_,_,hb⟩ := h.box; exact hb.small

variable {c : Budget} {j : ℕ} {g : Hy (V 4 → F)}

lemma wider (bc : b ≤ c) : Spot c q l w x := by
  obtain ⟨_,_,hb⟩ := h.box
  exact ⟨h.here, _, _, hb.mono_budget bc⟩

lemma send (hg : Tight b k q l w x A g) (bc : b ≤ c) : Tight c k q l w x A g := by
  obtain ⟨_,_,hb⟩ := h.box
  exact hb.transfer hg le_rfl bc

lemma lower (hg : Tight b k q l w x A g) (hj : j ≤ k) : Tight b j q l w x A g := by
  obtain ⟨_,_,hb⟩ := h.box
  exact hb.transfer hg hj le_rfl

lemma path {X : Hy (G → V 4)} (hp : Probe b k q l w x X) : JetAt b k 1 X 0 := by
  obtain ⟨_,_,hb⟩ := h.box
  exact hb.path hp

lemma val (hg : Tight b k q l w x A g) : ‖g x‖ ≲[b] A := by
  obtain ⟨_,_,hb⟩ := h.box
  exact .trans (.of_ev_eq ((hb.probe k).through.mono
    fun he => congrArg (fun y => ‖g y‖) he.symm)) (hg (hb.probe k)).val

lemma tight (hg : JetAt b k A g x) : Tight b k q l w x A g :=
  fun _ _ _ _ hp => (h.path hp).ruMap hg hp.through

lemma diff (hg : Tight b (k+1) q l w x A g) :
    Tight b k q l w x (A / w) (fderiv ℝ g) := by
  obtain ⟨_,_,hb⟩ := h.box
  exact hb.diff hg

lemma shift (hf : Fine x f) :
    Tight b k q l w x A (fderiv ℝ (read f)) ↔
      ∀ i, Tight b k q l w x A (read (Ederiv i f)) :=
  ⟨fun hd i _ _ _ _ hp => (shiftJet h.here hf hp.through (h.path hp)).mp (hd hp) i,
   fun hd _ _ _ _ hp => (shiftJet h.here hf hp.through (h.path hp)).mpr fun i => hd i hp⟩

lemma der (hf : Fine x f) (ht : Tight b (k+1) q l w x A (read f)) (i) :
    Tight b k q l w x (A / w) (read (Ederiv i f)) :=
  (h.shift hf).mp (h.diff ht) i

lemma step (hf : Fine x f) (hv : ‖read f x‖ ≲[b] A)
    (hd : ∀ i, Tight b k q l w x (A / l) (read (Ederiv i f))) :
    Tight b (k+1) q l w x A (read f) :=
  (Tight.step ((h.shift hf).mpr hd) (by aprice [hv, h.posL])
    ((hf.around h.here).mono fun h' => h'.mono fun _ h'' =>
      (cd_read h''.1).differentiableAt one_ne_zero)).mono (by aprice [h.posL])

lemma words (hf : Fine x f) (ht : Tight b k q l w x A (read f)) (v : List (Fin 4))
    (hv : v.length ≤ k) :
    ‖Ederivs v f (ESU.exp x)‖ ≲[b] A / w ^ v.length := by
  induction v using List.reverseRecOn generalizing A k f with
  | nil =>
    simpa using (show ‖f (ESU.exp x)‖ ≲[b] A from h.val ht)
  | append_singleton v i ih =>
    simp only [List.length_append, List.length_singleton] at hv
    cases k with
    | zero => simp at hv
    | succ k =>
      have hi := ih (hf.der i) (h.der hf ht i) (Nat.le_of_succ_le_succ hv)
      simp only [Ederivs, frDs_append, List.length_append, List.length_singleton,
        pow_succ', ← div_div]
      exact hi

lemma of_words (hf : Fine x f) (hv : ∀ v : List (Fin 4), v.length ≤ k →
    ‖Ederivs v f (ESU.exp x)‖ ≲[b] A / l ^ v.length) :
    Tight b k q l w x A (read f) := by
  induction k generalizing f A with
  | zero =>
    exact h.tight (.of_order_zero (hf.cd.mono fun hh => hh.of_le (by simp))
      (by simpa [read] using hv [] (by simp)))
  | succ k ih =>
    refine h.step hf (by simpa [read] using hv [] (by simp)) fun i =>
      ih (hf.der i) fun v hv' => ?_
    have hv'' := hv (v ++ [i]) (by simpa)
    simp only [Ederivs, frDs_append, List.length_append, List.length_singleton,
      pow_succ', ← div_div] at hv''
    exact hv''

omit h in
lemma pull_center {X : Hy (G → V 4)} {z : Hy G}
    (hg : Tight b k q l w x A g) (he : Ev (X z = x))
    (hj : JetAt b k l (fun t => X t - x) z)
    (hs : JetAt b k w (fun t => q (X t) - q x) z) :
    JetAt b k A (g ∘ X) z := by
  have hp : Probe b k q l w x (fun t => X (z + t)) :=
    ⟨by simpa,
      JetAt.comp_add_left z (x := 0) (hj.congr_point (.of_forall (by simp))),
      JetAt.comp_add_left z (x := 0) (hs.congr_point (.of_forall (by simp)))⟩
  simpa [Function.comp_def] using JetAt.comp_add_left (-z) (x := z)
    ((hg hp).congr_point (.of_forall (by simp)))

lemma ordinary (hg : Tight b k q l w x A g) (hw : 1 ≲[b] w) : JetAt b k A g x := by
  obtain ⟨_,_,hb⟩ := h.box
  exact pull_center (X := id) hg (.of_forall rfl)
    (((JetAt.id hb.center).sub (.const hb.center)).mono (hw.trans h.thin))
    (((hb.phase k).sub (.const hb.phase.val)).mono hw)

end Spot

lemma dishBound (hx : Ev (x ∈ dish)) : ‖x‖ ≲[b] 1 :=
  (JetAt.of_compact (k := 0) compactDish (fun _ _ => contDiffAt_id) hx).val

def up : V 4 := vecT 1 0

lemma spot_dish (hx : Ev (x ∈ dish)) :
    Spot b (fun y => y 0) 1 1 x := by
  refine ⟨hx, up, Regular.boxOK ?_ (.of_forall (by norm_num)) (by aprice []) (by aprice [])⟩
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have he : Ev (fderiv ℝ L x up = 1) :=
    .of_forall (by intro; rw [L.fderiv]; rfl)
  change Regular _ L _ _
  exact ⟨.of_forall L.contDiff.contDiffAt, fun k => (JetAt.id (dishBound hx)).map L,
    he.mono fun h => h.symm ▸ zero_lt_one, by aprice [he], by aprice [], dishBound hx⟩

lemma viaWords (hx : Ev (x ∈ dish)) (hf : Fine x f) :
    JetAt b k A (read f) x ↔ ∀ v : List (Fin 4), v.length ≤ k →
      ‖Ederivs v f (ESU.exp x)‖ ≲[b] A := by
  have h := spot_dish (b := b) hx
  constructor
  · intro hj v hv
    simpa using h.words hf (h.tight hj) v hv
  · intro hv
    exact h.ordinary (h.of_words hf fun v hv' => by simpa using hv v hv') (by aprice [])

/-! ## Transferring across a shared side -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a point, smooth agreement to one side, enough for all jet transfers.
Typically used when extensions are through a wall/slab boundary but equations
are imposed only on the physical side. -/
structure Touch (g g' : E → F) (y : E) : Prop where
  left : ContDiffAt ℝ ∞ g y
  right : ContDiffAt ℝ ∞ g' y
  freq : ∃ᶠ z in 𝓝 y, g =ᶠ[𝓝 z] g'

variable {g g' : Hy (E → F)} {y : Hy E} {z : Hy G}

lemma Touch.zero {g g' : E → F} {y : E} (h : Touch g g' y) (k : ℕ) :
    jnorm k (g-g') y = 0 :=
  isClosed_singleton.mem_of_frequently_of_tendsto
    (h.freq.mono fun _ ht =>
      (jnorm_congr (ht.mono fun _ he => sub_eq_zero.mpr he)).trans jnorm_zero_fun)
    (((h.left.sub h.right).of_le kInf).continuousAt_jnorm)

lemma touching (ht : Ev (Touch g g' y))
    {X : Hy (G → E)} (he : Ev (X z = y)) (hd : Ev (ContDiffAt ℝ k X z))
    (hg : JetAt b k A (g' ∘ X) z) :
    JetAt b k A (g ∘ X) z := by
  have h : JetAt b k A ((g-g') ∘ X) z := by
    apply JetAt.of_bound (show 0 ≲[b] A by aprice [])
    exact ((ht.and he).and hd).mono fun ⟨⟨ht',he'⟩,hd'⟩ => by
      rw [← he'] at ht'
      have cd : ContDiffAt ℝ k (g - g') (X z) := (ht'.left.sub ht'.right).of_le kInf
      exact ⟨cd.comp _ hd', by simpa [ht'.zero k] using jnorm_comp cd hd'⟩
  simpa [Function.comp_def] using h.add hg

lemma tight_touch {q : Hy (E → ℝ)}
    (hg : Tight b k q l w y A g') (ht : Ev (Touch g g' y)) : Tight b k q l w y A g :=
  fun _ _ _ _ hp => touching ht hp.through hp.cd (hg hp)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℝ E] in
lemma freqGerm {g g' : E → F} {y : E} {S : Set E}
    (hy : y ∈ closure S) (hs : IsOpen S)
    (he : ∀ᶠ z in 𝓝 y, z ∈ S → g z = g' z) : ∃ᶠ z in 𝓝 y, g =ᶠ[𝓝 z] g' :=
  ((mem_closure_iff_frequently.mp hy).and_eventually he.eventually_nhds).mono fun _ h =>
    (hs.eventually_mem h.1).mp h.2

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma freqPlate {g g' : V 4 → F} {x : V 4} {s t : ℝ}
    (h : s < t) (hx : x ∈ plate (Icc s t))
    (he : ∀ᶠ y in 𝓝 x, y ∈ plate (Icc s t) → g y = g' y) :
    ∃ᶠ y in 𝓝 x, g =ᶠ[𝓝 y] g' :=
  freqGerm (denseCore h hx) (openCore isOpen_Ioo)
    (he.mono fun _ he' hy => he' (core_plate Ioo_subset_Icc_self hy))

lemma touch_slab {g g' : ESU → F} {x : V 4} {s t : ℝ}
    (hg : CmAt ESU ∞ g (ESU.exp x)) (hg' : CmAt ESU ∞ g' (ESU.exp x))
    (h : s < t) (hx : x ∈ plate (Icc s t))
    (he : EqOn g g' (iSlab (Icc s t))) :
    Touch (read g) (read g') x :=
  ⟨cd_read hg, cd_read hg', freqPlate h hx (.of_forall fun _ hy => he (mapsExp hy))⟩

/-! ## Continuous bootstrap

Often we have a battery of box estimates to prove, on growing plates
(i.e. slabs of increasing upper time). We'll exploit the fact that the
estimates are equivalent to one real price being in a budget; moreover
this price can be chosen to depend continuously on the point. We can
bootstrap them all at once with an argument of the form "given the estimates
in a larger budget, they all hold even in the baseline budget".
-/

abbrev Across (K : Hy (Set (V 4))) (P : Hy (V 4) → Prop) : Prop :=
  ∀ ⦃x : Hy (V 4)⦄, Ev (x ∈ K) → P x

def Metered (b : Budget) (K : Hy (Set (V 4))) (P : Budget → Hy (V 4) → Prop) : Prop :=
  ∃ d : Hy (V 4 → ℝ), Across K fun x =>
    Ev (ContinuousAt d x) ∧ ∀ c : Budget, b ≤ c → (P c x ↔ d x ≲[c] 1)

variable {c : Budget} {K L : Hy (Set (V 4))}
    {P R : Budget → Hy (V 4) → Prop}

lemma Metered.mono (h : Metered b K P) (hs : Ev (L ⊆ K)) : Metered b L P := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d, fun _ hx => hd ((hx.and hs).mono fun hy => hy.2 hy.1)⟩

lemma Metered.congr (h : Metered b K P) (he : ∀ c x, R c x ↔ P c x) : Metered b K R := by
  simpa only [show R = P by ext; exact he _ _]

lemma Metered.and (h : Metered b K P) (g : Metered b K R) :
    Metered b K (fun c x => P c x ∧ R c x) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := g
  refine ⟨fun x => max |d x| |e x|, fun x hx => ⟨((hd hx).1.and (he hx).1).mono fun h' =>
    h'.1.abs.max h'.2.abs, fun c bc => ?_⟩⟩
  change P c x ∧ R c x ↔ max |d x| |e x| ≲[c] 1
  rw [(hd hx).2 c bc, (he hx).2 c bc]
  constructor
  · intro h'
    aprice [h']
  · intro h'
    constructor <;> aprice [h']

lemma Metered.close (h : Metered b K P)
    (hs : Ev (L ⊆ K ∧ K ⊆ closure L)) (hL : Across L (P b)) : Across K (P b) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨C,hC,_,hb⟩ := b.uniform (· ∈ L) d (fun _ => 1) fun _ hx =>
    ((hd ((hx.and hs).mono fun hy => hy.2.1 hy.1)).2 b le_rfl).mp (hL hx)
  intro x hx
  apply ((hd hx).2 b le_rfl).mpr
  apply b.of_at hC
  filter_upwards [hx, hs, (hd hx).1, hb] with i hx' hs' hc hb'
  exact isClosed_Iic.mem_of_frequently_of_tendsto
    ((mem_closure_iff_frequently.mp (hs'.2 hx')).mono hb') hc.abs

private lemma first_exit {s t r B : ℝ} {d : V 4 → ℝ}
    (hs : r ∈ Ioc s t)
    (hc : ∀ x ∈ plate (Icc s t), ContinuousAt d x)
    (h0 : ∀ x ∈ plate (Icc s r), |d x| < B)
    (h : ∀ u ∈ Icc r t, (∀ x ∈ plate (Icc s u), |d x| ≤ B) →
      ∀ x ∈ plate (Icc s u), |d x| < B) :
    ∀ x ∈ plate (Icc s t), |d x| ≤ B := by
  intro x hx
  by_contra! bad
  have hK := compactPlate (I := Icc s t) isCompact_Icc
  have compact : IsCompact {x ∈ plate (Icc s t) | B ≤ |d x|} :=
    hK.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
      (fun _ hy => (hc _ hy).abs.continuousWithinAt)
      hK.isClosed isClosed_Ici) inter_subset_left
  obtain ⟨y,⟨hy,hbad⟩,hmin⟩ :=
    compact.exists_isMinOn ⟨x,hx,bad.le⟩ (continuous_apply 0).continuousOn
  have hr : r ≤ y 0 := le_of_not_gt fun hl =>
    hbad.not_gt (h0 y ⟨⟨hy.1.1,hl.le⟩,hy.2⟩)
  have sub := plate_mono (Icc_subset_Icc (le_refl s) hy.1.2)
  refine hbad.not_gt (h _ ⟨hr,hy.1.2⟩ ?_ y ⟨⟨hy.1.1,le_rfl⟩,hy.2⟩)
  intro z hz
  refine isClosed_Iic.mem_of_frequently_of_tendsto
    ((mem_closure_iff_frequently.mp (denseCore (hs.1.trans_le hr) hz)).mono ?_)
    (hc _ (sub hz)).abs
  intro p hp
  show |d p| ≤ B
  by_contra! hgt
  exact hp.1.2.not_ge (hmin ⟨sub (core_plate Ioo_subset_Icc_self hp),hgt.le⟩)

/-- Simultaneous bootstrap on growing plates. -/
theorem Metered.bootstrap {s t r : Hy ℝ} (h : Metered b (plate (Icc s t)) P) (bc : b < c)
    (hs : Ev (r ∈ Ioc s t))
    (h0 : Across (plate (Icc s r)) (P b))
    (step : ∀ u : Hy ℝ, Ev (u ∈ Icc r t) →
      Across (plate (Icc s u)) (P c) → Across (plate (Icc s u)) (P b)) :
    Across (plate (Icc s t)) (P b) := by
  have gap : ¬ (∀ C : Hy ℝ, c.ok C → b.ok C) := bc.not_ge
  push Not at gap
  obtain ⟨C,hC,hn⟩ := gap
  obtain ⟨d,hd⟩ := h
  have cont : Ev (∀ x ∈ plate (Icc s t), ContinuousAt d x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => (hd hx).1
  have full {u : Hy ℝ} (hu : Ev (u ≤ t)) {x : Hy (V 4)} (hx : Ev (x ∈ plate (Icc s u))) :
      Ev (x ∈ plate (Icc s t)) :=
    (hu.and hx).mono fun h' => plate_mono (Icc_subset_Icc le_rfl h'.1) h'.2
  have weak {u : Hy ℝ} (hu : Ev (u ≤ t))
      (h : Ev (∀ x ∈ plate (Icc s u), |d x| ≤ |C|)) :
      Across (plate (Icc s u)) (P c) :=
    fun _ hx => ((hd (full hu hx)).2 _ bc.le).mpr <|
      c.bound_one.mpr <| c.down ((h.and hx).mono fun h' => h'.1 _ h'.2) hC
  have strong {u : Hy ℝ} (hu : Ev (u ≤ t))
      (h : Across (plate (Icc s u)) (P b)) :
      Ev (∀ x ∈ plate (Icc s u), |d x| < |C|) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have ok := b.bound_one.mp (((hd (full hu hx)).2 b le_rfl).mp (h hx))
    by_contra h'
    exact hn (b.down ((ev_not.mpr h').mono le_of_not_gt) ok)
  have move : Ev (∀ u ∈ Icc r t, (∀ x ∈ plate (Icc s u), |d x| ≤ |C|) →
      ∀ x ∈ plate (Icc s u), |d x| < |C|) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => ev_imp.mpr fun hw =>
      strong hu.right (step u hu (weak hu.right hw))
  refine step t (hs.mono fun h' => ⟨h'.2,le_rfl⟩) (weak (.of_forall le_rfl) ?_)
  filter_upwards [hs, cont, strong hs.right h0, move] with i hs' hc hstart hm
  exact first_exit hs' hc hstart hm

def Boxes (b : Budget) (K : Hy (Set (V 4))) (q : Hy (V 4 → ℝ)) (l : Hy ℝ)
    (W : Hy (V 4 → ℝ)) : Prop :=
  ∃ τ : Hy (V 4 × ℝ → ℝ), Across K fun x =>
    BoxOK b q up τ l (W x) x ∧ Ev (ContinuousAt W x)

lemma TrimBoxes {s t m : Hy ℝ} (h : Trim b l m)
    (hq : Across (plate (Icc s t)) (fun x => Regular b q up x)) :
    Boxes b (plate (Icc s t)) q l (width l m ∘ q) := by
  have hq' : Ev (∀ x ∈ plate (Icc s t), ContDiffAt ℝ ∞ q x ∧ 0 < fderiv ℝ q x up) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => (hq hx).smooth.and (hq hx).pos
  obtain ⟨τ,ht⟩ := ev_exists.mp (hq'.mono fun h' =>
    exists_hit (compactPlate isCompact_Icc) (convexPlate (convex_Icc _ _)) h')
  refine ⟨τ, fun x hx => ⟨⟨hq hx, ?_, h.pos.and (h.positive _), h.thin _, h.small⟩,
    (hq hx).smooth.mono fun hc => continuous_width.continuousAt.comp hc.continuousAt⟩⟩
  exact (ht.and hx).mono fun h' => h'.1 _ _ (by simpa using h'.2)

namespace Boxes

variable {W : Hy (V 4 → ℝ)} (h : Boxes b K q l W)
include h

lemma meterVar (k : ℕ) {D : Hy (V 4 → ℝ)} {g : Hy (V 4 → F)}
    (hg : Across K (fun x => Ev (ContDiffAt ℝ ∞ g x)))
    (hD : Across K (fun x => Ev (ContinuousAt D x ∧ 0 < D x))) :
    Metered b K (fun c x => Tight c k q l (W x) x (D x) g) := by
  obtain ⟨τ,hτ⟩ := h
  refine ⟨fun x => jnorm k (g ∘ box q up τ l (W x) x) 0 / D x, fun x hx => ?_⟩
  obtain ⟨hb,hW⟩ := hτ hx
  constructor
  · filter_upwards [hb.hit, hb.smooth, hg hx, hW, hD hx] with i hi hq hc hw hd
    exact ((hi.continuous_jnorm_box hq hc k).comp (f := fun y => (y,W y))
      (continuousAt_id.prodMk hw)).div hd.1 hd.2.ne'
  · intro c bc
    change Tight c k q l (W x) x (D x) g ↔
      jnorm k (g ∘ box q up τ l (W x) x) 0 / D x ≲[c] 1
    rw [(hb.mono_budget bc).tight_iff]
    constructor
    · intro j
      aprice [j.bound, (hD hx).right]
    · intro hj
      refine ⟨?_, by aprice [hj, (hD hx).right]⟩
      filter_upwards [(hb.probe k).through, (hb.probe k).cd, hg hx] with i he hc hcx
      rw [← he] at hcx
      exact (hcx.of_le kInf).comp _ hc

lemma low (k : ℕ) {g : Hy (V 4 → F)}
    (hp : Ev (0 < A)) (hg : Across K (fun x => Ev (ContDiffAt ℝ ∞ g x))) :
    Metered b K (fun c x => Tight c k q l (W x) x A g) :=
  h.meterVar k (D := fun _ => A) hg fun _ _ =>
    hp.mono fun hp' => ⟨continuousAt_const,hp'⟩

lemma mid (k : ℕ) {g : Hy (V 4 → F)}
    (hp : Ev (0 < A)) (hg : Across K (fun x => Ev (ContDiffAt ℝ ∞ g x))) :
    Metered b K (fun c x => Tight c k q l (W x) x (A / W x) g) := by
  refine h.meterVar k (D := fun x => A / W x) hg fun x hx => ?_
  obtain ⟨_,hτ⟩ := h
  filter_upwards [(hτ hx).1.scales.right, (hτ hx).2, hp] with i hw hc hp'
  exact ⟨continuousAt_const.div hc hw.ne', div_pos hp' hw⟩

end Boxes

/-! ## Arithmetic and spending -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.cashAway (hg : JetAt c k A g y) (h : A ≺[c] B) :
    JetAt b k B g y :=
  ⟨hg.cd, b.of_bound (show jnorm k g y ≺[c] B by aprice [hg.bound,h]).strict.bound⟩

namespace Ruler

variable {p : Hy (E → ℝ)}

lemma Probe.raise {X : Hy (G → E)} (hp : Probe b k p l w y X)
    (bc : b ≤ c) : Probe c k p l w y X :=
  ⟨hp.through,hp.mov.mono_budget bc,hp.shift.mono_budget bc⟩

namespace Tight

lemma cash (hg : Tight c k p l w y A g) (bc : b ≤ c) (h : A ≺[c] B) :
    Tight b k p l w y B g :=
  fun _ _ _ _ hp => (hg (hp.raise bc)).cashAway h

lemma sub (hg : Tight b k p l w y A g) (hg' : Tight b k p l w y A g') :
    Tight b k p l w y A (fun t => g t - g' t) :=
  fun _ _ _ _ hp => (hg hp).sub (hg' hp)

lemma add (hg : Tight b k p l w y A g) (hg' : Tight b k p l w y A g') :
    Tight b k p l w y A (fun t => g t + g' t) :=
  fun _ _ _ _ hp => (hg hp).add (hg' hp)

lemma map (L : F →L[ℝ] G) (hg : Tight b k p l w y A g) :
    Tight b k p l w y A (fun t => L (g t)) :=
  fun _ _ _ _ hp => (hg hp).map L

lemma zero : Tight b k p l w y A (fun _ => (0 : F)) :=
  fun _ _ _ _ _ => JetAt.zero

lemma prodMk {u : Hy (E → G)}
    (hg : Tight b k p l w y A g) (hu : Tight b k p l w y A u) :
    Tight b k p l w y A (fun t => (g t,u t)) :=
  fun _ _ _ _ hp => (hg hp).prodMk (hu hp)

lemma pi {ι : Type} [Fintype ι] {u : Hy (E → ι → F)}
    (hu : ∀ i, Tight b k p l w y A (fun t => u t i)) :
    Tight b k p l w y A u :=
  fun _ _ _ _ hp => JetAt.pi fun i => hu i hp

lemma fst {u : Hy (E → F × G)} (hu : Tight b k p l w y A u) :
    Tight b k p l w y A (fun t => (u t).1) :=
  fun _ _ _ _ hp => (hu hp).fst

lemma snd {u : Hy (E → F × G)} (hu : Tight b k p l w y A u) :
    Tight b k p l w y A (fun t => (u t).2) :=
  fun _ _ _ _ hp => (hu hp).snd

end Tight

end Ruler

end ADS.Action.Strip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
