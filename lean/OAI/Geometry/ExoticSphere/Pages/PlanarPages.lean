import OAI.Geometry.Manifold.RadialOrientation
import OAI.Topology.HermitianLine.Degree

/-!
We construct the punctured page, its boundary collars and a phase on the associated cylinder.
-/

/-! ## Plane pages -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Pages.PlanarCurves
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
open Set Function Filter TopologicalSpace
open scoped _root_.Topology

variable (n : ℕ)

def punctures : Set ℂ := Set.range fun i : Fin n => (i.val : ℂ)

def puncturedPlane : Set ℂ := (punctures n)ᶜ

lemma finite_punctures : (punctures n).Finite := finite_range _

lemma open_puncturedPlane : IsOpen (PlanarCurves.puncturedPlane n) :=
  (finite_punctures n).isClosed.isOpen_compl

def patch : Opens ℂ := ⟨PlanarCurves.puncturedPlane n, open_puncturedPlane n⟩

def page : Manifold.Collars.OrientedManifold 2 where
  toOpenManifold := smoothPlane.restrict (patch n)
  orientation := Manifold.Orientation.pullOrientation (SmoothStructure.localDiffeoAt_inclusion (patch n)) Manifold.Orientation.complexOrientation
  hausdorff := inferInstanceAs (T2Space ↥(PlanarCurves.puncturedPlane n))
  secondCountable := inferInstanceAs (SecondCountableTopology ↥(PlanarCurves.puncturedPlane n))

lemma positive_val :
    Manifold.Orientation.PreservesOrientation (page n).orientation
      Manifold.Orientation.complexOrientation (Subtype.val : ↥(PlanarCurves.puncturedPlane n) →
        ℂ) :=
  Manifold.Orientation.positive_pullOrientation ..

lemma puncturedPlane_iff {x : ℂ} :
    x ∈ PlanarCurves.puncturedPlane n ↔ ∀ i : Fin n, x ≠ (i.val : ℂ) := by
  simp [PlanarCurves.puncturedPlane, punctures, eq_comm]

variable {n}

def endCoords (i : Option (Fin n)) : ℂ → ℂ :=
  match i with
  | none => Inv.inv
  | some j => fun z => j.val + z

lemma endCoords_inj (i : Option (Fin n)) :
    Injective (endCoords i) := by
  cases i
  · exact inv_injective
  · exact add_right_injective _

lemma positiveAt_endCoords (i : Option (Fin n)) {z : ℂ} (hz : z ≠ 0) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
      Manifold.Orientation.complexOrientation (endCoords i) z := by
  cases i
  · exact Manifold.Orientation.positiveAt_reciprocal hz
  · exact (Manifold.Orientation.positive_complex_add _).pointwise _

/-- Collar in ambient plane, depth variable `d>0`, radius `d/32`. -/
def collarMap (i : Option (Fin n)) (p : Circle × ℝ) : ℂ :=
  endCoords i ((p.2/32) • (p.1 : ℂ))

lemma collarMap_none (p : Circle × ℝ) :
    collarMap (none : Option (Fin n)) p = ((p.2/32) • (p.1 : ℂ))⁻¹ := rfl

lemma collarMap_some (i : Fin n) (p : Circle × ℝ) :
    collarMap (some i) p = i.val + (p.2/32) • (p.1 : ℂ) := rfl

private lemma norm_rad {d : ℝ} (θ : Circle) (hd : 0 < d) :
    ‖(d/32) • (θ : ℂ)‖ = d/32 := by
  simp [abs_of_pos hd]

lemma positiveAt_collarMap (i : Option (Fin n)) {p : Circle × ℝ} (hp : 0 < p.2) :
    Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.rightFirst
        Manifold.Orientation.circleOrientation Manifold.Orientation.realOrientation)
      Manifold.Orientation.complexOrientation (collarMap i) p := by
  have pos :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation (fun x : ℝ => x/32) :=
    Manifold.Orientation.positive_real (by fun_prop) fun _ => by simp
  exact (((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod pos).pointwise p).comp <|
    (Manifold.Orientation.positiveAt_polar p.1 (by positivity)).comp <|
      positiveAt_endCoords _ (norm_pos_iff.mp (by rw [norm_rad _ hp]; positivity))

lemma collarMap_inj (i : Option (Fin n)) {p q : Circle × ℝ}
    (hp : 0 < p.2) (hq : 0 < q.2)
    (e : collarMap i p = collarMap i q) : p = q := by
  have h := endCoords_inj i e
  have g : p.2 = q.2 := by
    have := congrArg norm h
    rw [norm_rad _ hp, norm_rad _ hq] at this
    linarith
  rw [g] at h
  exact Prod.ext (Subtype.ext (smul_right_injective _ (by positivity) h)) g

private lemma unique_collar {i j : Fin n}
    (h : ‖(i.val : ℂ) - j.val‖ < 1) : i = j := by
  norm_cast at h
  apply Fin.ext
  rw [Int.subNatNat_eq_coe] at h
  obtain ⟨lo, hi⟩ := abs_lt.mp h
  omega

/-- Depth at a leg, truncated at 32 at `∞`. Continuous everywhere. -/
def depth (i : Option (Fin n)) (z : ℂ) : ℝ :=
  match i with
  | none => 32 / max 1 ‖z‖
  | some j => 32 * ‖z - j.val‖

lemma depth_continuous (i : Option (Fin n)) : Continuous (depth i) := by
  cases i <;> unfold depth <;> fun_prop (disch := intro; positivity)

lemma puncturedPlane_iff_depth {z : ℂ} :
    z ∈ PlanarCurves.puncturedPlane n ↔ ∀ i : Option (Fin n), 0 < depth i z := by
  rw [puncturedPlane_iff]
  constructor
  · rintro h (_ | j)
    · unfold depth; positivity
    · unfold depth
      have := norm_pos_iff.mpr (sub_ne_zero.mpr (h j))
      positivity
  intro h j e
  specialize h (some j)
  simp [depth, e] at h

lemma depth_pos {z : ℂ} (hz : z ∈ PlanarCurves.puncturedPlane n) (i : Option (Fin n)) :
    0 < depth i z := puncturedPlane_iff_depth.mp hz i

lemma depth_collarMap (i : Option (Fin n)) {p : Circle × ℝ} (hp : p.2 ∈ Ioc (0 : ℝ) 32) :
    depth i (collarMap i p) = p.2 := by
  obtain ⟨h, l⟩ := hp
  cases i with
  | none =>
    rw [depth, collarMap_none, norm_inv, norm_rad _ h, inv_div,
        max_eq_right ((le_div_iff₀ h).mpr (by linarith))]
    field_simp
  | some j =>
    rw [depth, collarMap_some, add_sub_cancel_left, norm_rad _ h]; ring

lemma collarMap_pos {z : ℂ} (hz : z ∈ PlanarCurves.puncturedPlane n)
    {i : Option (Fin n)} (h : depth i z < 32) :
    ∃ θ : Circle, collarMap i (θ, depth i z) = z := by
  have radial (w : ℂ) (hw : w ≠ 0) : ∃ θ : Circle, ‖w‖ • (θ : ℂ) = w := by
    refine ⟨⟨‖w‖⁻¹ • w, ?_⟩, smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) _⟩
    change ‖w‖⁻¹ • w ∈ Metric.sphere (0 : ℂ) 1
    simp [hw]
  cases i with
  | none =>
    unfold depth at h
    have high : 1 < ‖z‖ := by
      by_contra! low
      rw [max_eq_left low, div_one] at h
      exact lt_irrefl _ h
    obtain ⟨θ, e⟩ := radial z⁻¹ (inv_ne_zero (norm_pos_iff.mp (by linarith)))
    refine ⟨θ, ?_⟩
    rw [collarMap_none, depth]
    dsimp only
    rw [max_eq_right high.le,
        show 32 / ‖z‖ / 32 = ‖z⁻¹‖ by rw [norm_inv]; ring,
        e, inv_inv]
  | some j =>
    obtain ⟨θ, e⟩ := radial (z - j.val) (sub_ne_zero.mpr ((puncturedPlane_iff _).mp hz j))
    refine ⟨θ, ?_⟩
    rw [collarMap_some, depth]
    dsimp only
    rw [mul_div_cancel_left₀ _ (by norm_num), e, add_sub_cancel]

variable (hn : n ≤ 3)
include hn

lemma depth_unique {z : ℂ} {i j : Option (Fin n)}
    (hi : depth i z ≤ 8) (hj : depth j z ≤ 8) : i = j := by
  have aux (k : Fin n) (ha : depth (none : Option (Fin n)) z ≤ 8)
      (hb : depth (some k) z ≤ 8) : False := by
    have kc : ‖(k.val : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_natCast]
      exact_mod_cast show k.val ≤ 2 by omega
    unfold depth at ha hb
    have h : ‖z‖ ≤ 3 := by
      linarith [norm_le_norm_sub_add z (k.val : ℂ)]
    rw [div_le_iff₀ (by positivity)] at ha
    linarith [max_le (by norm_num : (1 : ℝ) ≤ 3) h]
  rcases i with _|i <;> rcases j with _|j
  · rfl
  · exact (aux _ hi hj).elim
  · exact (aux _ hj hi).elim
  · apply congrArg some
    apply unique_collar
    simp only [depth] at hi hj
    rw [norm_sub_rev] at hi
    linarith [norm_sub_le_norm_sub_add_norm_sub (i.val : ℂ) z (j.val : ℂ)]

lemma collarMap_mem {p : Circle × ℝ} (hp : p.2 ∈ Ioc (0 : ℝ) 8)
    (i : Option (Fin n)) : collarMap i p ∈ PlanarCurves.puncturedPlane n := by
  rw [puncturedPlane_iff_depth]
  intro j
  by_contra! low
  have g := depth_collarMap i (p := p) ⟨hp.1, hp.2.trans (by norm_num)⟩
  have e := depth_unique hn (g.le.trans hp.2) (low.trans (by norm_num))
  subst j
  exact not_le.mpr (g.symm ▸ hp.1) low

omit hn in
lemma puncturedPlane_nonempty (n : ℕ) : (PlanarCurves.puncturedPlane n).Nonempty := by
  refine ⟨Complex.I, (puncturedPlane_iff _).mpr ?_⟩
  intro i h
  simpa using congrArg Complex.im h

open Classical in
def cuff (i : Option (Fin n)) (p : Circle × ℝ) : (page n).X :=
  if h : collarMap i p ∈ PlanarCurves.puncturedPlane n then ⟨collarMap i p, h⟩
  else ⟨_, (puncturedPlane_nonempty n).some_mem⟩

lemma cuff_val (i : Option (Fin n)) {p : Circle × ℝ}
    (hp : p.2 ∈ Ioc (0 : ℝ) 8) : (cuff i p).1 = collarMap i p := by
  rw [cuff, dite_eq_left (collarMap_mem hn hp i)]

lemma depth_cuff (i : Option (Fin n)) {p : Circle × ℝ}
    (hp : p.2 ∈ Ioc (0 : ℝ) 8) : depth i (cuff i p).1 = p.2 := by
  rw [cuff_val hn _ hp]
  exact depth_collarMap _ ⟨hp.1, hp.2.trans (by norm_num)⟩

lemma positiveAt_cuff (i : Option (Fin n)) {p : Circle × ℝ}
    (hp : p.2 ∈ Ioc (0 : ℝ) 8) :
    Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.rightFirst
        Manifold.Orientation.circleOrientation Manifold.Orientation.realOrientation)
      (page n).orientation (cuff i) p := by
  apply ((positive_val n).pointwise _).of_comp_left Subtype.val_injective
  apply (positiveAt_collarMap i hp.1).germ
  filter_upwards [(positiveAt_collarMap i hp.1).regular.contMDiffAt.continuousAt
      ((open_puncturedPlane n).mem_nhds (collarMap_mem hn hp i))] with q h
  change collarMap i q ∈ PlanarCurves.puncturedPlane n at h
  rw [comp_apply, cuff, dite_eq_left h]

lemma cuff_inj {i j : Option (Fin n)} {p q : Circle × ℝ}
    (hp : p.2 ∈ Ioc (0 : ℝ) 8) (hq : q.2 ∈ Ioc (0 : ℝ) 8)
    (e : cuff i p = cuff j q) : i = j ∧ p = q := by
  have eq : i = j := depth_unique hn ((depth_cuff hn i hp).le.trans hp.2)
    (by rw [e, depth_cuff hn _ hq]; exact hq.2)
  subst j
  exact ⟨rfl, collarMap_inj i hp.1 hq.1 (by rw [← cuff_val hn _ hp, e, cuff_val hn _ hq])⟩

lemma exists_collar_coordinate (i : Option (Fin n)) (x : (page n).X)
    (hx : depth i x.1 ≤ 8) : ∃ θ, cuff i (θ, depth i x.1) = x := by
  obtain ⟨θ, h⟩ := collarMap_pos x.2 (hx.trans_lt (by norm_num))
  exact ⟨θ, Subtype.ext ((cuff_val hn i ⟨depth_pos x.2 _, hx⟩).trans h)⟩

omit hn

variable (n)

def compactCore (d : ℝ) : Set ℂ := {z | ∀ i : Option (Fin n), d ≤ depth i z}

lemma compactCore_mem {d : ℝ} (hd : 0 < d) : compactCore n d ⊆ PlanarCurves.puncturedPlane n :=
  fun _ hz => puncturedPlane_iff_depth.mpr (fun i => hd.trans_le (hz i))

lemma compactCore_compact {d : ℝ} (hd : 0 < d) :
    IsCompact (compactCore n d) := by
  have cl : IsClosed (compactCore n d) := by
    rw [compactCore, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (depth_continuous i)
  apply (isCompact_closedBall (0 : ℂ) (32/d)).of_isClosed_subset cl
  intro z hz
  have h := hz none
  rw [depth, le_div_iff₀ (by positivity)] at h
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hd, mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le).trans h

lemma in_compactCore {K : Set ℂ} (hc : IsCompact K) (hk : K ⊆ PlanarCurves.puncturedPlane n) :
    ∃ d : ℝ, 0 < d ∧ K ⊆ compactCore n d := by
  rcases K.eq_empty_or_nonempty with e|kn
  · exact ⟨1, one_pos, e ▸ empty_subset _⟩
  choose z hz hz' using fun i : Option (Fin n) =>
    hc.exists_isMinOn kn (depth_continuous i).continuousOn
  obtain ⟨j, hj⟩ := Finite.exists_min (fun i => depth i (z i))
  exact ⟨_, depth_pos (hk (hz j)) j, fun _ hx i => (hj i).trans (hz' i hx)⟩

end Pages.PlanarCurves

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.PlanarCurves
open Set Function Filter _root_.Topology TopologicalSpace
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Manifold.Gluing Manifold.Gluing.Rounding Manifold.TangentOrientation Manifold.Cutting
  Manifold.Surface

lemma zero_WIDE : bandEquiv 0 = 0 :=
  show Real.tan (_ * _) = _ by rw [Band.zero_val,zero_mul,Real.tan_zero]

lemma positive_WIDE_symm :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.bandOrientation bandEquiv.symm := by
  apply Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
  apply Manifold.Orientation.positive_real compress_smooth
  intro x
  unfold compress
  rw [deriv_div_const, Real.deriv_arctan]
  positivity

lemma positive_WIDE :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.realOrientation bandEquiv :=
  positive_WIDE_symm.inverse bandEquiv.apply_symm_apply bandEquiv.symm.surjective

abbrev PageCylinder (n : ℕ) := ↥(PlanarCurves.puncturedPlane n) × Manifold.Gluing.Band

variable (n : ℕ)

def ambientEmbedding (p : PageCylinder n) : ℝ × ℂ := (bandEquiv p.2, p.1.1)

def punctureLines (p : ℝ × Fin n) : ℝ × ℂ := (p.1, p.2.val)

lemma op : IsOpenEmbedding (ambientEmbedding n) := by
  have e : ambientEmbedding n = Prod.map bandEquiv Subtype.val ∘ Homeomorph.prodComm _ _ :=
    funext fun _ => Prod.ext rfl rfl
  rw [e]
  exact (bandEquiv.isOpenEmbedding.prodMap
      ((open_puncturedPlane n).isOpenEmbedding_subtypeVal)).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding

lemma isClosedEmbedding_inclusion : IsClosedEmbedding (punctureLines n) := by
    have c : IsClosedEmbedding (fun i : Fin n => (i.val : ℂ)) := by
      apply continuous_of_discreteTopology.isClosedEmbedding
      intro i j e
      exact Fin.ext (Nat.cast_inj.mp e)
    exact IsClosedEmbedding.id.prodMap c

lemma cover : range (ambientEmbedding n) = (range (punctureLines n))ᶜ := by
    ext p
    rcases p with ⟨z, x⟩
    constructor
    · rintro ⟨⟨⟨y, hy⟩, t⟩, e⟩ ⟨⟨w, i⟩, f⟩
      exact hy ⟨i, congrArg Prod.snd (f.trans e.symm)⟩
    · intro h
      have hx : x ∈ PlanarCurves.puncturedPlane n :=
        fun ⟨i, hi⟩ => h ⟨(z, i), Prod.ext rfl hi⟩
      exact ⟨(⟨x, hx⟩, bandEquiv.symm z), Prod.ext (bandEquiv.apply_symm_apply z) rfl⟩

theorem pair : OpenClosedPair (ambientEmbedding n) (punctureLines n) :=
  ⟨op n, isClosedEmbedding_inclusion n, cover n⟩

variable {k : ℕ}

lemma vanish_total (h : k < 3) : Subsingleton (Hc (ℝ × ℂ) k) :=
  vanish_vector (by simpa [Module.finrank_prod] using h)

def boundaryIso (hk : k < 2) : Hc (ℝ × Fin n) k ≃+ Hc (PageCylinder n) (k+1) :=
  AddEquiv.ofBijective ((pair n).delta hk)
    ((pair n).delta_bijective hk (vanish_total (by omega)) (vanish_total (by omega)))

lemma vanish_zero : Subsingleton (Hc (PageCylinder n) 0) :=
  ⟨fun _ _ => push_injective_zero (pair n).openEmbedding ((vanish_total (by decide)).allEq _ _)⟩

lemma vanish_one : Subsingleton (Hc (PageCylinder n) 1) :=
  ⟨fun _ _ => (boundaryIso n (by decide : 0 < 2)).symm.injective (real_zero.allEq _ _)⟩

def degreeZeroIso : Hc (Fin n) 0 ≃+ (Fin n → ℤ) :=
  AddEquiv.ofBijective number
    ⟨number_injective, fun _ => exists_integer continuous_of_discreteTopology eventually_cocompact⟩

def picardIso : Hc (PageCylinder n) 2 ≃+ (Fin n → ℤ) :=
  (boundaryIso n (by decide : 1 < 2)).symm.trans
    ((suspend (by decide : 0 < 2)).symm.trans (degreeZeroIso n))

lemma picardIso_boundaryIso (x : Hc (ℝ × Fin n) 1) (i : Fin n) :
    picardIso n (boundaryIso n (by decide : 1 < 2) x) i =
      degree (pull (proper_verticalLine i) 1 x) := by
  simp only [picardIso, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  obtain ⟨y, rfl⟩ := (suspend (by decide : 0 < 2)).surjective x
  rw [AddEquiv.symm_apply_apply, degree_suspend]
  rfl

variable {n}

theorem picardIso_recipe (u : ℝ × ℂ → Circle)
    (hu : u =ᶠ[cocompact (ℝ × ℂ)] 1)
    (hc : ∀ a, ∀ᶠ t in 𝓝 (punctureLines n a), ContinuousAt u t)
    (f : Fin n → ℤ)
    (hf : ∀ i x, IsPhase (fun t => u (punctureLines n (t, i))) x → degree x = f i) :
    IsLineClass (Line.of (u ∘ ambientEmbedding n)) ((picardIso n).symm f) := by
  have c : Continuous (u ∘ punctureLines n) := continuous_iff_continuousAt.mpr fun a =>
    (hc a).self_of_nhds.comp (isClosedEmbedding_inclusion n).continuous.continuousAt
  have m := hu.comp_tendsto (isProperMap_iff_tendsto_cocompact.mp (pair n).proper).2
  have s := phase_spec _ c m
  have h := (pair n).delta_phase hu hc s
  have e : ((picardIso n).symm f) =
      boundaryIso n (by decide : 1 < 2) (phase _ c m) := by
    apply (picardIso n).injective
    rw [AddEquiv.apply_symm_apply]
    funext i
    rw [picardIso_boundaryIso]
    exact (hf _ _ (s.pull (proper_verticalLine i))).symm
  rw [e]
  exact h

/-! ## Ray phase -/

open scoped Real

def radialPhase (z : ℂ) : Circle := Circle.exp z.arg

lemma radialPhase_mul_norm (z : ℂ) : ‖z‖ * (radialPhase z : ℂ) = z :=
  Complex.norm_mul_exp_arg_mul_I z

lemma radialPhase_continuousAt {z : ℂ} (hz : z ≠ 0) : ContinuousAt radialPhase z := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  have eq (w : ℂ) (hw : w ≠ 0) : w / ‖w‖ = (radialPhase w : ℂ) :=
    (div_eq_iff (by simpa)).mpr ((radialPhase_mul_norm w).symm.trans (mul_comm _ _))
  exact (continuousAt_id.div (by fun_prop) (by simpa)).congr
    (eventually_ne_nhds hz |>.mono eq)

lemma radialPhase_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    radialPhase (z*w) = radialPhase z * radialPhase w := by
  apply Subtype.ext
  apply mul_left_cancel₀ (show (‖z*w‖ : ℂ) ≠ 0 by simp [hz, hw])
  rw [radialPhase_mul_norm, Circle.coe_mul, norm_mul, Complex.ofReal_mul,
     mul_mul_mul_comm, radialPhase_mul_norm, radialPhase_mul_norm]

namespace Ray
open Complex (I slitPlane)

lemma pos_exp {z : ℂ} (hz : z ≠ 0) :
    Circle.exp (π / 2 + z.arg) = radialPhase (I * z) := by
  rw [Circle.exp_add, radialPhase_mul Complex.I_ne_zero hz, radialPhase, Complex.arg_I]
  rfl

lemma neg_exp {z : ℂ} (hz : z ≠ 0) :
    Circle.exp (π / 2 + ((-z).arg + π)) = radialPhase (I * z) := by
  rw [add_comm _ π, ← Complex.arg_I, ← Complex.arg_neg_one, Circle.exp_add, Circle.exp_add]
  change radialPhase I * (radialPhase _ * radialPhase _) = _
  rw [← radialPhase_mul (by simp) (neg_ne_zero.mpr hz), neg_one_mul, neg_neg]
  exact (radialPhase_mul Complex.I_ne_zero hz).symm

def size (z : ℂ) : ℝ := max z.re |z.im|

lemma continuous_size : Continuous size := by unfold size; fun_prop

lemma slit {z : ℂ} (h : 0 < size z) : z ∈ slitPlane :=
  (lt_max_iff.mp h).imp id abs_pos.mp

def cutoffAngle (z : ℂ) : ℝ :=
  min 1 (max 0 (2 * size z - 1)) * (π / 2 + z.arg)

lemma cutoffAngle_large {z : ℂ} (h : 1 ≤ size z) : cutoffAngle z = π / 2 + z.arg := by
  rw [cutoffAngle, min_eq_left (le_max_of_le_right (by linarith)), one_mul]

lemma cutoffAngle_low {z : ℂ} (h : size z ≤ 1/2) : cutoffAngle z = 0 := by
  rw [cutoffAngle, max_eq_left (by linarith), min_eq_right zero_le_one, zero_mul]

lemma continuous_cutoffAngle : Continuous cutoffAngle := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases le_or_gt (size z) 0 with h|h
  · apply continuousAt_const (y := (0 : ℝ)) |>.congr
    filter_upwards [continuous_size.continuousAt
      (gt_mem_nhds (show size z < 1/2 by linarith))] with w hw
    exact (cutoffAngle_low (le_of_lt hw)).symm
  apply ContinuousAt.mul _
    (continuousAt_const.add (Complex.continuousAt_arg (slit h)))
  exact ((continuous_const.min (continuous_const.max
    ((continuous_const.mul continuous_size).sub continuous_const))).continuousAt)

def cutoffPhase (z : ℂ) : Circle :=
  radialPhase (I * z) / Circle.exp (cutoffAngle z)

lemma cutoffPhase_large {z : ℂ} (h : 1 ≤ size z) : cutoffPhase z = 1 := by
  rw [cutoffPhase, cutoffAngle_large h, pos_exp (Complex.slitPlane_ne_zero (slit (by linarith))),
      div_self']

lemma cutoffPhase_cont {z : ℂ} (hz : z ≠ 0) : ContinuousAt cutoffPhase z :=
  ((radialPhase_continuousAt (mul_ne_zero Complex.I_ne_zero hz)).comp
    (continuousAt_const.mul continuousAt_id)).div'
    (Circle.exp.continuous.comp continuous_cutoffAngle).continuousAt

lemma cutoffPhase_degree (a : ℝ) (ha : a ≠ 0) (x : Hc ℝ 1)
    (h : IsPhase (fun t => cutoffPhase ⟨a, -t⟩) x) :
    degree x = if a < 0 then 1 else 0 := by
  let z (t : ℝ) : ℂ := ⟨a, -t⟩
  have cz : Continuous z := by unfold z; simp only [Complex.mk_eq_add_mul_I]; fun_prop
  have nz (t) : z t ≠ 0 := fun e => ha (congrArg Complex.re e)
  have cd := continuous_cutoffAngle.comp cz
  have lo (t) (ht : t ≤ -1) : 1 ≤ size (z t) :=
    le_max_of_le_right (le_trans (by change 1 ≤ -t; linarith) (le_abs_self _))
  have hi (t) (ht : 1 ≤ t) : 1 ≤ size (z t) :=
    le_max_of_le_right (le_trans (by change 1 ≤ - -t; linarith) (neg_le_abs _))
  split_ifs with neg
  · have na : Continuous (fun t => (-z t).arg) := continuous_iff_continuousAt.mpr
      fun t => (Complex.continuousAt_arg
        (show -z t ∈ slitPlane from Or.inl (by rw [Complex.neg_re]; exact neg_pos.mpr neg))).comp (f := -z)
        cz.neg.continuousAt
    apply h.degree_eq (b := fun t => π / 2 + ((-z t).arg + π) - cutoffAngle (z t))
      ((continuous_const.add (na.add continuous_const)).sub cd)
    · funext t
      rw [comp_apply, Circle.exp_sub, neg_exp (nz t)]
      rfl
    · filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
      rw [cutoffAngle_large (lo t ht),
        Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by change 0 < -t; linarith), Pi.zero_apply]
      ring
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [cutoffAngle_large (hi t ht),
        Complex.arg_neg_eq_arg_add_pi_of_im_neg (by change -t < 0; linarith)]
      simp only [tau, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_one]
      ring
  · have pa : Continuous (fun t => (z t).arg) := continuous_iff_continuousAt.mpr
      fun t => (Complex.continuousAt_arg
        (show z t ∈ slitPlane from Or.inl (show 0 < a by grind))).comp cz.continuousAt
    apply h.degree_eq (b := fun t => π / 2 + (z t).arg - cutoffAngle (z t))
      ((continuous_const.add pa).sub cd)
    · funext t
      rw [comp_apply, Circle.exp_sub, pos_exp (nz t)]
      rfl
    · filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
      rw [cutoffAngle_large (lo t ht), sub_self]
      rfl
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [cutoffAngle_large (hi t ht), sub_self, map_zero]

end Ray

namespace Checker

open Ray

variable (f : ℂ → ℝ)

def rotatedPair (p : ℝ × ℂ) : ℂ := ⟨f p.2, -p.1⟩

lemma rotatedPair_cont (h : Continuous f) : Continuous (rotatedPair f) :=
  by unfold rotatedPair; simp only [Complex.mk_eq_add_mul_I]; fun_prop

def correctedPhase : ℝ × ℂ → Circle := cutoffPhase ∘ rotatedPair f

def fieldPhase (p : ℝ × ℂ) : Circle := radialPhase ⟨p.1, f p.2⟩

lemma line_correctedPhase (h : Continuous f) :
    Line.of (correctedPhase f) = Line.of (fieldPhase f) := by
  have c := Circle.exp.continuous.comp (continuous_cutoffAngle.comp (rotatedPair_cont f h))
  have e : correctedPhase f = fieldPhase f / (Circle.exp ∘ cutoffAngle ∘ rotatedPair f) := by
    funext p
    have m : Complex.I * rotatedPair f p = ⟨p.1, f p.2⟩ := by
      apply Complex.ext <;> simp only [rotatedPair, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im] <;> ring
    unfold correctedPhase fieldPhase cutoffPhase; simp only [comp_apply, Pi.div_apply, m]
  rw [e, map_div, Line.has_iff_eq.mp (Line.has_one.mpr c), div_one]

lemma correctedPhase_out (p : ℝ × ℂ) (hp : 1 ≤ f p.2 ∨ 1 ≤ |p.1|) :
    correctedPhase f p = 1 := by
  apply cutoffPhase_large
  simpa [rotatedPair, size, le_max_iff] using hp

lemma correctedPhase_oneAtInfinity (h : f =ᶠ[cocompact ℂ] 1) :
    correctedPhase f =ᶠ[cocompact (ℝ × ℂ)] 1 := by
  obtain ⟨K, hK, k⟩ := mem_cocompact.mp h
  filter_upwards [((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hK).compl_mem_cocompact]
    with p hp
  apply correctedPhase_out
  rcases le_total |p.1| 1 with s|s
  · have e : f p.2 = 1 := k (fun he => hp ⟨abs_le.mp s, he⟩)
    exact Or.inl e.ge
  · exact Or.inr s

lemma correctedPhase_oneAtInfinity_ambientEmbedding
    (h : f ∘ Subtype.val =ᶠ[cocompact ↥(PlanarCurves.puncturedPlane n)] 1) :
    correctedPhase f ∘ ambientEmbedding n =ᶠ[cocompact (PageCylinder n)] 1 := by
  obtain ⟨K, hK, k⟩ := mem_cocompact.mp h
  have m : IsCompact (bandEquiv ⁻¹' Icc (-1) 1) :=
    bandEquiv.isProperMap.isCompact_preimage isCompact_Icc
  filter_upwards [(hK.prod m).compl_mem_cocompact] with p hp
  apply correctedPhase_out
  rcases le_total |bandEquiv p.2| 1 with s|s
  · have e : f p.1.1 = 1 := k (fun he => hp ⟨he, abs_le.mp s⟩)
    exact Or.inl e.ge
  · exact Or.inr s

lemma line_ambientEmbedding (h : Continuous f) :
    Line.of (correctedPhase f ∘ ambientEmbedding n) = Line.of (fieldPhase f ∘
        ambientEmbedding n) := by
  rw [← Line.pull_of (op n).continuous, ← Line.pull_of (op n).continuous, line_correctedPhase f h]

theorem realizes_checkerboard (hf : Continuous f) (small : f =ᶠ[cocompact ℂ] 1)
    (holes : ∀ i : Fin n, f i.val ≠ 0) :
    IsLineClass (Line.of (fieldPhase f ∘ ambientEmbedding n))
      ((picardIso n).symm (fun i => if f i.val < 0 then 1 else 0)) := by
  rw [← line_ambientEmbedding f hf]
  apply picardIso_recipe (correctedPhase f) (correctedPhase_oneAtInfinity f small)
  · intro a
    have nz : rotatedPair f (punctureLines n a) ≠ 0 :=
      fun e => holes a.2 (congrArg Complex.re e)
    have c := rotatedPair_cont f hf
    filter_upwards [c.continuousAt.eventually_ne nz] with p hp
    exact (cutoffPhase_cont hp).comp c.continuousAt
  · intro i x h
    exact cutoffPhase_degree _ (holes i) _ h

end Checker

end Pages.PlanarCurves

end

end OAI.Geometry.ExoticSphere
