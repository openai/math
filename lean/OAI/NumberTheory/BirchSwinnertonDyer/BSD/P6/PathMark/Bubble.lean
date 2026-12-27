module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.CharacterLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Patch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.BundleScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Space.Sphere.Sphere
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PerIntegration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Positivity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered

/-!
# Evaluation by a pair of cubes with a positive univalent patch

We need the Plate classic trace of ch₁(O(1)) to be *exactly* 1.
Character gives this normalization by explicit evaluation on a pair
of singular cubes; here we link that evaluation to classic.

In general on a connected compact oriented manifold, a pair of cubes
whose difference is a cycle computes the trace if the first cube has a
point in its interior, mapping with positive Jacobian and unique in
its fiber even over both cubes. Test against a form concentrated near
the image of that point and use the change of variables formula.

For the explicit sphere we check the Jacobian condition on a boundary
ray first, then move to nearby interior points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open Plate Filter _root_.Topology Topology

namespace Bubble
open Stage Orientation Set Sing

variable {X : Type} [TopologicalSpace X] {A : Stage X} {o : A.Orientation}
  {n : ℕ}

abbrev cells (n : ℕ) := Fin n → ℝ
abbrev box (n : ℕ) : Set (cells n) := Icc 0 1
abbrev grid (n : ℕ) : (boxRoom n).Orientation :=
  (Axis.ofBasis (Pi.basisFun ..)).room

variable {p q : cells n → X} (hp : (boxRoom n).Smooth A p) (hq : (boxRoom n).Smooth A q)

include hp in
lemma positive {a : A.Form} (ha : A.Test a) {U : Set (cells n)}
    (op : IsOpen U) (sub : U ⊆ box n) (inj : InjOn p U)
    (sg : ∀ x ∈ U, (grid n).PreservesAt o p x)
    (src : box n ∩ p ⁻¹' A.supp a ⊆ U)
    (tgt : A.supp a ⊆ p '' U) :
    boxIntegral ((boxRoom n).pull A p a) = o.integral a := by
  classical
  let b : (boxRoom n).Form := @Set.indicator _ (Blade (cells n)) _ (box n) ((boxRoom n).pull A p a)
  have hi : IsCompact (box n ∩ p ⁻¹' A.supp a) :=
    isCompact_Icc.inter_right ((A.isClosed_supp a).preimage hp.continuous)
  have hs : (boxRoom n).supp b ⊆ box n ∩ p ⁻¹' A.supp a := by
    refine closure_minimal ?_ hi.isClosed
    intro x hx
    change b x ≠ 0 at hx
    have h : x ∈ box n := not_not.mp (fun h => hx (indicator_of_notMem h _))
    refine ⟨h, subset_closure ?_⟩
    intro e
    apply hx
    change a (p x) = 0 at e
    rw [show b x = _ from indicator_of_mem h _, pull_apply, e, map_zero]
  have ht := test_of_subset hi hs (fun x hx =>
    ((ha.good _).pull (hp x)).congr (mem_of_superset (op.mem_nhds (src hx))
      (fun _ hy => (indicator_of_mem (sub hy) _).symm)))
  calc
    _ = boxIntegral b := boxIntegral_congr (fun _ h => (indicator_of_mem h _).symm)
    _ = _ := by
      rw [boxIntegral_eq_roomInt (fun _ h => indicator_of_notMem h _), ← integral_room _ ht]
      exact ((grid n).integral_change o op inj sg ht ha (hs.trans src) tgt
        (fun _ h => indicator_of_mem (sub h) _))

lemma testOne (d : ∀ x, A.dim x = n) {y : X} {V : Set X} (v : V ∈ 𝓝 y) :
    ∃ a : A.dR, A.dR.Cycle a ∧ A.dR.Deg n a ∧ A.Test a.val ∧ A.supp a.val ⊆ V ∧
      o.integral a.val = 1 := by
  obtain ⟨a, ha, hv, e⟩ := o.exists_test_integral_one v
  have l : A.dR.LE n := A.dR_le (fun x => by rw [d])
  have t : A.topPart a = A.part n a := funext fun x => by rw [topPart_apply, d, part_apply]
  rw [← o.integral_topPart, t] at e
  let b := A.dR.part n ⟨a, ha.good⟩
  have db : A.dR.Deg n b := A.dR.deg_part _ _
  exact ⟨b, l (by omega) db.d, db, ha.part n, (A.supp_part ..).trans hv, e⟩

variable {x : cells n}
  (hx : box n ∈ 𝓝 x)
  (plus : (grid n).PreservesAt o p x)
  (once : ∀ u ∈ box n, p u = p x → u = x)
  (miss : ∀ u ∈ box n, q u ≠ p x)
  (d : ∀ x, A.dim x = n)

include hp hq hx plus once miss d

lemma exists_form :
    ∃ a : A.dR, A.dR.Cycle a ∧ A.dR.Deg n a ∧ o.integral a.val = 1 ∧
      integrateRaw A a (sCube hp - sCube hq) = 1 := by
  have : T2Space X := A.t2
  obtain ⟨_, h⟩ := plus.localIso
  obtain ⟨f, hx, _, rfl, _, sub, _⟩ := h.exists_map_sub (inter_mem hx plus.eventually) univ_mem
  have v : f '' f.source \ (f '' (box n \ f.source) ∪ q '' box n) ∈ 𝓝 (f x) := by
    apply sdiff_mem
    · exact (f.isOpen_image_of_subset_source f.open_source Subset.rfl).mem_nhds ⟨_, hx, rfl⟩
    · refine ((isCompact_Icc.diff f.open_source).image hp.continuous).union
        (isCompact_Icc.image hq.continuous) |>.isClosed |>.isOpen_compl |>.mem_nhds ?_
      rintro (⟨u, hu, e⟩|⟨u, hu, e⟩)
      · obtain rfl := once u hu.1 e
        exact hu.2 hx
      · exact miss u hu e
  obtain ⟨a, ca, da, ha, hs, e⟩ := testOne (o := o) d v
  refine ⟨a, ca, da, e, ?_⟩
  rw [map_sub, integrateRaw_sCube, integrateRaw_sCube, positive hp ha f.open_source
    (sub.trans inter_subset_left) f.injOn (fun _ h => (sub h).2)
    (fun u hu => not_not.mp (fun hm => (hs hu.2).2 (.inl ⟨u, ⟨hu.1, hm⟩, rfl⟩)))
    (fun _ h => (hs h).1), e, sub_eq_self]
  rw [← boxIntegral_zero n]
  apply boxIntegral_congr
  intro u hu
  have k : a.val (q u) = 0 :=
    not_not.mp (fun hm => (hs (subset_closure hm)).2 (.inr ⟨u, hu, rfl⟩))
  rw [pull_apply, k, map_zero]
  rfl

variable [CompactSpace X] [ConnectedSpace X]
  (hc : (SmCh A).Cycle (sCube hp - sCube hq))

lemma evalC {y : Betti X ℂ} (dy : (Betti X ℂ).Deg n y) :
    o.classic ℂ y =
      bEval X ℂ y ((Ch X).cl _ ((forgetCh A).cycle hc)) := by
  obtain ⟨a, ca, da, ia, ba⟩ := exists_form hp hq hx plus once miss d
  let z := A.per (A.dR.cl a ca)
  have dz := A.per.deg₀ (da.cl ca)
  have iz : o.classic ℂ z = 1 := (o.classic_per d ca).trans ia
  let r := o.classic ℂ y
  have e : (⟨y, dy⟩ : (Betti X ℂ).slice n) = ⟨r • z, dz.smul _⟩ :=
    (o.classic_top_bijective d ℂ).1 (show r = o.classic ℂ (r • z) by
      rw [classic_smul, iz, smul_eq_mul, mul_one])
  rw [show y = r • z from congrArg Subtype.val e, classic_smul, iz,
    bEval_linear X ℂ ℂ, DG.dualOver.smul_apply, bEval_per _ a ca _ hc, ba]
  rfl

lemma eval {y : Betti X ℚ} (dy : (Betti X ℚ).Deg n y) :
    o.classic ℚ y =
      bEval X ℚ y ((Ch X).cl _ ((forgetCh A).cycle hc)) := by
  let u := (algebraMap ℚ ℂ).toAddMonoidHom
  apply (show Function.Injective u from (algebraMap ℚ ℂ).injective)
  rw [←classic_bCoeff, evalC hp hq hx plus once miss d hc ((bCoeff _ u).deg₀ dy),
    bEval_bCoeff]

end Bubble

namespace Character.Space.Sphere

/-! The normalized standard sphere of Character evaluates by Plate trace. -/
open Common Stage Orientation Set Sing Bubble Real
open scoped Common.Analytic

def rad (t : ℝ) : cells 2 := ![(2*π)⁻¹, t]

lemma disk_rad :
    (grid 2).PreservesAt (Salon ℂ).orientation (disk true) (rad 0) := by
  refine ⟨smooth_disk _ _, ?_⟩
  change (Axis.tuple 2).Preserves (Turn.std ℂ).axis
    ((Room _).D (Room _) (disk true) (rad 0))
  rw [D_room, (Axis.frame_tuple 2).preserves_iff]
  let c (i : Fin 2) := Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i)
  have d := ((c 0).hasFDerivAt (x := rad 0)).mul
    (((c 1).hasFDerivAt (x := rad 0)).mul_const (spin true)).cexp
  change HasFDerivAt (disk true) _ _ at d
  rw [d.fderiv]
  convert! Turn.frame_complex using 1
  simp [List.ofFn_succ, c, rad, spin]
  field_simp

lemma enter (z) :
    (Salon ℂ).orientation.PreservesAt (scene (QP.ga ℚ)).orientation (fun z => z) z := by
  have : (Salon ℂ).LocalIso (scene (QP.ga ℚ)) (fun z => z) (fun z => z) z := by
    exact ⟨⟨⟨.rfl, .rfl⟩, hol_enter.smooth _, hol_exit.smooth _⟩, hol_enter z⟩
  exact this.preservesAt

lemma panel_rad : (grid 2).PreservesAt (scene (Space 2)).orientation (panel true) (rad 0) := by
  have he z := (leftChart.incl.hol_pt archQ z).preservesAt (by
    rw [QP.Hom.D_pt]
    exact leftChart.incl.hom.bijective_tangent z)
  exact disk_rad.trans ((enter _).trans (he _))

lemma exists_center :
    ∃ x : cells 2, (∀ i, x i ∈ Ioo 0 1) ∧
      (grid 2).PreservesAt (scene (Space 2)).orientation (panel true) x := by
  have c : Continuous rad := continuous_pi fun i => by
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  obtain ⟨t, ht, h⟩ := ((eventually_mem_set.mpr
      (Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one))).and
    ((c.continuousAt.mono_left nhdsWithin_le_nhds).eventually panel_rad.eventually)).exists
  refine ⟨_, fun i => ?_, h⟩
  fin_cases i
  · change (2*π)⁻¹ ∈ _
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith [Real.two_le_pi])⟩
  · exact ht

variable {x : cells 2} (hx : ∀ i, x i ∈ Ioo 0 1) {u} (hu : u ∈ box 2)

lemma disk_norm (b) {y : cells 2} (hy : 0 ≤ y 0) : ‖disk b y‖ = y 0 := by
  cases b <;> simp [disk, spin, Complex.norm_exp, abs_of_nonneg hy]

include hx hu in
lemma once (h : panel true u = panel true x) : u = x := by
  have l := panel_left u
  rw [h] at l
  have e : disk true u = disk true x := by
    simpa using l.cross (panel_left x) 1 0
  have h₀ := congrArg norm e
  rw [disk_norm _ (hu.1 0), disk_norm _ (hx 0).1.le] at h₀
  rw [disk, disk, h₀] at e
  have hp : (x 0 : ℂ) ≠ 0 := by exact_mod_cast (hx 0).1.ne'
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hp e)
  rw [spin, ←add_mul] at hn
  have hu₁ : u 1 = x 1 + n := by
    exact_mod_cast mul_right_cancel₀ (by simp [pi_ne_zero]) hn
  have h₁ : -1 < n := by
    exact_mod_cast (show -1 < (n:ℝ) by linarith [(hx 1).2, show (0:ℝ) ≤ u 1 from hu.1 1])
  have h₂ : n < 1 := by
    exact_mod_cast (show (n:ℝ) < 1 by linarith [(hx 1).1, show u 1 ≤ 1 from hu.2 1])
  funext i
  fin_cases i
  · exact h₀
  · simpa [show n=0 by omega] using hu₁

include hx hu in
lemma miss (h : panel false u = panel true x) : False := by
  have l := panel_right u
  rw [h] at l
  have e := congrArg norm (l.cross (panel_left x) 0 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, norm_one,
    disk_norm _ (hu.1 0), disk_norm _ (hx 0).1.le] at e
  nlinarith [(hx 0).1, (hx 0).2, show u 0 ≤ 1 from hu.2 0]

lemma connected : ConnectedSpace ((Space 2).space.pt archQ) := by
  have ga : ConnectedSpace ((QP.ga ℚ).space.pt archQ) :=
    Function.Surjective.connectedSpace
      (f := fun z : ℂ => show (QP.ga ℚ).space.pt archQ from z)
      (fun y => ⟨y, rfl⟩) hol_enter.continuous
  have u : range (leftChart.incl.hom.app archQ) ∪ range (rightChart.incl.hom.app archQ) = univ :=
    shut_join archQ
  erw [connectedSpace_iff_univ, ← u]
  apply IsConnected.union _ (isConnected_range (leftChart.incl.hom.continuous_app archQ))
    (isConnected_range (rightChart.incl.hom.continuous_app archQ))
  exact ⟨_, ⟨(1:ℂ), rfl⟩, ⟨(1:ℂ), (rightChart.coords _ (1:ℂ)).unique
    (leftChart.coords _ (1:ℂ))⟩⟩

lemma classic [CompactSpace ((Space 2).space.pt archQ)]
    {y : (Space 2).BQ} (dy : (Space 2).BQ.Deg 2 y) :
    (scene (Space 2)).orientation.classic ℚ y =
      bEval _ ℚ y Sphere.orientation := by
  have := connected
  obtain ⟨x, hx, h⟩ := exists_center
  have d : ∀ z, (scene (Space 2)).dim z = 2 := by
    intro z
    rw [←Scene.two_cdim, (Space.dim 1).cdim z]
  have v : box 2 ∈ 𝓝 x := by
    rw [box, ← pi_univ_Icc]
    exact set_pi_mem_nhds finite_univ fun i _ => Icc_mem_nhds (hx i).1 (hx i).2
  exact Bubble.eval (smooth_panel true) (smooth_panel false) v h
    (fun _ => once hx) (fun _ => miss hx) d globe_cycle dy

end Character.Space.Sphere

namespace Fabric
open Character CategoryTheory Common Stage Orientation Sing
open scoped Common.Analytic

/-! Calibrate the line actually used in Waterline (indexed by Bool). -/
lemma hyper_line_iso : Nonempty (hyper.line ≅ VB.psHyper Bool) := by
  let s (i : Bool) : hyper.line.Sect := Scale.enter (hyper_reg i)
  have val (i x) : VB.Hom.value (s i) x = psVal i x := mul_one (psVal i x)
  have g : VB.PsShows (VB.write s) (𝟙 _) := by
    apply VB.ps_test hyper.line_rank
    · rw [VB.surj_write hyper.line_rank]
      intro x
      obtain ⟨i, hi⟩ := psVal_cover x
      exact ⟨i, by rw [val]; exact hi⟩
    intro x
    refine ⟨LinearEquiv.refl ℂ ℂ, ?_⟩
    simp only [VB.gen_write, val]
    exact coords x
  exact ⟨g.iso⟩

lemma classic_reindex (e : Bool ≃ Fin 2)
    [CompactSpace ((Space 2).space.pt archQ)] [CompactSpace (Plane.space.pt archQ)]
    (y : (Space 2).BQ) :
    (Plane.scene archQ).orientation.classic ℚ ((QP.psExtend ℚ e.toEmbedding).BQ y) =
      ((Space 2).scene archQ).orientation.classic ℚ y := by
  let f := QP.psExtend ℚ e.toEmbedding
  have he (S : Type) [CommRing S] (r : ℚ →+* S) : Function.Bijective (f.hom.app r) :=
    ⟨QP.psExtend_injective _ r, fun _ => (QP.psExtend_range _ r _).mpr
      (fun i h => (h (e.surjective i)).elim)⟩
  have : IsIso f.hom.scheme.left := by
    have := (Sch.isIso_scheme_iff _).mpr ((Sch.isIso_iff_app _).mpr (fun _ => he _ _))
    infer_instance
  have hf := f.hom.isOpenEmbedding_app archQ
  have d : ∀ z, ((Space 2).scene archQ).dim z = 2 := by
    intro z
    rw [← Scene.two_cdim, (Space.dim 1).cdim z]
  obtain ⟨x, hx⟩ := (bCompactPush_bijective hf (he ℂ archQ).2 ℚ).2 ((compactFull _ ℚ).H y)
  have yx : (kι _ ℚ).H (bCompactPush hf ℚ x) = y := by
    rw [hx, kι_kFull_H]
  change (Plane.scene archQ).orientation.classic ℚ (bPull hf.continuous ℚ y) = _
  rw [←yx, bPull_bCompactPush, classic_kι, classic_kι, (Plane.scene archQ).orientation.trace_push _ d]
  exact fun z => (f.hol_pt archQ z).preservesAt (by rw [QP.Hom.D_pt]; exact f.hom.bijective_tangent z)

theorem classic_ch [CompactSpace (Plane.space.pt archQ)] :
    (Plane.scene archQ).orientation.classic ℚ
      ((VB.ch (VB.K.obj hyper.line)).wt 1).eval = 1 := by
  let e : Bool ≃ Fin 2 := Fintype.equivOfCardEq (by simp)
  obtain ⟨k⟩ := hyper_line_iso
  have := QP.ps_proj ℚ (Fin 2)
  rw [VB.ch_line hyper.line_rank,
    hyper.line_rank.first_generated (QP.psExtend ℚ e.toEmbedding)
      (k ≪≫ (VB.psExtendIso e.toEmbedding).symm),
    M.eval_comp, M.pull_of, classic_reindex, Space.Sphere.classic (Space.pure_hyper 2).eval_deg]
  exact Space.Sphere.bEval_one _ Space.hyper_shut

end Fabric

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
