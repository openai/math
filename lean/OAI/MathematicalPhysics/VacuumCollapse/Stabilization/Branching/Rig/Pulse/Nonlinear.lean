module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Splitting
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Calibrator
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Nonlinear estimates

This file establishes the rules for the normalized nonlinear operator
`nonlinear`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

/-!
## Quadratic remainder

Keep jet dependence smooth as the amplitude goes through zero.

-/

section
open SmoothBranching.Extensions

open SmoothBranching.WJ

namespace Taylor

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Normalized quadratic remainder on the bundle (amplitude, position, increment). -/
def second (f : E → F) (y : ℝ × E × E) : F :=
  let x := y.2.1
  let v := y.2.2
  if y.1 = 0 then (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) x v v
  else (y.1^2)⁻¹ • (f (x + y.1 • v) - f x - y.1 • fderiv ℝ f x v)

/-- Comparison expression. Average the two orientations just so
the restriction to the diagonal is immediate. -/
def average (f : E → F) (y : ℝ × E × E) : F :=
  let x := y.2.1
  let v := y.2.2
  let z := x + y.1 • v
  let c := chord (chord f)
  (2⁻¹ : ℝ) • (c ((z,x),(x,x)) (v,0) + c ((x,z),(x,x)) (0,v)) v

section

variable {f : E → F} {x : E}

lemma average_zero (h : ContDiffAt ℝ 2 f x) (v : E) :
    second f (0,x,v) = average f (0,x,v) := by
  simp only [second,ite_true,average,zero_smul,add_zero,chord_diag]

  have d : ContDiffAt ℝ 1 (chord f) (x,x) :=
    contDiffAt_chord (by simp; exact h.of_le (by decide)) (by decide)
  have k := ((d.differentiableAt one_ne_zero).hasFDerivAt.comp x (f := fun y => (y,y))
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_id x))).fderiv
  simp only [Function.comp_def,chord_diag] at k
  rw [k,← map_add,Prod.mk_add_mk,add_zero,zero_add]
  rfl

variable {s : Set E}

omit [CompleteSpace F] in
lemma chord_cd {n : ℕ∞ω} (cs : Convex ℝ s)
    (h : ∀ z ∈ s, ContDiffAt ℝ (n+1) f z) (hn : n ≠ ω) :
    ∀ p ∈ s ×ˢ s, ContDiffAt ℝ n (chord f) p :=
  fun _ hp => contDiffAt_chord (fun _ hz => h _ (cs.segment_subset hp.1 hp.2 hz)) hn

lemma average_eq {a : ℝ} {v : E} (cs : Convex ℝ s)
    (h : ∀ z ∈ s, ContDiffAt ℝ 2 f z)
    (hx : x ∈ s) (hz : x+a • v ∈ s) :
    second f (a,x,v) = average f (a,x,v) := by
  by_cases ha : a = 0
  · rw [ha]; exact average_zero (h _ hx) v
  simp only [second,ite_eq_right ha,average]

  let z := x+a • v
  have sl {x y : E} (hx : x ∈ s) (hy : y ∈ s) :=
    chord_apply_sub (fun _ hp => (h _ (cs.segment_subset hx hy hp)).of_le (by decide))
  have term (p w : E × E) (hp : p ∈ s ×ˢ s) (hw : a • w = p - (x,x))
      (he : chord f p (a • v) = f z - f x) :
      chord (chord f) (p,(x,x)) w v =
        (a ^ 2)⁻¹ • (f z - f x - a • fderiv ℝ f x v) := by
    have c : ∀ p ∈ s ×ˢ s, ContDiffAt ℝ 1 (chord f) p :=
      chord_cd cs (fun _ h' => (h _ h').of_le (by decide)) (by decide)
    have e := chord_apply_sub (fun _ h => c _ ((cs.prod cs).segment_subset hp
      (show (x,x) ∈ s ×ˢ s from ⟨hx,hx⟩) h))
    rw [← hw,map_smul,chord_diag] at e
    rw [eq_inv_smul_iff₀ (pow_ne_zero 2 ha),sq,mul_smul,
      ← _root_.smul_apply, e,
      _root_.sub_apply,smul_sub,← map_smul,he]
  rw [_root_.add_apply,term _ _ ⟨hz,hx⟩, term _ _ ⟨hx,hz⟩]

  · rw [eq_inv_smul_iff₀ (by norm_num), two_smul]
  · ext <;> simp
  · apply neg_injective
    rw [← map_neg,show -(a • v) = x-(x+a • v) by abel, sl hx hz, neg_sub]
  · ext <;> simp
  · simpa only [add_sub_cancel_left] using sl hz hx

lemma average_germ {a : ℝ} {v : E}
    (h : ∀ z ∈ segment ℝ x (x + a • v), ContDiffAt ℝ 2 f z) :
    second f =ᶠ[𝓝 (a,x,v)] average f := by
  let g (y : (ℝ × E × E) × ℝ) :=
    AffineMap.lineMap y.1.2.1 (y.1.2.1 + y.1.1 • y.1.2.2) y.2
  have c : Continuous g := by
    simp only [g,AffineMap.lineMap_apply_module]
    fun_prop
  have e : ∀ᶠ y in 𝓝 (a,x,v), ∀ t ∈ Icc (0:ℝ) 1,
      ContDiffAt ℝ 2 f (g (y,t)) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun _ ht =>
      c.continuousAt.eventually ((h _ (lineMap_mem_segment ℝ _ _ ht)).eventually (by decide))
  filter_upwards [e] with y k
  refine average_eq (convex_segment ..) ?_ (left_mem_segment ..) (right_mem_segment ..)
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t,ht,rfl⟩
  exact k t ht

end

variable {β : Budget}

omit [CompleteSpace F] in
lemma chord_jet {s : Hy (Set E)} (cs : Ev (Convex ℝ s)) {f : Hy (E → F)}
    (h : ∀ z : Hy E, Ev (z ∈ s) → AllJetAt β 1 f z) :
    ∀ z : Hy (E × E), Ev (z ∈ s ×ˢ s) → AllJetAt β 1 (chord f) z :=
  fun z hz => AllJetAt.chord (x := z.1) (y := z.2) fun y hy =>
    h y ((cs.and (hz.and hy)).mono fun ⟨c,⟨p,q⟩,e⟩ => c.segment_subset p q e)

lemma second_jet {f : Hy (E → F)} {a : Hy ℝ} {x v : Hy E}
    (hx : ‖x‖ ≲[β] 1) (ha : a ≲[β] 1) (hv : ‖v‖ ≲[β] 1)
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x (x+a • v)) → AllJetAt β 1 f z) :
    AllJetAt β 1 (second f) (a,x,v) := by
  let s : Hy (Set E) := segment ℝ x (x+a • v)
  have cs : Ev (Convex ℝ s) := .of_forall (by intro; exact convex_segment ..)
  have c := chord_jet (cs.mono fun c => c.prod c) (chord_jet cs h)
  have ha' : ‖a‖ ≲[β] 1 := by ugrow [ha]
  have i := AllJetAt.id (((AllJetAt.const (x := (0:Hy ℝ)) ha').prodMk
    ((AllJetAt.const hx).prodMk (.const hv))).val)

  have y := i.snd.fst
  have w := i.snd.snd
  have z := y.add ((i.fst.smul w).mono (by ugrow []))
  have l := y.prodMk y
  have g := ((z.prodMk y).prodMk l).comp_left (c _ (.of_forall
    ⟨⟨right_mem_segment ..,left_mem_segment ..⟩,left_mem_segment ..,left_mem_segment ..⟩))
  have k := ((y.prodMk z).prodMk l).comp_left (c _ (.of_forall
    ⟨⟨left_mem_segment ..,right_mem_segment ..⟩,left_mem_segment ..,left_mem_segment ..⟩))
  have p : AllJetAt β 1 (average f) (a,x,v) :=
    (((((g.clm_apply (w.prodMk .zero)).add
      (k.clm_apply (AllJetAt.zero.prodMk w))).clm_apply w).const_smul .rfl).mono (by ugrow []))
  have d : Ev (∀ z ∈ s, ContDiffAt ℝ 2 f z) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz => (h _ hz 2).cd
  exact p.congr (d.mono fun e => average_germ e)

lemma second_diag_cd {f : E → F} {x : E}
    (hx : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (second f) (0,x,v) := by
  have h : AllJetAt .base 1 (second f) (0,x,v) := second_jet
    (.const _) (.const _) (.const _) (fun z e => by
      simp only [zero_smul,add_zero,segment_same,mem_singleton_iff] at e
      exact (AllJetAt.of_near (x := x) hx tendsto_const_nhds).congr_point
        (e.mono Eq.symm))
  exact contDiffAt_infty.mpr fun n => ev_const.mp (h n).cd

lemma second_cd {f : E → F} {a : ℝ} {x v : E}
    (hx : ContDiffAt ℝ ∞ f x) (hz : ContDiffAt ℝ ∞ f (x+a • v)) :
    ContDiffAt ℝ ∞ (second f) (a,x,v) := by
  by_cases ha : a = 0
  · rw [ha]
    exact second_diag_cd hx v
  have i : ContDiffAt ℝ ∞ id (a,x,v) := contDiffAt_id
  have j := i.snd.fst
  exact ((((i.fst.pow 2).inv (pow_ne_zero _ ha)).smul
    (((hz.comp (a,x,v) (f := fun y : ℝ × E × E => y.2.1 + y.1 • y.2.2)
      (j.add (i.fst.smul i.snd.snd))).sub (hx.comp (a,x,v)
      (f := fun y : ℝ × E × E => y.2.1) j)).sub
      (i.fst.smul (((hx.fderiv_right (by simp)).comp (a,x,v)
        (f := fun y : ℝ × E × E => y.2.1) j).clm_apply i.snd.snd)))).congr_of_eventuallyEq
        ((i.fst.continuousAt.eventually_ne ha).mono fun _ e => by unfold second; exact ite_eq_right e))

end Taylor

/-! ## Operator -/

local notation "J" => Jet2 H

def nonlinear (S : Co) (f : Fabric) (a : ℝ) : Fabric :=
  fun x => decode (S x) *ᵥ Taylor.second (ein 0) (a, j2 (ground S) x, j2 (dress S f) x)

lemma nonlinear_zero (S : Co) (f : Fabric) :
    nonlinear S f 0 = Quad S f := by
  funext x
  simp only [nonlinear,Taylor.second,ite_eq_left,Quad,rawQuad,quadJet]

section

variable {S T : Co} {f g : Fabric} {x : X}

lemma op_expansion (hs : Sound S x) (hf : ContDiffAt ℝ 2 f x) (a : ℝ) :
    Op S (a • f) x = a • Lin S f x + a^2 • nonlinear S f a x := by
  by_cases ha : a = 0
  · simp [ha,op_zero]
  rw [Op,Lin,dress_smul,rawFix_smul,Pi.smul_apply,rawLin,rawEin,rawEin,
    j2_add (v := a • dress S f) (hs.g_cd.of_le (by decide)) ((dress_cd hs.two hf).const_smul a),j2_smul]
  simp only [nonlinear,Taylor.second,ite_eq_right ha]
  rw [← mulVec_smul, ← mulVec_smul, smul_inv_smul₀ (pow_ne_zero _ ha), ← mulVec_add,
    smul_add]
  congr 1
  abel

lemma nonlinear_ne (hs : Sound S x) (hf : ContDiffAt ℝ 2 f x) {a : ℝ} (ha : a ≠ 0) :
    nonlinear S f a x = (a ^ 2)⁻¹ • (Op S (a • f) x - a • Lin S f x) := by
  rw [op_expansion hs hf, add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero _ ha)]

lemma nonlinear_congr (hs : S =ᶠ[𝓝 x] T) (hf : f =ᶠ[𝓝 x] g) (a : ℝ) :
    nonlinear S f a x = nonlinear T g a x := by
  rw [nonlinear,nonlinear,hs.self_of_nhds,j2_congr (ground_congr hs),
    j2_congr (dress_congr hs hf)]

lemma nonlinear_smul (S : Co) (f : Fabric) (a : ℝ) {c : ℝ} (hc : c ≠ 0) :
    nonlinear S (c • f) a = c^2 • nonlinear S f (a*c) := by
  by_cases ha : a = 0
  · rw [ha,zero_mul,nonlinear_zero,nonlinear_zero,Quad_smul]
  funext y
  simp only [nonlinear,Pi.smul_apply,dress_smul,j2_smul,Taylor.second,
    ite_eq_right ha,ite_eq_right (mul_ne_zero ha hc),map_smul,smul_smul]
  rw [← mulVec_smul,smul_smul,show c^2 * ((a*c)^2)⁻¹ = (a^2)⁻¹ by field_simp]

lemma nonlinear_rescale [CovarianceAPI] {α c : ℝ} (ha : α ≠ 0) (hc : c ≠ 0)
    (he : S =ᶠ[𝓝 x] (fun y => α • T (c • y)))
    (hm : f =ᶠ[𝓝 x] (fun y => g (c • y)))
    (hs : Sound S x) (ht : Sound T (c • x))
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (c • x)) (a : ℝ)
    (hp : PlaysHere (a • g (c • x))) :
    nonlinear S f a x = (c/α)^2 • nonlinear T g a (c • x) := by
  by_cases h : a = 0
  · rw [h,nonlinear_zero,nonlinear_zero,Quad_rescale ha hc he hm ht hg]

  have m : a • f =ᶠ[𝓝 x] (fun y => (a • g) (c • y)) :=
    hm.mono fun _ e => congrArg (a • ·) e
  rw [nonlinear_ne hs hf h, nonlinear_ne ht hg h, lin_rescale ha hc he hm ht hg,
    op_rescale (h := a • g) ha hc he m ht (hg.const_smul a) hp,
    smul_comm a, ← smul_sub,smul_comm]

end

lemma PlaysHere.near {h : H} (p : PlaysHere h) : ∀ᶠ y in 𝓝 h, PlaysHere y :=
  (mat.continuous.continuousAt.comp (continuousAt_const.add continuousAt_id)).matrix_det.eventually_ne p

lemma plays_zero : PlaysHere 0 := by
  unfold PlaysHere; rw [add_zero,mat_mink,det_eta]; simp

lemma plays_tiny {β : Budget} {h : Hy H} (s : ‖h‖ ≺[β] 1) :
    Ev (PlaysHere h) :=
  let ⟨ε,e,u⟩ := Metric.mem_nhds_iff.mp plays_zero.near
  have h : Ev (‖h‖ < ε) := by ugrow [s,e]
  h.mono fun i => u (mem_ball_zero_iff.mpr i)

lemma smooth_second {S : Co} {x : X} {a : ℝ} {f : Fabric}
    (hs : Sound S x) (p : PlaysHere (a • f x)) :
    ContDiffAt ℝ ∞ (Taylor.second (ein 0)) (a,j2 (ground S) x,j2 (dress S f) x) := by
  have d := hs.total (f := a • f) p
  rw [dress_smul] at d
  exact Taylor.second_cd (ein_cd contDiffAt_const contDiffAt_id hs.ready.det)
    (ein_cd contDiffAt_const contDiffAt_id d)

lemma Arrives.nonlinearize {I : Type} [TopologicalSpace I] {K : Hy (Set I)} {t : Hy I}
    {S : Hy (I → Co)} {f : Hy (I → Fabric)} {a : Hy (I → ℝ)} {z : Hy X}
    (hs : Arrives K S t z) (hf : Arrives K f t z)
    (ha : Ev (ContinuousWithinAt a K t))
    (h : Ev (Sound (S t) z)) (hp : Ev (PlaysHere (a t • f t z))) :
    Arrives K (fun u => nonlinear (S u) (f u) (a u)) t z := by
  have x := (Both.second hs (0:Hy ℝ)).ground_b.j2_map.fix
  have d : Arrives K (fun u => dress (S u) (f u)) t z := hs.action_map.mv hf
  have v := (Both.second d (0:Hy ℝ)).j2_map.fix
  exact (hs.decode_map (h.mono fun s => s.det)).mv
    (((Arrives.const ha).prodMk (x.prodMk v)).smooth (Taylor.second (ein 0))
      ((h.and hp).mono fun s => smooth_second s.1 s.2))

attribute [irreducible] nonlinear

end

/-!
## Slot bounds

Through slots in rescaled frames.

-/

section

open SmoothBranching.WJ SmoothBranching.Render.Gravity

local notation "J" => Jet2 H
local notation "D" => Mat 10 10

namespace Moment
open scoped SmoothBranching.Rig.Pulse.PJ

variable {β : Budget}

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y z : Hy E}

omit [NormedSpace ℝ E] in
lemma gap (hx : ‖x‖ ≲[β] 1) (he : ‖y-x‖ ≺[β] 1) : ‖y‖ ≲[β] 1 := by
  have e : Ev (‖y‖ ≤ ‖y-x‖+‖x‖) := .of_forall (norm_le_norm_sub_add ..)
  ugrow [hx,he,e]

lemma along (he : ‖y-x‖ ≺[β] 1) (hz : Ev (z ∈ segment ℝ x y)) :
    ‖z-x‖ ≺[β] 1 := by
  have h : Ev (z ∈ Metric.closedBall x ‖y-x‖) :=
    hz.mono fun g => (convex_closedBall ..).segment_subset
      (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm_sub]) g
  simp only [Metric.mem_closedBall,dist_eq_norm_sub] at h
  ugrow [h,he]

lemma tiny_widen {F : Type} [NormedAddCommGroup F]
    {x : Hy F} {A : Hy ℝ} (hx : ‖x‖ ≲[β] A) (ha : A ≺[β] 1) :
    ‖x‖ ≺[β] 1 := by ugrow [hx,ha]

end

/-- Stability for slot conditions that involve a polynomial functional. -/
lemma stable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : E → ℝ)
    (f : ∀ z : Hy E, ‖z‖ ≲[β] 1 → AllJetAt β 1 ℓ z)
    {x y : Hy E} (hx : ‖x‖ ≲[β] 1) (he : ‖y-x‖ ≺[β] 1) :
    (ℓ x ≺[β] 1 ↔ ℓ y ≺[β] 1) ∧ (1 ≲[β] ℓ x ↔ 1 ≲[β] ℓ y) := by
  have d : AllJetAt β ‖y-x‖ (fun _ => y-x) (0:Hy ℝ) := .const .rfl
  have k := (AllJetAt.comp_sub (f := fun _ => y) (g := fun _ => x)
    d (.const (gap hx he)) (.const hx)
    (fun z ez => f z (gap hx (along he (by simpa only [segment_symm] using ez))))).val
  constructor <;> constructor <;> intro h <;> ugrow [he,k,h]

lemma metric_det_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (E → H)} {x : Hy E} (h : AllJetAt β 1 f x) :
    AllJetAt β 1 (fun y => (mat (f y)).det) x := by
  simpa only [one_pow] using jet_det (h.map mat)

lemma healthy {x y : Hy J} (hx : ‖x‖ ≲[β] 1) (h : Nondeg β x.1.1)
    (he : ‖y-x‖ ≺[β] 1) : Nondeg β y.1.1 :=
  (stable (fun z : J => (mat z.1.1).det) (fun _ g =>
    metric_det_jet (AllJetAt.id g).fst.fst) hx he).2.mp h

lemma ein_second [UltraAPI] {a : Hy ℝ} {g v : Hy J}
    (ha : a ≺[β] 1) (hg : ‖g‖ ≲[β] 1) (hn : Nondeg β g.1.1) (hv : ‖v‖ ≲[β] 1) :
    AllJetAt β 1 (Taylor.second (ein 0)) (a,g,v) :=
  Taylor.second_jet hg (by ugrow [ha]) hv fun _ hz =>
    have p : ‖g + a • v - g‖ ≺[β] 1 := by
      simp only [add_sub_cancel_left,norm_smul]
      ugrow [ha,hv]
    have e := along p hz
    UltraAPI.ein_all (gap hg e) (healthy hg hn e)

def dressJet (k : Jet2 D) (v : J) : J :=
  ((k.1.1 *ᵥ v.1.1, fun i => k.1.2 i *ᵥ v.1.1 + k.1.1 *ᵥ v.1.2 i), fun i j =>
    k.2 i j *ᵥ v.1.1 + k.1.2 j *ᵥ v.1.2 i +
    (k.1.2 i *ᵥ v.1.2 j + k.1.1 *ᵥ v.2 i j))

lemma dressJet_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy E} {k : Hy (E → Jet2 D)} {v : Hy (E → J)}
    (hk : AllJetAt β 1 k x) (hv : AllJetAt β 1 v x) :
    AllJetAt β 1 (fun y => dressJet (k y) (v y)) x := by
  refine .prodMk (.prodMk ?_ (.pi fun i => ?_)) (.pi fun i => .pi fun j => ?_)
  · pjet [hk.fst.fst,hv.fst.fst]
  · pjet [hk.fst.fst,hv.fst.fst,hk.fst.snd.apply i,hv.fst.snd.apply i]
  · pjet [hk.fst.fst,hv.fst.fst,hk.fst.snd.apply i,hv.fst.snd.apply i,
      hk.fst.snd.apply j,hv.fst.snd.apply j,(hk.snd.apply i).apply j,(hv.snd.apply i).apply j]

abbrev MetricKit := J × Jet2 D × D
abbrev Parcel := MetricKit × ℝ × J

def source (p : Parcel) : H :=
  p.1.2.2 *ᵥ Taylor.second (ein 0) (p.2.1,p.1.1,dressJet p.1.2.1 p.2.2)

structure Healthy (β : Budget) (p : Hy Parcel) : Prop where
  size : ‖p‖ ≲[β] 1
  metric : Nondeg β p.1.1.1.1
  tiny : p.2.1 ≺[β] 1

namespace Healthy

variable {p q : Hy Parcel}

lemma near (h : Healthy β p) (he : ‖q-p‖ ≺[β] 1) : Healthy β q where
  size := gap h.size he
  metric := (stable (fun x : Parcel => (mat x.1.1.1.1).det)
    (fun _ g => metric_det_jet (AllJetAt.id g).fst.fst.fst.fst) h.size he).2.mp h.metric
  tiny := (stable (fun x : Parcel => x.2.1) (fun _ g => (AllJetAt.id g).snd.fst)
    h.size he).1.mp h.tiny

lemma tame [UltraAPI] (h : Healthy β p) : AllJetAt β 1 source p := by
  have i := AllJetAt.id h.size
  have v := dressJet_jet i.fst.snd.fst i.snd.snd
  have j := (i.snd.fst.prodMk (i.fst.fst.prodMk v)).comp_left
    (ein_second h.tiny i.fst.fst.val h.metric v.val)
  unfold source
  pjet [j,i.fst.snd.snd]

end Healthy

def scan {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (l : ℝ)
    (f : X → E) (x : X) : Jet2 E :=
  scaleJet2 l (j2 f x)

def kit (l α : ℝ) (S : Co) (x : X) : MetricKit :=
  let T := α⁻¹ • S
  (scan l (ground T) x, scan l (Coef.slots T) x, decode (T x))

def parcel (l α A : ℝ) (S : Co) (f : Fabric) (a : ℝ) (x : X) : Parcel :=
  (kit l α S x, a*A, A⁻¹ • scan l f x)

section
variable {l α A : ℝ} (hl : l ≠ 0) (ha : α ≠ 0) (hA : A ≠ 0)
  {S : Co} {f : Fabric} {x : X} {a : ℝ}

lemma dressJet_eq (hs : Sound S x) (hf : ContDiffAt ℝ 2 f x) :
    dressJet (j2 (Coef.slots S) x) (j2 f x) = j2 (dress S f) x :=
  Prod.ext (Prod.ext rfl (funext fun i => (Coef.pd_dress hs hf i).symm)) <|
    funext fun i => funext fun j => (Coef.pd2_dress hs hf i j).symm

include hl

lemma scan_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : X → E) (x : X) :
    scan l g x = j2 (fun y => g (l • y)) (l⁻¹ • x) := by
  rw [j2_rescale,smul_inv_smul₀ hl]; rfl

lemma kit_eq (α : ℝ) (S : Co) (x : X) :
    kit l α S x =
    let T := standardCo l α S
    let y := l⁻¹ • x
    (j2 (ground T) y,j2 (Coef.slots T) y,decode (T y)) := by
  simp only [kit,scan_eq hl]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [standardCo,smul_inv_smul₀ hl,Pi.smul_apply]

include ha hA

lemma parcel_eq [CovarianceAPI] (hs : Sound S x) (hf : ContDiffAt ℝ 2 f x)
    (hp : PlaysHere (a • f x)) :
    nonlinear S f a x = (A / (l * α))^2 • source (parcel l α A S f a x) := by
  let T := standardCo l α S
  let g : Fabric := fun y => f (l • y)
  have m : f =ᶠ[𝓝 x] (fun y => g (l⁻¹ • y)) :=
    .of_forall fun y => by simp only [g,smul_inv_smul₀ hl]
  have s := hs.standard hl ha
  have d : ContDiffAt ℝ 2 g (l⁻¹ • x) :=
    ContDiffAt.comp _ (f := fun y : X => l • y) (g := f)
      (by rwa [smul_inv_smul₀ hl]) (contDiffAt_id.const_smul l)
  have e : source (parcel l α A S f a x) =
      nonlinear T (A⁻¹ • g) (a*A) (l⁻¹ • x) := by
    rw [nonlinear]
    simp only [source,parcel,kit_eq hl, scan_eq hl,← j2_smul]
    rw [dressJet_eq s (show ContDiffAt ℝ 2 (A⁻¹ • g) _ from d.const_smul A⁻¹)]
  rw [e, nonlinear_smul _ _ _ (inv_ne_zero hA), mul_inv_cancel_right₀ hA,
    nonlinear_rescale ha (inv_ne_zero hl) (.of_forall (from_standard hl ha S)) m hs s hf d a
      (by simpa only [g,smul_inv_smul₀ hl] using hp),Pi.smul_apply,smul_smul]
  congr 1
  field_simp

end
section

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l L α : Hy ℝ} {p : Hy P} {z : Hy X}

lemma scan_cell (hL : Ev (0 < L)) (hl : l ≲[β] L)
    {f : Hy (P → X → E)} (hf : Cell β L 1 f p z) :
    Cell β L 1 (fun q => scan l (f q)) p z :=
  .prodMk (.prodMk hf (.pi fun i => (((hf.pd hL i).const_smul (c := l) .rfl).mono (by ugrow [hl]))))
    (.pi fun i => .pi fun j =>
      ((((hf.pd hL j).pd hL i).const_smul (c := l^2) .rfl).mono (by ugrow [hl])))

variable {S : Hy (P → Co)}

lemma kit_cell (hs : Sturdy β L α S p z) (hl : l ≲[β] L) :
    Cell β L 1 (fun q => kit l α (S q)) p z := by
  have t := hs.standard
  have fromJoint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : Hy (Mat 4 4 → F))
      (h : Pulse.Joint β 1 (fun q x => f (standardCo L α (S q) x)) p (L⁻¹ • z)) :
      Cell β L 1 (fun q x => f (α⁻¹ • S q x)) p z :=
    (h.to_cell hs.width).congr (hs.width.mono fun g => .of_forall fun _ => by
      rw [standardCo,smul_inv_smul₀ g.ne'])
  exact .prodMk (scan_cell hs.width hl (fromJoint bg (LevelCo.ground_j t)))
    (.prodMk (scan_cell hs.width hl (fromJoint action (LevelCo.slots_j t)))
      (fromJoint decode (LevelCo.decode_j t)))

lemma kit_healthy (hs : Sturdy β L α S p z) (l : Hy ℝ) :
    Nondeg β (kit l α (S p) z).1.1.1 := by
  have t := LevelCo.nondeg hs.standard
  change Nondeg β (bg (α⁻¹ • S p z))
  unfold Nondeg ground standardCo at t
  unfold Nondeg
  -- transport the determinant bound
  have e : Ev ((mat (bg (α⁻¹ • S p (L • (L⁻¹ • z))))).det =
      (mat (bg (α⁻¹ • S p z))).det) :=
    hs.width.mono fun g => by rw [smul_inv_smul₀ g.ne']
  ugrow [t,e]

lemma kit_waver {δ : Hy ℝ} (hs : Waver β L δ S p z) (hl : l ≲[β] L) :
    Cell β L δ (fun q x => kit l 1 (S q) x - kit l 1 1 x) p z :=
  (hs.test (fun _ => kit l 1) (fun _ t => kit_cell t hl)
    (fun _ _ t => kit_cell t hl)).mono (by ugrow [])

end

end Moment

end

/-!
## Nonlinear estimates

Three kinds of estimates through eyes unify by varying the scale
for rescaling two-jets. Even when using extra axial gain, this
scale takes care of both derivative orders.

-/

section

open SmoothBranching.Render.Gravity Moment

variable {β : Budget} {w α a b B C l σ : Hy ℝ} {e : Hy Eye}
  {q ax : Prop} {f g : Hy Fabric} {z : Hy X} {S T : Hy Co}

namespace Moment

/-- Eye with a derivative scale. -/
structure View (β : Budget) (w : Hy ℝ) (z : Hy X) (q ax : Prop)
    (e : Hy Eye) (l : Hy ℝ) : Prop where
  center : Ev (e.z = z)
  pos : Ev (0 < l)
  scale : l ≲[β] R w z
  reg {A : Hy ℝ} {k : Hy (X → MetricKit)} :
    Pulse.Reg β w A k z → Seen β e A k
  read {A α : Hy ℝ} {f : Hy Fabric} :
    Signal β w α z q ax A f → Seen β e (A / α) (scan l f)

namespace View

lemma slot (h : Seen β e B f)
    (h₁ : ∀ i, Seen β e (B/l) (pd i f))
    (h₂ : ∀ i j, Seen β e (B/l^2) (pd i (pd j f))) :
    Seen β e B (scan l f) :=
  .prodMk (.prodMk h (.pi fun i => (((h₁ i).const_smul .rfl).mono (by ugrow []))))
    (.pi fun i => .pi fun j => (((h₂ i j).const_smul .rfl).mono (by ugrow [])))

lemma thin (hw : Ev (0 < w)) :
    View β w z q ax (lens w 1 z) (d w z) where
  center := .of_forall rfl
  pos := positive_d hw z
  scale := by ugrow [sizes hw z]
  reg h := h.thin hw
  read h := slot h.thin (h.thin.pd hw) fun i j =>
    ((h.thin.pd hw j).pd hw i).mono (by ugrow [])

lemma axial (hw : Ev (0 < w)) (hx : ax)
    {h : Hy Half} (hc : Ev (OnCone h w z)) (hs : Opens β h w z σ) :
    View β w z q ax (lens w σ z) (d w z / σ) where
  center := .of_forall rfl
  pos := (hs.pos.and (positive_d hw z)).mono fun g => div_pos g.2 g.1
  scale := by ugrow [hs.thick,hs.upper]
  reg h := (h.thin hw).narrow hw hs.upper
  read h :=
    let g := (h.ax hx).pd hw hs hc
    slot (h.thin.narrow hw hs.upper)
      (fun i => (g i).mono (by ugrow [hs.upper]))
      (fun i j => ((g j).pd hw hs.width i).mono (by ugrow []))

lemma quiet (hw : Ev (0 < w)) (hq : q) :
    View β w z q ax (disk (R w z) z) (R w z) where
  center := .of_forall rfl
  pos := positive_R hw z
  scale := .rfl
  reg h := h
  read h := slot (h.quiet hq) ((h.quiet hq).pd hw) fun i j =>
    (((h.quiet hq).pd hw j).pd hw i).mono (by ugrow [])

lemma drive (hw : Ev (0 < w)) (hb : B / α ≲[β] d w z / R w z)
    (h : ∀ (e : Hy Eye) (l : Hy ℝ), View β w z q ax e l →
      Seen β e (C * ((B/α) / (l*α))^2) f) :
    Drive β w α z q ax (C*B) f where
  thin := (h _ _ (thin hw)).mono (by ugrow [hb])
  quiet hq := (h _ _ (quiet hw hq)).mono (by ugrow [hb,sizes hw z])
  axis hx _ _ hc hs :=
    let s := opens β hs
    ThinAt.illuminate ((h _ _ (axial hw hx hc s)).mono (by ugrow [hb])) hw s.upper hc

lemma center_germ (v : View β w z q ax e l)
    {E : Type} {p r : Hy (X → E)} (h : Ev (p =ᶠ[𝓝 z] r)) :
    Ev (p =ᶠ[𝓝 e.z] r) :=
  (v.center.and h).mono fun ⟨c,h⟩ => by rwa [c]

end View

lemma scan_add {f g : Fabric} {x : X} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (l : ℝ) :
    scan l (f+g) x = scan l f x + scan l g x := by
  simp only [scan,j2_add hf hg, scaleJet2,scaleJet1,Prod.fst_add,Prod.snd_add,smul_add]
  rfl

end Moment

lemma Signal.plays (hf : Signal β w α z q ax B f) (ha : a * (B/α) ≺[β] 1) :
    Ev (PlaysHere (a • f z)) := by
  have s : ‖f z‖ ≲[β] B/α := hf.thin.val
  exact plays_tiny (β := β) (by simp only [norm_smul]; ugrow [s,ha])

namespace Moment

structure Eligible (β : Budget) (w α : Hy ℝ) (S : Hy Co) (z : Hy X)
    (q ax : Prop) (B a : Hy ℝ) (f : Hy Fabric) : Prop where
  medium : Medium β w α S z
  signal : Signal β w α z q ax B f
  level : Ev (0 < B)
  tiny : a * (B/α) ≺[β] 1

namespace Eligible

variable (h : Eligible β w α S z q ax B a f) (v : View β w z q ax e l)
include h v

lemma receipt : Seen β e 1 (parcel l α (B/α) S f a) :=
  .prodMk (v.reg (kit_cell h.medium.sturdy v.scale).fix)
    (.prodMk (.const (by ugrow [h.tiny]))
      (((v.read h.signal).const_smul .rfl).mono (by ugrow [])))

lemma healthy : Healthy β (parcel l α (B/α) S f a e.z) where
  size := (h.receipt v).val
  metric := by
    have t := kit_healthy h.medium.sturdy l
    have g : Ev ((mat (kit l α S e.z).1.1.1).det = (mat (kit l α S z).1.1.1).det) :=
      v.center.mono fun c => by rw [c]
    unfold Nondeg at t
    change 1 ≲[β] (mat (kit l α S e.z).1.1.1).det
    ugrow [g,t]
  tiny := h.tiny

lemma emit [CovarianceAPI] :
    Ev (nonlinear S f a =ᶠ[𝓝 e.z] fun x =>
      ((B/α)/(l*α))^2 • source (parcel l α (B/α) S f a x)) := by
  apply v.center_germ
  filter_upwards [v.pos,h.medium.size,h.level,h.medium.sound,h.signal.cd h.medium.width 2,
    h.signal.plays h.tiny] with i l α b s d p
  filter_upwards [s.nhds,d.eventually (by simp),
    (d.continuousAt.const_smul a).eventually p.near] with _ s d p
  exact parcel_eq l.ne' α.ne' (div_pos b α).ne' s d p

lemma emit_bound [UltraAPI] [CovarianceAPI] :
    Seen β e (((B/α)/(l*α))^2) (nonlinear S f a) :=
  ((((h.receipt v).comp_left (h.healthy v).tame).const_smul .rfl).mono
    (by ugrow [])).congr (h.emit v)

variable (k : Eligible β w α T z q ax B b g)
include k

lemma receipt_diff (d : Seen β e C (kit l α S - kit l α T))
    (df : Signal β w α z q ax (C*B) (f-g))
    (da : (a-b)*(B/α) ≲[β] C) :
    Seen β e C (parcel l α (B/α) S f a - parcel l α (B/α) T g b) := by
  have r : Seen β e C (fun _ => a*(B/α)-b*(B/α)) :=
    .const (by simp only [← sub_mul]; ugrow [da])
  have s := ((v.read df).const_smul (a := (B/α)⁻¹) .rfl).mono (W₂ := C) (by ugrow [])
  change Seen β e C (fun x => ((kit l α S - kit l α T) x,a*(B/α)-b*(B/α),
    (B/α)⁻¹ • scan l f x - (B/α)⁻¹ • scan l g x))
  refine d.prodMk (.prodMk r (s.congr (v.center_germ ?_)))
  filter_upwards [df.cd h.medium.width 2,k.signal.cd k.medium.width 2] with i u w
  filter_upwards [u.eventually (by simp),w.eventually (by simp)] with x u w
  rw [← smul_sub]
  congr 1
  rw [sub_eq_iff_eq_add, ← scan_add u w,sub_add_cancel]

lemma emit_diff [UltraAPI] [CovarianceAPI]
    (d : Seen β e C (kit l α S - kit l α T))
    (df : Signal β w α z q ax (C*B) (f-g))
    (da : (a-b)*(B/α) ≲[β] C) :
    Seen β e (C * ((B/α)/(l*α))^2) (nonlinear S f a - nonlinear T g b) := by
  by_cases c : 1 ≲[β] C
  · exact ((h.emit_bound v).sub (k.emit_bound v)).mono (by ugrow [c])
  let x : Hy (X → Parcel) := parcel l α (B/α) S f a
  let y : Hy (X → Parcel) := parcel l α (B/α) T g b
  have r : Seen β e C (fun z => x z - y z) := h.receipt_diff v k d df da
  have s : ‖x e.z-y e.z‖ ≺[β] 1 := by ugrow [c,r.val]
  have t : Seen β e (1*C) (fun z => source (x z)-source (y z)) := by
    refine AllJetAt.comp_sub r.jet (h.receipt v).jet (k.receipt v).jet ?_
    intro p hp
    apply ((k.healthy v).near (along s ?_)).tame
    exact hp.mono fun e => by rw [Eye.center,segment_symm] at e; exact e
  refine ((t.const_smul (a := ((B/α)/(l*α))^2) .rfl).mono (by ugrow [])).congr ?_
  simp only [smul_sub]
  exact ((h.emit v).and (k.emit v)).mono fun p => p.1.sub p.2

end Eligible

variable [UltraAPI] [CovarianceAPI]

lemma Eligible.drive (h : Eligible β w α S z q ax B a f)
    (hb : B / α ≲[β] d w z / R w z) :
    Drive β w α z q ax B (nonlinear S f a) :=
  (View.drive (C := 1) h.medium.width hb
    (fun _ _ v => (h.emit_bound v).mono (by ugrow []))).mono (by ugrow [])

lemma Eligible.diff (h : Eligible β w α S z q ax B a f)
    (k : Eligible β w α S z q ax B b g)
    (hb : B / α ≲[β] d w z / R w z)
    (df : Signal β w α z q ax (C*B) (f-g))
    (da : (a-b)*(B/α) ≲[β] C) :
    Drive β w α z q ax (C*B) (nonlinear S f a - nonlinear S g b) :=
  View.drive h.medium.width hb (fun _ _ v =>
    h.emit_diff v k (by simp only [sub_self]; exact .zero) df da)

lemma Eligible.diff_flat (h : Eligible β w 1 S z q ax B a f)
    (k : Eligible β w 1 1 z q ax B a g)
    (hb : B ≲[β] d w z / R w z)
    (s : Waver β (R w z) C (fun _ => S) (0:Hy ℝ) z)
    (df : Signal β w 1 z q ax (C*B) (f-g)) :
    Drive β w 1 z q ax (C*B) (nonlinear S f a - nonlinear 1 g a) :=
  View.drive h.medium.width (by ugrow [hb]) (fun _ _ v =>
    h.emit_diff v k (v.reg (kit_waver s v.scale).fix) df (by ugrow []))

end Moment

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
