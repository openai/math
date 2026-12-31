module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP.Shooting

/-!
# The small Jacobian of a full crossing

The endpoint agreement from the mixed solver isn't quite what we
need for the Jacobian: there the size isn't just exponentially
small, but sharply prescribed.

We compute the derivative across n steps with respect to the
unstable datum. Each step works on a graph; using exact wing geometry
and its block linearization on the axis, the step determinant can
be replaced (bounded total log cost) by the axial unstable determinant.
Then signed summation pays only bounded distortion for replacing all
of these by the central value, in a crossing from far to far.

We include some tools to carry this calculation into other coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith Ultra.Grow Ultra.UPar

open Ultra CPU
open Param (YY)
open scoped ContDiff FastInstances FastInstances.Normed
open Hb hiding Phase
open CPU.Geo
open Param (Λ ι)
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix
open scoped Quick

/-! ## Determinant toolbox -/

open ContinuousLinearMap

section Det
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma det_comp (A B : E →L[ℝ] E) : (A ∘L B).det = A.det * B.det :=
  LinearMap.det_comp A.toLinearMap B.toLinearMap

lemma det_id : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id

lemma det_inv {A : E →L[ℝ] E} (h : A.IsInvertible) : A.det * A.inverse.det = 1 := by
  rw [← det_comp, h.self_comp_inverse, det_id]

lemma det_conj (F : G →L[ℝ] G) {M : E →L[ℝ] G} (h : M.IsInvertible) :
    (M.inverse ∘L F ∘L M).det = F.det := by
  obtain ⟨e,rfl⟩ := h
  rw [ContinuousLinearMap.inverse_equiv]
  exact LinearMap.det_conj F.toLinearMap e.symm.toLinearEquiv

lemma det_transport {A : E →L[ℝ] E} {C : G →L[ℝ] G} {M N : E →L[ℝ] G}
    (h : M.IsInvertible) (eq : C ∘L M = N ∘L A) :
    C.det = (M.inverse ∘L N).det * A.det := by
  rw [← det_conj C h,eq,← comp_assoc,det_comp]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

lemma det_block (M : E × G →L[ℝ] E × G) (h : ∀ v, (M v).1 = v.1) :
    M.det = (snd ℝ E G ∘L M ∘L inr ℝ E G).det := by
  let b := Module.finBasis ℝ E
  let c := Module.finBasis ℝ G
  let D := snd ℝ E G ∘L M ∘L inr ℝ E G
  let C := snd ℝ E G ∘L M ∘L inl ℝ E G
  have t : LinearMap.toMatrix (b.prod c) (b.prod c) M.toLinearMap = Matrix.fromBlocks
      (LinearMap.toMatrix b b LinearMap.id) 0
      (LinearMap.toMatrix b c C.toLinearMap) (LinearMap.toMatrix c c D.toLinearMap) := by
    ext (i|i) (j|j) <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply, Module.Basis.prod_apply,
        Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr, coe_coe, h]
    · rfl
    · simp
    · rfl
    · rfl
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix (b.prod c),t,Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix,LinearMap.det_id,one_mul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] in
lemma block_fst {f : E × G → E × G} {x : E × G} (d : DifferentiableAt ℝ f x)
    (h : ∀ᶠ v in 𝓝 x, (f v).1 = v.1) (v : E × G) :
    ((fderiv ℝ f x) v).1 = v.1 :=
  DFunLike.congr_fun (d.hasFDerivAt.fst.unique
    ((fst ℝ E G).hasFDerivAt.congr_of_eventuallyEq h)) v

lemma det_slice {f : E × G → E × G} {x : E × G} (d : DifferentiableAt ℝ f x)
    (h : ∀ᶠ v in 𝓝 x, (f v).1 = v.1) :
    (fderiv ℝ f x).det = (fderiv ℝ (fun y => (f (x.1,y)).2) x.2).det := by
  have s : HasFDerivAt (fun y => (f (x.1,y)).2)
      (snd ℝ E G ∘L fderiv ℝ f x ∘L inr ℝ E G) x.2 :=
    (d.hasFDerivAt.comp (f := fun y => (x.1,y)) _
      ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))).snd
  rw [s.fderiv]
  exact det_block _ (block_fst d h)

variable {A : Hy (E →L[ℝ] E)}

lemma Lim.det_plot (h : Lim A) (k : ℕ) (hk : 1 ≤ k := by decide) :
    Plot k A (fun B => B.det) A.det :=
  h.plot k Hb.cd_det hk

lemma Lim.det (h : Lim A) : Lim A.det :=
  (h.det_plot 1).lim

lemma det_unit (hu : UnitOn Y A) (ha : Lim A) : A.det ≐[Y] 1 := by
  have hi : Lim A.inverse := hu.bound
  ugrow [ha.det.real,hi.det.real,hu.isInvertible.mono det_inv]

omit [FiniteDimensional ℝ G] in
lemma det_order {C : Hy (G →L[ℝ] G)} {M N : Hy (E →L[ℝ] G)}
    (hm : UnitOn Y M) (m : Lim M) (hn : UnitOn Y N) (n : Lim N)
    (eq : Ev (C ∘L M = N ∘L A)) :
    C.det ≐[Y] A.det := by
  have g : Ev (C.det = (M.inverse ∘L N).det * A.det) :=
    filter_all _ => det_transport ¡hm.isInvertible ¡eq
  have p : Ev ((M.inverse ∘L N).det * (N.inverse ∘L M).det = 1) :=
    filter_all _ => by
      rw [← det_comp,comp_assoc,← comp_assoc N,(¡hn.isInvertible).self_comp_inverse,id_comp,
        (¡hm.isInvertible).inverse_comp_self,det_id]
  have l : Lim (M.inverse ∘L N) := by unfold Lim; vgrow [hm.bound,n.bound]
  have t : Lim (N.inverse ∘L M) := by unfold Lim; vgrow [hn.bound,m.bound]
  ugrow [g,p,l.det.real,t.det.real]

end Det

lemma Plot.diff_lim {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ} {x a : Hy E} {b : Hy G}
    {f : Hy (E → G)} (h : Plot k a f b) (hx : x ≈₀ a) :
    Lim (fderiv ℝ f x) :=
  (JetAt.fderiv (k := 0) ((h.lower 1 h.order).jet hx)).val

/-- If a square commutes via local charts, the Jacobians have the same size. -/
lemma det_diagram {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    {f : Hy (E → E)} {g : Hy (G → G)}
    {m n : Hy (E → G)} {k j : ℕ} {a b x : Hy E} {c d : Hy G}
    (hm : Chart k a m c) (hn : Chart j b n d)
    (hx : x ≈₀ a) (hy : f x ≈₀ b)
    (df : Ev (DifferentiableAt ℝ f x))
    (dg : Ev (DifferentiableAt ℝ g (m x)))
    (eq : Ev (g ∘ m =ᶠ[𝓝 x] n ∘ f)) :
    (fderiv ℝ g (m x)).det ≐[Y] (fderiv ℝ f x).det := by
  refine det_order (hm.unit hx) (hm.diff_lim hx) (hn.unit hy) (hn.diff_lim hy) ?_
  filter_upwards [df,dg,hm.dif hx,hn.dif hy,eq] with _ df dg dm dn e
  rw [← fderiv_comp x dg dm, ← fderiv_comp x dn df, e.fderiv_eq]

/-! ## Signed summation on a full scalar corridor -/

section Jacob

variable [Scale] [Rig] [Room]

/-- Smooth summand. -/
def Summand (g : Hy (ℝ → ℝ)) :=
  ∀ a : Hy ℝ, In 2 a → Plot 3 a g (g a)

variable {a : Hy ℝ} {g : Hy (ℝ → ℝ)}

lemma Summand.deriv_lim (h : Summand g) :
    Lim (deriv g 0) :=
  ((h 0 .zero).deriv (k := 2)).lim

lemma Summand.expansion (h : Summand g) (ha : In 2 a) :
    g a - g 0 - a * deriv g 0 ≲[Y] a^2 := by
  have i (t : Hy ℝ) (ht : Ev (t ∈ uIcc 0 a)) : In 2 t := In.interval .zero ha ht
  have d : Ev (∀ t ∈ uIcc 0 a, ContDiffAt ℝ 2 g t) := by
    rw [ev_forall]; intro t; rw [ev_imp]; intro ht
    exact ((h t (i t ht)).lower 2 |>.jet .refl).cd
  obtain ⟨t,e⟩ := ev_exists.mp (d.mono taylor2)
  obtain ⟨ht,k⟩ := ev_and.mp e
  have p := ((h t (i t ht)).deriv (k := 2)).deriv (k := 1)
  ugrow [k,p.lim.real]

namespace Anchored
variable [Span]

open Finset

lemma total_error (h : Anchored a) (s : Summand g) :
    (∑ i ∈ range n, (g (A i a) - g 0)) - (∑ i ∈ range n, A i a) * deriv g 0 ≲[Y] 1 := by
  simp only [sum_mul,← sum_sub_distrib]
  exact (h.drift.square.smaller (fun i hi => by ugrow [s.expansion (h hi.here)])).sum

lemma total (h : Anchored a) (u : a ≐[Y] 1) (v : A n a ≐[Y] 1) :
    (∑ i ∈ range n, A i a) ≲[Y] 1 := by
  have e := h.total_error (g := jog) (fun _ ha => (plot_jog ha).lower 3)
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at e
  ugrow [e,jog_zero,jog_deriv,(h.jog_total u v).real]

lemma cancel (h : Anchored a) (u : a ≐[Y] 1) (v : A n a ≐[Y] 1)
    (s : Summand g) :
    (∑ i ∈ range n, g (A i a)) - n * g 0 ≲[Y] 1 := by
  have e := h.total_error s
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at e
  ugrow [e,h.total u v,s.deriv_lim.real]

end Anchored

/-! ## One-step unstable determinant

Given a tangent graph over q, consider the step followed by projection
onto q. On a cone graph this is expansive.
-/

def slope (L : Side →L[ℝ] BP) : Prop :=
  (∀ q, (L q).2 = q) ∧ ‖L‖ ≤ 1

def liftQ : Hy (BP → (Side →L[ℝ] BP) → Block) :=
  fun u L => qx ∘L fderiv ℝ F u ∘L L

variable {u : Hy BP} {L : Hy (Side →L[ℝ] BP)}

omit [Scale] [Rig] [Room] in
lemma slope_iff {L : Side →L[ℝ] BP} :
    slope L ↔ (∀ q, (L q).2 = q) ∧ ∀ q, cone (L q) := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,fun q => ?_⟩
    unfold cone; rw [e]
    rarith [L.le_opNorm q,h * norm_nonneg q]
  · rintro ⟨e,h⟩
    refine ⟨e,L.opNorm_le_bound zero_le_one fun q => ?_⟩
    simpa only [cone,e,one_mul] using h q

omit [Scale] [Rig] [Room] in
lemma slope_q : Ev (slope qiL) :=
  .of_forall (slope_iff.mpr ⟨fun _ => rfl,cone_q⟩)

lemma forward_cone (hu : In 2 u) :
    Ev (∀ v, cone v →
      cone (fderiv ℝ F u v) ∧ ‖v‖ ≤ ‖(fderiv ℝ F u v).2‖) := by
  filter_upwards [step (hu.pair hu), σ_pos, σ_lt] with _ h p l v c
  have g := (h v).exact c
  unfold T at g
  rw [chord_diag] at g
  exact ⟨g.1, le_trans (le_mul_of_one_le_left (norm_nonneg v) ((one_lt_inv₀ p).mpr l).le) g.2⟩

lemma lift_unit (hu : In 2 u) (hl : Ev (slope L)) : UnitOn Y (liftQ u L) := by
  have e : Ev ((liftQ u L).IsInvertible ∧ ‖(liftQ u L).inverse‖ ≤ 1) := by
    filter_upwards [forward_cone hu,hl] with _ h l
    refine inv_bound rfl zero_le_one fun q => ?_
    rw [one_mul]
    exact le_trans (by simpa only [l.1] using norm_snd_le (L q))
      (h _ ((slope_iff.mp l).2 q)).2
  obtain ⟨i,b⟩ := ev_and.mp e
  exact ⟨i,by ugrow [b]⟩

lemma lift_plot (hu : In 2 u) (hl : Ev (slope L)) :
    Plot 7 u (fun u => liftQ u L) (liftQ u L) where
  order := by decide
  base := .refl
  jet hx := by
    have b := hl.mono fun l => l.2
    have j := (((plot_F hu).fderiv (k := 7)).jet hx).bilinear
      (compL ℝ _ _ _) (JetAt.const (show ‖L‖ ≲[Y] 1 by ugrow [b])) (.const _)
    simp only [mul_one] at j
    exact j.map (compL ℝ _ _ _ qx)

lemma lift_det (hu : In 2 u) (hl : Ev (slope L)) : (liftQ u L).det ≐[Y] 1 :=
  det_unit (lift_unit hu hl) (lift_plot hu hl).lim

def liftLog : Hy ((Side →L[ℝ] BP) → BP → ℝ) :=
  fun L u => Real.log (liftQ u L).det

omit [Scale] [Rig] [Room] in
lemma plot_log (ha : a ≐[Y] 1) (k : ℕ) (hk : 1 ≤ k := by decide) :
    Plot k a Real.log (Real.log a) := by
  have b : Lim a := by unfold Lim; vgrow [ha]
  obtain ⟨x,hx,e⟩ := b.shadow
  have p : Ev (x ≠ 0) := by vgrow [e.tiny,ha]
  exact ((Plot.std hx (.const Real.log) (p.mono Real.contDiffAt_log.mpr) hk).source e).image

lemma lift_log (hu : In 2 u) (hl : Ev (slope L)) :
    Plot 3 u (liftLog L) (liftLog L u) :=
  let p := (lift_plot hu hl).lower 3
  (p.andThen (p.lim.det_plot 3)).andThen (plot_log (lift_det hu hl) 3)

def axialLog : Hy (ℝ → ℝ) := fun a => liftLog qiL (axis a)

lemma axial_smooth : Summand axialLog :=
  fun _ ha => ((Plot.id ha.lim 3).map axisL).andThen (lift_log ha.axis slope_q)

lemma lift_axis (ha : In 2 a) (hl : Ev (slope L)) :
    Ev (liftQ (axis a) L = liftQ (axis a) qiL) := by
  filter_upwards [ha.win_lt, win_eq, valid, hl] with _ h w v s
  rw [w,Real.norm_eq_abs] at h
  exact DFunLike.ext _ _ fun q => by
    change (fderiv ℝ F (axis a) (L q)).2 = (fderiv ℝ F (axis a) (qiL q)).2
    unfold F
    rw [diagonal v h, diagonal v h,s.1]
    rfl

lemma log_gap (hu : In 2 u) (ha : In 2 a) (hl : Ev (slope L)) :
    liftLog L u - axialLog a ≲[Y] ‖u-axis a‖ := by
  have g := segment_lipschitz fun _ e =>
    ((lift_log (hu.segment ha.axis e) hl).lower 1).jet .refl
  have t : Ev (liftLog L (axis a) = axialLog a) :=
    (lift_axis ha hl).mono (congrArg fun M : Block => Real.log M.det)
  have s : Gap (toll ‖u-axis a‖) (liftLog L u) (liftLog L (axis a)) := g
  vgrow [(s.via t).bound]

omit [Room] in
lemma axial_zero : Ev (axialLog 0 = 2 * pulse) := by
  filter_upwards [center_act,raw.exponent] with _ e k
  have g : liftQ (axis 0) qiL = r.cell.chart.blocks.2 :=
    DFunLike.ext _ _ fun q => congrArg Prod.snd (e (qiL q))
  unfold axialLog liftLog pulse
  rw [g, ← k]
  unfold Hb.Chart.exponent Hb.exponent
  rw [Real.log_abs]
  rarith

/-! ## Variation with respect to the final datum -/

variable [Span]

def variation : Hy (BP → ℕ → Side →L[ℝ] BP) :=
  fun z i => fderiv ℝ (X i) z ∘L qiL

def D : Hy (BP → ℕ → Block) := fun z i => qx ∘L variation z i

def graph : Hy (BP → ℕ → Side →L[ℝ] BP) :=
  fun z i => variation z i ∘L (D z i).inverse

def increment : Hy (BP → ℕ → ℝ) :=
  fun z i => liftLog (graph z i) (X i z)

namespace Launch

variable {z : Hy BP} {i : Hy ℕ}

lemma left_fst (h : Launch z) : Ev (∀ v, (fderiv ℝ (X 0) z v).1 = v.1) :=
  filter_all _ => block_fst ¡(h.diff .zero) ¡h.left_germ

lemma D_last (h : Launch z) : Ev (D z n = .id ℝ Side) := by
  filter_upwards [h.diff .last, h.right_germ] with _ d g
  have e : qx ∘L fderiv ℝ (X n) z = qx :=
    d.hasFDerivAt.snd.unique (qx.hasFDerivAt.congr_of_eventuallyEq g)
  unfold D variation
  rw [← comp_assoc,e]
  rfl

lemma variation_step (h : Launch z) (hi : Pre i) :
    Ev (variation z (i+1) = fderiv ℝ F (X i z) ∘L variation z i) := by
  filter_upwards [X_next,h.diff hi.here,(plot_F (h.bounds hi.here)).dif .refl] with _ e d k
  have g : X (i+1) = F ∘ X i := funext (e i)
  unfold variation
  rw [g,fderiv_comp _ k d,comp_assoc]

lemma variation_cone (h : Launch z) (hi : Ix i) :
    Ev (∀ q, cone (variation z i q)) := by
  refine hi.induct (fun i => ∀ q, cone (variation z i q)) ?_ ?_
  · exact h.left_fst.mono fun e q => by
      refine max_le ?_ le_rfl
      rw [show (variation z 0 q).1 = 0 from e (qiL q),norm_zero]
      exact norm_nonneg _
  intro i hi ih
  exact filter_all _ => fun q => by
    rw [¡(h.variation_step hi)]
    exact ((¡(forward_cone ((h.bounds hi.here).widen 2))) _ ((¡ih) q)).1

lemma kernel (h : Launch z) (hi : Ix i) : Ev (∀ q, D z i q = 0 → q = 0) := by
  refine hi.reverse (fun i => ∀ q, D z i q = 0 → q = 0)
    (h.D_last.mono fun e => by rw [e]; exact fun q => id) ?_
  intro i hi ih
  filter_upwards [ih,h.variation_cone hi.here,h.variation_step hi] with _ ih c e q g
  have v : variation z i q = 0 :=
    norm_le_zero_iff.mp ((show ‖variation z i q‖ ≤ ‖D z i q‖ from c q).trans (by rw [g,norm_zero]))
  exact ih q (by unfold D; rw [e,comp_apply,comp_apply,v,map_zero,map_zero])

lemma D_inv (h : Launch z) (hi : Ix i) : Ev ((D z i).IsInvertible) :=
  (h.kernel hi).mono fun g => inv_inj rfl ((injective_iff_map_eq_zero _).mpr g)

lemma slope_graph (h : Launch z) (hi : Ix i) : Ev (slope (graph z i)) :=
  filter_all _ => slope_iff.mpr
    ⟨(¡(h.D_inv hi)).self_apply_inverse,fun _ => (¡(h.variation_cone hi)) _⟩

lemma D_step (h : Launch z) (hi : Pre i) :
    Ev (D z (i+1) = liftQ (X i z) (graph z i) ∘L D z i) := by
  filter_upwards [h.variation_step hi,h.D_inv hi.here] with _ e inv
  unfold liftQ graph
  rw [comp_assoc,comp_assoc,comp_assoc,inv.inverse_comp_self,comp_id,← e]
  rfl

open Finset

lemma det_ne (h : Launch z) (hi : Ix i) : Ev ((D z i).det ≠ 0) :=
  (h.D_inv hi).mono fun g => left_ne_zero_of_mul (by rw [det_inv g]; exact one_ne_zero)

lemma jac_log (h : Launch z) :
    Ev (∑ i ∈ range n, increment z i = -Real.log (D z 0).det) := by
  have t : Ev (∀ i < n, increment z i = Real.log (D z (i+1)).det - Real.log (D z i).det) := by
    refine Pre.all fun i hi => ?_
    filter_upwards [h.D_step hi,h.det_ne hi.next] with _ e g
    rw [e,det_comp] at g ⊢
    rw [Real.log_mul (left_ne_zero_of_mul g) (right_ne_zero_of_mul g),add_sub_cancel_right]; rfl
  filter_upwards [t,h.D_last] with _ t e
  rw [sum_congr rfl (fun i hi => t i (mem_range.mp hi)),
    sum_range_sub (f := fun i => Real.log (D z i).det),e,det_id,Real.log_one,zero_sub]

lemma mass_axis_gap (h : Launch z) :
    Mass 1 (fun i => ‖X i z - axis (A i z.1.1)‖) := by
  have m : Mass 1 (fun i => ‖(X i z).1.1 - A i z.1.1‖) :=
    .of_tiny (fun i hi => by ugrow [(h.jet_slip hi.here).val,S_tiny])
  refine (m.total_abs h.stay.mass_p).smaller₂ h.stay.mass_q (fun i _ => ?_)
  change ‖(((X i z).1.1 - A i z.1.1, (X i z).1.2 - 0), (X i z).2 - 0)‖ ≲[Y] _
  vgrow []

lemma distortion (h : Launch z) :
    Mass 1 (fun i => increment z i - axialLog (A i z.1.1)) :=
  h.mass_axis_gap.smaller fun i hi =>
    log_gap ((h.bounds hi.here).widen 2) (h.anchored hi.here) (h.slope_graph hi.here)

lemma log_cost (h : Launch z) (u : z.1.1 ≐[Y] 1) (v : A n z.1.1 ≐[Y] 1) :
    Lim (Real.log (D z 0).det + n * (2 * pulse)) := by
  have t := h.anchored.cancel u v axial_smooth
  have d := h.distortion.sum
  simp only [sum_sub_distrib] at d
  have s := d.add t
  simp only [sub_add_sub_cancel] at s
  have g : Ev ((∑ i ∈ range n, increment z i) - n * axialLog 0 =
      -(Real.log (D z 0).det + n * (2 * pulse))) :=
    filter_all _ => by rw [¡h.jac_log,¡axial_zero]; rarith
  unfold Lim
  vgrow [s,g]

end Launch

def fade : Hy ℝ := Real.exp (-pulse * n)

lemma Launch.jac {z : Hy BP} (h : Launch z) (u : z.1.1 ≐[Y] 1) (v : A n z.1.1 ≐[Y] 1) :
    (fderiv ℝ (X 0) z).det ≐[Y] fade^2 := by
  have e : Ev (|(fderiv ℝ (X 0) z).det| =
      Real.exp (Real.log (D z 0).det + n * (2 * pulse)) * fade^2) := by
    filter_upwards [h.left_fst,h.det_ne .zero] with _ g nz
    have k : (fderiv ℝ (X 0) z).det = (D z 0).det := det_block _ g
    unfold fade
    rw [k,← Real.exp_nat_mul,← Real.exp_add]
    have t := Real.exp_log (abs_pos.mpr nz)
    rw [Real.log_abs] at t
    exact t.symm.trans (congrArg Real.exp (by push_cast; rarith))
  ugrow [e,(h.log_cost u v).exp.unit]

end Jacob

/-! ## Reading the exponential factors

Here are also some comparisons to wavelength. For a full crossing,
fade is comparable to an exact power of wavelength, useful particularly
when reading the Jacobian.
-/

lemma haze_clear : Clear haze := .std std_haze (by upar)

lemma t_clear : Clear Param.t := .std (by upar) (by upar)

variable [Scale] [Rig]

def FarTime (k : Hy ℝ) : Prop := Lim (k * r.P - Param.t * L)

variable {k : Hy ℝ}

lemma FarTime.match (h : Lim (k-r.N)) : FarTime k := by
  have e : Ev (k*r.P - Param.t * L = (k-r.N)*r.P + (r.N*r.P - Param.t * L)) :=
    .of_forall (by intro; rarith)
  unfold FarTime Lim
  vgrow [h.real,e,period.unit,raw.duration]

lemma FarTime.bound (h : FarTime k) : k * r.P - Param.t * L ≲[Y] 1 := Lim.real h

lemma FarTime.rate (h : FarTime k) : k ≐[Y] L := by
  have d := raw.ok.one_strict_L
  change 1 ≺[Y] L at d
  ugrow [h.bound,t_clear.unit,period.unit,d]

lemma FarTime.long (h : FarTime k) : Huge YY k := by
  refine raw.ok.hugeL.of_le_level h.rate.2 ?_
  have d := raw.ok.one_strict_L
  change 1 ≺[Y] L at d
  ugrow [h.bound,t_clear.unit,d,t_clear.pos,period.pos,raw.ok.L_pos]

variable [Span]

/-- The number of periods fits the logarithmic budget. -/
def Timed := Nat.cast n ≲[Y] L

lemma Timed.log (h : Timed) : poly ≤ Budget.poly YY L :=
  (long.poly_le_iff (Budget.poly_powers _ _)).mpr <|
    ((show Nat.cast n ≲[Y] L from h).mono (Budget.level_le_poly _ _)).trans raw.ok.hugeL.same_poly.1

lemma Timed.pay (h : Timed) : poly ≤ sub := h.log.trans raw.ok.huge.poly_log_le

abbrev FullTime := FarTime (Nat.cast n)

lemma FarTime.timed (h : FullTime) : Timed := h.rate.1

lemma fade_pos : Ev (0 < fade) := .of_forall (Real.exp_pos _)

lemma fade_pow_pos (k : Hy ℝ) : Ev (0 < fade ^ k) :=
  fade_pos.mono fun p => Real.rpow_pos_of_pos p _

lemma fade_tiny (h : Clear k) : fade ^ k ≺[poly] 1 := by
  have e : Ev (fade ^ k = Real.exp (-(pulse * k) * n)) :=
    filter_all _ => by
      unfold fade
      rw [← Real.exp_mul]
      exact congrArg Real.exp (by rarith)
  ugrow [e,exp_tiny (pulse_clear.mul h)]

lemma fade_haze : fade ^ haze ≺[poly] 1 :=
  fade_tiny haze_clear

lemma fade_big : 1 ≺[poly] fade ^ (-haze) := by
  ugrow [fade_haze,fade_pow_pos haze,fade_pos.mono fun p => Real.rpow_neg p.le haze]

lemma S_eq : Ev (S = fade ^ (1 - haze/2)) :=
  filter_all _ => by
    unfold S fade σ
    rw [← Real.exp_nat_mul, ← Real.exp_mul]
    exact congrArg Real.exp (by rarith)

lemma S_slack : S ≺[poly] fade ^ (1 - haze) := by
  have t := fade_tiny (haze_clear.div (.const 2))
  have e : Ev (S = fade ^ (1-haze) * fade ^ (haze/2)) :=
    filter_all _ => by
      rw [¡S_eq, ← Real.rpow_add ¡fade_pos]
      congr 1; rarith
  ugrow [e,t,fade_pow_pos (1-haze)]

lemma fade_floor : fade ^ (1 + haze) ≺[poly] τ ^ n := by
  have t := fade_tiny (haze_clear.div (.const 2))
  have e : Ev (fade ^ (1+haze) = τ^n * fade ^ (haze/2)) :=
    filter_all _ => by
      unfold fade τ
      rw [← Real.exp_nat_mul,← Real.exp_mul,← Real.exp_mul,← Real.exp_add]
      congr 1; rarith
  ugrow [e,t,fade_pow_pos (1+haze)]

lemma S_faded (hk : Ev (k ≤ 0.32)) (h : Ev (fade ≤ hh ^ (k - 0.01))) :
    Ev (S ≤ hh ^ (k - 0.011)) := by
  have e : Ev (k - 0.011 ≤ (k - 0.01) * (1-haze/2)) := by upar [hk]
  filter_upwards [S_eq,haze_gap.pos,fade_pos,h,raw.ok.pos,raw.ok.lt_one,e]
    with _ s d p h pos lt e
  rw [s]
  refine (Real.rpow_le_rpow p.le h d.le).trans ?_
  rw [← Real.rpow_mul pos.le]
  exact Real.rpow_le_rpow_of_exponent_ge pos lt.le e

lemma FarTime.size (h : FullTime) : fade ≐[Y] hh ^ (Param.t * r.rate) := by
  let d : Hy ℝ := -r.rate * (n * r.P - Param.t * L)
  have hd : Lim d := by unfold d Lim; vgrow [h.bound,BVP.rate.unit]
  have e : Ev (fade = hh ^ (Param.t * r.rate) * Real.exp d) :=
    filter_all _ => by
      rw [Real.rpow_def_of_pos ¡raw.ok.pos, ← Real.exp_add]
      unfold fade d pulse L
      rw [Real.log_inv]
      congr 1; rarith
  ugrow [e,hd.exp.unit]

lemma FarTime.S_size (h : FullTime) : S ≺[sub] hh ^ (1 + Pass.overshoot) := by
  have std : Std YY (1-haze/2) := by upar
  have a := h.size.rpow (Budget.level_powers _) std fade_pos (raw.ok.rpow_pos _)
  have e := raw.ok.pos.mono fun p =>
    Real.rpow_mul p.le (Param.t*r.rate) (1-haze/2)
  have cost : Ev (1+Pass.overshoot < Param.t * r.rate * (1-haze/2)) := by
    upar [raw.cost,raw.rate]
  have std' : Std YY (Param.t * r.rate * (1-haze/2)) :=
    ((show Std YY Param.t by upar).map₂ raw.std_rate (· * ·)).map₂ std (· * ·)
  have b := (raw.ok.rpow_lt_rpow std' (by upar)).mpr cost
  ugrow [a,e,b,S_eq,show Y ≤ CPU.sub from level_le_sub]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP
