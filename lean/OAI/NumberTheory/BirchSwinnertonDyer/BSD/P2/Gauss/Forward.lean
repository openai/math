module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Adapter.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Rigidity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
-- Private unfolding of width
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Scalar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss

namespace Adapter

open Flat MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace Classical

variable {d : Type} [Fintype d]

/-- Euclidean coordinates for the axis apartment -/
abbrev E (d : Type) := EuclideanSpace ℝ (Unit ⊕ d)

def chart : Plane d ≃L[ℝ] E d :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => toLp 2 (Sum.elim (fun _ => x.1) x.2)
    invFun := fun y => (y (.inl ()), fun i => y (.inr i))
    left_inv := fun _ => rfl
    right_inv := by intro y; ext (_|_) <;> rfl
    map_add' := by intros; ext (_|_) <;> rfl
    map_smul' := by intros; ext (_|_) <;> rfl }

theorem inner_chart (x y : Plane d) :
    ⟪chart x,chart y⟫ = x.1*y.1 + ∑ i, x.2 i*y.2 i := by
  simp [PiLp.inner_apply,Fintype.sum_sum_type,chart,mul_comm]

theorem norm_chart (x : Plane d) :
    ‖chart x‖ = Real.sqrt (x.1^2 + ∑ i, (x.2 i)^2) := by
  rw [← Real.sqrt_sq (norm_nonneg (chart x)), ← real_inner_self_eq_norm_sq,
    inner_chart]
  simp [sq]

theorem dist_chart (x y : Plane d) :
    dist (chart x) (chart y) = Real.sqrt ((x.1-y.1)^2 + ∑ i, (x.2 i-y.2 i)^2) := by
  rw [dist_eq_norm_sub, ← map_sub,norm_chart]; rfl

private theorem mp_chart (μ : Measure ℝ) [SigmaFinite μ] (ν : Measure (E d))
    (h : MeasurePreserving (toLp 2) (Measure.pi fun _ => μ) ν) :
    MeasurePreserving chart (μ.prod (Measure.pi fun _ => μ)) ν := by
  have h' := h.comp ((measurePreserving_sumPiEquivProdPi_symm
      (X := fun _ => ℝ) (fun _ => μ)).comp
    ((measurePreserving_piUnique (X := fun _ => ℝ) (fun _ => μ)).symm.prod
      (MeasurePreserving.id _)))
  convert h' using 1
  funext x
  ext (_|_) <;> rfl

theorem volume_chart : MeasurePreserving (chart (d := d)) :=
  mp_chart (d := d) volume volume (PiLp.volume_preserving_toLp _)

theorem width_chart (s : Finset (Plane d)) :
    width s = H.gwidth (s.image chart) := by
  have h := mp_chart (gaussianReal 0 1) (stdGaussian (E d))
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  unfold width
  rw [H.gwidth_eq]
  by_cases hs : s.Nonempty
  · rw [_root_.dite_eq_left hs,_root_.dite_eq_left (hs.image _)]
    rw [← h.integral_comp chart.toHomeomorph.measurableEmbedding]
    simp [Finset.sup'_image,inner_chart,mul_comm]
  · simp [hs]

section
variable (v : H.Axis)

private theorem dist_space (x y : H.Space H.Base d) :
    dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + ∑ i, dist (x.snd i) (y.snd i)^2) := by
  rw [prod_dist_eq_add (p := 2) (by norm_num), PiLp.dist_eq_sum (p := 2) (by norm_num) x.snd]
  norm_num [← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (by positivity)]

theorem dist_zero (x : Point d) : dist (axisPlace v x) 0 = pointNorm x := by
  rw [dist_space]
  simp [norm_smul,v.property,pointNorm]

variable (P : Page d)

private def line (i : d) : H.TLine := ⟨_,_,P.ne i⟩

omit [Fintype d] in
private theorem line_eq (i : d) (x : Plane d) :
    ((P.place x).2 i).asH = (line P i).place (x.2 i) := by
  simp [Page.place, line,H.TLine.place,apply_ite Tripod.asH]

theorem dist_page (x y : Plane d) :
    dist (axisPlace v (P.place x)) (axisPlace v (P.place y)) =
      dist (chart x) (chart y) := by
  rw [dist_chart,dist_space]
  simp only [axisPlace_fst,axisPlace_snd,line_eq,H.TLine.dist_place,Real.dist_eq, sq_abs]
  simp [dist_eq_norm_sub,← sub_smul,norm_smul,v.property,Page.place]

omit [Fintype d] in
theorem dil_page (x : Plane d) {t : ℝ} (ht : 0 < t) :
    H.Space.dilate t (axisPlace v (P.place x)) = axisPlace v (P.place (t • x)) := by
  apply H.Space.ext
  · simp [Page.place,mul_smul]
  · ext i <;> simp [line_eq,H.TLine.dilate_place _ ht.le]

end

private theorem width_bound (p : TF (Point d) ℚ) (hl : p.Large)
    (hd : ∀ x, p.dist x 0 = pointNorm x) (s : Finset (Point d)) :
    p.width s ≤ max 1 (∑ x ∈ s, pointNorm x) := by
  apply le_max_of_le_right
  apply (p.width_mono (Finset.subset_insert (0 : Point d) s)).trans
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h := p.width_submod hl {x,0} (insert 0 s) ⟨0,by simp⟩
    rw [Finset.sum_insert hx,show insert 0 (insert x s) = ({x,0} : Finset _) ∪ insert 0 s by
      ext; simp; tauto]
    apply (le_add_of_nonneg_left (p.width_nonneg _)).trans (h.trans ?_)
    rw [p.width_pair,hd]
    gcongr

section
variable (v : H.Axis) (q : TF (H.Space H.Base d) ℚ)
    (hd : q.Realizes) (ht : q.Triv) (hh : q.Homogeneous H.Space.dilate)

include hd ht in
theorem page_width (P : Page d) (s : Finset (Plane d)) :
    ((q.pull (axisPlace v)).pull P.place).width s = width s := by
  rw [width_chart]
  let p := (q.pull (axisPlace v)).pull P.place
  have h : (p.pull chart.symm).Realizes := by
    intro x y
    simp only [p,TF.pull_dist,hd _ _,dist_page, ContinuousLinearEquiv.apply_symm_apply]
  have l : (p.pull chart.symm).Large :=
    TF.large_of_triv (by simpa [p])
  rw [← TF.width_eq _ h l, p.pull_width chart.symm,Finset.image_image]
  simp [p,Function.comp_def]

include hh in
omit [Fintype d] in
private theorem val_hom (P : Page d) (u : ℝ) (hu : 0 < u)
    {I : Type} (F : Format (Plane d) I) (a : I → ℚ) :
    val (q.pull (axisPlace v)) (F.map (fun x => P.place (u • x))) a =
      (val (q.pull (axisPlace v)) (F.map P.place) a)^u := by
  by_cases ha : a = 0
  · simp [ha,val_zero,Real.zero_rpow hu.ne']
  have := F.finite
  let t := Ten.of ((F.map P.place).asH.map (axisPlace v)) a
  have hn : t.NZ := ha
  change (wbExp (q.on ((F.map (fun x => P.place (u • x))).asH.map (axisPlace v)) a) : ℝ)
    = (wbExp (q t) : ℝ)^u
  rw [show (F.map (fun x => P.place (u • x))).asH.map (axisPlace v)
      = ((F.map P.place).asH.map (axisPlace v)).map (H.Space.dilate u) by
        simp [H.Format.map_map,dil_page v P _ hu]]
  change (wbExp (q (t.push (H.Space.dilate u))) : ℝ) = _
  rw [← q.coe_real hn, ← q.coe_real ((t.push_nz _).mpr hn), ← exp_scale hu, wbScale_coe, hh hu]

include hd ht hh in
theorem geometric : Geometric (val (q.pull (axisPlace v))) := by
  let p := q.pull (axisPlace v)
  have hd0 (x) : p.dist x 0 = pointNorm x := by simp [p,hd _ _,Adapter.dist_zero]
  have de : p.dist e 0 = 1 := by
    rw [hd0]
    simp [pointNorm,e,show Tripod.rad 0 = 0 from rfl]
  have t : p.Triv := ht
  exact {
    toScalar := scalar p t de
    add := fun s => val_add p s (width_bound p (TF.large_of_triv t) hd0 s)
    width_nonneg := fun s => by rw [width_chart]; exact H.gwidth_nonneg _
    width_pair := fun x y => by
      rw [width_chart,Finset.image_insert,Finset.image_singleton,H.gwidth_pair,dist_chart]
    homogeneity := val_hom v q hh
    page_law := fun P s hs _ _ _ _ _ A => by rw [val_page _ P s hs A,page_width v q hd ht]
  }

end

end Adapter

open Flat

variable {d K : Type} [Fintype d] [Field K] [CharZero K]

theorem axisVal_geometric_impl (v : H.Axis) (p : TF (H.Space H.Base d) K)
    (hd : p.Realizes) (ht : p.Triv) (hh : p.Homogeneous H.Space.dilate) :
    Geometric (axisVal v p) := by
  apply Adapter.geometric v (p.pullCoeff (Rat.castHom K))
  · intro x y; rw [TF.pullCoeff_dist]; exact hd x y
  · apply LogVal.ext
    intro x
    by_cases hx : x = 0
    · simp [hx]
    unfold TF.Triv at ht
    simp [ht,LogVal.trivial,hx]
  · intro t h a
    exact hh h (a.mapCoeff (Rat.castHom K))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss
