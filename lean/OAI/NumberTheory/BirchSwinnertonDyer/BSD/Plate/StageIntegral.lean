module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageCalc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Smooth parameter integral over an interval.

`M.PathAt N f a b x` abbreviates joint smoothness of `f : ℝ × X → Y` along the
interval: for all `t ∈ uIcc a b`, smooth at `(t,x)`.

* `h.eventually` (near x), `.pre`, `.post`, `.param`.
* `.time` smooth in t, `.slice` smooth in x; `.left`, `.right`,
  `.left_slice`, `.right_slice`, `.continuousOn`.
* When target `Room E`:
  `.integral` smooth in x. `.dv_integral` derivative by integrating dvs.
  `.dt` smooth-family partial t-derivative; `.integral_dt` FTC.
  `.dv_integral'` and `.integral_time` using joint dv.
  `.intervalIntegrable`, `.bounded`, `.dv_slice`, `.intervalIntegrable_dv`.
  `.integral_variable` and `.dv_integral_variable` with variable endpoints.
* When also `M = Room F`:
  `.partial_fderiv` smooth-family x derivative.
  `.hasFDerivAt_integral`.
* Also `eventually_tube`, `SmoothAt.dv_fst_arg` etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Tube lemma in filter form. -/
theorem eventually_tube {s : Set X} (hs : IsCompact s)
    {P : X × Y → Prop} {y : Y}
    (h : ∀ x ∈ s, ∀ᶠ z in 𝓝 (x, y), P z) :
    ∀ᶠ v in 𝓝 y, ∀ x ∈ s, P (x, v) := by
  have hsub : s ×ˢ {y} ⊆ interior {z | P z} := by
    rintro ⟨x,y'⟩ ⟨hx, (rfl : y' = y)⟩
    exact mem_interior_iff_mem_nhds.mpr (h _ hx)
  obtain ⟨u,v,-,ov,su,yv,H⟩ := generalized_tube_lemma hs isCompact_singleton isOpen_interior hsub
  filter_upwards [ov.mem_nhds (yv rfl)] with v hv x hx
  exact interior_subset (H (mk_mem_prod (su hx) hv))

namespace Stage

variable {M : Stage X} {N : Stage Y} {P : Stage Z}

/-- Smooth family along an interval; see `PathAt.integral` and `PathAt.dv_integral`. -/
def PathAt (M : Stage X) (N : Stage Y) (f : ℝ × X → Y) (a b : ℝ) (x : X) : Prop :=
  ∀ t ∈ uIcc a b, ((Room ℝ).prod M).SmoothAt N f (t,x)

namespace PathAt

variable {f : ℝ × X → Y} {a b t : ℝ} {x : X}

theorem eventually (h : M.PathAt N f a b x) : ∀ᶠ y in 𝓝 x, M.PathAt N f a b y :=
  eventually_tube isCompact_uIcc (fun _ ht => (h _ ht).eventually)

theorem post {g : Y → Z} (h : M.PathAt N f a b x)
    (hg : ∀ t ∈ uIcc a b, N.SmoothAt P g (f (t,x))) :
    M.PathAt P (fun z => g (f z)) a b x :=
  fun t ht => (h t ht).trans (hg t ht)

theorem pre {g : Z → X} {z : Z} (h : M.PathAt N f a b (g z))
    (hg : P.SmoothAt M g z) :
    P.PathAt N (fun p => f (p.1,g p.2)) a b z := fun t ht =>
  (((Room ℝ).smoothAt_fst P).prodMk (((Room ℝ).smoothAt_snd P).trans hg)).trans (h t ht)

theorem param (h : M.PathAt N f a b x) :
    (Room (M.Model x)).PathAt N (fun p => f (p.1,M.param x p.2)) a b (M.coord x x) :=
  pre (by rw [(M.chart x).eq]; exact h) (M.chart x).smooth_inv

theorem time (h : M.PathAt N f a b x) (ht : t ∈ uIcc a b) :
    (Room ℝ).SmoothAt N (fun t => f (t,x)) t :=
  ((Room ℝ).smoothAt_id.prodMk ((Room ℝ).smoothAt_const M)).trans (h _ ht)

theorem slice (h : M.PathAt N f a b x) (ht : t ∈ uIcc a b) :
    M.SmoothAt N (fun y => f (t,y)) x :=
  ((M.smoothAt_const (Room ℝ)).prodMk M.smoothAt_id).trans (h _ ht)

theorem continuousOn (h : M.PathAt N f a b x) :
    ContinuousOn (fun t => f (t,x)) (uIcc a b) := fun _ ht =>
  (h.time ht).continuousAt.continuousWithinAt

theorem left (h : M.PathAt N f a b x) :
    ((Room ℝ).prod M).SmoothAt N f (a,x) :=
  h a left_mem_uIcc

theorem right (h : M.PathAt N f a b x) :
    ((Room ℝ).prod M).SmoothAt N f (b,x) :=
  h b right_mem_uIcc

theorem left_slice (h : M.PathAt N f a b x) : M.SmoothAt N (fun y => f (a,y)) x :=
  h.slice left_mem_uIcc

theorem right_slice (h : M.PathAt N f a b x) : M.SmoothAt N (fun y => f (b,y)) x :=
  h.slice right_mem_uIcc

theorem intervalIntegrable {f : ℝ × X → E} (h : M.PathAt (Room E) f a b x) :
    IntervalIntegrable (fun t => f (t,x)) volume a b :=
  h.continuousOn.intervalIntegrable

theorem partial_fderiv {f : ℝ × E → F} {x : E}
    (h : (Room E).PathAt (Room F) f a b x) :
    (Room E).PathAt (Room (E →L[ℝ] F)) (fun p => fderiv ℝ (fun y => f (p.1,y)) p.2)
      a b x := by
  intro t ht
  let V := Room E
  let W := (Room ℝ).prod V
  let g : (ℝ × E) × E → F := fun p => f (p.1.1,p.2)
  have hg : (W.prod V).SmoothAt (Room F) g ((t,x),x) :=
    ((W.smoothAt_fst V).fst.prodMk (W.smoothAt_snd V)).trans (h t ht)
  exact ((Room ℝ).smoothAt_snd V).param_fderiv (f := g) hg

theorem dv_slice {f : ℝ × X → E} (h : M.PathAt (Room E) f a b x)
    (v : M.Tx x) (ht : t ∈ uIcc a b) :
    (Room ℝ).SmoothAt (Room E) (fun t => M.dv (fun y => f (t,y)) x v) t :=
  (h.param.partial_fderiv.time ht).clm_apply
    ((Room ℝ).smoothAt_const _ (c := M.dcoord x v))

theorem intervalIntegrable_dv {f : ℝ × X → E} (h : M.PathAt (Room E) f a b x)
    (v : M.Tx x) :
    IntervalIntegrable (fun t => M.dv (fun y => f (t,y)) x v) volume a b :=
  ContinuousOn.intervalIntegrable (fun _ ht => (h.dv_slice v ht).continuousAt.continuousWithinAt)

theorem bounded {f : ℝ × X → E} (h : M.PathAt (Room E) f a b x) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc a b, ‖f (t,y)‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn h.continuousOn
  refine ⟨C+1, eventually_tube (P := fun p => ‖f p‖ ≤ C+1) isCompact_uIcc fun t ht => ?_⟩
  exact (h t ht).continuousAt.norm.eventually
    (ge_mem_nhds ((hC t ht).trans_lt (lt_add_one C)))

theorem hasFDerivAt_integral {f : ℝ × E → F} {x : E}
    (h : (Room E).PathAt (Room F) f a b x) :
    HasFDerivAt (fun y => ∫ t in a..b, f (t,y))
      (∫ t in a..b, fderiv ℝ (fun y => f (t,y)) x) x := by
  obtain ⟨C,hC⟩ := h.partial_fderiv.bounded
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (F := fun y t => f (t,y)) (F' := fun y t => fderiv ℝ (fun z => f (t,z)) y)
    (bound := fun _ => C) (h.eventually.and hC)
  · filter_upwards [h.eventually] with y hy
    exact (intervalIntegrable_iff.mp hy.intervalIntegrable).aestronglyMeasurable
  · exact h.intervalIntegrable
  · exact (intervalIntegrable_iff.mp h.partial_fderiv.intervalIntegrable).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht y hy => hy.2 t (uIoc_subset_uIcc ht)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t ht y hy =>
      (hy.1.slice (uIoc_subset_uIcc ht)).differentiableAt.hasFDerivAt

private theorem contDiffAt_integral {f : ℝ × E → F} {x : E}
    (h : (Room E).PathAt (Room F) f a b x) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in a..b, f (t,y)) x := by
  rw [contDiffAt_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨_, h.eventually, fun _ hy => hy.hasFDerivAt_integral.continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨_, ⟨_, h.eventually, fun _ hy => PathAt.hasFDerivAt_integral hy⟩, ih h.partial_fderiv⟩

theorem integral {f : ℝ × X → E} (h : M.PathAt (Room E) f a b x) :
    M.SmoothAt (Room E) (fun y => ∫ t in a..b, f (t,y)) x :=
  smoothAt_iff_contDiffAt.mpr (h.param.eventually.mono fun _ hy => hy.contDiffAt_integral)

theorem dv_integral {f : ℝ × X → E} (h : M.PathAt (Room E) f a b x) (v : M.Tx x) :
    M.dv (fun y => ∫ t in a..b, f (t,y)) x v =
      ∫ t in a..b, M.dv (fun y => f (t,y)) x v := by
  have q := congrArg (fun L : M.Model x →L[ℝ] E => L (M.dcoord x v))
    h.param.hasFDerivAt_integral.fderiv
  refine q.trans ?_
  exact ContinuousLinearMap.intervalIntegral_apply h.param.partial_fderiv.intervalIntegrable _

end PathAt

theorem SmoothAt.dv_fst_arg {f : X × Y → E} {x : X} {y : Y}
    (hf : (M.prod N).SmoothAt (Room E) f (x,y)) (v : M.Tx x) :
    M.dv (fun x => f (x,y)) x v = (M.prod N).dv f (x,y) (v,0) := by
  rw [(M.smoothAt_id.prodMk (M.smoothAt_const N)).dv_trans hf,
    M.smoothAt_id.D_prodMk (M.smoothAt_const N), D_const, D_id]
  rfl

theorem SmoothAt.dv_snd_arg {f : X × Y → E} {x : X} {y : Y}
    (hf : (M.prod N).SmoothAt (Room E) f (x,y)) (w : N.Tx y) :
    N.dv (fun y => f (x,y)) y w = (M.prod N).dv f (x,y) (0,w) := by
  rw [((N.smoothAt_const M).prodMk N.smoothAt_id).dv_trans hf,
    (N.smoothAt_const M).D_prodMk N.smoothAt_id, D_const, D_id]
  rfl

theorem SmoothAt.dv_prod_arg {f : X × Y → E} {x : X} {y : Y}
    (hf : (M.prod N).SmoothAt (Room E) f (x,y)) (v : M.Tx x) (w : N.Tx y) :
    (M.prod N).dv f (x,y) (v,w) =
      M.dv (fun x => f (x,y)) x v + N.dv (fun y => f (x,y)) y w := by
  rw [hf.dv_fst_arg, hf.dv_snd_arg, ← map_add]
  congr 1
  show (v,w) = (v+0,0+w)
  simp

namespace PathAt
variable {f : ℝ × X → E} {a b t : ℝ} {x : X}

theorem dt (h : M.PathAt (Room E) f a b x) :
    M.PathAt (Room E) (fun p => deriv (fun t => f (t,p.2)) p.1) a b x := by
  let V := Room ℝ
  let W := V.prod M
  let g : (ℝ × X) × ℝ → E := fun p => f (p.2,p.1.2)
  intro t ht
  have hg : (W.prod V).SmoothAt (Room E) g ((t,x),t) :=
    ((W.smoothAt_snd V).prodMk (W.smoothAt_fst V).snd).trans (h t ht)
  exact ((V.smoothAt_fst M).param_fderiv (f := g) hg).clm_apply (W.smoothAt_const V (c := 1))

theorem integral_dt (h : M.PathAt (Room E) f a b x) :
    ∫ t in a..b, deriv (fun t => f (t,x)) t = f (b,x) - f (a,x) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht => (h.time ht).differentiableAt.hasDerivAt) h.dt.intervalIntegrable

theorem integral_time (h : M.PathAt (Room E) f a b x) :
    ∫ t in a..b, ((Room ℝ).prod M).dv f (t,x) ((1:ℝ),0) = f (b,x) - f (a,x) :=
  (intervalIntegral.integral_congr (fun t ht => ((h t ht).dv_fst_arg (1 : ℝ)).symm)).trans
    h.integral_dt

theorem dv_integral' (h : M.PathAt (Room E) f a b x) (v : M.Tx x) :
    M.dv (fun y => ∫ t in a..b, f (t,y)) x v =
      ∫ t in a..b, ((Room ℝ).prod M).dv f (t,x) (0,v) :=
  (h.dv_integral v).trans (intervalIntegral.integral_congr fun t ht => (h t ht).dv_snd_arg v)

theorem integral_variable {u w : X → ℝ} (h : M.PathAt (Room E) f (u x) (w x) x)
    (hu : M.SmoothAt (Room ℝ) u x) (hw : M.SmoothAt (Room ℝ) w x) :
    M.SmoothAt (Room E) (fun y => ∫ t in u y..w y, f (t,y)) x := by
  let V := Room ℝ
  have hs (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : (w x - u x)*t + u x ∈ uIcc (u x) (w x) := by
    rw [uIcc_of_le zero_le_one] at ht
    rw [show (w x - u x)*t + u x = (1-t) • u x + t • w x by simp only [smul_eq_mul]; ring]
    exact convex_uIcc _ _ left_mem_uIcc right_mem_uIcc (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel _ _)
  have hp : M.PathAt (Room E) (fun p => f ((w p.2 - u p.2)*p.1 + u p.2,p.2)) 0 1 x := by
    intro t ht
    have h2 := V.smoothAt_snd M (p := (t,x))
    exact (((((h2.trans (hw.sub hu)).mul (V.smoothAt_fst M)).add (h2.trans hu)).prodMk h2).trans
      (h _ (hs t ht)))
  refine ((hw.sub hu).smul hp.integral).congr (Eventually.of_forall fun y => ?_)
  simpa using intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (fun t => f (t,y)) (w y - u y) (u y)

theorem integral_limits (h : M.PathAt (Room E) f a b x) :
    ((Room (ℝ × ℝ)).prod M).SmoothAt (Room E)
      (fun p => ∫ t in p.1.1..p.1.2, f (t,p.2)) ((a,b),x) := by
  let W := (Room ℝ).prod (Room ℝ)
  exact (h.pre (W.smoothAt_snd M (p := ((a,b),x)))).integral_variable
    (W.smoothAt_fst M).fst (W.smoothAt_fst M).snd

theorem dv_integral_limits (h : M.PathAt (Room E) f a b x) (c d : ℝ) (v : M.Tx x) :
    ((Room (ℝ × ℝ)).prod M).dv
      (fun p => ∫ t in p.1.1..p.1.2, f (t,p.2)) ((a,b),x) ((c,d),v) =
      d • f (b,x) - c • f (a,x) + ∫ t in a..b, M.dv (fun y => f (t,y)) x v := by
  have meas {t} (ht : t ∈ uIcc a b) : StronglyMeasurableAtFilter (fun t => f (t,x)) (𝓝 t) volume := by
    obtain ⟨s,hs,os,ts⟩ := mem_nhds_iff.mp (h.time ht).eventually
    exact ContinuousAt.stronglyMeasurableAtFilter os (fun _ ht' => (hs ht').continuousAt) _ ts
  rw [h.integral_limits.dv_prod_arg, h.dv_integral, dv_room,
    (intervalIntegral.integral_hasFDerivAt h.intervalIntegrable
      (meas left_mem_uIcc) (meas right_mem_uIcc)
      (h.time left_mem_uIcc).continuousAt (h.time right_mem_uIcc).continuousAt).fderiv]
  rfl

theorem dv_integral_variable {u w : X → ℝ} (h : M.PathAt (Room E) f (u x) (w x) x)
    (hu : M.SmoothAt (Room ℝ) u x) (hw : M.SmoothAt (Room ℝ) w x) (v : M.Tx x) :
    M.dv (fun y => ∫ t in u y..w y, f (t,y)) x v =
      M.dv w x v • f (w x,x) - M.dv u x v • f (u x,x) +
      ∫ t in u x..w x, M.dv (fun y => f (t,y)) x v := by
  rw [((hu.pair hw).prodMk M.smoothAt_id).dv_trans h.integral_limits,
    (hu.pair hw).D_prodMk M.smoothAt_id, D_id, D_eq_dv, hu.dv_pair hw]
  exact h.dv_integral_limits _ _ _

end PathAt

theorem Smooth.pathAt {f : ℝ × X → Y} (h : ((Room ℝ).prod M).Smooth N f)
    (a b : ℝ) (x : X) : M.PathAt N f a b x := fun _ _ => h _

theorem Smooth.integral {f : ℝ × X → E} (h : ((Room ℝ).prod M).Smooth (Room E) f)
    (a b : ℝ) : M.Smooth (Room E) (fun x => ∫ t in a..b, f (t,x)) :=
  fun _ => (h.pathAt _ _ _).integral

end Stage

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
