module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVacLambda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSurfaceDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSurfaceAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManEinstein
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic

/-!
# Slice data

API connecting Cauchy data in fixed coordinates with spacetime geometry.
Includes:

* naturality of constraint expressions (the contraction step for momentum
  uses the transformation of the inverse metric);
* convergence of induced data in the sense of `TendsCAt`. To choose the
  normal consistently we use joint convergence of cones, which lets us
  project a fixed timelike vector near the point. This is the only part
  sensitive to time orientation;
* horizontal slice results with the orientation of `Coord.sliceData`;
* formulas for zooming in by dilating arguments. These scale identities
  follow directly from the coordinate definitions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

open SmoothBranching.Extensions
open scoped TensorRing.Gen

open _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise

namespace Coord

/-! ### Naturality of constraints -/

variable {n : ℕ} {h k : V n → Mat n n} {f : V n → V n} {x : V n}

lemma trace_sq_mul_comm (X Y : Mat n n) :
    ((X * Y) * (X * Y)).trace = ((Y * X) * (Y * X)).trace := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

public lemma IsMetricAt.ham_pullback [CurvatureAPI]
    (hh : IsMetricAt 2 h (f x)) (hf : ContDiffAt ℝ 3 f x)
    (hd : (jacmat f x).det ≠ 0) :
    ham (Coord.pullback f h) (Coord.pullback f k) x = ham h k (f x) := by
  let Y := jacmat f x
  let X := (Coord.pullback f h x)⁻¹ * Yᵀ * k (f x)
  have a : (Coord.pullback f h x)⁻¹ * Coord.pullback f k x = X * Y := by
    simp only [X, Y, Coord.pullback, pull, Matrix.mul_assoc]
  have b : Y * X = (h (f x))⁻¹ * k (f x) := by
    simp only [X, Y, Coord.pullback, ← Matrix.mul_assoc, push_inv_pull _ hd]
  simp only [ham, hh.scalar_pullback hf hd, a]
  rw [Matrix.trace_mul_comm X, trace_sq_mul_comm, b]

public lemma IsMetricAt.mom_pullback [CurvatureAPI]
    (hh : IsMetricAt 1 h (f x)) (hf : ContDiffAt ℝ 2 f x)
    (hd : (jacmat f x).det ≠ 0) (hk : ContDiffAt ℝ 1 k (f x)) :
    mom (Coord.pullback f h) (Coord.pullback f k) x =
    (jacmat f x)ᵀ *ᵥ mom h k (f x) := by
  funext i
  unfold mom
  rw [hh.nabla_pullback hf hd hk, ← push_inv_pull (h (f x)) hd]
  simp only [Coord.pullback, pull3, eval3, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.mul_apply, Matrix.col]
  tensor_ring

end Coord

namespace Data

variable {d : Data} {f : V 3 → V 3} {x : V 3}

public lemma ValidAt.pullback (hd : d.ValidAt (f x)) (hdet : (jacmat f x).det ≠ 0) :
    (d.pullback f).ValidAt x :=
  ⟨hd.pos.pull_of_det_ne hdet, hd.symm.pull _⟩

public lemma VacAtΛ.pullback [CurvatureAPI] {Λ : ℝ} (hd : d.VacAtΛ Λ (f x))
    (hcd : ContDiffAt ℝ 2 d (f x)) (hv : ∀ᶠ y in 𝓝 (f x), d.ValidAt y)
    (hf : ContDiffAt ℝ 3 f x) (hdet : (jacmat f x).det ≠ 0) :
    (d.pullback f).VacAtΛ Λ x := by
  have h : Coord.IsMetricAt 2 d.h (f x) :=
    ⟨hcd.fst, hv.mono (fun _ h => h.pos.isSymm), hd.pos.det_ne⟩
  have k : ContDiffAt ℝ 1 d.k (f x) := hcd.snd.of_le (by decide)
  refine ⟨hd.toValidAt.pullback hdet, (h.ham_pullback hf hdet).trans hd.ham,
    ((h.of_le (by decide)).mom_pullback (hf.of_le (by decide)) hdet k).trans ?_⟩
  change _ *ᵥ d.mom (f x) = 0
  rw [hd.mom, Matrix.mulVec_zero]

public lemma VacAt.pullback [CurvatureAPI] (hd : d.VacAt (f x))
    (hcd : ContDiffAt ℝ 2 d (f x)) (hv : ∀ᶠ y in 𝓝 (f x), d.ValidAt y)
    (hf : ContDiffAt ℝ 3 f x) (hdet : (jacmat f x).det ≠ 0) :
    (d.pullback f).VacAt x :=
  vacAtΛ_zero.mp ((vacAtΛ_zero.mpr hd).pullback hcd hv hf hdet)

public lemma contDiffAt_pullback {k : ℕ∞ω}
    (hd : ContDiffAt ℝ k d (f x)) (hf : ContDiffAt ℝ (k + 1) f x) :
    ContDiffAt ℝ k (d.pullback f) x :=
  (Coord.contDiffAt_pullback hd.fst hf).prodMk (Coord.contDiffAt_pullback hd.snd hf)

end Data

/-! ### Smooth convergence of hypersurface data -/

namespace TendsCAt

variable {ι : Type*} {l : Filter ι} {k r : ℕ∞ω}

section
variable {m n : ℕ} {G : ι → V n → Mat n n} {g : V n → Mat n n}
    {F : ι → V m → V n} {f : V m → V n} {x : V m}

lemma jacmat_aux (hf : TendsCAt k l F f x) (h : r + 1 ≤ k) :
    TendsCAt r l (fun i => jacmat (F i)) (jacmat f) x := by
  have he (u : V m → V n) :
      jacmat u = fun y => (matCL n m).symm (fderiv ℝ u y) :=
    funext fun y => by rw [← matCL_jacmat, ContinuousLinearEquiv.symm_apply_apply]
  simp only [he]
  exact (hf.fderiv_right h).post (matCL n m).symm.contDiff.contDiffAt

lemma pd_aux (hf : TendsCAt k l F f x) (i : Fin m) (h : r + 1 ≤ k) :
    TendsCAt r l (fun a => pd i (F a)) (pd i f) x :=
  (hf.fderiv_right h).clm_apply tendsCAt_fixed

lemma pullback_aux (hg : TendsCAt k l G g (f x)) (hf : TendsCAt (k + 1) l F f x) :
    TendsCAt k l (fun i => Coord.pullback (F i) (G i)) (Coord.pullback f g) x :=
  (((hf.of_le le_self_add).andThen hg).prodMk (hf.jacmat_aux le_rfl)).post
    (contDiffAt_fst.pull contDiffAt_snd)

public lemma coord_second (hg : TendsCAt (k + 1) l G g (f x))
    (hf : TendsCAt (k + 1 + 1) l F f x)
    {N : ι → V m → V n} {ν : V m → V n} (hn : TendsCAt k l N ν x)
    (hd : (g (f x)).det ≠ 0) :
    TendsCAt k l (fun i y => Coord.second (G i) (F i) y (N i y))
      (fun y => Coord.second g f y (ν y)) x := by
  have hF := hf.of_le (show k ≤ _ from le_trans le_self_add le_self_add)
  have hf₁ i := hf.pd_aux i (r := k) le_self_add
  have ha (i j) :
      TendsCAt k l (fun a y => Coord.acc (G a) (F a) y i j) (fun y => Coord.acc g f y i j) x :=
    ((hf.pd_aux j le_rfl).pd_aux i le_rfl).add
      ((hF.prodMk ((hf₁ i).prodMk (hf₁ j))).andThen (hg.christApply le_rfl hd _ _))
  have hG := hF.andThen (hg.of_le le_self_add)
  have hm :
      TendsCAt k l (fun a y i j => Coord.second (G a) (F a) y (N a y) i j)
        (fun y i j => Coord.second g f y (ν y) i j) x :=
    .pi fun i => .pi fun j =>
      ((hG.prodMk (hn.prodMk (ha i j))).post
        (contDiffAt_fst.bil contDiffAt_snd.fst contDiffAt_snd.snd)).neg
  exact hm

end

public lemma data_pullback {D : ι → Data} {d : Data} {F : ι → V 3 → V 3}
    {f : V 3 → V 3} {x : V 3}
    (hd : TendsCAt k l D d (f x)) (hf : TendsCAt (k + 1) l F f x) :
    TendsCAt k l (fun i => (D i).pullback (F i)) (d.pullback f) x :=
  (hd.fst.pullback_aux hf).prodMk (hd.snd.pullback_aux hf)

public lemma cone_normal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {C : ι → E → Cone (m + 1)} {c : E → Cone (m + 1)}
    {A : ι → E → Mat (m + 1) m} {a : E → Mat (m + 1) m} {x : E}
    (hg : TendsCAt k l (fun i y => (C i y).g) (fun y => (c y).g) x)
    (ha : TendsCAt k l A a x)
    (hc : ContinuousAt c x) (hi : Tendsto (fun z => C z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (c x)))
    (hx : (c x).Good) (hp : (pull (c x).g (a x)).PosDef) :
    TendsCAt k l (fun i y => (C i y).normal (A i y)) (fun y => (c y).normal (a y)) x := by
  obtain ⟨u, hu⟩ := hx.exists_time
  have h : ContDiffAt ℝ k
      (fun p : Mat (m + 1) (m + 1) × Mat (m + 1) m =>
        timeUnit p.1 (projPerp p.1 p.2 *ᵥ u)) ((c x).g, a x) := by
    have hf : ContDiffAt ℝ k Prod.fst ((c x).g, a x) := contDiffAt_fst
    have hp' := hf.projPerp contDiffAt_snd hp.det_ne
    exact hf.timeUnit (hp'.matrix_mulVec contDiffAt_const)
      (hx.neg (hx.time_projPerp hp hu))
  have hh := (hg.prodMk ha).post h
  have h₁ := Cone.normal_eventually_eq hi ha.tendsto hx hp hu
  have h₂ := Cone.normal_eventually_eq hc.tendsto ha.contDiffAt.continuousAt.tendsto hx hp hu
  exact hh.congr h₁.symm h₂.symm

section

variable {G : ι → Lor (flat 4)} {g : Lor (flat 4)}

public lemma first [SurfaceAPI] {m : ℕ} {F : ι → V m → V 4} {f : V m → V 4} {x : V m}
    (hg : TendsCAt k l (fun i => (G i).mat) g.mat (f x))
    (hf : TendsCAt (k + 1) l F f x) :
    TendsCAt k l (fun i => (G i).first (flat m) (F i)) (g.first (flat m) f) x := by
  simp only [Lor.flat_first]
  exact hg.pullback_aux hf

public lemma dataK [SurfaceAPI] {F : ι → V 3 → V 4} {f : V 3 → V 4} {x : V 3}
    (hg : TendsCAt (k + 1) l (fun i => (G i).mat) g.mat (f x))
    (hf : TendsCAt (k + 1 + 1) l F f x)
    (hc : ContinuousAt g.cone (f x))
    (hci : Tendsto (fun z => (G z.1).cone z.2) (l ×ˢ 𝓝 (f x)) (𝓝 (g.cone (f x))))
    (hx : (g.cone (f x)).Good)
    (hp : (g.first (flat 3) f x).PosDef) :
    TendsCAt k l (fun i => (G i).dataK (flat 3) (F i)) (g.dataK (flat 3) f) x := by
  have hG := ((hf.of_le le_self_add).andThen hg).of_le (m := k) le_self_add
  have hJ := hf.jacmat_aux (r := k) le_self_add
  rw [Lor.flat_first, Coord.pullback] at hp
  have hn := cone_normal (C := fun i y => (G i).cone (F i y)) (c := fun y => g.cone (f y))
    hG hJ (hc.comp hf.contDiffAt.continuousAt)
    (hci.comp (tendsto_fst.prodMk hf.tendsto)) hx hp
  unfold Lor.dataK
  simp only [Lor.flat_second, Lor.normal, ← jacmat_eq_jac]
  exact hg.coord_second hf hn hx.det_ne

end

end TendsCAt

/-! ### Bundling the pair -/

namespace Lor

variable {N : Mfd 4}

/-- The induced Cauchy data; use for spacelike slices. -/
@[expose] public noncomputable def induced (g : Lor N) (f : V 3 → N) : Data :=
  fun x => (g.first (flat 3) f x, g.dataK (flat 3) f x)

variable {g : Lor N} {U : Set N} {f : V 3 → N} {x : V 3}

public lemma Regular.contDiffAt_induced [SurfaceAPI] {k : ℕ∞ω}
    (hg : g.Regular (k + 1) U) (hf : CdAt (flat 3) N (k + 1 + 1) f x)
    (hx : f x ∈ U) (hp : (g.first (flat 3) f x).PosDef) :
    ContDiffAt ℝ k (g.induced f) x :=
  ((hg.contDiffAt_first hf hx).of_le le_self_add).prodMk (hg.contDiffAt_dataK hf hx hp)

public lemma Regular.validAt_induced [SurfaceAPI]
    (hg : g.Regular 1 U) (hf : CdAt (flat 3) N 2 f x)
    (hx : f x ∈ U) (hp : (g.first (flat 3) f x).PosDef) :
    (g.induced f).ValidAt x :=
  ⟨hp, hg.second_symm hf hx _⟩

public lemma Regular.vacAtΛ_induced [SurfaceAPI] [SecondAPI] {Λ : ℝ}
    (hg : g.Regular 2 U) (hf : CdAt (flat 3) N 3 f x) (hx : f x ∈ U)
    (hp : (g.first (flat 3) f x).PosDef)
    (hR : N.ricci g.mat (f x) = Λ • g.mat (f x)) :
    (g.induced f).VacAtΛ Λ x := by
  have hh := hg.constraintsΛ hf hx hp hR
  exact ⟨(hg.of_le (by decide)).validAt_induced (hf.of_le (by decide)) hx hp, hh.1, hh.2⟩

public lemma Regular.vacAt_induced [SurfaceAPI]
    (hg : g.Regular 2 U) (hf : CdAt (flat 3) N 3 f x) (hx : f x ∈ U)
    (hp : (g.first (flat 3) f x).PosDef)
    (hR : N.ricci g.mat (f x) = 0) :
    (g.induced f).VacAt x := by
  have hh := hg.constraints hf hx hp hR
  exact ⟨(hg.of_le (by decide)).validAt_induced (hf.of_le (by decide)) hx hp, hh.1, hh.2⟩

end Lor

namespace TendsCAt

variable {ι : Type*} {l : Filter ι} {k : ℕ∞ω}
    {F : ι → V 3 → V 4} {f : V 3 → V 4} {x : V 3}

public lemma induced [SurfaceAPI] {G : ι → Lor (flat 4)} {g : Lor (flat 4)}
    (hg : TendsCAt (k + 1) l (fun i => (G i).mat) g.mat (f x))
    (hf : TendsCAt (k + 1 + 1) l F f x)
    (hc : ContinuousAt g.cone (f x))
    (hci : Tendsto (fun z => (G z.1).cone z.2) (l ×ˢ 𝓝 (f x)) (𝓝 (g.cone (f x))))
    (hx : (g.cone (f x)).Good)
    (hp : (g.first (flat 3) f x).PosDef) :
    TendsCAt k l (fun i => (G i).induced (F i)) (g.induced f) x :=
  ((hg.first hf).of_le le_self_add).prodMk (hg.dataK hf hc hci hx hp)

public lemma induced_ofSlice [SurfaceAPI] {G : ι → V 4 → Mat 4 4} {g : V 4 → Mat 4 4}
    (hg : TendsCAt (k + 1) l G g (f x)) (hf : TendsCAt (k + 1 + 1) l F f x)
    (hs : Sliced (g (f x))) (hg₀ : ∀ᶠ y in 𝓝 (f x), (g y).IsSymm)
    (hgi : ∀ᶠ z in l ×ˢ 𝓝 (f x), (G z.1 z.2).IsSymm)
    (hp : ((Lor.ofSlice g).first (flat 3) f x).PosDef) :
    TendsCAt k l (fun i => (Lor.ofSlice (G i)).induced (F i)) ((Lor.ofSlice g).induced f) x :=
  induced (G := fun i => Lor.ofSlice (G i)) (g := Lor.ofSlice g) hg hf
    (hg.contDiffAt.continuousAt.tendsto.cone_ofSlice hs hg₀)
    (hg.tendsto.cone_ofSlice hs hgi) hs.good hp

end TendsCAt

/-! ### Coordinates fixing a horizontal slice -/

namespace SliceAux

variable {m : ℕ} {A : Mat (m + 1) (m + 1)} {G : Mat (m + 1) (m + 1)}

lemma det_ne (h : A * sliceIncl m = sliceIncl m) (ht : A 0 0 ≠ 0) :
    A.det ≠ 0 := by
  rw [← prependCol_mul_sliceIncl_self A, h, prependCol_det_ne_iff, sliceIncl_range]
  exact ⟨sliceIncl_injective, ht⟩

lemma time (h : A * sliceIncl m = sliceIncl m) (v : V (m + 1)) :
    (A *ᵥ v) 0 = v 0 * A 0 0 := by
  conv_lhs => rw [← prependCol_mul_sliceIncl_self A]
  rw [h, prependCol_mulVec, sliceIncl_mulVec, Pi.add_apply, tx_zero, add_zero]
  rfl

lemma metric (G : Mat (m + 1) (m + 1)) (h : A * sliceIncl m = sliceIncl m) :
    sliceMetric (pull G A) = sliceMetric G := by
  rw [← pull_sliceIncl, ← pull_mul, h, pull_sliceIncl]

lemma sliced (hs : Sliced G) (h : A * sliceIncl m = sliceIncl m) (ht : A 0 0 ≠ 0) :
    Sliced (pull G A) :=
  hs.pull_of_zero (det_ne h ht) fun v hv => by rw [time h, hv, zero_mul]

lemma normal (hs : Sliced G) (h : A * sliceIncl m = sliceIncl m) (ht : 0 < A 0 0) :
    A *ᵥ sliceNormal (pull G A) = sliceNormal G := by
  have he : Cone.ofSlice (pull G A) = (Cone.ofSlice G).pull A :=
    Cone.ofSlice_pull _ fun v => by rw [time h, mul_pos_iff_of_pos_right ht]
  rw [← (sliced hs h ht.ne').normal_sliceIncl, he, hs.good.normal_pull (det_ne h ht.ne'),
    h, hs.normal_sliceIncl]
  rw [h]
  exact hs.sliceIncl_posDef

lemma jac {f : V (m + 1) → V (m + 1)} {t : ℝ} {x : V m}
    (hf : DifferentiableAt ℝ f (tx t x)) (he : f ∘ tx t =ᶠ[𝓝 x] tx t) :
    jacmat f (tx t x) * sliceIncl m = sliceIncl m := by
  have h : DifferentiableAt ℝ (tx t) x := (differentiableAt_const _).tx differentiableAt_id
  rw [← jacmat_tx_eq_sliceIncl t x, ← jacmat_comp hf h, he.jacmat_eq]

end SliceAux

public lemma jacmat_det_ne_of_fix_slice {m : ℕ}
    {f : V (m + 1) → V (m + 1)} {t : ℝ} {x : V m}
    (hf : DifferentiableAt ℝ f (tx t x)) (he : f ∘ tx t =ᶠ[𝓝 x] tx t)
    (ht : jacmat f (tx t x) 0 0 ≠ 0) :
    (jacmat f (tx t x)).det ≠ 0 :=
  SliceAux.det_ne (SliceAux.jac hf he) ht

public lemma Sliced.pullback_of_fix {m : ℕ} {g : V (m + 1) → Mat (m + 1) (m + 1)}
    {f : V (m + 1) → V (m + 1)} {t : ℝ} {x : V m} (hs : Sliced (g (tx t x)))
    (hf : DifferentiableAt ℝ f (tx t x)) (he : f ∘ tx t =ᶠ[𝓝 x] tx t)
    (ht : jacmat f (tx t x) 0 0 ≠ 0) :
    Sliced (Coord.pullback f g (tx t x)) := by
  have h : f (tx t x) = tx t x := he.eq_of_nhds
  rw [Coord.pullback, h]
  exact SliceAux.sliced hs (SliceAux.jac hf he) ht

namespace Coord

variable {g : V 4 → Mat 4 4} {t : ℝ} {x : V 3}

public lemma sliceData_pullback [SecondAPI] {f : V 4 → V 4}
    (hg : IsMetricAt 1 g (tx t x)) (hs : Sliced (g (tx t x)))
    (hf : ContDiffAt ℝ 2 f (tx t x)) (he : f ∘ tx t =ᶠ[𝓝 x] tx t)
    (ht : 0 < jacmat f (tx t x) 0 0) :
    sliceData (pullback f g) t x = sliceData g t x := by
  have h := SliceAux.jac (hf.differentiableAt (by decide)) he
  have hd := SliceAux.det_ne h ht.ne'
  have htx : ContDiffAt ℝ 2 (tx t) x := contDiffAt_const.tx contDiffAt_id
  have hx : f (tx t x) = tx t x := he.eq_of_nhds
  have hg' : IsMetricAt 1 g (f (tx t x)) := by rwa [hx]
  apply Prod.ext
  · change sliceMetric (pullback f g (tx t x)) = sliceMetric _
    rw [pullback, hx, SliceAux.metric _ h]
  · change second (pullback f g) (tx t) x _ = second g (tx t) x _
    rw [← second_postcomp hg' htx hf hd .rfl, second_congr .rfl he, pullback, hx,
      SliceAux.normal hs h ht]

public lemma contDiffAt_sliceData [SecondAPI] {k : ℕ∞ω}
    (hg : IsMetricAt (k + 1) g (tx t x)) (hs : Sliced (g (tx t x))) :
    ContDiffAt ℝ k (sliceData g t) x := by
  have hf : ContDiffAt ℝ (k + 1 + 1) (tx t) x := contDiffAt_const.tx contDiffAt_id
  have h := (hg.contDiffAt.comp x (hf.of_le le_self_add)).of_le (m := k) le_self_add
  exact h.sliceMetric.prodMk (contDiffAt_second hg hf (h.sliceNormal hs))

public lemma validAt_sliceData [SecondAPI]
    (hg : IsMetricAt 1 g (tx t x)) (hs : Sliced (g (tx t x))) :
    (sliceData g t).ValidAt x :=
  ⟨hs.sliceMetric_posDef, second_symm hg (contDiffAt_const.tx contDiffAt_id) _⟩

public lemma sliceData_eq_induced [SecondAPI] [SurfaceAPI]
    (hs : Sliced (g (tx t x))) :
    sliceData g t x = (Lor.ofSlice g).induced (tx t) x := by
  simp only [sliceData, Lor.induced, Lor.dataK, Lor.ofSlice_normal_tx _ _ _ hs,
    Lor.flat_first, Lor.flat_second, slice_pullback]
  rfl

public lemma vacAtΛ_sliceData [SecondAPI] {Λ : ℝ}
    (hg : IsMetricAt 2 g (tx t x)) (hs : Sliced (g (tx t x)))
    (hR : ricci g (tx t x) = Λ • g (tx t x)) :
    (sliceData g t).VacAtΛ Λ x := by
  have he := eq_neg_of_add_eq_zero_left ((hg.einstein_add_smul_eq_zero Λ).mpr hR)
  let d := sliceData g t
  obtain ⟨h1, h2⟩ := slice_gc (h := d.h) (k := d.k) hg hs
    (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)
  refine ⟨validAt_sliceData (hg.of_le (by decide)) hs, h1.trans ?_,
    funext fun i => (h2 i).trans ?_⟩
  · rw [he, neg_bil, smul_bil, hs.sliceNormal_unit, mul_neg_one, neg_neg]
  · rw [he, neg_bil, smul_bil, ← sliceIncl_col, hs.isUnitNormal.perp_col, mul_zero, neg_zero]
    rfl

public lemma vacAt_sliceData [SecondAPI]
    (hg : IsMetricAt 2 g (tx t x)) (hs : Sliced (g (tx t x)))
    (hR : ricci g (tx t x) = 0) :
    (sliceData g t).VacAt x :=
  Data.vacAtΛ_zero.mp (vacAtΛ_sliceData hg hs (by rwa [zero_smul]))

end Coord

public lemma TendsCAt.sliceData {ι : Type*} {l : Filter ι} {k : ℕ∞ω}
    {G : ι → V 4 → Mat 4 4} {g : V 4 → Mat 4 4}
    {T : ι → ℝ} {t : ℝ} {x : V 3}
    (hg : TendsCAt (k + 1) l G g (tx t x)) (ht : Tendsto T l (𝓝 t))
    (hs : Sliced (g (tx t x))) :
    TendsCAt k l (fun i => Coord.sliceData (G i) (T i)) (Coord.sliceData g t) x := by
  have hf : TendsCAt (k + 1 + 1) l (fun i => tx (T i)) (tx t) x :=
    ((tendsCAt_const (x := x) (n := k + 1 + 1) ht).prodMk tendsCAt_id).post
      (contDiffAt_fst.tx contDiffAt_snd)
  have h := ((hf.of_le le_self_add).andThen hg).of_le (m := k) le_self_add
  exact (h.post contDiffAt_id.sliceMetric).prodMk
    (hg.coord_second hf (h.post (contDiffAt_id.sliceNormal hs)) hs.det_ne)

/-! ### Zooming in -/

/-- Cauchy data under dilation of spacetime arguments. -/
@[expose] public noncomputable def Data.zoom (d : Data) (c : ℝ) : Data :=
  fun x => (d.h (c • x), c • d.k (c • x))

namespace Coord

variable {n : ℕ}

lemma pd_comp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : V n → E) (c : ℝ) (x : V n) (i : Fin n) :
    pd i (fun y => g (c • y)) x = c • pd i g (c • x) := by
  rw [pd, fderiv_comp_smul]
  rfl

public lemma christ_comp_smul (g : V n → Mat n n) (c : ℝ) (x : V n) :
    christ (fun y => g (c • y)) x = c • christ g (c • x) := by
  funext i j k
  simp only [christ, pd_comp_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  tensor_ring!

public lemma sliceData_comp_smul [SecondAPI] (g : V 4 → Mat 4 4) (c t : ℝ) :
    sliceData (fun y => g (c • y)) t = (sliceData g (c * t)).zoom c := by
  funext x
  have h (i j) :
      acc (fun y => g (c • y)) (tx t) x i j =
        c • acc g (tx (c * t)) (c • x) i j := by
    rw [acc_tx, acc_tx, christ_comp_smul, tx_smul]
    rfl
  simp only [Data.zoom, Data.h, Data.k, sliceData, tx_smul]
  apply Prod.ext
  · rfl
  · ext i j
    simp only [second, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, tx_smul, h,
      bil_smul_right, mul_neg]

variable (g : V n → Mat n n) (c : ℝ) (x : V n)

public lemma riemannUp_comp_smul :
    riemannUp (fun y => g (c • y)) x = c ^ 2 • riemannUp g (c • x) := by
  have h : christ (fun y => g (c • y)) = fun y => c • christ g (c • y) :=
    funext (christ_comp_smul g c)
  funext i j k l
  simp only [riemannUp, h, pd_fun_const_smul, pd_comp_smul, Pi.smul_apply, smul_eq_mul]
  tensor_ring!

public lemma ricci_comp_smul :
    ricci (fun y => g (c • y)) x = c ^ 2 • ricci g (c • x) := by
  ext i j
  simp only [ricci, Matrix.of_apply, Matrix.smul_apply, riemannUp_comp_smul,
    Pi.smul_apply, Finset.smul_sum]

public lemma scalar_comp_smul :
    scalar (fun y => g (c • y)) x = c ^ 2 * scalar g (c • x) := by
  simp only [scalar, ricci_comp_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  simp only [mul_left_comm (c ^ 2)]

end Coord

namespace Data

variable (d : Data) (c : ℝ) (x : V 3)

public lemma h_zoom : (d.zoom c).h = fun y => d.h (c • y) := rfl
public lemma k_zoom : (d.zoom c).k = fun y => c • d.k (c • y) := rfl

public lemma ham_zoom : (d.zoom c).ham x = c ^ 2 * d.ham (c • x) := by
  unfold ham
  rw [h_zoom, k_zoom]
  simp only [Coord.ham, Coord.scalar_comp_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

public lemma mom_zoom : (d.zoom c).mom x = c ^ 2 • d.mom (c • x) := by
  have h : Coord.nabla (d.zoom c).h (d.zoom c).k x =
      c ^ 2 • Coord.nabla d.h d.k (c • x) := by
    funext i j k
    rw [h_zoom, k_zoom]
    simp only [Coord.nabla, Coord.christ_comp_smul, pd_fun_const_smul,
      Coord.pd_comp_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    tensor_ring!
  funext i
  simp only [mom, Coord.mom, h, Pi.smul_apply, smul_eq_mul]
  rw [h_zoom]
  simp only [← mul_sub, Finset.mul_sum, mul_left_comm (c ^ 2)]

variable {d c x}

public lemma ValidAt.zoom (hd : d.ValidAt (c • x)) : (d.zoom c).ValidAt x :=
  ⟨hd.pos, hd.symm.smul c⟩

public lemma VacAtΛ.zoom {Λ : ℝ} (hd : d.VacAtΛ Λ (c • x)) :
    (d.zoom c).VacAtΛ (c ^ 2 * Λ) x :=
  ⟨hd.toValidAt.zoom, by rw [ham_zoom, hd.ham, mul_left_comm],
    by rw [mom_zoom, hd.mom, smul_zero]⟩

public lemma VacAt.zoom (hd : d.VacAt (c • x)) : (d.zoom c).VacAt x := by
  simpa only [mul_zero, vacAtΛ_zero] using (vacAtΛ_zero.mpr hd).zoom

public lemma contDiffAt_zoom {k : ℕ∞ω} (hd : ContDiffAt ℝ k d (c • x)) :
    ContDiffAt ℝ k (d.zoom c) x := by
  have h := hd.comp x (contDiffAt_id.const_smul c)
  exact h.fst.prodMk (h.snd.const_smul c)

public lemma SmoothVacΛ.zoom {Λ : ℝ} (hd : d.SmoothVacΛ Λ) (c : ℝ) :
    (d.zoom c).SmoothVacΛ (c ^ 2 * Λ) :=
  ⟨contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_zoom hd.cd.contDiffAt, fun _ => (hd.vac _).zoom⟩

public lemma SmoothVac.zoom (hd : d.SmoothVac) (c : ℝ) : (d.zoom c).SmoothVac := by
  simpa only [mul_zero, smoothVacΛ_zero] using (smoothVacΛ_zero.mpr hd).zoom c

end Data

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
