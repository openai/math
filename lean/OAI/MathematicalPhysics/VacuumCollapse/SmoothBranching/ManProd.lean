module

public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-!
# Products

Cd, jac, coordinates for product manifolds.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff

open scoped Matrix

variable {l m n p : ℕ} {L : Mfd l} {M : Mfd m} {N : Mfd n} {P : Mfd p} {k : ℕ∞ω}

/-! ### Testing in target charts, without regularity assumptions -/

section
variable {f : M → N} {s : Set M} {x : M} {b : N}

lemma CdWithinAt.chart (h : CdWithinAt M N k f s x) (hx : f x ∈ (N.chart b).source) :
    CdWithinAt M (flat n) k (N.chart b ∘ f) s x :=
  ⟨((N.chart b).continuousAt hx).comp_continuousWithinAt h.1,
    fun a _ ha _ => h.2 a b ha hx⟩

lemma CdAt.chart (h : CdAt M N k f x) (hx : f x ∈ (N.chart b).source) :
    CdAt M (flat n) k (N.chart b ∘ f) x :=
  CdWithinAt.chart h hx

lemma cdWithinAt_iff_forall_chart :
    CdWithinAt M N k f s x ↔ ContinuousWithinAt f s x ∧
      ∀ b : N, f x ∈ (N.chart b).source → CdWithinAt M (flat n) k (N.chart b ∘ f) s x :=
  ⟨fun h => ⟨h.1, fun _ hx => h.chart hx⟩,
    fun ⟨hc, h⟩ => ⟨hc, fun a b ha hb => (h b hb).2 a (N.chart b (f x)) ha trivial⟩⟩

lemma cdAt_iff_forall_chart :
    CdAt M N k f x ↔ ContinuousAt f x ∧
      ∀ b : N, f x ∈ (N.chart b).source → CdAt M (flat n) k (N.chart b ∘ f) x :=
  cdWithinAt_iff_forall_chart.trans (and_congr (continuousWithinAt_univ ..) Iff.rfl)

end

/-! ### Coordinates -/

lemma vprod_symm_fst (x : V (m + n)) (i : Fin m) :
    ((vprod m n).symm x).1 i = x (Fin.castAdd n i) := rfl

lemma vprod_symm_snd (x : V (m + n)) (i : Fin n) :
    ((vprod m n).symm x).2 i = x (Fin.natAdd m i) := rfl

lemma vprod_castAdd (x : V m × V n) (i : Fin m) :
    vprod m n x (Fin.castAdd n i) = x.1 i := by
  rw [← vprod_symm_fst (vprod m n x), ContinuousLinearEquiv.symm_apply_apply]

lemma vprod_natAdd (x : V m × V n) (i : Fin n) :
    vprod m n x (Fin.natAdd m i) = x.2 i := by
  rw [← vprod_symm_snd (vprod m n x), ContinuousLinearEquiv.symm_apply_apply]

lemma vprod_eq_append (x : V m × V n) : vprod m n x = Fin.append x.1 x.2 := by
  funext i
  cases i using Fin.addCases
  · rw [vprod_castAdd, Fin.append_left]
  · rw [vprod_natAdd, Fin.append_right]

def vstack (A : Mat m l) (B : Mat n l) : Mat (m + n) l :=
  (matCL _ _).symm <|
    (vprod m n).toContinuousLinearMap.comp ((matCL m l A).prod (matCL n l B))

lemma vstack_mulVec (A : Mat m l) (B : Mat n l) (v : V l) :
    vstack A B *ᵥ v = vprod m n (A *ᵥ v, B *ᵥ v) := by
  rw [vstack, matCL_symm_mulVec]; rfl

def fstMat (m n : ℕ) : Mat m (m + n) :=
  (matCL _ _).symm <|
    (ContinuousLinearMap.fst ℝ _ _).comp (vprod m n).symm.toContinuousLinearMap

lemma fstMat_mulVec (v : V (m + n)) :
    fstMat m n *ᵥ v = ((vprod m n).symm v).1 := by
  rw [fstMat, matCL_symm_mulVec]; rfl

def sndMat (m n : ℕ) : Mat n (m + n) :=
  (matCL _ _).symm <|
    (ContinuousLinearMap.snd ℝ _ _).comp (vprod m n).symm.toContinuousLinearMap

lemma sndMat_mulVec (v : V (m + n)) :
    sndMat m n *ᵥ v = ((vprod m n).symm v).2 := by
  rw [sndMat, matCL_symm_mulVec]; rfl

lemma fstMat_mulVec_vprod (v : V m × V n) :
    fstMat m n *ᵥ vprod m n v = v.1 := by
  rw [fstMat_mulVec, ContinuousLinearEquiv.symm_apply_apply]

lemma fstMat_mul_vstack (A : Mat m l) (B : Mat n l) :
    fstMat m n * vstack A B = A := by
  apply Matrix.ext_of_mulVec_single
  intro
  rw [← Matrix.mulVec_mulVec, vstack_mulVec, fstMat_mulVec_vprod]

lemma sndMat_mulVec_vprod (v : V m × V n) :
    sndMat m n *ᵥ vprod m n v = v.2 := by
  rw [sndMat_mulVec, ContinuousLinearEquiv.symm_apply_apply]

lemma sndMat_mul_vstack (A : Mat m l) (B : Mat n l) :
    sndMat m n * vstack A B = B := by
  apply Matrix.ext_of_mulVec_single
  intro
  rw [← Matrix.mulVec_mulVec, vstack_mulVec, sndMat_mulVec_vprod]

lemma vstack_fst_snd (A : Mat (m + n) l) :
    vstack (fstMat m n * A) (sndMat m n * A) = A := by
  apply Matrix.ext_of_mulVec_single
  intro
  rw [vstack_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    fstMat_mulVec, sndMat_mulVec, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]

/-! ### Smoothness -/

section
variable {f : L → M} {g : L → N} {h : L → M × N} {s : Set L} {x : L}

lemma CdWithinAt.prodMk (hf : CdWithinAt L M k f s x) (hg : CdWithinAt L N k g s x) :
    CdWithinAt L (M ×ᵐ N) k (fun x => (f x, g x)) s x :=
  ⟨hf.1.prodMk_nhds hg.1, fun a b ha hb => (vprod m n).contDiff.contDiffAt.comp_contDiffWithinAt _
    ((hf.2 a b.1 ha hb.1.1).prodMk (hg.2 a b.2 ha hb.1.2))⟩

lemma inCharts_prod (a : L) (b : M × N) :
    inCharts L (M ×ᵐ N) h a b =
      vprod m n ∘ (fun x =>
        (inCharts L M (fun y => (h y).1) a b.1 x,
         inCharts L N (fun y => (h y).2) a b.2 x)) := rfl

lemma CdWithinAt.fst (hh : CdWithinAt L (M ×ᵐ N) k h s x) :
    CdWithinAt L M k (fun x => (h x).1) s x := by
  refine ⟨hh.1.fst, fun a b ha hb => ?_⟩
  have H := hh.2 a (b, (h x).2) ha ⟨⟨hb, N.mem _⟩, trivial⟩
  rw [inCharts_prod, ContinuousLinearEquiv.comp_contDiffWithinAt_iff] at H
  exact H.fst

lemma CdWithinAt.snd (hh : CdWithinAt L (M ×ᵐ N) k h s x) :
    CdWithinAt L N k (fun x => (h x).2) s x := by
  refine ⟨hh.1.snd, fun a b ha hb => ?_⟩
  have H := hh.2 a ((h x).1, b) ha ⟨⟨M.mem _, hb⟩, trivial⟩
  rw [inCharts_prod, ContinuousLinearEquiv.comp_contDiffWithinAt_iff] at H
  exact H.snd

lemma CdAt.prodMk (hf : CdAt L M k f x) (hg : CdAt L N k g x) :
    CdAt L (M ×ᵐ N) k (fun x => (f x, g x)) x :=
  CdWithinAt.prodMk hf hg

lemma CdOn.prodMk (hf : CdOn L M k f s) (hg : CdOn L N k g s) :
    CdOn L (M ×ᵐ N) k (fun x => (f x, g x)) s :=
  fun x hx => (hf x hx).prodMk (hg x hx)

lemma Cd.prodMk (hf : Cd L M k f) (hg : Cd L N k g) :
    Cd L (M ×ᵐ N) k (fun x => (f x, g x)) :=
  fun x => (hf x).prodMk (hg x)

lemma CdAt.fst (hh : CdAt L (M ×ᵐ N) k h x) :
    CdAt L M k (fun x => (h x).1) x :=
  CdWithinAt.fst hh

lemma CdOn.fst (hh : CdOn L (M ×ᵐ N) k h s) :
    CdOn L M k (fun x => (h x).1) s :=
  fun x hx => (hh x hx).fst

lemma Cd.fst (hh : Cd L (M ×ᵐ N) k h) :
    Cd L M k (fun x => (h x).1) :=
  fun x => (hh x).fst

lemma CdAt.snd (hh : CdAt L (M ×ᵐ N) k h x) :
    CdAt L N k (fun x => (h x).2) x :=
  CdWithinAt.snd hh

lemma CdOn.snd (hh : CdOn L (M ×ᵐ N) k h s) :
    CdOn L N k (fun x => (h x).2) s :=
  fun x hx => (hh x hx).snd

lemma Cd.snd (hh : Cd L (M ×ᵐ N) k h) :
    Cd L N k (fun x => (h x).2) :=
  fun x => (hh x).snd

lemma cdWithinAt_prod_iff :
    CdWithinAt L (M ×ᵐ N) k h s x ↔
      CdWithinAt L M k (fun x => (h x).1) s x ∧ CdWithinAt L N k (fun x => (h x).2) s x :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

lemma cdAt_prod_iff :
    CdAt L (M ×ᵐ N) k h x ↔
      CdAt L M k (fun x => (h x).1) x ∧ CdAt L N k (fun x => (h x).2) x :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

lemma cdOn_prod_iff :
    CdOn L (M ×ᵐ N) k h s ↔
      CdOn L M k (fun x => (h x).1) s ∧ CdOn L N k (fun x => (h x).2) s :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

lemma cd_prod_iff :
    Cd L (M ×ᵐ N) k h ↔
      Cd L M k (fun x => (h x).1) ∧ Cd L N k (fun x => (h x).2) :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

end

variable {z : M × N}

lemma chart_prod_apply (a z : M × N) :
    (M ×ᵐ N).chart a z = vprod m n (M.chart a.1 z.1, N.chart a.2 z.2) := rfl

lemma chart_prod_symm_apply (a : M × N) (v : V (m + n)) :
    ((M ×ᵐ N).chart a).symm v =
      ((M.chart a.1).symm ((vprod m n).symm v).1, (N.chart a.2).symm ((vprod m n).symm v).2) := rfl

lemma CdWithinAt.comp_fst (z : M × N) {f : M → P} {s : Set M}
    (hf : CdWithinAt M P k f s z.1) :
    CdWithinAt (M ×ᵐ N) P k (f ∘ Prod.fst) (Prod.fst ⁻¹' s) z := by
  refine ⟨hf.1.comp continuous_fst.continuousWithinAt (fun _ h => h),
    fun a b ha hb => ?_⟩
  refine (hf.2 a.1 b ha.1.1 hb).comp_of_eq _ (f := fun v => ((vprod m n).symm v).1)
    (vprod m n).symm.contDiff.fst.contDiffWithinAt (fun _ h => h) ?_
  rw [chart_prod_apply, ContinuousLinearEquiv.symm_apply_apply]

lemma CdAt.comp_fst (z : M × N) {f : M → P} (hf : CdAt M P k f z.1) :
    CdAt (M ×ᵐ N) P k (f ∘ Prod.fst) z :=
  CdWithinAt.comp_fst (s := univ) z hf

lemma CdWithinAt.comp_snd (z : M × N) {f : N → P} {s : Set N}
    (hf : CdWithinAt N P k f s z.2) :
    CdWithinAt (M ×ᵐ N) P k (f ∘ Prod.snd) (Prod.snd ⁻¹' s) z := by
  refine ⟨hf.1.comp continuous_snd.continuousWithinAt (fun _ h => h),
    fun a b ha hb => ?_⟩
  refine (hf.2 a.2 b ha.1.2 hb).comp_of_eq _ (f := fun v => ((vprod m n).symm v).2)
    (vprod m n).symm.contDiff.snd.contDiffWithinAt (fun _ h => h) ?_
  rw [chart_prod_apply, ContinuousLinearEquiv.symm_apply_apply]

lemma CdAt.comp_snd (z : M × N) {f : N → P} (hf : CdAt N P k f z.2) :
    CdAt (M ×ᵐ N) P k (f ∘ Prod.snd) z :=
  CdWithinAt.comp_snd (s := univ) z hf

lemma cdAt_fst (h : CdAt M M k id z.1) : CdAt (M ×ᵐ N) M k Prod.fst z :=
  h.comp_fst z

lemma cd_fst (h : Reg M k) : Cd (M ×ᵐ N) M k Prod.fst :=
  fun _ => cdAt_fst (h _)

lemma cdAt_snd (h : CdAt N N k id z.2) : CdAt (M ×ᵐ N) N k Prod.snd z :=
  h.comp_snd z

lemma cd_snd (h : Reg N k) : Cd (M ×ᵐ N) N k Prod.snd :=
  fun _ => cdAt_snd (h _)

lemma Reg.prod (hm : Reg M k) (hn : Reg N k) : Reg (M ×ᵐ N) k :=
  (cd_fst hm).prodMk (cd_snd hn)

lemma CdAt.prodMap {f : M → L} {g : N → P} (z : M × N)
    (hf : CdAt M L k f z.1) (hg : CdAt N P k g z.2) :
    CdAt (M ×ᵐ N) (L ×ᵐ P) k (Prod.map f g) z :=
  (hf.comp_fst z).prodMk (hg.comp_snd z)

lemma cd_vprod : Cd (flat m ×ᵐ flat n) (flat (m + n)) k (vprod m n) :=
  (cd_iff_contDiff (flat m ×ᵐ flat n) (flat (m + n))).mpr (vprod m n).contDiff

lemma cd_vprod_symm : Cd (flat (m + n)) (flat m ×ᵐ flat n) k (vprod m n).symm :=
  (cd_iff_contDiff (flat (m + n)) (flat m ×ᵐ flat n)).mpr (vprod m n).symm.contDiff

lemma IsChart.prod {e : OpenPartialHomeomorph M (V m)} {d : OpenPartialHomeomorph N (V n)}
    (he : IsChart M k e) (hd : IsChart N k d) :
    IsChart (M ×ᵐ N) k (prodChart M N e d) := by
  constructor
  · intro z hz
    exact (cd_vprod.cdAt.comp z
      ((he.cdAt hz.1.1).prodMap z (hd.cdAt hz.1.2))).cdWithinAt
  · intro v hv
    have h := CdAt.prodMap (M := flat m) (N := flat n) ((vprod m n).symm v)
      (he.symm_cdAt hv.2.1) (hd.symm_cdAt hv.2.2)
    exact (h.comp v cd_vprod_symm.cdAt).cdWithinAt

/-! ### Jacobians -/

lemma hasJacAt_fst : HasJacAt (M ×ᵐ N) M Prod.fst (fstMat m n) z := by
  let p := (ContinuousLinearMap.fst ℝ _ _).comp (vprod m n).symm.toContinuousLinearMap
  refine ⟨continuous_fst.continuousWithinAt, ?_⟩
  have hp : p ((M ×ᵐ N).chart z z) = M.chart z.1 z.1 := by
    change ((vprod m n).symm ((M ×ᵐ N).chart z z)).1 = _
    rw [chart_prod_apply, ContinuousLinearEquiv.symm_apply_apply]
  have h := (hasJacAt_id (x := z.1)).2
  rw [preimage_univ, hasFDerivWithinAt_univ, matCL_one, ← hp] at h
  have hh := h.comp _ p.hasFDerivAt
  rw [ContinuousLinearMap.id_comp] at hh
  rw [fstMat, ContinuousLinearEquiv.apply_symm_apply]
  exact hh.hasFDerivWithinAt

lemma jac_fst : jac (M ×ᵐ N) M Prod.fst z = fstMat m n := hasJacAt_fst.jac

lemma hasJacAt_snd : HasJacAt (M ×ᵐ N) N Prod.snd (sndMat m n) z := by
  let p := (ContinuousLinearMap.snd ℝ _ _).comp (vprod m n).symm.toContinuousLinearMap
  refine ⟨continuous_snd.continuousWithinAt, ?_⟩
  have hp : p ((M ×ᵐ N).chart z z) = N.chart z.2 z.2 := by
    change ((vprod m n).symm ((M ×ᵐ N).chart z z)).2 = _
    rw [chart_prod_apply, ContinuousLinearEquiv.symm_apply_apply]
  have h := (hasJacAt_id (x := z.2)).2
  rw [preimage_univ, hasFDerivWithinAt_univ, matCL_one, ← hp] at h
  have hh := h.comp _ p.hasFDerivAt
  rw [ContinuousLinearMap.id_comp] at hh
  rw [sndMat, ContinuousLinearEquiv.apply_symm_apply]
  exact hh.hasFDerivWithinAt

lemma jac_snd : jac (M ×ᵐ N) N Prod.snd z = sndMat m n := hasJacAt_snd.jac

section
variable {f : L → M} {g : L → N} {A : Mat m l} {B : Mat n l} {s : Set L} {x : L}

lemma HasJacWithinAt.prodMk (hf : HasJacWithinAt L M f A s x) (hg : HasJacWithinAt L N g B s x) :
    HasJacWithinAt L (M ×ᵐ N) (fun x => (f x, g x)) (vstack A B) s x := by
  refine ⟨hf.1.prodMk hg.1, ?_⟩
  rw [inCharts_prod, vstack, ContinuousLinearEquiv.apply_symm_apply]
  exact (vprod m n).hasFDerivAt.comp_hasFDerivWithinAt _ (hf.2.prodMk hg.2)

lemma HasJacAt.prodMk (hf : HasJacAt L M f A x) (hg : HasJacAt L N g B x) :
    HasJacAt L (M ×ᵐ N) (fun x => (f x, g x)) (vstack A B) x :=
  HasJacWithinAt.prodMk hf hg

lemma jac_prodMk (hf : CdAt L M 1 f x) (hg : CdAt L N 1 g x) :
    jac L (M ×ᵐ N) (fun x => (f x, g x)) x = vstack (jac L M f x) (jac L N g x) :=
  ((hf.hasJacAt le_rfl).prodMk (hg.hasJacAt le_rfl)).jac

variable {h : L → M × N} {H : Mat (m + n) l}

lemma HasJacWithinAt.fst (hh : HasJacWithinAt L (M ×ᵐ N) h H s x) :
    HasJacWithinAt L M (fun x => (h x).1) (fstMat m n * H) s x :=
  hasJacAt_fst.comp_hasJacWithinAt x hh

lemma HasJacAt.fst (hh : HasJacAt L (M ×ᵐ N) h H x) :
    HasJacAt L M (fun x => (h x).1) (fstMat m n * H) x :=
  hasJacAt_fst.comp x hh

lemma HasJacWithinAt.snd (hh : HasJacWithinAt L (M ×ᵐ N) h H s x) :
    HasJacWithinAt L N (fun x => (h x).2) (sndMat m n * H) s x :=
  hasJacAt_snd.comp_hasJacWithinAt x hh

lemma HasJacAt.snd (hh : HasJacAt L (M ×ᵐ N) h H x) :
    HasJacAt L N (fun x => (h x).2) (sndMat m n * H) x :=
  hasJacAt_snd.comp x hh

end

variable {h : M × N → P} {H : Mat p (m + n)} {x : M} {y : N}

lemma HasJacAt.partial_left (hh : HasJacAt (M ×ᵐ N) P h H (x, y)) :
    HasJacAt M P (fun x => h (x, y)) (H * vstack 1 0) x :=
  hh.comp x (hasJacAt_id.prodMk hasJacAt_const)

lemma jac_partial_left (hh : CdAt (M ×ᵐ N) P 1 h (x, y)) (v : V m) :
    jac M P (fun x => h (x, y)) x *ᵥ v = jac (M ×ᵐ N) P h (x, y) *ᵥ vprod m n (v, 0) := by
  rw [(hh.hasJacAt le_rfl).partial_left.jac, ← Matrix.mulVec_mulVec, vstack_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec]

lemma HasJacAt.partial_right (hh : HasJacAt (M ×ᵐ N) P h H (x, y)) :
    HasJacAt N P (fun y => h (x, y)) (H * vstack 0 1) y :=
  hh.comp y (hasJacAt_const.prodMk hasJacAt_id)

lemma jac_partial_right (hh : CdAt (M ×ᵐ N) P 1 h (x, y)) (v : V n) :
    jac N P (fun y => h (x, y)) y *ᵥ v = jac (M ×ᵐ N) P h (x, y) *ᵥ vprod m n (0, v) := by
  rw [(hh.hasJacAt le_rfl).partial_right.jac, ← Matrix.mulVec_mulVec, vstack_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec]

lemma jac_mulVec_vprod (hh : CdAt (M ×ᵐ N) P 1 h (x, y)) (v : V m × V n) :
    jac (M ×ᵐ N) P h (x, y) *ᵥ vprod m n v =
      jac M P (fun x => h (x, y)) x *ᵥ v.1 + jac N P (fun y => h (x, y)) y *ᵥ v.2 := by
  rw [jac_partial_left hh, jac_partial_right hh, ← Matrix.mulVec_add, ← map_add,
    Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]

lemma UniqueJacWithinAt.prod {s : Set M} {t : Set N} (hs : UniqueJacWithinAt M s x)
    (ht : UniqueJacWithinAt N t y) :
    UniqueJacWithinAt (M ×ᵐ N) (s ×ˢ t) (x, y) :=
  (uniqueDiff_preimage_symm_iff (vprod m n)
    (((M.chart x).symm ⁻¹' s) ×ˢ ((N.chart y).symm ⁻¹' t)) _).mpr
    (UniqueDiffWithinAt.prod hs ht)

lemma UniqueJacOn.prod {s : Set M} {t : Set N} (hs : UniqueJacOn M s) (ht : UniqueJacOn N t) :
    UniqueJacOn (M ×ᵐ N) (s ×ˢ t) :=
  fun _ hz => (hs _ hz.1).prod (ht _ hz.2)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
