module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateProofs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial sweep

Extension off a small disk, for symmetrizable systems on the punctured disk with
identity symbol at the radial covector. Sweep in auxiliary time: if `Pu=A∂u+F`,
solve `∂ₜu + Pu = 0` with initial data `Pu = 0` on `|x| ≤ r`, locally around the
boundary. Then `Pu = 0` propagates to `|x| < r+t`. Indeed, not only does `∂ₜu`
solve a linear homogeneous system, but so does any cutoff of it to such a region:
multiplication by a function of `r+t−|x|` commutes exactly. Thus this is simply an
application of germ uniqueness at each boundary point. The original data persist on
the disk. The code rescales `t` by a small constant `s` to get the auxiliary time
solution by stability as `s → 0`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Tip

set_option autoImplicit false

noncomputable section
open Set Filter
open scoped ContDiff Topology

open SmoothBranching SmoothBranching.Extensions
open SmoothBranching.PDE

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (S : VarSymSystem (V 3) E)

@[expose] public def radialOp (S : VarSymSystem (V 3) E) (u : V 3 → E) (x : V 3) :=
  (∑ i, S.A i (x, u x) (pd i u x)) + S.F (x, u x)

section
open ContinuousLinearMap
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Local auxiliary-time flow -/

private def slow : VarSymSystem (ℝ × V 3) E where
  dom := {z | (z.1.2, z.2) ∈ S.dom}
  A i z := (-z.1.1) • S.A i (z.1.2, z.2)
  F z := (-z.1.1) • S.F (z.1.2, z.2)
  B z := S.B (z.1.2, z.2)
  open_dom := S.open_dom.preimage (continuous_fst.snd.prodMk continuous_snd)
  smooth_A i := contDiff_fst.fst.neg.contDiffOn.smul
    ((S.smooth_A i).comp (contDiff_fst.snd.prodMk contDiff_snd).contDiffOn (fun _ h => h))
  smooth_F := contDiff_fst.fst.neg.contDiffOn.smul
    (S.smooth_F.comp (contDiff_fst.snd.prodMk contDiff_snd).contDiffOn (fun _ h => h))
  smooth_B := S.smooth_B.comp (contDiff_fst.snd.prodMk contDiff_snd).contDiffOn (fun _ h => h)
  energy _ := S.energy _
  sym i z h a b := by
    rw [smul_apply, smul_apply, map_smul, smul_apply, S.sym _ _ h, map_smul]

private def Z (w : V 4 → E) (z : V 4) := (sp z, w z)

private def L (s : ℝ) (i : Fin 4) (p : V 3 × E) :=
  Fin.cons (α := fun _ => E →L[ℝ] E) (1 : E →L[ℝ] E) (fun j => s • S.A j p) i

private def G (s : ℝ) (p : V 3 × E) := (-s) • S.F p

private structure Flow (s : ℝ) (w : V 4 → E) (z : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ w z
  dom : Z w z ∈ S.dom
  pde : (∑ i, L S s i (Z w z) (pd i w z)) = G S s (Z w z)

private theorem flow_exists [FiniteDimensional ℝ E] [VarSymAPI]
    {K : Set (V 3)} (ck : IsCompact K) (u : V 3 → E)
    (cd : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y)
    (dom : ∀ x ∈ K, (x, u x) ∈ S.dom) :
    ∃ s : ℝ, 0 < s ∧ ∃ w, ∀ x ∈ K,
      (∀ᶠ z in 𝓝 (tx 0 x), Flow S s w z) ∧
      (fun y => w (tx 0 y)) =ᶠ[𝓝 x] u := by
  let s (n : ℕ) : ℝ := 1/(n+1)
  have cs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ck' : IsCompact (tx 0 '' K) := ck.image (continuous_const.tx continuous_id)
  have spcd : ContDiff ℝ ∞ (sp : V 4 → V 3) := contDiff_sp
  have inp : (slow S).LocalInputs True 6 atTop (tx 0 '' K) 0
      (fun z => (0, sp z)) (u ∘ sp) (fun n z => (s n, sp z)) (fun _ => u) (fun _ _ => 0) := by
    constructor
    · exact ck'
    · rintro _ ⟨x, hx, rfl⟩; dsimp; rw [sp_tx]; exact dom x hx
    · rintro _ ⟨x, hx, rfl⟩
      refine (ContDiffAt.comp _ ?_ spcd.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [sp_tx]; exact (cd x hx).self_of_nhds
    · exact fun _ _ => StrongAt.prodMk
        ⟨Eventually.of_forall fun _ => tendsCAt_const cs,
          fun _ => Eventually.of_forall fun _ => contDiffAt_const⟩
        (.fixed (Eventually.of_forall fun _ => spcd.contDiffAt))
    · rintro x ⟨y, hy, e⟩
      obtain rfl : y = x := by simpa only [sp_tx] using congrArg sp e
      rw [show slice (u ∘ sp) 0 = u from funext fun z => congrArg u (sp_tx ..)]
      exact StrongAt.fixed (cd y hy)
    · rintro _ ⟨x, hx, rfl⟩
      refine (StrongAt.fixed (Eventually.of_forall fun _ => contDiffAt_const)).congr_limit ?_
      have t : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by
        simpa only [sp_tx] using continuous_sp.tendsto (tx 0 x)
      filter_upwards [t.eventually (cd x hx)] with z cz
      unfold VarSymSystem.resid
      rw [pd_comp (cz.differentiableAt (by simp)) (spcd.contDiffAt.differentiableAt (by simp)),
        pd_sp, sp_single_zero]
      simp [slow]
  obtain ⟨v, hv⟩ := (slow S).local_solve le_rfl ⟨_, tendsto_id⟩ inp
  have ev : ∀ᶠ n : ℕ in atTop, ∀ᶠ z in 𝓝ˢ (tx 0 '' K), Flow S (s n) (v n) z := by
    apply Eventually.curry (p := fun p => Flow S (s p.1) (v p.1) p.2)
    apply ck'.mem_prod_nhdsSet_of_forall
    intro z hz
    filter_upwards [(hv.conv z hz).smooth trivial, hv.solves z hz] with q cq hq
    refine ⟨cq, hq.1, ?_⟩
    have e := sub_eq_zero.mp hq.2
    rw [Fin.sum_univ_succ]
    simpa [slow, L, G, Z, neg_smul, Finset.sum_neg_distrib] using e
  have ed : ∀ᶠ n in atTop, ∀ᶠ x in 𝓝ˢ K, v n (tx 0 x) = u x := by
    apply Eventually.curry (p := fun p => v p.1 (tx 0 p.2) = u p.2)
    apply ck.mem_prod_nhdsSet_of_forall
    exact fun x hx => hv.data x ⟨x, hx, rfl⟩
  obtain ⟨n, hn, hd⟩ := (ev.and ed).exists
  exact ⟨s n, by dsimp [s]; positivity, v n, fun x hx =>
    ⟨nhds_le_nhdsSet (mem_image_of_mem _ hx) hn, nhds_le_nhdsSet hx hd⟩⟩

/-! ## Linearizing along time -/

variable {S} {s : ℝ} {w : V 4 → E} {z : V 4}

private lemma dsp : DifferentiableAt ℝ sp z :=
  contDiff_sp.contDiffAt.differentiableAt one_ne_zero

private lemma Flow.cdZ (h : Flow S s w z) : ContDiffAt ℝ ∞ (Z w) z :=
  contDiff_sp.contDiffAt.prodMk h.cd

private lemma Flow.cdL (h : Flow S s w z) (i : Fin 4) :
    ContDiffAt ℝ ∞ (L S s i) (Z w z) := by
  cases i using Fin.cases with
  | zero =>
    rw [show L S s 0 = fun _ => 1 from funext fun _ => Fin.cons_zero ..]
    exact contDiffAt_const
  | succ i =>
    have eq : L S s i.succ = fun p => s • S.A i p :=
      funext fun _ => Fin.cons_succ ..
    rw [eq]
    exact (contDiffAt_const (c := s)).smul ((S.smooth_A i).contDiffAt (S.open_dom.mem_nhds h.dom))

private lemma Flow.cdG (h : Flow S s w z) : ContDiffAt ℝ ∞ (G S s) (Z w z) :=
  contDiffAt_const.smul (S.smooth_F.contDiffAt (S.open_dom.mem_nhds h.dom))

private def source (S : VarSymSystem (V 3) E) (s : ℝ) (w : V 4 → E) (p : V 4 × E) :=
  fderiv ℝ (G S s) (Z w p.1) (0, p.2) -
    ∑ i, fderiv ℝ (L S s i) (Z w p.1) (0, p.2) (pd i w p.1)

private lemma linearize (e : ∀ᶠ y in 𝓝 z, Flow S s w y) :
    ∑ i, L S s i (Z w z) (pd i (pd 0 w) z) = source S s w (z, pd 0 w z) := by
  have h := e.self_of_nhds
  have dw := h.cd.differentiableAt (by simp)
  have dz := h.cdZ.differentiableAt (by simp)
  have dz0 : pd 0 (Z w) z = (0, pd 0 w z) := by
    unfold Z
    rw [pd_prodMk dsp dw, pd_sp, sp_single_zero]
  let A i y := L S s i (Z w y)
  have dL i := (h.cdL i).differentiableAt (by simp)
  have dA i : DifferentiableAt ℝ (A i) z := (dL i).comp _ dz
  have dj i : DifferentiableAt ℝ (pd i w) z :=
    (h.cd.pd (m := ∞) i (by simp)).differentiableAt (by simp)
  have de : (fun y => ∑ i, A i y (pd i w y)) =ᶠ[𝓝 z] G S s ∘ Z w :=
    e.mono fun _ g => g.pde
  have p := de.pd_eq (i := 0)
  rw [pd_fun_sum (fun i _ => (dA i).clm_apply (dj i)), pd_comp
    (h.cdG.differentiableAt (by simp)) dz, dz0] at p
  rw [source, eq_sub_iff_add_eq, add_comm, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) p
  rw [pd_clm_apply (dA i) (dj i), pd_comm (h.cd.of_le (WithTop.coe_le_coe.mpr le_top))]
  unfold A
  rw [pd_fun_comp (dL i) dz, dz0]

private lemma cutoff_zero [FiniteDimensional ℝ E] (e : ∀ᶠ y in 𝓝 z, Flow S s w y)
    (c : V 4 → ℝ) (dc : ContDiffAt ℝ 1 c z)
    (comm : ∀ᶠ y in 𝓝 z, ∑ i, pd i c y • L S s i (Z w y) = 0)
    (ini : ∀ᶠ y in 𝓝 z, y 0 = z 0 → c y • pd 0 w y = 0) :
    ∀ᶠ y in 𝓝 z, c y • pd 0 w y = 0 := by
  have h := e.self_of_nhds
  let p := (z, (c • pd 0 w) z)
  have lift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V 4 → F}
      (h : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ 1 (f ∘ Prod.fst) p :=
    (ContDiffAt.comp p (g := f) h contDiffAt_fst).of_le (WithTop.coe_le_coe.mpr le_top)
  refine sym_unique_germ_of_energy
    (A := fun i p => L S s i (Z w p.1)) (B := fun p => S.B (Z w p.1))
    (F := source S s w) (τ := fun y => y 0)
    ((contDiff_apply ..).contDiffAt)
    (dc.smul (h.cd.pd (m := 1) 0 (WithTop.coe_le_coe.mpr le_top)))
    (contDiffAt_const (c := 0)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ini
  · intro i
    exact lift ((h.cdL i).comp _ h.cdZ)
  · unfold source
    refine ContDiffAt.sub ?_ (.sum fun i _ => ?_)
    · exact (lift ((h.cdG.fderiv_right (by simp)).comp _ h.cdZ)).clm_apply
        ((contDiffAt_const (c := 0)).prodMk contDiffAt_snd)
    · exact ((lift (((h.cdL i).fderiv_right (by simp)).comp _ h.cdZ)).clm_apply
        ((contDiffAt_const (c := 0)).prodMk contDiffAt_snd)).clm_apply
        (lift (h.cd.pd i (by simp)))
  · exact lift ((S.smooth_B.contDiffAt (S.open_dom.mem_nhds h.dom)).comp _ h.cdZ)
  · filter_upwards [e] with y g
    refine ⟨S.energy _ g.dom, ?_⟩
    intro i a b
    cases i using Fin.cases with
    | zero => simp [L]
    | succ i => rw [L, Fin.cons_succ, smul_apply, smul_apply, map_smul,
        smul_apply, S.sym _ _ g.dom, map_smul]
  · intro a ha
    simpa [pd_proj, Pi.single_apply, L] using (S.energy _ h.dom).2 a ha
  · filter_upwards [eventually_eventually_nhds.mpr e, comm, dc.eventually (by simp)]
      with y ey cy dy
    have dp := (ey.self_of_nhds.cd.pd (m := ∞) 0 (by simp)).differentiableAt (by simp)
    change ∑ i, L S s i (Z w y) (pd i (c • pd 0 w) y) = source S s w (y, c y • pd 0 w y)
    simp only [pd_smul (dy.differentiableAt one_ne_zero) dp, map_add, map_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, linearize ey]
    simp_rw [← smul_apply]
    rw [← sum_apply, cy, zero_apply, zero_add]
    have key : ((0 : V 3), c y • pd 0 w y) = c y • (0, pd 0 w y) := Prod.ext (smul_zero _).symm rfl
    simp only [source, key, map_smul, smul_apply, smul_sub, Finset.smul_sum]
  · refine Eventually.of_forall fun y => ?_
    simp [pd_const, source, show ((0 : V 3), (0 : E)) = 0 from rfl]

/-! ## The commuting cutoff and stationarity -/

private lemma radialOp_congr {f g : V 3 → E} {x : V 3} (e : f =ᶠ[𝓝 x] g) :
    radialOp S f x = radialOp S g x := by
  simp only [radialOp, e.pd_eq, e.self_of_nhds]

private lemma Flow.rate {x : V 3} {t : ℝ} (h : Flow S s w (tx t x)) :
    pd 0 w (tx t x) = (-s) • radialOp S (fun y => w (tx t y)) x := by
  have e := h.pde
  rw [Fin.sum_univ_succ] at e
  rw [radialOp, add_comm, smul_add]
  conv_rhs => rhs; rw [neg_smul]
  simp only [pd_tx_right (h.cd.differentiableAt (by simp))]
  rw [← sub_eq_add_neg, eq_sub_iff_add_eq, Finset.smul_sum]
  simpa only [L, G, Z, sp_tx, Fin.cons_zero, Fin.cons_succ,
    show ∀ x : E, (1 : E →L[ℝ] E) x = x from fun _ => rfl, smul_apply] using e

private lemma stops [FiniteDimensional ℝ E] {x : V 3} {r : ℝ}
    (e : ∀ᶠ z in 𝓝 (tx 0 x), Flow S s w z)
    (hA : ∀ x a, x ≠ 0 → (x, a) ∈ S.dom → ∑ i, dir x i • S.A i (x, a) = 1)
    (ne : x ≠ 0)
    (hb : ∀ᶠ y in 𝓝 x, rad y < r → radialOp S (fun y => w (tx 0 y)) y = 0) :
    ∀ᶠ z in 𝓝 (tx 0 x), rad (sp z) < r + s * z 0 → pd 0 w z = 0 := by
  have tsp : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by
    simpa only [sp_tx] using continuous_sp.tendsto (tx 0 x)
  let p (z : V 4) := r + s * z 0
  have cp : ContDiff ℝ 1 p := contDiff_const.add (contDiff_const.mul (contDiff_apply ..))
  let f z := p z - rad (sp z)
  have cf z (n : sp z ≠ 0) : ContDiffAt ℝ 1 f z :=
    cp.contDiffAt.sub ((contDiffAt_rad n).comp _ contDiff_sp.contDiffAt)
  have glue : ContDiff ℝ 1 expNegInvGlue := expNegInvGlue.contDiff (n := 1)
  let c := expNegInvGlue ∘ f
  suffices h : ∀ᶠ z in 𝓝 (tx 0 x), c z • pd 0 w z = 0 from
    h.mono fun _ h l => (smul_eq_zero.mp h).resolve_left
      (expNegInvGlue.pos_of_pos (sub_pos.mpr l)).ne'
  refine cutoff_zero e c (glue.contDiffAt.comp _ (cf _ (by rwa [sp_tx]))) ?_ ?_
  · filter_upwards [e, tsp.eventually (eventually_ne_nhds ne)] with z hz n
    let d := fderiv ℝ expNegInvGlue (f z)
    have eq i : pd i c z = d 1 * pd i f z := by
      rw [pd_comp (glue.differentiable one_ne_zero _) ((cf z n).differentiableAt one_ne_zero)]
      simpa only [smul_eq_mul, mul_one] using
        (map_smul d (pd i f z) 1).trans (mul_comm _ _)
    simp only [eq, mul_smul, ← Finset.smul_sum]
    refine smul_eq_zero.mpr (Or.inr ?_)
    have dr := differentiableAt_rad n
    have df i : pd i f z = s * (Pi.single i 1 : V 4) 0 -
        dir (sp z) ⬝ᵥ sp (Pi.single i (1 : ℝ)) := by
      rw [show f = p - rad ∘ sp from rfl, pd_sub (cp.differentiable one_ne_zero _) (dr.comp _ dsp),
        pd_comp dr dsp, pd_sp, fderiv_rad n]
      unfold p
      rw [pd_const_add, pd_const_mul, pd_proj, Pi.single_apply]
    rw [Fin.sum_univ_succ]
    have d0 : pd 0 f z = s := by rw [df, sp_single_zero]; simp
    have dj i : pd i.succ f z = -dir (sp z) i := by rw [df, sp_single_succ]; simp
    simp only [d0, dj, L, Fin.cons_zero, Fin.cons_succ, neg_smul]
    simp_rw [smul_comm (dir (sp z) _) s]
    have a := hA _ _ n hz.dom
    change (∑ i, dir (sp z) i • S.A i (Z w z)) = 1 at a
    rw [Finset.sum_neg_distrib, ← Finset.smul_sum, a, add_neg_cancel]
  · filter_upwards [e, tsp.eventually hb] with z hz b ht
    rw [tx_zero] at ht
    by_cases l : rad (sp z) < r
    · have k : tx 0 (sp z) = z := by rw [← ht, tx_sp]
      rw [← k] at hz ⊢
      rw [hz.rate, b l, smul_zero, smul_zero]
    · have hc : c z = 0 := expNegInvGlue.zero_of_nonpos (by simpa [f, p, ht] using le_of_not_gt l)
      rw [hc, zero_smul]

/-! ## Returning to spatial slices -/

end

/-- Extend a solution from a punctured disk to a slightly larger punctured
disk. The data remain unchanged on the disk including the center. -/
public theorem sweep [VarSymAPI] [FiniteDimensional ℝ E]
    (hA : ∀ x a, x ≠ 0 → (x, a) ∈ S.dom → ∑ i, dir x i • S.A i (x, a) = 1)
    {r : ℝ} (hr : 0 < r) {u : V 3 → E}
    (hu : ∀ x, rad x ≤ r → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y)
    (h : ∀ x, x ≠ 0 → rad x ≤ r → (x, u x) ∈ S.dom ∧ radialOp S u x = 0) :
    ∃ v, EqOn v u {x | rad x ≤ r} ∧
      ∀ x, rad x ≤ r → ∀ᶠ y in 𝓝 x,
        ContDiffAt ℝ ∞ v y ∧ (y ≠ 0 → (y, v y) ∈ S.dom ∧ radialOp S v y = 0) := by
  let K := {x : V 3 | r/2 ≤ rad x} ∩ {x | rad x ≤ r}
  have ck : IsCompact K :=
    (isCompact_rad_le r).inter_left (isClosed_le continuous_const continuous_rad)
  obtain ⟨s, hs, w, hw⟩ := flow_exists S ck u (fun x hx => hu x hx.2)
    (fun x hx => (h x (rad_pos_iff.mp ((half_pos hr).trans_le hx.1)) hx.2).1)
  let W t y := w (tx t y)
  let P t x := Flow S s w (tx t x) ∧ (W 0 =ᶠ[𝓝 x] u) ∧
    (rad x < r + s * t → pd 0 w (tx t x) = 0)
  have P0 x (hx : r/2 ≤ rad x) (hx' : rad x ≤ r) : ∀ᶠ p in 𝓝 ((0 : ℝ), x), P p.1 p.2 := by
    have ne := rad_pos_iff.mp ((half_pos hr).trans_le hx)
    obtain ⟨e, b⟩ := hw x ⟨hx, hx'⟩
    have stop := stops (r := r) e hA ne (by
      filter_upwards [b.eventuallyEq_nhds, eventually_ne_nhds ne] with y by' ny ly
      exact (radialOp_congr by').trans (h y ny ly.le).2)
    have T := (continuous_fst.tx continuous_snd).tendsto ((0 : ℝ), x)
    filter_upwards [T.eventually e, continuous_snd.continuousAt.eventually b.eventuallyEq_nhds,
      T.eventually stop] with p g q k
    exact ⟨g, q, fun l => k (by rwa [sp_tx, tx_zero])⟩
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ x in 𝓝ˢ K, P t x := by
    apply Eventually.curry (p := fun p => P p.1 p.2)
    apply ck.mem_prod_nhdsSet_of_forall
    intro x hx
    rw [← nhds_prod_eq]
    exact P0 x hx.1 hx.2
  obtain ⟨a, b, hab, pa⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  obtain ⟨t, ht, ht'⟩ := exists_between hab.2
  have pw y (hy : y ∈ Icc 0 t) : ∀ᶠ x in 𝓝ˢ K, P y x :=
    pa ⟨hab.1.trans_le hy.1, hy.2.trans_lt ht'⟩
  let v x := if r/2 < rad x then W t x else u x
  have outer x (hx : r/2 < rad x) : v =ᶠ[𝓝 x] W t :=
    (continuous_rad.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ h => ite_eq_left h
  have same x (hx : rad x ≤ r) : v x = u x := by
    by_cases l : r/2 < rad x
    swap; · exact ite_eq_right l
    rw [(outer x l).self_of_nhds]
    have p y hy := (pw y hy).self_of_nhdsSet x ⟨l.le, hx⟩
    have d y (hy : y ∈ Icc 0 t) : HasDerivAt (fun y => W y x) 0 y := by
      obtain ⟨g, eq, stop⟩ := p y hy
      have z : pd 0 w (tx y x) = 0 := by
        rcases hy.1.eq_or_lt with rfl | ly
        swap; · exact stop (hx.trans_lt (lt_add_of_pos_right _ (mul_pos hs ly)))
        have ne := rad_pos_iff.mp ((half_pos hr).trans l)
        rw [g.rate]
        change (-s) • radialOp S (W 0) x = _
        rw [radialOp_congr eq, (h x ne hx).2, smul_zero]
      rw [← z]
      exact hasDerivAt_tx_left (g.cd.differentiableAt (by simp))
    refine Eq.trans ?_ (p t ⟨ht.le, le_rfl⟩).2.1.self_of_nhds
    exact constant_of_has_deriv_right_zero
      (fun y hy => (d y hy).continuousAt.continuousWithinAt)
      (fun y hy => (d y ⟨hy.1, hy.2.le⟩).hasDerivWithinAt) t ⟨ht.le, le_rfl⟩
  refine ⟨v, fun x hx => same x hx, ?_⟩
  intro x hx
  rcases hx.lt_or_eq with l | l
  · have en := continuous_rad.continuousAt.eventually (gt_mem_nhds l)
    have inner : v =ᶠ[𝓝 x] u := en.mono fun y hy => same y (le_of_lt hy)
    filter_upwards [hu x hx, en, inner.eventuallyEq_nhds] with y c ly e
    refine ⟨c.congr_of_eventuallyEq e, fun n => ?_⟩
    rw [radialOp_congr e, e.self_of_nhds]
    exact h y n (le_of_lt ly)
  · have mx := (half_lt_self hr).trans_eq l.symm
    have lx := l.trans_lt (lt_add_of_pos_right _ (mul_pos hs ht))
    have pp : ∀ᶠ y in 𝓝 x, P t y :=
      nhds_le_nhdsSet (show x ∈ K from ⟨mx.le, hx⟩) (pw t ⟨ht.le, le_rfl⟩)
    filter_upwards [pp, continuous_rad.continuousAt.eventually (gt_mem_nhds lx),
      (outer x mx).eventuallyEq_nhds] with y py ly e
    obtain ⟨g, -, stop⟩ := py
    constructor
    · exact (g.cd.comp (f := tx t) _
        (contDiff_const.tx contDiff_id).contDiffAt).congr_of_eventuallyEq e
    intro _
    rw [radialOp_congr e, e.self_of_nhds]
    constructor
    · simpa only [Z, sp_tx] using g.dom
    · have d := stop ly
      rw [g.rate] at d
      exact (smul_eq_zero.mp d).resolve_left (neg_ne_zero.mpr hs.ne')

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Tip
