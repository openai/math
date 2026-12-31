module

public import OAI.MathematicalPhysics.NewtonianGravity.TransmitBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Corner.Solver
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Graphs
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff

public section
noncomputable section

open Filter Set Metric
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed Topology ContDiff RealInnerProductSpace

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Local

open Symp

set_option maxSynthPendingDepth 3

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-!
## Saddle frame extension

Continue the fixed point by the analytic IFT. Continue the contracting
planes (both time directions) also by the analytic IFT on graphs; a
simple linearization using the base block diagonalization. The planes are
isotropic by contraction; normalize the two frames to be dual.
-/

section

private theorem evalInst : ContinuousEval (E →L[ℝ] F) E F :=
  ⟨continuous_fst.clm_apply continuous_snd⟩

/-- A varying frame whose pullback form is invariant by a contraction is
automatically isotropic, locally on an invariant set. Used also for the
nonlinear contracting axes later. -/
theorem iso {Ω : Bil F} {D : Op E} (hD : ‖D‖ < 1) {B : E → Lin E F}
    (hc : ContinuousAt B 0) {s : Set E} (hm : MapsTo D s s)
    (h : ∀ z ∈ s, ∀ x y, Ω (B z x) (B z y) = Ω (B (D z) (D x)) (B (D z) (D y)))
    {z : E} (hz : z ∈ s) :
    Preserves 0 Ω (B z) := by
  let : ContinuousEval (Op E) E E := evalInst
  let : ContinuousEval (Lin E F) E F := evalInst
  let : ContinuousEval (Lin F ℝ) F ℝ := evalInst
  have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hD
  have h0 (x : E) : Tendsto (fun n => (D ^ n) x) atTop (𝓝 0) :=
    hp.eval tendsto_const_nhds
  have ha (x : E) : Tendsto (fun n => B ((D ^ n) z) ((D ^ n) x)) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_apply] using (hc.tendsto.comp (h0 z)).eval (h0 x)
  intro x y
  have he (n : ℕ) : Ω (B z x) (B z y) =
      Ω (B ((D ^ n) z) ((D ^ n) x)) (B ((D ^ n) z) ((D ^ n) y)) := by
    clear ha
    induction n generalizing z x y with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [h _ hz x y, pow_succ]
      exact ih (hm hz) (D x) (D y)
  change _ = 0
  rw [← map_zero (Ω 0)]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr he)
    ((Ω.continuous.continuousAt.tendsto.comp (ha x)).eval (ha y))

private theorem iso_plane {Ω : Bil F} {D : Op E} (hD : ‖D‖ < 1)
    {A : Op F} (hA : Preserves Ω Ω A)
    {i : Lin E F} (h : ∀ x, A (i x) = i (D x)) : Preserves 0 Ω i :=
  iso hD continuousAt_const (mapsTo_univ D univ)
    (fun _ _ x y => by rw [← h, ← h, hA]) (mem_univ 0)

/-- The map B ↦ B - e B d is invertible since the second term is smaller. -/
private theorem ric_invertible [FiniteDimensional ℝ E] {d e : Op E}
    (hd : ‖d‖ < 1) (he : ‖e‖ < 1) :
    (fderiv ℝ (fun B : Op E => B - (e ∘L B ∘L d)) 0).IsInvertible := by
  let mul := ContinuousLinearMap.compL ℝ E E E
  let T : Op (Op E) := 1 - ((mul e) ∘L (mul.flip d))
  change (fderiv ℝ T 0).IsInvertible
  rw [T.fderiv]
  refine isInvertible_of_injective ((injective_iff_map_eq_zero T).mpr fun B h => ?_) rfl
  have hn : ‖B‖ ≤ ‖e‖ * (‖B‖ * ‖d‖) := calc
    _ = ‖e ∘L B ∘L d‖ := congrArg _ (sub_eq_zero.mp h)
    _ ≤ _ := (e.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (B.opNorm_comp_le d) (norm_nonneg _))
  exact norm_eq_zero.mp (by est [hn, hd, he])

variable [CompleteSpace P]

open ContinuousLinearMap in
/-- Extend one contracting plane analytically. Riccati on graphs;
use the base contraction `e` explicitly so the base equation for
graph slope e B reads B - e B d = 0. -/
private theorem plane [FiniteDimensional ℝ E] {d e : Op E}
    {L : Lin (E × E) F} (hL : L.IsInvertible) (hd : ‖d‖ < 1) (he : ‖e‖ < 1)
    {A : P → Op F} (hA : ContDiffAt ℝ ω A p)
    (h : ∀ x y, A p (L (x, e y)) = L (d x, y)) :
    ∃ (i : P → Lin E F) (D : P → Op E),
      (∀ x, i p x = L (x, 0)) ∧ D p = d ∧
      ContDiffAt ℝ ω i p ∧ ContDiffAt ℝ ω D p ∧
      ∀ᶠ q in 𝓝 p, ∀ x, A q (i q x) = i q (D q x) := by
  have := FiniteDimensional.complete ℝ E
  let left := L ∘L inl ℝ E E
  let right := L ∘L inr ℝ E E
  let graph (B : Op E) := left + right ∘L e ∘L B
  have ge (B) (x) : graph B x = L (x, e (B x)) := by
    change L (x, 0) + L (0, e (B x)) = _
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hg : ContDiffAt ℝ ω graph 0 :=
    contDiffAt_const.add (contDiffAt_const.clm_comp (contDiffAt_const.clm_comp contDiffAt_id))
  let g (z : P × Op E) := L.inverse ∘L A z.1 ∘L graph z.2
  let fstMap (z : P × Op E) := fst ℝ E E ∘L g z
  let R (z : P × Op E) := (snd ℝ E E ∘L g z) - (e ∘L z.2 ∘L fstMap z)
  have cg : ContDiffAt ℝ ω g (p, 0) :=
    contDiffAt_const.clm_comp ((ccomp hA contDiffAt_fst).clm_comp (ccomp hg contDiffAt_snd))
  have cf : ContDiffAt ℝ ω fstMap (p, 0) := contDiffAt_const.clm_comp cg
  have cr : ContDiffAt ℝ ω R (p, 0) :=
    (contDiffAt_const.clm_comp cg).sub (contDiffAt_const.clm_comp (contDiffAt_snd.clm_comp cf))
  have base B x : g (p, B) x = (d x, B x) := by
    change L.inverse (A p (graph B x)) = _
    rw [ge, h, hL.inverse_apply_self]
  have res B : R (p, B) = B - (e ∘L B ∘L d) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change (g (p, B) x).2 - e (B (g (p, B) x).1) = _
    rw [base]; rfl
  obtain ⟨b, bp, cb, hb, -⟩ := implicit_zero (by simp) cr
    (by rw [res]; simp) (by simp only [res]; exact ric_invertible hd he)
  refine ⟨fun q => graph (b q), fun q => fstMap (q, b q),
    fun x => by simp only [bp, ge, zero_apply, map_zero],
    ContinuousLinearMap.ext fun x => congrArg Prod.fst (base _ x),
    ccomp hg cb bp, ccomp cf (contDiffAt_id.prodMk cb) (Prod.ext rfl bp), ?_⟩
  filter_upwards [hb] with q hq x
  have eq : g (q, b q) x = (fstMap (q, b q) x, e (b q (fstMap (q, b q) x))) :=
    Prod.ext rfl (congrArg (fun f : Op E => f x) (sub_eq_zero.mp hq))
  rw [ge _ (fstMap _ x), ← eq]
  exact (hL.self_apply_inverse _).symm

theorem second_inv {A : Op F} {L : Lin (E × E) F}
    [FiniteDimensional ℝ E] {d e : Op E} (hL : L.IsInvertible)
    (h : ∀ x y, A (L (x, e y)) = L (d x, y)) :
    e.IsInvertible :=
  isInvertible_of_injective (fun a b he => by
    have he' := congrArg (fun y => A (L (0, y))) he
    simp only [h] at he'
    exact congrArg Prod.snd (hL.injective he')) rfl

theorem no_fixed {d : Op E} {x : E} (hd : ‖d‖ < 1) (hx : d x = x) :
    x = 0 := by
  have hh := d.le_opNorm x
  rw [hx] at hh
  exact norm_eq_zero.mp (by est [hh, hd])

private theorem mixed_inv {A : Op F} {L : Lin (E × E) F}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {d e : Op E} (hL : L.IsInvertible)
    (h : ∀ x y, A (L (x, e y)) = L (d x, y))
    (hd : ‖d‖ < 1) (he : ‖e‖ < 1) :
    (A - 1).IsInvertible := by
  refine isInvertible_of_injective ((injective_iff_map_eq_zero _).mpr fun z hz => ?_) rfl
  obtain ⟨⟨x, t⟩, rfl⟩ := hL.surjective z
  obtain ⟨y, rfl⟩ := (second_inv hL h).surjective t
  have h' := hL.injective ((h x y).symm.trans (sub_eq_zero.mp hz))
  rw [no_fixed hd (congrArg Prod.fst h'), no_fixed he (congrArg Prod.snd h'.symm)]
  rw [map_zero]
  exact map_zero _

variable [FiniteDimensional ℝ Z] [CompleteSpace Z]

private theorem combine {Ω : Bil F} (hΩ : IsSkew Ω)
    {A : Op F} (hA : Preserves Ω Ω A) (inv : A.IsInvertible)
    {d e u : Op Z} (hd : ‖d‖ < 1) (he : ‖e‖ < 1) {i j : Lin Z F}
    (hi : ∀ x, A (i x) = i (d x)) (hj : ∀ y, A.inverse (j y) = j (e y))
    (h : ∀ x y, Ω (i x) (j (u y)) = ⟪x, y⟫)
    {L : Lin (Z × Z) F} (hL : ∀ z, L z = i z.1 + j (u z.2)) :
    Preserves (canon Z) Ω L ∧ ∀ x y, A (L (x, adj d y)) = L (d x, y) := by
  constructor
  · have hi' := iso_plane hd hA hi
    have hj' := iso_plane he (hA.inverse inv) hj
    intro x y
    rw [hL, hL, canon_apply, map_add Ω, add_apply,
      map_add, map_add, hi', hj', hΩ (j _) (i _), h, h]
    simp [sub_eq_add_neg]
  have hu : u.IsInvertible := isInvertible_of_injective (fun a b hab =>
    ext_inner_left ℝ fun x => by rw [← h, ← h, hab]) rfl
  intro x y
  obtain ⟨z, hz⟩ := hu.surjective (e (u y))
  have hu' : z = adj d y := by
    refine ext_inner_left ℝ fun t => ?_
    rw [adj_inner_right, ← h, hz, ← hj, ← hA, hi, inv.self_apply_inverse, h]
  rw [hL, hL, map_add]
  dsimp only
  rw [hi, ← hu', hz, ← hj, inv.self_apply_inverse]

private theorem extendLinear [FiniteDimensional ℝ F] {Ω : Bil F} (hΩ : IsSymp Ω)
    {A : P → Op F} (cA : ContDiffAt ℝ ω A p)
    (hA : ∀ᶠ q in 𝓝 p, Preserves Ω Ω (A q))
    {L₀ : Lin (Z × Z) F} (inv : L₀.IsInvertible) (pl : Preserves (canon Z) Ω L₀)
    {d₀ : Op Z} (hd : ‖d₀‖ < 1)
    (h : ∀ x y, A p (L₀ (x, adj d₀ y)) = L₀ (d₀ x, y)) :
    ∃ (L : P → Lin (Z × Z) F) (D : P → Op Z),
      L p = L₀ ∧ D p = d₀ ∧ ContDiffAt ℝ ω L p ∧ ContDiffAt ℝ ω D p ∧
      ∀ᶠ q in 𝓝 p, Preserves (canon Z) Ω (L q) ∧
        ∀ x y, A q (L q (x, adj (D q) y)) = L q (D q x, y) := by
  have he : ‖adj d₀‖ < 1 := by rwa [norm_adj]
  have := FiniteDimensional.complete ℝ F
  have invA := hA.self_of_nhds.isInvertible hΩ
  let swap := ContinuousLinearEquiv.prodComm ℝ Z Z
  obtain ⟨i, D, ip, Dp, ci, cD, hi⟩ := plane inv hd he cA h
  obtain ⟨j, e, jp, ep, cj, ce, hj⟩ :=
    plane (inv.comp (f := swap) ⟨swap, rfl⟩) he hd
      (Symp.contDiffAt_inverse cA invA) (fun x y => by
        change (A p).inverse (L₀ (d₀ y, x)) = L₀ (y, adj d₀ x)
        rw [← h, invA.inverse_apply_self])
  change ∀ x, j p x = L₀ (0, x) at jp
  obtain ⟨u, cu, up, hu⟩ := exists_dual_adjust (Ω := Ω) ci cj fun x y => by
    rw [ip, jp, pl, canon_apply]
    simp
  let L q := (i q ∘L ContinuousLinearMap.fst ℝ Z Z) +
    (j q ∘L u q ∘L ContinuousLinearMap.snd ℝ Z Z)
  refine ⟨L, D, ContinuousLinearMap.ext fun z => ?_, Dp,
    (ci.clm_comp contDiffAt_const).add (cj.clm_comp (cu.clm_comp contDiffAt_const)), cD, ?_⟩
  · change i p z.1 + j p (u p z.2) = _
    rw [ip, jp, up, ← map_add, Prod.mk_add_mk, add_zero, zero_add]; rfl
  filter_upwards [hA, hi, hj, hu,
    cD.continuousAt.norm.eventually_lt_const (show ‖D p‖ < 1 by rwa [Dp]),
    ce.continuousAt.norm.eventually_lt_const (show ‖e p‖ < 1 by rwa [ep])]
    with q hA hi hj hu hD he
  exact combine hΩ.skew hA (hA.isInvertible hΩ) hD he hi hj hu (fun _ => rfl)

theorem frameExtension : FrameExtension := by
  constructor
  intro P Z _ _ _ _ _ _ _ p f x L d r hf h hr hr' hs
  have := FiniteDimensional.complete ℝ P
  have hL := h.preserves.isInvertible (isSymp_canon Z)
  have hd : ‖d‖ < 1 := (d.opNorm_le_bound hr.le (fun y => (hs y).le)).trans_lt hr'
  obtain ⟨o, op, co, ho, -⟩ := implicit_zero (by simp) ((hf.smooth x).sub contDiffAt_snd)
    (sub_eq_zero.mpr h.fixed) (by
      change (fderiv ℝ (⇑(f p) - id) x).IsInvertible
      rw [((hf.chart_base.differentiable _).hasFDerivAt.sub (hasFDerivAt_id x)).fderiv]
      exact mixed_inv hL h.intertwine hd (by rwa [norm_adj]))
  let A q := fderiv ℝ (f q) (o q)
  have cA : ContDiffAt ℝ ω A p := ContDiffAt.fderiv (f := fun q => f q)
    (hf.smooth (o p)) co le_top
  have hA : ∀ᶠ q in 𝓝 p, Preserves (canon Z) (canon Z) (A q) :=
    hf.chart.mono fun q hq => by simpa only [one_smul] using hq.preserves (o q)
  obtain ⟨L', D, Lp, Dp, cL, cD, hg⟩ :=
    extendLinear (isSymp_canon Z) cA hA hL h.preserves hd (by unfold A; rw [op]; exact h.intertwine)
  refine ⟨o, L', D, op, Lp, Dp, hf, co, cL, cD,
    (ho.and hg).mono (fun q hq => ⟨sub_eq_zero.mp hq.1, hq.2.1, hq.2.2⟩), hr, hr', ?_⟩
  change ∀ v, ‖D p v‖ = _
  rw [Dp]
  exact hs

end

/-!
## Parametrizing a stable axis

For an analytic germ with fixed point 0, derivative with a stable
subspace, construct a parametrization of the stable axis conjugating to
the linear map there. Use a contraction on sequences, solving **backwards**
for the nonlinear part (which has a faster rate than any linear mode).

The theorem is stated on the inverse germ g: find W tangent to i with
g(W(d x)) = W(x) given A i d = i (A = Dg(0)) and d contracting at rate < q
while q² A still contracts. Includes analytic dependence on parameters.
-/

section

open Corner

namespace Axis

local notation "X" => E × F

variable {q r : ℝ}

private def scale (q : ℝ) (z : X) : X := (q • z.1, q^2 • z.2)

private theorem norm_scale (hq : 0 < q) (h1 : q < 1) (z : X) : ‖scale q z‖ ≤ ‖z‖ := by
  unfold scale
  rw [Prod.norm_mk, Prod.norm_def z]
  apply max_le_max
  · est [hq, h1]
  · est [hq, h1]

private structure Model (q : ℝ) (D : Op E) (A : Op F) (Y : ℝ → X → F) : Prop where
  cd : ‖D‖ < 1
  ca : ‖A‖ < 1
  zero (a) : Y a (scale q 0) = 0
  lin (a) : HasFDerivAt (fun z => Y a (scale q z))
    (A ∘L ContinuousLinearMap.snd ℝ E F) 0
  scale_eq (a z) : Y a (scale q z) = q^2 • Y (a*q) z

variable {D : P → Op E} {A : Op F} {Y : P → ℝ → (E × F) → F}

private def step (q : ℝ) (D : P → Op E) (Y : P → ℝ → X → F)
    (b : P × ℝ) (z : X × X) : X :=
  (D b.1 z.1.1, Y b.1 b.2 (scale q z.2))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem norm_step (m : Model q (D p) A (Y p)) (a : ℝ) :
    ‖fderiv ℝ (step q D Y (p, a)) 0‖ < 1 := by
  let fst : Lin (X × X) E :=
    (ContinuousLinearMap.fst ..) ∘L (ContinuousLinearMap.fst ..)
  let snd := ContinuousLinearMap.snd ℝ X X
  let T := ((D p) ∘L fst).prod ((A ∘L ContinuousLinearMap.snd ℝ E F) ∘L snd)
  have h : HasFDerivAt (step q D Y (p, a)) T 0 :=
    ((D p) ∘L fst).hasFDerivAt.prodMk ((m.lin a).comp (f := snd) 0 snd.hasFDerivAt)
  rw [h.fderiv]
  refine lt_of_le_of_lt (T.opNorm_le_bound (le_max_of_le_left (norm_nonneg _)) ?_)
    (max_lt m.cd m.ca)
  intro z
  change ‖(D p z.1.1, A z.2.2)‖ ≤ _
  have h1 : ‖z.1.1‖ ≤ ‖z‖ := (norm_fst_le _).trans (norm_fst_le _)
  have h2 : ‖z.2.2‖ ≤ ‖z‖ := (norm_snd_le _).trans (norm_snd_le _)
  rw [Prod.norm_mk]
  exact max_le ((D p).le_opNorm _ |>.trans (by gcongr; exact le_max_left _ _))
    ((A.le_opNorm _).trans (by gcongr; exact le_max_right _ _))

omit [NormedSpace ℝ P] in
private theorem sol_props (m : Model q (D p) A (Y p)) (hq : 0 < q) (hq' : q < 1)
    (hr : 0 < r) {h : C(K, P × ℝ)} (hh : ∀ i, h i = (p, decay q i.1))
    {z : E → C(K, X)} (dz : DifferentiableAt ℝ z 0)
    (hs : ∀ x, ‖x‖ < r → Sol (step q D Y) h r (x, 0) (z x)) :
    let H := fun x => (z x (0, ⊤)).2
    H 0 = 0 ∧ HasFDerivAt H (0 : Lin E F) 0 ∧
      ∀ x, ‖x‖ < r → H x = Y p 1 (q • D p x, H (q • D p x)) := by
  have step₀ i : step q D Y (h i) 0 = 0 := by rw [hh]; exact Prod.ext (map_zero _) (m.zero _)
  have hr₀ : ‖(0 : E)‖ < r := by simpa
  have z₀ : z 0 = 0 := by
    have hn := (hs _ hr₀).norm_le step₀
    rw [Prod.mk_zero_zero, norm_zero] at hn
    exact norm_le_zero_iff.mp hn
  have recu x (hx : ‖x‖ < r) i :
      D p (z x (i, ⊤)).1 = (z x (i+1, ⊤)).1 ∧
      Y p (decay q i) (scale q (z x (i+1, ⊤))) = (z x (i, ⊤)).2 := by
    have hstep := (hs x hx).step i ⊤
    rw [hh, show (⊤ : ℕ∞) + 1 = ⊤ from WithTop.top_add _] at hstep
    exact Prod.mk.inj hstep
  dsimp only
  refine ⟨by rw [z₀]; rfl, ?_, ?_⟩
  · let ev (i : ℕ∞) := ContinuousMap.evalCLM ℝ (i, (⊤ : ℕ∞)) (M := X)
    let d i := ev i ∘L fderiv ℝ z 0
    have hder i : HasFDerivAt (fun x => z x (i, ⊤)) (d i) 0 :=
      (ev i).hasFDerivAt.comp 0 dz.hasFDerivAt
    have drec i v : (d i v).2 = A (d (i+1) v).2 := by
      have e : (fun x => (z x (i, ⊤)).2) =ᶠ[𝓝 0]
          (fun x => Y p (decay q i) (scale q (z x (i+1, ⊤)))) := by
        filter_upwards [continuous_norm.continuousAt.eventually_lt_const hr₀]
          with x hx using (recu x hx i).2.symm
      have hm := m.lin (decay q i)
      rw [show (0 : X) = z 0 (i+1, ⊤) by rw [z₀]; rfl] at hm
      have eq := (hder i).snd.unique
        ((hm.comp (f := fun x => z x (i+1, ⊤)) 0 (hder _)).congr_of_eventuallyEq e)
      exact congrArg (fun f : Lin E F => f v) eq
    have dz0 i v : (d i v).2 = 0 := by
      have hb (n : ℕ) : ‖(d i v).2‖ ≤ ‖A‖^n * ‖fderiv ℝ z 0 v‖ := by
        induction n generalizing i with
        | zero =>
          rw [pow_zero, one_mul]
          exact (norm_snd_le _).trans ((fderiv ℝ z 0 v).norm_coe_le_norm _)
        | succ n ih =>
          rw [pow_succ', mul_assoc, drec]
          exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _))
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) m.ca).mul_const
        ‖fderiv ℝ z 0 v‖
      rw [zero_mul] at hp
      exact norm_le_zero_iff.mp (ge_of_tendsto' hp hb)
    exact (ContinuousLinearMap.ext (dz0 0) :
      ContinuousLinearMap.snd ℝ E F ∘L d 0 = 0) ▸ (hder 0).snd
  · intro x hx
    let y := q • D p x
    have hy : ‖y‖ < r := by unfold y; est [hx, hq, hq', m.cd, (D p).le_opNorm x]
    let w (i : ℕ) := scale q (z x (↑i+1, ⊤))
    have h0 : (w 0).1 = y := by
      simp only [w, Nat.cast_zero, scale]
      rw [← (recu x hx 0).1, (hs x hx).boundary.fst]
    have eq : z y (0, ⊤) = w 0 := by
      rw [← Nat.cast_zero (R := ℕ∞)]
      refine (hs y hy).left_unique (y := w) (fun i =>
        (norm_scale hq hq' _).trans (((z x).norm_coe_le_norm _).trans (hs x hx).norm_lt.le))
        ?_ h0 0
      intro i
      rw [hh]
      simp only [step, w, Nat.cast_succ]
      rw [m.scale_eq, mul_comm (decay ..), ← decay_succ, (recu x hx _).2]
      exact Prod.ext (by simp only [scale, map_smul, (recu x hx _).1]) rfl
    rw [eq]
    change _ = Y p 1 (y, (w 0).2)
    rw [← h0, Prod.mk.eta, ← decay_zero q]
    simpa only [w, Nat.cast_zero] using (recu x hx 0).2.symm

theorem fixedInput (f : K → F) (hf : Continuous f) :
    ∃ g : P → C(K, P × F), ContDiff ℝ ω g ∧ ∀ b i, g b i = (b, f i) := by
  let c : C(K, P × F) := ⟨fun i => (0, f i), continuous_const.prodMk hf⟩
  let L := ContinuousLinearMap.const ℝ K ∘L ContinuousLinearMap.inl ℝ P F
  exact ⟨fun b => L b + c, L.contDiff.add contDiff_const, fun b i =>
    Prod.ext (add_zero b) (zero_add (f i))⟩

section
variable [CompleteSpace P] [CompleteSpace E] [CompleteSpace F]

private theorem correction
    (hm : ∀ᶠ b in 𝓝 p, ∃ A, Model q (D b) A (Y b))
    (hq : 0 < q) (hq' : q < 1)
    (cs : ∀ a, ContDiffAt ℝ ω (Function.uncurry (step q D Y)) ((p, a), 0)) :
    ∃ H : P × E → F, ContDiffAt ℝ ω H (p, 0) ∧
      (∀ᶠ b in 𝓝 p, H (b, 0) = 0 ∧ HasFDerivAt (fun x => H (b, x)) (0 : Lin E F) 0) ∧
      (∀ᶠ z in 𝓝 (p, (0 : E)),
        H z = let y := q • D z.1 z.2; Y z.1 1 (y, H (z.1, y))) := by
  obtain ⟨h, ch, hh⟩ := fixedInput (P := P) (fun i => decay q i.1)
    ((continuous_decay (by simpa [abs_of_pos hq])).comp continuous_fst)
  obtain ⟨A, m⟩ := hm.self_of_nhds
  obtain ⟨r, hr, -, f, hf⟩ := exists_sol_local (G := step q D Y) (p₀ := p) le_top
    (.of_forall fun _ => ch.contDiffAt)
    (fun a => by rw [hh]; exact (cs _).eventually (by simp))
    (fun a => by rw [hh]; exact Prod.ext (map_zero _) (m.zero _))
    (fun a => by rw [hh]; exact norm_step m _) one_pos
  let H (z : P × E) := (f (z.1, z.2, 0) (0, ⊤)).2
  have nz : ‖((0 : E), (0 : F))‖ < r := by simpa
  have g : ∀ᶠ b in 𝓝 p, H (b, 0) = 0 ∧
      HasFDerivAt (fun x => H (b, x)) (0 : Lin E F) 0 ∧
      (∀ x, ‖x‖ < r → H (b, x) = Y b 1 (q • D b x, H (b, q • D b x))) := by
    filter_upwards [hm, hf] with b hb hf'
    obtain ⟨_, m'⟩ := hb
    exact sol_props (z := fun x => f (b, x, 0)) m' hq hq' hr (hh b)
      ((ccomp (hf' _ nz).1 (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)))
        |>.differentiableAt (by simp))
      fun x hx => (hf' _ (mk_norm_lt.mpr ⟨hx, by simpa⟩)).2
  refine ⟨H, (cd_eval (ccomp (hf.self_of_nhds _ nz).1
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))) _).snd,
    g.mono (fun _ e => ⟨e.1, e.2.1⟩), ?_⟩
  filter_upwards [continuousAt_fst.eventually g,
    continuousAt_snd.norm.eventually_lt_const (show ‖(0 : E)‖ < r by simpa)]
    with z e hz using e.2.2 _ hz

end

/-- A product of two factors vanishing at the base point has derivative zero. -/
theorem quad_zero {f : E → Op F} {g : E → F}
    (hf : ContDiffAt ℝ ω f 0) (hg : ContDiffAt ℝ ω g 0)
    (hz : f 0 = 0) (hz' : g 0 = 0) :
    HasFDerivAt (fun x => f x (g x)) (0 : Lin E F) 0 := by
  have h := (hf.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hg.differentiableAt (by simp)).hasFDerivAt
  simpa [hz, hz'] using h

private def arg (i : Lin E F) (a : ℝ) (z : X) := i z.1 + a • z.2

private def kick (i : Lin E F) (B : F → Lin F (Op F)) (A : Op F)
    (a : ℝ) (z : X) :=
  A z.2 + B (a • arg i a z) (arg i a z) (arg i a z)

private theorem makeModel (i : Lin E F) {B : F → Lin F (Op F)}
    {D : Op E} (hd : ‖D‖ < 1) (ha : ‖q^2 • A‖ < 1) (cb : ContDiffAt ℝ ω B 0) :
    Model q D (q^2 • A) (kick i B A) where
  cd := hd
  ca := ha
  zero a := by simp [kick, arg, scale]
  lin a := by
    have hg : ContDiffAt ℝ ω (fun z => arg i a (scale q z)) 0 :=
      (ccomp i.contDiff.contDiffAt (contDiffAt_const.smul contDiffAt_fst)).add
        (contDiffAt_const.smul (contDiffAt_const.smul contDiffAt_snd))
    have hz : arg i a (scale q 0) = 0 := by simp [arg, scale]
    have hb := quad_zero ((ccomp cb (contDiffAt_const (c := a) |>.smul hg)
      (by simp [hz])).clm_apply hg) hg (by simp [hz]) hz
    have hl : HasFDerivAt (fun z : X => A (scale q z).2)
        ((q^2 • A) ∘L ContinuousLinearMap.snd ℝ E F) 0 := by
      simp only [scale, map_smul]
      exact ((q^2 • A) ∘L ContinuousLinearMap.snd ℝ E F).hasFDerivAt
    have hh := hl.add hb
    rw [add_zero] at hh
    exact hh
  scale_eq a z := by
    have e : arg i a (scale q z) = q • arg i (a*q) z := by
      simp only [arg, scale, map_smul, smul_add, smul_smul, show a*q^2 = q*(a*q) by ring]
    simp only [kick, e]
    simp only [scale, map_smul, smul_apply, smul_add, smul_smul, ← pow_two]

private theorem stepSmooth {A : P → Op F} {B : P × F → Lin F (Op F)}
    (i : Lin E F)
    (cd : ContDiffAt ℝ ω D p) (ca : ContDiffAt ℝ ω A p)
    (cb : ContDiffAt ℝ ω B (p, 0)) (a : ℝ) :
    ContDiffAt ℝ ω (Function.uncurry (step q D (fun b =>
      kick i (fun y => B (b, y)) (A b)))) ((p, a), 0) := by
  let o : (P × ℝ) × X × X := ((p, a), 0)
  have cs : ContDiffAt ℝ ω (fun z => scale q z.2.2) o :=
    (contDiffAt_const.smul contDiffAt_snd.snd.fst).prodMk
      (contDiffAt_const.smul contDiffAt_snd.snd.snd)
  have cg : ContDiffAt ℝ ω (fun z => arg i z.1.2 (scale q z.2.2)) o :=
    (ccomp i.contDiff.contDiffAt cs.fst).add (contDiffAt_fst.snd.smul cs.snd)
  exact ((ccomp cd contDiffAt_fst.fst).clm_apply contDiffAt_snd.fst.fst).prodMk
    (((ccomp ca contDiffAt_fst.fst).clm_apply cs.snd).add
      (((ccomp cb (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.smul cg))
        (by simp [o, arg, scale])).clm_apply cg).clm_apply cg))

variable [CompleteSpace P] [CompleteSpace E] [CompleteSpace F]

theorem linearize {g : P → F → F}
    (cg : ContDiffAt ℝ ω (Function.uncurry g) (p, 0))
    (cd : ContDiffAt ℝ ω D p) (i : Lin E F)
    (hg : ∀ᶠ b in 𝓝 p, g b 0 = 0 ∧
      ∀ x, fderiv ℝ (g b) 0 (i (D b x)) = i x)
    (hq : 0 < q) (hq' : q < 1)
    (hd : ‖D p‖ < q) (ha : ‖q^2 • fderiv ℝ (g p) 0‖ < 1) :
    ∃ W : P → E → F,
      ContDiffAt ℝ ω (Function.uncurry W) (p, 0) ∧
      (∀ᶠ b in 𝓝 p, W b 0 = 0 ∧ HasFDerivAt (W b) i 0) ∧
      ∀ᶠ z : P × E in 𝓝 (p, 0), g z.1 (W z.1 (D z.1 z.2)) = W z.1 z.2 := by
  let A b := fderiv ℝ (g b) 0
  have ca : ContDiffAt ℝ ω A p := cg.fderiv contDiffAt_const le_top
  let B := hdmd (hdmd (Function.uncurry g))
  have cb : ContDiffAt ℝ ω B (p, 0) :=
    ContDiffAt.hdmd (ContDiffAt.hdmd (m := ω) cg le_top) le_top
  have e : ∀ᶠ z : P × F in 𝓝 (p, 0),
      g z.1 z.2 = A z.1 z.2 + B z z.2 z.2 := by
    filter_upwards [(ContDiffAt.eventually_hdmd_apply cg) (by simp),
      (ContDiffAt.eventually_hdmd_apply (ContDiffAt.hdmd (m := ω) cg le_top)) (by simp),
      (continuousAt_fst.prodMk_nhds tendsto_const_nhds).eventually (cg.eventually (by simp)),
      continuousAt_fst.eventually hg] with z h h' cz hz
    have hm : hdmd (Function.uncurry g) (z.1, 0) = A z.1 := by
      rw [hdmd_zero]
      exact (partial_right (cz.differentiableAt (by simp))).symm
    dsimp only [B]
    rw [h', hm, sub_apply, add_sub_cancel, h,
      Function.uncurry_apply_pair, Function.uncurry_apply_pair, hz.1, sub_zero]
  let D' b := q⁻¹ • D b
  have cd' : ContDiffAt ℝ ω D' p := (contDiffAt_const (c := q⁻¹)).smul cd
  have hd' : ‖D' p‖ < 1 := by unfold D'; est [hd, hq]
  have hm : ∀ᶠ b in 𝓝 p, ∃ T, Model q (D' b) T (kick i (fun y => B (b, y)) (A b)) := by
    filter_upwards [cd'.continuousAt.norm.eventually_lt_const hd',
      ((continuousAt_const (y := q^2)).smul ca.continuousAt).norm.eventually_lt_const
        (show ‖q^2 • A p‖ < 1 from ha),
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (cb.eventually (by simp))]
      with b hd ha cb
    exact ⟨_, makeModel i hd ha (ccomp cb (contDiffAt_const.prodMk contDiffAt_id))⟩
  obtain ⟨H, ch, hz, he⟩ := correction hm hq hq' (stepSmooth i cd' ca cb)
  let W (z : P × E) := i z.2 + H z
  have cw : ContDiffAt ℝ ω W (p, 0) := (ccomp i.contDiff.contDiffAt contDiffAt_snd).add ch
  refine ⟨fun b x => W (b, x), cw, ?_, ?_⟩
  · filter_upwards [hz] with b h
    have hh := i.hasFDerivAt.add h.2
    rw [add_zero] at hh
    exact ⟨by simp [W, h.1], hh⟩
  have cd0 : Tendsto (fun z : P × E => (z.1, D z.1 z.2)) (𝓝 (p, 0)) (𝓝 (p, 0)) := by
    apply continuousAt_fst.prodMk_nhds
    simpa using ((ccomp cd (x := (p, (0 : E))) contDiffAt_fst).clm_apply
      contDiffAt_snd).continuousAt.tendsto
  have ct : Tendsto (fun z : P × E => (z.1, W (z.1, D z.1 z.2)))
      (𝓝 (p, 0)) (𝓝 (p, 0)) := by
    apply continuousAt_fst.prodMk_nhds
    have hw := cw.continuousAt.tendsto
    rw [show W (p, 0) = 0 by simp [W, hz.self_of_nhds.1]] at hw
    exact hw.comp cd0
  filter_upwards [he, ct.eventually e, continuousAt_fst.eventually hg] with z he hz hg
  simp only [D', smul_apply, smul_smul, mul_inv_cancel₀ hq.ne', one_smul,
    kick, arg] at he
  refine hz.trans ?_
  have hi : A z.1 (i (D z.1 z.2)) = _ := hg.2 _
  dsimp only [W]
  rw [map_add, hi, he, add_assoc]

end Axis

end

/-!
## Canonical saddle coordinates with linear axes

Apply the axis construction to both time directions, in coordinates
given by the moving linear frame on the fixed point. Show the axes are
Lagrangian by contraction, and combine them into a symplectic chart.
-/

section

section Slices

variable {x : E} {f : P → E → F}

theorem sliced
    (h : ContDiffAt ℝ ω (Function.uncurry f) (p, x)) :
    ∀ᶠ z : P × E in 𝓝 (p, x), ContDiffAt ℝ ω (f z.1) z.2 := by
  filter_upwards [h.eventually (by simp)] with z cz
  cd [cz]

theorem sliced_diff
    (h : ContDiffAt ℝ ω (Function.uncurry f) (p, x)) :
    ∀ᶠ z : P × E in 𝓝 (p, x), DifferentiableAt ℝ (f z.1) z.2 :=
  (sliced h).mono fun _ hz => hz.differentiableAt (by simp)

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem sliced_ev {A : P × E → Prop} (h : ∀ᶠ z in 𝓝 (p, x), A z) :
    ∀ᶠ z : P × E in 𝓝 (p, x), ∀ᶠ y in 𝓝 z.2, A (z.1, y) :=
  h.eventually_nhds.mono fun _ hz =>
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem uniformBall {A : P × E → Prop} (h : ∀ᶠ z in 𝓝 (p, x), A z) :
    ∃ r > 0, ∀ᶠ b in 𝓝 p, ∀ y ∈ ball x r, A (b, y) := by
  rw [nhds_prod_eq] at h
  obtain ⟨_, hp, r, r0, hr⟩ := Metric.eventually_prod_nhds_iff.mp h
  exact ⟨r, r0, hp.mono fun _ hb _ hy => hr hb hy⟩

private theorem inverseGerm [CompleteSpace P] [CompleteSpace E] [CompleteSpace F]
    {Ω : Bil E} {σ : Bil F} {y : F} (hy : f p x = y)
    (cf : ContDiffAt ℝ ω (Function.uncurry f) (p, x))
    (hi : (fderiv ℝ (f p) x).IsInvertible)
    (hf : ∀ᶠ z : P × E in 𝓝 (p, x), Preserves Ω σ (fderiv ℝ (f z.1) z.2)) :
    ∃ g : P → F → E,
      ContDiffAt ℝ ω (Function.uncurry g) (p, y) ∧
      (∀ᶠ z : P × F in 𝓝 (p, y), f z.1 (g z.1 z.2) = z.2) ∧
      (∀ᶠ z : P × E in 𝓝 (p, x), g z.1 (f z.1 z.2) = z.2) ∧
      (∀ᶠ z : P × F in 𝓝 (p, y), Preserves σ Ω (fderiv ℝ (g z.1) z.2)) := by
  subst y
  let R : (P × F) × E → F := fun z => f z.1.1 z.2 - z.1.2
  have cr : ContDiffAt ℝ ω R ((p, f p x), x) := by unfold R; cd [cf]
  obtain ⟨u, eu, cu, er, el⟩ := implicit_zero (by simp) cr (sub_self _)
    (by dsimp only [R]; rwa [fderiv_sub_const])
  let g := Function.curry u
  have cg : ContDiffAt ℝ ω (Function.uncurry g) (p, f p x) := cu
  have eg : ∀ᶠ z : P × F in 𝓝 (p, f p x), f z.1 (g z.1 z.2) = z.2 :=
    er.mono fun _ hz => sub_eq_zero.mp hz
  refine ⟨g, cg, eg, ?_, ?_⟩
  · have t := (continuousAt_fst.prodMk cf.continuousAt).prodMk continuousAt_snd
    exact (t.eventually el).mono fun _ hz => hz.mp (sub_self _)
  have t : Tendsto (fun z => (z.1, g z.1 z.2)) (𝓝 (p, f p x)) (𝓝 (p, x)) :=
    continuousAt_fst.prodMk_nhds
      (by change Tendsto u _ _; simpa only [eu] using cu.continuousAt.tendsto)
  filter_upwards [t.eventually hf, t.eventually (sliced_diff cf), sliced_diff cg, sliced_ev eg]
    with ⟨p, y⟩ hp df dg e
  refine hp.rightInverse (fun v => ?_)
  have h := OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.diffEq ℝ
    (show (fun b => f p (g p b)) =ᶠ[𝓝 y] id from e) v
  dsimp only at df dg
  fd [df, dg] at h
  exact h

end Slices

private theorem lag {Ω : Bil F} {D : P → Op E} {W : P → E → F} {f : P → F → F}
    (cD : ContinuousAt D p) (hd : ‖D p‖ < 1)
    (cw : ContDiffAt ℝ ω (Function.uncurry W) (p, 0))
    (hf : ∀ᶠ b in 𝓝 p, ∀ y, DifferentiableAt ℝ (f b) y ∧ Preserves Ω Ω (fderiv ℝ (f b) y))
    (e : ∀ᶠ z : P × E in 𝓝 (p, 0), f z.1 (W z.1 z.2) = W z.1 (D z.1 z.2)) :
    ∀ᶠ z : P × E in 𝓝 (p, 0), Preserves 0 Ω (fderiv ℝ (W z.1) z.2) := by
  obtain ⟨r, r0, hr⟩ := uniformBall ((sliced cw).and (sliced_ev e))
  filter_upwards [continuousAt_fst.eventually hr, continuousAt_fst.eventually hf,
    continuousAt_fst.eventually (cD.norm.eventually (gt_mem_nhds hd)),
    continuousAt_snd.eventually (ball_mem_nhds _ r0)] with ⟨b, z⟩ hb hf hd hz
  change ‖D b‖ < 1 at hd
  have hm : MapsTo (D b) (ball 0 r) (ball 0 r) := fun x hx => by
    rw [mem_ball_zero_iff] at hx ⊢
    est [hx, hd, (D b).le_opNorm x]
  refine iso hd ((hb _ (mem_ball_self r0)).1.continuousAt_fderiv (by simp)) hm ?_ hz
  intro x hx u v
  have dw y hy := (hb y hy).1.differentiableAt (by simp)
  obtain ⟨df, pf⟩ := hf (W b x)
  have eq : f b ∘ W b =ᶠ[𝓝 x] W b ∘ D b := (hb x hx).2
  have eq' := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ df (dw x hx), fderiv_comp _ (dw _ (hm hx)) (D b).differentiableAt,
    (D b).fderiv] at eq'
  rw [← pf]
  have e' := DFunLike.congr_fun eq'
  dsimp only [ContinuousLinearMap.comp_apply] at e'
  rw [e', e']

variable [CompleteSpace Z] {S : Saddle P Z}

local notation "X" => Z × Z

def inc (b : Bool) : Lin Z X :=
  match b with
  | false => .inl ..
  | true => .inr ..

omit [CompleteSpace Z] in
theorem inc_apply (b : Bool) (x : Z) : inc b x = axis b x := by cases b <;> rfl

theorem smoothD (h : Valid S) (b : Bool) : ContDiffAt ℝ ω (blockD S b) S.p0 := by
  cases b
  · exact h.smooth_d
  · exact contDiff_adj.contDiffAt.comp _ h.smooth_d

theorem norm_d (h : Valid S) : ‖S.d S.p0‖ ≤ S.r :=
  (S.d _).opNorm_le_bound h.pos.le (fun x => (h.scale x).le)

theorem normD (h : Valid S) (b : Bool) : ‖blockD S b S.p0‖ ≤ S.r := by
  cases b
  · exact norm_d h
  · simpa only [blockD, norm_adj] using norm_d h

variable [FiniteDimensional ℝ Z]

theorem invertibleE (h : Valid S) :
    ∀ᶠ p in 𝓝 S.p0, (adj (S.d p)).IsInvertible :=
  h.frame.mono fun _ hf =>
    second_inv (hf.preserves.isInvertible (isSymp_canon Z)) hf.intertwine

private theorem invertibleD (h : Valid S) : (S.d S.p0).IsInvertible := by
  refine isInvertible_of_injective ((injective_iff_map_eq_zero _).mpr fun x hx => ?_) rfl
  have hh := h.scale x
  rw [hx, norm_zero] at hh
  exact norm_eq_zero.mp (by est [hh, h.pos])

private theorem lower_adj (h : Valid S) (y : Z) : S.r * ‖y‖ ≤ ‖adj (S.d S.p0) y‖ := by
  obtain ⟨x, hx⟩ := (invertibleD h).surjective y
  have hs := h.scale x
  rw [hx] at hs
  have hh := real_inner_le_norm (adj (S.d S.p0) y) x
  rw [adj_inner_left, hx, real_inner_self_eq_norm_sq] at hh
  est [hh, hs, h.pos]

private theorem normBlocks (h : Valid S) (A : Bool → Op X)
    (h₀ : ∀ x y, A false (x, adj (S.d S.p0) y) = (S.d S.p0 x, y))
    (h₁ : ∀ x y, A true (S.d S.p0 x, y) = (x, adj (S.d S.p0) y))
    (b : Bool) : ‖A b‖ ≤ S.r⁻¹ := by
  refine (A b).opNorm_le_bound (inv_nonneg.mpr h.pos.le) ?_
  rintro ⟨s, u⟩
  cases b with
  | false =>
    obtain ⟨y, rfl⟩ := ((invertibleE h).self_of_nhds).surjective u
    rw [h₀, Prod.norm_def, Prod.norm_def]
    dsimp only
    rw [h.scale]
    est [lower_adj h y, h.lt, h.pos]
  | true =>
    obtain ⟨x, rfl⟩ := (invertibleD h).surjective s
    rw [h₁, Prod.norm_def, Prod.norm_def]
    dsimp only
    rw [h.scale]
    have hh := (adj (S.d S.p0)).le_opNorm u
    rw [norm_adj] at hh
    est [hh, norm_d h, h.lt, h.pos]

variable [FiniteDimensional ℝ P]

private def g (S : Saddle P Z) (b : Bool) (p : P) (z : X) :=
  (S.L p).inverse (either b (S.f p) (S.o p + S.L p z) - S.o p)

private theorem smoothG (h : Valid S) (b : Bool) :
    ContDiffAt ℝ ω (Function.uncurry (g S b)) (S.p0, 0) := by
  have hi := Symp.contDiffAt_inverse h.smooth_L
    (h.frame.self_of_nhds.preserves.isInvertible (isSymp_canon Z))
  unfold g
  cd [hi, (h.family.either b).smooth (S.o S.p0 + S.L S.p0 0), h.smooth_o, h.smooth_L]

private theorem blocks (h : Valid S) :
    ∀ᶠ p in 𝓝 S.p0,
      (∀ b, g S b p 0 = 0) ∧
      (∀ x y, fderiv ℝ (g S false p) 0 (x, adj (S.d p) y) = (S.d p x, y)) ∧
      (∀ x y, fderiv ℝ (g S true p) 0 (S.d p x, y) = (x, adj (S.d p) y)) := by
  have dg (b : Bool) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (sliced_diff (smoothG h b))
  filter_upwards [h.frame, h.family.chart, dg false, dg true] with p hp hf df dt
  have hi := hp.preserves.isInvertible (isSymp_canon Z)
  have ez : g S false p 0 = 0 := by
    rw [g, either, map_zero, add_zero, hp.fixed, sub_self, map_zero]
  have eu : g S true p ∘ g S false p = id := by
    funext z
    simp only [Function.comp_apply, g, either, hi.self_apply_inverse]
    rw [add_sub_cancel, Equiv.symm_apply_apply, add_sub_cancel_left, hi.inverse_apply_self]
    rfl
  have h₀ (x y : Z) :
      fderiv ℝ (g S false p) 0 (x, adj (S.d p) y) = (S.d p x, y) := by
    unfold g; dsimp only [either]
    fd [hf.differentiable (S.o p)]
    · rw [hp.intertwine, hi.inverse_apply_self]
    · rw [map_zero, add_zero]
  refine ⟨?_, h₀, fun x y => ?_⟩
  · rintro (_|_)
    · exact ez
    · simpa only [Function.comp_apply, ez, id_eq] using congrFun eu 0
  have hc := fderiv_comp (𝕜 := ℝ) (f := g S false p) (g := g S true p)
    0 (by rw [ez]; exact dt) df
  rw [eu, fderiv_id, ez] at hc
  rw [← h₀]
  exact DFunLike.congr_fun hc.symm _

private theorem axes (h : Valid S) (b : Bool) :
    ∃ W : P → Z → X,
      ContDiffAt ℝ ω (Function.uncurry W) (S.p0, 0) ∧
      (∀ᶠ p in 𝓝 S.p0, W p 0 = S.o p ∧
        ∀ x, fderiv ℝ (W p) 0 x = S.L p (inc b x)) ∧
      (∀ᶠ z : P × Z in 𝓝 (S.p0, 0), either b (S.f z.1) (W z.1 z.2) =
        W z.1 (blockD S b z.1 z.2)) ∧
      ∀ᶠ z : P × Z in 𝓝 (S.p0, 0), Preserves 0 (canon Z) (fderiv ℝ (W z.1) z.2) := by
  let := FiniteDimensional.complete ℝ P
  have rp := h.pos
  have r1 := h.lt
  obtain ⟨q, hq, hq'⟩ := exists_between (show S.r < Real.sqrt S.r by est [rp, r1])
  have ha := (blocks h).self_of_nhds
  have hn := normBlocks h (fun b => fderiv ℝ (g S b S.p0) 0) ha.2.1 ha.2.2 (!b)
  have hb : ∀ᶠ p in 𝓝 S.p0, g S (!b) p 0 = 0 ∧
      ∀ x, fderiv ℝ (g S (!b) p) 0 (inc b (blockD S b p x)) = inc b x := by
    filter_upwards [blocks h] with p hp
    refine ⟨hp.1 _, fun x => ?_⟩
    cases b
    · exact (hp.2.2 x 0).trans (Prod.ext rfl (map_zero _))
    · exact (hp.2.1 0 x).trans (Prod.ext (map_zero _) rfl)
  have cd := smoothD h b
  obtain ⟨X₀, cx, x0, ex⟩ := Axis.linearize (smoothG h _) cd (inc b) hb (rp.trans hq)
    (by est [hq', r1]) ((normD h b).trans_lt hq) (by
      rw [norm_smul]
      est [hq, hq', hn, rp])
  let W p x := S.o p + S.L p (X₀ p x)
  have cw : ContDiffAt ℝ ω (Function.uncurry W) (S.p0, 0) := by
    unfold W
    cd [cx, h.smooth_o, h.smooth_L]
  have e : ∀ᶠ z : P × Z in 𝓝 (S.p0, 0), either b (S.f z.1) (W z.1 z.2) =
      W z.1 (blockD S b z.1 z.2) := by
    filter_upwards [ex, continuousAt_fst.eventually h.frame] with z hz hp
    unfold W
    rw [← hz, g, (hp.preserves.isInvertible (isSymp_canon Z)).self_apply_inverse, add_sub_cancel]
    cases b
    · exact Equiv.apply_symm_apply _ _
    · exact Equiv.symm_apply_apply _ _
  refine ⟨W, cw, ?_, e, lag (f := fun p => either b (S.f p))
    cd.continuousAt ((normD h b).trans_lt h.lt) cw ?_ e⟩
  · filter_upwards [x0] with p hp
    refine ⟨by unfold W; rw [hp.1, map_zero, add_zero], fun x => ?_⟩
    unfold W
    fd [hp.2]
  · filter_upwards [(h.family.either b).chart] with p hp y
    exact ⟨hp.differentiable _, by simpa only [one_smul] using hp.preserves y⟩

structure Chart (S : Saddle P Z) (w u : P → X → X) : Prop extends Valid S where
  smooth_w : ContDiffAt ℝ ω (Function.uncurry w) (S.p0, 0)
  smooth_u : ContDiffAt ℝ ω (Function.uncurry u) (S.p0, S.o S.p0)
  center : ∀ᶠ p in 𝓝 S.p0, w p 0 = S.o p ∧ fderiv ℝ (w p) 0 = S.L p
  wu : ∀ᶠ z : P × X in 𝓝 (S.p0, S.o S.p0), w z.1 (u z.1 z.2) = z.2
  uw : ∀ᶠ z : P × X in 𝓝 (S.p0, 0), u z.1 (w z.1 z.2) = z.2
  canonical : ∀ᶠ z : P × X in 𝓝 (S.p0, S.o S.p0),
    Preserves (canon Z) (canon Z) (fderiv ℝ (u z.1) z.2)
  can_w : ∀ᶠ z : P × X in 𝓝 (S.p0, 0),
    Preserves (canon Z) (canon Z) (fderiv ℝ (w z.1) z.2)
  linear (b : Bool) : ∀ᶠ z : P × Z in 𝓝 (S.p0, 0),
    either b (S.f z.1) (w z.1 (axis b z.2)) =
      w z.1 (axis b (blockD S b z.1 z.2))

theorem chartExists (h : Valid S) : ∃ w u, Chart S w u := by
  let := FiniteDimensional.complete ℝ P
  choose W cw zw ew iw using axes h
  have hc := h.frame
  have zd := (zw false).and (zw true)
  obtain ⟨w, c, e, s⟩ := exists_axes (isSymp_canon Z).skew (cw false) (cw true)
    (zd.mono fun _ hz => hz.1.1.trans hz.2.1.symm)
    (by
      filter_upwards [zd, hc] with p hz hp x y
      rw [hz.1.2, hz.2.2, hp.preserves, canon_apply, inc_apply, inc_apply]
      simp [axis]) (iw _) (iw _)
  have center : ∀ᶠ p in 𝓝 S.p0, w p 0 = S.o p ∧ fderiv ℝ (w p) 0 = S.L p := by
    have t : Tendsto (fun p => (p, (0 : Z))) (𝓝 S.p0) (𝓝 (S.p0, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [t.eventually (sliced_ev e), zd,
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (sliced_diff c)]
      with p ep hp dw
    refine ⟨ep.self_of_nhds.1.trans hp.1.1, ContinuousLinearMap.ext ?_⟩
    dsimp only [id_eq] at dw
    rintro ⟨x, y⟩
    have ax : (fun x => w p (x, 0)) =ᶠ[𝓝 0] W false p := ep.mono fun _ hx => hx.1
    have ay : (fun y => w p (0, y)) =ᶠ[𝓝 0] W true p := ep.mono fun _ hx => hx.2
    have dx := OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.diffEq ℝ ax x
    have dy := OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.diffEq ℝ ay y
    fd lhs [dw] at dx
    fd lhs [dw] at dy
    rw [hp.1.2, inc_apply, axis] at dx
    rw [hp.2.2, inc_apply, axis] at dy
    vector [dx, dy]
    all_goals rfl
  obtain ⟨u, cu, wu, uw, su⟩ := inverseGerm center.self_of_nhds.1 c
    (s.self_of_nhds.isInvertible (isSymp_canon Z)) s
  refine ⟨w, u, h, c, cu, center, wu, uw, su, s, fun b => ?_⟩
  have t := @continuousAt_fst P Z _ _ (S.p0, 0)
  have t' :=
    t.prodMk (((smoothD h b).continuousAt.comp (f := Prod.fst) t).clm_apply continuousAt_snd)
  have tb : Tendsto (fun z : P × Z => (z.1, blockD S b z.1 z.2))
      (𝓝 (S.p0, 0)) (𝓝 (S.p0, 0)) := by
    simpa only [ContinuousAt, Function.comp_apply, map_zero] using t'
  filter_upwards [e, tb.eventually e, ew b] with z hz hz' hw
  cases b
  · rw [axis, axis, hz.1, hz'.1]; exact hw
  · rw [axis, axis, hz.2, hz'.2]; exact hw

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Local
