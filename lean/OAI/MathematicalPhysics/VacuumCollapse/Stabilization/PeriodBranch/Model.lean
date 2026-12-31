module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraRootDesign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraBranch
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraSpectrum

/-!
# Secants determine the reduced branches and nearby linear return

In coordinates on the continuing spectral subspace we encounter a
normalized secant identity for the residual knob function `F`.
This file does the (finite-dimensional) algebra. In particular we need
no differentiability of the implicit nonlinear solver or of the
continuation. To determine linear return at a new root we apply the
identity to the *same* secant, centered both at zero and there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PeriodBranch

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

local notation:50 x:51 " ⇝ " y:51 => Near (𝓝 y) x

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "M" => E →L[ℝ] E

/-- Secant identity on the germ. Take any two points at scale r, their
difference at possibly finer scale d; we may independently recenter
at any point at scale r. `K` absorbs the knob-to-kick matrix (asymptotically
the identity), `v` the change of coordinates from chart to spectral packet.
-/
structure Model (A : M) (Q : E →L[ℝ] M) (σ : Hy ℝ)
    (F : Hy (E → E)) (N : Hy (E → M)) : Prop where
  nn : Ev (0 ≤ σ)
  small : σ ≺₀ 1
  zero : Ev (F 0 = 0)
  linear : ‖N 0 - 1 - σ • A‖ ≺₀ σ
  sec {r d : Hy ℝ} (nr : Ev (r ≠ 0)) (nd : Ev (d ≠ 0))
      (sr : r ≺₀ 1) (sd : d ≺₀ 1)
      {x y a : Hy E} {X Y C Z : E}
      (hx : r⁻¹ • x ⇝ X) (hy : r⁻¹ • y ⇝ Y)
      (ha : r⁻¹ • a ⇝ C) (hd : d⁻¹ • (x-y) ⇝ Z) :
    ∃ (K : Hy M) (v : Hy E), K ⇝ 1 ∧ v ⇝ Z ∧
      K ((r*d)⁻¹ • (F x - F y)) - (r⁻¹ • (N a - 1)) v ⇝ Q ((X-C)+(Y-C)) Z

section

variable {x y : Hy E} {r : Hy ℝ}

omit [NormedSpace ℝ E] in
theorem small_iff : ‖x‖ ≺₀ 1 ↔ x ⇝ 0 := by
  rw [little_iff_isLittleO, Asymptotics.isLittleO_one_iff]
  exact tendsto_zero_iff_norm_tendsto_zero.symm

theorem rel_iff (h : Ev (r ≠ 0)) : ‖x‖ ≺₀ r ↔ r⁻¹ • x ⇝ 0 := by
  rw [little_iff_isLittleO, Asymptotics.isLittleO_iff_tendsto'
    (h.mono fun h e => (h e).elim), tendsto_zero_iff_norm_tendsto_zero,
    Near, tendsto_zero_iff_norm_tendsto_zero (f := fun [UIdx] => r⁻¹ • x)]
  simp only [norm_mul, norm_norm, norm_smul, norm_inv, div_eq_inv_mul]

theorem rel_center (h : Ev (r ≠ 0)) (u : E) :
    ‖x - r • u‖ ≺₀ r ↔ r⁻¹ • x ⇝ u := by
  rw [rel_iff h]
  constructor
  · intro g
    rw [← zero_add u]
    apply (g.add (.const u)).congr
    filter_upwards [h] with _ h
    rw [smul_sub, inv_smul_smul₀ h, sub_add_cancel]
  · intro g
    rw [← sub_self u]
    apply (g.sub (.const u)).congr
    filter_upwards [h] with _ h
    rw [smul_sub, inv_smul_smul₀ h]

variable [FiniteDimensional ℝ E]

/-- To identify a limit it suffices to identify it in homogeneous coordinates. -/
private theorem converges (u : E)
    (h : ∀ {t : Hy ℝ} {c : ℝ} {z : E}, t ⇝ c → t • x ⇝ z → z = c • u) :
    x ⇝ u := by
  let t : Hy ℝ := (‖x‖ + 1)⁻¹
  have en [UIdx] : ‖t • x‖ + ‖t‖ = 1 := by
    rw [norm_smul, ← mul_add_one, Real.norm_of_nonneg (by unfold t; positivity)]
    exact inv_mul_cancel₀ (by positivity)
  obtain ⟨c,hc⟩ := exists_near_of_norm_le (show Ev (‖t‖ ≤ 1) from .of_forall
    ((le_add_of_nonneg_left (norm_nonneg _)).trans en.le))
  obtain ⟨z,hz⟩ := exists_near_of_norm_le (show Ev (‖t • x‖ ≤ 1) from .of_forall
    ((le_add_of_nonneg_right (norm_nonneg _)).trans en.le))
  rw [h hc hz] at hz
  have ne : c ≠ 0 := by
    intro e
    simpa [e] using (hz.norm.add hc.norm).eq_of_const (b := 1) (.of_forall en)
  rw [← inv_smul_smul₀ ne u]
  apply ((hc.inv ne).smul hz).congr
  exact .of_forall (inv_smul_smul₀ (by unfold t; positivity) _)

private theorem undo {K : Hy M} {u : E} (hk : K ⇝ 1) (h : K x ⇝ u) : x ⇝ u :=
  converges u fun hc hz =>
    (hk.clm_apply hz).eq_of_eq (hc.smul h) (.of_forall (map_smul K _ _))

theorem frame_limit {K : Hy M} {L : M}
    (h : ∀ z, ∃ v : Hy E, v ⇝ z ∧ K v ⇝ L z) : K ⇝ L := by
  refine converges L fun {t c T} hc hT => ContinuousLinearMap.ext fun z => ?_
  obtain ⟨_,hv,g⟩ := h z
  exact (hT.clm_apply hv).unique (hc.smul g)

private theorem capture (hr : Ev (0 < r)) (hx : Ev (‖x‖ ≤ r)) :
    ∃ X, r⁻¹ • x ⇝ X := by
  refine exists_near_of_norm_le (C := 1) ?_
  filter_upwards [hr,hx] with _ hr hx
  rw [norm_smul,norm_inv,Real.norm_of_nonneg hr.le,inv_mul_le_iff₀ hr,mul_one]
  exact hx

namespace Model

variable {A : E →L[ℝ] E} {Q : E →L[ℝ] E →L[ℝ] E}
  {σ : Hy ℝ} {F : Hy (E → E)} {N : Hy (E → E →L[ℝ] E)}
  (h : Model A Q σ F N)

include h

private theorem uncentered {d : Hy ℝ} (nr : Ev (r ≠ 0)) (nd : Ev (d ≠ 0))
    (sr : r ≺₀ 1) (sd : d ≺₀ 1) (hσ : σ ≲ r)
    {X Y Z : E} {s : ℝ}
    (hx : r⁻¹ • x ⇝ X) (hy : r⁻¹ • y ⇝ Y)
    (hd : d⁻¹ • (x-y) ⇝ Z) (hs : r⁻¹ * σ ⇝ s) :
    (r*d)⁻¹ • (F x - F y) ⇝ Q (X+Y) Z + s • A Z := by
  have n : r⁻¹ • (N 0 - 1) ⇝ s • A := by
    have g := ((rel_iff nr).mp (h.linear.trans_bound hσ)).add (hs.smul (.const A))
    simpa only [smul_sub, mul_smul, sub_add_cancel, zero_add] using g
  obtain ⟨K,v,hk,hv,e⟩ := h.sec nr nd sr sd hx hy (a := 0) (C := 0)
    (by simp only [smul_zero]; exact .const _) hd
  exact undo hk (by simpa only [sub_zero,sub_add_cancel] using! e.add (n.clm_apply hv))

theorem action (hp : Ev (σ ≠ 0)) {C : E} (hx : ‖x - σ • C‖ ≺₀ σ) :
    ‖N x - 1 - σ • (A + (2:ℝ) • Q C)‖ ≺₀ σ := by
  have g := (rel_center hp _).mp hx
  refine (rel_center hp _).mpr (frame_limit fun z => ?_)
  let y : Hy E := x + σ • z
  have gy : σ⁻¹ • y ⇝ C+z := (g.add (.const z)).congr
    (hp.mono fun hp => by unfold y; rw [smul_add, inv_smul_smul₀ hp])
  have gd : σ⁻¹ • (y-x) ⇝ z := (Near.const z).congr
    (hp.mono fun hp => by unfold y; rw [add_sub_cancel_left, inv_smul_smul₀ hp])
  have b := h.uncentered hp hp h.small h.small (.refl _) gy g gd (s := 1)
    ((Near.const 1).congr (hp.mono fun hp => (inv_mul_cancel₀ hp).symm))
  obtain ⟨K,v,hk,hv,e⟩ := h.sec hp hp h.small h.small gy g g gd
  have u := (hk.clm_apply b).sub e
  refine ⟨v,hv,?_⟩
  simp only [sub_sub_cancel,sub_self,add_zero,add_sub_cancel_left,one_smul,
    one_apply_eq_self,map_add,add_apply] at u
  convert u using 2
  rw [add_apply,smul_apply,two_smul]
  abel

theorem expansion (sym : ∀ v w, Q v w = Q w v) : RootExpansion A Q σ F := by
  refine ⟨h.small,h.zero,?_⟩
  intro x y hx hy
  by_cases e : Ev (x = y)
  · rw [little_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro _ _
    filter_upwards [e] with _ e
    simp [e]
  let d : Hy ℝ := ‖x-y‖
  let r : Hy ℝ := σ + ‖x‖ + ‖y‖
  have sd : d ≺₀ 1 := small_iff.mpr (by
    simpa only [sub_zero] using (small_iff.mp hx).sub (small_iff.mp hy))
  have sr : r ≺₀ 1 := (h.small.add hx).add hy
  have pd : Ev (0 < d) := (ev_not.mpr e).mono fun e => norm_pos_iff.mpr (sub_ne_zero.mpr e)
  have bs : Ev (σ ≤ r) :=
    .of_forall ((le_add_of_nonneg_right (norm_nonneg x)).trans
      (le_add_of_nonneg_right (norm_nonneg y)))
  have br : Ev (‖x‖ + ‖y‖ ≤ r) :=
    h.nn.mono fun h => add_le_add_left (le_add_of_nonneg_left h) _
  have pr : Ev (0 < r) := by
    filter_upwards [pd,br] with _ pd br using pd.trans_le ((norm_sub_le ..).trans br)
  obtain ⟨X,gx⟩ := capture (x := x) pr
    (br.mono fun h => (le_add_of_nonneg_right (norm_nonneg _)).trans h)
  obtain ⟨Y,gy⟩ := capture (x := y) pr
    (br.mono fun h => (le_add_of_nonneg_left (norm_nonneg _)).trans h)
  obtain ⟨Z,gz⟩ := capture (x := x-y) pd (.of_forall le_rfl)
  obtain ⟨s,gs⟩ := capture (x := σ) pr (by
    filter_upwards [bs,h.nn] with _ b h using (Real.norm_of_nonneg h).trans_le b)
  change r⁻¹ * σ ⇝ s at gs
  have g := h.uncentered (pr.mono fun h => h.ne') (pd.mono fun h => h.ne')
    sr sd (.of_le h.nn bs) gx gy gz gs
  have diff := g.sub ((((Near.const Q).clm_apply (gx.add gy)).clm_apply gz).add
    (gs.smul ((Near.const A).clm_apply gz)))
  rw [sub_self] at diff
  refine (rel_iff (r := r*d) (by
    filter_upwards [pr,pd] with _ pr pd using (mul_pos pr pd).ne')).mpr (diff.congr ?_)
  apply Ev.of_forall
  intro _
  have eq : Q (x+y) (x-y) = Q x x - Q y y := by
    rw [map_add, add_apply, map_sub, map_sub, sym y x, sub_add_sub_cancel]
  rw [← smul_add, map_smul Q, smul_apply, map_smul, eq, map_smul,
    ← mul_smul, ← mul_smul, mul_right_comm _ σ, ← mul_inv,
    mul_smul _ σ, ← smul_add, ← smul_sub]
  exact congrArg _ (by abel)

end Model
end

/-! ## Roots and spectral splitting -/

variable [FiniteDimensional ℝ E] {ι : Type}

structure Roots (σ : Hy ℝ) (F : Hy (E → E)) (N : Hy (E → M))
    (k : ι → ℕ) (y : ι → E) (x : Hy (ι → E)) : Prop where
  size (i) : ‖x i‖ ≲ σ
  root (i) : Ev (F (x i) = 0)
  zero (i) : Ev (σ = 0 ∨ y i = 0 → x i = 0)
  all {z : Hy E} : ‖z‖ ≺₀ 1 → Ev (F z = 0) → ∃ i, Ev (z = x i)
  action (i) : ‖N (x i) - 1‖ ≲ σ
  index (i) : Ev (0 < σ → ReturnIndex (k i) (N (x i)))
  distinct : Ev (0 < σ → Function.Injective (fun i => (N (x i)).det))

variable {σ : Hy ℝ} {F : Hy (E → E)} {N : Hy (E → E →L[ℝ] E)}
  {k : ι → ℕ} {y : ι → E} {x : Hy (ι → E)}

theorem Roots.tiny (h : Roots σ F N k y x) (hs : σ ≺₀ 1) (i) :
    ‖x i‖ ≺₀ 1 := (h.size i).trans_little hs

theorem Roots.det_pos (h : Roots σ F N k y x) (hs : σ ≺₀ 1) (i) :
    Ev (0 < (N (x i)).det) := by
  have g : N (x i) ⇝ 1 :=
    tendsto_sub_nhds_zero_iff.mp (small_iff.mp ((h.action i).trans_little hs))
  exact (Near.const 0).ev_lt
    (g.map ContinuousLinearMap.continuous_det.continuousAt) (by
      change 0 < LinearMap.det (1 : Module.End ℝ E)
      rw [map_one]; norm_num)

omit [FiniteDimensional ℝ E] in
private theorem bound {z : Hy E} {u : E} (h : ‖z - σ • u‖ ≺₀ σ) :
    ‖z‖ ≲ σ :=
  calc
    _ ≲ ‖z - σ • u‖ + ‖σ • u‖ := .of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_le_norm_sub_add ..))
    _ ≲ σ := h.bound.add (by
      simpa only [mul_one, norm_smul, Real.norm_eq_abs] using
        (Bound.refl σ).abs.mul (.const ‖u‖))

theorem Model.roots [Finite ι] {A : M} {Q : E →L[ℝ] M}
    (h : Model A Q σ F N) (d : RootDesign A Q k y) :
    ∃ x : Hy (ι → E), Roots σ F N k y x := by
  have expansion := h.expansion d.symm
  by_cases hp : Ev (0 < σ)
  swap
  · have hz : Ev (σ = 0) := by
      filter_upwards [h.nn, ev_not.mpr hp] with _ h g using le_antisymm (not_lt.mp g) h
    obtain ⟨i,_⟩ := (d.roots 0).mp (by simp)
    exact ⟨fun _ => 0,
      fun _ => by simp only [norm_zero]; exact .zero,
      fun _ => h.zero,
      fun _ => .of_forall fun _ => rfl,
      fun ha e => ⟨i,d.isolated expansion hz ha e⟩,
      fun _ => bound h.linear,
      fun _ => ev_imp.mpr fun g => (hp g).elim,
      ev_imp.mpr fun g => (hp g).elim⟩
  obtain ⟨x,hx⟩ := d.branches expansion hp
  have nz := hp.mono fun h => h.ne'
  have act i := h.action nz (hx.scale i)
  have pert i := (d.index i).perturb hp h.small (N := N (x i)) fun z =>
    ⟨z,small_iff.mpr (by simp only [sub_self]; exact .const _),
      (rel_center nz _).mpr (((rel_center nz _).mp (act i)).clm_apply (.const z))⟩
  refine ⟨x,fun i => bound (hx.scale i),hx.root,?_, hx.all,
    fun i => bound (act i),fun i => ev_imp.mpr fun _ => (pert i).1,?_⟩
  · intro i
    refine ev_imp.mpr fun g => hx.zero (ev_const.mp ?_)
    filter_upwards [g,nz] with _ g n using g.resolve_left n
  · refine ev_imp.mpr fun _ => Filter.eventually_all.mpr fun i =>
      Filter.eventually_all.mpr fun j => ev_imp.mpr fun e =>
        .of_forall (d.signature ((pert i).2.2.eq_of_eq (pert j).2.2 ?_))
    filter_upwards [e] with _ e
    rw [e]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PeriodBranch
