module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardSpeaker
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Speaker dials

Time shifts, regularity and convergence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open _root_.Set _root_.Filter EAlg Micro Ha WJ
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {S S' : Speaker} {T U : Set ℝ} {k r : ℕ} {b : ℝ} {z : V 4} {d : Delta}
variable {ι : Type*} {L : Filter ι} {f : ι → Speaker}

theorem sp_add_tx (z : V 4) (t : ℝ) (x : V 3) :
    sp (z + tx t x) = sp z + x :=
  show sp z + sp (tx t x) = _ by rw [sp_tx]

theorem nhds_slab (h : IsOpen T) (hz : z 0 ∈ T) :
    ∀ᶠ w : V 4 in 𝓝 z, w 0 ∈ T :=
  (continuous_apply 0).continuousAt (h.mem_nhds hz)

/-! ## The setting for the scale is constant -/

theorem sigma_cd {n : ℕ∞ω} : ContDiff ℝ n sigma := by
  unfold sigma
  fun_prop

theorem sigma_grad : grad sigma = fun _ => Pi.single 0 2 := by
  let L : V 4 →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.proj 0
  change grad (L : V 4 → ℝ) = _
  funext z i
  rw [grad, pd, L.fderiv]
  simp [L, Pi.single_apply, eq_comm]

theorem env_eq (S : Speaker) :
    S.env = fun z => (j1 S.p.uncurry z, (Pi.single 0 2, 0), 0, 0) := by
  funext z
  rw [env, Reduced.params, zero_mul, sigma_grad]
  have hs : j1 (fun _ => Pi.single 0 2 : V 4 → V 4) z = (Pi.single 0 2, 0) :=
    Prod.ext rfl (funext fun _ => pd_const _)
  rw [hs]; rfl

/-! ## Translation-local quantities -/

structure Translate (S S' : Speaker) (z z' : V 4) : Prop where
  u : S.u.uncurry =ᶠ[𝓝 z] fun w => S'.u.uncurry (w + (z' - z))
  p : S.p.uncurry =ᶠ[𝓝 z] fun w => S'.p.uncurry (w + (z' - z))

variable {E : Type*}

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (u : V 4 → E) (y : V 4)

theorem pd_shift (i : Fin 4) :
    pd i (fun w => u (w + y)) = fun w => pd i u (w + y) := by
  funext w
  rw [pd, fderiv_comp_add_right]
  rfl

theorem grad_shift (z : V 4) :
    grad (fun w => u (w + y)) z = grad u (z + y) :=
  funext fun i => congrFun (pd_shift u y i) z

theorem j1_shift (z : V 4) :
    j1 (fun w => u (w + y)) z = j1 u (z + y) :=
  Prod.ext rfl (grad_shift u y z)

theorem j2_shift (z : V 4) :
    j2 (fun w => u (w + y)) z = j2 u (z + y) := by
  rw [j2, j2, j1_shift]
  refine Prod.ext rfl (funext fun i => funext fun j => ?_)
  simp only [hess, pd_shift]

end

theorem band_lc (S : Speaker) :
    S.band.lc.uncurry = Reduced.form.lin ∘ S.state2 :=
  Ground.uncurry_curry (Reduced.form.lin ∘ S.state2)

theorem band_a (S : Speaker) (z : V 4) :
    (S.band.lc.uncurry z).a = Reduced.psym (S.u.uncurry z) := by
  rw [band_lc]; rfl

theorem cb_lc (S : Speaker) :
    S.cb.lc.uncurry = Reduced.cw ∘ S.state :=
  Ground.uncurry_curry (Reduced.cw ∘ S.state)

theorem cb_a (S : Speaker) (z : V 4) :
    (S.cb.lc.uncurry z).a = Reduced.psym (S.u.uncurry z) := by
  rw [cb_lc]; rfl

theorem xb_lc (S : Speaker) :
    S.xb.lc.uncurry = Reduced.xw ∘ S.state :=
  Ground.uncurry_curry (Reduced.xw ∘ S.state)

theorem xb_a (S : Speaker) (z : V 4) :
    (S.xb.lc.uncurry z).a = Reduced.psym (S.u.uncurry z) := by
  rw [xb_lc]; rfl

namespace Translate

variable {z' : V 4}

theorem env (h : Translate S S' z z') : S.env z = S'.env z' := by
  simp only [env_eq]
  rw [j1_congr h.p, j1_shift, add_sub_cancel]

theorem state (h : Translate S S' z z') : S.state z = S'.state z' := by
  rw [Speaker.state, Speaker.state, h.env, j1_congr h.u, j1_shift, add_sub_cancel]

theorem state2 (h : Translate S S' z z') : S.state2 z = S'.state2 z' := by
  rw [Speaker.state2, Speaker.state2, h.env, j2_congr h.u, j2_shift, add_sub_cancel]

theorem C (h : Translate S S' z z') : S.C z = S'.C z' :=
  congrArg Reduced.C h.state

theorem F (h : Translate S S' z z') : S.F z = S'.F z' :=
  congrArg Reduced.form.resid h.state2

theorem band (h : Translate S S' z z') :
    S.band.lc.uncurry z = S'.band.lc.uncurry z' := by
  rw [band_lc, band_lc, Function.comp_apply, Function.comp_apply, h.state2]

theorem cb (h : Translate S S' z z') :
    S.cb.lc.uncurry z = S'.cb.lc.uncurry z' := by
  rw [cb_lc, cb_lc, Function.comp_apply, Function.comp_apply, h.state]

theorem xb (h : Translate S S' z z') :
    S.xb.lc.uncurry z = S'.xb.lc.uncurry z' := by
  rw [xb_lc, xb_lc, Function.comp_apply, Function.comp_apply, h.state]

end Translate

theorem translate_congr
    (hu : S.u.uncurry =ᶠ[𝓝 z] S'.u.uncurry)
    (hp : S.p.uncurry =ᶠ[𝓝 z] S'.p.uncurry) :
    Translate S S' z z := by
  constructor
  · simpa only [sub_self, add_zero] using hu
  · simpa only [sub_self, add_zero] using hp

/-! ## Time translations -/

theorem advance_u (S : Speaker) (b : ℝ) : (S.advance b).u = S.u.advance b := rfl
theorem advance_p (S : Speaker) (b : ℝ) : (S.advance b).p = S.p.advance b := rfl

theorem plus_advance (S : Speaker) (b : ℝ) (d : Delta) :
    (S.plus d).advance b = (S.advance b).plus (d.advance b) := rfl

theorem advance_zero (S : Speaker) : S.advance 0 = S := by
  simp only [advance, Ground.advance_zero_time]

theorem advance_advance (S : Speaker) (a b : ℝ) :
    (S.advance b).advance a = S.advance (a + b) := by
  simp only [advance, Ground.advance_advance]

theorem Periodic.advance (h : S.Periodic b) : S.advance b = S := by
  rw [Speaker.advance, Ground.advance_of_periodic h.u, Ground.advance_of_periodic h.p]

theorem translate_advance (S : Speaker) (b : ℝ) (z : V 4) :
    Translate (S.advance b) S z (z + tx b 0) := by
  constructor
  · rw [advance_u, Ground.advance_uncurry, add_sub_cancel_left]
  · rw [advance_p, Ground.advance_uncurry, add_sub_cancel_left]

theorem advance_env (S : Speaker) (b : ℝ) (z : V 4) :
    (S.advance b).env z = S.env (z + tx b 0) :=
  (translate_advance ..).env

theorem advance_state (S : Speaker) (b : ℝ) (z : V 4) :
    (S.advance b).state z = S.state (z + tx b 0) :=
  (translate_advance ..).state

theorem advance_state2 (S : Speaker) (b : ℝ) (z : V 4) :
    (S.advance b).state2 z = S.state2 (z + tx b 0) :=
  (translate_advance ..).state2

theorem advance_C (S : Speaker) (b : ℝ) (z : V 4) :
    (S.advance b).C z = S.C (z + tx b 0) :=
  (translate_advance ..).C

theorem advance_F (S : Speaker) (b : ℝ) (z : V 4) :
    (S.advance b).F z = S.F (z + tx b 0) :=
  (translate_advance ..).F

variable {I : Type}

theorem mkActual_advance (L : Ground (LC I ℝ)) (b : ℝ) :
    (mkActual L).advance b = mkActual (L.advance b) := by
  unfold mkActual Machine.advance
  rw [(Delay.periodic_off (P := b)).advance]
  rfl

theorem mkActual_eq_advance {L M : Ground (LC I ℝ)}
    (h : ∀ z, (mkActual L).lc.uncurry z = (mkActual M).lc.uncurry (z + tx b 0)) :
    mkActual L = (mkActual M).advance b := by
  have e : L.uncurry = (M.advance b).uncurry := by
    rw [Ground.advance_uncurry]
    exact funext h
  rw [mkActual_advance, ← Ground.curry_uncurry L, e, Ground.curry_uncurry]

theorem mkActual_periodic {L : Ground (LC I ℝ)}
    (h : mkActual L = (mkActual L).advance b) : (mkActual L).Periodic b :=
  ⟨congrFun (congrArg Machine.lc h.symm), fun _ => rfl, Delay.periodic_off⟩

theorem advance_band (S : Speaker) (b : ℝ) :
    (S.advance b).band = S.band.advance b := by
  apply mkActual_eq_advance
  exact fun z => (translate_advance S b z).band

theorem Periodic.band (h : S.Periodic b) : S.band.Periodic b := by
  apply mkActual_periodic
  change S.band = S.band.advance b
  rw [← advance_band, h.advance]

theorem advance_cb (S : Speaker) (b : ℝ) :
    (S.advance b).cb = S.cb.advance b := by
  apply mkActual_eq_advance
  exact fun z => (translate_advance S b z).cb

theorem Periodic.cb (h : S.Periodic b) : S.cb.Periodic b := by
  apply mkActual_periodic
  change S.cb = S.cb.advance b
  rw [← advance_cb, h.advance]

theorem advance_xb (S : Speaker) (b : ℝ) :
    (S.advance b).xb = S.xb.advance b := by
  apply mkActual_eq_advance
  exact fun z => (translate_advance S b z).xb

theorem Periodic.xb (h : S.Periodic b) : S.xb.Periodic b := by
  apply mkActual_periodic
  change S.xb = S.xb.advance b
  rw [← advance_xb, h.advance]

theorem grad_rad_shift (z : V 4) (b : ℝ) :
    grad (fun w => rad (sp w)) (z + tx b 0) = grad (fun w => rad (sp w)) z := by
  rw [← grad_shift]
  simp only [sp_add_tx, add_zero]

theorem Valid.advance (h : S.Valid k T) (hU : MapsTo (· + b) U T) :
    (S.advance b).Valid k U := by
  refine ⟨h.cd.advance hU, h.pcd.advance hU,
    fun _ ht => h.per _ (hU ht), fun _ ht => h.pper _ (hU ht), ?_, ?_⟩
  · intro z hz
    rw [advance_u, Ground.advance_uncurry]
    exact h.good (z + tx b 0) (hU hz)
  · intro z hz he
    rw [← grad_rad_shift z b, met, advance_u, Ground.advance_uncurry]
    exact h.inflow (z + tx b 0) (hU hz) (by rw [sp_add_tx, add_zero, he])

theorem Supported.advance [Zero E] {u : Ground E}
    (h : Supported T u) (hU : MapsTo (· + b) U T) :
    Supported U (u.advance b) :=
  fun _ ht => h _ (hU ht)

theorem Plays.advance (h : S.Plays k T d) (hU : MapsTo (· + b) U T) :
    (S.advance b).Plays k U (d.advance b) := by
  refine ⟨h.supp.advance hU, h.cd.advance hU, fun _ ht => h.per _ (hU ht), ?_, ?_⟩
  · intro z hz
    rw [← plus_advance, advance_u, Ground.advance_uncurry]
    exact h.good (z + tx b 0) (hU hz)
  · intro z hz
    rw [← plus_advance, advance_F, advance_F]
    exact h.eqn _ (hU hz)

/-! ## Spatial periodicity -/

theorem Valid.translate (h : S.Valid k T) (hT : IsOpen T) (hz : z 0 ∈ T) (m : Λ 3) :
    Translate S S z (z + tx 0 (grid m)) := by
  constructor
  · filter_upwards [nhds_slab hT hz] with w hw
    simp only [Ground.uncurry, add_sub_cancel_left, sp_add_tx, Pi.add_apply, tx_zero, add_zero]
    exact (h.per _ hw _ _).symm
  · filter_upwards [nhds_slab hT hz] with w hw
    simp only [Ground.uncurry, add_sub_cancel_left, sp_add_tx, Pi.add_apply, tx_zero, add_zero]
    exact (h.pper _ hw _ _).symm

theorem per_of_translate (h : S.Valid k T) (hT : IsOpen T) {v : V 4 → E}
    (hv : ∀ {z z'}, Translate S S z z' → v z = v z') :
    (Ground.curry v).Per T := by
  intro t ht x m
  have hz : tx t x + tx 0 (grid m) = tx t (x + grid m) := by
    apply Eq.symm
    have hr := tx_sp (tx t x + tx 0 (grid m))
    rwa [Pi.add_apply, tx_zero, tx_zero, add_zero, sp_add_tx, sp_tx] at hr
  have e := h.translate (z := tx t x) hT ht m
  rw [hz] at e
  exact (hv e).symm

theorem Valid.env_per (h : S.Valid k T) (hT : IsOpen T) :
    (Ground.curry S.env).Per T :=
  per_of_translate h hT Translate.env

theorem Valid.state_per (h : S.Valid k T) (hT : IsOpen T) :
    (Ground.curry S.state).Per T :=
  per_of_translate h hT Translate.state

theorem Valid.state2_per (h : S.Valid k T) (hT : IsOpen T) :
    (Ground.curry S.state2).Per T :=
  per_of_translate h hT Translate.state2

theorem Valid.C_per (h : S.Valid k T) (hT : IsOpen T) :
    (Ground.curry S.C).Per T :=
  per_of_translate h hT Translate.C

theorem Valid.F_per (h : S.Valid k T) (hT : IsOpen T) :
    (Ground.curry S.F).Per T :=
  per_of_translate h hT Translate.F

theorem Valid.band_per (h : S.Valid k T) (hT : IsOpen T) :
    S.band.lc.Per T := by
  rw [← Ground.curry_uncurry S.band.lc]
  exact per_of_translate h hT Translate.band

theorem Valid.cb_per (h : S.Valid k T) (hT : IsOpen T) :
    S.cb.lc.Per T := by
  rw [← Ground.curry_uncurry S.cb.lc]
  exact per_of_translate h hT Translate.cb

theorem Valid.xb_per (h : S.Valid k T) (hT : IsOpen T) :
    S.xb.lc.Per T := by
  rw [← Ground.curry_uncurry S.xb.lc]
  exact per_of_translate h hT Translate.xb

/-! ## Supported increments -/

theorem plus_u (S : Speaker) (d : Delta) : (S.plus d).u = S.u + d := rfl
theorem plus_p (S : Speaker) (d : Delta) : (S.plus d).p = S.p := rfl
theorem plus_env (S : Speaker) (d : Delta) : (S.plus d).env = S.env := rfl

theorem plus_uncurry (S : Speaker) (d : Delta) :
    (S.plus d).u.uncurry = S.u.uncurry + d.uncurry := rfl

theorem sub_plus (S : Speaker) (d : Delta) : (S.plus d).u - S.u = d :=
  add_sub_cancel_left _ _

theorem sp_cont : Continuous (sp : V 4 → V 3) :=
  continuous_pi fun _ => continuous_apply _

theorem outer_nhds (hx : sp z ∈ outer 0.12) : ∀ᶠ w in 𝓝 z, sp w ∈ outer 0.12 :=
  sp_cont.continuousAt ((tor_outer _).isOpen.mem_nhds hx)

theorem Supported.eventually [Zero E] {u : Ground E} (hu : Supported T u)
    (hT : IsOpen T) (hz : z 0 ∈ T) (hx : sp z ∈ outer 0.12) :
    u.uncurry =ᶠ[𝓝 z] 0 := by
  filter_upwards [nhds_slab hT hz, outer_nhds hx] with w hw hw'
  exact hu _ hw _ hw'

theorem Supported.translate_plus (hd : Supported T d) (S : Speaker)
    (hT : IsOpen T) (hz : z 0 ∈ T) (hx : sp z ∈ outer 0.12) :
    Translate (S.plus d) S z z := by
  refine translate_congr ?_ .rfl
  rw [plus_uncurry]
  simpa only [add_zero] using (EventuallyEq.refl _ S.u.uncurry).add (hd.eventually hT hz hx)

theorem Supported.rim [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Ground E} (hu : Supported T u) (hc : u.Class k T)
    (hz : z 0 ∈ T) (he : rad (sp z) = 0.12) :
    u.uncurry z = 0 := by
  have h : EqOn (u (z 0)) (fun _ => 0) (outer 0.12) := fun _ => hu _ hz _
  refine h.closure (hc.space hz).continuous continuous_const ?_
  rw [mem_closure_outer (by norm_num) (by norm_num), torRad_eq, he]
  exact mem_cube_of_rad (by rw [he]; norm_num)

theorem Valid.plus (h : S.Valid k T) (hs : Supported T d) (hc : d.Class k T) (hp : d.Per T)
    (hg : ∀ z : V 4, z 0 ∈ T → Reduced.Good ((S.plus d).u.uncurry z)) :
    (S.plus d).Valid k T := by
  refine ⟨h.cd.add hc, h.pcd, fun _ ht => (h.per _ ht).add (hp _ ht), h.pper, hg, ?_⟩
  intro z hz he
  rw [met, plus_uncurry, Pi.add_apply, hs.rim hc hz he, add_zero]
  exact h.inflow z hz he

theorem Plays.valid (h : S.Plays k T d) (hv : S.Valid k T) : (S.plus d).Valid k T :=
  hv.plus h.supp h.cd h.per h.good

theorem Emits.cd (h : S.Emits k T d) (hv : S.Valid k T) : d.Class k T := by
  rw [← sub_plus S d]
  exact h.valid.cd.sub hv.cd

theorem Emits.per (h : S.Emits k T d) (hv : S.Valid k T) : d.Per T := by
  rw [← sub_plus S d]
  exact fun _ ht => (h.valid.per _ ht).sub (hv.per _ ht)

/-! ## Convergence and regularity -/

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {g : ι → V 4 → E} {u : V 4 → E}

theorem tends_pd (h : TendsCAt k L g u z) (hr : r + 1 ≤ k) (i : Fin 4) :
    TendsCAt r L (fun j => pd i (g j)) (pd i u) z := by
  unfold pd
  exact (h.fderiv_right (by exact_mod_cast hr)).clm_apply tendsCAt_fixed

theorem tends_j1 (h : TendsCAt k L g u z) (hr : r + 1 ≤ k) :
    TendsCAt r L (fun j => j1 (g j)) (j1 u) z := by
  unfold j1
  refine (h.of_le (by exact_mod_cast Nat.le_of_succ_le hr)).prodMk (.pi ?_)
  exact tends_pd h hr

theorem tends_j2 (h : TendsCAt k L g u z) (hr : r + 2 ≤ k) :
    TendsCAt r L (fun j => j2 (g j)) (j2 u) z := by
  unfold j2
  refine (tends_j1 h (by omega)).prodMk (.pi fun i => .pi fun j => ?_)
  exact tends_pd (tends_pd h hr j) le_rfl i

end

theorem Converge.plus (h : Converge k L f S T) {D : ι → Delta}
    (hd : TendsCOn k L (fun i => (D i).uncurry) d.uncurry {z | z 0 ∈ T}) :
    Converge k L (fun i => (f i).plus (D i)) (S.plus d) T :=
  ⟨h.u.add hd, h.p⟩

theorem tends_advance [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ι → Ground E} {u : Ground E} {a : ι → ℝ}
    (h : TendsCAt k L (fun i => (g i).uncurry) u.uncurry (z + tx b 0))
    (ha : Tendsto a L (𝓝 b)) :
    TendsCAt k L (fun i => ((g i).advance (a i)).uncurry) (u.advance b).uncurry z := by
  have ct : Continuous (fun t => tx t 0 : ℝ → V 4) := by
    refine continuous_pi ?_
    intro i; cases i using Fin.cases
    · exact continuous_id
    · exact continuous_const
  have ht : Tendsto (fun i => tx (a i) 0 : ι → V 4) L (𝓝 (tx b 0)) :=
    (ct.tendsto b).comp ha
  simp only [Ground.advance_uncurry]
  exact (tendsCAt_id.add (tendsCAt_const ht)).andThen h

theorem Converge.shift (h : Converge k L f S T) {a : ι → ℝ}
    (ha : Tendsto a L (𝓝 b)) (hm : MapsTo (· + b) U T) :
    Converge k L (fun i => (f i).advance (a i)) (S.advance b) U := by
  constructor
  · intro z hz
    exact tends_advance (h.u _ (hm hz)) ha
  · intro z hz
    exact tends_advance (h.p _ (hm hz)) ha

theorem Converge.advance (h : Converge k L f S T) (hm : MapsTo (· + b) U T) :
    Converge k L (fun i => (f i).advance b) (S.advance b) U :=
  h.shift tendsto_const_nhds hm

theorem Converge.env (h : Converge k L f S T) (hr : r + 1 ≤ k) (hz : z 0 ∈ T) :
    TendsCAt r L (fun i => (f i).env) S.env z := by
  simp only [env_eq]
  exact (tends_j1 (h.p z hz) hr).prodMk tendsCAt_fixed

theorem Converge.state (h : Converge k L f S T) (hr : r + 1 ≤ k) (hz : z 0 ∈ T) :
    TendsCAt r L (fun i => (f i).state) S.state z := by
  unfold Speaker.state
  exact (h.env hr hz).prodMk (tends_j1 (h.u z hz) hr)

theorem Converge.state2 (h : Converge k L f S T) (hr : r + 2 ≤ k) (hz : z 0 ∈ T) :
    TendsCAt r L (fun i => (f i).state2) S.state2 z := by
  unfold Speaker.state2
  exact (h.env (Nat.le_of_succ_le hr) hz).prodMk (tends_j2 (h.u z hz) hr)

theorem cd_lin {x : Reduced.Param × Jet2 (Ten ℝ)} (h : Reduced.Good x.2.1.1) :
    ContDiffAt ℝ r Reduced.form.lin x := by
  have hc := Form.smoothAt.lin (z := x) (Reduced.form_smoothAt h)
  exact hc.of_le (WithTop.coe_le_coe.mpr le_top)

theorem Converge.C (h : Converge k L f S T) (hr : r + 1 ≤ k) (hz : z 0 ∈ T)
    (hg : Reduced.Good (S.u.uncurry z)) :
    TendsCAt r L (fun i => (f i).C) S.C z := by
  unfold Speaker.C
  apply (h.state hr hz).post (g := Reduced.C)
  exact Reduced.C_cd contDiffAt_id hg

theorem Converge.F (h : Converge k L f S T) (hr : r + 2 ≤ k) (hz : z 0 ∈ T)
    (hg : Reduced.Good (S.u.uncurry z)) :
    TendsCAt r L (fun i => (f i).F) S.F z := by
  unfold Speaker.F
  apply (h.state2 hr hz).post (g := Reduced.form.resid)
  exact Reduced.form_resid_cd contDiffAt_id hg

theorem Converge.band (h : Converge k L f S T) (hr : r + 2 ≤ k) (hz : z 0 ∈ T)
    (hg : Reduced.Good (S.u.uncurry z)) :
    TendsCAt r L (fun i => (f i).band.lc.uncurry) S.band.lc.uncurry z := by
  simp only [band_lc, Function.comp_def]
  apply (h.state2 hr hz).post (g := Reduced.form.lin)
  exact cd_lin hg

theorem Converge.cb (h : Converge k L f S T) (hr : r + 1 ≤ k) (hz : z 0 ∈ T)
    (hg : Reduced.Good (S.u.uncurry z)) :
    TendsCAt r L (fun i => (f i).cb.lc.uncurry) S.cb.lc.uncurry z := by
  simp only [cb_lc, Function.comp_def]
  apply (h.state hr hz).post (g := Reduced.cw)
  exact Reduced.cw_cd contDiffAt_id hg

theorem Converge.xb (h : Converge k L f S T) (hr : r + 1 ≤ k) (hz : z 0 ∈ T)
    (hg : Reduced.Good (S.u.uncurry z)) :
    TendsCAt r L (fun i => (f i).xb.lc.uncurry) S.xb.lc.uncurry z := by
  simp only [xb_lc, Function.comp_def]
  apply (h.state hr hz).post (g := Reduced.xw)
  exact Reduced.xw_cd contDiffAt_id hg

private theorem cv_const (h : S.Valid k T) :
    Converge k (pure ()) (fun _ => S) S T :=
  ⟨fun _ hz => (h.cd.at hz).tendsCAt, fun _ hz => (h.pcd.at hz).tendsCAt⟩

theorem Valid.env_cd (h : S.Valid k T) (hr : r + 1 ≤ k) (hz : z 0 ∈ T) :
    ContDiffAt ℝ r S.env z :=
  ((cv_const h).env hr hz).contDiffAt

theorem Valid.state_cd (h : S.Valid k T) (hr : r + 1 ≤ k) (hz : z 0 ∈ T) :
    ContDiffAt ℝ r S.state z :=
  ((cv_const h).state hr hz).contDiffAt

theorem Valid.state2_cd (h : S.Valid k T) (hr : r + 2 ≤ k) (hz : z 0 ∈ T) :
    ContDiffAt ℝ r S.state2 z :=
  ((cv_const h).state2 hr hz).contDiffAt

theorem Valid.C_cd (h : S.Valid k T) (hr : r + 1 ≤ k) (hz : z 0 ∈ T) :
    ContDiffAt ℝ r S.C z :=
  ((cv_const h).C hr hz (h.good z hz)).contDiffAt

theorem Valid.F_cd (h : S.Valid k T) (hr : r + 2 ≤ k) (hz : z 0 ∈ T) :
    ContDiffAt ℝ r S.F z :=
  ((cv_const h).F hr hz (h.good z hz)).contDiffAt

theorem Valid.band_cd (h : S.Valid k T) (hr : r + 2 ≤ k) :
    S.band.lc.Class r T :=
  fun t ht x => ((cv_const h).band (z := tx t x) hr ht (h.good _ ht)).contDiffAt

theorem Valid.cb_cd (h : S.Valid k T) (hr : r + 1 ≤ k) :
    S.cb.lc.Class r T :=
  fun t ht x => ((cv_const h).cb (z := tx t x) hr ht (h.good _ ht)).contDiffAt

theorem Valid.xb_cd (h : S.Valid k T) (hr : r + 1 ≤ k) :
    S.xb.lc.Class r T :=
  fun t ht x => ((cv_const h).xb (z := tx t x) hr ht (h.good _ ht)).contDiffAt

/-! ## Inflow at the rim -/

theorem psym_temporal {u : Ten ℝ} {p : V 4} (h : Reduced.Good u)
    (ht : (Cone.ofSlice (Reduced.decode u)).temporal p) :
    Sliced (Reduced.psym u)⁻¹ ∧ (Cone.ofSlice (Reduced.psym u)⁻¹).temporal p := by
  have hs := (Reduced.sliced_decode _).mpr h
  have hp := neg_pos.mpr hs.inv_neg
  rw [Reduced.psym_decode, mat_inv_real_smul, inv_inv,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs.det_ne),
    Cone.ofSlice_smul hp, Cone.scale_temporal _ hp]
  exact ⟨hs.smul hp, ht⟩

/-- Local form of the past geometry, only requiring metric values on
a given slab. -/
theorem past_inner [PanelAPI] {g : V 4 → Mat 4 4} (hp : (Ground.curry g).Per T)
    (hi : ∀ z : V 4, z 0 ∈ T → rad (sp z) = 0.12 →
      Sliced (g z) ∧
        (Cone.ofSlice (g z)).temporal (-grad (fun w => rad (sp w)) z)) :
    Shop.Past g T hall.inner := by
  refine ⟨isClosed_closure.preimage sp_cont, ?_⟩
  intro z hz ht
  let σ : V 4 → V 4 := fun y => tx (z 0) (sp y)
  have σsp (y) : sp (σ y) = sp y := sp_tx ..
  have per (t) : TPer (fun x => (g ∘ σ) (tx t x)) := by
    simp only [σ, Function.comp_apply, sp_tx]
    exact hp _ ht
  have ef : Efflux (g ∘ σ) (-1) {0.12} := by
    constructor
    · intro y hy
      exact (hi (σ y) ht (by rw [σsp]; exact hy)).1
    · intro y hy
      have e : y + tx (z 0 - y 0) 0 = σ y := by
        have h := tx_sp (y + tx (z 0 - y 0) 0)
        rw [Pi.add_apply, tx_zero, add_sub_cancel, sp_add_tx, add_zero] at h
        exact h.symm
      rw [neg_one_smul, ← grad_rad_shift y (z 0 - y 0), e]
      exact (hi (σ y) ht (by rw [σsp]; exact hy)).2
  have past := PanelAPI.past_outer (T := T) (by norm_num) (by norm_num) per ef
  exact (past.step z hz ht).congr (congrArg g (tx_sp _))

theorem Valid.past [PanelAPI] (h : S.Valid k T) :
    Shop.Past (fun z => (Reduced.psym (S.u.uncurry z))⁻¹) T hall.inner := by
  apply past_inner
  · intro t ht x m
    simp only [Ground.curry, Ground.uncurry_tx]
    rw [h.per t ht x m]
  · exact fun z hz he => psym_temporal (h.good z hz) (h.inflow z hz he)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker
