module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GreenFinitary
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Pinning and persistence on the circle

Shows how to use the rough/smooth split and the dichotomy in the
finite-dimensional count. Then continues *trial columns* and
controls along both varying parameters and varying twists; extracts
finite menus for circle control.

Implements `PinAPI`, `CircleAPI` and `RepriseAPI`, with preludes on upgrade of
trajectories and finite-dimensional reduction. See Hc, Hf.
-/

set_option autoImplicit false
set_option genSizeOf false

noncomputable section

section
namespace Stab.Take
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Set SmoothBranching.Ultra SmoothBranching.Green
open Real (exp)
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

public section

/-! ## Upgrade

A general estimate trading regularity of the recurrence defect
for regularity of the orbit. The past form applies to the unstable
space. The full-line form shall be useful for solutions with drives.
-/

variable {θ : Turf} [Tracks] {τ : Take θ} {h j : ℕ} {r s c M : ℝ}

local notation "base" => stGauge θ θ.floor

structure Upgrade (τ : Take θ) (h : ℕ) (r M : ℝ) : Prop where
  nonneg : 0 ≤ M
  endpoint {j : ℕ} (hl : θ.S ≤ j) (hu : j ≤ h)
    {x : ℤ → State θ} {c} (hx : past base (r * τ.P) x c)
    (hf : past (stGauge θ j) (r * τ.P) (defect τ.A x) c) :
    stGauge θ (j - 0.01) (x 0) (M * c)

variable {x : ℤ → State θ}

theorem Upgrade.interval {I : Set ℤ} (hI : IsLowerSet I)
    (u : τ.Upgrade h r M) (hl : θ.S ≤ j) (hu : j ≤ h)
    (hx : window base (r * τ.P) I x c)
    (hf : window (stGauge θ j) (r * τ.P) I (defect τ.A x) c) :
    window (stGauge θ (j - 0.01)) (r * τ.P) I x (M * c) := by
  refine ⟨mul_nonneg u.nonneg hx.1, fun n hn => ?_⟩
  have inclusion : ∀ m ∈ Iic (0 : ℤ), m + n ∈ I :=
    fun _ hm => hI (add_le_of_nonpos_left hm) hn
  have hi := window_advance hf n inclusion
  rw [← defect_advance] at hi
  simpa only [advance_apply, zero_add, ← mul_assoc] using
    u.endpoint hl hu (window_advance hx n inclusion) hi

variable [StateAPI]

theorem Upgrade.of_le (u : τ.Upgrade h r M) (hle : r * τ.P ≤ s * τ.P) :
    τ.Upgrade h s M :=
  ⟨u.nonneg, fun hl hu _ _ hx hf => u.endpoint hl hu
    (past_mono st_valid hle hx) (past_mono st_valid hle hf)⟩

variable {H : Module.End ℝ (State θ)}

theorem Ice.mono {M' : ℝ} (g : τ.Ice h H M) (hle : M ≤ M') :
    τ.Ice h H M' := by
  exact ⟨(st_valid.op st_valid).mono g.smooth hle, fun j lo hi n =>
    (st_valid.op st_valid).mono (g.decay j lo hi n)
      (mul_le_mul_of_nonneg_right hle (w_nn ..)), fun n =>
    (st_valid.op st_valid).mono (g.tropical n)
      (mul_le_mul_of_nonneg_right hle (w_nn ..))⟩

private theorem Ice.improve_defect (g : τ.Ice h H M) (v : τ.Venue h)
    (hu : j ≤ h) (hx : past base s x c)
    (hf : past (stGauge θ j) s (defect τ.A x) c) :
    past (stGauge θ j) s (defect H x) ((1 + M * weight s (-1)) * c) := by
  refine ⟨mul_nonneg (add_nonneg zero_le_one (mul_nonneg g.smooth.1 (w_nn ..))) hx.1,
    fun n hn => ?_⟩
  have hn' := hx.2 (n - 1) ((sub_le_self n (by decide : (0 : ℤ) ≤ 1)).trans hn)
  have hb := st_down (g.smooth.2 (st_down hn' v.floor.1)) (Nat.cast_le.mpr hu)
  have hc := st_valid.add (hf.2 n hn) hb
  rw [defect_apply, LinearMap.sub_apply, sub_add_sub_cancel, sub_eq_add_neg n, w_add] at hc
  exact st_valid.mono hc (le_of_eq (by ring))

variable [Green.Fast]

private def upCost (θ : Turf) (P r M : ℝ) :=
  bill (θ.frost * P) (r * P) M * (1 + M * weight (r * P) (-1))

private theorem Ice.upgrade (g : τ.Ice h H M) (v : τ.Venue h) (hr : θ.frost < r) :
    τ.Upgrade h r (upCost θ τ.P r M) := by
  -- Past inversion at the lowest level.
  have low : Decay base (stGauge θ θ.bottom) H (θ.frost * τ.P) M :=
    g.decay_relax θ.S (by unfold Turf.floor; upar at v.valid.tower [v.roof])
  have gap := mul_lt_mul_of_pos_right hr v.pos
  have l := low.fast (st_banach v.bottom_ok) st_valid gap
  refine ⟨mul_nonneg l.causal_bound.1
    (add_nonneg zero_le_one (mul_nonneg g.smooth.1 (w_nn ..))), ?_⟩
  intro j hl hu x c hx hf
  have hb := g.improve_defect v hu hx hf
  have hj : θ.bottom ≤ j - (0.01 : ℝ) := by upar at v.valid.tower [hl]
  have h := (g.decay j hl hu).fast (st_banach (v.bottom_ok.trans hj)) st_valid gap
  rw [← l.causal_left ⟨_, hx⟩,
    h.causal_down st_valid st_sep ⟨_, st_op_down hj⟩ ⟨_, hb⟩, upCost, mul_assoc]
  exact h.causal_bound.2 hb

theorem Venue.upgrade (v : τ.Venue h) (hr : θ.frost < r) :
    ∃ M, τ.Upgrade h r M :=
  let ⟨_, _, g⟩ := v.ice; ⟨_, g.upgrade v hr⟩

theorem Venue.un_up {y : State θ} (v : τ.Venue h) (hr : θ.frost < r)
    (hy : y ∈ τ.Un r) : (stGauge θ (h - 0.01)).mem y := by
  obtain ⟨x, ⟨c, hx⟩, hx', rfl⟩ := (mem_past st_valid).mp hy
  obtain ⟨_, u⟩ := v.upgrade hr
  refine ⟨_, u.endpoint (by upar at v.valid.tower [v.roof]) le_rfl hx ?_⟩
  rw [hx']; exact (past_valid st_valid _).zero_of_nonneg hx.1

theorem Venue.un_high {x : Cx (State θ)} (v : τ.Venue h) (hr : θ.frost < r)
    (hx : x ∈ Cx.subspace (τ.Un r)) : (stGauge θ θ.high).cx.mem x := by
  have le : θ.high ≤ h - (0.01 : ℝ) := by unfold Turf.high; upar at v.valid.tower [v.roof]
  have b (w) := mem_st_down (v.un_up hr (Cx.mem_subspace.mp hx w)) le
  exact st_valid.cx_mem.mpr ⟨b _, b _⟩

theorem Priced.upgrade {P : ℝ} {σ : Hy (Take θ)}
    (l : Priced .base P σ h) (hr : θ.frost < r) :
    ∃ M : ℝ, Ev (σ.Upgrade h r M) := by
  obtain ⟨_, _, hm, e⟩ := l.ice
  obtain ⟨C, hc⟩ := bound_one_iff.mp (Budget.bound_base.mp hm)
  refine ⟨upCost θ P r C, ?_⟩
  filter_upwards [e, hc, l.venue, l.period] with i g gm v p
  rw [← p]
  exact (g.mono ((le_abs_self _).trans gm)).upgrade v hr

end

/-! ## The finite-dimensional obstruction

Cut at a gap strictly below the exponent of interest. On the stable side
we have unrestricted solvability and uniqueness. Thus for any high datum,
`x` exists and is determined if we specify `π x` satisfying the finite
equation. -/

variable {θ : Turf}

local notation "X" => Cx (State θ)
local notation "botG" => Gauge.cx (stGauge θ θ.floor)
local notation "hiG" => Gauge.cx (stGauge θ θ.high)
local notation "midG" => Gauge.cx (stGauge θ θ.mid)

section Pinning

variable [Tracks]

def pencil (τ : Take θ) (z : ℂ) (x : X) : X := z • x - Cx.map τ.A x

structure Reduction (τ : Take θ) (z : ℂ)
    (W : Submodule ℂ X) (P : X →ₗ[ℝ] W) (L : Module.End ℝ W) : Prop where
  fd : FiniteDimensional ℝ W
  fix (u : W) : P u = u
  high (u : W) : (hiG).mem u
  apply {x : X} (hx : (midG).mem x) : L (P x) = P (pencil τ z x)
  lift : ∃ M, ∀ {f c} (_ : hiG f c) {u : W} (_ : botG u c),
    L u = P f → ∃ x, midG x (M * c) ∧ pencil τ z x = f ∧ P x = u
  bound : ∃ M, ∀ {f c}, hiG f c → botG (P f) (M * c)
  unique {x : X} (hx : (midG).mem x) (e : pencil τ z x = 0) (p : P x = 0) : x = 0
  avoid : Function.Injective L ↔ Green.Avoid (stGauge θ θ.floor) τ.A z

variable [StateAPI] {τ : Take θ} {z : ℂ} {h : ℕ}

omit [Tracks] [StateAPI] in
public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Turf.read_le (θ : Turf) : θ.readLevel ≤ θ.mid :=
  add_le_add le_rfl (by norm_num)

omit [Tracks] [StateAPI] in
public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Turf.S_le_floor (θ : Turf) : θ.S ≤ θ.floor :=
  le_add_of_nonneg_right (by norm_num)

public theorem Rise.at_high {M : ℝ} (u : τ.Rise z ((θ.S + 80 : ℕ) : ℝ)
    (((θ.S + 80 : ℕ) : ℝ) - 0.01) M) :
    τ.Rise z θ.high θ.mid M := by
  push_cast at u
  exact ⟨fun hx hf => st_down_cx (u.bound hx hf)
    (by unfold Turf.mid; linarith only)⟩

theorem Reduction.solve
    {W : Submodule ℂ X} {P : X →ₗ[ℝ] W} {L : Module.End ℝ W}
    (d : Reduction τ z W P L) {f : X} (hf : (hiG).mem f) (u : W) :
    (∃ x, (midG).mem x ∧ pencil τ z x = f ∧ P x = u) ↔ L u = P f := by
  constructor
  · rintro ⟨_, hx, rfl, rfl⟩; exact d.apply hx
  · intro e
    obtain ⟨_, hf⟩ := hf
    obtain ⟨_, hu⟩ := mem_st_down_cx (d.high u) (θ.floor_le.trans θ.mid_le)
    obtain ⟨_, h⟩ := d.lift
    obtain ⟨x, hx, e⟩ := h (st_valid.cx.mono hf (le_max_left ..))
      (st_valid.cx.mono hu (le_max_right ..)) e
    exact ⟨x, ⟨_, hx⟩, e⟩

theorem reduction [Fast] [Cold] [Dichotomy] (v : τ.Venue h)
    {r : ℝ} (hr : θ.frost < r) (hz : exp (r * τ.P) ≤ ‖z‖) :
    ∃ W P L, Reduction τ z W P L := by
  obtain ⟨g, _, hg, a, b, gap, _⟩ := v.gaps le_rfl hr
  obtain ⟨M, d⟩ := v.split hg gap
  have zh : exp (g * τ.P) ≤ ‖z‖ := le_trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (a.trans b).le v.pos.le)) hz
  let W := Cx.subspace (τ.Un g)
  let π := Cx.map (τ.proj g)
  let P : X →ₗ[ℝ] W := (π.codRestrict W (fun _ _ => d.projects.mem _)).restrictScalars ℝ
  have fix (u : W) : P u = u :=
    Subtype.ext (Cx.ext fun w => d.projects.fixes (Cx.mem_subspace.mp u.property w))
  have high (u : W) : (hiG).mem u := v.un_high hg u.property
  have low (u : W) := mem_st_down_cx (high u) (θ.floor_le.trans θ.mid_le)
  let D : Module.End ℂ X := z • LinearMap.id - Cx.map τ.A
  let L : Module.End ℝ W :=
    (D.restrict (p := W) (q := W) fun _ hx =>
      W.sub_mem (W.smul_mem z hx) (fun w => d.bij.1 (hx w))).restrictScalars ℝ
  let : FiniteDimensional ℝ (τ.Un g) := d.fd
  have fd : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ W
  refine ⟨W, P, L, fd, fix, high, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply Subtype.ext
    change z • π x - Cx.map τ.A (π x) = π _
    rw [pencil, map_sub, map_smul]
    congr 1
    obtain ⟨_, hb⟩ := mem_st_down_cx hx θ.read_le
    exact Cx.ext fun w => (d.comm ⟨_, Gauge.cx_apply hb w⟩).symm
  · obtain ⟨B, up⟩ := v.rise hr hz (θ.S + 80) (by omega)
      (by upar at v.valid.tower [v.roof])
    refine ⟨B * (M + 1), ?_⟩
    intro f c hf u hu e
    have hb := st_down_cx hf (θ.read_le.trans θ.mid_le)
    obtain ⟨x, hs, hx, hx'⟩ := d.tilt zh hb
    have he : pencil τ z (x + u) = f := by
      change D (x + u) = f
      rw [map_add]
      change D x + (L u : X) = _
      rw [e]
      exact sub_eq_iff_eq_add.mp hx.symm |>.symm
    refine ⟨_, ?_, he, ?_⟩
    · rw [mul_assoc, add_mul, one_mul]
      refine up.at_high.bound (st_down_cx (st_valid.cx.add hx' hu) θ.S_le_floor) ?_
      rw [← pencil, he]
      exact st_valid.cx.mono hf (le_add_of_nonneg_left (st_valid.cx.nonneg hx'))
    · have px : P x = 0 := Subtype.ext (Cx.ext fun w =>
        d.projects.kill (Cx.mem_subspace.mp hs w))
      rw [map_add, px, zero_add, fix]
  · exact ⟨M, fun hf =>
      ((st_valid.cx_op st_valid _).mpr d.proj_bound).2
        (st_down_cx hf (θ.read_le.trans θ.mid_le))⟩
  · intro x hx e p
    have h := fix ⟨x, d.eigen zh (mem_st_down_cx hx θ.floor_le) (sub_eq_zero.mp e)⟩
    exact congrArg Subtype.val (h.symm.trans p)
  · rw [injective_iff_map_eq_zero]
    refine ⟨fun inj x hx e => ?_, fun kill u hu => ?_⟩
    · exact congrArg Subtype.val (inj ⟨x, d.eigen zh hx e⟩ (Subtype.ext (sub_eq_zero.mpr e)))
    · exact Subtype.ext (kill _ (low u) (sub_eq_zero.mp (congrArg Subtype.val hu)))

theorem count_nil [Fast] [Cold] [Dichotomy] (v : τ.Venue h)
    (hz : exp (θ.frost * τ.P) < ‖z‖) :
    τ.Controls z (· = 0) ↔ Avoid (stGauge θ θ.floor) τ.A z := by
  have pos := (Real.exp_pos _).trans hz
  have hr := (lt_div_iff₀ v.pos).mpr ((Real.lt_log_iff_exp_lt pos).mpr hz)
  obtain ⟨W, P, L, d⟩ := reduction (z := z) v hr
    (by rw [div_mul_cancel₀ _ v.pos.ne', Real.exp_log pos])
  let := d.fd
  rw [← d.avoid, LinearMap.injective_iff_surjective]
  constructor
  · intro c u
    obtain ⟨x, _, hx, rfl, e⟩ := c _ (d.high u)
    rw [fault, map_zero, map_zero, add_zero] at e
    exact ⟨_, ((d.solve (d.high u) _).mp ⟨x, hx, e, rfl⟩).trans (d.fix u)⟩
  · intro hs y hy
    obtain ⟨_, e⟩ := hs (P y)
    obtain ⟨x, hx, he, _⟩ := (d.solve hy _).mpr e
    exact ⟨x, 0, hx, rfl, by rw [fault, map_zero, map_zero, add_zero]; exact he⟩

/-! ## The count -/

variable {E : Type} [AddCommGroup E] [Module ℝ E]

omit [Tracks] [StateAPI] in
theorem rank_nullity {F G : Type} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {K : Submodule ℝ G} {clears : Prop} (M : E × F →ₗ[ℝ] F)
    (φ : K →ₗ[ℝ] E × F) (hc : clears ↔ Function.Surjective M)
    (mem : ∀ x, M (φ x) = 0)
    (inj : ∀ x, φ x = 0 → x = 0)
    (onto : ∀ y, M y = 0 → ∃ x, φ x = y) :
    Count E K clears := by
  have hi := (injective_iff_map_eq_zero φ).mpr inj
  let e := LinearEquiv.ofBijective (φ.codRestrict M.ker mem)
    ⟨fun _ _ h => hi (congrArg Subtype.val h), fun y =>
      let ⟨x, hx⟩ := onto y y.property; ⟨x, Subtype.ext hx⟩⟩
  have h := M.finrank_range_add_finrank_ker
  rw [Module.finrank_prod, ← e.finrank_eq] at h
  have := M.range.finrank_le
  refine ⟨FiniteDimensional.of_injective φ hi, by omega, ?_⟩
  rw [hc, ← LinearMap.range_eq_top]
  constructor
  · intro he; rw [he, finrank_top] at h; omega
  · intro he; exact Submodule.eq_top_of_finrank_eq (by omega)

theorem count_wind [Fast] [Cold] [Dichotomy] [FiniteDimensional ℝ E]
    (v : τ.Venue h) (hz : τ.Pitch z)
    (C : E →ₗ[ℝ] Cx Page) (hc : ∀ a w, Page.Wrap (C a w)) :
    Count E (τ.windKernel z C) (τ.Controls z (· ∈ C.range)) := by
  -- Use the reduction, appending the control columns.
  obtain ⟨W, P, L, d⟩ : ∃ W P L, Reduction τ z W P L :=
    let ⟨_, hr, _, e⟩ := hz; reduction v hr e.ge
  let := d.fd
  let D := ((Drive.wind z).restrictScalars ℝ).comp C
  let B := ((Cx.map τ.kick).restrictScalars ℝ).comp D
  have hd (a w) : τ.Admit θ.high (D a w) := hz.admit (hc a) _ _
  have hb (a) : (hiG).mem (B a) :=
    st_valid.cx_mem.mpr ⟨v.admit_kick v.high (hd _ _), v.admit_kick v.high (hd _ _)⟩
  let M := L.comp (LinearMap.snd ℝ E W) - (P.comp B).comp (LinearMap.fst ..)
  have ff (x a y) :
      τ.fault z x (Drive.wind z (C a)) = y ↔ pencil τ z x = y + B a := by
    rw [fault, ← sub_sub, sub_eq_iff_eq_add]
    rfl
  have lift {y} (hy : (hiG).mem y) (a u) :
      (∃ x, (midG).mem x ∧ τ.fault z x (Drive.wind z (C a)) = y ∧ P x = u) ↔
        M (a, u) = P y := by
    simp only [ff]
    rw [d.solve (st_valid.cx.add_mem hy (hb a)), map_add, ← sub_eq_iff_eq_add]
    rfl
  have lift0 (a u) := (lift st_valid.cx.zero_mem a u).trans (by rw [map_zero] : M (a, u) = P 0 ↔ _)
  let phi := (LinearMap.prodMap LinearMap.id
    (P.comp (τ.datum.restrictScalars ℝ))).domRestrict (τ.windKernel z C)
  apply rank_nullity M phi
  · constructor
    · intro c y
      obtain ⟨x, _, hx, ⟨a, rfl⟩, e⟩ := c _ (d.high y)
      exact ⟨_, ((lift (d.high y) a _).mp ⟨x, hx, e, rfl⟩).trans (d.fix y)⟩
    · intro surj y hy
      obtain ⟨⟨a, u⟩, e⟩ := surj (P y)
      obtain ⟨x, hx, eq, _⟩ := (lift hy a u).mpr e
      exact ⟨x, C a, hx, ⟨_, rfl⟩, eq⟩
  · rintro ⟨⟨a, s⟩, hm⟩
    have he := (mem_windKernel.mp hm).echo
    exact (lift0 a (P (τ.datum s))).mp
      ⟨_, he.mid, he.fault v (fun w => (hd a w).spool), rfl⟩
  · rintro ⟨⟨a, s⟩, hm⟩ e
    have eq : a = 0 := congrArg Prod.fst e
    subst a
    refine Subtype.ext (Prod.ext rfl ?_)
    have he : τ.Echo z (D 0) s := (mem_windKernel.mp hm).echo
    rw [map_zero] at he
    change s = 0
    refine he.unique Echo.zero v hz.ne (fun _ => Spool.zero) ?_
    rw [map_zero]
    refine d.unique he.mid ?_ (congrArg Prod.snd e)
    have hf := he.fault v (fun _ => Spool.zero)
    rwa [fault, map_zero, add_zero] at hf
  · rintro ⟨a, u⟩ e
    obtain ⟨x, hx, hf, rfl⟩ := (lift0 a u).mpr e
    obtain ⟨s, he, rfl⟩ := v.echo hz.ne (Twists.wind _ hz.ne _)
      (fun w => (hd a w).down θ.mid_le) hx hf
    exact ⟨⟨(a, s), mem_windKernel.mpr he⟩, rfl⟩

/-! ## Real version -/

def kernelEquiv (τ : Take θ) (C : E →ₗ[ℝ] Page) :
    τ.windKernel 1 (ccol C) ≃ₗ[ℝ] Cx (τ.loopKernel C) where
  toFun x := Cx.ofLinear ((x.val.1.toLinear.prod x.val.2.toLinear).codRestrict _
    (fun w => mem_loopKernel.mpr ((mem_windKernel.mp x.property).loop w)))
  invFun y :=
    let a := Cx.map (τ.loopKernel C).subtype y
    ⟨(Cx.map (LinearMap.fst ..) a, Cx.map (LinearMap.snd ..) a),
      mem_windKernel.mpr (wind_one.mpr (fun w => mem_loopKernel.mp (y w).property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Tracks] [StateAPI] in
theorem count_half [FiniteDimensional ℝ E] {F G : Type}
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    {K : Submodule ℝ F} {J : Submodule ℝ G} {clears : Prop}
    (e : K ≃ₗ[ℝ] Cx J) (hc : Count (Cx E) K clears) :
    Count E J clears := by
  let := hc.fd
  let d := e.trans Cx.pairEquiv
  let : FiniteDimensional ℝ J :=
    FiniteDimensional.of_surjective ((LinearMap.fst ..).comp d.toLinearMap)
      (show Function.Surjective _ from fun y =>
        let ⟨x, hx⟩ := d.surjective (y, 0); ⟨x, congrArg Prod.fst hx⟩)
  obtain ⟨_, h, h'⟩ := hc
  rw [d.finrank_eq, Cx.pairEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod] at h h'
  exact ⟨inferInstance, by omega, h'.trans (by omega)⟩

/-! ## Estimate of distance to kernel -/

omit [Tracks] [StateAPI] in
theorem split_endo (A : Module.End ℝ E) :
    ∃ Q : Module.End ℝ E, ∀ x, A (Q (A x)) = A x := by
  obtain ⟨S, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨Q, rfl⟩ := S.exists_extend
  exact ⟨Q, fun x => congrArg Subtype.val (LinearMap.congr_fun hs (A.rangeRestrict x))⟩

theorem distance_bound [Fast] [Cold] [Dichotomy] (v : τ.Venue h)
    (hz : exp (θ.frost * τ.P) < ‖z‖) :
    ∃ M, ∀ x, (midG).mem x → ∀ c, hiG (pencil τ z x) c →
      ∃ y, z • y = Cx.map τ.A y ∧ midG (x - y) (M * c) := by
  have pos := (Real.exp_pos _).trans hz
  have hr := (lt_div_iff₀ v.pos).mpr ((Real.lt_log_iff_exp_lt pos).mpr hz)
  obtain ⟨W, P, L, d⟩ := reduction (z := z) v hr
    (by rw [div_mul_cancel₀ _ v.pos.ne', Real.exp_log pos])
  let := d.fd
  let p := (botG).pull (fun w : W => w.val)
  have hp : p.Valid := st_valid.cx.pull (fun _ _ => rfl) (fun _ _ => rfl)
  have hs : p.Separated := fun _ h => Subtype.ext (st_valid.cx_separated st_sep h)
  obtain ⟨Q, he⟩ := split_endo L
  obtain ⟨K, hk⟩ := hp.finite_bound hs hp Q
    (fun _ _ => mem_st_down_cx (d.high _) (θ.floor_le.trans θ.mid_le))
  obtain ⟨B, hb⟩ := d.bound
  obtain ⟨M, h⟩ := d.lift
  refine ⟨M * max 1 (K * B), fun x hx c hf => ?_⟩
  have hc := st_valid.cx.nonneg hf
  have hu := hk.2 (show p _ _ from hb hf)
  have ht : L (Q (P (pencil τ z x))) = P (pencil τ z x) := d.apply hx ▸ he (P x)
  rw [← mul_assoc] at hu
  have hfu := hp.mono hu (mul_le_mul_of_nonneg_right (le_max_right 1 _) hc)
  obtain ⟨x', hx', he', _⟩ :=
    h (st_valid.cx.mono hf (le_mul_of_one_le_left hc (le_max_left ..))) hfu ht
  refine ⟨x - x', ?_, by rw [sub_sub_cancel, mul_assoc]; exact hx'⟩
  rw [smul_sub, map_sub, sub_eq_sub_iff_sub_eq_sub]
  exact he'.symm

public theorem mkPin [Fast] [Cold] [Dichotomy] : PinAPI where
  distance := fun v _ hz => distance_bound v hz
  controls_zero := fun v _ hz => count_nil v hz
  wind := fun v _ hz _ _ _ _ C hc => count_wind v hz C hc
  loop := fun v _ _ _ _ C hc => count_half (kernelEquiv _ C)
    (count_wind v v.one_pitch (ccol C) (fun a w => hc (a w)))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Take.mkPin

end Pinning

namespace Curve

/-! ## Turning the multiplier

Perturbations here are on the unit circle (or stationary).
The footprint of a fixed column is fixed. Its two-sided drive
varies continuously with the multiplier due to using positive
growth in the tape norm.
-/

structure Turns (z : ℂ) (y : Hy ℂ) : Prop where
  near : ‖y - z‖ ≺₀ 1
  unit : Ev (y = z ∨ ‖y‖ = 1 ∧ ‖z‖ = 1)

variable {τ : Take θ} {z : ℂ} {y : Hy ℂ}

theorem Turns.const (z : ℂ) : Turns z z :=
  ⟨by simp only [sub_self, norm_zero]; exact .zero, .of_forall (.inl rfl)⟩

theorem Turns.norm (t : Turns z y) : Ev (‖y‖ = ‖z‖) :=
  t.unit.mono fun h => h.elim (congrArg _) (fun h => h.1.trans h.2.symm)

theorem Turns.pitch (t : Turns z y) (hz : τ.Pitch z) : Ev (τ.Pitch y) :=
  let ⟨_, h, h', e⟩ := hz
  t.norm.mono fun he => ⟨_, h, h', he.trans e⟩

theorem zpow_sub {a : ℂ} (h : a = z ∨ ‖a‖ = 1 ∧ ‖z‖ = 1) (n : ℤ) :
    ‖a ^ n - z ^ n‖ ≤ |(n : ℝ)| * ‖a - z‖ := by
  obtain rfl | ⟨ha, hz⟩ := h
  · simp
  have pow (k : ℕ) : ‖a ^ k - z ^ k‖ ≤ k * ‖a - z‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (z ^ k * a) _).trans ?_
      rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_pow, hz, ha, mul_one, one_pow, one_mul]
      exact add_le_add ih le_rfl
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using pow k
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← dist_eq_norm_sub,
      dist_inv_inv₀, norm_pow, norm_pow, ha, hz]
    · simpa [dist_eq_norm_sub] using pow k
    · exact norm_pos_iff.mp (by simp [ha])
    · exact norm_pos_iff.mp (by simp [hz])

theorem Turns.tiny [Tracks] (t : Turns z y) (v : τ.Ready)
    {R j : ℝ} {T : Set ℝ} {p : Cx Page}
    (hp : (Page.ink (θ.S ^ 4) R).cx.mem p) :
    Drive.wind y p - Drive.wind z p ≺₀g[(τ.vol j T R).cx] 1 := by
  obtain ⟨c, hp⟩ := hp
  have ink := Page.ink_valid (θ.S ^ 4) R
  have hc := ink.cx.nonneg hp
  let G := θ.gain * τ.P
  have hg : 0 < G := mul_pos (by unfold Turf.gain; upar at v.valid.tower) v.pos
  refine ⟨‖y - z‖ * (c / G), ?_, Budget.little_base.mpr ?_⟩
  · filter_upwards [t.unit] with i h
    refine vol_valid.cx_unit_iff.mpr fun w hw => ?_
    rw [Cx.sub_apply, Drive.wind_apply, Drive.wind_apply, ← map_sub]
    apply volume_signal
    intro n
    rw [Pi.sub_apply, ← map_sub, ← mul_sub]
    have hb : G * |(n : ℝ)| ≤ exp (θ.gain * |n * τ.P|) := by
      rw [abs_mul, abs_of_pos v.pos, mul_comm _ τ.P, ← mul_assoc]
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    refine ink.mono (hp.2 ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (zpow_sub h n)))) ?_
    replace hb := (le_div_iff₀' hg).mpr hb
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) hc)
    exact le_of_eq (by ring)
  · simpa using t.near.mul_bound (.const (c / G))

theorem tiny_output {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {p : Gauge E} {q : Gauge F}
    (hp : p.Valid) (hq : q.Valid)
    (A : E →ₗ[ℝ] F) (B : Hy (E →ₗ[ℝ] F))
    (ha : (p.op q).mem A)
    (hn : (fun x => B x - A x) ≺₀g[p.op q] 1)
    {x : Cx E} (hx : p.cx.mem x) {u : Hy (Cx E)} (hu : u - x ≺₀g[p.cx] 1) :
    Cx.map B u - Cx.map A x ≺₀g[q.cx] 1 := by
  obtain ⟨_, ha⟩ := ha
  have bd : (fun x => Cx.map A x) ≲g[p.cx.op q.cx] 1 :=
    (hp.cx.op hq.cx).bound_const ⟨_, (hp.cx_op hq _).mpr ha⟩
  have bu : u ≲g[p.cx] 1 := by
    simpa only [sub_add_cancel] using hp.cx.evValid.add hu.bound (hp.cx.bound_const hx)
  have nd : (fun x => Cx.map B x - Cx.map A x) ≺₀g[p.cx.op q.cx] 1 :=
    hn.map (.of_forall fun _ => (hp.cx_op hq (B - A)).mpr)
  simpa only [one_mul, map_sub, sub_add_sub_cancel] using
    hq.cx.evValid.add (nd.apply bu) (bd.apply_right hu)

local notation "auxL" => θ.high + 10
local notation "auxG" => Gauge.cx (stGauge θ auxL)

variable {σ : Hy (Take θ)}

section Change

variable [Tracks] [StateAPI]

/-- Fault of a fixed trial column varies little at high level. -/
theorem change (l : τ.Limit σ) (t : Turns z y) (hz : τ.Pitch z)
    {x : X} (hx : (auxG).mem x) {p : Cx Page} (hp : ∀ w, Page.Wrap (p w)) :
    σ.fault y x (Drive.wind y p) - τ.fault z x (Drive.wind z p) ≺₀g[hiG] 1 := by
  have hj : θ.Level θ.roof auxL := by
    unfold Turf.Level Turf.high
    upar at l.ready.valid.tower
  have le : θ.high ≤ (auxL) := le_add_of_nonneg_right (by norm_num)
  have k : (auxL) - 10 = θ.high := add_sub_cancel_right ..
  obtain ⟨_, hR, _, hc⟩ := Page.wrap_cx hp (θ.S ^ 4)
  have hu : (y - z) • x ≺₀g[hiG] 1 := by
    obtain ⟨a, ha⟩ := mem_st_down_cx hx le
    refine ⟨_, .of_forall (st_valid.cx_smul _ ha), Budget.little_base.mpr ?_⟩
    simpa using t.near.mul_bound (.const a)
  unfold fault
  simp only [sub_sub_sub_comm _ _ (z • x), add_sub_add_comm, ← sub_smul]
  refine st_valid.cx.evValid.sub hu (st_valid.cx.evValid.add ?_ ?_)
  · obtain ⟨M, hb⟩ := l.ready.A_bound hj
    refine tiny_output st_valid st_valid τ.A σ.A ?_ ?_ hx ?_
    · exact ⟨M, hb.1, fun _ _ hy => st_down (hb.2 hy) le⟩
    · simpa only [k] using l.close.A_bound (l.ready.priced _) l.priced hj
    · simp only [sub_self]; exact st_valid.cx.evValid.zero
  · obtain ⟨M, hb⟩ := l.ready.kick_bound hj hR
    refine tiny_output (vol_valid (j := auxL)) st_valid τ.kick σ.kick ?_ ?_
      ⟨_, hz.vol hc τ.slab⟩ (t.tiny l.ready ⟨_, hc⟩)
    · exact ⟨M, hb.1, fun _ _ hy => st_down (hb.2 hy) le⟩
    · simpa only [k] using l.close.kick_bound (l.ready.priced _) l.priced hj hR

end Change

/-! ## Trial columns

To solve uniformly it's enough to exhibit finitely many *faults* (state
plus controls) projecting onto a well-conditioned basis of the slow
space. In particular the **states going into the trials need not be
in the slow space**. Thus they needn't move as we continue.
-/

section Trials

variable {E : Type} [AddCommGroup E] [Module ℝ E]

variable [Tracks] {g : ℝ} {n : ℕ}

abbrev piSlow (τ : Take θ) (g : ℝ) := Cx.map (τ.proj g)

abbrev SplitAt (τ : Take θ) (g M : ℝ) :=
  Split (stGauge θ θ.floor) (stGauge θ θ.readLevel) τ.A (g * τ.P) M

abbrev dim (τ : Take θ) (g : ℝ) :=
  Module.finrank ℝ (Cx.subspace (τ.Un g))

def trial (τ : Take θ) (z : ℂ) (L : E →ₗ[ℝ] X)
    (C : E →ₗ[ℝ] Cx Page) : E →ₗ[ℝ] X :=
  z • L - (((Cx.map τ.A).restrictScalars ℝ).comp L +
    (((Cx.map τ.kick).comp (Drive.wind z)).restrictScalars ℝ).comp C)

abbrev projected (τ : Take θ) (g : ℝ) (z : ℂ) (L : E →ₗ[ℝ] X)
    (C : E →ₗ[ℝ] Cx Page) : E →ₗ[ℝ] X :=
  ((piSlow τ g).restrictScalars ℝ).comp (trial τ z L C)

variable [StateAPI] {M K : ℝ}

theorem pi_bound (h : SplitAt τ g M) :
    (hiG).op botG (piSlow τ g) M :=
  ⟨h.nonneg, fun _ _ hf =>
    ((st_valid.cx_op st_valid _).mpr h.proj_bound).2
      (st_down_cx hf (θ.read_le.trans θ.mid_le))⟩

theorem stable_solve (sp : SplitAt τ g M)
    (hz : exp (g * τ.P) ≤ ‖z‖) (rise : τ.Rise z θ.high θ.mid K)
    {f : X} {c} (hf : hiG f c) (he : piSlow τ g f = 0) :
    ∃ x : X, z • x - Cx.map τ.A x = f ∧ midG x (K * (M + 1) * c) := by
  obtain ⟨x, _, h, hx⟩ := sp.tilt hz (st_down_cx hf (θ.read_le.trans θ.mid_le))
  change _ = f - piSlow τ g f at h
  rw [he, sub_zero] at h
  refine ⟨x, h, ?_⟩
  rw [mul_assoc, add_mul, one_mul]
  apply rise.bound
  · exact st_valid.cx.mono (st_down_cx hx θ.S_le_floor)
      (le_add_of_nonneg_right (st_valid.cx.nonneg hf))
  · rw [h]
    exact st_valid.cx.mono hf (le_add_of_nonneg_left (st_valid.cx.nonneg hx))

theorem project_solve (sp : SplitAt τ g M) (hd : dim τ g = n)
    (F : V n →ₗ[ℝ] X)
    (lower : (botG).Lower (((piSlow τ g).restrictScalars ℝ).comp F) K)
    {f : X} {c} (hf : hiG f c) :
    ∃ a : V n, ‖a‖ ≤ K * M * c ∧ piSlow τ g (f - F a) = 0 := by
  let : FiniteDimensional ℝ (τ.Un g) := sp.fd
  let W := Cx.subspace (τ.Un g)
  let : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ W
  let P := ((piSlow τ g).codRestrict W (fun _ _ => sp.projects.mem _)).restrictScalars ℝ
  have inj : Function.Injective (P.comp F) := fun _ _ h =>
    lower.injective st_valid.cx (congrArg Subtype.val h)
  have he : Module.finrank ℝ (V n) = Module.finrank ℝ W := by
    rw [Module.finrank_pi, Fintype.card_fin]
    exact hd.symm
  obtain ⟨a, ha⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp inj (P f)
  have he : piSlow τ g (F a) = piSlow τ g f := congrArg Subtype.val ha
  refine ⟨a, ?_, by rw [map_sub, he, sub_self]⟩
  rw [mul_assoc]
  apply lower.bound
  change botG (piSlow τ g (F a)) _
  rw [he]
  exact (pi_bound sp).2 hf

/-- Cost of solving from a trial set: splitting cost M, rise K,
trial states cost B, fault cost D, lower bound constant J. -/
def fee (M K B D J : ℝ) : ℝ :=
  max (K * (M + 1) * (1 + D * (J * M)) + B * (J * M)) (J * M)

/-- Project to solve for trial coefficients; pay for the remaining
fault (zero projection) by the stable solver. -/
theorem sufficient (sp : SplitAt τ g M)
    (hz : exp (g * τ.P) ≤ ‖z‖) (rise : τ.Rise z θ.high θ.mid K)
    (hd : dim τ g = n) {B D J : ℝ}
    {L : V n →ₗ[ℝ] X} {C : V n →ₗ[ℝ] Cx Page}
    (hL : Gauge.ofNorm.op midG L B)
    (hF : Gauge.ofNorm.op hiG (trial τ z L C) D)
    (lower : (botG).Lower (projected τ g z L C) J) :
    τ.Score z C Gauge.ofNorm (fee M K B D J) := by
  refine ⟨?_⟩
  intro f c hf
  have hc := st_valid.cx.nonneg hf
  obtain ⟨a, ha, he⟩ := project_solve sp hd _ lower hf
  obtain ⟨x, eq, hx⟩ := stable_solve sp hz rise (st_valid.cx.sub hf (hF.2 ha)) he
  refine ⟨x + L a, a, st_valid.cx.mono (st_valid.cx.add hx (hL.2 ha)) ?_,
    ha.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hc), ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) hc)
    exact le_of_eq (by simp only [add_mul, mul_assoc, one_mul])
  · rw [fault, smul_add, map_add, add_assoc, add_sub_add_comm, eq]
    exact sub_add_cancel _ (trial τ z L C a)

variable [Fast]

theorem fresh (v : τ.Ready) (hg : θ.frost < g) (hz : τ.Pitch z)
    {C : E →ₗ[ℝ] Cx Page} (hw : ∀ a w, Page.Wrap (C a w))
    (hc : τ.Controls z (· ∈ C.range))
    {f : X} (hf : f ∈ Cx.subspace (τ.Un g)) :
    ∃ x a, (auxG).mem x ∧ τ.fault z x (Drive.wind z (C a)) = f := by
  obtain ⟨x, _, hx, ⟨a, rfl⟩, e⟩ := hc _ (v.un_high hg hf)
  refine ⟨x, a, ?_, e⟩
  let j := θ.S + 100
  have hj : θ.Level θ.roof j := by unfold Turf.Level j; upar at v.valid.tower
  have le : j ≤ θ.roof - (0.01 : ℝ) := by unfold j; upar at v.valid.tower
  have ff (w) := mem_st_down (v.un_up hg (Cx.mem_subspace.mp hf w)) le
  have fk (w) := v.admit_kick hj (hz.admit (hw a) j w)
  obtain ⟨_, hr, _, h⟩ := hz
  obtain ⟨_, up⟩ := v.rise hr h.ge j (by unfold j; omega) (by exact_mod_cast hj.2)
  refine mem_st_down_cx (up.mem (mem_st_down_cx hx θ.S_le_mid) ?_)
    (by unfold Turf.high j; upar at v.valid.tower)
  rw [fault, ← sub_sub, sub_eq_iff_eq_add] at e
  rw [e]
  exact st_valid.cx.add_mem (st_valid.cx_mem.mpr ⟨ff _, ff _⟩) (st_valid.cx_mem.mpr ⟨fk _, fk _⟩)

theorem initial (v : τ.Ready) (hg : θ.frost < g) (sp : SplitAt τ g M)
    (hd : dim τ g = n) (hz : τ.Pitch z)
    {C : E →ₗ[ℝ] Cx Page} (hw : ∀ a w, Page.Wrap (C a w))
    (hc : τ.Controls z (· ∈ C.range)) :
    ∃ (L : V n →ₗ[ℝ] X) (U : V n →ₗ[ℝ] E), (∀ a, (auxG).mem (L a)) ∧
      Function.Injective (trial τ z L (C.comp U)) ∧
      ∀ a, trial τ z L (C.comp U) a ∈ Cx.subspace (τ.Un g) := by
  -- Lift a basis through the fault map.
  let D : Submodule ℝ X := (show (auxG).Valid from st_valid.cx).dom
  let b := D.subtype.comp (LinearMap.fst ℝ D E)
  let c := LinearMap.snd ℝ D E
  let F := trial τ z b (C.comp c)
  let : FiniteDimensional ℝ (τ.Un g) := sp.fd
  let W := Cx.subspace (τ.Un g)
  let : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ W
  let e : V n ≃ₗ[ℝ] W := (Module.finBasisOfFinrankEq ℝ W hd).equivFun.symm
  let i := (W.subtype.restrictScalars ℝ).comp e.toLinearMap
  have hr (a) : i a ∈ F.range :=
    let ⟨x, r, hx, he⟩ := fresh v hg hz hw hc (e a).property
    ⟨(⟨x, hx⟩, r), he⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property F.rangeRestrict
    (i.codRestrict _ hr) (LinearMap.range_eq_top.mp F.range_rangeRestrict)
  refine ⟨b.comp h, c.comp h, fun a => (h a).1.property, ?_⟩
  have he : trial τ z (b.comp h) (C.comp (c.comp h)) = i :=
    LinearMap.ext fun a => congrArg Subtype.val (LinearMap.congr_fun hh a)
  rw [he]
  exact ⟨fun _ _ h => e.injective (Subtype.ext h), fun a => (e a).property⟩

end Trials

/-! ## Continue a set of trials -/

variable [Tracks] {g : ℝ} {n : ℕ}

theorem dim_eq (τ : Take θ) (g : ℝ) [FiniteDimensional ℝ (τ.Un g)] :
    dim τ g = Module.finrank ℝ (τ.Un g) + Module.finrank ℝ (τ.Un g) := by
  let e := (Cx.subspaceEquiv (τ.Un g)).restrictScalars ℝ
  rw [dim, ← e.finrank_eq, Cx.pairEquiv.finrank_eq, Module.finrank_prod]

abbrev SplitCont (τ : Take θ) (σ : Hy (Take θ)) (g : ℝ) :=
  SplitLimit (stGauge θ θ.floor) (stGauge θ θ.readLevel) τ.A (g * τ.P) σ.A (g * σ.P)

theorem dim_cont {M} (sp : SplitAt τ g M) (c : SplitCont τ σ g) :
    Ev (dim σ g = dim τ g) := by
  obtain ⟨_, h⟩ := c.bound
  filter_upwards [c.rank, h] with i e h
  let : FiniteDimensional ℝ (τ.Un g) := sp.fd
  let : FiniteDimensional ℝ (σ.Un g) := h.fd
  rw [dim_eq, dim_eq]
  exact congrArg (fun x => x + x) e

variable [StateAPI]

theorem pi_near (c : SplitCont τ σ g) {x : X} (hx : (hiG).mem x)
    {f : Hy X} (hf : f - x ≺₀g[hiG] 1) :
    piSlow σ g f - piSlow τ g x ≺₀g[botG] 1 := by
  obtain ⟨M, h⟩ := c.bound
  have hb : (fun u => piSlow σ g u) ≲g[(hiG).op botG] 1 :=
    ⟨M, h.mono (fun sp => pi_bound sp), .const _⟩
  have hn : piSlow σ g x - piSlow τ g x ≺₀g[botG] 1 := by
    rw [← st_valid.cx.tendsto_uf_iff, st_valid.cx_tendsto,
      st_valid.tendsto_uf_iff, st_valid.tendsto_uf_iff]
    obtain ⟨xr, xi⟩ := st_valid.cx_mem.mp
      (mem_st_down_cx hx (θ.read_le.trans θ.mid_le))
    exact ⟨c.proj_near xr, c.proj_near xi⟩
  have h' := hb.apply_right hf
  simp only [map_sub, one_mul] at h'
  simpa only [sub_add_sub_cancel] using st_valid.cx.evValid.add h' hn

section Persist

variable [Fast]

theorem uniform_rise (l : τ.Limit σ) (hg : θ.frost < g)
    (hy : Ev (exp (g * σ.P) ≤ ‖y‖)) :
    ∃ K : ℝ, Ev (σ.Rise y θ.high θ.mid K) := by
  obtain ⟨_, _, hb, h⟩ := l.priced.ice
  obtain ⟨M, hb⟩ := bound_one_iff.mp (Budget.bound_base.mp hb)
  refine ⟨rayCost θ τ.P g M * (1 + M), ?_⟩
  filter_upwards [hb, h, hy, l.priced.venue, l.priced.period] with i hb h hy v e
  rw [← e]
  exact ((h.mono ((le_abs_self _).trans hb)).rise v hg hy (θ.S + 80) (by omega)
    (by upar at v.valid.tower)).at_high

variable [Cold] [Dichotomy]

/-- The same trials continue to work: see their projected independence
by the convergence of projected columns to the originals in the low
gauge, then use persistence of rank. -/
theorem persist (l : τ.Limit σ) (hg : θ.frost < g)
    {M} (sp : SplitAt τ g M) (hd : dim τ g = n)
    (hz : τ.Pitch z) (hr : exp (g * τ.P) ≤ ‖z‖) (t : Turns z y)
    {L : V n →ₗ[ℝ] X} {C : V n →ₗ[ℝ] Cx Page}
    (hw : ∀ a w, Page.Wrap (C a w)) (hL : ∀ a, (auxG).mem (L a))
    (hi : Function.Injective (trial τ z L C))
    (hu : ∀ a, trial τ z L C a ∈ Cx.subspace (τ.Un g)) :
    ∃ K : ℝ, Ev (σ.Score y C Gauge.ofNorm K) := by
  have c : SplitCont τ σ g := l.split hg sp.gap
    (by simp only [sub_self]; exact .zero)
  have high (a) := l.ready.un_high hg (hu a)
  have near (a) : trial σ y L C a - trial τ z L C a ≺₀g[hiG] 1 :=
    change l t hz (hL a) (hw a)
  have pn (a) : projected σ g y L C a - trial τ z L C a ≺₀g[botG] 1 := by
    have h := pi_near c (high a) (near a)
    have e : piSlow τ g (trial τ z L C a) = trial τ z L C a :=
      Cx.ext fun w => sp.projects.fixes (Cx.mem_subspace.mp (hu a) w)
    simp only [e] at h
    exact h
  obtain ⟨J, lower⟩ := st_valid.cx.finite_stability
    (st_valid.cx_separated st_sep) hi pn
  obtain ⟨B, hB⟩ := st_valid.cx.finite_upper L (fun a =>
    mem_st_down_cx (hL a) (θ.mid_le.trans (le_add_of_nonneg_right (by norm_num))))
  have hb (a) : trial σ y L C a ≲g[hiG] 1 := by
    simpa only [sub_add_cancel] using st_valid.cx.evValid.add (near a).bound
      (st_valid.cx.bound_const (high a))
  obtain ⟨D, _, hD⟩ := (Gauge.ofNorm_valid.op st_valid.cx).evValid.bound_one.mp
    (Gauge.finite_uniform (trial σ y L C) st_valid.cx.evValid hb)
  have hy : Ev (exp (g * σ.P) ≤ ‖y‖) := by
    filter_upwards [l.priced.period, t.norm] with i e h
    rwa [e, h]
  obtain ⟨K, hK⟩ := uniform_rise l hg hy
  obtain ⟨N, hN⟩ := c.bound
  refine ⟨fee N K B D J, ?_⟩
  filter_upwards [hy, hK, hN, hD, lower, dim_cont sp c] with i hy kr sp d lo e
  exact sufficient sp hy kr (e.trans hd) hB d lo

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {C : E →ₗ[ℝ] Cx Page}

/-- Extract a finite set of columns that works even under perturbation. -/
theorem extract (v : τ.Ready) (hz : τ.Pitch z)
    (hw : ∀ a w, Page.Wrap (C a w))
    (hc : τ.Controls z (· ∈ C.range)) :
    ∃ n, ∃ U : V n →ₗ[ℝ] E,
      ∀ {σ}, τ.Limit σ → ∀ {y}, Turns z y →
        ∃ K : ℝ, Ev (σ.Score y (C.comp U) Gauge.ofNorm K) := by
  obtain ⟨g, hg, gap, hr⟩ : ∃ g, θ.frost < g ∧ τ.Separated g ∧ exp (g * τ.P) ≤ ‖z‖ :=
    let ⟨_, hz, _, e⟩ := hz
    let ⟨_, _, hg, a, b, gap, _⟩ := v.gaps le_rfl hz
    ⟨_, hg, gap, e ▸ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (a.trans b).le v.pos.le)⟩
  obtain ⟨_, sp⟩ := v.split hg gap
  obtain ⟨_, U, hL, hi, hu⟩ := initial v hg sp rfl hz hw hc
  exact ⟨_, U, fun l _ t => persist l hg sp rfl hz hr t (fun a => hw (U a)) hL hi hu⟩

theorem score (l : τ.Limit σ) (hz : τ.Pitch z) (t : Turns z y)
    (hw : ∀ a w, Page.Wrap (C a w))
    (hc : τ.Controls z (· ∈ C.range))
    {q : Gauge E} (hq : q.Valid) (hf : ∀ a, q.mem a) :
    ∃ M : ℝ, Ev (σ.Score y C q M) := by
  obtain ⟨_, U, h⟩ := extract l.ready hz hw hc
  obtain ⟨K, hk⟩ := h l t
  obtain ⟨B, hb⟩ := hq.finite_upper U (fun _ => hf _)
  refine ⟨max K (B * K), ?_⟩
  filter_upwards [hk] with i hk
  refine ⟨?_⟩
  intro f c hf
  have hc := st_valid.cx.nonneg hf
  obtain ⟨x, a, hx, ha, he⟩ := hk.solve hf
  refine ⟨x, U a, st_valid.cx.mono hx
    (mul_le_mul_of_nonneg_right (le_max_left ..) hc), hq.mono (hb.2 ha) ?_, he⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hc

end Persist

/-! ## Uniformize on the circle -/

open scoped Topology

omit [Tracks] [StateAPI] in
theorem compact_unit : IsCompact {z : ℂ | ‖z‖ = 1} := by
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

omit [Tracks] [StateAPI] in
theorem turns_unit (hz : ‖z‖ = 1) (hy : Ev (‖y‖ = 1))
    (h : Near (𝓝 z) y) : Turns z y :=
  ⟨little_iff_isLittleO.mpr ((Asymptotics.isLittleO_one_iff ℝ).mpr
    (tendsto_iff_norm_sub_tendsto_zero.mp h)), hy.mono (fun he => .inr ⟨he, hz⟩)⟩

section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {C : E →ₗ[ℝ] Cx Page} {q : Gauge E}

theorem score_mono (hq : q.Valid) {M N} (h : τ.Score z C q M) (hle : M ≤ N) :
    τ.Score z C q N := by
  refine ⟨?_⟩
  intro f c hf
  obtain ⟨x, a, hx, ha, e⟩ := h.solve hf
  have le := mul_le_mul_of_nonneg_right hle (st_valid.cx.nonneg hf)
  exact ⟨x, a, st_valid.cx.mono hx le, hq.mono ha le, e⟩

theorem unit_score [Fast] [Cold] [Dichotomy]
    (l : τ.Limit σ)
    (hw : ∀ a w, Page.Wrap (C a w))
    (hc : ∀ z : ℂ, ‖z‖ = 1 → τ.Controls z (· ∈ C.range))
    (hq : q.Valid) (hf : ∀ a, q.mem a) :
    ∃ M : ℝ, Ev (∀ z : ℂ, ‖z‖ = 1 → σ.Score z C q M) := by
  suffices ∃ n : ℕ, Ev (∀ z : ℂ, ‖z‖ = 1 → σ.Score z C q n) from
    let ⟨_, h⟩ := this; ⟨_, h⟩
  apply uniformize (fun n z => ‖z‖ = 1 → σ.Score z C q n)
  · exact .of_forall fun _ _ _ le h hz => score_mono hq (h hz) (Nat.cast_le.mpr le)
  intro y
  by_cases hy : Ev (‖y‖ = 1)
  · obtain ⟨z, hz, near⟩ := isCompact_iff_ultrafilter_le_nhds.mp compact_unit
      (ultra.map @y) (Filter.le_principal_iff.mpr hy)
    obtain ⟨K, hk⟩ := score l (l.ready.pitch hz) (turns_unit hz hy near) hw (hc z hz) hq hf
    obtain ⟨n, hn⟩ := exists_nat_gt K
    exact ⟨n, ev_imp.mpr fun _ => hk.mono fun h => score_mono hq h hn.le⟩
  · exact ⟨0, ev_imp.mpr fun h => (hy h).elim⟩

end

/-! ## Finite menus -/

theorem finite_menu [Fast] [Cold] [Dichotomy] (v : τ.Ready)
    {E : Type} [AddCommGroup E] [Module ℝ E] {C : E →ₗ[ℝ] Cx Page}
    (hw : ∀ a w, Page.Wrap (C a w))
    (hc : ∀ z : ℂ, ‖z‖ = 1 → τ.Controls z (· ∈ C.range)) :
    ∃ J : Submodule ℝ E, FiniteDimensional ℝ J ∧
      ∀ z : ℂ, ‖z‖ = 1 → τ.Controls z (· ∈ C '' ↑J) := by
  let I := {J : Submodule ℝ E // FiniteDimensional ℝ J}
  let : Nonempty I := ⟨⟨⊥, inferInstance⟩⟩
  let D (i : I) := interior {z | ‖z‖ = 1 → τ.Controls z (· ∈ C '' ↑i.val)}
  have mono {i j : I} (h : i.val ≤ j.val) : D i ⊆ D j :=
    interior_mono (fun _ hx hz => (hx hz).mono fun _ hy => image_mono h hy)
  have dir : Directed (· ⊆ ·) D := fun i j =>
    letI := i.property
    letI := j.property
    ⟨⟨i.val ⊔ j.val, inferInstance⟩, mono le_sup_left, mono le_sup_right⟩
  have cover : {z : ℂ | ‖z‖ = 1} ⊆ ⋃ i, D i := by
    intro z hz
    obtain ⟨_, U, h⟩ := extract v (v.pitch hz) hw (hc z hz)
    refine mem_iUnion.mpr ⟨⟨U.range, inferInstance⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
    apply eventually_iff_near.mpr
    intro y hy
    apply ev_imp.mpr
    intro h1
    obtain ⟨_, hs⟩ := h v.limit (turns_unit hz h1 hy)
    exact hs.mono fun s => s.controls.mono fun _ ⟨a, he⟩ => ⟨_, ⟨a, rfl⟩, he⟩
  obtain ⟨i, hi⟩ := compact_unit.elim_directed_cover D (fun _ => isOpen_interior) cover dir
  exact ⟨i.val, i.property, fun _ hz => interior_subset (hi hz) hz⟩

section Footprint

omit [Tracks] [StateAPI]

open Filter

theorem footprint {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (B : ℝ → Set (V 3)) (C : E →ₗ[ℝ] Page)
    (h : ∀ a, ∀ᶠ R in atTop, C a ∈ Page.supported (B R)) :
    ∀ᶠ R in atTop, ∀ a, C a ∈ Page.supported (B R) := by
  let b := Module.finBasis ℝ E
  filter_upwards [eventually_all.mpr (fun i => h (b i))] with R h
  intro a
  rw [← b.sum_repr a, map_sum]
  simp only [map_smul]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (h i))

def packed : Submodule ℝ Page where
  carrier := {p | ∀ᶠ R in atTop, p ∈ Page.supported (Page.box R)}
  zero_mem' := .of_forall fun _ => Submodule.zero_mem _
  add_mem' hp hq := (hp.and hq).mono fun _ h => Submodule.add_mem _ h.1 h.2
  smul_mem' _ _ hp := hp.mono fun _ => Submodule.smul_mem _ _

abbrev build (θ : Turf) := long θ packed.subtype

theorem build_wrap (p : packed) : Page.Wrap (build θ p) :=
  let h : ∀ᶠ R in atTop, p.val ∈ Page.supported (Page.box R) := p.property
  let ⟨R, hR, hp⟩ := ((eventually_gt_atTop 0).and h).exists
  have hb : Page.Built θ (build θ p) := ⟨R, hR, p.val, hp, rfl⟩
  hb.wrap

theorem build_range {p} (hp : Page.Built θ p) : p ∈ (build θ).range := by
  obtain ⟨R, hR, q, hq, rfl⟩ := hp
  have h : q ∈ packed := (eventually_ge_atTop R).mono fun _ he =>
    hq.trans (Page.box_mono hR he)
  exact ⟨⟨q, h⟩, rfl⟩

theorem probes {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {L : E →ₗ[ℝ] F} {p : Cx F}
    (hr : p.re ∈ L.range) (hi : p.im ∈ L.range) :
    p ∈ (Cx.map L).range := by
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hi
  exact ⟨Cx.pair a b, Cx.ext_pair
    ((congrArg L (Cx.pair_re a b)).trans ha)
    ((congrArg L (Cx.pair_im a b)).trans hb)⟩

end Footprint

/-- Obtain primitive real columns. Package both probes of the
finite-dimensional complexified menu. -/
theorem chart [Fast] [Cold] [Dichotomy] (v : τ.Ready) (hc : τ.Circle) :
    ∃ n R, ∃ D : V n →ₗ[ℝ] Page, τ.Chart R D := by
  obtain ⟨J, fd, h⟩ := finite_menu v (C := ccol (build θ))
    (fun a w => build_wrap (a w)) (fun z hz => (hc z hz).mono fun _ hp =>
      probes (build_range (hp _)) (build_range (hp _)))
  let r := (Cx.probe 1).comp J.subtype
  let i := (Cx.probe (-Complex.I)).comp J.subtype
  let e := (Module.finBasis ℝ (J × J)).equivFun
  let f := (r.coprod i).comp e.symm.toLinearMap
  let D := packed.subtype.comp f
  obtain ⟨R, hR, sup⟩ := ((Filter.eventually_gt_atTop 0).and
    (footprint Page.box D (fun a => (f a).property))).exists
  refine ⟨_, R, D, hR, sup, fun z hz => (h z hz).mono ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  let a : J := ⟨p, hp⟩
  have he (x) : long θ D (e x) = build θ (r x.1 + i x.2) := by
    change build θ (r.coprod i (e.symm (e x))) = _
    rw [e.symm_apply_apply]
    rfl
  exact probes ⟨e (a, 0), by rw [he, map_zero i, add_zero]; rfl⟩
    ⟨e (0, a), by rw [he, map_zero r, zero_add]; rfl⟩

/-! ## Continuing solutions -/

public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.Rub.compare {ρ : Take θ} {a b j R ε M c d : ℝ} {h : ℕ}
    (r : τ.Rub ρ true a b j R ε)
    (k : ρ.Desk true a b j R M) (v : ρ.Venue h)
    (e : ρ.P = τ.P) (hab : a < b) (ha : ρ.Start true a)
    (hj : θ.Level h j) (hR : 0 < R)
    {s t : Song θ} (hs : τ.FlowOn true (Icc a b) s) (ht : ρ.FlowOn true (Icc a b) t)
    (hd : τ.vol j (Icc a b) R s.drive c)
    (hx : stGauge θ j (τ.slice a s) c)
    (hd' : τ.vol j (Icc a b) R (t.drive - s.drive) d)
    (hx' : stGauge θ j (ρ.slice a t - τ.slice a s) d) :
    Body.volume θ (Icc a b) (t.body - s.body) (M * d + ε * c) ∧
      ∀ w ∈ Icc a b, stGauge θ (j - 10) (ρ.slice w t - τ.slice w s) (M * d + ε * c) := by
  unfold vol at hd
  have hd₀ := e.symm ▸ hd
  obtain ⟨u, hu, ed, ex⟩ := v.ivp hab ha hj hR ⟨_, hd₀⟩ ⟨_, hx⟩
  have hb := r.bound hs hu ed ex hd hx
  have f : ρ.FlowOn true (Icc a b) (t - u) := (ρ.flowSpace ..).sub_mem ht hu
  have hk := k.bound f (by unfold vol; rw [map_sub, ed, e]; exact hd')
    (by rw [map_sub, ex]; exact hx')
  simpa only [sub_add_sub_cancel, map_sub] using And.intro
    (Body.volume_valid.add hk.1 hb.1)
    (fun w hw => st_valid.add (st_down (hk.2 w hw) (sub_le_self _ (by norm_num))) (hb.2 w hw))

section Echo

variable {d : Cx Drive} {s : Cx (Song θ)} {R : ℝ}

omit [StateAPI] in
theorem at_echo (v : τ.Ready) (hs : τ.Echo z d s)
    (hz : ‖z‖ = 1) (hR : 0 < R) (hd : (τ.vol θ.mid univ R).cx.mem d) (n : ℤ) :
    Cx.map (τ.slice (n * τ.P)) s = z ^ n • τ.datum s :=
  let ⟨_, hd⟩ := hd
  Cx.ext fun w => hs.slices v (v.pitch hz).ne
    (fun _ => Spool.of_ball hR (Gauge.cx_apply hd _)) w n

theorem echo_compare {ρ : Take θ} (v : τ.Ready) (v' : ρ.Ready) (e : ρ.P = τ.P)
    (hs : τ.Echo z d s) {Y d' t} (ht : ρ.Echo Y d' t)
    (hz : ‖z‖ = 1) (hy : ‖Y‖ = 1) (hR : 0 < R) {c δ : ℝ}
    (hd : (τ.vol θ.mid univ R).cx d c) (hx : midG (τ.datum s) c)
    (hd' : (τ.vol θ.mid univ R).cx (d' - d) δ)
    (hx' : midG (ρ.datum t - τ.datum s) δ)
    {n : ℤ} {b ε M : ℝ} (hb : n * τ.P < b)
    (r : τ.Rub ρ true (n * τ.P) b θ.mid R ε)
    (k : ρ.Desk true (n * τ.P) b θ.mid R M) :
    (Body.volume θ (Icc (n * τ.P) b)).cx (Cx.map Song.body (t - s))
      (M * (δ + (|(n : ℝ)| * ‖Y - z‖) * c) + ε * c) := by
  have hdEq := hs.1
  have hdEq' := ht.1
  subst d d'
  have htd := vol_valid.cx.add hd' hd
  rw [sub_add_cancel] at htd
  have q := at_echo v' ht hy hR (by unfold vol; rw [e]; exact ⟨_, htd⟩) n
  rw [e] at q
  have p := at_echo v hs hz hR ⟨_, hd⟩ n
  have hc := st_valid.cx.nonneg hx
  have h := st_valid.cx.add (st_valid.cx_smul (Y ^ n) hx') (st_valid.cx_smul (Y ^ n - z ^ n) hx)
  rw [smul_sub, sub_smul, sub_add_sub_cancel, ← p, ← q, norm_zpow, hy, one_zpow, one_mul] at h
  have u := st_valid.cx.mono h (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (zpow_sub (.inr ⟨hy, hz⟩) n) hc))
  have g := st_valid.cx_smul (z ^ n) hx
  rw [← p, norm_zpow, hz, one_zpow, one_mul] at g
  have ha : ρ.Start true (n * τ.P) := e ▸ v'.start n
  refine Body.volume_valid.cx_unit_iff.mpr fun w hw => ?_
  rw [Cx.map_apply, Cx.sub_apply, map_sub]
  refine (r.compare k v' e hb ha v.mid hR
    (v.restrict (hs.2.2 _).1 (subset_univ _) .univ (v.start n).stage)
    (v'.restrict (ht.2.2 _).1 (subset_univ _) .univ ha.stage)
    (volume_restrict (vol_valid.cx_unit_iff.mp hd _ hw) (subset_univ _))
    (st_valid.cx_unit_iff.mp g _ hw) ?_ (st_valid.cx_unit_iff.mp u _ hw)).1
  exact volume_restrict (vol_valid.mono (vol_valid.cx_unit_iff.mp hd' _ hw)
    (le_add_of_nonneg_right (by positivity))) (subset_univ _)

theorem echo_body {d' : Hy (Cx Drive)} {t : Hy (Cx (Song θ))}
    (l : τ.Limit σ) (hz : ‖z‖ = 1) (turn : Turns z y)
    (hs : τ.Echo z d s) (ht : Ev (σ.Echo y d' t))
    (hR : 0 < R) (hd : (τ.vol θ.mid univ R).cx.mem d)
    (hd' : d' - d ≺₀g[(τ.vol θ.mid univ R).cx] 1)
    (hx' : σ.datum t - τ.datum s ≺₀g[midG] 1) :
    Cx.map Song.body t ≲g[(Body.volume θ univ).cx] 1 ∧
      ∀ a b : ℝ, Cx.map Song.body (t - s) ≺₀g[(Body.volume θ (Icc a b)).cx] 1 := by
  obtain ⟨c, hd, hx⟩ : ∃ c, (τ.vol θ.mid univ R).cx d c ∧ midG (τ.datum s) c :=
    let ⟨_, hd⟩ := hd
    let ⟨_, hx⟩ := hs.mid
    ⟨_, vol_valid.cx.mono hd (le_max_left ..), st_valid.cx.mono hx (le_max_right ..)⟩
  have hy : Ev (‖y‖ = 1) := turn.norm.mono fun e => e.trans hz
  obtain ⟨δ, diff, hδ⟩ := (vol_valid.cx.evValid.prod_iff st_valid.cx.evValid
    (z := (d' - d, σ.datum t - τ.datum s))).mpr ⟨hd', hx'⟩
  constructor
  · obtain ⟨M, hm, k⟩ := l.priced.desk (z := τ.P + 2 * θ.S) (fb := true)
      (add_pos_of_pos_of_nonneg l.ready.pos (by positivity)) (.of_forall .zero) l.ready.mid hR
    refine ⟨M * (δ + c), ?_, ?_⟩
    · filter_upwards [l.priced.venue, l.priced.period, ht, hy, diff, k] with i v e t' u h k
      have a := vol_valid.cx.add h.1 hd
      have b := st_valid.cx.add h.2 hx
      simp only [sub_add_cancel] at a b
      rw [← e] at k
      exact k.volume v t' u (by unfold vol; rw [e]; exact a) b
    · simpa using hm.mul (GRel.add (GRel.bound hδ) (.const c))
  intro a b
  obtain ⟨n, hn⟩ := exists_int_lt (min a b / τ.P)
  obtain ⟨ha, hb⟩ := lt_min_iff.mp ((lt_div_iff₀ l.ready.pos).mp hn)
  have hs' : Ev (σ.Start true (n * τ.P)) := by
    filter_upwards [l.priced.venue, l.priced.period] with i v e
    exact e ▸ v.start n
  obtain ⟨ε, hε, r⟩ := l.close.rub hb (.of_forall (l.ready.start n)) hs' l.ready.mid hR
  obtain ⟨M, hm, k⟩ := l.priced.desk hb hs' l.ready.mid hR
  refine ⟨M * (δ + (|(n : ℝ)| * ‖y - z‖) * c) + ε * c, ?_, ?_⟩
  · filter_upwards [l.priced.venue, l.priced.period, ht, hy, diff, r, k] with i v e t' u h r k
    have g := echo_compare l.ready v e hs t' hz u hR hd hx h.1 h.2 hb r k
    exact Body.volume_valid.cx_unit_iff.mpr fun w hw =>
      Body.volume_restrict (Body.volume_valid.cx_unit_iff.mp g w hw)
        (Icc_subset_Icc ha.le le_rfl)
  · have g := Budget.little_base.mpr turn.near
    have h := GRel.mul_left (GRel.mul_right (.const |(n : ℝ)|) g) (.const c)
    simp only [mul_one] at h
    simpa using GRel.add (GRel.mul_right hm (GRel.add hδ h))
      (GRel.mul_left hε.little (.const c))

end Echo

section Solution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {C : E →ₗ[ℝ] Page}
  {p : Cx Page} {s : Cx (Song θ)}

omit [Tracks] [StateAPI] in
theorem common_footprint (hw : ∀ a, Page.Wrap (C a))
    (hp : ∀ w, Page.Wrap (p w)) (k : ℕ) :
    ∃ R, 0 < R ∧ (Page.ink k R).cx.mem p ∧
      (Gauge.ofNorm.op (Page.ink k R)).mem C := by
  obtain ⟨S, hS, _, hs⟩ := Page.wrap_cx hp k
  obtain ⟨R, he, h⟩ := ((Filter.eventually_ge_atTop S).and
    (footprint Page.ann C fun a =>
      let ⟨_, hT, h⟩ := hw a
      (Filter.eventually_ge_atTop _).mono fun _ hx => h.mono hT hx)).exists
  refine ⟨R, hS.trans_le he, ?_, (Page.ink_valid ..).finite_upper C (fun a =>
    Page.ink_mem.mpr (h a))⟩
  have hb (w) := Page.ink_mem (k := k) |>.mpr ((Gauge.cx_apply hs w).1.mono hS he)
  exact (Page.ink_valid ..).cx_mem.mpr ⟨hb _, hb _⟩

omit [FiniteDimensional ℝ E] in
theorem correct (v : τ.Ready) (hz : τ.Pitch z)
    (hw : ∀ a, Page.Wrap (C a)) (hp : ∀ w, Page.Wrap (p w))
    {M} (sc : τ.Score z (ccol C) Gauge.ofNorm.cx M)
    {x} (hx : (midG).mem x)
    {δ} (hf : hiG (τ.fault z x (Drive.wind z p)) δ) :
    ∃ a t, τ.Wind z (p + Cx.map C a) t ∧
      Gauge.ofNorm.cx a (M * δ) ∧ midG (τ.datum t - x) (M * δ) := by
  obtain ⟨b, a, hb, ha, e⟩ := sc.solve (st_valid.cx.neg hf)
  have eq : τ.fault z (x + b) (Drive.wind z (p + ccol C a)) = 0 := by
    rw [fault, map_add, map_add, map_add, smul_add,
      add_add_add_comm, add_sub_add_comm, ← fault, ← fault, e, add_neg_cancel]
  obtain ⟨t, ht, h⟩ := v.echo hz.ne (Twists.wind _ hz.ne _)
    (hz.admit (fun w => (hp w).add (hw (a w))) θ.mid)
    (st_valid.cx.add_mem hx ⟨_, hb⟩) eq
  exact ⟨a, t, ht, ha, by rw [h, add_sub_cancel_left]; exact hb⟩

variable [Fast] [Cold] [Dichotomy]

/-- The limiting wind supplies the trial state and page, producing a small
fault; correct by the uniform solver. The bounded-slab estimates for
bodies under changes of take apply since we lose no more than the gap
between the upgraded and mid levels. -/
theorem wind_limit (l : τ.Limit σ) (hz : ‖z‖ = 1)
    (hw : ∀ a, Page.Wrap (C a)) (hc : τ.Clears z C)
    (hs : τ.Wind z p s) (hp : ∀ w, Page.Wrap (p w))
    (hy : Ev (‖y‖ = 1)) (he : ‖y - z‖ ≺₀ 1) :
    ∃ (a : Hy (Cx E)) (t : Hy (Cx (Song θ))),
      Ev (σ.Wind y (p + Cx.map C a) t) ∧
      a ≺₀g[Gauge.ofNorm.cx] 1 ∧
      σ.datum t - τ.datum s ≺₀g[midG] 1 ∧
      Cx.map Song.body t ≲g[(Body.volume θ univ).cx] 1 ∧
      ∀ b d : ℝ, Cx.map Song.body (t - s) ≺₀g[(Body.volume θ (Icc b d)).cx] 1 := by
  have pitch := l.ready.pitch hz
  have turn : Turns z y := ⟨he, hy.mono (fun h => .inr ⟨h, hz⟩)⟩
  obtain ⟨M, hM⟩ := score (C := ccol C) l pitch turn (fun _ _ => hw _) hc
    Gauge.ofNorm_valid.cx
    (fun _ => Gauge.ofNorm_valid.cx_mem.mpr ⟨⟨_, le_rfl⟩, ⟨_, le_rfl⟩⟩)
  have hx := hs.up l.ready pitch hp
  have hf := change l turn pitch (mem_st_down_cx hx
    (by unfold Turf.high; upar at l.ready.valid.tower)) hp
  simp only [hs.echo.fault l.ready (fun _ => (pitch.admit hp θ.mid _).spool), sub_zero] at hf
  obtain ⟨δ, f, hδ⟩ := hf
  have h : Ev (∃ a t, σ.Wind y (p + Cx.map C a) t ∧ Gauge.ofNorm.cx a (M * δ) ∧
      midG (σ.datum t - τ.datum s) (M * δ)) := by
    filter_upwards [l.priced.venue, hy, hM, f] with i v hy sc f
    exact correct v (v.pitch hy) hw hp sc hs.echo.mid f
  obtain ⟨a, h⟩ := ev_exists.mp h
  obtain ⟨t, h⟩ := ev_exists.mp h
  have m := GRel.mul_right (.const M) hδ
  simp only [one_mul] at m
  have ha : a ≺₀g[Gauge.ofNorm.cx] 1 := ⟨_, h.mono (fun h => h.2.1), m⟩
  have hx' : σ.datum t - τ.datum s ≺₀g[midG] 1 := ⟨_, h.mono (fun h => h.2.2), m⟩
  obtain ⟨R, hR, ⟨_, hr⟩, _, hb⟩ := common_footprint hw hp (θ.S ^ 4)
  refine ⟨a, t, h.mono (fun h => h.1), ha, hx', echo_body l hz turn hs.echo
    (h.mono (fun h => h.1.echo)) hR ⟨_, pitch.vol hr univ⟩ ?_ hx'⟩
  simp only [map_add, add_sub_right_comm]
  refine vol_valid.cx.evValid.add (turn.tiny l.ready ⟨_, hr⟩) ?_
  have hu := (Gauge.ofNorm_valid.cx.op (Page.ink_valid ..).cx).bound_const
    ⟨_, (Gauge.ofNorm_valid.cx_op (Page.ink_valid ..) C).mpr hb⟩ |>.apply_right ha
  simp only [one_mul] at hu
  exact hu.map ((turn.pitch pitch).mono fun h _ hx => h.vol hx _)

theorem loop_limit (l : τ.Limit σ)
    (hw : ∀ a, Page.Wrap (C a)) (hc : τ.Clears 1 C)
    {p s} (hs : τ.Loop p s) (hp : Page.Wrap p) :
    ∃ (a : Hy E) (t : Hy (Song θ)),
      Ev (σ.Loop (p + C a) t) ∧ ‖a‖ ≺₀ 1 ∧
      σ.slice 0 t - τ.slice 0 s ≺₀g[stGauge θ θ.mid] 1 ∧
      t.body - s.body ≺₀g[Body.volume θ univ] 1 := by
  obtain ⟨a, t, h, ha, hx, _, hb⟩ := wind_limit (y := 1) l norm_one hw hc hs.single
    (fun _ => by rw [Cx.single_apply]; exact hp.smul _) (.of_forall norm_one) (Turns.const 1).near
  have ht : Ev (σ.Loop (p + C (a 1)) (t 1)) :=
    h.mono (fun hw => by simpa using hw.loop 1)
  refine ⟨_, _, ht, Budget.little_base.mp (gbound_ofNorm_iff.mp
    (ha.map (.of_forall fun _ => Gauge.ofNorm_valid.cx_re))), hx.map ?_,
    (hb 0 (τ.P + 2 * θ.S)).map ?_⟩
  · apply Ev.of_forall
    intro _ _ b
    simpa using st_valid.cx_unit_iff.mp b 1 norm_one.le
  · filter_upwards [ht, l.priced.period] with i ht e c g
    have g' := Body.volume_valid.cx_unit_iff.mp g 1 norm_one.le
    apply Body.volume_univ_of_shift l.ready.pos
    intro n
    have he := congrArg Song.body (Song.shift_fixed ht.2.1 n)
    rw [e, Song.body_shift] at he
    have he' := congrArg Song.body (Song.shift_fixed hs.2.1 n)
    rw [Song.body_shift] at he'
    rw [map_sub, he, he']
    simpa using g'

end Solution

public theorem mkCircle [Fast] [Cold] [Dichotomy] : CircleAPI where
  chart := fun hc _ v => chart v.ready hc
  score v _ hz _ _ _ _ _ hw hc _ hq hf :=
    let ⟨_, h⟩ := score v.limit hz (.const _) hw hc hq hf
    ⟨_, ev_const.mp h⟩
  unit_score l _ _ _ _ _ hw hc _ hq hf := unit_score l hw hc hq hf
  wind_limit l _ hz _ _ _ _ _ hw hc _ _ hs hp _ hy he := wind_limit l hz hw hc hs hp hy he
  loop_limit l _ _ _ _ _ hw hc _ _ hs hp := loop_limit l hw hc hs hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Take.Curve.mkCircle

end Curve
end Stab.Take
end

namespace Stab.Take.Repetition
open SmoothBranching SmoothBranching.Stab

open Set SmoothBranching.Green
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

/-! ## Repetitions

A DFT argument transports control on the circle to any multiple
period. Then we identify the spaces, by subsampling trajectories.
-/

variable {k : ℕ}

theorem roots (hk : 0 < k) (z : ℂ) (hz : z ≠ 0) :
    ∃ u c : Fin k → ℂ, (∀ i, u i ^ k = z) ∧
      ∀ n : ℕ, n < k → ∑ i, (u i ^ n * c i) = if n + 1 = k then 1 else 0 := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  let a := Complex.exp (Complex.log z / k)
  let t := 2 * (Real.pi : ℂ) * Complex.I
  let b := Complex.exp (t / k)
  have ha : a ^ k = z := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk', Complex.exp_log hz]
  have hb : b ^ k = 1 := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk']
    exact Complex.exp_two_pi_mul_I
  let u (i : Fin k) := a * b ^ (i : ℕ)
  have root (i) : u i ^ k = z := by
    rw [mul_pow, ha, pow_right_comm, hb, one_pow, mul_one]
  refine ⟨u, fun i => u i / (k * z), root, fun n hn => ?_⟩
  simp only [← mul_div_assoc, ← pow_succ, ← Finset.sum_div]
  split_ifs with he
  · simp only [he, root, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact div_self (mul_ne_zero hk' hz)
  have hne : b ^ (n + 1) ≠ 1 := by
    intro h
    rw [← Complex.exp_nat_mul] at h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
    have ht : t ≠ 0 := mul_ne_zero (by exact_mod_cast
      (mul_ne_zero (by norm_num) Real.pi_ne_zero)) Complex.I_ne_zero
    have e : ((n + 1 : ℕ) : ℂ) = m * k := by
      apply mul_right_cancel₀ ht
      rw [← mul_div_assoc, div_eq_iff hk'] at hm
      exact hm.trans (mul_right_comm _ t _)
    have ez : ((n + 1 : ℕ) : ℤ) = m * k := by exact_mod_cast e
    have := Int.le_of_dvd (by omega) (show (k : ℤ) ∣ ((n + 1 : ℕ) : ℤ) from
      ⟨m, ez.trans (mul_comm ..)⟩)
    omega
  have hu (i) : u i ^ (n + 1) = a ^ (n + 1) * (b ^ (n + 1)) ^ (i : ℕ) := by
    rw [mul_pow, pow_right_comm b]
  simp only [hu, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => _ ^ i), geom_sum_eq hne, pow_right_comm, hb]
  simp

section

variable {θ : Turf} [Tracks] [StateAPI] {τ σ : Take θ}
    (h : τ.Reprise σ k) (v : τ.Ready) (v' : σ.Ready)

include h v v'

theorem run {d d' R x} (hd : (τ.vol θ.floor σ.slab R).mem d) (hR : 0 < R)
    (p : τ.Replay σ d d') (hx : (stGauge θ θ.floor).mem x) :
    ∃ a : ℕ → State θ, a 0 = x ∧ a k = σ.A x + σ.kick d' ∧
      ∀ n : ℕ, n < k → a (n + 1) = τ.A (a n) + τ.kick (Drive.shift τ.P n d) := by
  obtain ⟨s, hs, rfl, rfl⟩ := v.ivp (fb := true) v'.pos .zero v.floor hR hd hx
  obtain ⟨ht, e⟩ := p.slab hs rfl
  have g := v'.step ht
  rw [e _ (right_mem_Icc.mpr v'.pos.le), e _ (left_mem_Icc.mpr v'.pos.le)] at g
  refine ⟨fun n => τ.slices s n, by simp, ?_, fun n hn => ?_⟩
  all_goals beta_reduce
  · rw [slices_apply, Int.cast_natCast, ← h.period]
    exact g
  · obtain ⟨_, hd⟩ := hd
    rw [Nat.cast_add, Nat.cast_one]
    exact h.step hs (Spool.of_ball hR hd) n hn

/-- How a short fault unfolds over a long period. -/
theorem unfold_fault {z u : ℂ} (root : u ^ k = z) (hu : ‖u‖ = 1)
    {x y : Cx (State θ)} {p q : Cx Page}
    (hx : (stGauge θ θ.mid).cx.mem x)
    (hp : ∀ w, Page.Built θ (p w))
    (he : τ.fault u x (Drive.wind u p) = y)
    (r : ∀ w, τ.Replay σ (Drive.wind u p w) (Drive.wind z q w))
    (w : ℂ) :
    ∃ b : ℕ → State θ, b 0 = 0 ∧ b k = σ.fault z x (Drive.wind z q) w ∧
      ∀ n : ℕ, n < k → b (n + 1) = τ.A (b n) + y (w * u ^ n) := by
  obtain ⟨_, hR, _, hr⟩ := Page.wrap_cx (fun w => (hp w).wrap) (θ.S ^ 4)
  obtain ⟨_, hx⟩ := mem_st_down_cx hx θ.floor_le
  have pu := v.pitch hu
  obtain ⟨a, h0, endpt, ha⟩ := run h v v'
    ⟨_, Gauge.cx_apply (pu.vol hr _) w⟩ hR (r w) ⟨_, Gauge.cx_apply hx w⟩
  subst y
  refine ⟨fun n => x (w * u ^ n) - a n, by simp [h0], ?_, fun n hn => ?_⟩
  all_goals beta_reduce
  · rw [root, endpt]; rfl
  · rw [ha _ hn, pow_succ, ← mul_assoc, map_sub,
      ← Cx.map_apply (Drive.shift ..), Drive.shift_wind pu.ne, zpow_natCast, Cx.smul_apply,
      fault, Cx.sub_apply, Cx.smul_apply, Cx.add_apply, Cx.map_apply, Cx.map_apply]
    abel

theorem circle (hc : τ.Circle) : σ.Circle := by
  intro z hz y hy
  obtain ⟨_, hy⟩ := hy
  obtain ⟨u, c, root, moment⟩ := roots h.pos z (v'.pitch hz).ne
  have hu (i) : ‖u i‖ = 1 :=
    (pow_left_strictMonoOn₀ h.pos.ne').injOn (norm_nonneg _) zero_le_one
      (by rw [← norm_pow, root, hz, one_pow])
  choose x p hx hp he using fun i => hc (u i) (hu i)
    (c i • y) ⟨_, st_valid.cx_smul _ hy⟩
  choose q hq hr using fun i => h.fold (hu i) (hp i)
  simp only [root] at hr
  refine ⟨∑ i, x i, ∑ i, q i, st_valid.cx.dom.sum_mem (fun i _ => hx i), ?_, ?_⟩
  · intro w
    rw [Cx.sum_apply]
    exact Page.built_sum fun i _ => hq i w
  rw [fault, map_sum, map_sum, map_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  change ∑ i, σ.fault z (x i) (Drive.wind z (q i)) = y
  refine Cx.ext fun w => ?_
  choose b h0 endpt hb using fun i =>
    unfold_fault h v v' (root i) (hu i) (hx i) (hp i) (he i) (hr i) w
  -- The sum accumulates only the final contribution.
  have key (n : ℕ) (hn : n ≤ k) :
      ∑ i, b i n = y (w * (if n = k then 1 else 0)) := by
    induction n with
    | zero => simp [h0, h.pos.ne]
    | succ n ih =>
      have hn' : n < k := hn
      have hz0 : ∑ i, b i n = 0 := by rw [ih hn'.le, ite_eq_right hn'.ne, mul_zero, map_zero]
      simp only [fun i => hb i n hn', Cx.smul_apply, mul_assoc]
      rw [Finset.sum_add_distrib, ← map_sum, ← map_sum, hz0, map_zero, zero_add, ← Finset.mul_sum,
        moment n hn']
  simpa only [Cx.sum_apply, endpt, ↓reduceIte, mul_one] using key k le_rfl

theorem power {x} (hx : (stGauge θ θ.floor).mem x) :
    σ.A x = (τ.A ^ k) x := by
  obtain ⟨a, h0, endpt, ha⟩ := run h v v' vol_valid.zero_mem zero_lt_one h.zero hx
  rw [map_zero, add_zero] at endpt
  rw [← endpt]
  suffices ∀ n, n ≤ k → a n = (τ.A ^ n) x from this k le_rfl
  intro n hn
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [ha n hn, map_zero, map_zero, add_zero, ih (by omega), pow_succ', Module.End.mul_apply]

end

/-! ## Subsampling -/

section Sampling

theorem w_sample (r : ℝ) (k : ℕ) (n : ℤ) :
    weight r (k * n) = weight (k * r) n := by
  rw [weight, weight, Int.cast_mul, Int.cast_natCast, mul_comm (k : ℝ), mul_assoc]

variable {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    {A B : Module.End ℝ E} {r : ℝ}

theorem powers {M} (hb : p.op p A M) (n : ℕ) :
    p.op p ⇑(A ^ n) (M ^ n) := by
  refine ⟨pow_nonneg hb.1 _, fun _ _ hx => ?_⟩
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc, Module.End.mul_apply]
    exact hb.2 ih

theorem powers_mem (hb : (p.op p).mem A) {x} (hx : p.mem x) (n : ℕ) :
    p.mem ((A ^ n) x) :=
  let ⟨_, hb⟩ := hb
  let ⟨_, hx⟩ := hx
  ⟨_, (powers hb n).2 hx⟩

theorem orbit_mem (hb : (p.op p).mem A)
    {x M} (hx : past p r x M) (hom : defect A x = 0) (n : ℤ) : p.mem (x n) := by
  obtain hn | hn := le_total n 0
  · exact ⟨_, hx.2 n hn⟩
  lift n to ℕ using hn
  rw [forward_zero hom]
  exact powers_mem hb ⟨_, past_end hx⟩ _

theorem finite_block (hp : p.Valid) (hb : (p.op p).mem A)
    (r : ℝ) (k : ℕ) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, m < k → ∀ n : ℤ, ∀ x, p x (c * weight (k * r) n) →
      p ((A ^ m) x) (C * weight r (m + k * n)) := by
  obtain ⟨M, hb⟩ := hb
  obtain ⟨K, hK⟩ := Finite.exists_le (fun m : Fin k => M ^ m.val * c / weight r m.val)
  refine ⟨max K 0, le_max_right .., fun m hm n x hx => hp.mono ((powers hb m).2 hx) ?_⟩
  rw [w_add, w_sample, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (w_pos ..)).mp ((hK ⟨m, hm⟩).trans (le_max_left ..))) (w_nn ..)

theorem stable_sample (hp : p.Valid) (ha : (p.op p).mem A) (hk : 0 < k)
    (e : ∀ x, p.mem x → B x = (A ^ k) x) :
    Green.Stable p B (k * r) = Green.Stable p A r := by
  ext x
  have en (hx : p.mem x) (n : ℕ) : (B ^ n) x = (A ^ (k * n)) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, add_comm _ k, pow_add A, pow_succ', Module.End.mul_apply, ih]
      exact e _ (powers_mem ha hx _)
  rw [mem_stable hp, mem_stable hp]
  constructor
  · rintro ⟨c, h⟩
    have hx : p.mem x := ⟨c, by simpa using h 0⟩
    obtain ⟨C, _, g⟩ := finite_block hp ha r k c
    refine ⟨C, fun n => ?_⟩
    rw [← Nat.mod_add_div n k, pow_add, Module.End.mul_apply, Nat.cast_add, Nat.cast_mul]
    exact g _ (Nat.mod_lt _ hk) _ _ (en hx _ ▸ h _)
  · rintro ⟨c, h⟩
    have hx : p.mem x := ⟨c, by simpa using h 0⟩
    refine ⟨c, fun n => ?_⟩
    rw [en hx, ← w_sample, ← Nat.cast_mul]
    exact h _

theorem int_repr (hk : 0 < k) (n : ℤ) : ∃ (m : ℕ) (j : ℤ), m < k ∧ n = m + k * j := by
  have h : (0 : ℤ) < k := by omega
  obtain ⟨e, a, b⟩ := (Int.ediv_emod_unique (a := n) h).mp ⟨rfl, rfl⟩
  exact ⟨(n % k).toNat, n / k, by omega⟩

theorem past_sample (hp : p.Valid) (ha : (p.op p).mem A) (hb : (p.op p).mem B)
    (hk : 0 < k) (e : ∀ x, p.mem x → B x = (A ^ k) x) :
    Past p B (k * r) = Past p A r := by
  have kp : (0 : ℤ) < k := by omega
  ext x
  rw [mem_past hp, mem_past hp]
  constructor
  · rintro ⟨x, ⟨c, hx⟩, h, rfl⟩
    let y (n : ℤ) := (A ^ (n % k).toNat) (x (n / k))
    have val (m : ℕ) (hm : m < k) (j : ℤ) :
        y (m + k * j) = (A ^ m) (x j) := by
      obtain ⟨d, r⟩ := (Int.ediv_emod_unique (r := m) (q := j) kp).mpr ⟨rfl, by omega⟩
      simp [y, d, r]
    have val0 (j : ℤ) : y (k * j) = x j := by simpa using val 0 hk j
    refine ⟨y, ?_, homogeneous_iff.mpr ?_, by simpa using val0 0⟩
    · obtain ⟨C, hC, g⟩ := finite_block hp ha r k c
      refine ⟨C, hC, fun n hn => ?_⟩
      obtain ⟨m, j, hm, rfl⟩ := int_repr hk n
      have hj : j ≤ 0 := by
        by_contra! h
        exact (not_lt.mpr hn) (add_pos_of_nonneg_of_pos (by omega) (mul_pos kp h))
      rw [val _ hm]
      exact g _ hm _ _ (hx.2 j hj)
    · intro n
      obtain ⟨m, j, hm, rfl⟩ := int_repr hk n
      rw [val _ hm, add_right_comm, ← Nat.cast_add_one, ← Module.End.mul_apply, ← pow_succ']
      obtain hm' | hm' := lt_or_eq_of_le (show m + 1 ≤ k from hm)
      · exact val _ hm' j
      · rw [hm', add_comm, ← mul_add_one, val0, homogeneous_iff.mp h]
        exact e _ (orbit_mem hb hx h j)
  · rintro ⟨x, ⟨c, hx⟩, h, rfl⟩
    refine ⟨fun n => x (k * n), ⟨c, hx.1, fun n hn => ?_⟩, homogeneous_iff.mpr ?_, by simp⟩
    · rw [← w_sample]
      exact hx.2 _ (mul_nonpos_of_nonneg_of_nonpos kp.le hn)
    · intro n
      rw [mul_add_one, forward h]
      exact (e _ (orbit_mem ha hx h _)).symm

end Sampling

public theorem mkReprise [Tracks] [StateAPI] : RepriseAPI where
  circle := circle
  spaces := by
    intro θ τ σ k h v v' r
    have e := fun x hx => power h v v' (x := x) hx
    rw [Un, Un, h.period, mul_left_comm]
    have ha := v.A_bound v.floor
    exact ⟨past_sample st_valid ha (v'.A_bound v'.floor) h.pos e,
      stable_sample st_valid ha h.pos e⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Take.Repetition.mkReprise

end Stab.Take.Repetition

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
