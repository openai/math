module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pencil.Fredholm
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Tools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ground
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pencil

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Force columns and sensor rows

The actuator sum depends holomorphically on the twist: on each finite
slab only finitely many pulses appear.

For the sensor we shift to a sufficiently long forward slab. Reading
the slab solution and multiplying by the inverse twist power returns
the right value on twisted solutions. This gives a bounded row
extension; like the slab kick, it's strongly continuous.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open Stabilization.Branching

open Stabilization SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped Cx FastInstances Topology
attribute [local instance 1002] Cx.instNormedSpaceReal

public abbrev State := Phase (Ten ℝ)
public abbrev Fields := Ground (Ten ℝ)

variable {d : ℕ}

/-! ## Forces -/

section
open _root_.Set

public structure Armed (a : Emitter d) (P : ℝ) (c : Shop) : Prop where
  good : a.Good
  pos : 0 < P
  periodic : c.Periodic P
  safe (i : Fin d) (t : ℝ) : c.Safe t (a.emit i t)

variable {a : Emitter d} {P l u : ℝ} {c : Shop}

private def pulse (a : Emitter d) (P : ℝ) (n : ℤ) : V d →ₗ[ℝ] Fields where
  toFun x := ∑ i, x i • Ground.advance (-(n * P)) (a.emit i)
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc]

variable [RegAPI]

private theorem emit_mem (h : Armed a P c) (s : ℝ) (ht : l < u) (i : Fin d) :
    (c.force s (Icc l u)).mem (a.emit i) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (s - 1)
  have hc := (h.good.smooth i).cd
  have hp : (a.emit i).Per (Icc l u) := fun t _ => (h.good.smooth i).per t
  have hr : (a.emit i).Class (k + 1) (Icc l u) := fun _ _ _ =>
    hc.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨_, hx⟩ := hr.mem_iso_compact hp (.Icc ht) isCompact_Icc
  obtain ⟨_, _, hb⟩ := Rg_ws (E := Ten ℝ) k
  refine ⟨_, fun t _ => h.safe i t, ?_, WS_of_le (hb (Iso_rg hx le_rfl) hp) hk.le le_rfl⟩
  exact (continuous_pi fun x =>
    (hc.continuous.comp (continuous_id.tx continuous_const)).congr
      (fun t => uncurry_tx _ t x)).continuousOn

private theorem pulse_mem (h : Armed a P c) (s : ℝ) (ht : l < u) (n : ℤ) (x : V d) :
    (c.force s (Icc l u)).mem (pulse a P n x) := by
  let t := -(n * P)
  have ha : Shop.advance t c = c := by
    simpa [t] using (h.periodic.int_mul (-n)).advance
  have vp : (c.force (E := Ten ℝ) s (Icc l u)).Valid := Shop.force_valid
  change (∑ i, x i • Ground.advance t (a.emit i)) ∈ vp.dom
  refine vp.dom.sum_mem fun i _ => vp.smul_mem _ ?_
  obtain ⟨_, hh⟩ := emit_mem h s (show l + t < u + t from add_lt_add_left ht t) i
  have := Shop.force_advance (T' := Icc l u) (r := t) hh
    (fun _ hy => ⟨add_le_add_left hy.1 t, add_le_add_left hy.2 t⟩)
  rw [ha] at this
  exact ⟨_, this⟩

/-- Pack the pulses hitting this interval into a finite list. -/
private theorem pack (h : Armed a P c) (s : ℝ) (ht : l < u) :
    ∃ (I : Finset ℤ) (L : (I → Cx (V d)) →ₗ[ℂ] Cx Fields),
      (Gauge.ofNorm.op (c.force s (Icc l u)).cx).mem L ∧
      ∀ z x w, EqOn (L (fun n => z ^ (n.1) • x) w) (a.send P z x w) (Icc l u) := by
  obtain ⟨I, hI⟩ := a.indices h.pos (max (-l) u)
  let L : (I → Cx (V d)) →ₗ[ℂ] Cx Fields := {
    toFun := fun x => ∑ n, Cx.map (pulse a P n.1) (x n)
    map_add' := fun _ _ => by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
    map_smul' := fun _ _ => by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
  }
  refine ⟨I, L, ?_, ?_⟩
  · have vp : (c.force (E := Ten ℝ) s (Icc l u)).Valid := Shop.force_valid
    refine vp.cx.finite_upper (L.restrictScalars ℝ) fun x => ?_
    change L x ∈ vp.cx.dom
    show (∑ n : I, Cx.map (pulse a P n.1) (x n)) ∈ vp.cx.dom
    exact vp.cx.dom.sum_mem fun _ _ => vp.cx_mem.mpr
      ⟨pulse_mem h s ht _ _, pulse_mem h s ht _ _⟩
  · intro z x w t ht'
    have hb : |t| ≤ max (-l) u := abs_le.mpr
      ⟨neg_le.mp ((neg_le_neg ht'.1).trans (le_max_left ..)),
       ht'.2.trans (le_max_right ..)⟩
    rw [h.good.send_eq h.pos z x w t I (hI t hb)]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Cx.sum_apply, Cx.map_apply, Cx.smul_apply,
      pulse, Finset.sum_apply, Pi.smul_apply]
    exact I.sum_attach (fun n => ∑ i, x (w * z ^ n) i • a.emit i (t - n * P))

omit [RegAPI] in
private theorem replace {s : ℝ} {T : Set ℝ} {f g : Cx Fields} {f' g' : Hy (Cx Fields)}
    (h : Conv (c.force s T).cx f f') (e : ∀ w, EqOn (f w) (g w) T)
    (e' : Ev (∀ w, EqOn (f' w) (g' w) T)) : Conv (c.force s T).cx g g' := by
  have vp : (c.force (E := Ten ℝ) s T).Valid := Shop.force_valid
  obtain ⟨_, hm⟩ := h.mem
  refine ⟨h.valid, ⟨_, vp.cx_unit_iff.mpr fun w hw =>
    Shop.force_congr (vp.cx_unit_iff.mp hm w hw) (e w)⟩, ?_⟩
  obtain ⟨_, hd, hs⟩ := h.diff
  refine ⟨_, ?_, hs⟩
  filter_upwards [hd, e'] with i hi he
  exact vp.cx_unit_iff.mpr fun w hw => Shop.force_congr (vp.cx_unit_iff.mp hi w hw)
    (fun _ ht => congrArg₂ (· - ·) (he w ht) (e w ht))

public theorem Armed.send_conv (h : Armed a P c) (s : ℝ) (ht : l < u)
    {z : ℂ} (hz : z ≠ 0) {z' : Hy ℂ} (hz' : Near (𝓝 z) z')
    {x : Cx (V d)} {x' : Hy (Cx (V d))} (hx : Near (𝓝 x) x') :
    Conv (c.force s (Icc l u)).cx (a.send P z x) (a.send P z' x') := by
  obtain ⟨I, L, hL, e⟩ := pack h s ht
  have hv : Near (𝓝 (fun n : I => z ^ n.1 • x)) (fun n : I => z' ^ n.1 • x') :=
    tendsto_pi_nhds.mpr (fun n => (hz'.tendsto.zpow₀ n.1 (.inl hz)).smul hx.tendsto)
  exact replace ((Conv.norm.mpr hv).map Shop.force_valid.cx (f := L.restrictScalars ℝ) hL)
    (e z x) (.of_forall (e z' x'))

public theorem Armed.send_mem (h : Armed a P c) (s : ℝ) (ht : l < u)
    {z : ℂ} (hz : z ≠ 0) (x : Cx (V d)) :
    (c.force s (Icc l u)).cx.mem (a.send P z x) :=
  (h.send_conv s ht hz tendsto_const_nhds tendsto_const_nhds).mem

public theorem Armed.send_deriv (h : Armed a P c) (s : ℝ) (ht : l < u)
    {z : ℂ} (hz : z ≠ 0) (x : Cx (V d)) :
    ∃ y, (c.force s (Icc l u)).cx.mem y ∧
      ∀ {z' : Hy ℂ}, Near (𝓝[≠] z) z' →
        Conv (c.force s (Icc l u)).cx y ((z' - z)⁻¹ • (a.send P z' x - a.send P z x)) := by
  obtain ⟨I, L, hL, e⟩ := pack h s ht
  let f (w : ℂ) := fun n : I => w ^ n.1 • x
  have hd : DifferentiableAt ℂ f z := differentiableAt_pi.mpr fun _ =>
    (differentiableAt_zpow.mpr (.inl hz)).smul (differentiableAt_const _)
  refine ⟨L (deriv f z), ?_, fun {z'} hz' => ?_⟩
  · obtain ⟨_, hh⟩ := hL
    exact ⟨_, hh.2 le_rfl⟩
  · have hv := hz'.map (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt)
    refine replace ((Conv.norm.mpr hv).map Shop.force_valid.cx
      (f := L.restrictScalars ℝ) hL) (fun _ _ _ => rfl) (.of_forall ?_)
    intro i w t ht'
    change L (slope f z z') w t = _
    rw [slope_def_module, map_smul, map_sub]
    exact congrArg₂ (· - ·) (e z' x (w * (z' - z)⁻¹) ht') (e z x (w * (z' - z)⁻¹) ht')

omit [RegAPI]
variable {z : ℂ} {x : Return SymIx} {k : Cx (V d)} {y : Cx Fields}

/-- Responses split over the reals at a real twist. -/
public theorem real_response (hz : z.im = 0) (hy : Responds x a z k y) (w : ℂ) :
    Responds x a z (Cx.single (k w)) (Cx.single (y w)) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = z := ⟨z.re, Complex.ext rfl hz.symm⟩
  have split (v : ℂ) : Cx.single (y w) v = y (v.re • w) := by
    rw [Cx.single_apply, map_smul]
  have eq (v : ℂ) (s : ℝ) :
      (v * s).re • w = (v.re • w) * s := by
    simp [Complex.real_smul, mul_right_comm]
  constructor
  · intro v t
    rw [split, split, eq]
    exact hy.1 _ _
  · intro v
    have hs : a.send x.P r (Cx.single (k w)) v = a.send x.P r k (v.re • w) := by
      funext t
      rw [Emitter.send_apply, Emitter.send_apply]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [Cx.single_apply, ← Complex.ofReal_zpow, ← eq, map_smul]
    rw [hs, split]
    exact hy.2 _

end

/-! ## Readings -/

variable {x : Return SymIx} {y : Hy (Return SymIx)} {r : ℝ}
variable {b : Receiver d} {P : ℝ} {n : ℕ}

public structure Screen (b : Receiver d) (P : ℝ) (n : ℕ) : Prop where
  good : b.Good
  npos : 0 < n
  pos : 0 < P
  support (i : Fin d) (t : ℝ) (h : (n : ℝ) * P < |t|) : b.recv i t = 0

public theorem Screen.exists (hb : b.Good) (hp : 0 < P) : ∃ n, Screen b P n := by
  obtain ⟨w, hw⟩ := hb.duration
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (w / P))
  exact ⟨n, hb, Nat.cast_pos.mp ((le_max_left ..).trans_lt hn), hp,
    fun i t h => hw i t (((div_lt_iff₀ hp).mp ((le_max_right ..).trans_lt hn)).trans h)⟩

public abbrev long (x : Return SymIx) (n : ℕ) := x.rep (n + n)

public theorem Screen.base (h : Screen b x.P n) (hx : x.Base r) : (long x n).Base r :=
  hx.rep (Nat.add_pos_left h.npos _)

private def tap (P : ℝ) (n : ℕ) (t : ℝ) :=
  max 0 (min (t + n * P) (↑(n + n) * P))

private def eye (b : Receiver d) (P : ℝ) (n : ℕ) : Fields →ₗ[ℝ] V d :=
  b.read.comp (show Fields →ₗ[ℝ] Fields from {
    toFun := fun u t => u (tap P n t)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl })

private theorem eye_bound (h : Screen b x.P n) :
    ((Wave 32 (long x n).slab).op Gauge.ofNorm).mem (eye b x.P n) := by
  have hm (t : ℝ) : tap x.P n t ∈ (long x n).slab :=
    ⟨le_max_left .., max_le (mul_nonneg (Nat.cast_nonneg _) h.pos.le) (min_le_right ..)⟩
  obtain ⟨C, hC, he⟩ := h.good.read_bound
  refine ⟨C * |Micro.embedC 3 32|, mul_nonneg hC (abs_nonneg _), fun u M hu => ?_⟩
  rw [mul_assoc]
  change ‖b.read _‖ ≤ _
  apply he _ _ ?_ (mul_nonneg (abs_nonneg _) hu.nonneg)
  · intro _ t z _ _
    exact (Micro.TorBall.norm_le_sob (hu.pair _ (hm t)).1 (by norm_num) z).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hu.nonneg)
  · have hp : Continuous (fun z : V 4 => tx (tap x.P n (z 0)) (sp z)) :=
      .tx (continuous_const.max (((continuous_apply _).add continuous_const).min continuous_const))
        continuous_sp
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact (ContinuousAt.comp (f := fun p : V 4 => tx (tap x.P n (p 0)) (sp p)) (x := z)
      (hu.smooth _ (hm _) _).continuousAt hp.continuousAt).congr_of_eventuallyEq
        (.of_forall fun _ => (uncurry_tx ..).symm)

/-- Reading shifted long-slab solution. -/
public def watch (x : Return SymIx) (b : Receiver d) (n : ℕ) :
    State × Fields →ₗ[ℝ] V d :=
  (eye b x.P n).comp (long x n).solve

public def row (x : Return SymIx) (b : Receiver d) (n : ℕ) :
    Cx State × Cx Fields →ₗ[ℂ] Cx (V d) where
  toFun v := Cx.map (watch x b n)
    (Cx.ofLinear (v.1.toLinear.prod v.2.toLinear))
  map_add' v u := map_add (Cx.map (watch x b n))
    (Cx.ofLinear (v.1.toLinear.prod v.2.toLinear)) (Cx.ofLinear (u.1.toLinear.prod u.2.toLinear))
  map_smul' z v := map_smul (Cx.map (watch x b n)) z
    (Cx.ofLinear (v.1.toLinear.prod v.2.toLinear))

public theorem row_apply (v : Cx State × Cx Fields) (w : ℂ) :
    row x b n v w = watch x b n (v.1 w, v.2 w) := by rfl

public theorem lo : (20 : ℝ) ≤ 32 := by norm_num

variable [LabelAPI] [RunAPI]

public theorem Screen.matches (h : Screen b x.P n) (hx : x.Base r)
    {u f : Cx Fields} {v : Cx State} {z : ℂ}
    (hu : ∀ w, x.Global 32 (f w) (u w))
    (ht : Cx.Twist x.P z u) (hv : ∀ w, (u w).pair 0 = v w) :
    row x b n (v, f) = z ^ n • Cx.map b.read u := by
  have l := h.base hx
  have tn : Cx.Twist (n * x.P) (z ^ n) u := by simpa using ht.nsmul n
  refine Cx.ext fun w => Receiver.read_congr (fun i t y _ hs => ?_)
  have ht' : |t| ≤ n * x.P := le_of_not_gt fun e => hs (congrFun (h.support i t e) y)
  have hm : t + n * x.P ∈ (long x n).slab :=
    ⟨neg_le_iff_add_nonneg.mp (abs_le.mp ht').1, by
      change _ ≤ ↑(n + n) * x.P
      rw [Nat.cast_add, add_mul]
      exact add_le_add_left (abs_le.mp ht').2 _⟩
  have he := l.ready.eq_solve l.pos Machine.aligned_zero
    ((hu w _ _ l.pos).of_le lo) (hv w) hm
  change ((long x n).solve _ (tap x.P n t)) y = u (w * z ^ n) t y
  rw [tap, min_eq_left (show _ ≤ ↑(n + n) * x.P from hm.2), max_eq_right hm.1]
  exact congrFun (he.symm.trans (tn w t)) y

public theorem Screen.bound (h : Screen b x.P n) (hx : x.Base r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v M, x.X 32 v M → ‖watch x b n (v, 0)‖ ≤ C * M := by
  obtain ⟨B, hB⟩ := eye_bound h
  obtain ⟨C, hC⟩ := (h.base hx).cost lo hx.high
  refine ⟨B * C, mul_nonneg hB.1 hC.solve.1, fun v M hv => ?_⟩
  rw [mul_assoc]
  exact hB.2 (hC.solve.2 ⟨hv,
    Shop.force_valid.mono Shop.force_valid.zero (Shop.state_valid.nonneg hv)⟩)

variable [Return.API]

omit [LabelAPI] [RunAPI] [Return.API] in
private theorem drop {f : Fields} {f' : Hy Fields}
    (hf : Conv (x.Y (32 + 1)) f f') : Conv (x.Y 32) f f' := by
  apply hf.map Shop.force_valid (f := .id)
  exact ⟨1, zero_le_one, fun _ _ h => by rw [one_mul]; exact Shop.force_of_le h (by norm_num)⟩

private theorem solve_conv (hx : x.Base r) (hy : x.Limit r y)
    {v : State} {v' : Hy State} (hv : Conv (x.X 32) v v')
    {f : Fields} {f' : Hy Fields} (hf : Conv (x.Y (32 + 1)) f f') :
    Conv (Wave 32 x.slab) (x.solve (v, f)) (y.solve (v', f')) := by
  have h := hx.dynamics.nearby hy
  obtain ⟨_, hb⟩ := h.cost hy lo hx.high
  apply ((Conv.prod hv.valid Shop.force_valid (a := (v, f))).mpr ⟨hv, drop hf⟩).apply (f' := y.solve)
    ⟨_, hb.mono (·.solve), Budget.base.of_bound (.const _)⟩
  exact ⟨Wave_valid, (hx.solve lo hx.high hv.mem (drop hf).mem).1.wave,
    h.solve le_rfl hx.high (.inl hx.room) hv.mem hf.mem⟩

public theorem Screen.row_conv (h : Screen b x.P n) (hx : x.Base r) (hy : x.Limit r y)
    {v : Cx State} {v' : Hy (Cx State)} (hv : Conv (x.X 32).cx v v')
    {f : Cx Fields} {f' : Hy (Cx Fields)} (hf : Conv ((long x n).Y (32 + 1)).cx f f') :
    Near (𝓝 (row x b n (v, f))) (row y b n (v', f')) := by
  have aux {s} {s' : Hy State} (hs : Conv (x.X 32) s s')
      {g} {g' : Hy Fields} (hg : Conv ((long x n).Y (32 + 1)) g g') :
      Conv Gauge.ofNorm (watch x b n (s, g)) (watch y b n (s', g')) := by
    refine ((solve_conv (h.base hx) (hy.rep _) hs hg).map Gauge.ofNorm_valid (eye_bound h)).congr ?_
    filter_upwards [hy.period] with i hp
    rw [← hp]
    rfl
  obtain ⟨v₁, v₂⟩ := (Conv.cx Shop.state_valid).mp hv
  obtain ⟨f₁, f₂⟩ := (Conv.cx Shop.force_valid).mp hf
  rw [← Conv.norm, ← Cx.ofNorm_cx, Conv.cx Gauge.ofNorm_valid]
  exact ⟨aux v₁ f₁, aux v₂ f₂⟩

public theorem kick_conv (hx : x.Base r) (hy : x.Limit r y)
    {f : Cx Fields} {f' : Hy (Cx Fields)} (hf : Conv (x.Y (32 + 1)).cx f f') :
    Conv (x.X 32).cx (Cx.map x.kick f) (Cx.map y.kick f') := by
  have h := hx.dynamics.nearby hy
  obtain ⟨_, hb⟩ := h.cost hy lo hx.high
  have aux {g} {g' : Hy Fields} (hg : Conv (x.Y (32 + 1)) g g') :
      Conv (x.X 32) (x.kick g) (y.kick g') :=
    (drop hg).apply (f' := y.kick) ⟨_, hb.mono (·.kick), Budget.base.of_bound (.const _)⟩
      ⟨Shop.state_valid, hx.kick_mem lo hx.high (drop hg).mem,
       h.kick le_rfl hx.high (.inl hx.room) hg.mem⟩
  obtain ⟨f₁, f₂⟩ := (Conv.cx Shop.force_valid).mp hf
  exact (Conv.cx Shop.state_valid).mpr ⟨aux f₁, aux f₂⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pencil
