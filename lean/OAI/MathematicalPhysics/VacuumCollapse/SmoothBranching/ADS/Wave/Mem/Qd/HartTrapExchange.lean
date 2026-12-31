module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd.HartTrapFields
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Exchange estimates for the field

Two sharpenings for variation of the emitting data:

* exchange smoothness: with a smooth receiver we can transfer regularity
  from source to output **plus one order**, including through arbitrary scale
  ratios;
* no loss of orders for varying one of the widths at comparable scales,
  even if consuming all the orders of one input.

Key base case in both: estimate the gradient of a potential, weighted by
the receiving datum. A local-energy argument, testing Green against a
localized multiple of the potential itself, gives an L² bound costing at
most logs even for arbitrarily unequal widths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

section
open scoped ZoomCalc.KGrow ZoomCalc.ZMove
open Ultra Set Filter
open scoped FastAdd
set_option linter.unusedSectionVars false

variable [Zoom] [ModeTheory] [RotateTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [ArcTheory] [RenderIntegrationTheory] [ElemTheory] [FourierTheory] [PhaseTheory]
  [LinChangeTheory] [PolarTheory]
  [TransferTheory] [FilterTheory]

open Wt
variable {w v u z V : Y → KC} {s t : K} {p q : ℝ}

variable {r A B : K}

abbrev di (i : Fin 2) := Wt.diff (yAxis i)
abbrev lap (V : Test KC) := di 0 (di 0 V) + di 1 (di 1 V)

/-! ### A localized energy bound -/

theorem ip_dif (hu : SoftZ u) (hv : SoftZ v) (i) :
    kip2 (di i u) v + kip2 u (di i v) = 0 := by
  rw [kip2_kc, kip2_kc, ←integralZ_add]
  refine volumeZ_dif (v := yAxis i) (hu.conj.mul hv).integrableZ
    (((softDiff hu _).conj.mul hv).add (hu.conj.mul (softDiff hv _))).integrableZ ?_
  exact fun x => ((hu.hasDifZ x (yAxis i)).linear flipC).mul (hv.hasDifZ x _)

abbrev flux (V u : Test KC) (i) :=
  kip2 (V * di i u) (di i V * u) + kip2 (V * u) (di i V * di i u)

theorem energy_id (h : QField p V) (hu : SoftZ u) (i) :
    ↑(knorm2 (di i V * u) ^ 2 : K) + flux V u i =
    -kip2 (V * u) (di i (di i V) * u) := by
  have d := field_dif h (yAxis i)
  have g := d.soft_mul hu
  have e := ip_dif (h.soft_mul hu) g i
  unfold di at e
  rw [field_product h hu, field_product d hu, kip2_add_left, kip2_add_right,
    g.integrableZ.kip2_self, add_comm (kip2 _ (_ * u)) (kip2 _ (_ * diff (yAxis i) u)),
    ← add_assoc, add_assoc (KC.ofK _)] at e
  exact eq_neg_of_add_eq_zero_left e

theorem ip_cost (hu : SoftZ u) (hv : SoftZ v) {f : Test K}
    (g : Cap univ f B) (k : ∀ x, (u x).abs * (v x).abs ≲ₖ f x) :
    (kip2 u v).abs ≲ₖ B := by
  rw [kip2_kc]
  exact g.integral (hu.conj.mul hv).integrableZ (fun _ _ => trivial)
    (fun x => by rw [KC.abs_mul, KC.abs_conj]; exact k x)

theorem flux_cost (h : QField p V) (hu : SoftZ u) (i)
    (a : knorm2 (V * di i u) ≲ₖ B) :
    (flux V u i).abs ≲ₖ B * knorm2 (di i V * u) := by
  have d := field_dif h (yAxis i)
  have f := softDiff hu (yAxis i)
  have g := ((cap_energy (S := univ) (h.soft_mul f).integrableZ).weaken a).mul
    (cap_energy (d.soft_mul hu).integrableZ)
  refine abs_add_cost (ip_cost (h.soft_mul f) (d.soft_mul hu) g (fun _ => .rfl))
    (ip_cost (h.soft_mul hu) (d.soft_mul f) g (fun x => ?_))
  simp only [Pi.mul_apply, KC.abs_mul]
  kgrow []

theorem absorb {x y : K} {f g z : KC}
    (e : ↑(x ^ 2 + y ^ 2:K) = z - (f + g))
    (l : f.abs ≲ₖ B * x) (m : g.abs ≲ₖ B * y) (k : z.abs ≲ₖ B ^ 2) :
    x ≲ₖ B ∧ y ≲ₖ B := by kgrow [e, l, m, k]

theorem energy_bound (h : QField p V) (hu : SoftZ u)
    (a : ∀ i, knorm2 (V * di i u) ≲ₖ B)
    (d : (kip2 (V * u) (lap V * u)).abs ≲ₖ B ^ 2)
    (i) : knorm2 (di i V * u) ≲ₖ B := by
  have f i := flux_cost h hu i (a i)
  rw [←KC.abs_neg] at d
  obtain ⟨x, y⟩ := absorb (by
    rw [KC.ofK_add, lap, add_mul, kip2_add_right, eq_sub_iff_add_eq, add_add_add_comm,
      energy_id h hu, energy_id h hu, neg_add]) (f 0) (f 1) d
  fin_cases i <;> assumption

/-! ### Scaling the field -/

abbrev atScale (r : K) (V : Test KC) (x : Y) := V (r • x)

/-- Field, with unrestricted disc price. -/
abbrev Field (V : Test KC) := ∃ p, QField p V

theorem Field.mul (h : Field V) (hu : SoftZ u) : SoftZ (V * u) :=
  h.choose_spec.soft_mul hu

theorem Field.grad (h : Field V) (i) : Field (di i V) :=
  ⟨_, field_dif h.choose_spec _⟩

theorem Field.scale (h : Field V) (r) : Field (atScale r V) := by
  obtain ⟨p, h⟩ := h
  obtain ⟨q, e⟩ := exists_price r
  refine ⟨p-q, h.lifts.comp (by zmove) (mapsTo_univ ..),
    fun y => (h.hol (r • y)).comp (by zmove) ?_⟩
  intro x hx
  rw [mem_disc, ←smul_sub]
  exact (e.smul_high (mem_disc.mp hx)).mono (by linarith)

theorem Field.d (h : Field V) (x i) : HasDifZ V x (yAxis i) (di i V x) :=
  (field_at h.choose_spec x).hasDifZ _

theorem Field.di_scale (h : Field V) (r i) :
    di i (atScale r V) = r • atScale r (di i V) := by
  funext x
  have l := field_at h.choose_spec (r • x)
  exact ((HasDifZ.id.const_smul r).comp l).difZ.trans (l.difZLinear.map_smul r _)

theorem Field.di_smul (h : Field V) (r:K) (i) :
    di i (r • V) = r • di i V :=
  funext fun x => ((h.d x i).const_smul r).difZ

theorem Field.lap_mul (h : Field V) (hu : SoftZ u) :
    SoftZ (lap V * u) := by
  rw [lap, add_mul]
  exact (((h.grad _).grad _).mul hu).add (((h.grad _).grad _).mul hu)

theorem Field.lap_scale (h : Field V) (r x) :
    lap (atScale r V) x = r • r • lap V (r • x) := by
  simp only [lap, h.di_scale, ((h.grad _).scale _).di_smul, (h.grad _).di_scale,
    Pi.add_apply, Pi.smul_apply, smul_add]

theorem cap_scale (hu : SoftZ u) (hr : r ≠ 0) (a) :
    Cap2 univ (fun x => (r • u (r • x)).abs) (sob a u) := by
  have l := cap_energy (S := univ) (dsoft hu r⁻¹).integrableZ
  rw [knd hu (inv_ne_zero hr)] at l
  simp only [qDil, inv_inv] at l
  exact l.weaken (lowB hu a)

theorem field_P (hu : SoftZ u) (c) : Field (P c u) :=
  let ⟨_, h⟩ := Pin.potential_field hu
  ⟨_, h.add (.const _)⟩

theorem di_P (hu : SoftZ u) (c i) :
    di i (P c u) = di i (logPotential u) :=
  funext fun x =>
    ((((pot_local hu x).hasDifZ _).add (.const _)).difZ.trans (add_zero _))

theorem lap_P (hu : SoftZ u) (c x) :
    lap (P c u) x = (2 * K.pi) • u x := by
  rw [lap, di_P hu c 0, di_P hu c 1, ←lap_logPotential hu x, Fin.sum_univ_two]
  rfl

variable {a b c j : ℕ}

abbrev emit (r k : K) (w v : Test KC) := atScale r (P k (w * v))

theorem field_emit (hw : SoftZ w) (hv : SoftZ v) (r k) :
    Field (emit r k w v) :=
  (field_P (hw.mul hv) k).scale r

section
variable (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
  (hr : r ≠ 0) (h : 2 ≤ max a b)
include hw hv hu hr h

theorem source_energy (k) :
    (kip2 (emit r k w v * u) (lap (emit r k w v) * u)).abs
    ≲ₖ (logs r k * sob a w * sob b v * sob 3 u) ^ 2 := by
  have e := field_emit hw hv r k
  have cap := ((cap_scale hw hr a).mul (cap_scale hv hr b)).scale
    (logs r k * sob a w * sob b v * sob 3 u ^ 2)
  refine (ip_cost (e.mul hu) (e.lap_mul hu) cap ?_).trans ?_
  · intro x
    unfold emit
    rw [Pi.mul_apply, KC.abs_mul, Pi.mul_apply, KC.abs_mul,
      (field_P (u := w * v) (hw.mul hv) k).lap_scale, lap_P (u := w * v) (hw.mul hv),
      Pi.mul_apply, atScale]
    have f : (1 + knorm x) * (u x).abs ≲ₖ sob 3 u := by
      simpa using weighted (B := Budget.base) hu 1 x
    kgrow [knorm_nonneg x, f, P_growth hw hv h hr k x]
  · kgrow []

theorem emit_energy (k) :
    knorm2 (emit r k w v * u) ≲ₖ logs r k * sob a w * sob b v * sob 1 u :=
  field_l2 (field_emit hw hv r k).choose_spec hu
    (fun x => by rw [pow_one]; exact P_growth hw hv h hr k x)

theorem energy_di_emit (k i) :
    knorm2 (di i (emit r k w v) * u) ≲ₖ logs r k * sob a w * sob b v * sob 3 u :=
  energy_bound (field_emit hw hv r k).choose_spec hu
    (fun i => (emit_energy hw hv (softDiff hu _) hr h k).trans
      (.mul .rfl ((diffB hu 1 i).trans (monoB hu (by decide)))))
    (source_energy hw hv hu hr h k) i

end

/-! ### Sobolev recurrence

We formulate it once for two uses.
* Potential. One extra order beyond the recurrence level; require
  a smooth receiver. The base follows by estimating a differentiated
  field in L² by energy.
* Source width variation. No extra orders but no need for a smooth
  receiver either. To close the recurrence here we use a family
  (gradient kernels with optional source weight).

In both cases, a field derivative passes to a derivative on one of
the emitting inputs (possibly plus an auxiliary field in the family),
times the scale ratio.
-/

@[expose] def Orders (gain level a b c : ℕ) :=
  level ≤ a ∧ level ≤ b ∧ level + 8 * gain ≤ c ∧
  level + 8 ≤ a + b ∧ level + 8 ≤ b + c ∧ level + 8 ≤ c + a

abbrev Op := Test KC → Test KC → Test KC

@[expose] def Cost (F : Op) (B : K) (n j : ℕ) :=
  ∀ ⦃w v u⦄, SoftZ w → SoftZ v → SoftZ u → ∀ {a b c}, Orders n j a b c →
    sob (n + j) (F w v * u) ≲ₖ B * sob a w * sob b v * sob c u

structure Recurrence {ι : Type} (F : ι → Op) (r B : K) (n : ℕ) : Prop where
  field : ∀ l ⦃w v⦄, SoftZ w → SoftZ v → Field (F l w v)
  base : ∀ l, Cost (F l) B n 0
  dif : ∀ l ⦃w v⦄, SoftZ w → SoftZ v → ∀ i, ∃ k, ∃ c : K, c ≲ₖ 1 ∧
    di i (F l w v) = r • (F l (di i w) v + F l w (di i v) + c • F k w v)

theorem times_r (r x y z : K) (h : sob j u ≲ₖ A * x * y * z) :
    sob j (r • u) ≲ₖ rate r * A * x * y * z := by
  rw [sob_scaleK]
  kgrow [h]

variable {ι : Type} {F : ι → Op} {n : ℕ}

theorem Recurrence.step (h : Recurrence F r B n) (ih : ∀ k, Cost (F k) A n j)
    (l) : Cost (F l) (rate r * A) n (j + 1) := by
  intro w v u hw hv hu a b c o
  unfold Orders at o
  cases a with | zero => omega | succ a =>
  cases b with | zero => omega | succ b =>
  cases c with | zero => omega | succ c =>
  have e : Orders n j (a + 1) (b + 1) (c + 1) := by unfold Orders; omega
  have d : Orders n j (a + 1) (b + 1) c := by unfold Orders; omega
  have f := h.field l hw hv
  have g : A * sob (a + 1) w * sob (b + 1) v ≲ₖ rate r * A * sob (a + 1) w * sob (b + 1) v := by kgrow []
  refine field_step f.choose_spec hu
    (((lowB (f.mul hu) _).trans (ih l hw hv hu e)).trans (g.mul .rfl))
    (fun i => (ih l hw hv (softX hu i) d).trans (g.mul (xB hu c i)))
    (fun i => (ih l hw hv (softDiff hu _) d).trans (g.mul (diffB hu c i)))
    (fun i => ?_)
  obtain ⟨k, s, p, t⟩ := h.dif l hw hv i
  change sob _ (di i _ * u) ≲ₖ _
  rw [t, smul_mul_assoc, add_mul, add_mul, smul_mul_assoc]
  apply times_r
  have a' := softDiff hw (yAxis i)
  have b' := softDiff hv (yAxis i)
  have A' := (h.field l a' hv).mul hu
  have B' := (h.field l hw b').mul hu
  refine addB (A'.add B') (((h.field k hw hv).mul hu).const_smul s)
    (addB A' B' ?_ ?_) (constB (ih k hw hv hu e) p)
  · exact (ih l a' hv hu (by unfold Orders; omega)).trans
      (.mul (.mul (.mul .rfl (diffB hw a i)) .rfl) .rfl)
  · exact (ih l hw b' hu (by unfold Orders; omega)).trans
      (.mul (.mul .rfl (diffB hv b i)) .rfl)

theorem Recurrence.cost (h : Recurrence F r B n) (j : ℕ) :
    ∀ l, Cost (F l) (rate r ^ j * B) n j := by
  induction j with
  | zero => rw [pow_zero, one_mul]; exact h.base
  | succ j ih => rw [pow_succ', mul_assoc]; exact h.step ih

/-! ### Exchange gain -/

theorem emit_di (hw : SoftZ w) (hv : SoftZ v) (r k i) :
    di i (emit r k w v) = r • (emit r k (di i w) v + emit r k w (di i v)) := by
  have l : SoftZ (w * v) := hw.mul hv
  rw [emit, (field_P l k).di_scale, di, P_dif l, diff_mul hw hv, P_add]
  rfl

theorem field_first (h : Field V) (hu : SoftZ u)
    (l : knorm2 (V * u) ≲ₖ B)
    (m : ∀ i, knorm2 (V * X i u) ≲ₖ B)
    (d : ∀ i, knorm2 (V * di i u) ≲ₖ B)
    (g : ∀ i, knorm2 (di i V * u) ≲ₖ B) :
    sob 1 (V * u) ≲ₖ B := by
  refine field_step h.choose_spec hu l (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · rw [zero_order (h.mul (softX hu i))]; exact m i
  · rw [zero_order (h.mul (softDiff hu _))]; exact d i
  · change sob 0 (di i V * u) ≲ₖ B
    rw [zero_order ((h.grad i).mul hu)]
    exact g i

theorem emit_rec (hr : r ≠ 0) (k) :
    Recurrence (fun _ : Unit => emit r k) r (logs r k) 1 where
  field _ _ _ hw hv := field_emit hw hv r k
  dif _ _ _ hw hv i := ⟨(), 0, by kgrow [], by rw [zero_smul, add_zero, emit_di hw hv]⟩
  base _ _ _ _ hw hv hu a b c h := by
    unfold Orders at h
    have e : 2 ≤ max a b := by omega
    have d := monoB (B := Budget.base) hu (show 2 ≤ c by omega)
    exact field_first (field_emit hw hv r k) hu
      ((emit_energy hw hv hu hr e k).trans (.mul .rfl (monoB hu (by omega))))
      (fun i => (emit_energy hw hv (softX hu i) hr e k).trans (.mul .rfl ((xB hu 1 i).trans d)))
      (fun i => (emit_energy hw hv (softDiff hu _) hr e k).trans (.mul .rfl ((diffB hu 1 i).trans d)))
      (fun i => (energy_di_emit hw hv hu hr e k i).trans (.mul .rfl (monoB hu (by omega))))

abbrev ket (θ : K) (w : Test KC) := qRot (-θ) w

theorem trap_emit (hw : SoftZ w) (hv : SoftZ v) (ht : t ≠ 0) (s θ) (u : Test KC) :
    logTrap s t θ w v u =
    qRot θ (emit (s/t) (K.log t) (ket θ w) (bra θ v) * ket θ u) := by
  rw [logTrap_qAct, pot_P hw hv ht, cross_pair]
  rfl

theorem gain (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0)
    (j a b : ℕ) (m : j ≤ a) (n : j ≤ b) (p : j + 8 ≤ a + b) (θ) :
    sob (j + 1) (logTrap s t θ w v u) ≲ₖ rate (s/t) ^ j * logs s (K.log t) *
      sob a w * sob b v * sob (j + 8) u := by
  have h := emit_rec (div_ne_zero hs ht) (K.log t)
  have l := rsoft hw (-θ)
  have i := bra_soft hv θ
  have k := rsoft hu (-θ)
  rw [trap_emit hw hv ht]
  unfold ket
  rw [sob_rot ((h.field () l i).mul k), Nat.add_comm,
    ←sob_rot hw _ (-θ), ←sob_bra hv θ, ←sob_rot hu _ (-θ)]
  exact (h.cost j () l i k (by unfold Orders; omega)).trans
    (.mul (.mul (.mul (.mul .rfl (logs_div hs ht)) .rfl) .rfl) .rfl)

/-! ### Gradient kernel, including a source-weighted version -/

abbrev probe (r : K) (i) (u : Test KC) :=
  atScale r (di i (logPotential u))

theorem probe_field (hu : SoftZ u) (r i) : Field (probe r i u) :=
  (Field.grad (Pin.potential_field hu) i).scale r

theorem probe_P (hu : SoftZ u) (r i k) :
    probe r i u = atScale r (P k (di i u)) := by
  rw [probe, ←di_P hu k, di, P_dif hu]

theorem probe_add (hu : SoftZ u) (hv : SoftZ v) (r i) :
    probe r i (u + v) = probe r i u + probe r i v := by
  have h : di i (u + v) = di i u + di i v :=
    funext fun x => ((hu.hasDifZ x _).add (hv.hasDifZ x _)).difZ
  rw [probe_P (u := u + v) (hu.add hv) _ _ 0, h, P_add, probe_P hu _ _ 0, probe_P hv _ _ 0]
  rfl

theorem probe_di (hu : SoftZ u) (r i j) :
    di j (probe r i u) = r • probe r i (di j u) := by
  have h : di j (di i u) = di i (di j u) :=
    funext fun x => (hu.holAt x).difZ_comm _ _
  have d : SoftZ (di i u) := softDiff hu _
  rw [probe_P hu _ _ 0, (field_P d _).di_scale, probe_P (u := di j u) (softDiff hu _) _ _ 0, ←h,
    di, P_dif d]

theorem probe_low (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u) (r i) :
    knorm2 (probe r i (w * v) * u) ≲ₖ sob 2 w * sob 2 v * sob 0 u := by
  have d : SoftZ (w * v) := hw.mul hv
  refine field_l2 (probe_field d r i).choose_spec hu (fun x => ?_)
  rw [pow_zero, mul_one, probe, atScale, di, Wt.diff]
  simpa only [axis_one, one_mul] using
    pot_grad d (strong hw hv (duo_sob hv)) (r • x) (yAxis i)

abbrev probeRate (r : K) := (1 + |K.log r|) * rate r⁻¹

theorem probe_energy (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hr : r ≠ 0) (h : 2 ≤ max a b) (i) :
    knorm2 (probe r i (w * v) * u) ≲ₖ probeRate r * sob a w * sob b v * sob 3 u := by
  have d : SoftZ (w * v) := hw.mul hv
  have f := energy_di_emit hw hv hu hr h 0 i
  rw [emit, (field_P d _).di_scale, di_P d, smul_mul_assoc, knorm2_smulK] at f
  unfold probe
  kgrow [f, hr]

theorem probe_base (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hr : r ≠ 0)
    (h : 7 ≤ a + b) (f : 7 ≤ b + c) (g : 7 ≤ c + a) (i) :
    knorm2 (probe r i (w * v) * u) ≲ₖ probeRate r * sob a w * sob b v * sob c u := by
  by_cases e : 3 ≤ c
  · exact (probe_energy hw hv hu hr (by omega) i).trans (.mul .rfl (monoB hu e))
  refine (probe_low hw hv hu r i).trans (.mul (.mul ?_ (monoB hv (by omega))) (monoB hu (by omega)))
  exact (monoB hw (show 2 ≤ a by omega)).trans (by kgrow [])

theorem x_left (w v : Test KC) (i) : X i (w * v) = X i w * v :=
  funext fun _ => (smul_mul_assoc ..).symm

theorem probe_base_x (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hr : r ≠ 0) (h : Orders 0 0 a b c) (i) :
    knorm2 (probe r i (X i (w * v)) * u) ≲ₖ probeRate r * sob a w * sob b v * sob c u := by
  unfold Orders at h
  cases a with
  | succ a =>
    rw [x_left]
    exact (probe_base (softX hw i) hv hu hr (by omega) (by omega) (by omega) i).trans
      (.mul (.mul (.mul .rfl (xB hw a i)) .rfl) .rfl)
  | zero =>
    cases b with | zero => omega | succ b =>
    rw [x_right]
    exact (probe_base hw (softX hv i) hu hr (by omega) (by omega) (by omega) i).trans
      (.mul (.mul .rfl (xB hv b i)) .rfl)

theorem x_add (i) (w v : Test KC) : X i (w + v) = X i w + X i v :=
  funext fun _ => smul_add ..

theorem di_x (hu : SoftZ u) (i j) :
    di j (X i u) = X i (di j u) + yAxis j i • u := by
  funext x
  have h : HasDifZ (fun x:Y => x i) x (yAxis j) (yAxis j i) :=
    (HasDifZ.id (x := x) (v := yAxis j)).linear (LinearMap.proj i)
  exact (h.smul (hu.hasDifZ x _)).difZ.trans (add_comm ..)

@[expose] def scopePair (r : K) (i) (b : Bool) (w v : Test KC) :=
  probe r i (if b then X i (w * v) else w * v)

theorem pair_field (hw : SoftZ w) (hv : SoftZ v) (r i b) :
    Field (scopePair r i b w v) := by
  apply probe_field
  split
  · exact softX (hw.mul hv) i
  · exact hw.mul hv

theorem scope_rec (hr : r ≠ 0) (i) :
    Recurrence (scopePair r i) r (probeRate r) 0 where
  field b _ _ hw hv := pair_field hw hv r i b
  base b _ _ _ hw hv hu a k c h := by
    rw [Nat.zero_add, zero_order ((pair_field hw hv r i b).mul hu)]
    cases b
    · unfold Orders at h
      exact probe_base hw hv hu hr (by omega) (by omega) (by omega) i
    · exact probe_base_x hw hv hu hr h i
  dif b w v hw hv j := by
    have d : SoftZ (w * v) := hw.mul hv
    have l : SoftZ (di j w * v) := (softDiff hw _).mul hv
    have m : SoftZ (w * di j v) := hw.mul (softDiff hv _)
    have e : di j (w * v) = di j w * v + w * di j v := diff_mul hw hv _
    cases b
    · refine ⟨false, 0, by kgrow [], ?_⟩
      rw [zero_smul, add_zero]
      change di j (probe _ _ (w * v)) = _
      rw [probe_di d, e, probe_add l m]
      rfl
    · refine ⟨false, yAxis j i, .of_abs_le (by simpa only [axis_one, abs_one] using coord_le (yAxis j) i), ?_⟩
      change di j (probe _ _ (X i (w * v))) = _
      rw [probe_di (softX d i), di_x d, e, x_add]
      have f : SoftZ (X i (di j w * v) + X i (w * di j v)) := (softX l i).add (softX m i)
      rcases show yAxis j i = 0 ∨ yAxis j i = 1 by simp [yAxis, Pi.single_apply]; tauto with c|c
      · rw [c, zero_smul, zero_smul, add_zero, add_zero, probe_add (softX l i) (softX m i)]
        rfl
      · rw [c, one_smul, one_smul, probe_add f d, probe_add (softX l i) (softX m i)]
        rfl

/-! ### Width variation

The derivative on the source side is minus the potential of
div(x φ), thus a sum of weighted probes up to sign. -/

theorem ket_pump (hw : SoftZ w) (θ) :
    ket θ (pump θ w) = qDilGen (ket θ w) := rpump hw θ

theorem bra_pump (hw : SoftZ w) (θ) :
    bra θ (pump θ w) = qDilGen (bra θ w) := by
  funext y
  rw [bra, rpump hw, qDilGen, qDilGen, map_neg, map_add]
  have e : difZ (bra θ w) y y = conj (difZ (ket θ w) y y) :=
    (((rsoft hw (-θ)).hasDifZ y y).linear flipC).difZ
  rw [e]

theorem div_value (hu : SoftZ u) (x) :
    di 0 (X 0 u) x + di 1 (X 1 u) x =
    difZ u x x + (u x + u x) := by
  have f i : yAxis i i = 1 := by simp [yAxis]
  rw [di_x hu, di_x hu, f, f, one_smul, Pi.add_apply, Pi.add_apply, add_add_add_comm,
    ←Polar.dif_resolve (hu.holAt x), Fin.sum_univ_two]
  rfl

theorem dil_div (hw : SoftZ w) (hv : SoftZ v) :
    qDilGen w * v + w * qDilGen v =
    -(di 0 (X 0 (w * v)) + di 1 (X 1 (w * v))) := by
  funext x
  have d : difZ (w * v) x x = _ := ((hw.hasDifZ x x).mul (hv.hasDifZ x x)).difZ
  rw [Pi.neg_apply, Pi.add_apply, Pi.add_apply, div_value (u := w * v) (hw.mul hv), d]
  simp only [Pi.mul_apply, qDilGen]
  ring

theorem P_neg (c) (u : Test KC) : P c (-u) = -P c u := by
  funext x
  rw [Pi.neg_apply, P, P, neg_add, logPotential, logPotential, charge, charge, ←smul_neg,
    ←integralZ_neg, ←logPair_neg]
  rfl

abbrev widthForce (r) (w v : Test KC) :=
  -(scopePair r 0 true w v + scopePair r 1 true w v)

theorem at_add (r) (w v : Test KC) :
    atScale r (w + v) = atScale r w + atScale r v := rfl

theorem at_neg (r) (w : Test KC) : atScale r (-w) = -atScale r w := rfl

theorem scope_true (r i) (w v : Test KC) :
    scopePair r i true w v = probe r i (X i (w * v)) := rfl

theorem emit_width (hw : SoftZ w) (hv : SoftZ v) (r k) :
    emit r k (qDilGen w) v + emit r k w (qDilGen v) =
    widthForce r w v := by
  have h (i) : SoftZ (X i (w * v)) := softX (hw.mul hv) i
  rw [emit, emit, ←at_add, ←P_add, dil_div hw hv, P_neg, P_add, at_neg, at_add,
    widthForce, scope_true, scope_true, probe_P (h 0) r _ k, probe_P (h 1) r _ k]

section
variable (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)

include hw hv hu

theorem width_soft (r) : SoftZ (widthForce r w v * u) := by
  rw [widthForce, neg_mul, add_mul]
  exact (((pair_field hw hv r ..).mul hu).add ((pair_field hw hv r ..).mul hu)).neg

theorem width_cost (hr : r ≠ 0) (o : Orders 0 j a b c) :
    sob j (widthForce r w v * u) ≲ₖ rate r ^ j * probeRate r * sob a w * sob b v * sob c u := by
  have h i := (scope_rec hr i).cost j true hw hv hu o
  simp only [Nat.zero_add] at h
  rw [widthForce, neg_mul, sob_neg, add_mul]
  exact addB ((pair_field hw hv r ..).mul hu) ((pair_field hw hv r ..).mul hu) (h 0) (h 1)

variable (hs : s ≠ 0) (ht : t ≠ 0)
include hs ht

theorem width_t (θ) :
    logTrapβ [.t] s t θ w v u =
    qRot θ (widthForce (s/t) (ket θ w) (bra θ v) * ket θ u) := by
  have l : SoftZ (ket θ w) := rsoft hw _
  rw [β_t hw hv hu hs ht (by simp), logTrapβ_nil,
    trap_emit (pump_s hw _) hv ht, trap_emit hw (pump_s hv _) ht,
    ket_pump hw, bra_pump hv, ←qRot_add_state, ←add_mul, emit_width l (bra_soft hv _)]

theorem width_t_cost (o : Orders 0 j a b c) (θ) :
    SoftZ (logTrapβ [.t] s t θ w v u) ∧
    sob j (logTrapβ [.t] s t θ w v u) ≲ₖ
      rate (s/t) ^ j * probeRate (s/t) * sob a w * sob b v * sob c u := by
  rw [width_t hw hv hu hs ht]
  unfold ket
  have h := width_soft (rsoft hw (-θ)) (bra_soft hv θ) (rsoft hu (-θ)) (s/t)
  rw [sob_rot h, ←sob_rot hw _ (-θ), ←sob_bra hv θ, ←sob_rot hu _ (-θ)]
  exact ⟨rsoft h θ, width_cost (rsoft hw _) (bra_soft hv _) (rsoft hu _) (div_ne_zero hs ht) o⟩

theorem width (i) (ne : i ≠ TrapD.angle) (j a b c : ℕ)
    (x : j ≤ a) (y : j ≤ b) (z : j ≤ c)
    (f : j + 8 ≤ a + b) (g : j + 8 ≤ b + c) (e : j + 8 ≤ c + a) (θ) :
    sob j (logTrapβ [i] s t θ w v u) ≲ₖ
      rate (s/t) ^ j * (1 + |K.log (s/t)|) * rate (t/s) * sob a w * sob b v * sob c u := by
  have d : Orders 0 j a b c := ⟨x, y, z, f, g, e⟩
  obtain ⟨l, m⟩ := width_t_cost hw hv hu hs ht d θ
  rw [probeRate, inv_div, ←mul_assoc] at m
  cases i with
  | angle => contradiction
  | t => exact m
  | s =>
    rw [β_s hw hv hu hs ht, ite_eq_left rfl]
    refine subB (hu.const_smul (kip2 v w)) l ?_ m
    rw [sob_scale]
    exact ((kip_bound hw hv a b).mul (monoB hu z)).trans (by kgrow [rate_cost (s/t) j])

end

end

open Qd
open scoped FastAdd

theorem providesForce [ModeTheory] [RotateTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [ArcTheory] [RenderIntegrationTheory] [ElemTheory] [FourierTheory] [PhaseTheory]
  [LinChangeTheory] [PolarTheory]
  [TransferTheory] [FilterTheory] : ForceTheory where
  soft_qCross := cross_s
  twin_qCross := cross_twin
  integralZ_qCross := cross_mass
  liftsOn_qTest l m h k := Bundle.test ⟨l, _, h⟩ ⟨m, _, k⟩
  arc_qTest h k f b i p e := Strand.test ⟨h, b⟩ ⟨k, i⟩ p ⟨f, e⟩
  field_qPot := pot_field
  liftsOn_qPot l m h k f g i n := scaled_lift f g n (Bundle.cross ⟨l, _, h⟩ ⟨m, _, k⟩ i)
  qPot_eq h k _ n := pot_eq h k n _
  qPot_zero h k _ n := pot_zero h k n _
  qPot_orth h k _ _ _ e := pot_orth h k e _ _
  twin_qPot h k _ _ e := pot_twin h k e _ _
  conj_qPot _ _ _ _ θ := conj_pot _ _ θ _ _
  qPot_mul_t h k _ _ _ _ θ := pot_stretch h k _ _ θ _
  qPot_mul h k _ n _ c := pot_mul h k n c _
  band_qAct := act_b
  soft_qAct := act_s
  liftsOn_qAct j h b k l := (Bundle.act ⟨h, _, k⟩ j b l).lifts
  qAct_const := act_const
  kip2_qAct := act_ip

  qCenterβ_nil h k l _ n := center_nil h k l n _
  qCenterβ_s h k l a b _ f θ := c_s h k l (X := (_, _, θ)) ⟨a, b⟩ f
  qCenterβ_t h k l a b _ f θ := c_t h k l (X := (_, _, θ)) ⟨a, b⟩ f
  qRot_qCenterβ h k l a b d θ := c_rot h k l (X := (_, _, θ)) ⟨a, b⟩ d
  arc_qCenterβ h k l f g j b i m hp hq rate s t a d :=
    let ⟨_, _, e, c⟩ := setup f g j hp hq rate s t a
    c_arc ⟨h, b⟩ ⟨k, i⟩ ⟨l, m⟩ e c d
  hasDifZ_qCenterβ_arc h k l f g j w v u hx a b _ e c :=
    c_chain h k l f g j w v u hx a b e c

  lifts_qSize := size_lift
  lifts_qMoment := moment_lift
  lifts_qDip := dip_lift
  abs_qTest := test_bound
  abs_qDip := dip_bound
  abs_qMoment := moment_bound
  qMoment_zero := moment_zero
  qFee_nonneg := fee_nonneg
  qFee_sqrt := fee_sqrt
  qFee_log := fee_log
  abs_qError h k l m a b _ f _ _ n θ :=
    error_bound h k l m a b f n (couple_size l m θ)
  abs_qError_smooth h k l m a b _ f _ _ n θ :=
    error_bound h k l m a b f n (couple_cross l m θ)
  abs_qError_dip := error_dip
  abs_qError_twin h k l m a b e _ f := error_twin h k l m a b e f
  field_qGrad h i := field_dif h (yAxis i)
  field_qTaylor := field_tay
  qGrad_qTaylor h i k := funext fun y => (dif_tay (field_at h 0) y (yAxis i) k).difZ
  kAnnih_qAct := act_ann
  sob_field_mul := field_mul
  sob_qAct := act_cost
  qPin_nonneg := pin_nonneg
  qPin_le := pin_upper
  qPin_lower := pin_lower
  qCPot_upper h k _ b e := cp_upper h k b e _
  dif_qCPot_upper h k _ b e := cp_dif_upper h k b e _
  iter_qPot h k _ b θ _ p := pot_jet h k b p _ θ
  qCPot_lower h _ b e l r := Pin.cp_lower h b e l r _
  fieldBound_qCPot h k _ b := cp_narrow h k b
  fieldBound_qPot_tail h k _ b := pot_tail h k b
  sob_qCenterβ := center_narrow
  fieldBound_qPot := field_coarse
  fieldBound_qPot_ref h k a b _ := coarse_ref h k a b
  sob_logTrap_gain := gain
  sob_logTrap_width := width

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Qd.providesForce

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd
