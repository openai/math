module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.PressureEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.WSharp
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.InnerPressureAndFaces
import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffDisc
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuationToEmission.CurrentPump
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.BroadInversion.Pressure

open Analysis.AsymptoticField Packet Set Filter ExteriorPotential Topology
open scoped FastPack

variable [Scale]

theorem limit_tangent {s : Set 𝓡} (hs : s ∈ 𝓝 0)
    {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [CompleteSpace X] [IsUltrametricDist X]
    {f : ℕ → 𝓡 → X} {g}
    (hf : ∀ n, RigOn (f n) s)
    (hg : ∀ t ∈ s, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    Tendsto (fun n => deriv (f n) 0) atTop (𝓝 (deriv g 0)) := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨a, ha⟩ := NormSurj.exists_eq (K := 𝓡) hr
  have ne : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ hr)
  have inc t (ht : ‖t‖ < 1) : a * t ∈ s := by
    apply h
    rw [Metric.mem_ball, dist_zero_right, norm_mul, ha]
    exact mul_lt_of_lt_one_right hr ht
  have lim := Disc.tendsto_dcoeff (f := fun t => g (a * t))
    (fun n => hf n ((Disc.const _).mul .id) inc)
    (fun t ht => hg _ (inc t ht)) 1
  simpa only [dcoeff_one, deriv_comp_mul_left, mul_zero, inv_smul_smul₀ ne] using lim.const_smul a⁻¹

structure Book where
  domain : Set 𝓡
  nhds : domain ∈ 𝓝 0
  label : Label
  M : ℝ
  nonneg : 0 ≤ M

namespace Book

variable (p : Book)

def pick (m n : ℕ) := if Label.m p.label = 0 then m else n

/-- Three credits on the curve: nominal credit a (also carrying
smallness if tagged); tangent credit b if mean label, c otherwise. -/
structure Ok (f : 𝓡 → Skt) (tag : Bool) (a b c : ℕ) : Prop where
  rig : RigOn f p.domain
  still : Still (f 0) tag a
  charge : (atBase p.label).Charge p.M (deriv f 0) (p.pick b c)

namespace Ok

variable {p} {f g : 𝓡 → Skt} {t u : Bool} {a b c d e r : ℕ}

theorem rear (hf : p.Ok f t a b c) : Rear (deriv f 0) := hf.charge.bill.rear

theorem varies (hf : p.Ok f t a b c) : Var f (f 0) (deriv f 0) :=
  Var.at_zero hf.rig p.nhds rfl

theorem ofVar (rig : RigOn f p.domain) {x dx}
    (v : Var f x dx) (s : Still x t a)
    (h : (atBase p.label).Charge p.M dx (p.pick b c)) : p.Ok f t a b c :=
  ⟨rig, v.zero.symm ▸ s, v.deriv.deriv.symm ▸ h⟩

theorem down (hf : p.Ok f t a b c) (ha : d ≤ a := by decide) (hb : e ≤ b := by decide)
    (hc : r ≤ c := by decide) : p.Ok f t d e r :=
  ⟨hf.rig, hf.still.weaken ha, hf.charge.weaken (by unfold pick; split <;> assumption)⟩

theorem pure {x : Skt} (hx : Still x t a) : p.Ok (fun _ => x) t a b c :=
  ofVar (.const _) (.const _) hx (.zero p.nonneg)

theorem zero : p.Ok (fun _ => 0) t a b c :=
  .pure fun _ => Tier.zero.mono (cost_nn t a)

theorem one : p.Ok (fun _ => 1) false 0 b c :=
  .pure fun _ => Tier.one.mono (by simp [cost, amp])

theorem add (hf : p.Ok f t a b c) (hg : p.Ok g t a b c) :
    p.Ok (fun z => f z + g z) t a b c :=
  ofVar (hf.rig.add hg.rig) (hf.varies.add hg.varies)
    (fun i => (hf.still i).add_same (hg.still i)) (hf.charge.add hg.charge)

theorem neg (hf : p.Ok f t a b c) : p.Ok (fun z => -f z) t a b c :=
  ofVar hf.rig.neg hf.varies.neg (fun i => (hf.still i).neg) hf.charge.neg

theorem sub (hf : p.Ok f t a b c) (hg : p.Ok g t a b c) :
    p.Ok (fun z => f z - g z) t a b c := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem twice (hf : p.Ok f t a b c) : p.Ok (fun z => 2 * f z) t a b c := by
  simp only [two_mul]
  exact hf.add hf

theorem via (hf : p.Ok f t a b c) {L : Skt →L[𝓒] Skt}
    (s : Still (L (f 0)) t d)
    (h : (atBase p.label).Charge p.M (L (deriv f 0)) (p.pick e r)) :
    p.Ok (fun z => L (f z)) t d e r :=
  ofVar (hf.rig.cmap L) (hf.varies.cmap L) s h

theorem csmul (hf : p.Ok f t a b c) {z : 𝓒} (hz : ‖z‖ ≤ 1) :
    p.Ok (fun u => z • f u) t a b c := by
  let L : Skt →L[𝓒] Skt := z • .id ..
  exact hf.via (L := L)
    (fun i => ((hf.still i).csmul z).mono (mul_le_of_le_one_left (cost_nn _ _) hz))
    ((hf.charge.csmul z).mono (mul_le_of_le_one_left p.nonneg hz))

theorem half : p.Ok (fun _ => half) false 0 b c :=
  one.csmul (by rw [norm_inv]; simp)

theorem limit {s : ℕ → 𝓡 → Skt} (h : ∀ n, p.Ok (s n) t a b c)
    (lt : ∀ x ∈ p.domain, Tendsto (fun n => s n x) atTop (𝓝 (f x))) :
    p.Ok f t a b c :=
  ⟨.of_tendsto (fun n => (h n).rig) lt, fun i => Tier.limit (lt 0 (mem_of_mem_nhds p.nhds))
    (.of_forall fun n => (h n).still i),
   View.Charge.closed.mem_of_tendsto (limit_tangent p.nhds (fun n => (h n).rig) lt)
    (.of_forall fun n => (h n).charge)⟩

theorem series {s : ℕ → 𝓡 → Skt} (h : ∀ n, p.Ok (s n) t a b c)
    (lt : ∀ x ∈ p.domain, HasSum (fun i => s i x) (f x)) : p.Ok f t a b c := by
  refine limit (s := fun n x => ∑ i ∈ Finset.range n, s i x) ?_
    (fun _ hx => (lt _ hx).tendsto_sum_nat)
  intro n
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact zero
  | succ n ih => simp only [Finset.sum_range_succ]; exact ih.add (h n)

/-- Product rule: charge the two first-order terms. -/
theorem mul (hf : p.Ok f t a b c) (hg : p.Ok g u d e r) :
    p.Ok (fun x => f x * g x) (t || u) (a + d) (min (a + e) (d + b)) (min (a + r) (d + c)) := by
  refine ofVar (hf.rig.mul hg.rig) (hf.varies.mul hg.varies) (hf.still.mul hg.still) ?_
  rw [mul_comm (deriv _ _)]
  refine .add ((hf.charge.times hg.still).weaken ?_) ((hg.charge.times hf.still).weaken ?_)
  · unfold pick; split <;> exact min_le_right ..
  · unfold pick; split <;> exact min_le_left ..

theorem sq (hf : p.Ok f t a b c) :
    p.Ok (fun z => f z ^ 2) t (a + a) (a + b) (a + c) := by
  simp only [pow_two]
  simpa only [min_self, Bool.or_self] using hf.mul hf

theorem pow (hf : p.Ok f false 0 b c) (n : ℕ) :
    p.Ok (fun z => f z ^ n) false 0 b c := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih =>
    simp only [pow_succ]
    simpa only [min_self, Nat.zero_add, Bool.or_self] using ih.mul hf

theorem pick_inc : p.pick (b + 1) (c + 1) = p.pick b c + 1 := by
  unfold pick; split <;> rfl

theorem dz (hf : p.Ok f t a b c) : p.Ok (fun z => dz (f z)) t (a + 1) (b + 1) (c + 1) := by
  refine hf.via (hf.still.step .z) ?_
  rw [pick_inc]
  exact hf.charge.step .z

theorem dt (hf : p.Ok f t a b c) : p.Ok (fun z => dt (f z)) t (a + 1) (b + 1) (c + 1) := by
  refine hf.via (hf.still.step .t) ?_
  rw [pick_inc]
  exact hf.charge.step .t

theorem red (hf : p.Ok f t a b c) : p.Ok (fun z => red (f z)) t (a + 1) (b + 1) c := by
  have m := (hf.still 0).macro
  refine hf.via (fun i => (hf.dz.still i).reduce m) ?_
  have h := hf.charge
  have he := hf.rear.red_at p.label
  unfold pick at h ⊢
  split at he
  · rw [ite_eq_left ‹_›] at h ⊢
    exact (h.step .z).congr hf.rear.red he.symm
  · rw [ite_eq_right ‹_›] at h ⊢
    exact h.congr hf.rear.red he.symm

theorem gz (hf : p.Ok f t a b c) : p.Ok (fun z => gz (f z)) t a b (c + 1) := by
  refine hf.via (fun i => (hf.still i).gz) ?_
  have h := hf.charge
  have he := hf.rear.gz_at p.label
  unfold pick at h ⊢
  split at he
  · rw [ite_eq_left ‹_›] at h ⊢
    exact h.congr hf.rear.gz he.symm
  · rw [ite_eq_right ‹_›] at h ⊢
    exact (h.step .z).congr hf.rear.gz he.symm

theorem da (hf : p.Ok f t a b c) : p.Ok (fun z => da (f z)) t 2 2 c := by
  have m := (hf.still 0).macro
  refine hf.via (fun _ => (da_free m).mono
    (cost_nn _ _)) ?_
  have h := hf.charge
  unfold pick at h ⊢
  split
  · exact (View.Charge.zero p.nonneg).congr hf.rear.da (da_apply_zero _ ‹_›).symm
  · rw [ite_eq_right ‹_›] at h
    exact h.da

variable [Vacuum] [ExteriorPotential.API] [ExteriorPotential.WSharpAPI]

omit [ExteriorPotential.WSharpAPI] in
theorem macro_flat {w} {x : Skt} (h : Macro w x) : Macro w (flatPot .inner x) :=
  (all_macro valid_half (Macro.one.csmul _) h).flatPot _

theorem rear_flat {x : Skt} (hx : Rear x) : Rear (flatPot .inner x) := by
  refine ⟨macro_flat hx.mac, fun i y hy hw => ?_⟩
  apply norm_le_zero_iff.mp
  refine flat_local_le hx.mac hy.1 fun u hu => ?_
  have h := stable_front y.2 hw _ hu
  rw [add_sub_cancel] at h
  exact norm_le_zero_iff.mpr (hx.agree i _ ⟨hy.1, trivial⟩ h)

theorem paid_flat {i} {M} {x : Skt} (hx : (atBase i).Paid x M) :
    (atBase i).Paid (flatPot .inner x) M := by
  have r := rear_flat hx.rear
  refine ⟨r, hx.energy.of_local (r.sheet i) fun y hy _ loc =>
    flat_local_le hx.rear.mac hy.1 fun u hu => ?_⟩
  have e : (y.1, u) = y + (0, u - y.2) :=
    Prod.ext (add_zero _).symm (add_sub_cancel ..).symm
  rw [e]
  exact loc _ (max_le (by simp) hu)

omit [ExteriorPotential.API] in
theorem strokes_flat (x : Skt) (l) :
    strokes l (flatPot .inner x) = flatPot .inner (strokes l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have h : flatPot .inner (step i x) = step i (flatPot .inner x) := by
      cases i
      · exact flatPot_dt ..
      · exact flatPot_dz ..
    rw [strokes_cons, strokes_cons, ← h, ih]

/-- The flat interior potential preserves all three credits. -/
theorem flat (hf : p.Ok f t a b c) : p.Ok (fun z => flatPot .inner (f z)) t a b c := by
  refine hf.via (fun i => ?_) (fun l => ?_)
  · refine (hf.still i).via₁ (flatPot_dz _) fun h =>
      Tier.mk₀ h.nonneg (macro_flat h.macro) (fun y hy hw i => ?_)
    exact flat_local_le h.macro hy.1 fun u hu =>
      h.bound (y.1, u) ⟨hy.1, trivial⟩ (wakeT_near (.of_one hu) hw) i
  · rw [strokes_flat]
    exact paid_flat (hf.charge l)

/-! ## Bore pressure calculation -/

local notation "inner" => Side.inner

omit [Vacuum] [ExteriorPotential.API] [ExteriorPotential.WSharpAPI] in
theorem factor (n : ℕ) : ‖(n + 1 : 𝓒)⁻¹‖ ≤ 1 := by
  rw [norm_inv, ← Nat.cast_add_one, norm_natCast_col (Nat.succ_ne_zero _), inv_one]

theorem coeff (hg : p.Ok g true 0 1 1) (n) :
    p.Ok (fun t => ExteriorPotential.coeff inner (g t) n .z) true 0 1 2 ∧
    p.Ok (fun t => ExteriorPotential.coeff inner (g t) n .a) true 2 2 1 ∧
    p.Ok (fun t => ExteriorPotential.coeff inner (g t) n .w) true 1 2 1 := by
  induction n with
  | zero => exact ⟨hg.flat.gz, hg.flat.da, hg.red⟩
  | succ n ih =>
    obtain ⟨hz, ha, hw⟩ := ih
    refine ⟨(hw.dz.csmul (factor n)).down,
      (hw.da.csmul (factor n)).sub ha.twice, ?_⟩
    exact ((hz.dz.neg.down.sub ha.da.down).csmul (factor n)).sub hw.twice

variable {y : 𝓡 → Skt}

theorem velocity (hy : p.Ok y false 0 1 0) (hg : p.Ok g true 0 1 1) (n) :
    p.Ok (fun t => vTerm inner (y t) (g t) .z n) true 0 1 2 ∧
    p.Ok (fun t => vTerm inner (y t) (g t) .a n) true 2 2 1 ∧
    p.Ok (fun t => vTerm inner (y t) (g t) .w n) true 1 2 1 := by
  have h := (hy.sub half).pow n
  obtain ⟨hz, ha, hw⟩ := hg.coeff n
  refine ⟨?_, h.mul ha, h.mul hw⟩
  cases n with
  | zero => simp only [vTerm, pow_zero, one_mul]; exact hz
  | succ n =>
    -- Here use the improved z coefficient credits at positive order.
    exact (h.mul ((hg.coeff n).2.2.dz.csmul (factor n))).down

theorem integral (hy : p.Ok y false 0 1 0) (hg : p.Ok g true 0 1 1) (n) :
    p.Ok (fun t => iTerm inner (y t) (g t) .z n) true 0 1 0 ∧
    p.Ok (fun t => iTerm inner (y t) (g t) .a n) true 2 2 1 ∧
    p.Ok (fun t => iTerm inner (y t) (g t) .w n) true 1 2 1 := by
  have h := (hy.sub half).pow (n + 1)
  obtain ⟨hz, ha, hw⟩ := hg.coeff n
  exact ⟨(h.mul hz).csmul (factor n), (h.mul ha).csmul (factor n), (h.mul hw).csmul (factor n)⟩

theorem convert (hy : p.Ok y false 0 1 0)
    (valid : ∀ t ∈ p.domain, Valid (y t)) (hf : p.Ok f true 0 1 1) :
    p.Ok (fun t => cvt inner (y t) (f t)) true 0 1 1 := by
  let iter n t := (update inner (y t) (f t))^[n] (f t)
  refine limit (s := iter) ?_ (fun _ ht => tendsto_cvt _ (valid _ ht) _)
  intro n
  induction n with
  | zero => exact hf
  | succ n ih =>
    have hz : p.Ok (fun t => flatInt inner (y t) (iter n t) .z) true 0 1 0 :=
      series (fun j => (hy.integral ih j).1)
        (fun _ ht => (summable_iTerm _ (valid _ ht) _ _).hasSum)
    have ha : p.Ok (fun t => flatInt inner (y t) (iter n t) .a) true 2 2 1 :=
      series (fun j => (hy.integral ih j).2.1)
        (fun _ ht => (summable_iTerm _ (valid _ ht) _ _).hasSum)
    unfold iter
    simp only [Function.iterate_succ_apply']
    exact (hf.add hz.gz).add ha.da.down

/-- Pressure at tangent credit two for every mode. -/
theorem pressure (hy : p.Ok y false 0 1 0)
    (valid : ∀ t ∈ p.domain, Valid (y t)) (hf : p.Ok f true 0 1 1) :
    p.Ok (fun t => ExteriorPotential.pressure inner (y t) (f t)) true 1 2 2 := by
  have hg := hy.convert valid hf
  have hp : p.Ok (fun t => pot inner (y t) (f t)) true 0 1 1 := by
    simp only [pot_eq]
    have hw : p.Ok (fun t => intVel inner (y t) (f t) .w) true 1 2 1 :=
      series (fun j => (hy.integral hg j).2.2) (fun _ ht => hasSum_intVel _ (valid _ ht) _ _)
    exact hg.flat.add hw.red.down
  have hu : ‖(U : 𝓒)‖ ≤ 1 := by simpa using (show ‖U‖ ≤ 1 by tfast)
  have hb : p.Ok (fun t => bern inner (y t) (f t)) true 0 1 2 := by
    have hz : p.Ok (fun t => vel inner (y t) (f t) .z) true 0 1 2 :=
      series (fun j => (hy.velocity hg j).1) (fun _ ht => hasSum_vel _ (valid _ ht) _ _)
    have ha : p.Ok (fun t => vel inner (y t) (f t) .a) true 2 2 1 :=
      series (fun j => (hy.velocity hg j).2.1) (fun _ ht => hasSum_vel _ (valid _ ht) _ _)
    have hw : p.Ok (fun t => vel inner (y t) (f t) .w) true 1 2 1 :=
      series (fun j => (hy.velocity hg j).2.2) (fun _ ht => hasSum_vel _ (valid _ ht) _ _)
    have h1 := hw.mul (hy.dt.add (hy.dz.csmul hu))
    have h2 := (half (b := 2) (c := 2)).mul hz.sq
    have h3 := hy.mul (ha.sq.down.add hw.sq)
    exact (h1.down.sub h2).sub h3.down
  simp only [pressure_eq]
  exact (hp.dt.add (hp.dz.csmul hu)).neg.add hb.red

end Ok
end Book

open ElasticDrive

/-- Nominal estimate used already in the direct narrow-data bootstrap. -/
public theorem pressure_nominal [Vacuum] [API] [WSharpAPI]
    {y f : Skt} (hy : Valid y) (ty : ∀ n, Tier n y 1)
    (hf : ∀ n, Tier n f tierSize) (n) :
    Tier n (ExteriorPotential.pressure .inner y f) (‖sig‖ * tierSize) := by
  let p : Book := ⟨univ, univ_mem, 0, 0, le_rfl⟩
  have u : p.Ok (fun _ => y) false 0 1 0 :=
    .pure fun n => (ty n).mono (by simp [cost, amp])
  have v : p.Ok (fun _ => f) true 0 1 1 :=
    .pure fun n => (hf n).mono (by simp [cost, amp])
  exact ((u.pressure (fun _ _ => hy) v).still n).mono (by simp [cost, amp])

/-! ## Feeding wake perturbations through the pressure -/

open ContinuationToEmission (current)
variable {l : Label} {C : ℝ}

theorem integrate {f : Ypk} (hf : Rear f) : Rear (intY .core f) := hf.vert (vert_intY _)

theorem rear {r : Rows} {w} (hr : r ∈ Rows.waking w) :
    Rear (totalN r) ∧ Rear (totalJ r) :=
  ⟨(integrate (.of_macro (hr.1 _).n.macro (hr.2 _).n)).add
     (integrate (.of_macro (hr.1 _).n.macro (hr.2 _).n)),
   (integrate (.of_macro (hr.1 _).j.macro (hr.2 _).j)).add
     (integrate (.of_macro (hr.1 _).j.macro (hr.2 _).j))⟩

theorem timesU {f : Skt} {a} (h : (atBase l).Charge C f a) :
    (atBase l).Charge C (U • f) a :=
  (h.smul U).mono (mul_le_of_le_one_left h.nonneg (by tfast))

theorem fees {n j : Skt} (rn : Rear n) (rj : Rear j)
    (hn : GradeE (Label.m l) (n l) C) (hj : Label.m l = 0 → GradeE (Label.m l) (j l) C) :
    (atBase l).Charge C (-n) (if Label.m l = 0 then 1 else 0) ∧
    (atBase l).Charge C (current n j) 1 := by
  have cn : (atBase l).Charge C n (if Label.m l = 0 then 1 else 0) :=
    View.Charge.of_gradeE (v := atBase l) (f := n) hn rn
  refine ⟨cn.neg, ?_⟩
  have u : Rear (mean (j - U • n)) := by
    rw [sub_eq_add_neg]; exact (rj.add (rn.smul U).neg).mean
  have r : Rear (current n j) := by
    rw [current, sub_eq_add_neg]; exact u.gz.add (rn.dt.add (rn.dz.smul U)).pane.neg
  by_cases e : Label.m l = 0
  · have cj : (atBase l).Charge C j (if Label.m l = 0 then 1 else 0) :=
      View.Charge.of_gradeE (v := atBase l) (f := j) (hj e) rj
    rw [ite_eq_left e] at cn cj
    have cb : (atBase l).Charge C (j - U • n) 1 := by
      rw [sub_eq_add_neg]
      exact cj.add (timesU cn).neg
    refine cb.congr r ?_
    change _ = current n j l
    symm
    rw [current, Pack.sub_apply, u.gz_at, ite_eq_left e, mean_apply, ite_eq_left e,
      pane_apply, ite_eq_left e, sub_zero]
    rfl
  · rw [ite_eq_right e] at cn
    have cb : (atBase l).Charge C (dt n + U • dz n) 1 :=
      (cn.step .t).add (timesU (cn.step .z))
    refine cb.neg.congr r ?_
    change _ = current n j l
    rw [current, Pack.sub_apply, u.gz_at, ite_eq_right e, dz, pd_apply, mean_apply, ite_eq_right e,
      map_zero, pane_apply, ite_eq_right e, zero_sub]
    rfl

variable [Challenge] [Reference] [ElasticOp]
open ElasticDrive.Extension

theorem shift (x : Duo Rows) (w : World) :
    Var (fun t => (stateLine x w t).iY) origin.iY (-totalN (x w)) ∧
    Var (fun t => (stateLine x w t).iF) origin.iF (current (totalN (x w)) (totalJ (x w))) := by
  have h := (Var.line seedRows x).apply w
  have a := h.apply .core
  have b := h.apply .spin
  have hn : Var (fun t => (stateLine x w t).N) origin.N (totalN (x w)) :=
    (a.fst.cmap (intY .core)).add (b.fst.cmap (intY .core))
  have hj : Var (fun t => (stateLine x w t).flux) origin.flux (totalJ (x w)) :=
    (a.snd.fst.cmap (intY .core)).add (b.snd.fst.cmap (intY .core))
  let L : Skt →L[𝓒] Skt := U • .id ..
  exact ⟨(hn.const_sub origin.feed.iY).const_add ((1 / 2 : 𝓡) • 1),
    ((((hj.sub (hn.cmap L)).cmap mean).cmap gz).const_add origin.feed.iF).sub
      (((hn.cmap dt).add ((hn.cmap dz).cmap L)).cmap pane)⟩

variable [Vacuum]

theorem to_bore {x : Duo Rows} {w s d}
    (v : Var (fun t =>
      ExteriorPotential.pressure .inner (stateLine x w t).iY (stateLine x w t).iF) s d)
    (h : (atBase l).Paid d C) :
    Energy (swell x w l) (premium * C) := by
  have dip : Var (fun t => (stateLine x w t).dip) (s + origin.feed.ip) d :=
    (v.add (.const origin.feed.ip)).cong (add_zero _)
  have bore : Var (fun t => (stateLine x w t).bore) _ d :=
    ((dip.sub (dip.cmap kp)).add (.const (red origin.Pk))).cong (by simp [h.rear.kp_zero])
  rw [swell, bore.deriv.deriv]
  exact h.energy.mono (le_mul_of_one_le_left h.nonneg (Real.one_le_exp (by norm_num)))

end HarmonicTransfer.BroadInversion.Pressure

namespace HarmonicTransfer.BroadInversion
open Analysis.AsymptoticField ElasticDrive ElasticDrive.Extension Pressure Packet
open scoped FastPack

public theorem buildSwell :
    WStep (ExteriorPotential.API ExteriorPotential.WSharpAPI
      ReferenceLaw SlowLaw ElasticOpLaw FormLaw) (: VacTT) := by
  filter_upwards
  intros
  constructor
  intro x hx w l C hn hj
  obtain ⟨rn, rj⟩ := rear (memV.mp hx w)
  obtain ⟨cy, cf⟩ := fees rn rj hn hj
  let p : Book := ⟨_, near hx, l, _, cy.nonneg⟩
  obtain ⟨vy, vf⟩ := shift x w
  have hs := stateLine_rig x w
  have slow := SlowLaw.slow ReferenceLaw.core ReferenceLaw.feed
  have y : p.Ok (fun t => (stateLine x w t).iY) false 0 1 0 := by
    refine .ofVar (State.rig_iY.comp_image hs) vy (fun i => ?_) cy
    simp only [State.iY, cost, amp, Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul]
    exact ((Tier.one.smul _).mono (by simp)).add_same ((slow i).diY.mono (by tfast))
  have f : p.Ok (fun t => (stateLine x w t).iF) true 0 1 1 := by
    refine .ofVar (State.rig_iF.comp_image hs) vf (fun i => ?_) ?_
    · exact ((slow i).iF).mono (by simp [cost, amp])
    · rw [Book.pick, ite_self]; exact cf
  have h := y.pressure
    (fun _ ht => (FormLaw.bounds nearby_seed_input (momentLine_maps x ht)).valid w) f
  have fee := h.charge
  rw [Book.pick, ite_self] at fee
  exact to_bore h.varies fee.paid

end HarmonicTransfer.BroadInversion

end

end OAI.MathematicalPhysics.NavierStokes
