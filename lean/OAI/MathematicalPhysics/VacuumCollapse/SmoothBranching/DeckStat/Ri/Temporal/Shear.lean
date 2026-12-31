module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral

/-!
# Symbol bounds under frequency shear

The change of variables along characteristics of `flow` is smooth
even for the rough symbol scales: its base component has no frequency
dependence. We estimate transport operations under both budgets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped SmoothAt Ultra.Grow Ultra.JGrow

open Ultra Micro Stat Set Filter
open scoped FastInstances FastInstances.Normed Topology

local notation "X" => V 3
local notation "N" => Freq.N

variable {Y E F : Type}
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Substitution -/

/-- Centered jet: bound on variation. -/
def Var (b : Budget) (x : Hy Y) (A : Hy ℝ) (f : Hy (Y → E)) : Prop :=
  AllJetAt b A (fun y => f y - f x) x

namespace Var

variable {b : Budget} {x : Hy Y} {A B : Hy ℝ} {f g : Hy (Y → E)}

theorem diff (hf : Var b x A f) :
    AllJetAt b A (fun y => f y - f x) x := hf

theorem mono (hf : Var b x A f) (h : A ≲[b] B) : Var b x B f := hf.diff.mono h

theorem of_jet (hf : AllJetAt b A f x) : Var b x A f := hf.sub (.const hf.val)

theorem with_val (hf : Var b x A f) (hv : ‖f x‖ ≲[b] A) :
    AllJetAt b A f x := by
  simpa only [sub_add_cancel] using hf.diff.add (AllJetAt.const hv)

theorem const (c : Hy E) : Var b x A (fun _ => c) := by
  unfold Var
  simp only [sub_self]
  exact .zero

theorem add (hf : Var b x A f) (hg : Var b x A g) :
    Var b x A (fun y => f y + g y) := by
  apply (hf.diff.add hg.diff).congr
  exact .of_forall (.of_forall fun _ => add_sub_add_comm ..)

theorem neg (hf : Var b x A f) : Var b x A (fun y => -f y) := by
  apply hf.diff.neg.congr
  exact .of_forall (.of_forall fun _ => by dsimp; simp [sub_eq_add_neg, add_comm])

theorem sub (hf : Var b x A f) (hg : Var b x A g) :
    Var b x A (fun y => f y - g y) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul {f g : Hy (Y → ℝ)} (hf : Var b x A f) (hg : Var b x A g)
    (jf : AllJetAt b 1 f x) (jg : AllJetAt b 1 g x) :
    Var b x A (fun y => f y * g y) := by
  have l := hf.diff.mul jg
  have r := (AllJetAt.const jf.val).mul hg.diff
  simp only [one_mul, mul_one] at l r
  apply (l.add r).congr
  exact .of_forall (.of_forall fun _ => by ring)

theorem comp {g : Hy (E → F)} [CompleteSpace F]
    (hf : Var b x A f) (hg : AllJetAt b 1 g (f x)) (hA : A ≲[b] 1) :
    Var b x A (fun y => g (f y)) := by
  have s (z : Hy E) (hz : Ev (z ∈ segment ℝ (f x) (f x))) : AllJetAt b 1 g z := by
    simp only [segment_same, mem_singleton_iff] at hz
    exact hg.congr_point (hz.mono fun h => h.symm)
  simpa only [one_mul, Var] using AllJetAt.comp_sub_centered (f := f) (g := fun _ => f x)
    hf.diff (hf.diff.mono hA) (const _).diff s

end Var

variable [Freq]
variable {b : Budget} {x : Hy Y} {A B r : Hy ℝ} {w : Hy (Y → Z)} {z : Hy Z}

structure Probe (b : Budget) (x : Hy Y) (r : Hy ℝ) (w : Hy (Y → Z)) : Prop where
  u : Var b x r⁻¹ (fun y => (w y).u)
  s : Var b x r⁻¹ (fun y => (w y).s)
  pos : Var b x r⁻¹ (fun y => (w y).x)
  freq : Var b x N (fun y => (w y).ξ)

theorem At.probe {f : Hy (Z → E)} (hf : At b (w x) r A f)
    (hw : Probe b x r w) (hr : Ev (r ≠ 0)) :
    AllJetAt b A (fun y => f (w y)) x := by
  refine hf.test hr (.of_forall rfl) ?_
  change AllJetAt b 1 (fun y =>
    (r * ((w y).u - (w x).u), r * ((w y).s - (w x).s),
      r • ((w y).x - (w x).x), N⁻¹ • ((w y).ξ - (w x).ξ))) x
  jgrow [hw.u.diff, hw.s.diff, hw.pos.diff, hw.freq.diff]

theorem At.probe' {f : Hy (Z → E)} (hf : At b z r A f)
    (hw : Probe b x r w) (hr : Ev (r ≠ 0)) (hw0 : Ev (w x = z)) :
    AllJetAt b A (fun y => f (w y)) x :=
  (hf.point (hw0.mono fun h => h.symm)).probe hw hr

theorem Probe.lift {g : Hy (Y → Z)} (hg : AllJetAt b 1 g x) (r : Hy ℝ) (z : Hy Z) :
    Probe b x r (fun y => liftAt r N z (g y)) := by
  refine ⟨Var.add (Var.const z.u) (Var.of_jet ?_),
    Var.add (Var.const z.s) (Var.of_jet ?_),
    Var.add (Var.const z.x) (Var.of_jet ?_),
    Var.add (Var.const z.ξ) (Var.of_jet ?_)⟩ <;>
    dsimp only [stretch, Z.u, Z.s, Z.x, Z.ξ] <;> jgrow [hg]

theorem probe_id (r : Hy ℝ) (z : Hy Z) : Probe b 0 r (liftAt r N z) :=
  Probe.lift (by jgrow []) r z

variable {h : Hy (X → ℝ)}

omit [Freq] in
theorem oneNZ : Ev ((1 : ℝ) ≠ 0) := .of_forall one_ne_zero

theorem Probe.time (hw : Probe b x r w) (hr : 1 ≲[b] r)
    (ht : Ev (Time (w x))) : AllJetAt b 1 (fun y => (w y).u) x := by
  refine (hw.u.mono (by ugrow [hr])).with_val ?_
  have : Ev (‖(w x).u‖ ≤ 2) := ht.mono fun h => by simpa using h.le
  ugrow [this]

theorem At.u (hz : Ev (Time z)) (hr : 1 ≲[b] r) :
    At b z r 1 Z.u :=
  (probe_id _ _).time hr (by simpa only [liftAt_zero])

omit [Freq] in
structure Height (b : Budget) (h : Hy (X → ℝ)) : Prop where
  jet (v : Hy X) : AllJetAt b 1 h v
  per : Ev (Per (space h))

theorem Probe.height_var (hw : Probe b x r w) (hr : 1 ≲[b] r) (hh : Height b h) :
    Var b x r⁻¹ (fun y => space h (w y)) :=
  hw.pos.comp (hh.jet _) (by ugrow [hr])

theorem Probe.height (hw : Probe b x r w) (hr : 1 ≲[b] r) (hh : Height b h) :
    AllJetAt b 1 (fun y => space h (w y)) x :=
  ((hw.height_var hr hh).mono (by ugrow [hr])).with_val (hh.jet (w x).x).val

theorem Height.base (hh : Height b h) (z : Hy Z) :
    At b z 1 1 (space h) :=
  (probe_id _ _).height (.refl _) hh

theorem Height.normal (hh : Height b h) (z : Hy Z) :
    At b z 1 1 (n h) :=
  AllJetAt.pi fun i => (((hh.base z).x oneNZ i).mono (by ugrow [])).jet

theorem Probe.normal (hw : Probe b x r w) (hr : 1 ≲[b] r) (hh : Height b h) :
    AllJetAt b 1 (fun y => n h (w y)) x :=
  ((hh.normal _).rate oneNZ hr).probe hw (hr.nz oneNZ)

theorem Probe.front' (hw : Probe b x r w) (hr : 1 ≲[b] r) (hh : Height b h)
    {p : Hy (Z → ℝ)} {u : Hy (Y → ℝ)}
    (hp : AllJetAt b N (fun y => p (w y)) x)
    (hut : AllJetAt b 1 u x) (hu : Var b x r⁻¹ u) :
    Probe b x r (fun y => front h p (w y) (u y)) := by
  simp only [front_eq]
  refine ⟨hw.u.add hu, hw.s.sub (hu.mul (hw.height_var hr hh) hut (hw.height hr hh)),
    hw.pos, hw.freq.add (Var.of_jet ?_)⟩
  jgrow [hut, hp, hw.normal hr hh]

theorem Probe.back' (hw : Probe b x r w) (hr : 1 ≲[b] r) (hh : Height b h)
    {p : Hy (Y → Z → ℝ)}
    (hp : AllJetAt b N (fun y => p y (w y)) x)
    (ht : Ev (Time (w x))) :
    Probe b x r (fun y => back h (p y) (w y)) := by
  simp only [back_eq]
  have u := hw.time hr ht
  refine ⟨Var.const 0, hw.s.add (hw.u.mul (hw.height_var hr hh) u (hw.height hr hh)),
    hw.pos, hw.freq.sub (Var.of_jet ?_)⟩
  jgrow [u, hp, hw.normal hr hh]

/-! ## Phase, implicit argument -/

section
omit [Freq]

private theorem inv_scalar (L : ℝ →L[ℝ] ℝ) (h : 1 / 2 ≤ L 1) :
    L.IsInvertible ∧ ‖L.inverse‖ ≤ 2 := by
  have hp : 0 < L 1 := lt_of_lt_of_le (by norm_num) h
  have hi : L.IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L 1) hp.ne'), ?_⟩
    apply ContinuousLinearMap.ext_ring
    change 1 * L 1 = L 1
    rw [one_mul]
  refine ⟨hi, L.inverse.opNorm_le_bound (by norm_num) fun v => ?_⟩
  have e : L.inverse v * L 1 = v := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, hi.self_apply_inverse]
  have s := congrArg abs e
  rw [abs_mul, abs_of_pos hp] at s
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← s]
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (L.inverse v))]

private theorem unit_scalar (L : Hy (ℝ →L[ℝ] ℝ)) (h : Ev (1 / 2 ≤ L 1)) :
    UnitOn b L := by
  have d : Ev (‖L.inverse‖ ≤ 2) := h.mono fun h => (inv_scalar L h).2
  exact ⟨h.mono (fun h => (inv_scalar L h).1), by ugrow [d]⟩

private theorem implicit_scalar [CompleteSpace Y]
    {R : Hy (Y × ℝ → ℝ)} {g : Hy (Y → ℝ)}
    (hj : AllJetAt b 1 R (x, g x))
    (hd : Ev (∃ a : ℝ, 1 / 2 ≤ a ∧ HasDerivAt (fun v => R (x, v)) a (g x)))
    (hc : Ev (ContinuousAt g x))
    (hr : Ev (∀ᶠ y in 𝓝 x, R (y, g y) = 0))
    (hv : g x ≲[b] 1) :
    AllJetAt b 1 g x := by
  have hu : UnitOn b (fderiv ℝ R (x, g x) ∘L .inr ℝ Y ℝ) := by
    apply unit_scalar
    filter_upwards [hd, (hj 1).cd] with i hi hj
    obtain ⟨a, ha, hd⟩ := hi
    have dd := hj.differentiableAt (by decide)
    have e : HasDerivAt (fun v => R (x, v)) (fderiv ℝ R (x, g x) (0, 1)) (g x) :=
      dd.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ x).prodMk (hasDerivAt_id' _))
    rw [hd.unique e] at ha
    exact ha
  refine Var.with_val ?_ (by ugrow [hv])
  intro k
  exact ((hj (k + 1)).implicit (by omega) hu hc hr).of_le (.of_forall (Nat.le_succ k))

end

theorem phase_cost {p₀ : Hy (Z → ℝ)} (hb : Ev (Shallow h p₀))
    (hh : Height b h) (hz : Ev (Time z))
    (hp₀ : At b (back h (phase h p₀) z) 1 N p₀) :
    At b z 1 N (phase h p₀) := by
  let lift : Hy (Z → Z) := liftAt 1 N z
  let g : Hy (Z → ℝ) := fun y => N⁻¹ * phase h p₀ (lift y)
  let T : Hy (Z × ℝ → ℝ) := fun y => test h p₀ (lift y.1) (N * y.2)
  let R : Hy (Z × ℝ → ℝ) := fun y => y.2 - N⁻¹ * T y
  have e : Ev (‖p₀ (back h (phase h p₀) z)‖ = ‖phase h p₀ z‖) := by
    filter_upwards [hb, hz] with i hb hz
    exact congrArg norm (hb.fixed hz).symm
  have v : phase h p₀ z ≲[b] N := by ugrow [hp₀.val, e]
  have v' : g 0 ≲[b] 1 := by
    simp only [g, lift, liftAt_zero]
    ugrow [v]
  have bd : ‖((0 : Z), g 0)‖ ≲[b] 1 := by
    simpa [Prod.norm_def] using (show ‖g 0‖ ≲[b] 1 by ugrow [v'])
  have testjet : AllJetAt b N T (0, g 0) := by
    have hw : Probe b (0, g 0) 1 (fun y => lift y.1) :=
      Probe.lift (by jgrow [bd]) _ _
    refine hp₀.probe'
      (hw.back' (p := fun y _ => N * y.2) (.refl 1) hh (by jgrow [bd])
        (by simpa only [lift, liftAt_zero])) oneNZ ?_
    filter_upwards [nz] with i hn
    simp only [g, lift, liftAt_zero, mul_inv_cancel_left₀ hn]
    rfl
  have jet : AllJetAt b 1 R (0, g 0) := by
    unfold R
    jgrow [bd, testjet]
  have continuous : Ev (ContinuousAt g 0) := by
    filter_upwards [hb, hz] with i hb hz
    unfold g lift
    exact continuousAt_const.mul ((hb.continuous
      (by simpa only [liftAt_zero])).comp (liftAt_tan _ 0 0).diff.continuousAt)
  have eqn : Ev (∀ᶠ y in 𝓝 0, R (y, g y) = 0) := by
    filter_upwards [hb, hz, nz] with i hb hz hn
    filter_upwards [(liftAt_tendsto 1 N z).eventually hz.mem] with y hy
    simp only [R, T, g, mul_inv_cancel_left₀ hn]
    exact sub_eq_zero.mpr (congrArg (N⁻¹ * ·) (hb.fixed hy))
  have gj : AllJetAt b 1 g 0 := by
    refine implicit_scalar jet ?_ continuous eqn v'
    filter_upwards [hb, hz, nz] with i hb hz hn
    let p' := normal h p₀ (back h (fun _ => N * g 0) z)
    have j : |z.u * p'| ≤ 1 / 2 := hb.slope_scaled hz back_u
    refine ⟨1 + z.u * p', by linarith only [(abs_le.mp j).1], ?_⟩
    simp only [R, T, lift, liftAt_zero]
    have s : HasDerivAt (fun v => N * v) N (g 0) := by
      simpa only [mul_one] using (hasDerivAt_id' (g 0)).const_mul N
    have d : HasDerivAt (fun v => test h p₀ z (N * v)) (-(z.u * p') * N) (g 0) :=
      (hb.test_deriv z _).comp _ s
    rw [show 1 + z.u * p' = 1 - N⁻¹ * (-(z.u * p') * N) by field_simp; ring]
    exact (hasDerivAt_id' _).sub (d.const_mul _)
  have last : AllJetAt b N (fun y => N * g y) 0 := by jgrow [gj]
  apply last.congr
  filter_upwards [nz] with i hn
  exact .of_forall fun y => (mul_inv_cancel_left₀ hn _).symm

/-! ## The shear package -/

/-- A cost token for band-limitedness. Can always take `l = 1`;
if frequency is outside the annulus we can also take `l = 0`. -/
structure Focus (b : Budget) (ξ : Hy X) (l : Hy ℝ) : Prop where
  le : l ≲[b] 1
  ok : ‖ξ‖ ≐[b] N → 1 ≲[b] l

theorem Focus.one {ξ : Hy X} : Focus b ξ 1 := ⟨.refl _, fun _ => .refl _⟩

theorem Focus.zero {ξ : Hy X} (h : ¬ ‖ξ‖ ≐[b] N) : Focus b ξ 0 :=
  ⟨by ugrow [], fun hi => (h hi).elim⟩

variable {l : Hy ℝ}

theorem Focus.move {ξ η : Hy X} (hf : Focus b ξ l) (he : ‖η‖ ≐[b] ‖ξ‖) :
    Focus b η l :=
  ⟨hf.le, fun hi => hf.ok ⟨he.2.trans hi.1, hi.2.trans he.1⟩⟩

theorem Focus.stretch {ξ η : Hy X} (hf : Focus b ξ l)
    (hs : Ev (‖η‖ ∈ Icc (‖ξ‖ / 2) (2 * ‖ξ‖))) : Focus b η l := by
  have l : Ev (‖ξ‖ ≤ 2 * ‖η‖) := hs.mono fun h => by linarith only [h.1]
  have r : Ev (‖η‖ ≤ 2 * ‖ξ‖) := hs.mono fun h => h.2
  exact hf.move ⟨by ugrow [r], by ugrow [l]⟩

structure Shallows (b : Budget) (h : Hy (X → ℝ)) (p₀ : Hy (Z → ℝ)) : Prop where
  high : Height b h
  slight : Ev (Shallow h p₀)
  per₀ : Ev (Per p₀)
  jet₀ {z : Hy Z} {l : Hy ℝ} : Ev (z.u = 0) → Focus b z.ξ l → At b z 1 (l * N) p₀

/-- Phase and bounds for the macroscopic shear. -/
structure Shear (b : Budget) (h : Hy (X → ℝ)) (p₀ p : Hy (Z → ℝ)) : Prop
    extends Shallows b h p₀ where
  bend : Ev (Bend h p₀ p)
  per : Ev (Per p)
  cost {z : Hy Z} : Ev (Time z) → At b z 1 N p

variable {p₀ p : Hy (Z → ℝ)}

theorem Shallows.cost₀ (s : Shallows b h p₀) (hz : Ev (z.u = 0)) : At b z 1 N p₀ := by
  simpa only [one_mul] using s.jet₀ hz Focus.one

theorem Shallows.shear (s : Shallows b h p₀) : Shear b h p₀ (phase h p₀) := by
  have cost {z : Hy Z} (hz : Ev (Time z)) : At b z 1 N (phase h p₀) :=
    phase_cost s.slight s.high hz (s.cost₀ (.of_forall back_u))
  refine ⟨s, ?_, ?_, cost⟩
  · have cd : Ev (∀ z, Time z → ContDiffAt ℝ 5 (phase h p₀) z) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun hz => (cost hz).cd oneNZ 5
    filter_upwards [s.slight, cd] with i hb hc
    exact hb.bend hc
  · filter_upwards [s.per₀, s.high.per] with i hp hh
    exact hp.phase_per hh

namespace Shear

variable (s : Shear b h p₀ p)
include s

theorem good (hz : Ev (Time z)) : Ev (BendAt h p₀ p z) := by
  filter_upwards [s.bend, hz] with i hb hz
  exact hb.good hz

theorem focus_front (hz : Ev (z.u = 0)) {u : Hy ℝ} (hu : Ev (|u| < 2))
    (hl : Focus b z.ξ l) : Focus b (front h p₀ z u).ξ l := by
  apply hl.stretch
  filter_upwards [s.slight, hz, hu] with i hb hz hu
  exact hb.stretch_front hz hu

theorem focus_back (hz : Ev (Time z)) (hl : Focus b z.ξ l) :
    Focus b (back h p z).ξ l := by
  apply hl.stretch
  filter_upwards [s.slight, s.good hz, hz] with i hb ga hz
  have e := hb.stretch_front (back_u (z := z) (h := h) (p := p)) hz
  rw [ga.front_back] at e
  constructor <;> linarith only [e.1, e.2]

theorem probe_back (hw : Probe b x r w) (hr : 1 ≲[b] r)
    (ht : Ev (Time (w x))) :
    Probe b x r (fun y => back h p (w y)) :=
  hw.back' hr s.high (((s.cost ht).rate oneNZ hr).probe hw (hr.nz oneNZ)) ht

variable {f : Hy (Z → E)}

theorem behind (hz : Ev (Time z)) (hr : 1 ≲[b] r)
    (hf : At b (back h p z) r A f) : At b z r A (fun y => f (back h p y)) := by
  refine hf.probe' (s.probe_back (probe_id r z) hr ?_) (hr.nz oneNZ) ?_
  · simpa only [liftAt_zero]
  · simp only [liftAt_zero]; exact .of_forall trivial

theorem jet (hz : Ev (Time z)) (hl : Focus b z.ξ l) : At b z 1 (l * N) p :=
  (s.behind hz (.refl 1)
    (s.jet₀ (.of_forall back_u) (s.focus_back hz hl))).congr
      ((s.good hz).mono fun g => g.fixed)

theorem probe_front (hw : Probe b x r w) (hr : 1 ≲[b] r)
    (ht : Ev ((w x).u = 0))
    {u : Hy (Y → ℝ)} (hut : AllJetAt b 1 u x) (hu : Var b x r⁻¹ u) :
    Probe b x r (fun y => front h p₀ (w y) (u y)) :=
  hw.front' hr s.high
    (((s.toShallows.cost₀ ht).rate oneNZ hr).probe hw (hr.nz oneNZ)) hut hu

end Shear

/-! ## Macroscopic corrections -/

theorem Height.component (hh : Height b h) (z : Hy Z) (i : Fin 3) :
    At b z 1 1 (dx i (space h)) :=
  ((hh.base z).x oneNZ i).mono (by ugrow [])

namespace At

variable {f : Hy (Z → E)}

theorem normal_cost (hf : At b z r A f) (hr : 1 ≲[b] r) (hh : Height b h) :
    At b z r (A * N⁻¹) (normal h f) :=
  .sum fun i _ => (((hh.component z i).rate oneNZ hr).smul
    (hf.k (hr.nz oneNZ) i)).mono (by ugrow [])

theorem div_cost (hp : At b z 1 (l * N) p) : At b z 1 l (div p) :=
  .sum fun i _ => ((hp.k oneNZ i).x oneNZ i).mono (by ugrow [])

theorem ray_cost (hf : At b z 1 A f) (hp : At b z 1 N p) :
    At b z 1 A (along (ray p) f) := by
  have e : Ev (along (ray p) f =ᶠ[𝓝 z] fun y =>
      ds f y - (∑ i, dk i p y • dx i f y) + ∑ i, dx i p y • dk i f y) := by
    filter_upwards [hf.cd oneNZ 1] with i hi
    filter_upwards [hi.eventually (by decide)] with y hy
    exact along_ray _ (hy.differentiableAt (by decide))
  refine At.congr (.add (.sub ?_ (.sum ?_)) (.sum ?_)) e
  · exact (hf.time oneNZ).mono (by ugrow [])
  · exact fun i _ => ((hp.k oneNZ i).smul (hf.x oneNZ i)).mono (by ugrow [])
  · exact fun i _ => ((hp.x oneNZ i).smul (hf.k oneNZ i)).mono (by ugrow [])

end At

namespace Shear

variable (s : Shear b h p₀ p)
include s

theorem k_cost (hz : Ev (Time z)) (hl : Focus b z.ξ l) :
    At b z 1 l (normal h p) :=
  ((s.jet hz hl).normal_cost (.refl _) s.high).mono (by ugrow [])

theorem jac_cost (hz : Ev (Time z)) : At b z 1 1 (jac h p₀ p) := by
  have e : Ev (jac h p₀ p =ᶠ[𝓝 z] fun y => 1 - y.u * normal h p y) := by
    filter_upwards [s.good hz] with i hi
    filter_upwards [hi.eventually] with y hy
    exact hy.jac_eq
  exact At.congr ((At.const (by ugrow [])).sub
    (((At.u hz (.refl 1)).mul (s.k_cost hz .one)).mono (by ugrow []))) e

theorem jac_inv_cost (hz : Ev (Time z)) :
    At b z 1 1 (fun y => (jac h p₀ p y)⁻¹) := by
  simp only [jac, inv_inv]
  have f := s.toShallows.cost₀ (z := back h p z) (.of_forall back_u)
  have g := s.behind hz (.refl _) (f.normal_cost (.refl _) s.high)
  exact (At.const (by ugrow [])).add
    (((At.u hz (.refl 1)).mul g).mono (by ugrow []))

theorem carry_cost (hz : Ev (Time z)) (hr : 1 ≲[b] r)
    {f : Hy (Z → E)} (hf : At b (back h p z) r A f) :
    At b z r A (carry h p₀ p f) :=
  (((s.jac_cost hz).rate oneNZ hr).smul (s.behind hz hr hf)).mono (by ugrow [])

theorem twist_cost (hz : Ev (Time z)) (hl : Focus b z.ξ l) :
    At b z 1 l (twist h p₀ p) := by
  have h₀ := s.jet₀ (.of_forall back_u) (s.focus_back hz hl)
  have tr := s.behind hz (.refl _)
    ((h₀.normal_cost (.refl _) s.high).ray_cost (s.toShallows.cost₀ (.of_forall back_u)))
  have j := s.jac_cost hz
  exact At.zero.sub ((((At.u hz (.refl 1)).mul (j.mul j)).mul tr).mono (by ugrow []))

theorem patch_cost (hz : Ev (Time z)) (hl : Focus b z.ξ l) :
    At b z 1 l (patch h p₀ p) := by
  have d := ((s.jet hz hl).div_cost.add (s.twist_cost hz hl)).sub
    (s.carry_cost hz (.refl _)
      (s.jet₀ (.of_forall back_u) (s.focus_back hz hl)).div_cost)
  have c : At b z 1 1 (fun _ => (1 / 2 : ℝ)) := At.const (by ugrow [])
  exact (c.mul d).mono (by ugrow [])

end Shear

/-! ## Horizontal regularity under transport

Later there is a particular order-zero term `b` which oscillates with
scale `r`, but `∂x b` is better behaved in bulk. Thus we also track
the cost of a single horizontal derivative under transport.
-/

section
omit [Freq]
variable {h : X → ℝ} {p₀ p : Z → ℝ} {z : Z} {f : Z → E}

theorem BendAt.dx_back (b : BendAt h p₀ p z)
    (hf : DifferentiableAt ℝ f (back h p z)) (i : Fin 3) :
    dx i (fun y => f (back h p y)) z =
      dx i f (back h p z) -
      z.u • ((-dx i (space h) z) • ds f (back h p z) +
        (dx i p z • normal h f (back h p z) +
          p z • ∑ j, dx i (dx j (space h)) z • dk j f (back h p z))) := by
  rw [dx_eq (show DifferentiableAt ℝ (fun y => f (back h p y)) z from hf.comp z b.bd)]
  calc
    _ = joint (joint (ex i) (back h p) z) f (back h p z) :=
      joint_comp b.bd hf _
    _ = _ := by
      rw [joint_back b.h2 b.pd, show (ex i).u = 0 from rfl, zero_smul, zero_add,
        joint_sub, joint_smul, joint_flow b.h2 b.pd,
        joint_add, joint_add, ← neg_smul, joint_smul, joint_smul, joint_smul,
        ← dx_eq b.hd, ← dx_eq b.pd, ← dx_eq hf, nv_ex b.h2,
        ← joint_nv _ hf, nv_eq h back_x, joint_vert _ hf]

end

namespace Shear
variable (s : Shear b h p₀ p)
include s

variable {f : Hy (Z → E)}

theorem dx_behind (hz : Ev (Time z)) (hr : 1 ≲[b] r) (i : Fin 3)
    (hf : At b (back h p z) r A f)
    (hs : At b (back h p z) r A (ds f))
    (hx : At b (back h p z) r A (dx i f)) :
    At b z r A (dx i (fun y => f (back h p y))) := by
  have e : Ev (dx i (fun y => f (back h p y)) =ᶠ[𝓝 z] fun y =>
      dx i f (back h p y) -
      y.u • ((-dx i (space h) y) • ds f (back h p y) +
        (dx i p y • normal h f (back h p y) +
          p y • ∑ j, dx i (dx j (space h)) y • dk j f (back h p y)))) := by
    filter_upwards [s.good hz, hf.cd (hr.nz oneNZ) 1] with i hb hf
    filter_upwards [hb.eventually, hb.bd.continuousAt.eventually (hf.eventually (by decide))]
      with y by' fy
    exact by'.dx_back (fy.differentiableAt (by decide)) _
  have term : At b z r (A * N⁻¹) (fun y =>
      ∑ j, dx i (dx j (space h)) y • dk j f (back h p y)) :=
    .sum fun j _ => ((((s.high.component z j).x oneNZ i).rate oneNZ hr).smul
      (s.behind hz hr (hf.k (hr.nz oneNZ) j))).mono (by ugrow [])
  refine At.congr ((s.behind hz hr hx).sub
    (((At.u hz hr).smul (B := A) (.add ?_ (.add ?_ ?_))).mono (by ugrow []))) e
  · exact ((((s.high.component z i).rate oneNZ hr).neg).smul (s.behind hz hr hs)).mono (by ugrow [])
  · exact ((((s.cost hz).x oneNZ i).rate oneNZ hr).smul
      (s.behind hz hr (hf.normal_cost hr s.high))).mono (by ugrow [])
  · exact (((s.cost hz).rate oneNZ hr).smul term).mono (by ugrow [])

end Shear

variable {f g : Hy (Z → E)}

theorem At.diff_near (hf : At b z r A f) (hr : Ev (r ≠ 0)) :
    Ev (∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y) := by
  filter_upwards [hf.cd hr 1] with i hi
  filter_upwards [hi.eventually (by decide)] with y hy
  exact hy.differentiableAt (by decide)

theorem At.x_add (hf : At b z r A f) (hg : At b z r A g) (hr : Ev (r ≠ 0)) {i : Fin 3}
    (hf' : At b z r B (dx i f)) (hg' : At b z r B (dx i g)) :
    At b z r B (dx i (fun y => f y + g y)) := by
  apply (hf'.add hg').congr
  filter_upwards [hf.diff_near hr, hg.diff_near hr] with _ hf hg
  filter_upwards [hf, hg] with y df dg
  rw [dx_eq (df.fun_add dg)]
  symm
  rw [dx_eq df, dx_eq dg, joint_plus df dg]

theorem At.x_smul {a : Hy (Z → ℝ)} (ha : At b z r A a) (hf : At b z r B f)
    (hr : Ev (r ≠ 0)) {i : Fin 3}
    (ha' : At b z r A (dx i a)) (hf' : At b z r B (dx i f)) :
    At b z r (A * B) (dx i (fun y => a y • f y)) := by
  apply ((ha'.smul hf).add (ha.smul hf')).congr
  filter_upwards [ha.diff_near hr, hf.diff_near hr] with _ ha hf
  filter_upwards [ha, hf] with y da df
  rw [dx_eq (da.fun_smul df)]
  symm
  rw [dx_eq da, dx_eq df, joint_scale da df]

theorem Shear.carry_dx (s : Shear b h p₀ p)
    (hz : Ev (Time z)) (hr : 1 ≲[b] r) (i : Fin 3)
    (hf : At b (back h p z) r A f)
    (hs : At b (back h p z) r A (ds f))
    (hx : At b (back h p z) r A (dx i f)) :
    At b z r A (dx i (carry h p₀ p f)) := by
  have j := s.jac_cost hz
  have x := ((j.x oneNZ i).mono (B := 1) (by ugrow [])).rate oneNZ hr
  exact ((j.rate oneNZ hr).x_smul (s.behind hz hr hf) (hr.nz oneNZ)
    x (s.dx_behind hz hr i hf hs hx)).mono (by ugrow [])

/-! ## Integration -/

open MeasureTheory

omit [Freq] in
theorem liftAt_cd (r n : ℝ) (z y : Z) (k : ℕ) :
    ContDiffAt ℝ k (liftAt r n z) y := by
  unfold liftAt stretch Z.u Z.s Z.x Z.ξ
  smooth_at

theorem At.average {F : Hy (Z → ℝ → E)}
    (hc : ∀ (t : Hy ℝ), Ev (t ∈ Icc 0 1) → ∀ k : ℕ,
      Ev (ContDiffAt ℝ k (Function.uncurry F) (z, t)))
    (hf : ∀ (t : Hy ℝ), Ev (t ∈ Icc 0 1) → At b z r A (fun y => F y t)) :
    At b z r A (fun y => ∫ t in (0 : ℝ)..1, F y t) := by
  intro k
  have e := JetAt.setIntegral_compact' (μ := volume) (b := b) (k := k) (A := A)
    (K := Icc (0 : ℝ) 1) (x := (0 : Hy Z)) (f := fun y => F (liftAt r N z y))
    (.of_forall (by intro; exact isCompact_Icc)) ?_ (fun t ht => hf t ht k)
  · simpa only [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one,
      Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, mul_one] using e
  · intro t ht
    filter_upwards [hc t ht k] with i hi
    have g := ((liftAt_cd r N z 0 k).comp (0, t) contDiffAt_fst).prodMk contDiffAt_snd
    exact ContDiffAt.comp (g := Function.uncurry F) (0, t)
      (by simpa only [Function.comp_apply, liftAt_zero] using hi) g

section
omit [Freq]

def path (h : X → ℝ) (p₀ p : Z → ℝ) (z : Z) (t : ℝ) : Z :=
  front h p₀ (back h p z) (z.u * t)

theorem unit_time {z : Z} {t : ℝ} (hz : Time z) (ht : t ∈ Icc 0 1) :
    |z.u * t| < 2 := by
  rw [abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans_lt hz

end

namespace Shear

variable (s : Shear b h p₀ p)
include s

theorem focus_path (hz : Ev (Time z)) (hl : Focus b z.ξ l)
    {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) :
    Focus b (path h p₀ p z t).ξ l := by
  refine s.focus_front (.of_forall back_u) ?_ (s.focus_back hz hl)
  filter_upwards [hz, ht] with i hz ht
  exact unit_time hz ht

theorem path_cd (hz : Ev (Time z)) (t : Hy ℝ) (k : ℕ) :
    Ev (ContDiffAt ℝ k (Function.uncurry (path h p₀ p)) (z, t)) := by
  let y : Hy Z := back h p z
  filter_upwards [(s.high.base z).cd oneNZ (k + 1), (s.cost hz).cd oneNZ k,
    (s.high.base y).cd oneNZ (k + 1),
    (s.toShallows.cost₀ (z := y) (.of_forall back_u)).cd oneNZ k]
    with i hh hp hh₀ hp₀
  have back := (back_cd hh hp).comp (z, t) contDiffAt_fst
  exact back.add <| (contDiffAt_fst.fst.mul contDiffAt_snd).smul
    ((flow_cd hh₀ hp₀).comp (g := flow h p₀) (z, t) back)

theorem via_path (hz : Ev (Time z)) (hr : 1 ≲[b] r)
    {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) (hf : At b (path h p₀ p z t) r A f) :
    At b z r A (fun y => f (path h p₀ p y t)) := by
  have id := probe_id (b := b) r z
  have time : Ev (Time (liftAt r N z 0)) := by simpa only [liftAt_zero]
  have jt : AllJetAt b 1 (fun _ : Z => t) 0 := by
    have bd : Ev (‖t‖ ≤ 1) := ht.mono fun h => by
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
    jgrow [bd]
  have u := id.time hr time
  refine hf.probe' (s.probe_front (s.probe_back id hr time) hr (.of_forall back_u)
    (by jgrow [u, jt]) (id.u.mul (Var.const t) u jt)) (hr.nz oneNZ) ?_
  exact .of_forall (by intro; rw [liftAt_zero])

theorem solve_path (hz : Ev (Time z)) (hr : 1 ≲[b] r)
    (hf : ∀ (t : Hy ℝ), Ev (t ∈ Icc 0 1) → At b (path h p₀ p z t) r A f) :
    At b z r A (solve h p₀ p f) := by
  have e : Ev (solve h p₀ p f = fun y => y.u • ∫ t in (0 : ℝ)..1, f (path h p₀ p y t)) :=
    .of_forall (funext (solve_unit _ _ _ _))
  refine At.eq (((At.u hz hr).smul (At.average ?_
    (fun t ht => s.via_path hz hr ht (hf t ht)))).mono (by ugrow [])) e
  intro t ht k
  filter_upwards [(hf t ht).cd (hr.nz oneNZ) k, s.path_cd hz t k] with i hf hi
  exact hf.comp (z, t) hi

end Shear

/-! ## Band-limited symbols -/

/-- Cost for symbols on the deformed graphs, on the whole
interval of deformation, including a band support condition.
We allow an envelope `m` depending on the spatial variable. -/
structure BandJet (b : Budget) (r : Hy ℝ) (m : Hy (X → ℝ)) (f : Hy (Z → E)) : Prop where
  per : Ev (Per f)
  jet {z : Hy Z} {l : Hy ℝ} :
    Ev (Time z) → Focus b z.ξ l → At b z r (l * m z.x) f

variable {m m' : Hy (X → ℝ)}

namespace BandJet

theorem atPoint (hf : BandJet b r m f) (hz : Ev (Time z)) :
    At b z r (m z.x) f := by
  simpa only [one_mul] using hf.jet hz .one

theorem mono (hf : BandJet b r m f)
    (hm : ∀ x : Hy X, m x ≲[b] m' x) : BandJet b r m' f :=
  ⟨hf.per, fun {z} _ hz hl => (hf.jet hz hl).mono (by ugrow [hm z.x])⟩

theorem rate (hf : BandJet b r m f) (hr : Ev (r ≠ 0))
    {r' : Hy ℝ} (h : r ≲[b] r') : BandJet b r' m f :=
  ⟨hf.per, fun hz hl => (hf.jet hz hl).rate hr h⟩

theorem zero : BandJet b r m (fun _ => (0 : E)) :=
  ⟨.of_forall (Per.const _), fun _ _ => At.zero⟩

theorem eqn (hf : BandJet b r m f) (e : Ev (g = f)) : BandJet b r m g := by
  refine ⟨?_, fun hz hl => (hf.jet hz hl).eq e⟩
  filter_upwards [e, hf.per] with i he hf
  exact he.symm ▸ hf

theorem congr (hf : BandJet b r m f) (hp : Ev (Per g))
    (e : Ev (∀ z, Time z → g z = f z)) : BandJet b r m g := by
  refine ⟨hp, fun {z l} hz hl => (hf.jet hz hl).congr ?_⟩
  filter_upwards [e, hz] with i he hz
  exact hz.mem.mono he

theorem add (hf : BandJet b r m f) (hg : BandJet b r m g) :
    BandJet b r m (fun y => f y + g y) := by
  refine ⟨?_, fun hz hl => (hf.jet hz hl).add (hg.jet hz hl)⟩
  filter_upwards [hf.per, hg.per] with i hf hg
  exact hf.add hg

theorem sub (hf : BandJet b r m f) (hg : BandJet b r m g) :
    BandJet b r m (fun y => f y - g y) := by
  refine ⟨?_, fun hz hl => (hf.jet hz hl).sub (hg.jet hz hl)⟩
  filter_upwards [hf.per, hg.per] with i hf hg
  exact hf.sub hg

theorem diff (hf : BandJet b r m f) (hr : Ev (r ≠ 0)) :
    Ev (∀ z, Time z → DifferentiableAt ℝ f z) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hz => (hf.atPoint hz).diff hr

theorem solve_band (hf : BandJet b r m f) (s : Shear b h p₀ p) (hr : 1 ≲[b] r) :
    BandJet b r m (solve h p₀ p f) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.per, s.per, s.per₀, s.high.per] with i hf hp hp₀ hh
    exact hf.solve_per hp hp₀ hh
  intro z l hz hl
  refine s.solve_path hz hr ?_
  intro t ht
  have hy : Ev (Time (path h p₀ p z t)) := by
    filter_upwards [hz, ht] with i hz ht
    exact front_time back_u (unit_time hz ht)
  have := hf.jet hy (s.focus_path hz hl ht)
  simpa only [path, front_x, back_x] using this

theorem solve_eq [CompleteSpace E]
    (hf : BandJet b r m f) (s : Shear b h p₀ p) (hr : 1 ≲[b] r) :
    Ev (∀ z, Time z → along (flow h p) (solve h p₀ p f) z = f z) := by
  have hn := hr.nz oneNZ
  filter_upwards [s.bend, hf.diff hn, (hf.solve_band s hr).diff hn] with i hb hf hd
  exact fun _ hz => hb.solve_eq hz (fun y hy => (hf y hy).continuousAt) (hd _ hz)

end BandJet

/-! ## Improving an approximate solution

We handle together two cases: the plain flow derivative, or the
flow derivative plus a scalar multiple coming from divergence (the
density case).
-/

section
omit [Freq]

inductive Kind
  | plain
  | density

def hor (k : Kind) (h : X → ℝ) (p : Z → ℝ) (f : Z → E) (z : Z) : E :=
  match k with
  | .plain => along (flow h p) f z
  | .density => along (flow h p) f z + normal h p z • f z

theorem hor_add (k : Kind) (h : X → ℝ) (p : Z → ℝ) {f g : Z → E} {z : Z}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    hor k h p (fun y => f y + g y) z = hor k h p f z + hor k h p g z := by
  cases k <;> simp only [hor, along, joint_plus hf hg, smul_add]
  exact add_add_add_comm ..

theorem Per.hor_per (k : Kind) {h : X → ℝ} {p : Z → ℝ} {f : Z → E}
    (hf : Per f) (hp : Per p) (hh : Per (space h)) : Per (hor k h p f) := by
  have u := hf.along_per (hp.flow_per hh)
  cases k
  · exact u
  · exact u.add ((hp.normal_per hh).smul hf)

end

variable [CompleteSpace E]

theorem Shear.integrate (s : Shear b h p₀ p) (hr : 1 ≲[b] r)
    (k : Kind) (hf : BandJet b r m f) :
    ∃ g : Hy (Z → E),
      BandJet b r m g ∧
      Ev (∀ z : Z, z.u = 0 → g z = 0) ∧
      Ev (∀ z, Time z → hor k h p g z = f z) := by
  cases k with
  | plain =>
    exact ⟨solve h p₀ p f, hf.solve_band s hr, .of_forall (solve_start _ _ _ _), hf.solve_eq s hr⟩
  | density =>
    let j : Hy (Z → ℝ) := jac h p₀ p
    have per : Ev (Per j) := by
      filter_upwards [s.per, s.per₀, s.high.per] with i hp hp₀ hh
      exact hp.jac_per hp₀ hh
    let a : Hy (Z → E) := fun y => (j y)⁻¹ • f y
    have ha : BandJet b r m a := by
      constructor
      · filter_upwards [per, hf.per] with i hj hf
        exact (hj.map Inv.inv).smul hf
      intro z l hz hl
      exact (((s.jac_inv_cost hz).rate oneNZ hr).smul (hf.jet hz hl)).mono (by ugrow [])
    have hg := ha.solve_band s hr
    refine ⟨(fun y => j y • solve h p₀ p a y), ⟨?_, ?_⟩, ?_, ?_⟩
    · filter_upwards [per, hg.per] with i hj hg
      exact hj.smul hg
    · intro z l hz hl
      exact (((s.jac_cost hz).rate oneNZ hr).smul (hg.jet hz hl)).mono (by ugrow [])
    · refine .of_forall ?_
      intro i z hz
      dsimp only
      rw [solve_start _ _ _ _ _ hz, smul_zero]
    · filter_upwards [s.bend, ha.solve_eq s hr, hg.diff (hr.nz oneNZ)] with i hb he hd
      intro z hz
      dsimp only [hor, j]
      rw [(hb.good hz).factor (hd _ hz), he _ hz]
      exact smul_inv_smul₀ (hb.good hz).jac_ne _

/-- Improve a solution by integrating the defect. The nonlinear
right side need only be Lipschitz in a *tube* about the starting
symbol: the tube has radius on the scale of the starting defect `m`.
The Lipschitz factor is `t`.

`m'` can be any bound for the starting symbol. -/
theorem Shear.improve (s : Shear b h p₀ p) (hr : 1 ≲[b] r) (k : Kind)
    (G : Hy ((Z → E) → Z → E))
    (hp : Ev (∀ f, Per f → Per (G f)))
    (hf : BandJet b r m' f)
    (he : BandJet b r m (fun y => G f y - hor k h p f y))
    {t : Hy ℝ} (ht : t ≲[b] 1)
    (lip : ∀ (g a : Hy (Z → E)) (ρ : Hy ℝ), ρ ≲[b] 1 →
      BandJet b r m (fun y => g y - f y) →
      BandJet b r (fun x => ρ * m x) a →
      BandJet b r (fun x => ρ * t * m x)
        (fun y => G (fun z => g z + a z) y - G g y))
    (d : ℕ) :
    ∃ g : Hy (Z → E),
      Ev (∀ z : Z, z.u = 0 → g z = f z) ∧
      BandJet b r m (fun y => g y - f y) ∧
      BandJet b r (fun x => t ^ d * m x) (fun y => G g y - hor k h p g y) := by
  induction d with
  | zero =>
    exact ⟨f, .of_forall (fun _ _ => rfl), by simp only [sub_self]; exact .zero,
      by simpa only [pow_zero, one_mul]⟩
  | succ d ih =>
    obtain ⟨g, start, tube, err⟩ := ih
    obtain ⟨a, ha, zero, eqn⟩ := s.integrate hr k err
    have hn := hr.nz oneNZ
    have small : t ^ d ≲[b] 1 := by simpa only [one_pow] using ht.pow d
    have per : Ev (Per g) := by
      filter_upwards [tube.per, hf.per] with i hg hf
      simpa only [sub_add_cancel] using hg.add hf
    refine ⟨(fun z => g z + a z), ?_, ?_, ?_⟩
    · filter_upwards [start, zero] with i hg ha
      intro z hz
      rw [ha z hz, add_zero, hg z hz]
    · refine (tube.add (ha.mono fun x => by ugrow [small])).eqn ?_
      refine .of_forall ?_
      intro
      funext
      exact (sub_add_eq_add_sub ..).symm
    · simp only [pow_succ]
      refine (lip g a _ small tube ha).congr ?_ ?_
      · filter_upwards [hp, per, ha.per, s.per, s.high.per] with i hg p₁ p₂ pp ph
        exact (hg _ (p₁.add p₂)).sub ((p₁.add p₂).hor_per k pp ph)
      · filter_upwards [eqn, hf.diff hn, tube.diff hn, ha.diff hn] with i he df dg da
        intro z hz
        have dh : DifferentiableAt ℝ g z := by
          simpa only [sub_add_cancel] using (dg _ hz).fun_add (df _ hz)
        rw [hor_add _ _ _ dh (da _ hz), he _ hz, add_sub_cancel]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal
