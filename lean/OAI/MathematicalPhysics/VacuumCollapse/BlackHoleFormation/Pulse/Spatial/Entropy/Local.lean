module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Moser
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Ledger
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Box
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Local commuted equations and energy loss

We derive a system for every probe, with two error estimates (full vector, or
just the bad component). We don't solve for ∂x v. Instead write
`(G + x m) ∂x v = G (∂x v) + m N v`. N commutes with all probes,
so only the good projection sees the potentially large commutator with ∂x.
The full estimate is only used at positive x.

The local hypotheses are phrased with abstract costs so we can also use them
to inductively recover missing data at the initial slice of the future system.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy

set_option autoImplicit false

noncomputable section
open scoped SmoothBranching.RealArith

open SmoothBranching.Ultra
open Set Filter Topology
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Mode and ledger of a pair of solutions -/

variable {U Z : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

@[expose] public section

abbrev Data (U Z : Type) := Bool → Fields U Z

namespace Data

variable (f : Data U Z)

def u : Pair U := fun b => (f b).u
def v : Pair V := fun b => (f b).v
def z : Pair Z := fun b => (f b).z
def ru : Pair U := fun b => (f b).ru
def rv : Pair V := fun b => (f b).rv

def y : Pair (ℝ × U × Z) := depthField.prod (f.u.prod f.z)

def mode (S : System U Z) (d : ℝ) (i : Probe) : Mode U S.wing where
  u := i.eval d f.u
  v := i.eval d f.v
  m := f.y.post S.mat i.owner
  c₁ := f.y.post S.c₁ i.owner
  c₂ := f.y.post S.c₂ i.owner

end Data

def Data.ledger (f : Data U Z) (S : System U Z) (s : Square U) (d : ℝ) (n : ℕ) :
    Ledger S.wing :=
  .sum (probes n) fun i => (f.mode S d i).entry s

/-! ## Local hypotheses -/

/-- Pointwise bounds required by the commutator estimates. In addition to
the indicated costs, we allow a multiplier (`l.peak`) on high orders.

R ≤ L ≤ B are compatible scales for u, good v, and full v. Here δ is a
tolerance factor: it absorbs small parameters and lets us present both
commutator errors and good components at cost δ·B. Comparisons are of
magnitudes up to constants.
-/
structure Plan (S : System U Z) (f : Hy (Data U Z)) (l : Lens)
    (R L B δ : Hy ℝ) : Prop where
  ok : S.Ok
  region : ∃ s : Hy (Set Pt), Ev (UniqueDiffOn ℝ s ∧ l.p ∈ s) ∧
    Ev (∀ b q, q ∈ s → S.Law (f b) q)
  depth : Ev (l.p.x ∈ Icc (0:ℝ) (7/5))
  regular : Ev l.p.Regular
  smooth_u : Smooth f.u l.p
  smooth_v : Smooth f.v l.p
  flat : ∃ x ∈ Icc (0:ℝ) (7/5), ∀ b, Near (𝓝 (x, 0, 0)) (f.y b l.p)

  rl : R ≲ L
  xB : l.p.x * B ≲ L
  good_pay : L ≲ δ * B
  xδ : l.p.x ≲ δ
  mild : δ ≲ 1
  rδ : R ≲ δ
  u : Tame l R f.u
  good : Tame l L (f.v.map Gproj)
  v : Tame l B f.v
  z : Tame l δ f.z
  ru : Tame l R f.ru
  rv : Tame l R f.rv

end

/-! ## Coercivity and coefficients -/

theorem coercive_near {x : Hy ℝ} {y : ℝ} {m : Hy MatrixV}
    (hx : Ev (x ∈ Icc (0:ℝ) (7/5))) (hy : y ∈ Icc (0:ℝ) (7/5))
    (hm : Near (𝓝 ((1-y/2) • Tproj)) m) :
    Ev (Coercive x m) := by
  have h := (Near.const ‖vdot‖).mul (hm.sub (.const ((1-y/2) • Tproj))).norm
  rw [sub_self, norm_zero, mul_zero] at h
  filter_upwards [hx, h.ev_lt (.const (1/20)) (by norm_num)] with _ hx hp
  exact coercive hx hy hp.le

theorem inverse_bound {x : Hy ℝ} {m : Hy MatrixV} {v : Hy V} {A : Hy ℝ}
    (hx : Ev (x = 1)) (hm : Ev (Coercive x m))
    (h : normal x m v ◁ A) : v ◁ A := by
  refine (Costs.of_le ?_).mono (h.bound.const_mul (5 * ‖vdot‖))
  filter_upwards [hx, hm] with _ hx hm
  rw [hx] at hm ⊢
  exact hm.inverse v

variable {S : System U Z} {f : Hy (Data U Z)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℝ × U × Z → E}

namespace Plan

variable {l : Lens} {R L B δ : Hy ℝ} (h : Plan S f l R L B δ)
include h

theorem bad_pay : δ * B ≲ B :=
  (h.mild.mul .rfl).trans (.of_ev_eq (.of_forall (one_mul _)))

theorem coercive (b : Bool) :
    Ev (Coercive l.p.x (S.mat (f.y b l.p))) := by
  obtain ⟨x, hx, he⟩ := h.flat
  refine coercive_near h.depth hx ?_
  rw [← h.ok.mat_base x hx]
  exact (he b).map_nhds (h.ok.mat x hx).continuousAt

theorem arg : Tame l δ f.y :=
  (Tame.depth.mono h.xδ).prod ((h.u.mono h.rδ).prod h.z)

theorem symb (hs : FlatSmooth s) : Symbol l δ (f.y.post s) := by
  obtain ⟨x, hx, he⟩ := h.flat
  exact h.arg.post h.mild (hs x hx) he

theorem coeff_gap (hs : FlatSmooth s) (b : Bool) :
    f.y.post s b l.p - s (0, 0, 0) ◁ δ := by
  obtain ⟨x, hx, he⟩ := h.flat
  exact (h.arg.val b).gap_zero (hs x hx) (he b)

/-! ## Commuting the first equation -/

private theorem dx_u_tame : Tame l L (f.u.D .X) := by
  let scale := (ContinuousLinearMap.id ℝ ℝ).smulRight Bproj
  have xc := ((Tame.depth.map scale).act h.v).mono h.xB
  have a := ((h.symb h.ok.uu).tame.act_one h.u).mono h.rl
  have b := (h.symb h.ok.uv).tame.act_one (h.good.add xc)
  obtain ⟨s, hs, hl⟩ := h.region
  refine ((a.add b).add (h.ru.mono h.rl)).transfer (h.smooth_u.clean.D _) hs ?_
  exact hl.mono fun hl b p hp => (hl b p hp).eq_u

variable {i : Probe}

theorem dx_u (hx : Ev (l.p.x ≠ 0)) (hi : i.cost ≤ l.n) :
    dx (f.mode S l.d i).u l.p ◁ L * l.peak :=
  dx_estimate hx h.smooth_u i (fun k hk => h.dx_u_tame.peak k (hk.trans hi))

/-! ## Commuting the second equation -/

theorem good_v (hi : i.cost ≤ l.n) :
    Gproj ((f.mode S l.d i).v l.p) ◁ L * l.peak :=
  (h.good.peak i hi).congr ((h.v.clean.eval_map i Gproj).mono Eq.symm)

private theorem readX :
    Reads i l.d l.p (δ * B * l.peak) ((f.v.D .X).map Gproj)
      (Gproj (i.eval l.d (f.v.D .X) l.p)) :=
  ⟨(h.v.clean.D _).map Gproj, .sub_of_eq ((h.v.clean.D _).eval_map i Gproj)⟩

private theorem readT :
    Reads i l.d l.p (δ * B * l.peak) ((f.v.D .T).map Tproj)
      (Tproj (Dir.T.D (f.mode S l.d i).v l.p)) := by
  refine ⟨(h.v.clean.D _).map Tproj, .sub_of_eq ?_⟩
  filter_upwards [(h.v.clean.D .T).eval_map i Tproj (d := l.d),
    h.smooth_v.eval_D i Dir.T_commuting (d := l.d)] with _ he hd
  rw [he, hd]
  rfl

local notation "g" => f.mode S l.d i

/-- A matrix can be replaced by a scalar on the mode up to a small
error, if at the flat corner this is exact on the bad subspace. -/
theorem replace (hi : i.cost ≤ l.n) {m : ℝ × U × Z → MatrixV}
    (hm : FlatSmooth m) {r : ℝ} (e : ∀ v, m (0, 0, 0) (Bproj v) = r • Bproj v) :
    m (f.y i.owner l.p) ((g).v l.p) - r • (g).v l.p ◁ δ * B * l.peak := by
  have c := (h.coeff_gap hm i.owner).act (h.v.peak i hi)
  simp only [sub_apply, ← mul_assoc] at c
  refine c.trans ?_
  have good := (h.good_v hi).mono (h.good_pay.mul .rfl)
  refine ((good.map (m (0, 0, 0))).sub (good.scale r)).congr (.of_forall ?_)
  intro _
  change m (0, 0, 0) ((g).v l.p) - r • (g).v l.p = _
  conv_lhs =>
    rw [← proj_add ((g).v l.p), map_add, smul_add, e, add_sub_add_right_eq_sub]

/-- Partly commuted: only the good projection still has a probe on dx. -/
private theorem partial_v (hi : i.cost ≤ l.n) :
    Gproj (i.eval l.d (f.v.D .X) l.p) + (g).conormal l.p ◁ δ * B * l.peak := by
  have read {s : ℝ × U × Z → MatrixV} (hs : FlatSmooth s) {r : Dir} (hr : r.Principal) :=
    (h.symb hs).read_D h.v h.smooth_v h.regular hr hi
  have m := read h.ok.mat .n
  have a := read h.ok.c₁ (r := .H₁) .h
  have b := read h.ok.c₂ (r := .H₂) .h
  have left := (((h.readX.add m).add h.readT).add a).add b
  have rk := h.rl.trans h.good_pay
  have vu := ((h.symb h.ok.vu).tame.act_one h.u).mono rk
  have pot := ((h.symb h.ok.vv).read h.v hi).adjust (h.replace hi h.ok.vv h.ok.damp)
  have right := (pot.add_small vu.clean (vu.peak i hi)).add_small
    h.rv.clean ((h.rv.mono rk).peak i hi)
  obtain ⟨s, hs, hl⟩ := h.region
  refine (left.balance right hs ?_).congr ?_
  · filter_upwards [hl] with _ hl
    intro b p hp
    have e := (hl b p hp).eq_v
    dsimp only at e
    rw [normal, add_apply, smul_apply, ← map_smul, ← D_N] at e
    exact e
  · apply Ev.of_forall
    intro _
    rw [Mode.conormal, Mode.side]
    simp only [← add_sub_assoc, ← add_assoc]
    rfl

private theorem outer_bound (a : Letter)
    (ha : (i.outer a).eval l.d f.v l.p ◁ B * l.peak) :
    a.dir.D (g).v l.p ◁ B * l.peak :=
  ha.congr ((h.smooth_v.eval_outer i a).mono Eq.symm)

/-- Side terms are bounded given the next probes in tangential directions. -/
theorem side (hi : i.cost ≤ l.n)
    (ht : ∀ a : Letter, a ≠ .n → (i.outer a).eval l.d f.v l.p ◁ B * l.peak) :
    (g).side l.p ◁ B * l.peak := by
  have t := (h.outer_bound .t (ht .t nofun)).map Tproj
  have z {c} : (Dir.H c).D (g).v l.p ◁ B * l.peak :=
    Dir.cost_H h.regular fun j => h.outer_bound _ (ht (.ang j) nofun)
  have a := (h.symb h.ok.c₁).tame.val i.owner
  have b := (h.symb h.ok.c₂).tame.val i.owner
  have p := (h.v.peak i hi).scale (reaction S.wing)
  exact ((t.add (a.act_one z)).add (b.act_one z)).sub p

private theorem lower_v (hi : i.cost < l.n) :
    Gproj (i.eval l.d (f.v.D .X) l.p) ◁ B * l.peak := by
  have p := (h.partial_v hi.le).mono (h.bad_pay.mul .rfl)
  have all (a) := h.v.peak (i.outer a) (by rw [Probe.cost_outer]; exact hi)
  have cn : (g).conormal l.p ◁ B * l.peak :=
    (((h.symb h.ok.mat).tame.val i.owner).act_one (h.outer_bound _ (all .n))).add
      (h.side hi.le fun a _ => all a)
  exact (p.sub cn).congr (.of_forall (add_sub_cancel_right ..).symm)

/-- Fully commuted: commuting dx only costs probes of strictly lower order
on dx (cf. `lower_v`). -/
theorem residual (hx : Ev (l.p.x ≠ 0)) (hi : i.cost ≤ l.n) :
    (g).residual l.p ◁ B * l.peak := by
  have p := (h.partial_v hi).mono (h.bad_pay.mul .rfl)
  have c := dx_comm hx h.smooth_v Gproj i
    (fun _ hj => h.lower_v (hj.trans_le hi))
  refine (c.add p).congr (.of_forall ?_)
  intro _
  rw [← add_assoc, sub_add_cancel]
  rfl

theorem residual_bad (hi : i.cost ≤ l.n) :
    Bproj ((g).residual l.p) ◁ δ * B * l.peak := by
  refine ((h.partial_v hi).map Bproj).congr (.of_forall ?_)
  intro _
  rw [Mode.residual, map_add, map_add, Bproj_good, Bproj_good]

/-- Normal probe at a unit-depth point, given tangential probes. -/
public theorem next_normal (hx : Ev (l.p.x = 1)) (hi : i.cost ≤ l.n)
    (ht : ∀ a : Letter, a ≠ .n → (i.outer a).eval l.d f.v l.p ◁ B * l.peak) :
    Dir.N.D (g).u l.p ◁ L * l.peak ∧ Dir.N.D (g).v l.p ◁ B * l.peak := by
  have hn : Ev (l.p.x ≠ 0) := hx.mono fun hx => hx.symm ▸ one_ne_zero
  constructor
  · exact (h.dx_u hn hi).congr (hx.mono fun he => by rw [D_N, he, one_smul])
  · apply inverse_bound hx (h.coercive i.owner)
    refine ((h.residual hn hi).sub (h.side hi ht)).congr (hx.mono fun he => ?_)
    rw [Mode.residual_eq, add_sub_cancel_right, D_N, he, one_smul]
    rfl

variable (s : Square U)

/-! ## Bounding energy loss -/

theorem regular_modes : Ev (∀ i, (f.mode S l.d i).Regular l.p) := by
  have m := (h.symb h.ok.mat).tame.clean 1
  have a := (h.symb h.ok.c₁).tame.clean 1
  have b := (h.symb h.ok.c₂).tame.clean 1
  filter_upwards [h.smooth_u, h.smooth_v, m, a, b] with _ hu hv hm ha hb
  rw [Nat.cast_one] at hm ha hb
  intro i
  obtain ⟨m, a, b⟩ := h.ok.principal (f.y i.owner l.p)
  exact ⟨(i.eval_smooth hu).of_le (by simp), (i.eval_smooth hv).of_le (by simp),
    hm _, ha _, hb _, m.1, a.1, b.1⟩

theorem entries_ok : Ev (∀ i, ((f.mode S l.d i).entry s).OK l.p) := by
  have co : Ev (∀ b, Coercive l.p.x (S.mat (f.y b l.p))) :=
    eventually_all.mpr h.coercive
  filter_upwards [h.depth, h.regular_modes, co] with _ hx hr hc
  exact fun i => (f.mode S l.d i).ok _ _ hx.1 (hr i) (hc i.owner)

public theorem ledger_OK : Ev ((f.ledger S s l.d l.n).OK l.p) :=
  (h.entries_ok s).mono fun h => Ledger.ok_sum (fun i _ => h i)

private theorem excess (hn : 1 ≤ l.n) (hi : i.cost ≤ l.n) :
    (g).excess l.p ◁ δ * B * l.peak := by
  have v : (g).variation l.p ◁ δ :=
    (((h.symb h.ok.mat).D h.regular hn .n i.owner).add
      ((h.symb h.ok.c₁).D h.regular hn (.h (z := false)) i.owner)).add
        ((h.symb h.ok.c₂).D h.regular hn .h i.owner)
  have e (v) : S.mat (0, 0, 0) (Bproj v) = (1:ℝ) • Bproj v := by
    rw [h.ok.mat_base 0 ⟨le_rfl, by norm_num⟩, zero_div, sub_zero, smul_apply, T_Bproj]
  have a := h.replace hi h.ok.mat e
  have b := v.act (h.v.peak i hi)
  simp only [one_smul] at a
  simp only [← mul_assoc] at b
  exact (a.scale _).add b

private theorem error (hx : Ev (l.p.x ≠ 0)) (hn : 1 ≤ l.n) (hi : i.cost ≤ l.n) :
    2 * vdot ((g).v l.p) ((g).residual l.p) + vdot ((g).v l.p) ((g).excess l.p)
      ≲ (B * l.peak) * (δ * B * l.peak) := by
  have v : (g).v l.p ◁ B * l.peak := h.v.peak i hi
  refine Bound.add (Bound.const_mul 2 ?_) (v.dot (h.excess hn hi))
  have good := (h.good_v hi).mono (h.good_pay.mul .rfl)
  exact (Bound.of_ev_eq (.of_forall (vdot_split ..))).trans
    (((good.dot (h.residual hx hi)).trans
      (.of_ev_eq (.of_forall (mul_comm ..)))).add (v.dot (h.residual_bad hi)))

/-- Cost of the total energy loss: at most
`(R·L + weight·δ·B²) · peak²`
up to constants when scales are nonnegative. -/
public theorem loss (hx : Ev (l.p.x ≠ 0)) (hn : 1 ≤ l.n) {D : Hy ℝ}
    (u : (R * l.peak) * (L * l.peak) ≲ D)
    (v : weight S.wing l.p.x * ((B * l.peak) * (δ * B * l.peak)) ≲ D) :
    (f.ledger S s l.d l.n).loss l.p ≲ D := by
  have le := (h.entries_ok s).mono (fun e =>
    Ledger.loss_sum (s := probes l.n) (fun i _ => e i))
  refine (Bound.of_le (.of_forall (le_max_right ..)) le).trans (Bound.sum fun i hi => ?_)
  replace hi := mem_probes.mp hi
  have a := (s.cost (h.u.peak i hi) (h.dx_u hx hi)).trans u
  have b := (Bound.mul .rfl (h.error hx hn hi)).trans v
  refine (Bound.of_le (.of_forall (le_max_right ..)) ?_).trans (((a.const_mul 2).add b).abs)
  filter_upwards [h.regular_modes, h.depth] with _ reg hx
  exact Mode.loss _ _ _ hx.1 (reg i)

end Plan

/-! ## Transport estimate on the past wedge

The bad component transports along an effective direction with nonnegative
depth speed. Thus at a maximum of its norm, not at the time entrance,
its value is controlled by the errors in the transport equation.
We isolate this strictly pointwise calculation, and the resulting fee estimate.
-/

private theorem transport {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E →L[ℝ] F} {p ξ : E} {r : ℝ}
    (hf : HasFDerivAt f L p) (hr : r ≤ -1)
    (hp : ∀ᶠ t : ℝ in 𝓝[<] 0, ‖f (p + t • ξ)‖ ≤ ‖f p‖) :
    ‖f p‖ ≤ ‖L ξ - r • f p‖ := by
  have h := (((hasDerivAt_id' (0:ℝ)).smul_const ξ).const_add p)
  have d := HasFDerivAt.comp_hasDerivAt (l := f) (l' := L) 0
    (by simpa only [zero_smul, add_zero] using hf) h
  rw [one_smul] at d
  refine ge_of_tendsto (d.tendsto_slope_zero_left.sub_const _).norm ?_
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero]
  filter_upwards [hp, eventually_mem_nhdsWithin] with t ht hn
  have h : t⁻¹ ≤ 0 := le_of_lt (inv_neg''.mpr hn)
  rw [smul_sub, sub_sub, ← add_smul, norm_sub_rev]
  refine le_trans ?_ (norm_sub_norm_le ..)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos h,
    abs_of_nonpos (show t⁻¹ + r ≤ 0 by rarith [hr, h])]
  rarith [ht * h, hr * norm_nonneg (f p)]

variable {p : Pt} {b : Box}

/-- Access from upstream even at a corner. -/
private theorem upstream (hb : b.Ok .past) (hp : b.Within .past p) (hl : b.lo < p.t)
    {ξ : Pt} {s : ℝ} (ht : ξ.t = 1) (hx : ξ.x = s * p.x) (hs : 0 ≤ s * p.x) :
    ∀ᶠ t : ℝ in 𝓝[<] 0, b.Within .past (p + t • ξ) := by
  have h : Tendsto (fun t : ℝ => p + t • ξ) (𝓝[<] 0) (𝓝 p) := by
    have h : Continuous (fun t : ℝ => p + t • ξ) := by fun_prop
    simpa only [ContinuousWithinAt, zero_smul, add_zero] using
      h.continuousAt.continuousWithinAt (x := 0) (s := Iio 0)
  have small : ∀ᶠ t : ℝ in 𝓝[<] 0, -1 < t*s :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const s)).eventually
      (lt_mem_nhds (by norm_num))
  have hx₀ : p.x ∈ Icc 0 b.stop := hb.past_depths ▸ hp.1
  filter_upwards [eventually_mem_nhdsWithin, small, h.fst_nhds.fst_nhds.eventually (Ioi_mem_nhds hl),
    h.snd_nhds.eventually (eventually_ne_nhds hp.2.2)] with t hn ht' lo reg
  have hn : t < 0 := hn
  refine ⟨?_, ⟨le_of_lt lo, (?_ : p.t + t*ξ.t ≤ p.t).trans hp.2.1.2⟩, reg⟩
  · change p.x + t*ξ.x ∈ b.depths .past
    rw [hx, hb.past_depths]
    exact ⟨by rarith [ht' * hx₀.1], by rarith [hn * hs, hx₀.2]⟩
  · rw [ht]; rarith [hn]

theorem Block.pass {m : MatrixV} {r : ℝ} (h : Block m r) (v : V) :
    Bproj (m v) = Bproj (m (Gproj v)) + r • Bproj v := by
  rw [← h, ← map_add, ← map_add, proj_add]

namespace Mode

omit [NormedAddCommGroup U] [NormedSpace ℝ U]
variable {w : Wing} (g : Mode U w)

/-- Transport residual. We subtract contributions from principal
good components. -/
def rebound (p : Pt) :=
  Bproj (g.residual p) - Bproj (
    g.m p (Gproj (Dir.N.D g.v p)) +
    g.c₁ p (Gproj (Dir.H₁.D g.v p)) +
    g.c₂ p (Gproj (Dir.H₂.D g.v p)))

theorem rebound_eq {s y z : ℝ}
    (hm : Block (g.m p) s) (h₁ : Block (g.c₁ p) y) (h₂ : Block (g.c₂ p) z) :
    g.rebound p =
      Bproj ((fderiv ℝ g.v p) (Dir.T.val p + s • Dir.N.val p +
        y • Dir.H₁.val p + z • Dir.H₂.val p)) - reaction w • Bproj (g.v p) := by
  simp only [rebound, residual, conormal, side, Dir.D, map_add, map_sub,
    map_smul, Bproj_good, Bproj_T]
  rw [hm.pass, h₁.pass, h₂.pass]
  abel

theorem bound
    (hb : b.Ok .past) (hp : b.Within .past p) (hl : b.lo < p.t)
    (hv : DifferentiableAt ℝ g.v p)
    (h : ∀ q, b.Within .past q → ‖Bproj (g.v q)‖ ≤ ‖Bproj (g.v p)‖)
    (hc : Coercive p.x (g.m p))
    (hm : Admissible (g.m p) ∧ Admissible (g.c₁ p) ∧ Admissible (g.c₂ p))
    (hr : reaction w ≤ -1) :
    ‖Bproj (g.v p)‖ ≤ ‖g.rebound p‖ := by
  obtain ⟨⟨_, s, hm⟩, ⟨_, y, h₁⟩, _, z, h₂⟩ := hm
  have hx₀ : p.x ∈ Icc 0 b.stop := hb.past_depths ▸ hp.1
  have hs := hc.speed hx₀.1 hm
  rw [g.rebound_eq hm h₁ h₂,
    ← ContinuousLinearMap.comp_apply Bproj, ← Function.comp_apply (f := Bproj)]
  refine transport (Bproj.hasFDerivAt.comp p hv.hasFDerivAt) hr ?_
  refine (upstream hb hp hl ?_ ?_ hs).mono fun _ hz => h _ hz
  · change 1 + _ * 0 + _ * 0 + _ * 0 = (1 : ℝ)
    simp
  · change 0 + _ * p.x + _ * 0 + _ * 0 = _
    simp

end Mode

variable {b : Hy Box}

namespace Plan

variable {l : Lens} {R L B δ : Hy ℝ} {i : Probe} (h : Plan S f l R L B δ)
include h

local notation "g" => f.mode S l.d i
local notation "P" => l.p
local notation "A" => δ * B * l.peak

theorem mode_diff : Ev (DifferentiableAt ℝ (g).v P) :=
  Ev.mono h.smooth_v fun c => (i.eval_smooth c).differentiableAt (by simp)

theorem rebound (hi : i.cost ≤ l.n)
    (next : ∀ a : Letter, Gproj ((i.outer a).eval l.d f.v P) ◁ A) :
    (g).rebound P ◁ A := by
  have letter (a : Letter) : Gproj (a.dir.D (g).v P) ◁ A :=
    (next a).congr ((h.smooth_v.eval_outer i a).mono fun he => congrArg _ he.symm)
  have mp (a : Dir) := h.mode_diff (i := i) |>.mono (a.D_map Gproj)
  have horiz {z} : Gproj ((Dir.H z).D (g).v P) ◁ A :=
    (Dir.cost_H h.regular (fun j => (letter (.ang j)).congr (mp _))).congr ((mp _).mono Eq.symm)
  have m := ((h.symb h.ok.mat).tame.val i.owner).act_one (letter .n)
  have c := ((h.symb h.ok.c₁).tame.val i.owner).act_one (horiz (z := false))
  have d := ((h.symb h.ok.c₂).tame.val i.owner).act_one (horiz (z := true))
  exact (h.residual_bad hi).sub (((m.add c).add d).map Bproj)

/-- At a maximum away from the left edge, the bad component gets the extra factor δ.
This needs bounds on the good components up to one extra order. -/
public theorem max_bound (w : S.wing = .past) (hb : Ev (b.Ok S.wing))
    (hp : Ev (b.Within S.wing P)) (hl : Ev (b.lo < (P).t))
    (hi : i.cost ≤ l.n)
    (hm : Ev (∀ q, b.Within S.wing q →
      ‖Bproj (i.eval l.d f.v q)‖ ≤ ‖Bproj (i.eval l.d f.v P)‖))
    (next : ∀ a : Letter, Gproj ((i.outer a).eval l.d f.v P) ◁ A) :
    Bproj (i.eval l.d f.v P) ◁ A := by
  refine (Costs.of_le ?_).mono (h.rebound hi next).bound
  rw [w] at hb hp hm
  filter_upwards [hb, hp, hl, hm, h.mode_diff (i := i), h.coercive i.owner]
    with _ hb hp hl hm hv hc
  exact (g).bound hb hp hl hv hm hc (h.ok.principal _)
    (by rw [w]; norm_num [reaction, Wing.κ])

end Plan

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy
