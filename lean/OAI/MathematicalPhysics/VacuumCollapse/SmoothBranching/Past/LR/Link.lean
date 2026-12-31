module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Pointwise
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Closing the decay argument

We use the energy theorem through its interface,
with a system of wave and Hardy fields. This is where we justify the
response hypothesis: the pointwise estimates the system should satisfy
under slice bootstrap assumptions. The algebra for this was developed in
`Pointwise`. It requires Hardy variable bounds even in the low tier,
where the pointwise loss is not available. We obtain these by radial
integration from the collar (using sector transversality), as follows:

* integrating the low bootstrap gradient estimates gives the low
  field bound;
* this enables the gauge estimate for the longitudinal gradient;
* integrating that gives the low longitudinal bound itself.

Here since we have a log bound, we can equivalently pay a log in each
such radial integration rather than exploiting the precise Q exponent;
the weights have enough slack.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Filter Topology Ultra PDE _root_.Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

attribute [local irreducible] Matrix.det
sb_fix_matrix

open Null Weights

/-! ## Radial integration -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma at_max {x : ℝ} {f : ℝ → E} {u : ℝ → ℝ} {f' : E} {u' : ℝ}
    (hf : HasDerivAt f f' x) (hu : HasDerivAt u u' x)
    (hm : ∀ᶠ y in 𝓝[>] x, ‖f y‖ + u y ≤ ‖f x‖ + u x) :
    u' ≤ ‖f'‖ := by
  refine le_of_tendsto_of_tendsto (hu.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
    ((hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).norm) ?_
  filter_upwards [hm, self_mem_nhdsWithin] with y h hy
  have hp := inv_pos.mpr (sub_pos.mpr (show x < y from hy))
  rw [slope_def_module, slope_def_module, norm_smul, Real.norm_of_nonneg hp.le,
    smul_eq_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left ((show u y - u x ≤ ‖f x‖ - ‖f y‖ by rarith [h]).trans
    (norm_sub_norm_le _ _)) hp.le

private lemma log_witness {a T : ℝ} {K : Set ℝ}
    (ha : 0 ≤ a) (hk : IsCompact K) (ham : a ∈ K)
    (hub : ∀ x ∈ K, x ≤ T - 1)
    (hr : ∀ x ∈ K, x < T - 1 → ∀ᶠ y in 𝓝[>] x, y ∈ K)
    {f f' : ℝ → E} (hf : ∀ x ∈ K, HasDerivAt f (f' x) x) :
    ∃ x ∈ K,
      (x = T - 1 ∧ ‖f a‖ ≤ (1 + Real.log T) * ‖f x‖) ∨
      ‖f a‖ ≤ (1 + Real.log T) * ((T - x) * ‖f' x‖) := by
  have pos x (hx : x ∈ K) : 0 < T - x := by rarith [hub x hx]
  have hT : 1 ≤ T := by rarith [ha, hub a ham]
  have hl : 0 < 1 + Real.log T := by rarith [Real.log_nonneg hT]
  let m := ‖f a‖ / (1 + Real.log T)
  have mn : 0 ≤ m := div_nonneg (norm_nonneg _) hl.le
  have he : m * (1 + Real.log T) = ‖f a‖ := div_mul_cancel₀ _ hl.ne'
  let u x := -(m * (1 + Real.log (T - x)))
  have hu x (hx : x ∈ K) : HasDerivAt u (m / (T - x)) x := by
    convert! ((((hasDerivAt_id' x).const_sub T).log (pos x hx).ne').const_add 1
      |>.const_mul m).neg using 1
    rarith
  have hc : ContinuousOn (fun x => ‖f x‖ + u x) K := fun x hx =>
    ((hf x hx).continuousAt.norm.add (hu x hx).continuousAt).continuousWithinAt
  obtain ⟨x, hx, hm⟩ := hk.exists_isMaxOn ⟨a, ham⟩ hc
  refine ⟨x, hx, ?_⟩
  rcases (hub x hx).eq_or_lt with h | h
  · refine Or.inl ⟨h, ?_⟩
    have hz : 0 ≤ ‖f a‖ + u a := by
      dsimp only [u]
      rarith [he, mn * Real.log_le_log (pos a ham) (sub_le_self T ha)]
    have hm' : m ≤ ‖f x‖ := by
      have hh : 0 ≤ ‖f x‖ + u x := hz.trans (hm ham)
      dsimp only [u] at hh
      rw [show T - x = 1 by rarith [h], Real.log_one] at hh
      rarith [hh]
    rarith [he, hl * hm']
  · have hm' := at_max (hf x hx) (hu x hx) ((hr x hx h).mono fun _ hk' => hm hk')
    right
    rarith [he, hl * ((div_le_iff₀ (pos x hx)).mp hm')]

def Slab.slice (s : Slab) (T : ℝ) (p : V 4) : Prop :=
  s.here p ∧ t p = T

private structure Radial (s : Slab) : Prop where
  diff (q : V 4) : region s.a s.b q → DifferentiableAt ℝ s.φ q
  pos (q : V 4) : s.here q → s.φ q = 0 →
    0 < fderiv ℝ s.φ q (tx 0 (n q))

private lemma Sector.radial {s : Hy Slab} (hs : Sector s) : Ev (Radial s) := by
  obtain ⟨c, hc, h⟩ := hs.lower
  filter_upwards [hs.smooth, h] with i hi hi'
  refine ⟨fun q hq => (hi _ hq).differentiableAt one_ne_zero, fun q hq h0 => ?_⟩
  have hh := hc.trans_le (hi' _ hq (h0.trans_le zero_le_one))
  rw [grad_dot] at hh
  exact pos_of_mul_pos_right hh hq.1.inside.Q_pos.le

private lemma right_nonneg {x : ℝ} {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' x) (hx : 0 ≤ f x) (hd : f x = 0 → 0 < f') :
    ∀ᶠ y in 𝓝[>] x, 0 ≤ f y := by
  rcases hx.eq_or_lt with h|h
  · have ht := hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
    filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds (hd h.symm))] with y hy hp
    rw [slope_def_field, ← h, sub_zero] at hp
    exact ((div_pos_iff_of_pos_right (sub_pos.mpr hy)).mp hp).le
  · exact hf.continuousAt.continuousWithinAt.eventually (le_mem_nhds h)

private lemma dir_exists (v : V 3) : ∃ e, rad e = 1 ∧ rad v • e = v := by
  by_cases h : v = 0
  · exact ⟨Pi.single 0 1, rad_eq_one.mpr (by simp), by simp [h]⟩
  · exact ⟨dir v, rad_dir h, rad_smul_dir v⟩

private lemma deriv_le (f : V 4 → E) (q : V 4) {v : V 4} (hv : ‖v‖ ≤ 1) :
    ‖fderiv ℝ f q v‖ ≤ ∑ i, ‖pd i f q‖ := by
  rw [← sum_smul_grad]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm v i).trans hv)

private lemma Radial.witness {s : Slab} (hs : Radial s) {T : ℝ} {f : V 4 → E}
    (hf : ∀ q, s.slice T q → DifferentiableAt ℝ f q) {p : V 4} (hp : s.slice T p) :
    ∃ q, s.slice T q ∧ Q q ≤ Q p ∧
      ((nearEdge q ∧ ‖f p‖ ≤ (1 + Real.log (t q)) * ‖f q‖) ∨
        ‖f p‖ ≤ (1 + Real.log (t q)) * (Q q * ∑ i, ‖pd i f q‖)) := by
  have ht := hp.2
  subst T
  obtain ⟨e, he, hp'⟩ := dir_exists (sp p)
  let γ (x : ℝ) := tx (t p) (x • e)
  have dγ x : HasDerivAt γ (tx 0 e) x :=
    (hasDerivAt_const _ _).tx (by simpa using (hasDerivAt_id' x).smul_const e)
  let a := rad (sp p)
  let I := Set.Icc a (t p - 1)
  let K := I ∩ (s.φ ∘ γ) ⁻¹' Set.Ici 0
  have ha : 0 ≤ a := rad_nonneg _
  have hγ : γ a = p := by simp [γ, a, hp', t, tx_sp]
  have tx' x : t (γ x) = t p := rfl
  have rr x (hx : x ∈ I) : rad (sp (γ x)) = x := by
    simp [γ, rad_smul, he, abs_of_nonneg (ha.trans hx.1)]
  have hr x (hx : x ∈ I) : region s.a s.b (γ x) :=
    ⟨hp.1.1.1, (rr _ hx).trans_le hx.2⟩
  have mem x (hx : x ∈ K) : s.slice (t p) (γ x) := ⟨⟨hr _ hx.1, hx.2⟩, rfl⟩
  have ham : a ∈ K :=
    ⟨⟨le_rfl, hp.1.1.2⟩, by change 0 ≤ s.φ (γ a); rw [hγ]; exact hp.1.2⟩
  have d x hx := (hs.diff _ (hr x hx)).hasFDerivAt.comp_hasDerivAt _ (dγ x)
  have hc : ContinuousOn (s.φ ∘ γ) I := fun x hx =>
    (d x hx).continuousAt.continuousWithinAt
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) Set.inter_subset_left
  have ht := hp.1.1.inside.t_pos
  have right x (hx : x ∈ K) (hlt : x < t p - 1) : ∀ᶠ y in 𝓝[>] x, y ∈ K := by
    have ray : tx 0 (n (γ x)) = ((t p)⁻¹ * x) • tx 0 e := by
      simp [n, γ, ← tx_smul, smul_smul]
    have nn := right_nonneg (d x hx.1) hx.2 (fun hz => by
      have hh := hs.pos _ (mem _ hx).1 hz
      rw [ray, map_smul, smul_eq_mul] at hh
      exact pos_of_mul_pos_right hh (mul_nonneg (inv_nonneg.mpr ht.le) (ha.trans hx.1.1)))
    filter_upwards [Ioc_mem_nhdsGT hlt, nn] with y hy hφ
    exact ⟨⟨hx.1.1.trans hy.1.le, hy.2⟩, hφ⟩
  obtain ⟨x, hx, hw⟩ := log_witness ha hk ham (fun _ h => h.1.2) right (fun x hx =>
    (hf _ (mem _ hx)).hasFDerivAt.comp_hasDerivAt _ (dγ x))
  simp only [Function.comp_apply, hγ] at hw
  refine ⟨γ x, mem x hx, ?_, ?_⟩
  · rw [Q, Q, ← rad_sq, ← rad_sq, rr _ hx.1, tx']
    exact sub_le_sub_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hx.1.1 _) ht.le) _
  rcases hw with ⟨heq, hw⟩ | hw
  · refine Or.inl ⟨?_, hw⟩
    rw [nearEdge, rr _ hx.1, tx', heq]
    rarith
  · have hv : ‖tx 0 e‖ ≤ 1 := by
      rw [norm_tx, norm_zero]
      exact max_le zero_le_one ((norm_le_rad e).trans_eq he)
    have hi := (hr _ hx.1).inside
    have hq := hi.sub_le_Q
    rw [rr _ hx.1, tx'] at hq
    rw [tx']
    right
    refine hw.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hq (deriv_le _ _ hv) (norm_nonneg _) hi.Q_pos.le) ?_)
    exact add_nonneg zero_le_one (Real.log_nonneg (by rarith [ham.1.2, ha]))

variable {z : Params} {p q : Hy (V 4)} {k : ℕ}

lemma Scale.outward (x : Scale z p) (y : Scale z q) (R : Rate)
    (hR : 0 ≤ R.wide.q ∧ 0 ≤ R.leg.q)
    (ht : Ev (t q = t p)) (hq : Ev (Q q ≤ Q p)) : y.r R ≲ x.r R := by
  have hr : 0 ≤ (R.sel z.mode).q := by cases z.mode; exact hR.1; exact hR.2
  refine .of_le ((y.pos R).mono fun hi => hi.le) ?_
  filter_upwards [ht, hq, y.box] with i ht' hq' b
  unfold r Expo.eval
  rw [← ht']
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow b.q_pos.le hq' (by positivity))
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg b.a_pos.le _)
      (Real.rpow_nonneg b.b_pos.le _)) (Real.rpow_nonneg b.t_pos.le _))

lemma Scale.log_absorb (x : Scale z p) (a : Hy ℝ) :
    (1 + Real.log (t p)) * (z.σ (t p) * a) ≲ a := by
  have h : z.σ (t p) + z.σ (t p) * Real.log (t p) ≲ 1 := x.small.bound.add x.logs
  exact (h.mul (Bound.rfl (x := a))).congr
    (.of_forall fun {_} => by rarith) (.of_forall fun {_} => one_mul _)

/-- Integrate gradient bounds (through conormal derivatives) from edge.
The rate has nonnegative Q powers; we require a small gain in both
premises, covering the log cost. -/
theorem radial {s : Hy Slab} (hs : Sector s) {T : Hy ℝ}
    (scale : ∀ {q : Hy (V 4)}, Ev (s.slice T q) → Scale z q)
    (R : Rate) (hR : 0 ≤ R.wide.q ∧ 0 ≤ R.leg.q)
    {f : Hy (V 4 → E)}
    (hf : ∀ {q : Hy (V 4)} (hq : Ev (s.slice T q)),
      let y := scale hq
      Reg (k + 1) f q ∧
      J k (y.r (rσ * R / rq)) (grad f) q ∧
      (Ev (nearEdge q) → J k (y.r (rσ * R)) f q))
    (hp : Ev (s.slice T p)) :
    J k ((scale hp).r R) f p := by
  let x := scale hp
  refine J.of_word x.good ((hf hp).1.of_le (Nat.le_succ _)) fun I hi => ?_
  have hd : Ev (∀ q, s.slice T q → DifferentiableAt ℝ (Zpow I f) q) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
    have hdc := (hf hq).1.Zpow I (l := 1) (by omega)
    exact hdc.ev.mono fun hj => hj.differentiableAt (by simp)
  obtain ⟨q, h⟩ := ev_exists.mp ((hs.radial.and (hd.and hp)).mono
    fun hj => hj.1.witness hj.2.1 hj.2.2)
  obtain ⟨hq, h⟩ := ev_and.mp h
  obtain ⟨hle, h⟩ := ev_and.mp h
  obtain ⟨reg, dg, edge⟩ := hf hq
  let y := scale hq
  have m := y.sigma.mul (y.models R)
  have ho := x.outward y R hR ((hq.and hp).mono fun hj => hj.1.2.trans hj.2.2.symm) hle
  refine Bound.trans ?_ ((y.log_absorb _).trans ho)
  have nn : Ev (0 ≤ ‖Zpow I f p‖) := .of_forall fun {_} => norm_nonneg _
  rcases ev_or.mp h with h|h
  · obtain ⟨he, hv⟩ := ev_and.mp h
    exact (Bound.of_le nn hv).trans
      (Bound.rfl.mul (((edge he).word y.good I hi).trans m.2))
  · refine (Bound.of_le nn h).trans (Bound.rfl.mul ?_)
    have sum : (∑ a, ‖pd a (Zpow I f) q‖) ≲ z.σ (t q) * y.r R / Q q :=
      (Bound.sum fun a _ => dg.grad_word y.good reg I hi a).trans (m.div y.q).2
    exact (Bound.rfl.mul sum).trans (.of_ev_eq <| y.good.Q_pos.mono fun hj =>
      mul_div_cancel₀ _ hj.ne')

/-! ## Unified setup -/

variable {N : ℕ} {s : Hy Setup}

/-- Data estimates for initial slice or near-edge points. -/
structure Incoming (s : Hy Setup) (N : ℕ) (x : Scale z p) : Prop where
  val : J N (x.r rIn) s.h p
  extra : z.mode = .leg ∨ Ev (nearEdge p) → J (N + 1) (x.r rIn) s.h p
  der : J N (x.r rInGrad) (grad s.h) p
  long : Ev (nearEdge p) → J N (x.r (slack * rV)) s.long p

/-- Common framework for Wide and Leg. This does not include a wall
outflow assumption, which will only be needed in order to pass beyond
the initial slice. -/
structure Valid (s : Hy Setup) (z : Params) (N : ℕ) : Prop where
  order : 12 ≤ N
  late : Near atTop s.slab.a
  time {r : Hy ℝ} : Ev (r ∈ Set.Icc s.slab.a s.slab.b) → Time z r
  sector : Sector s.slab
  data {p : Hy (V 4)} : Ev (s.slab.here p) → ∀ (x : Scale z p) (w : Tiers p),
    w.top ≤ N → Inputs s x w
  incoming {p : Hy (V 4)} : Ev (s.slab.here p) → Ev (t p = s.slab.a ∨ nearEdge p) →
    ∀ x : Scale z p, Incoming s N x

def system (s : Hy Setup) (z : Params) : Hy (Energy.System Waves Hardys) where
  slab := s.slab
  σ := z.σ
  A := s.principal
  wave := s.field
  hardy := s.hardy
  waveCost a := z.cost (dRate a)
  hardyCost b := z.cost (eRate b)

attribute [local irreducible] O Scale.r

def Scale.low (x : Scale z p) (k : ℕ) := Tiers.flat x.good k

namespace Valid

variable (h : Valid s z N) (hp : Ev (s.slab.here p))
include h hp

lemma scale : Scale z p :=
  ⟨h.time (hp.mono fun hi => hi.1.1),
   hp.mono (fun hi => hi.1.inside),
   hp.mono (fun hi => hi.1.one_le_Q)⟩

lemma zone : Ev (s.Zone N p) :=
  (h.data hp (h.scale hp) ((h.scale hp).low N) le_rfl).zone

lemma collar (he : Ev (nearEdge p)) : Incoming s N (h.scale hp) :=
  h.incoming hp (he.mono fun hi => .inr hi) _

end Valid

lemma dRate_cases (a : Waves) : dRate a = rP ∨ dRate a = rD := by
  rcases a with _|_
  · left; rfl
  · right; rfl

/-! ## Wave and Hardy estimates for incoming data -/

lemma field_reg (hz : Ev (s.Zone N p)) (a : Waves) :
    Reg (N + 2) (s.field a) p :=
  hz.mono fun hi => hi.cd_field a

namespace Incoming

variable {x : Scale z p} (h : Incoming s N x) (hz : Ev (s.Zone N p))
include h

lemma val_gain :
    J N (x.r (slack * rU)) s.h p :=
  h.val.mono (x.mono (by decide))

lemma hardy (he : Ev (nearEdge p)) :
    ∀ b, J N (x.r (slack * eRate b)) (s.hardy b) p
  | some (i, j) => h.val_gain.entry i j
  | none => h.long he

lemma field (he : z.mode = .leg ∨ Ev (nearEdge p)) (a : Waves) :
    J (N + 1) (x.r rIn) (s.field a) p := by
  have v : O x (x.low (N + 1)) rIn s.h := .of_j (h.extra he)
  rcases a with ⟨i, j⟩|⟨i, j⟩
  · exact (v.entry i j).low
  · exact (v.row i j).low

include hz

lemma field_grad (a : Waves) : J N (x.r rInGrad) (grad (s.field a)) p := by
  let w := x.low N
  have v : O x w rIn s.h := .of_j h.val
  have d : O x w rInGrad (grad s.h) := .of_j h.der
  refine (O.low (w := w) (.pi fun k => ?_))
  rcases a with ⟨i, j⟩|⟨i, j⟩
  · exact ((d.apply k).entry i j).zone_congr hz fun _ hi => hi.pd_u k i j
  · exact (((d.apply k).row i j).add
      ((((O.grad_normal i).apply k).mul (v.entry 0 j)).mono (by decide))).zone_congr hz
        fun _ hi => hi.pd_v k i j

lemma wave (a : Waves) (I : List (Fin 4)) (hi : I.length ≤ N) :
    Energy.WaveData z.mode (z.σ (t p)) p ((z.cost (dRate a)).val p)
      (Zpow I (s.field a)) := by
  have m := x.gain.mul (x.cost (dRate a))
  have hd := (field_reg hz a).of_le (show N + 1 ≤ N + 2 by omega)
  have hv he := (h.field he a).Zpow x.good I (show 1 + I.length ≤ N + 1 by omega)
  have better (hm : z.mode = .leg) := (hv (Or.inl hm)).mono
    ((x.models _).compareMode (m.mul x.q) hm (by rcases dRate_cases a with e|e <;> rw [e] <;> decide))
  refine ⟨fun i => ?_, fun hm => (better hm).real x.good,
    fun hm => ((better hm).Z x.good 0).real x.good, fun he i => ?_⟩
  · exact ((h.field_grad hz a).grad_real x.good hd I hi i).trans
      ((x.models _).compare m (by rcases dRate_cases a with e|e <;> rw [e] <;> decide))
  · exact (((hv he).X x.good i).real x.good).trans
      ((x.time.inv.mul (x.models _)).compare (m.mul x.root)
        (by rcases dRate_cases a with e|e <;> rw [e] <;> decide))

lemma low : Energy.Low (system s z) N p := by
  intro a I hi i
  have hd := (field_reg hz a).of_le (show N + 1 ≤ N + 2 by omega)
  exact ((h.field_grad hz a).grad_real x.good hd I (by omega) i).trans
    ((x.models _).compare (x.cost (dRate a)) (by rcases dRate_cases a with e|e <;> rw [e] <;> decide))

end Incoming

/-! ## Bootstrap on a slice -/

private lemma pack_grad {a : Hy ℝ} (hp : Good p) (hz : Ev (s.Zone N p))
    (hg : ∀ i j, J k a (grad (s.u i j)) p) :
    J k a (grad s.h) p :=
  .pi fun n => .matrix fun i j => ((hg i j).apply n).congr hp
    (hz.mono fun hi => hi.eventually.mono fun _ hq => (hq.pd_u ..).symm)

variable {T : Hy ℝ}

/-- Low-order wave gradient bounds are assumed on one slice. -/
structure Slice (s : Hy Setup) (z : Params) (N : ℕ) (T : Hy ℝ) : Prop
    extends Valid s z N where
  low {p : Hy (V 4)} : Ev (s.slab.slice T p) → Energy.Low (system s z) N p

namespace Slice

variable (h : Slice s z N T) (hp : Ev (s.slab.slice T p))
include h hp

lemma size : Scale z p := h.scale (hp.mono fun hi => hi.1)

lemma ok : Ev (s.Zone N p) := h.zone (hp.mono fun hi => hi.1)

lemma edge (he : Ev (nearEdge p)) : Incoming s N (h.size hp) :=
  h.collar (hp.mono fun hi => hi.1) he

lemma der (a : Waves) :
    J (N - 3) ((h.size hp).r (dRate a)) (grad (s.field a)) p := by
  have x := h.size hp
  refine .grad_of_word x.good ((field_reg (h.ok hp) a).of_le (by omega)) fun I hi i => ?_
  exact ((h.low hp a I hi i).trans (x.cost (dRate a)).1).abs

lemma dh :
    J (N - 3) ((h.size hp).r rP) (grad s.h) p :=
  pack_grad (h.size hp).good (h.ok hp) fun i j => h.der hp (.inl (i, j))

/-- First radial integration: metric unknown. -/
lemma val :
    J (N - 3) ((h.size hp).r rU) s.h p := by
  refine radial h.sector h.size _ (by decide) ?_ hp
  intro q hq y
  have hr : Reg (N + 2) s.h q := (h.ok hq).mono fun hi => hi.cd_h
  exact ⟨hr.of_le (by omega), (h.dh hq).mono (y.mono (by decide)),
    fun he => ((h.edge hq he).val.of_le (by omega)).mono (y.mono (by decide))⟩

/-- Low tier for pointwise estimates; leave one derivative for tangential bounds. -/
def tier : Tiers p := (h.size hp).low (N - 4)

lemma good (i : Fin 3) : O (h.size hp) (h.tier hp) (rU / rt) (X i s.h) := by
  have x := h.size hp
  have hh := (h.val hp).of_le (show N - 4 + 1 ≤ N - 3 by have := h.order; omega)
  change O x _ (rt⁻¹ * rU) _
  exact O.of_match (x.time.inv.mul (x.models rU)) (hh.X x.good i)

lemma boot : Boot s (h.size hp) (h.tier hp) where
  toInputs := h.data (hp.mono fun hi => hi.1) _ _ (Nat.sub_le ..)
  val := O.of_j ((h.val hp).of_le (show N - 4 ≤ N - 3 by omega))
  dh := O.of_j ((h.dh hp).of_le (show N - 4 ≤ N - 3 by omega))
  good i := (h.good hp i).mono (by decide)

/-- Second radial integration: longitudinal term after gradient improvement. -/
lemma long :
    J (N - 4) ((h.size hp).r rV) s.long p := by
  refine radial h.sector h.size _ (by decide) ?_ hp
  intro q hq y
  have hr : Reg (N + 2) s.long q := (h.ok hq).mono fun hi => hi.cd_long
  exact ⟨hr.of_le (by omega), (h.boot hq).grad_long.low.mono (y.mono (by decide)),
    fun he => (((h.edge hq he).long he).of_le (by omega)).mono (y.mono (by decide))⟩

lemma full : Full s (h.size hp) (h.tier hp) where
  toBoot := h.boot hp
  der a := O.of_j ((h.der hp a).of_le (show N - 4 ≤ N - 3 by omega))
  long := O.of_j (h.long hp)

/-- Finer variant for Leg. -/
lemma potential (hm : z.mode = .leg)
    (he : Ev (∀ q, s.slab.here q → nearEdge q → s.g =ᶠ[𝓝 q] s.g₀)) :
    O (h.size hp) (h.tier hp) rFine s.potential := by
  suffices hg : J (N - 4) ((h.size hp).r rFine) s.potential p from O.of_j hg
  refine radial h.sector h.size _ (by decide) ?_ hp
  intro q hq y
  have hr : Reg (N + 2) s.potential q := (h.ok hq).mono fun hi => hi.cd_potential
  have grad' := (h.boot hq).grad_potential hm (h.good hq)
  refine ⟨hr.of_le (by omega), grad'.low.mono (y.mono (by decide)), fun hed => ?_⟩
  refine J.zero.congr y.good ?_
  filter_upwards [he, hq, hed] with i hh hx hne
  refine (hh q hx.1 hne).mono fun v hv => ?_
  have hv' : s.fake v = 0 := funext fun a => by
    simp [Setup.fake, pureDir, Setup.h, hv]
  rw [Setup.potential, hv', map_zero]

/-! ### Top-order response -/

variable {l : Hy ℝ} (hi : Energy.High (system s z) N p l)
include hi

def tiers : Tiers p where
  good := (h.size hp).good
  lo := N - 4
  top := N
  order := Nat.sub_le ..
  twice := by have := h.order; omega
  loss := l
  one := .of_le (.of_forall fun {_} => zero_le_one) hi.one

lemma top_der (a : Waves) :
    J N (l * (h.size hp).r (dRate a)) (grad (s.field a)) p := by
  have x := h.size hp
  refine .grad_of_word x.good ((field_reg (h.ok hp) a).of_le (by omega)) fun I hI i => ?_
  exact ((hi.der a I hI i).trans (Bound.rfl.mul (x.cost (dRate a)).1)).abs

lemma top_hardy (b : Hardys) :
    J N (l * (h.size hp).r (eRate b)) (s.hardy b) p := by
  have x := h.size hp
  have hr : Reg (N + 2) (s.hardy b) p := (h.ok hp).mono fun hj => hj.cd_hardy b
  refine .of_word x.good (hr.of_le (by omega)) fun I hI => ?_
  exact ((hi.val b I hI).trans (Bound.rfl.mul (x.cost (eRate b)).1)).abs

lemma top_good (a : Fin 3) :
    J N (l * (h.size hp).r rR) (X a s.h) p := by
  have x := h.size hp
  refine .matrix fun i j => ?_
  have hd : Reg (N + 1) (s.u i j) p := (field_reg (h.ok hp) (.inl (i, j))).of_le (by omega)
  refine (j_X_of_word x.good hd ?_ a).congr x.good
    ((h.ok hp).mono fun hv => hv.eventually.mono fun _ hq => (hq.X_u a i j).symm)
  intro I hI b
  have m := (x.root.mul (x.cost rP)).compare (x.models rR) (by decide)
  have hh := hi.good (.inl (i, j)) I hI b
  simp only [mul_assoc] at hh
  exact (hh.trans (Bound.rfl.mul m)).abs

attribute [local semireducible] O

lemma all : Full s (h.size hp) (h.tiers hp hi) where
  toInputs := h.data (hp.mono fun hi => hi.1) _ _ le_rfl
  val := ⟨(h.full hp).val.low, .matrix fun i j => h.top_hardy hp hi (some (i, j))⟩
  dh := ⟨(h.full hp).dh.low, pack_grad (h.size hp).good (h.ok hp)
    (fun i j => h.top_der hp hi (.inl (i, j)))⟩
  good a := ⟨((h.full hp).good a).low, h.top_good hp hi a⟩
  der a := ⟨((h.full hp).der a).low, h.top_der hp hi a⟩
  long := ⟨h.long hp, h.top_hardy hp hi none⟩

omit hi in
lemma response : Energy.Response (system s z) N z.mode p where
  coeff := (h.full hp).coeff
    (show 1 ≤ N - 4 by have := h.order; omega) (h.full hp).long
  wave hi := (h.all hp hi).response_wave
  hardy hi := (h.all hp hi).response_hardy

end Slice

lemma outflow.smul {A : Mat 4 4} {v : V 4} (h : outflow A v) {c : ℝ} (hc : 0 < c) :
    outflow (c • A) v := by
  rw [outflow, smul_bil, smul_bil]
  exact ⟨mul_neg_of_pos_of_neg hc h.1, mul_pos hc h.2⟩

namespace Valid

variable (h : Valid s z N)
include h

lemma energy (hw : Ev s.Wall) : Energy.Valid (system s z) N z.mode where
  order := (show 3 ≤ 12 by decide).trans h.order
  late := h.late
  sector := h.sector
  wall := ev_forall.mpr fun _ => ev_imp.mpr fun hp =>
    (hw.and ((h.zone hp).and hp)).mono fun hi he =>
      (hi.1 _ hi.2.2 he).smul hi.2.1.pos
  regular := ev_forall.mpr fun _ => ev_imp.mpr fun hp =>
    (h.zone hp).mono fun hi =>
      ⟨hi.eventually.mono (fun _ hj => hj.symm_principal), hi.cd_principal, hi.cd_field, hi.cd_hardy⟩
  weights := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have hr := h.time ht
    refine hr.sigma_pos.and (ev_and.mpr ⟨?_, ?_⟩)
    · exact eventually_all.mpr fun a => hr.wave (dRate_cases a)
    · refine eventually_all.mpr fun b => (hr.hardy (x := eRate b) ?_ ?_).mono fun hi => hi.1
      all_goals cases b <;> rw [eRate] <;> decide
  small ht := ⟨(h.time ht).small, (h.time ht).logs⟩
  wave hp he := (h.incoming hp he (h.scale hp)).wave (h.zone hp)
  hardy hp he b I hi := by
    have x := h.scale hp
    have hb := (h.collar hp he).hardy he b
    exact ((hb.Zpow x.good I (l := 0) ((Nat.zero_add _).trans_le hi)).real x.good).trans
      (x.gain.mul (x.cost (eRate b))).2
  response {p} hp hl := by
    have hs : Slice s z N (t p) :=
      ⟨h, fun hq => hl _ (ev_and.mp hq).1 (ev_and.mp hq).2⟩
    exact hs.response (hp.mono fun hi => ⟨hi, rfl⟩)

lemma slice [Energy.Estimate] (ht : Ev (T = s.slab.a) ∨ Ev s.Wall) :
    Slice s z N T where
  toValid := h
  low hp := by
    obtain ⟨hp', hpT⟩ := ev_and.mp hp
    rcases ht with he|hw
    · have hi := h.incoming hp' ((hpT.and he).mono fun hj => .inl (hj.1.trans hj.2)) (h.scale hp')
      exact hi.low (h.zone hp')
    · exact Energy.Estimate.low (h.energy hw) _ hp'

end Valid

/-! ## Leg -/

namespace Leg.Solution

def params (σ ε : Hy ℝ) : Params := ⟨.leg, σ, ε⟩

lemma leg_mode (σ ε : Hy ℝ) : (params σ ε).mode = .leg := rfl

variable {σ ε : Hy ℝ} (h : Solution s N σ ε)
include h

private lemma band : Ev (Band s.slab.a σ ε) := by
  filter_upwards [h.scales, h.small.lt] with i hi hlt
  rw [abs_one] at hlt
  exact ⟨hi.1, (lt_of_abs_lt hlt).le, hi.2.1, hi.2.2.1, hi.2.2.2⟩

private lemma late : Near atTop s.slab.a := by
  refine tendsto_atTop.2 fun C => ?_
  obtain ⟨D, hd⟩ := exists_gt (max C 1)
  obtain ⟨hc, hd⟩ := max_lt_iff.mp hd
  filter_upwards [h.band, h.small.lt_mul
    (inv_pos.mpr (zero_lt_one.trans hd))] with i hi hs
  rw [abs_one, mul_one] at hs
  have le : ε ≤ σ := hi.b_le.trans (pow_le_of_le_one hi.a_pos.le hi.a_le (by decide))
  have dh : D ≤ ε⁻¹ := by
    rw [← inv_inv D]
    exact inv_anti₀ hi.b_pos (le.trans (lt_of_abs_lt hs).le)
  exact hc.le.trans (dh.trans
    ((le_self_pow₀ (hd.le.trans dh) (by decide)).trans hi.late))

private lemma time {r : Hy ℝ} (hr : Ev (r ∈ Set.Icc s.slab.a s.slab.b)) :
    Time (params σ ε) r := by
  have hb : Ev (Band r σ ε) :=
    (h.band.and hr).mono fun hi => { hi.1 with late := hi.1.late.trans hi.2.1 }
  have hlo : Ev (1 ≤ r) :=
    (hr.and (h.late.tendsto.eventually (eventually_ge_atTop 1))).mono fun hi => hi.2.trans hi.1.1
  refine ⟨hb, hlo, h.small, Bound.trans (Bound.of_le ?_ ?_) h.logs⟩
  · exact (hb.and hlo).mono fun hi => mul_nonneg hi.1.a_pos.le (Real.log_nonneg hi.2)
  · exact ((hb.and hlo).and hr).mono fun hi =>
      mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hi.1.2) hi.2.2)
        hi.1.1.a_pos.le

private lemma inputs (hp : Ev (s.slab.here p))
    (x : Scale (params σ ε) p) (w : Tiers p) (hw : w.top ≤ N) : Inputs s x w := by
  have b := h.background hp
  have dn : Match x rτ (ε ^ 2) := (x.b.pow 2).changeMode (leg_mode σ ε) rfl
  have gap : Match x rGap (σ⁻¹ / t p ^ 2) :=
    (x.sigma.inv.div (x.time.pow 2)).changeMode (leg_mode σ ε) rfl
  have cf : O x (x.low N) 1 s.c :=
    O.addBack (O.of_match dn b.factor) (by decide)
  have factor : O x w rτ (fun q => s.c q - 1) := .of_match dn (b.factor.of_le hw)
  have pos := (factor.near (by decide)).tendsto.eventually (lt_mem_nhds zero_lt_one)
  have rc := (cf.low.reg x.good).of_le (show 1 ≤ N from (by decide : 1 ≤ 12).trans h.order)
  have hz : Ev (s.Zone N p) := by
    filter_upwards [h.regular, hp, x.good.ev, rc.ev, pos] with i a d e f g
    exact ⟨a _ d, e, f, g⟩
  exact
    { zone := hz.mono fun hi => hi.lower hw
      gap := .of_match gap ((h.gauge hp).of_le (by omega))
      gradGap := .of_match ((x.q.inv.mul gap).changeMode (leg_mode σ ε) rfl)
        (((h.gauge hp).grad x.good).of_le hw)
      dev₀ := .of_match dn (b.val.of_le hw)
      dg₀ := .of_match (dn.div x.time) (b.der.of_le hw)
      ddg₀ := .of_match (dn.div (x.time.pow 2)) (b.hess.of_le hw)
      factor := factor
      dc := .of_match (dn.div x.time) (b.derFactor.of_le hw)
      two := .of_match (dn.mul x.theta) (b.two.of_le hw)
      one := .of_match (x.gain.mul x.root) (b.one.of_le hw)
      defect := .of_match (x.sigma.inv.div (x.time.pow 3)) ((h.defect hp).of_le hw)
      lam := .of_match (dn.div (x.time.pow 2)) (.const_real b.lam) }

private lemma valid : Valid s (params σ ε) N where
  order := h.order
  late := h.late
  time := h.time
  sector := h.sector
  data := h.inputs
  incoming {p} hp hd x := by
    have edge (he : Ev (nearEdge p)) :=
      (h.collar.and (hp.and he)).mono fun hi => hi.1 _ hi.2.1 hi.2.2
    have hh : J (N + 1) (x.r rIn) s.h p := by
      rcases ev_or.mp hd with ht|he
      · exact (h.initial hp ht).mono
          ((x.sigma.inv.div x.time).changeMode (y := rIn) (leg_mode σ ε) rfl).1
      · exact J.zero.congr x.good
          ((edge he).mono fun hi => hi.mono fun _ hq => sub_eq_zero.mpr hq)
    refine ⟨hh.of_le (Nat.le_succ _), fun _ => hh,
      (hh.grad x.good).mono
        ((x.q.inv.mul (x.models rIn)).changeMode (y := rInGrad) (leg_mode σ ε) rfl).1, ?_⟩
    intro he
    refine J.zero.congr x.good ((edge he).mono fun hi => hi.mono fun _ hq => ?_)
    rw [Setup.long, Setup.B, Setup.A, Setup.A₀, hq, sub_self, zero_bil]

theorem decay [Energy.Estimate] (hp : Ev (s.slab.here p))
    (ht : Ev (t p = s.slab.a) ∨ Ev s.Wall) : Decay s N σ ε p := by
  have hs := h.valid.slice ht
  have hm := leg_mode σ ε
  have hd : Ev (s.slab.slice (t p) p) := hp.mono fun hi => ⟨hi, rfl⟩
  have x := hs.size hd
  have u : Match x rU ((σ⁻¹) ^ 20 / t p) :=
    ((x.sigma.inv.pow 20).div x.time).changeMode hm rfl
  have r := ((x.sigma.inv.pow 42).mul x.q).div (x.time.pow 2)
  have proj := x.b.div (x.time.pow 2)
  have f := hs.full hd
  have pot := hs.potential hd hm h.collar
  have lo : N - 6 + 1 ≤ N - 4 := by have := h.order; omega
  have lo' := Nat.le_of_succ_le lo
  exact
    { field := (f.val.low.of_le lo').mono u.2
      inverse := (f.B.low.of_le lo').mono u.2
      corrected := ((f.corrected hm pot).low.of_le lo').mono r.2
      long := ((f.long_fine hm pot f.long).low.of_le lo').mono r.2
      projected := fun i j => (f.projected hm f.long lo i j).mono proj.2 }

end Leg.Solution

/-! ## Wide -/

namespace Wide

def params : Params := ⟨.wide, 1, 1⟩

lemma mode : params.mode = .wide := rfl

lemma time {r : Hy ℝ} (hr : Near atTop r) : Time params r := by
  have hl : Ev (1 ≤ r) := hr.tendsto.eventually (eventually_ge_atTop 1)
  have logs : params.σ r * Real.log r ≲ 1 := by
    refine bound_one_iff.mpr ⟨500, ?_⟩
    filter_upwards [hl] with i hi
    change |r ^ (-0.002 : ℝ) * _| ≤ _
    have hp := (zero_lt_one.trans_le hi)
    rw [Real.rpow_neg hp.le, abs_of_nonneg (mul_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg hp.le _)) (Real.log_nonneg hi)),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hp _)]
    have hd := Real.log_le_rpow_div hp.le (by norm_num : (0 : ℝ) < 0.002)
    exact hd.trans_eq (by rw [div_eq_mul_inv, show (0.002 : ℝ)⁻¹ = 500 by norm_num])
  refine ⟨hl.mono fun hi => ⟨one_pos, le_rfl, one_pos, ?_, ?_⟩, hl, ?_, logs⟩
  · simp [params]
  · simpa [params] using hi
  intro hn
  have hb : Real.log r ≲ 1 := by simpa using
    (hn.mul (Bound.rfl (x := Real.log r))).trans logs
  obtain ⟨C, hc⟩ := bound_one_iff.mp hb
  obtain ⟨i, hi, hi'⟩ := (hc.and
    ((Real.tendsto_log_atTop.comp hr.tendsto).eventually (eventually_gt_atTop C))).exists
  exact (le_of_abs_le hi).not_gt hi'

local notation "MetricField" => V 4 → Mat 4 4

section
variable (a b : ℝ) (g : MetricField)

def setup : Setup where
  slab := { a := a, b := b, φ := fun _ => 2 }
  g := g
  g₀ := fun _ => eta 4
  lam := 0
  c := fun _ => 1

lemma A₀ (q : V 4) : (setup a b g).A₀ q = eta 4 := inv_eta _

lemma gap : (setup a b g).gap = H g := by
  funext q
  rw [Setup.gap]
  change H g q - H (fun _ => eta 4) q = _
  rw [H_eq (fun _ => eta 4), grad_const, map_zero, sub_zero]

lemma long : (setup a b g).long = κ g := by
  funext q
  rw [Setup.long, Setup.B, A₀]
  rfl

lemma conf (q : V 4) : (setup a b g).conformalBackground q = 0 := by
  rw [Setup.conformalBackground, A₀]
  exact sub_eq_zero.mpr (one_smul _ _)

lemma grad_h : grad (setup a b g).h = grad g :=
  funext fun _ => funext fun _ => pd_sub_const _

lemma no_sector (q : V 4) (h : (setup a b g).slab.φ q ≤ 1) : False :=
  (by norm_num : ¬(2 : ℝ) ≤ 1) h

lemma wall : (setup a b g).Wall :=
  fun _ _ h => (no_sector a b g _ h).elim

end

variable {a b : Hy ℝ} {g : Hy MetricField}
variable (h : Solution a b g) (hp : Ev (region a b p))
include h hp

private lemma inputs (x : Scale params p) (w : Tiers p) (hw : w.top ≤ 60) :
    Inputs (setup a b g) x w where
  zone := by
    filter_upwards [h.vacuum, hp] with i hi hp'
    refine Setup.Zone.lower ?_ hw
    obtain ⟨hm, hr⟩ := hi p hp'
    exact
      { metric := hm.of_le (by decide)
        reference := ⟨contDiffAt_const, Eventually.of_forall (fun _ => isSymm_eta _),
          (lorentz_eta 4).det_ne⟩
        vacuum := hr.mono fun _ hq => hq.trans (zero_smul _ _).symm
        inside := hp'.inside
        factor := contDiffAt_const
        pos := one_pos }
  gap := by
    refine (O.of_match ((x.timePow (-625) ?_).changeMode (y := rGap) mode rfl)
      ((h.gauge hp).gauge.of_le hw)).congr_all fun _ => congrFun (gap ..) _
    norm_num
  gradGap := by
    refine (O.of_match (((x.timePow (-1000) ?_).mul (x.qPow (-100) ?_)).changeMode
      (y := rGradGap) mode rfl)
      ((h.gauge hp).gradGauge.of_le hw)).congr_all fun _ => by rw [gap]
    all_goals norm_num
  dev₀ := O.zero.congr_all fun _ => sub_self (eta 4)
  dg₀ := O.zero.congr_all fun _ => grad_const _ _
  ddg₀ := O.zero.congr_all fun q => by
    rw [show grad (setup a b g).g₀ = (fun _ => 0) from funext fun _ => grad_const _ _,
      grad_const]
  factor := O.zero.congr_all fun _ => sub_self (1 : ℝ)
  dc := O.zero.congr_all fun _ => grad_const _ _
  two := O.zero.congr_all fun _ => by rw [conf, zero_bil]
  one := O.zero.congr_all fun _ => by rw [conf, zero_mulVec]
  defect := O.zero.congr_all fun _ => by
    simp only [Setup.defect, setup, Coord.ricci_const, Pi.zero_apply, zero_smul, sub_zero]
  lam := .zero

private lemma incoming (x : Scale params p) (hd : Ev (t p = a ∨ nearEdge p)) :
    Incoming (setup a b g) 60 x := by
  by_cases he : Ev (nearEdge p)
  · have hq : Q p ≐ 1 := by
      refine ⟨bound_one_iff.mpr ⟨4, ?_⟩, .of_le (.of_forall fun {_} => zero_le_one) x.thick⟩
      filter_upwards [he, x.good.ev] with i hi hi'
      rw [abs_of_pos hi'.Q_pos]
      unfold nearEdge at hi
      rarith [hi, hi'.Q_le_twice]
    have q1 : Match x rq⁻¹ 1 := x.q.inv.of_same (by simpa using hq.symm.inv)
    have v := (x.timePow (-250) (e := -0.5) (by norm_num)).mul q1
    have d := x.time.inv.mul q1
    simp only [mul_one] at v d
    have hc := h.collar hp he
    have hv := hc.field.mono (v.compareMode (x.models rIn) mode (by decide))
    refine ⟨hv.of_le (by decide), fun _ => hv, ?_, fun _ => ?_⟩
    · exact ((hc.der.mono (d.compareMode (x.models rInGrad) mode (by decide)))).congr_all
        fun _ => congrFun (grad_h ..) _
    · exact (hc.long.mono ((x.timePow (-600) (by norm_num)).compareMode
        (x.models (slack * rV)) mode (by decide))).congr_all fun _ => congrFun (long ..) _
  · have hi := h.initial hp ((ev_or.mp hd).resolve_right he)
    refine ⟨hi.field.mono (x.time.inv.compareMode (x.models _) mode (by decide)),
      fun e => (he (e.resolve_left (by rw [mode]; decide))).elim, ?_, fun e => (he e).elim⟩
    exact (hi.der.mono ((x.time.mul x.q).inv.compareMode (x.models rInGrad) mode
      (by decide))).congr_all fun _ => congrFun (grad_h ..) _

omit hp in
private lemma valid : Valid (setup a b g) params 60 where
  order := by decide
  late := h.late
  time hr := time (tendsto_atTop_mono' _ (hr.mono fun hi => hi.1) h.late.tendsto)
  sector := by
    refine ⟨.of_forall (fun {_} _ _ => contDiffAt_const), fun _ he => ?_,
      1, zero_lt_one, .of_forall fun {_} _ _ he => (no_sector a b g _ he).elim⟩
    obtain ⟨i, hi⟩ := he.exists
    exact (no_sector _ _ _ _ hi).elim
  data hp' := inputs h (hp'.mono fun hi => hi.1)
  incoming hp' hd x := incoming h (hp'.mono fun hi => hi.1) x hd

theorem decay [Energy.Estimate] : Decay g p := by
  have hs := (valid h).slice (T := t p) (.inr (.of_forall fun {_} => wall a b g))
  have hd : Ev ((setup a b g).slab.slice (t p) p) :=
    hp.mono fun hi => ⟨⟨hi, by change (0 : ℝ) ≤ 2; norm_num⟩, rfl⟩
  have x := hs.size hd
  have u : Match x rU (U p) :=
    ((x.timePow (-220) (by norm_num)).mul (x.qPow 150 (by norm_num))).changeMode mode rfl
  have v : Match x rP (P p) :=
    ((x.timePow (-475) (by norm_num)).mul (x.qPow (-100) (by norm_num))).changeMode mode rfl
  have r : Match x rR ((t p) ^ (-1.12 : ℝ)) :=
    (x.timePow (-560) (by norm_num)).changeMode mode rfl
  have hf : J 55 (U p) (dev g) p :=
    ((hs.val hd).mono u.2).of_le (by decide)
  refine ⟨hf, ?_, fun i => ?_, hf.jnorm_bound x.good
    (.of_le (.of_forall fun {_} => zero_le_one) x.thick)⟩
  · exact (((hs.dh hd).mono v.2).of_le (by decide)).congr_all fun _ => congrFun (grad_h ..).symm _
  · have hb := ((hs.boot hd).long_pd_h i).real.trans r.2
    refine hb.congr (.of_forall fun {_} => ?_) (.of_forall fun {_} => rfl)
    rw [A₀, eta_eta]
    exact congrArg (fun m => bil m _ _) (congrFun (congrFun (grad_h ..) p) i)

end Wide

theorem legEstimate [Energy.Estimate] : Leg.Estimate :=
  ⟨fun h _ => h.decay⟩

theorem wideEstimate [Energy.Estimate] : Estimate :=
  ⟨fun h _ hp => Wide.decay h hp⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Past.LR.legEstimate SmoothBranching.Past.LR.wideEstimate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR
