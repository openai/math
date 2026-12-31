module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Molding.MoldLimits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.InstantAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Outflow near the red ray

Here is the central calculation of wedge geometry (Hh1).
To test the boundary conormal, the aligned Hamiltonian to leading
order is just the generator of dilation. The radius-power correction
in the barrier thus pays for the zoom error; we can afford metric
discrepancy quadratic in radius as well. Right on the ray we have
exact alignment.

This file also packages the resulting test at any point for built
molds (elsewhere by strictness of the underlying reference design),
then handles the existence part (`Build`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Molding

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open Cone.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith
open _root_.Filter Set Ultra SmoothBranching.Frame Ultra.Frame Geometry Bichar
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

section
open SmoothBranching.Extensions

variable {a : ℕ} {M : Mold}

namespace Sharp

/-! ## Spatial marks

The spatial part of a barrier normal in slot coordinates.
-/

def mark (r : Rates) (β : ℝ) (y : V 3) : V 3 :=
  tx 1 ((-β) • grad r.rho (sp y))

section
variable {r : Rates} {β : ℝ} {y : V 3}

lemma mark_dot (w : V 3) :
    mark r β y ⬝ᵥ w = w 0 - β * fderiv ℝ r.rho (sp y) (sp w) := by
  rw [dotProduct_comm, mark, dot_tx, mul_one, dotProduct_comm, smul_dotProduct,
    grad_dot, smul_eq_mul, neg_mul, sub_eq_add_neg]

lemma mark_zero (hr : r.Weights) : mark r β 0 = tx 1 0 := by
  have z : grad r.rho 0 = 0 := by funext; simp [grad, pd, hr.hasFDerivAt_rho_zero.fderiv]
  simp [mark, z]

lemma near_mark (hr : r.Weights)
    {r' : Hy Rates} {β' : Hy ℝ} {y' : Hy (V 3)}
    (hr' : Near (𝓝 r) r') (hb : Near (𝓝 β) β') (hy : Near (𝓝 y) y') :
    Near (𝓝 (mark r β y)) (mark r' β' y') := by
  have nd := (hr'.prodMk (hy.map_nhds continuous_sp.continuousAt)).map_nhds
    (hr.continuousAt_fderiv_rho _)
  have ng : Near (𝓝 (grad r.rho (sp y))) (grad r'.rho (sp y')) :=
    near_pi.mpr (fun i => nd.clm_apply (.const _))
  exact (hb.neg.smul ng).map_nhds (continuousAt_const.tx continuousAt_id)

lemma dil_0 (r : Rates) (T : ℝ) : r.dil T 0 = Real.exp (T * r.κ) := rfl

lemma rho_dil (hr : r.Weights) (T : ℝ) (z : V 2) :
    r.rho (sp (r.dil T) * z) = Real.exp (T * r.κ) * r.rho z :=
  hr.scale_exp T ▸ hr.rho_scale (Real.exp_pos _) z

lemma rho_dil_speed (hr : r.Weights) (z : V 2) :
    fderiv ℝ r.rho z (sp r.speed * z) = r.κ * r.rho z := by
  have hx : HasDerivAt (fun t => sp (r.dil t) * z) (sp r.speed * z) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    simpa only [one_mul, zero_mul, Real.exp_zero] using!
      ((hasDerivAt_id' (0 : ℝ)).mul_const (r.speed i.succ)).exp.mul_const (z i)
  have he : z = sp (r.dil 0) * z := by rw [r.dil_zero]; exact (one_mul z).symm
  have hd := (hr.differentiable_rho z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hx he
  rw [show r.rho ∘ (fun t => sp (r.dil t) * z) = _ from funext (fun t => rho_dil hr t z)] at hd
  exact hd.unique (by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const r.κ).exp.mul_const (r.rho z))

lemma euler (hr : r.Weights) :
    mark r β y ⬝ᵥ (r.speed * y) = r.κ * y 0 - β * (r.κ * r.rho (sp y)) :=
  (mark_dot _).trans (by rw [← rho_dil_speed hr]; rfl)

lemma diff_rho_dil (hr : r.Weights) (T : ℝ) (z v : V 2) :
    fderiv ℝ r.rho (sp (r.dil T) * z) (sp (r.dil T) * v) =
      Real.exp (T * r.κ) * fderiv ℝ r.rho z v := by
  let L := ContinuousLinearMap.mul ℝ (V 2) (sp (r.dil T))
  have hd := (hr.differentiable_rho _).hasFDerivAt.comp z L.hasFDerivAt
  rw [show r.rho ∘ L = _ from funext (rho_dil hr T)] at hd
  exact congrArg (fun f => f v) (hd.unique ((hr.differentiable_rho z).hasFDerivAt.const_mul _))

lemma mark_dil (hr : r.Weights) (T : ℝ) :
    mark r β (r.dil T * y) =
      Real.exp (T * r.κ) • ((r.dil T)⁻¹ * mark r β y) := by
  have h (w : V 3) : mark r β (r.dil T * y) ⬝ᵥ (r.dil T * w) =
      Real.exp (T * r.κ) * (mark r β y ⬝ᵥ w) := by
    rw [mark_dot, mark_dot, Pi.mul_apply, dil_0]
    have sp_mul (u v : V 3) : sp (u * v) = sp u * sp v := rfl
    rw [sp_mul, sp_mul, diff_rho_dil hr]
    rarith
  funext i
  specialize h (Pi.single i 1)
  have e : r.dil T * Pi.single i 1 = Pi.single i (r.dil T i) := by
    funext j
    by_cases e : j = i <;> simp [e]
  rw [e, dotProduct_single, dotProduct_single, mul_one] at h
  rw [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.inv_apply,
    mul_left_comm, ← h, mul_comm _ (r.dil T i), inv_mul_cancel_left₀ (r.dil_pos _ _).ne']

/-! ## The test in an aligned chart at time zero -/

def pitch (δ b τ d : ℝ) := b - (1 + δ) * d ^ δ - τ

def height (r : Rates) (g : Met) (s u : Slot a) (y : V 3)
    (δ b τ d : ℝ) : ℝ :=
  ham (s.metric u g 0 y) (mark r (pitch δ b τ d) y) - τ * r.κ * d

lemma height_dil (hr : r.Weights)
    (g : Met) (s u : Slot a) {T δ b τ d : ℝ} (hd : d = Real.exp (T * r.κ))
    {z : V 3} (hz : z 0 = b - d ^ δ) (hz' : r.rho (sp z) = 1) :
    height r g s u (r.dil T * z) δ b τ d =
      d * (scaledH g r 0 s u T (z, mark r (pitch δ b τ d) z) + r.κ * δ * d ^ δ) := by
  simp only [height, mark_dil hr, scaledH, Rates.dilPhase]
  rw [ham_smul _ _ (Real.exp_pos _).le, euler hr, hz, hz', ← hd, pitch]
  rarith

lemma height_zero [InstantAPI]
    (ha : 2 ≤ a) (hr : r.Weights) {g : Met} {s u : Slot a}
    (hg : Good g 0 s) (hu : u = Frame.field g r 0 s)
    (δ b τ : ℝ) :
    height r g s u 0 δ b τ 0 = 0 := by
  rw [height, mark_zero hr, mul_zero, sub_zero]
  exact (field_HGood ha hg (congrArg _ hu)).zero

lemma tiny_pow {d : Hy ℝ} (hd : Near (𝓝 0) d) {p : ℝ} (hp : 0 < p) :
    Near (𝓝 0) (d ^ p) := by
  simpa only [Real.zero_rpow hp.ne'] using near_pow hd hp

lemma clock (hr : r.Weights) {d : ℝ} (hd : 0 < d) :
    ∃ T, d = Real.exp (T * r.κ) :=
  ⟨Real.log d / r.κ, by rw [div_mul_cancel₀ _ hr.κ_pos.ne', Real.exp_log hd]⟩

lemma snapshot (r : Rates) (T : ℝ) (y : V 3) :
    ∃ z, y = r.dil T * z := by
  refine ⟨r.dil (-T) * y, ?_⟩
  rw [← mul_assoc, ← r.dil_add, add_neg_cancel, r.dil_zero, one_mul]

lemma back (hr : r.Weights) {T d : ℝ} (hd : d = Real.exp (T * r.κ))
    {y z : V 3} (he : y = r.dil T * z)
    (hy : r.rho (sp y) = d) :
    z 0 = (y 0) / d ∧ r.rho (sp z) = 1 ∧ ‖sp z‖ ≤ 1 := by
  subst y d
  constructor
  · rw [Pi.mul_apply, dil_0, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  change r.rho (sp (r.dil T) * sp z) = _ at hy
  rw [rho_dil hr] at hy
  have e := (mul_eq_left₀ (Real.exp_pos _).ne').mp hy
  refine ⟨e, (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)⟩
  simpa only [e, Real.one_rpow] using! hr.abs_le (sp z) i

end

abbrev Paper (g : Hy Met) (s₀ : Slot a) : Prop :=
  ∃ g₀, PlotAt (a + 2 : ℕ) uf (fun i (_ : ℝ) => @g i) (fun _ => g₀)
    (0, s₀.pt 0)

variable {s₀ : Slot a} {r₀ : Rates} {r : Hy Rates}
  {g : Hy Met} {s u : Hy (Slot a)}

structure Setup (r₀ : Rates) (s₀ : Slot a) (r : Hy Rates) (g : Hy Met)
    (s u : Hy (Slot a)) : Prop where
  valid : r₀.Valid a
  ok : s₀.OK
  rate : Near (𝓝 r₀) r
  slot : Near (𝓝 s₀) s
  paper : Paper g s₀
  field : Ev (u = Frame.field g r 0 s)

lemma Setup.score [Frame.ZoomAPI] (h : Setup r₀ s₀ r g s u)
    {T : Hy ℝ} (hT : Near atBot T)
    {l₀ : Phase} {l : Hy Phase} (hl : Near (𝓝 l₀) l) (hp : 0 < l₀.2 0) :
    Near (𝓝 0) (Real.exp (-T * (21/50 * common a * r.κ)) * scaledH g r 0 s u T l) := by
  obtain ⟨g₀, hg⟩ := h.paper
  rw [show a + 2 = 0 + a + 2 by omega] at hg
  have hdiv : Near (𝓝 1) (T / T) :=
    (Near.const _).congr ((hT.ev (eventually_lt_atBot 0)).mono fun ht => (div_self ht.ne).symm)
  have H := scaled_est (k := 0) (x := (0 : ℝ))
    (ui := fun i _ => @u i) (r := fun _ => r₀) (s := fun _ => s₀)
    (t := fun _ => 0) (T := fun i _ => @T i) (q := fun _ => 1)
    h.valid h.ok hg (tendsCAt_const tendsto_const_nhds)
    (tendsCAt_const h.slot.tendsto) (tendsCAt_const h.rate.tendsto)
    (tendsto_fst.eventually (h.field.mono fun hu => congrArg Slot.X hu))
    hT.tendsto zero_lt_one (tendsCAt_const hdiv.tendsto) hp
  exact H.value.tendsto.comp (tendsto_id.prodMk
    ((Near.const (0:ℝ)).prodMk hl).tendsto)

variable {T d : Hy ℝ}

lemma clock_near (hr : Near (𝓝 r₀) r) (hk : 0 < r₀.κ) (hd : Near (𝓝 0) d)
    (he : Ev (d = Real.exp (T * r.κ))) : Near atBot T := by
  have hp : Ev (0 < d) := he.mono fun e => e.symm ▸ Real.exp_pos _
  have hlog := Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hd.tendsto, hp⟩)
  have hk' : Near (𝓝 r₀.κ) r.κ := hr.fst
  have h : Near atBot (Real.log d * r.κ⁻¹) :=
    hlog.atBot_mul_pos (inv_pos.mpr hk) (hk'.tendsto.inv₀ hk.ne')
  apply h.congr
  filter_upwards [he, hk'.ev_pos hk] with _ he hp
  rw [he, Real.log_exp, mul_inv_cancel_right₀ hp.ne']

lemma Setup.error [Frame.ZoomAPI] (h : Setup r₀ s₀ r g s u)
    (hd : Near (𝓝 0) d) (he : Ev (d = Real.exp (T * r.κ)))
    {l₀ : Phase} {l : Hy Phase} (hl : Near (𝓝 l₀) l) (hp : 0 < l₀.2 0)
    {δ : ℝ} (hδ : δ = 0.1 * common a) :
    Near (𝓝 0) (scaledH g r 0 s u T l / d ^ δ) := by
  have sc := h.score (clock_near h.rate h.valid.κ_pos hd he) hl hp
  have ht := (tiny_pow hd (show 0 < 21/50 * common a - δ by
    linarith only [hδ, common_pos a])).mul sc
  rw [mul_zero] at ht
  apply ht.congr
  filter_upwards [he] with _ he
  rw [he, ← Real.exp_mul, ← Real.exp_mul, ← mul_assoc, ← Real.exp_add, div_eq_inv_mul (scaledH ..),
    ← Real.exp_neg]
  congr 2
  rarith

variable {y : Hy (V 3)} {b₀ τ₀ : ℝ} {b τ : Hy ℝ}

/-- Strict positivity with quadratic allowance. Dilate back to
unit angular radius; the rescaled phase stays bounded by the
anisotropic derivative formula (`mark_dil`). The power correction
dominates the rescaled Hamiltonian error available on paper. -/
lemma Setup.positive [Frame.ZoomAPI] (h : Setup r₀ s₀ r g s u)
    (hb : Near (𝓝 b₀) b) (ht : Near (𝓝 τ₀) τ)
    (hm : Sizes M a) (hd : Near (𝓝 0) d) (hp : Ev (0 < d))
    (hy : Ev (r.rho (sp y) = d)) (hv : Ev (y 0 = d * (b - d ^ M.δ))) (C : ℝ) :
    Ev (C * d^2 < height r g s u y M.δ b τ d) := by
  have hw := h.valid.weights
  have hew := h.rate.ev hw.eventually
  obtain ⟨T, he⟩ : ∃ T : Hy ℝ, Ev (d = Real.exp (T * r.κ)) := by
    have H : Ev (∃ T, d = Real.exp (T * r.κ)) := by
      filter_upwards [hew, hp] with _ hw hp using clock hw hp
    exact ev_exists.mp H
  obtain ⟨z, hz⟩ : ∃ z : Hy (V 3), Ev (y = r.dil T * z) :=
    ev_exists.mp (.of_forall (snapshot _ _ _))
  have back' : Ev (z 0 = b - d ^ M.δ ∧ r.rho (sp z) = 1 ∧ ‖sp z‖ ≤ 1) := by
    filter_upwards [hew, he, hp, hz, hy, hv] with _ hw he hp hz hy hv
    have H := back hw he hz hy
    rw [hv, mul_div_cancel_left₀ _ hp.ne'] at H
    exact H
  obtain ⟨z₀, hn⟩ : ∃ z₀, Near (𝓝 z₀) z := by
    obtain ⟨w₀, hn⟩ := exists_near_of_norm_le back'.right.right
    have h₀ := (hb.sub (tiny_pow hd hm.δ_pos)).congr (back'.left.mono Eq.symm)
    exact ⟨tx (b₀ - 0) w₀, near_pi.mpr (Fin.cases h₀ (fun i => hn.apply i))⟩
  have pitch' : Near (𝓝 (b₀ - (1 + M.δ) * 0 - τ₀)) (pitch M.δ b τ d) :=
    (hb.sub ((Near.const _).mul (tiny_pow hd hm.δ_pos))).sub ht
  have err := h.error hd he (hn.prodMk (near_mark hw h.rate pitch' hn))
    (show (0 : ℝ) < 1 from zero_lt_one) hm.δ
  have lower := err.add (h.rate.fst.mul (.const M.δ))
  have small := (Near.const C).mul (tiny_pow hd (sub_pos.mpr (hm.δ_small h.valid.large).2))
  have E := small.ev_lt lower (by simpa using! mul_pos h.valid.κ_pos hm.δ_pos)
  filter_upwards [hew, he, hp, hz, back', E] with _ hw he hp hz h E
  rw [hz, height_dil hw g s u he h.1 h.2.1]
  have hδ := Real.rpow_pos_of_pos hp M.δ
  rw [Real.rpow_sub hp, Real.rpow_one, ← mul_div_assoc, div_add' _ _ _ hδ.ne',
    div_lt_div_iff_of_pos_right hδ] at E
  rw [sq, mul_left_comm]
  exact mul_lt_mul_of_pos_left E hp

/-! ## Paper: making a high-order plot from halo jet bounds -/

lemma ascoli {x₀ : V 4} (k : ℕ)
    (h : ∀ x : Hy (V 4), Near (𝓝 x₀) x → JetAt .base (k + 1) 1 g x) :
    ∃ g₀, TendsCAt k uf (@g) g₀ x₀ := by
  obtain ⟨B, -, S, hS, he⟩ := uniformizeBound_near (l := 𝓝 x₀)
    (fun _ => True) (jnorm (k + 1) g) (fun _ => 1)
    (fun x hx _ => Budget.bound_base.mp (h x hx).bound)
  refine ⟨_, TendsCAt.ascoli (B := B) ?_⟩
  refine (eventually_prod_near (fun x => ContDiffAt ℝ (k + 1) g x ∧
    jnorm (k + 1) g x ≤ B)).mpr fun x hx => ?_
  filter_upwards [he, hx.ev hS, (h x hx).cd] with _ he hx hc
  exact ⟨by simpa using hc, (le_abs_self _).trans (by simpa using he x hx trivial)⟩

lemma make_symm {x₀ : V 4} {g₀ : Met} {k : ℕ}
    (h : TendsCAt k uf (@g) g₀ x₀)
    (hs : ∀ᶠ z in uf ×ˢ 𝓝 x₀, (@g z.1 z.2).IsSymm) :
    ∃ g₀, TendsCAt k uf (@g) g₀ x₀ ∧ ∀ z, (g₀ z).IsSymm := by
  let F (A : Mat 4 4) := (2⁻¹ : ℝ) • (A + Aᵀ)
  have tr : ContDiff ℝ k (fun A : Mat 4 4 => Aᵀ) :=
    (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toContinuousLinearEquiv.contDiff
  have cf : ContDiff ℝ k F := by unfold F; fun_prop
  refine ⟨F ∘ g₀, (h.andThen cf.contDiffAt.tendsCAt).congr (hs.mono ?_) .rfl, ?_⟩
  · intro z hz
    simp only [F, hz.eq, ← two_smul ℝ]
    exact inv_smul_smul₀ two_ne_zero _
  intro z
  simp [F, Matrix.IsSymm, add_comm]

lemma paper {x : Hy (V 4)} (hx : Near (𝓝 (s₀.pt 0)) x)
    {G : Mat 4 4} (hG : Sliced G) (hg : Near (𝓝 G) (g x))
    (h : ∀ y : Hy (V 4), Near (𝓝 (s₀.pt 0)) y →
      JetAt .base (a+3) 1 g y ∧ Ev (g y).IsSymm)
    (ho : s₀.OK) (hs : Near (𝓝 s₀) s) :
    Paper g s₀ ∧ Ev (Good g 0 s) := by
  have sym := (eventually_prod_near (fun y => (g y).IsSymm)).mpr (fun y hy => (h y hy).2)
  obtain ⟨g₀, h'⟩ := ascoli (a+2) (fun y hy => (h y hy).1)
  obtain ⟨g₀, h', sg⟩ := make_symm h' sym
  have lt : (2 : ℕ∞ω) ≤ (a + 2 : ℕ) := by exact_mod_cast Nat.le_add_left _ _
  have slice : Sliced (g₀ (s₀.pt 0)) := hg.unique (h'.near hx) ▸ hG
  have reg : Regular g₀ (s₀.pt 0) :=
    ⟨h'.contDiffAt.of_le lt,
      h'.contDiffAt.continuousAt.tendsto.eventually_sliced slice (.of_forall sg)⟩
  have rei : ∀ᶠ z in uf ×ˢ 𝓝 (s₀.pt 0), Regular (@g z.1) z.2 := by
    filter_upwards [h'.eventually_contDiffAt lt (by decide),
      (h'.tendsto.eventually_sliced slice sym).eventually_snd] with z hc hs
      using ⟨hc, hs⟩
  refine ⟨⟨_, plotAt_dummy h' reg rei _⟩, ?_⟩
  have pt : Near (𝓝 (s₀.pt 0)) (s.pt 0) :=
    hs.map_nhds (continuousAt_const.tx
      (Slot.cd_X (k := 0) contDiffAt_id contDiffAt_const).continuousAt)
  filter_upwards [hs.ev ho.eventually, (tendsto_id.prodMk pt.tendsto).eventually rei,
    (h _ pt).1.cd] with _ ho hr hc
  exact ⟨ho, hr, hc.of_le (Nat.cast_le.mpr (by omega))⟩

end Sharp

namespace Sharp

/-! ## Returning to Eulerian coordinates -/

lemma ext_dot {p q : V 4} (h : ∀ w, p ⬝ᵥ w = q ⬝ᵥ w) : p = q := by
  funext i
  simpa using h (Pi.single i 1)

def speed (G : Mat 4 4) (p : V 4) := minSpeed G (Pi.single 0 1) p

lemma normal_speed
    {c : View} {f : ℝ → Slot a} {x : V 4}
    (hc : DifferentiableAt ℝ c.coord x) (hw : c.r.Weights)
    (ho : ∀ t, (f t).OK) {u : Slot a} (hs : HasDerivAt f u (x 0))
    (he : c.coord =ᶠ[𝓝 x] (View.slot c.r f).coord)
    {g : Met} (hg : Sliced (g x))
    (M : Mold) (b τ : ℝ) :
    speed (g x) (M.normal c b τ x) =
      height c.r (shift (x 0) g) (f (x 0)) u (c.coord x) M.δ b τ (c.ρ x) := by
  let J := (f (x 0)).Xjet u (c.coord x)
  let t : V 4 := Pi.single 0 1
  let q := τ * c.r.κ * c.ρ x
  let p := mark c.r (pitch M.δ b τ (c.ρ x)) (c.coord x)
  have tj (w : V 4) : t ⬝ᵥ J *ᵥ w = w 0 := by simp [t, J, Slot.Xjet_mulVec]
  have et : Jᵀ *ᵥ t = t := ext_dot (by
    intro w
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, tj]
    simp [t])
  have ep : Jᵀ *ᵥ (M.normal c b τ x + q • t) = tx 0 p := ext_dot (by
    intro w
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, add_dotProduct,
      smul_dotProduct, smul_eq_mul, tj, normal_chart hc hw ho hs he,
      dotProduct_comm, dot_tx, mul_zero, zero_add, dotProduct_comm]
    unfold p q
    rw [mark_dot, pitch]
    rarith)
  have e : shift (x 0) g (tx 0 ((f (x 0)).X (c.coord x))) = g x := by
    rw [shift, he.self_of_nhds, X_coord _ _ (ho _), ← tx_add, zero_add, add_zero, tx_sp]
  rw [height, ham, Slot.metric, e]
  apply eq_sub_of_add_eq
  have h := minSpeed_pull ((ho (x 0)).det_Xjet_pos u (c.coord x)).ne' (g x) t
    (M.normal c b τ x + q • t)
  rw [et, ep, hg.speedMetric.minSpeed_shift] at h
  exact h.symm

lemma speed_error {G₀ : Mat 4 4} (hG : Sliced G₀)
    {p₀ : V 4} (hp : sp p₀ ≠ 0)
    {G H : Hy (Mat 4 4)} {p : Hy (V 4)}
    (h : Near (𝓝 G₀) G) (h' : Near (𝓝 G₀) H) (hn : Near (𝓝 p₀) p)
    {d : Hy ℝ} (he : ‖G - H‖ ≲ d^2) :
    ∃ C : ℝ, Ev (speed H p - speed G p ≤ C * d^2) := by
  have cd : ContDiffAt ℝ 1 (Function.uncurry speed) (G₀, p₀) :=
    contDiffAt_fst.minSpeed contDiffAt_const contDiffAt_snd (hG.speedData hp)
  obtain ⟨L, _, ht, lip⟩ := cd.exists_lipschitzOnWith
  obtain ⟨D, -, hd⟩ := he
  refine ⟨L * D, ?_⟩
  filter_upwards [(h'.prodMk hn).ev ht, (h.prodMk hn).ev ht, hd] with _ h' h hd
  have l := lip.dist_le_mul _ h' _ h
  rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
    dist_comm H G, dist_eq_norm] at l
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (sq_nonneg _)] at hd
  rw [mul_assoc]
  exact (le_abs_self _).trans (l.trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg))

lemma jet_shift {k : Hy ℕ} {g : Hy Met} {t : Hy ℝ} {x : Hy (V 4)}
    (h : JetAt .base k 1 g (x + tx t 0)) :
    JetAt .base k 1 (shift t g) x :=
  ⟨h.cd.mono fun hc => hc.comp (f := fun z => z + tx t 0) _ (contDiffAt_id.add contDiffAt_const),
    by simpa only [show ∀ t (g : Met), shift t g = fun z => g (z + tx t 0)
      from fun _ _ => rfl, jnorm_comp_add_right] using h.bound⟩

lemma shift_field [InstantAPI] (ha : 2 ≤ a)
    {g : Met} {s : Slot a} {t : ℝ} (h : Good (shift t g) 0 s) (r : Rates) :
    Frame.field (shift t g) r 0 s = Frame.field g r t s := by
  have inv : shift (-t) (shift t g) = g := by
    funext z
    simp [shift, add_assoc, ← tx_add]
  simpa [inv] using (Frame.field_shift ha (t := t) (P := -t) (g := shift t g) (s := s)
    (by simpa using h) r).symm

end Sharp
open Sharp

lemma coord_zero_of_low {c : View} {x : V 4}
    (hw : c.r.Weights) (hd : c.ρ x ≤ 0) (hv : c.v x = 0) :
    c.coord x = 0 := by
  have he : sp (c.coord x) = 0 := by
    by_contra h
    exact (hw.rho_pos h).not_ge hd
  exact funext (Fin.cases hv (fun i => congrFun he i))

/-- The conormal is nonnegative on the future cone, strictly temporal
except possibly exactly at the red ray. -/
def Faces (c : View) (x : V 4) (G : Mat 4 4) (p : V 4) : Prop :=
  (Cone.ofSlice G).mono p ∧
  (c.coord x ≠ 0 → (Cone.ofSlice G).temporal p)

variable {R : Ref a} {c : Hy View} {g : Hy Met} {x : Hy (V 4)}
  {x₀ : V 4} {b τ : Hy ℝ} {b₀ τ₀ : ℝ}

variable [InstantAPI] [Frame.ZoomAPI] [ReadingAPI]

/-- Sharp estimate when going to the red ray (`hz`). Combines:
* persistence of radial transversality,
* jet bounds at aux on the halo → spare smooth convergence
  at the limit ray via Ascoli (`paper`),
* the instantaneous scaled test (`Setup.positive`),
* and change of chart and metric for the Hamiltonian test
  (`normal_speed`, `speed_error`). -/
lemma Sight.sharp (w : Sight R c x₀ x) (hz : R.view.coord x₀ = 0)
    (hg : Honed R c g x) (hm : Sizes M a)
    (hb : Near (𝓝 b₀) b) (ht : Near (𝓝 τ₀) τ)
    (hv : Ev (c.v x = c.ρ x * (b - c.ρ x ^ M.δ))) :
    Ev (Faces c x (g x) (M.normal c b τ x)) := by
  have hw := weights w.ok
  have ew := w.rates.ev hw.eventually
  have ha : 2 ≤ a := le_trans (by decide) w.ok.aligned.valid.large
  have hm₀ := inside_of_gap w.ok (gap_red w.ok hz).le
  have hx₀ := mem_ch.mpr hm₀.le

  -- At the red limit extract genuine slots and the honing auxiliary.
  have ny := hz ▸ w.coord.val
  have tiny : ‖c.coord x‖ ≺ 1 := near_zero_iff.mp (by simpa using ny.norm)
  obtain ⟨s, aux, cs, he, hf, err, halo⟩ := hg.aligned tiny
  have ok : Ev (∀ t, (s t).OK) := ev_forall.mpr (slot_ok_ev w.ok cs)
  have nd : Near (𝓝 0) (c.ρ x) := by
    have nd₀ : R.view.ρ x₀ = 0 := by
      rw [View.ρ, hz, sp_zero]
      simp
    exact nd₀ ▸ w.ρ.val
  have reg := (regular w.ok hx₀).sliced
  have lim := w.approx hx₀ hg.toApprox
  have sliced' := lim.tendsto.eventually_sliced reg hg.symm
  have lim' : Near (𝓝 (R.g x₀)) (aux x) :=
    nearMore lim (by
      simpa only [norm_sub_rev] using err.trans_strict
        (near_zero_iff.mp (by simpa only [sq, mul_zero] using nd.mul nd)))
  have sliced'' := lim'.tendsto.eventually_sliced reg (halo _ (tiny_self _)).2

  -- Shift this instant to zero.
  let f : Hy Met := shift (x 0) aux
  let z : Hy (V 4) := tx 0 (sp x)
  have z_near : Near (𝓝 ((R.s (x₀ 0)).pt 0)) z := by
    have e := X_coord₀ (x₀ := x₀) w.ok
    rw [hz] at e
    rw [Slot.pt, e]
    exact w.space.map_nhds (continuousAt_const.tx continuousAt_id)
  have add_z : Ev (z + tx (x 0) 0 = x) := .of_forall (by
    intro; unfold z; rw [← tx_add, zero_add, add_zero, tx_sp])

  have nz : Near (𝓝 (R.g x₀)) (f z) :=
    lim'.congr (add_z.mono fun e => congrArg aux e.symm)
  have all (y : Hy (V 4)) (hy : Near (𝓝 ((R.s (x₀ 0)).pt 0)) y) :
      JetAt .base (a+3) 1 f y ∧ Ev (f y).IsSymm := by
    have h : Near (𝓝 ((R.s (x₀ 0)).pt 0)) (x - tx (x 0) 0) :=
      z_near.congr (add_z.mono fun e => eq_sub_of_add_eq e)
    obtain ⟨j, m⟩ := halo (y + tx (x 0) 0) (by
      simpa only [sub_sub_eq_add_sub] using nearBoth hy h)
    exact ⟨jet_shift j, m⟩
  have sl := w.tick.slot cs
  obtain ⟨pp, good⟩ := paper z_near reg nz all (slot_ok w.ok _) sl
  have setup : Setup R.r (R.s (x₀ 0)) c.r f (s (x 0)) (deriv s (x 0)) := by
    refine ⟨w.ok.aligned.valid, slot_ok w.ok _, w.rates, sl, pp, ?_⟩
    filter_upwards [good, hf] with _ hg hf
    exact hf.trans (shift_field ha hg _).symm

  -- Test in both charts; replacing metric value costs quadratic.
  have hp : sp (M.normal R.view b₀ τ₀ x₀) ≠ 0 := by
    intro e
    have h := radial_red w.ok hz M b₀ τ₀
    rw [e, zero_dotProduct] at h
    exact (lt_irrefl _ h)
  obtain ⟨C, hC⟩ := speed_error reg hp lim lim' (w.normal hm.δ_pos hb ht) err
  have test : Ev (speed (aux x) (M.normal c b τ x) =
      height c.r f (s (x 0)) (deriv s (x 0)) (c.coord x) M.δ b τ (c.ρ x)) := by
    filter_upwards [w.coord.diff, ew, ok, cs.diff, he, sliced''] with _ hc hw ok hs he hg
    exact normal_speed hc hw ok (hs _).hasDerivAt he hg M b τ
  have split : Ev (0 < c.ρ x) ∨ Ev (c.ρ x ≤ 0) :=
    ev_or.mp (.of_forall (lt_or_ge _ _))
  rcases split with pos | low
  · have lower := setup.positive hb ht hm nd pos (.of_forall rfl) hv C
    filter_upwards [test, hC, sliced', lower] with _ e hi hs lo
    rw [← e] at lo
    have gt : 0 < speed (g x) (M.normal c b τ x) := by rarith [lo, hi]
    exact ⟨hs.mono_iff_minSpeed.mpr gt.le, fun _ => hs.temporal_iff_minSpeed.mpr gt⟩
  · filter_upwards [test, hC, sliced', low, hv, ew, good, setup.field]
      with _ e hi hs low hv hw hg hf
    have z : c.ρ x = 0 := le_antisymm low (hw.rho_nonneg _)
    have cy := coord_zero_of_low hw low (by rw [hv, z, zero_mul])
    rw [e, z, cy, height_zero ha hw hg hf] at hi
    have nn : 0 ≤ speed (g x) (M.normal c b τ x) := by rarith [hi]
    exact ⟨hs.mono_iff_minSpeed.mpr nn, fun h => (h cy).elim⟩

lemma faces (build : M.Built R) (hc : Close R c)
    (hx : Ev (x ∈ R.chamber)) (hp : Ev (‖c.coord x‖ ≤ M.rad))
    (hg : Honed R c g x)
    (hb : Ev (b ∈ Icc (M.lo - 2) (M.hi + 2)))
    (ht : Ev (|τ| ≤ M.maxShear))
    (hv : Ev (c.v x = c.ρ x * (b - c.ρ x ^ M.δ))) :
    Ev (Faces c x (g x) (M.normal c b τ x)) := by
  obtain ⟨b₀, hb₀, hb⟩ := isCompact_Icc.exists_near hb
  obtain ⟨τ₀, ht₀, ht⟩ := isCompact_Icc.exists_near (ht.mono fun h => abs_le.mp h)
  obtain ⟨x₀, he⟩ := echo build.ok hx
  have w := he.sight hx hc
  have sz := (boxed build).toSizes
  by_cases z : R.view.coord x₀ = 0
  · exact w.sharp z hg sz hb ht hv
  have hp₀ := w.coord.val.norm.le (.const _) hp
  have hv₀ := (w.v.val.congr hv).unique (w.bar sz.δ_pos hb)
  have tem := (he.cone (he.mem hx) hg.toApprox).tendsto.eventually_temporal
    (w.normal sz.δ_pos hb ht).tendsto (build.temporal hp₀ z hb₀ (abs_le.mpr ht₀) hv₀)
  exact tem.mono fun _ h => ⟨h.mono, fun _ => h⟩

omit [InstantAPI] [Frame.ZoomAPI] [ReadingAPI] in
lemma Echo.red_jet (he : Echo R x₀ x) (hz : R.view.coord x₀ = 0) :
    JetAt .base (a+3) 1 R.g x := by
  have e : (R.s (x₀ 0)).pt (x₀ 0) = x₀ := by
    have h := X_coord₀ (x₀ := x₀) he.ok
    rw [hz] at h
    rw [Slot.pt, h, tx_sp]
  have high := e ▸ he.ok.high (x₀ 0)
  obtain ⟨k, hk⟩ := he.near
  have en (P : ℝ) (y : V 4) : y + tx (-P) 0 = y - tx P 0 := by
    rw [sub_eq_add_neg]
    congr 1
    funext i
    exact Fin.cases rfl (fun j => by simp) i
  have hk' : Near (𝓝 x₀) (x + tx (-(k * R.P)) 0) :=
    hk.congr (.of_forall (en _ _).symm)
  apply (jet_shift (JetAt.of_near high hk')).congr
  exact .of_forall (.of_forall (fun y => by
    rw [Bichar.shift, en, (zper he.ok.aligned.periodic_g k).sub_eq]))

omit [InstantAPI] [Frame.ZoomAPI] [ReadingAPI] in
lemma honed_slots {r : Hy Rates} {s : Hy (ℝ → Slot a)}
    (hg : Approx R g x) (hs : CloseSlots R r s)
    (ha : Ev (deriv s (x 0) = Frame.field g r (x 0) (s (x 0))))
    (high : ‖(View.slot r s).coord x‖ ≺ 1 →
      ∀ y : Hy (V 4), ‖y - x‖ ≺ 1 → JetAt .base (a+3) 1 g y ∧ Ev (g y).IsSymm) :
    Honed R (View.slot r s) g x :=
  ⟨hg, fun h => ⟨s, g, hs, .of_forall .rfl, ha, by
    simp only [sub_self, norm_zero]
    exact Bound.zero, high h⟩⟩

omit [InstantAPI] [Frame.ZoomAPI] in
lemma honed_self (hr : R.OK) (hx : Ev (x ∈ R.chamber)) :
    Honed R R.view R.g x := by
  refine honed_slots (approx_self hr hx) (close_slots hr)
    (.of_forall (hr.aligned.hasDerivAt _).deriv) ?_
  intro hz y hy
  obtain ⟨x₀, he⟩ := echo hr hx
  have hez : R.view.coord x₀ = 0 :=
    norm_eq_zero.mp (he.base.coord.val.norm.unique (near_zero_iff.mpr hz))
  have ye := he.more hy
  exact ⟨ye.red_jet hez, (ye.inside (inside_of_gap hr (gap_red hr hez).le)).mono
    fun hy => (regular hr hy).sliced.isSymm⟩

end

/-!
## Construction and refinement

First the patch and barriers (high outer slope from the sheet
upper bound; radial strictness from the slot conormal; temporal
strictness as just proved). Then the cap, finally the smaller box.
-/

namespace Build

variable {a : ℕ} {M : Mold} {R : Ref a}

def clears (R : Ref a) (M : Mold) (x : V 4) : Prop :=
  R.view.v x < R.view.ρ x * (M.hi - 2 - R.view.ρ x ^ M.δ)

def patch (R : Ref a) (M : Mold) (x : V 4) : Prop :=
  rad (sp x) < R.R ∧ R.view.ρ x < 1 ∧
  ∀ b ∈ Icc (M.lo - 2) (M.hi + 2), ∀ τ, |τ| ≤ M.maxShear →
    0 < sp (M.normal R.view b τ x) ⬝ᵥ sp x ∧
    (R.view.coord x ≠ 0 → R.view.v x = R.view.ρ x * (b - R.view.ρ x ^ M.δ) →
      (Cone.ofSlice (R.g x)).temporal (M.normal R.view b τ x))

structure Patch (R : Ref a) (M : Mold) : Prop extends Sizes M a where
  ok : R.OK
  pos : 0 < M.rad
  good {x} : ‖R.view.coord x‖ ≤ M.rad → patch R M x
  clears_gap {x} : ‖R.view.coord x‖ ≤ M.rad → R.view.coord x ≠ 0 →
    R.h.gap x ≤ 0 → clears R M x

lemma from_built (b : M.Built R) : Patch R M :=
  ⟨(boxed b).toSizes, b.ok, b.rad_pos, fun hx =>
    ⟨(b.patch_small hx).1, (b.patch_small hx).2, fun _ hu _ ht =>
      ⟨b.radial hx hu ht, fun hn => b.temporal hx hn hu ht⟩⟩,
    fun hx hn hg => ((M.mem_D ..).mp (b.covers _ hg hn)).2 hx⟩

lemma dil_le {r : Rates} (hr : r.Weights) (y : V 3) {T : ℝ}
    (h : r.rho (sp y) ≤ Real.exp (T * r.κ)) :
    ‖sp (r.dil (-T) * y)‖ ≤ 1 := by
  change ‖sp (r.dil (-T)) * sp y‖ ≤ 1
  set z := sp (r.dil (-T)) * sp y
  have e : r.rho z ≤ 1 := by
    rw [Sharp.rho_dil hr, neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    simpa using h
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => (hr.abs_le z i).trans ?_)
  exact Real.rpow_le_one (hr.rho_nonneg _) e (hr.α i).1.le

lemma upper (hr : R.OK) :
    ∃ C : ℝ, ∃ η > 0, ∀ x, ‖R.view.coord x‖ ≤ η → R.h.gap x ≤ 0 →
      R.view.v x ≤ C * R.view.ρ x := by
  obtain ⟨C, -, η, hη, h⟩ := hr.upper
  refine ⟨C, η, hη, fun x hx hg => ?_⟩
  refine ge_of_tendsto (tendsto_const_nhds.mul
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (R.view.ρ x))))) ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : R.view.ρ x < d)
  have w : R.view.r.Weights := weights hr
  obtain ⟨T, rfl⟩ := Sharp.clock w ((w.rho_nonneg _).trans_lt hd)
  exact h (x 0) _ T hx (dil_le w _ hd.le)
    (by rw [X_coord₀ hr, tx_sp]; exact hg)

lemma clear_upper (hr : R.OK) (hs : Sizes M a) {C : ℝ} (hc : C + 3 < M.hi)
    {x : V 4} (hv : R.view.v x ≤ C * R.view.ρ x) (hd : R.view.ρ x < 1)
    (hn : R.view.coord x ≠ 0) :
    clears R M x := by
  have w : R.view.r.Weights := weights hr
  have : 0 ≤ R.view.ρ x := w.rho_nonneg _
  have e := Real.rpow_le_one this hd.le hs.δ_pos.le
  unfold clears
  rcases this.eq_or_lt with z | p
  · rw [← z, mul_zero] at hv
    rw [← z, zero_mul]
    exact hv.lt_of_ne (fun h => hn (coord_zero_of_low w z.ge h))
  · rarith [hv, p * hc, p * e]

lemma patch_small [InstantAPI] [Frame.ZoomAPI] [ReadingAPI]
    (hr : R.OK) (hs : Sizes M a) :
    ∃ η > 0, ∀ x, ‖R.view.coord x‖ ≤ η → patch R M x := by
  suffices h : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ x, ‖R.view.coord x‖ ≤ η → patch R M x from
    ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
  apply eventually_iff_near.mpr
  intro η hη
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have he : Ev (‖R.view.coord x‖ ≤ 1) := by
    filter_upwards [hx, hη.ev (gt_mem_nhds zero_lt_one)] with _ hx h using hx.trans h.le
  obtain ⟨x₀, he⟩ := echo_coord hr he
  have w := he.base
  have hz := norm_le_zero_iff.mp (w.coord.val.norm.le hη hx)
  have hm := inside_of_gap hr (gap_red hr hz).le
  have zero : R.view.ρ x₀ = 0 := by simp [View.ρ, hz]
  unfold patch
  simp only [ev_and, ev_forall, ev_imp]
  refine ⟨he.radial.ev_lt (.const _) hm, w.ρ.val.ev_lt (.const _) (by simp [zero]), ?_⟩
  intro b hb τ ht
  obtain ⟨b₀, -, hb⟩ := isCompact_Icc.exists_near hb
  obtain ⟨τ₀, -, ht⟩ := isCompact_Icc.exists_near (ht.mono fun h => abs_le.mp h)
  constructor
  · exact (((w.normal hs.δ_pos hb ht).prodMk he.space).map_nhds
      ((continuous_sp.comp continuous_fst).dotProduct continuous_snd).continuousAt).ev_pos
      (radial_red hr hz M b₀ τ₀)
  · intro hn hv
    have sh := w.sharp hz (honed_self hr (he.inside hm)) hs hb ht hv
    have ne : Ev (R.view.coord x ≠ 0) := ev_imp.mpr hn
    filter_upwards [sh, ne] with _ h hn using h.2 hn

lemma choose_patch [InstantAPI] [Frame.ZoomAPI] [ReadingAPI]
    (hr : R.OK) :
    ∀ᶠ hi in atTop, ∀ lo < -5, ∀ ε > 0, ∃ M, Patch R M ∧
      M.hi = hi ∧ M.lo = lo ∧ M.rad < ε := by
  obtain ⟨C, η, hη, upper⟩ := upper hr
  filter_upwards [eventually_gt_atTop (C+3), eventually_gt_atTop 5] with hi hc hi'
  intro lo hlo ε he
  let M : Mold := ⟨hi, lo, 0.1 * common a, 0, 0, 0⟩
  have hs : Sizes M a := ⟨hi', hlo, rfl⟩
  obtain ⟨r, hr', p⟩ := patch_small hr hs
  obtain ⟨q, hq, h⟩ := exists_between (lt_min hr' (lt_min hη he))
  rw [lt_min_iff, lt_min_iff] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨{M with rad := q}, ⟨⟨hi', hlo, rfl⟩, hr, hq, fun hx => p _ (hx.trans h₁.le), ?_⟩,
    rfl, rfl, h₃⟩
  intro x hx hn hg
  exact clear_upper hr hs hc (upper _ (hx.trans h₂.le) hg) (p _ (hx.trans h₁.le)).2.1 hn

lemma obtain_margin {P : ℝ → Prop} (h : ∀ δ : Hy ℝ, Near (𝓝 0) δ → Ev (P δ)) :
    ∃ δ > 0, P δ :=
  ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    ((eventually_iff_near.mpr h).filter_mono nhdsWithin_le_nhds)).exists

lemma Patch.thicken [ReadingAPI] (p : Patch R M) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x, ‖R.view.coord x‖ ≤ M.rad → ε ≤ ‖R.view.coord x‖ →
      R.h.gap x ≤ δ → clears R M x := by
  apply obtain_margin
  intro δ hd
  refine ev_forall.mpr (fun x => ev_imp.mpr fun hx => ev_imp.mpr fun hl => ev_imp.mpr fun hg => ?_)
  obtain ⟨x₀, n⟩ := echo_coord p.ok hx
  have ny := n.base.coord.val.norm
  exact n.base.v.val.ev_lt (n.base.bar p.δ_pos (.const _)) <|
    p.clears_gap (ny.le (.const _) hx) (norm_pos_iff.mp (he.trans_le ((Near.const _).le ny hl)))
      (n.gap_le hd le_rfl hg)

/-! ## Cap construction using the smooth non-characteristic barriers -/

lemma radius_bounds (hr : R.OK) :
    ∃ m > 0, ∀ x : V 4, R.h.r (x 0) (angle (sp x)) ∈ Ioo (3*m) (R.R - m) := by
  refine obtain_margin fun m hm => ev_forall.mpr fun x => ?_
  obtain ⟨t, ht⟩ := tick hr (x 0)
  obtain ⟨u, hu⟩ := exists_near_of_norm_le (C := 1) (x := angle (sp x)) (.of_forall (by
    intro; exact (norm_le_rad _).trans_eq (rad_angle _)))
  have hu' := (hu.map_nhds continuous_rad.continuousAt).unique
    ((Near.const 1).congr (.of_forall (rad_angle _).symm))
  have nr := ht.radius hu hu'
  have r := hr.setting.inside t u
  exact ev_and.mpr ⟨((Near.const _).mul hm).ev_lt nr (by simpa using r.1),
    nr.ev_lt ((Near.const _).sub hm) (by simpa using r.2)⟩

lemma chamber_of_gap (hr : R.OK) :
    ∃ m > 0, ∀ x, R.h.gap x ≤ m → rad (sp x) < R.R := by
  obtain ⟨m, p, h⟩ := radius_bounds hr
  refine ⟨m, p, fun x hx => ?_⟩
  rw [gap_eq] at hx
  rarith [hx, (h x).2]

def post (R : Ref a) (f : V 4 → ℝ) (x : V 4) : Prop :=
  0 < sp (grad f x) ⬝ᵥ sp x ∧ (Cone.ofSlice (R.g x)).temporal (grad f x)

structure Raw (R : Ref a) (η : ℝ) (f : V 4 → ℝ) : Prop where
  ok : R.OK
  cd : ContDiff ℝ ∞ f
  per : Function.Periodic f (tx R.P 0)
  strict {x} : R.h.gap x ≤ 0 → f x < 0
  post_zero {x} : f x = 0 → post R f x
  strip : ∃ t > 0, ∀ x, f x ≤ t → rad (sp x) < R.R ∧ R.h.gap x < η

def trim (m t : ℝ) : ℝ :=
  -m + Real.smoothTransition (2 + t / m) * (t + m)

lemma trim_hi {m t : ℝ} (pm : 0 < m) (h : -m ≤ t) : trim m t = t := by
  have h' : -1 ≤ t / m := (le_div_iff₀ pm).mpr (by simpa)
  rw [trim, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  rarith

lemma trim_lo {m t : ℝ} (pm : 0 < m) (h : t ≤ -(2*m)) : trim m t = -m := by
  have h' : t / m ≤ -2 := (div_le_iff₀ pm).mpr (by simpa)
  rw [trim, Real.smoothTransition.zero_iff_nonpos.mpr (by linarith), zero_mul, add_zero]

lemma trim_neg {m t : ℝ} (pm : 0 < m) (h : t < 0) : trim m t < 0 := by
  by_cases hi : -m ≤ t
  · rwa [trim_hi pm hi]
  exact add_neg_of_neg_of_nonpos (by simpa)
    (mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) (by linarith))

lemma beads [Sheet.BridgeAPI] (hr : R.OK) : R.h.Beads R.g R.P (-1) := by
  refine Sheet.Front.beads ⟨hr.setting.valid, hr.setting.facing⟩
    hr.setting.periodic (.inr rfl) ?_
  obtain ⟨ξ, h⟩ := hr.gentle
  intro ε he
  obtain ⟨T, hT⟩ := h.m_hi ε he
  refine ⟨max 0 T, fun s x t hx ht => ?_⟩
  have high : 1 ≤ Sheet.weight (-1) (0.9*ξ) s x t :=
    Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (by norm_num) h.pos.le)
      ((le_max_left ..).trans ht))
  specialize hT s x t hx ((le_max_right ..).trans ht)
  by_contra! hc
  exact hT.not_gt (hc.trans_le (le_mul_of_one_le_left (he.trans hc).le high))

lemma raw [Sheet.BridgeAPI] (hr : R.OK) {η : ℝ} (he : 0 < η) :
    ∃ f, Raw R η f := by
  obtain ⟨m, pm, b⟩ := radius_bounds hr
  obtain ⟨t, pt, h⟩ := exists_between (half_pos (lt_min pm he))
  obtain ⟨H, -, per, reg, out, tem⟩ := (beads hr).smooth t pt
  have near (x : V 4) : R.h.gap x - H.gap x ∈ Ioo 0 t := by
    rw [gap_eq, RadGraph.gap, RadGraph.base]
    have d := out (x 0) _ (rad_angle (sp x))
    constructor <;> rarith [d.1, d.2]
  refine ⟨trim m ∘ H.gap, hr, ?_, ?_, ?_, ?_, t, pt, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : sp x = 0
    · refine contDiffAt_const (c := -m) |>.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
        (gt_mem_nhds (by simpa [hx] using pm))] with y hy
      change rad (sp y) < m at hy
      apply trim_lo pm
      have gap := (near y).1
      rw [gap_eq] at gap
      rarith [hy, gap, (b y).1]
    · have tr : ContDiff ℝ ∞ (trim m) :=
        contDiff_const.add ((Real.smoothTransition.contDiff.comp
          (contDiff_const.add (contDiff_id.div_const m))).mul
          (contDiff_id.add contDiff_const))
      exact tr.contDiffAt.comp _ (reg.cd_gap trivial hx)
  · intro x
    simp only [Function.comp_apply, RadGraph.gap, RadGraph.base, sp_add, sp_tx, add_zero,
      Pi.add_apply, tx_zero]
    have ep := per (x 0, angle (sp x))
    rw [Prod.mk_add_mk, add_zero] at ep
    rw [ep]
  · intro x hx
    exact trim_neg pm (by rarith [hx, (near x).1])
  · intro x hx
    have nn : 0 ≤ H.gap x := le_of_not_gt fun h => (trim_neg pm h).ne hx
    have p : -m < H.gap x := (neg_neg_of_pos pm).trans_le nn
    rw [Function.comp_apply, trim_hi pm p.le] at hx
    have nz := reg.sp_ne trivial hx
    have cd := reg.cd_gap trivial nz
    have ge : grad (trim m ∘ H.gap) x = grad H.gap x := by
      have ev : trim m ∘ H.gap =ᶠ[𝓝 x] H.gap :=
        (cd.continuousAt.eventually (lt_mem_nhds p)).mono fun _ h => trim_hi pm h.le
      funext i
      rw [grad, grad, pd, pd, ev.fderiv_eq]
    rw [post, ge]
    refine ⟨?_, (tem x hx).2⟩
    have d := RadGraph.fderiv_gap_ray nz (cd.differentiableAt (by simp))
    rw [← grad_dot, dot_tx_zero] at d
    have e := congrArg (fun z => rad (sp x) • z) d
    rw [← dotProduct_smul, rad_smul_angle, smul_eq_mul, mul_one] at e
    rwa [e, rad_pos_iff]
  · intro x hx
    have hi : H.gap x ≤ t := by
      by_contra! hc
      rw [Function.comp_apply, trim_hi pm ((neg_nonpos.mpr pm.le).trans (pt.trans hc).le)] at hx
      exact hx.not_gt hc
    have d : R.h.gap x < min m η := by linarith only [h, (near x).2, hi]
    refine ⟨?_, (lt_min_iff.mp d).2⟩
    rw [gap_eq] at d
    rarith [(lt_min_iff.mp d).1, (b x).2]

structure Cap (R : Ref a) (η : ℝ) (f : V 4 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ f
  per : Function.Periodic f (tx R.P 0)
  margin : ∃ ε > 0, ∀ x, R.h.gap x ≤ ε → f x < -2
  good {x} : |f x| ≤ 2 → post R f x
  strip {x} : f x ≤ 2 → rad (sp x) < R.R ∧ R.h.gap x < η

variable {η : ℝ} {f : V 4 → ℝ}

lemma Raw.margin (w : Raw R η f) :
    ∃ ε > 0, ∀ x, R.h.gap x ≤ ε → f x < -ε := by
  obtain ⟨m, pm, b⟩ := chamber_of_gap w.ok
  refine obtain_margin fun ε he => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have hm : Ev (x ∈ R.chamber) := by
    filter_upwards [hx, he.ev (gt_mem_nhds pm)] with _ hx h
    exact mem_ch.mpr (b _ (hx.trans h.le)).le
  obtain ⟨x₀, n⟩ := echo w.ok hm
  exact (n.lim w.per w.cd.continuous.continuousAt).ev_lt he.neg (by
    simpa using w.strict (n.gap_le he le_rfl hx))

lemma Raw.good (w : Raw R η f) :
    ∃ ε > 0, ∀ x, |f x| ≤ ε → post R f x := by
  obtain ⟨t, pt, b⟩ := w.strip
  refine obtain_margin fun ε he => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have hm : Ev (x ∈ R.chamber) := by
    filter_upwards [hx, he.ev (gt_mem_nhds pt)] with _ hx h
    exact mem_ch.mpr (b _ ((abs_le.mp hx).2.trans h.le)).1.le
  obtain ⟨x₀, n⟩ := echo w.ok hm
  have hf := n.first w.per (w.cd.of_le (by simp))
  have hz := w.post_zero (abs_nonpos_iff.mp (hf.val.norm.le he hx))
  exact ev_and.mpr ⟨((hf.near_grad.prodMk n.space).map_nhds
    ((continuous_sp.comp continuous_fst).dotProduct continuous_snd).continuousAt).ev_pos hz.1,
    (n.cone (n.mem hm) (approx_self w.ok hm)).tendsto.eventually_temporal
      hf.near_grad.tendsto hz.2⟩

lemma cap [Sheet.BridgeAPI] (hr : R.OK) (he : 0 < η) : ∃ f, Cap R η f := by
  obtain ⟨f, w⟩ := raw hr he
  obtain ⟨t, pt, h₁⟩ := w.strip
  obtain ⟨m, pm, h₂⟩ := w.margin
  obtain ⟨n, pn, h₃⟩ := w.good
  obtain ⟨r, p, h⟩ := exists_between (half_pos (lt_min pt (lt_min pm pn)))
  have lt : r * 2 < min t (min m n) := by linarith only [h]
  rw [lt_min_iff, lt_min_iff] at lt
  refine ⟨fun x => r⁻¹ • f x, (contDiff_const (c := r⁻¹)).smul w.cd,
    fun x => congrArg (r⁻¹ • ·) (w.per x), ⟨m, pm, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [smul_eq_mul, inv_mul_lt_iff₀ p]
    rarith [h₂ x hx, lt.2.1]
  · intro x hx
    rw [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr p), inv_mul_le_iff₀ p] at hx
    obtain ⟨a, b⟩ := h₃ x (hx.trans lt.2.2.le)
    have e : grad (fun x => r⁻¹ • f x) x = r⁻¹ • grad f x := by
      rw [grad_smul (differentiableAt_const _) (w.cd.differentiable (by simp) _)]
      ext; simp [grad, pd]
    rw [post, e, sp_smul, smul_dotProduct]
    exact ⟨mul_pos (inv_pos.mpr p) a, b.smul (inv_pos.mpr p)⟩
  · intro x hx
    rw [smul_eq_mul, inv_mul_le_iff₀ p] at hx
    exact h₁ _ (hx.trans lt.1.le)

lemma Cap.pre (c : Cap R η f) {x} (hx : R.h.gap x ≤ 0) : f x < -2 := by
  obtain ⟨m, p, h⟩ := c.margin
  exact h _ (hx.trans p.le)

lemma Cap.box [ReadingAPI] (c : Cap R η f) (hr : R.OK)
    (hs : Sizes M a) (hp : 0 < M.rad) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x, R.view.coord x ∈ ({M with R := r} : Mold).box R.view →
      ‖R.view.coord x‖ < M.rad ∧ f x < -2 := by
  refine eventually_iff_near.mpr fun r pr => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have small : Ev (‖R.view.coord x‖ ≤ 0.25) := by
    filter_upwards [pr.ev (hs.boxed hr), hx] with _ b hx
      using (show Boxed _ a R.view.r from b).box_small hx
  obtain ⟨x₀, n⟩ := echo_coord hr small
  have nr : Near (𝓝 0) r := pr.tendsto.mono_right nhdsWithin_le_nhds
  have hd := n.base.ρ.val.le nr (hx.mono fun h => h.2)
  have hv := n.base.v.val.norm.le (nr.mul (.const M.Z)) (hx.mono fun h => h.1)
  rw [zero_mul] at hv
  have hz := coord_zero_of_low (weights hr) hd (norm_le_zero_iff.mp hv)
  exact ev_and.mpr ⟨n.base.coord.val.norm.ev_lt (.const _) (by simpa [hz]),
    (n.lim c.per c.cd.continuous.continuousAt).ev_lt (.const _) (c.pre (gap_red hr hz).le)⟩

/-! ## Assembly -/

lemma Patch.fill [ReadingAPI] [Sheet.BridgeAPI] (p : Patch R M)
    {ε t : ℝ} (he : 0 < ε) (ht : 0 < t) :
    ∃ r f, let N := {M with f, R := r}
      r < t ∧ N.Built R ∧ N.Tight R ε ∧ (∀ x, f x ≤ 2 → R.h.gap x < t) := by
  obtain ⟨δ, pδ, h⟩ := p.thicken (lt_min he p.pos)
  obtain ⟨f, c⟩ := cap p.ok (lt_min (lt_min he ht) pδ)
  obtain ⟨r, b, box, hlt⟩ := ((p.toSizes.boxed p.ok).and ((c.box p.ok p.toSizes p.pos).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)))).exists
  have near {x} (hx : f x ≤ 2) :=
    lt_min_iff.mp (lt_min_iff.mp (c.strip hx).2).1
  have clear {x} (hx : f x ≤ 2) (hp : ‖R.view.coord x‖ ≤ M.rad)
      (hc : min ε M.rad ≤ ‖R.view.coord x‖) :=
    h _ hp hc (lt_min_iff.mp (c.strip hx).2).2.le
  let N := {M with f, R := r}
  refine ⟨r, f, hlt, ?_, ⟨fun hx => (near hx).1, fun hx hc hp =>
    clear hx hp (le_trans (min_le_left ..) hc)⟩, fun x hx => (near hx).2⟩
  change N.Built R
  exact {
    ok := p.ok
    lo := p.lo
    hi := p.hi
    δ := p.δ
    rad_pos := p.pos
    core_valid := b.core (d := R.view) (by norm_num)
    smooth := c.cd
    periodic := c.per
    inside := fun _ hx => (c.strip hx).1
    margin := c.margin
    cap_radial := fun _ hx => (c.good hx).1
    cap_temporal := fun _ hx => (c.good hx).2
    covers := fun _ hg hn => (N.mem_D ..).mpr ⟨c.pre hg, fun hp => p.clears_gap hp hn hg⟩
    edge := fun _ e hx => clear hx e.le ((min_le_right ..).trans e.ge)
    radial := fun hx _ hb _ ht => ((p.good hx).2.2 _ hb _ ht).1
    patch_small := fun hx => ⟨(p.good hx).1, (p.good hx).2.1⟩
    temporal := fun hx hn _ hb _ ht => ((p.good hx).2.2 _ hb _ ht).2 hn
    box_fits := box
  }

theorem provider [ReadingAPI] [Sheet.BridgeAPI] [InstantAPI] [Frame.ZoomAPI] :
    Mold.ConstructionAPI where
  exists_built hr := by
    filter_upwards [choose_patch hr] with _ h
    intro lo hlo ε he
    obtain ⟨M, p, hi, lo', rad⟩ := h lo hlo ε he
    obtain ⟨r, f, lt, b, tight, -⟩ := p.fill he he
    exact ⟨_, b, hi, lo', rad, lt, tight⟩
  exists_refinement b ε he := by
    obtain ⟨m, pm, margin⟩ := b.margin
    obtain ⟨r, f, lt, b', tight, thin⟩ := (from_built b).fill he
      (lt_min pm (lt_min b.core_valid.R.1 he))
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (lt_min_iff.mp lt).2
    exact ⟨_, b', ⟨rfl, rfl, rfl, rfl, h₁, fun hx => margin _ (lt_min_iff.mp (thin _ hx)).1.le⟩,
      h₂, tight⟩
  shrink := shrink

end Build
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Wedge.Molding.Build.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Molding
