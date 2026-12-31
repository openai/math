module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Light

/-!
# Small boxes

Proving availability of safe boxes by collapsing to a spacelike cut. We build both the canonical front from base labels and the aperture of other fronts from nearby incidence directions, and verify that the front conditions are robust.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Box

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Topology Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Extensions

open Eikonal

private def launch (g : Met) (A : V 3 → ℝ) : V 4 → ℝ :=
  A ∘ localFoot g 0 A

/-- Properties of this germ at an observation point. -/
private structure Lit (g : Met) (A : V 3 → ℝ) (p : V 4) : Prop where
  cd : ContDiffAt ℝ 2 (launch g A) p
  op : ∀ᶠ y in 𝓝 p, Optical g (launch g A) y
  out : grad depth p ⬝ᵥ direction g (launch g A) p < 0
  base : p 0 = 0 → (launch g A ∘ tx 0) =ᶠ[𝓝 (sp p)] A

lemma nearby {ι E : Type} [NormedAddCommGroup E] {l : Filter ι}
    {f g : ι → E} {x : E} {δ : ι → ℝ}
    (t : Tendsto f l (𝓝 x)) (small : Tendsto δ l (𝓝 0))
    (h : ∀ᶠ i in l, dist (g i) (f i) ≤ δ i) : Tendsto g l (𝓝 x) := by
  have d : Tendsto (fun i => g i - f i) l (𝓝 0) :=
    squeeze_zero_norm' (h.mono fun _ a => by rwa [← dist_eq_norm]) small
  have t' := d.add t
  rw [zero_add] at t'
  exact t'.congr' (.of_forall fun _ => sub_add_cancel _ _)

section
variable {G : Met} {A : V 3 → ℝ} {z : V 3}

private lemma sp_grad {φ : V 4 → ℝ} {t : ℝ}
    (d : DifferentiableAt ℝ φ (tx t z)) (tr : φ ∘ tx t =ᶠ[𝓝 z] A) :
    sp (grad φ (tx t z)) = grad A z := by
  rw [← grad_congr tr]
  exact funext fun i => (pd_tx_right d i).symm

private lemma exit_sign {φ : V 4 → ℝ} {p : V 4} {c : ℝ} (s : Solution G φ p)
    (time : (Lor.ofSlice G).time p (tx 1 0)) (cpos : 0 < c)
    (grad_eq : sp (grad φ p) = c • grad rho (sp p)) :
    grad depth p ⬝ᵥ direction G φ p < 0 := by
  have pos := (slice s).good.mono_dot_pos ((wave s).mono (slice s)) (wave s).ne time
  rw [tx_single_zero, dotProduct_single_one] at pos
  let a := grad φ p 0
  have k : grad φ p = Pi.single 0 a + c • grad depth p := by
    rw [← tx_single_zero, grad_depth, ← tx_smul, ← tx_add,
      mul_zero, add_zero, zero_add, ← grad_eq]
    exact (tx_sp _).symm
  have zero := dir_dot s
  rw [k, add_dotProduct, smul_dotProduct, smul_eq_mul,
    single_dotProduct, dir_time s, mul_one] at zero
  by_contra! h
  exact (add_pos_of_pos_of_nonneg pos (mul_nonneg cpos.le h)).ne' zero

private lemma trace_launch {p : V 4}
    (ev : ∀ᶠ y in 𝓝 p, Foot G 0 A (localFoot G 0 A) y) (zero : p 0 = 0) :
    launch G A ∘ tx 0 =ᶠ[𝓝 (sp p)] A := by
  have t : Tendsto (tx 0) (𝓝 (sp p)) (𝓝 p) := by
    simpa only [← zero, tx_sp, id_eq] using
      ((continuous_const (y := p 0)).tx continuous_id).tendsto (sp p)
  filter_upwards [t.eventually ev] with x f
  rw [launch, Function.comp_apply, Function.comp_apply, f.trace (tx_zero ..), sp_tx]

private lemma lights [Eikonal.API] {l : Filter ℕ} {p : ℕ → V 4}
    {g : ℕ → Met} {a : ℕ → V 3 → ℝ}
    (z0 : rho z = 0)
    (v : ∃ c : ℝ, 0 < c ∧ grad A z = c • grad rho z)
    (hs : ∀ᶠ y in 𝓝 (tx 0 z), Sliced (G y))
    (time : (Lor.ofSlice G).time (tx 0 z) (tx 1 0))
    (tp : Tendsto p l (𝓝 (tx 0 z)))
    (ta : TendsCAt 3 l a A z) (tg : TendsCAt 3 l g G (tx 0 z))
    (hsi : ∀ᶠ w in l ×ˢ 𝓝 (tx 0 z), Sliced (g w.1 w.2)) :
    Tendsto (fun i => sp (grad (launch (g i) (a i)) (p i))) l (𝓝 (grad A z)) ∧
      ∀ᶠ i in l, Lit (g i) (a i) (p i) := by
  obtain ⟨c, pos, e⟩ := v
  have n : grad A z ≠ 0 := by
    rw [e]
    exact smul_ne_zero pos.ne' (grad_rho_ne (z0.trans_lt (pow_pos radius_pos _)))
  have f := Eikonal.API.localFoot_tends (k := 2) (by decide) (by decide) n ta tg hs hsi
  have u : TendsCAt 2 l (fun i => launch (g i) (a i)) (launch G A) (tx 0 z) :=
    f.tends_u
  obtain ⟨-, -, near⟩ := Eikonal.API.localFoot_germ (k := 2) (by decide) (by decide)
    ta.contDiffAt n tg.contDiffAt hs
  have s : Solution G (launch G A) (tx 0 z) :=
    ⟨⟨tg.contDiffAt.of_le (by decide), hs⟩, u.contDiffAt, near.mono fun _ h => h.optical⟩
  have tr := trace_launch near (tx_zero ..)
  rw [sp_tx] at tr
  have k := sp_grad (s.cd.differentiableAt (by decide)) tr
  have tk := (tends_grad u (k := 0) (by decide)).tendsto_apply tp
  constructor
  · rw [← k]
    exact continuous_sp.continuousAt.tendsto.comp tk
  have out := exit_sign s time pos (by rw [sp_tx, k, e])
  have tv : Tendsto (fun i => direction (g i) (launch (g i) (a i)) (p i)) l
      (𝓝 (direction G (launch G A) (tx 0 z))) := by
    have t := ((tg.tendsto_apply tp).matrix_inv (slice s).det_ne).matrix_mulVec tk
    exact (((continuous_apply 0).continuousAt.tendsto.comp t).inv₀
      (wave s).neg.ne).smul t
  obtain ⟨m, hm, W, hW, h⟩ := mem_prod_iff.mp f.eventually_foot
  filter_upwards [(tendsto_id.prodMk tp).eventually
    (u.eventually_contDiffAt le_rfl (by decide)),
    ((continuous_grad_depth.continuousAt.tendsto.comp tp).dotProduct tv).eventually
      (gt_mem_nhds out), hm, tp.eventually (eventually_mem_nhds_iff.mpr hW)]
    with i cd neg hi hw
  have ev : ∀ᶠ y in 𝓝 (p i), Foot (g i) 0 (a i) (localFoot (g i) 0 (a i)) y :=
    (eventually_mem_set.mpr hw).mono fun y hy => h (a := (i, y)) ⟨hi, hy⟩
  exact ⟨cd, ev.mono fun _ q => q.optical, neg, trace_launch ev⟩

end

variable {B : ℕ → Box} {R e : ℝ} {G : Met} {A : V 3 → ℝ} {u : Ultrafilter ℕ}
  {g : ℕ → Met}

structure Trial (B : ℕ → Box) (R e : ℝ) (G : Met) (A : V 3 → ℝ)
    (u : Ultrafilter ℕ) (g : ℕ → Met) : Prop extends Collapse B R e G A where
  finer : ↑u ≤ (atTop : Filter ℕ)
  fit : ∀ᶠ i in u, (B i).Fits 3 (g i)

namespace Trial

variable (h : Trial B R e G A u g)
include h

lemma settings : ∀ᶠ i in u, (B i).Layout ∧ (B i).R = R ∧ (B i).ell = e :=
  h.layouts.filter_mono h.finer

lemma center {z : V 3} (hz : rho z = 0) : tx 0 z ∈ band R := by
  rw [band, mem_ofPred, tx_zero, depth_tx, hz, abs_zero]
  exact ⟨h.R_pos, h.R_pos⟩

lemma tests : ∀ᶠ i in u, ∀ p ∈ band (B i).R, Angles (B i).ell (g i) p := by
  refine ev_all fun p => Ultrafilter.eventually_imp.mpr fun hp => ?_
  have hb : ∀ᶠ i in u, p i ∈ closedBand R := by
    filter_upwards [hp, h.settings] with i pi s
    rw [← s.2.1]; exact band_sub pi
  obtain ⟨x, hx, tp⟩ := compact_lim (compact_closedBand R) hb
  refine (h.angles x hx).eventually tp
    (tendsto_const_nhds.congr' (h.settings.mono fun _ s => s.2.2.symm))
    ?_ ((h.fit.and hp).mono fun _ s => s.1.symm _ s.2)
  have t := ((h.metric x hx).filter_mono h.finer).tendsto_apply tp
  refine nearby t (h.eps.mono_left h.finer) ?_
  filter_upwards [hp, h.fit] with i pi f
  rw [dist_eq_norm]
  exact (norm_le_jnorm 3 (g i - (B i).g₀) (p i)).trans (f.close _ pi)

lemma limit_K {p : ℕ → V 4} (hp : ∀ᶠ i in u, p i ∈ (B i).K) :
    ∃ z, rho z = 0 ∧ Tendsto p u (𝓝 (tx 0 z)) := by
  have hb : ∀ᶠ i in u, p i ∈ closedBand R := by
    filter_upwards [hp, h.settings] with i pi s
    rw [← s.2.1]; exact band_sub (s.1.K_band pi)
  obtain ⟨x, _, tp⟩ := compact_lim (compact_closedBand R) hb
  have t := h.short.mono_left h.finer
  have z : Tendsto (fun i => (B i).Z) u (𝓝 0) := by
    have ell : Tendsto (fun i => (B i).ell) u (𝓝 e) :=
      tendsto_const_nhds.congr' (h.settings.mono fun _ s => s.2.2.symm)
    have tz := t.div ell h.ell_pos.ne'
    rw [zero_div] at tz
    exact tz
  have zx : depth x = 0 :=
    tendsto_nhds_unique (continuous_depth.continuousAt.tendsto.comp tp)
      (squeeze_zero' (hp.mono fun _ s => s.2.1) ((hp.and h.settings).mono
        fun _ s => s.2.1.K_depth s.1) z)
  have t0 : x 0 = 0 :=
    tendsto_nhds_unique ((continuous_apply _).continuousAt.tendsto.comp tp)
      (squeeze_zero' (hp.mono fun _ s => s.1) ((hp.and h.settings).mono
        fun _ s => s.2.1.K_time s.1) t)
  exact ⟨sp x, zx, by rwa [← t0, tx_sp]⟩

lemma germ {p : V 4} (hp : p ∈ band R) :
    TendsCAt 3 u g G p ∧
    (∀ᶠ y in 𝓝 p, Sliced (G y)) ∧
    (∀ᶠ z in u.toFilter ×ˢ 𝓝 p, Sliced (g z.1 z.2)) := by
  have v := open_band.eventually_mem hp
  have vb : ∀ᶠ z in u.toFilter ×ˢ 𝓝 p, z.2 ∈ band (B z.1).R := by
    filter_upwards [tendsto_fst.eventually h.settings, tendsto_snd.eventually v] with z s hz
    rwa [s.2.1]
  refine ⟨?_, v.mono fun _ hx => (h.angles _ (band_sub hx)).sliced,
    ((tendsto_fst.eventually h.tests).and vb).mono fun _ a => (a.1 _ a.2).sliced⟩
  have t := (h.metric _ (band_sub hp)).filter_mono h.finer
  have d : TendsCAt 3 u (fun i => g i - (B i).g₀) 0 p := by
    refine TendsCAt.of_tendsto_jnorm (k := 3) ?_
      (squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..) ?_
        ((h.eps.mono_left h.finer).comp tendsto_fst))
    · filter_upwards [tendsto_fst.eventually h.fit, vb, tendsto_fst.eventually h.settings]
        with z f hz s
      exact (f.cd _ hz).sub (s.1.agrees.three.cd _ hz)
    · filter_upwards [tendsto_fst.eventually h.fit, vb] with z f hz
      exact f.close _ hz
  exact (d.add t).congr (.of_forall fun _ => sub_add_cancel ..)
    (.of_forall fun _ => zero_add _)

lemma regular_all : ∀ᶠ i in u, ∀ p ∈ (B i).K, Regular (g i) p := by
  filter_upwards [h.fit, h.tests, h.settings] with i f t s p hp
  have b := s.1.K_band hp
  exact ⟨(f.cd p b).of_le (by decide),
    (open_band.eventually_mem b).mono fun _ hy => (t _ hy).sliced⟩

section
variable [Eikonal.API]

lemma lit_center {p : ℕ → V 4} {z : V 3} (z0 : rho z = 0)
    (tp : Tendsto p u (𝓝 (tx 0 z))) :
    Tendsto (fun i => sp (grad ((B i).w (g i)) (p i))) u (𝓝 (grad A z)) ∧
      ∀ᶠ i in u, Lit (g i) (B i).A (p i) := by
  have b := h.center z0
  obtain ⟨tg, hs, hsi⟩ := h.germ b
  exact lights z0 (h.vertical _ z0) hs (h.angles _ (band_sub b)).time tp
    ((h.graph _ z0).filter_mono h.finer) tg hsi

lemma front : ∀ᶠ i in u,
    (B i).Front (g i) ((B i).w (g i)) ∧
    ∀ x, tx 0 x ∈ (B i).K → (B i).w (g i) (tx 0 x) = (B i).A x := by
  have lit : ∀ᶠ i in u, ∀ p ∈ (B i).K, Lit (g i) (B i).A p := by
    refine ev_all fun p => Ultrafilter.eventually_imp.mpr fun hp => ?_
    obtain ⟨z, z0, tp⟩ := h.limit_K hp
    exact (h.lit_center z0 tp).2
  filter_upwards [lit, h.regular_all] with i l r
  refine ⟨⟨fun p hp => ⟨r p hp, (l p hp).cd, (l p hp).op⟩,
    fun p hp => (l p hp).out⟩, fun x hx => ?_⟩
  have tr := (l _ hx).base (tx_zero ..)
  rw [sp_tx] at tr
  exact tr.eq_of_nhds

end

end Trial

/-! ### Launching on a translated slice -/

def dt (t : ℝ) : V 4 := tx t 0
def later (g : Met) (t : ℝ) : Met := fun p => g (p + dt t)
def issue (g : Met) (t : ℝ) (a : V 3 → ℝ) : V 4 → ℝ :=
  fun p => launch (later g t) a (p + -dt t)

section
variable {g₁ : Met} {t : ℝ} {a : V 3 → ℝ} {p : V 4}

lemma later_cancel :
    later g₁ t (p + -dt t) = g₁ p := by
  rw [later, add_assoc, neg_add_cancel, add_zero]

lemma shift_sp : sp (p + -dt t) = sp p := by
  rw [sp_add, sp_neg, dt, sp_tx, neg_zero, add_zero]

lemma Lit.sol (l : Lit (later g₁ t) a (p + -dt t)) (r : Regular g₁ p) :
    Solution g₁ (issue g₁ t a) p := by
  have c : ContDiffAt ℝ 2 (fun y => y + -dt t) p :=
    contDiffAt_id.add contDiffAt_const
  refine ⟨r, l.cd.comp p c, ?_⟩
  filter_upwards [c.continuousAt.eventually l.op] with y hy
  rw [Optical, later_cancel] at hy
  unfold issue
  rwa [Optical, grad_translate]

lemma Lit.angle (l : Lit (later g₁ t) a (p + -dt t)) :
    grad depth p ⬝ᵥ direction g₁ (issue g₁ t a) p < 0 := by
  have n := l.out
  rw [grad_depth, shift_sp, direction, later_cancel] at n
  unfold issue
  rwa [grad_depth, direction, grad_translate]

lemma Lit.target (l : Lit (later g₁ (p 0)) a (p + -dt (p 0))) :
    issue g₁ (p 0) a ∘ tx (p 0) =ᶠ[𝓝 (sp p)] a := by
  have e : (p + -dt (p 0)) 0 = 0 := by
    rw [Pi.add_apply, Pi.neg_apply, dt, tx_zero, add_neg_cancel]
  have tr := l.base e
  rw [shift_sp] at tr
  filter_upwards [tr] with x hx
  have m : tx (p 0) x + -dt (p 0) = tx 0 x := by
    rw [dt, ← tx_neg, ← tx_add, add_neg_cancel, neg_zero, add_zero]
  rw [Function.comp_apply, issue, m]; exact hx

end

lemma Trial.lit_later [Eikonal.API] (h : Trial B R e G A u g)
    {t : ℕ → ℝ} (td : Tendsto (dt ∘ t) u (𝓝 0))
    {a : ℕ → V 3 → ℝ} {c : ℝ} (pos : 0 < c)
    (ta : ∀ z, TendsCAt 3 u a (fun x => c • rho x) z) :
    ∀ᶠ i in u, ∀ p ∈ (B i).K, Lit (later (g i) (t i)) (a i) (p + -dt (t i)) := by
  refine ev_all fun p => Ultrafilter.eventually_imp.mpr fun hp => ?_
  obtain ⟨z, z0, tp⟩ := h.limit_K hp
  have tq := tp.add td.neg
  rw [neg_zero, add_zero] at tq
  have b := h.center z0
  obtain ⟨tg, hs, hsi⟩ := h.germ b
  have sh : TendsCAt 3 u (fun i x => x + dt (t i)) id (tx 0 z) :=
    (contDiffAt_id.tendsCAt.add (tendsCAt_const td)).congr (.of_forall fun _ => rfl)
      (.of_forall fun _ => add_zero _)
  exact (lights z0 ⟨c, pos, grad_const_smul ..⟩ hs
    (h.angles _ (band_sub b)).time tq (ta z) (sh.andThen tg)
    ((tendsto_fst.prodMk sh.tendsto).eventually hsi)).2

/-! ### Slice labels -/

def profile (c : ℝ) (k : V 3) (x : V 3) : ℝ :=
  c • rho x + k ⬝ᵥ x

lemma cd_profile {n : ℕ∞ω} (c : ℝ) :
    ContDiff ℝ n (fun z : V 3 × V 3 => profile c z.1 z.2) :=
  ((contDiff_rho.comp contDiff_snd).const_smul c).add
    (contDiff_fst.dotProduct contDiff_snd)

lemma profile_grad (c : ℝ) (k x : V 3) :
    grad (profile c k) x = c • grad rho x + k := by
  have d : DifferentiableAt ℝ id x := differentiableAt_id
  change grad (fun y => c • rho y + k ⬝ᵥ id y) x = _
  have dc : DifferentiableAt ℝ (fun y => c • rho y) x := (diff_rho _).const_smul c
  rw [grad_add dc
    ((differentiableAt_const k).dotProduct d), grad_const_smul]
  congr 1
  funext i
  rw [grad, pd_dotProduct (differentiableAt_const k) d, pd_const, pd_id,
    zero_dotProduct, zero_add, dotProduct_single_one]

def label (c : ℝ) (k x : V 3) : V 3 → ℝ :=
  fun y => profile c k y + -profile c k x

lemma cd_label {n : ℕ∞ω} {c : ℝ} {k x : V 3} :
    ContDiff ℝ n (label c k x) :=
  ((cd_profile c).comp (contDiff_const.prodMk contDiff_id)).add contDiff_const

lemma label_grad (c : ℝ) (k x : V 3) :
    grad (label c k x) x = c • grad rho x + k := by
  rw [← profile_grad]
  exact funext fun _ => pd_add_const _

lemma tends_label (c : ℝ) {k x : ℕ → V 3} {z : V 3}
    (tk : Tendsto k u (𝓝 0)) (tx : Tendsto x u (𝓝 z)) (z0 : rho z = 0) (y : V 3) :
    TendsCAt 3 u (fun i => label c (k i) (x i)) (fun w => c • rho w) y := by
  have p : TendsCAt 3 u (fun i => profile c (k i)) (profile c 0) y :=
    ((tendsCAt_const tk).prodMk contDiffAt_id.tendsCAt).andThen
      (cd_profile c).contDiffAt.tendsCAt
  have v := ((cd_profile (n := 0) c).continuous.continuousAt.tendsto.comp
    (tk.prodMk_nhds tx)).neg
  refine (p.add (tendsCAt_const v)).congr (.of_forall fun _ => rfl) (.of_forall fun w => ?_)
  simp only [profile, zero_dotProduct, z0, smul_zero, add_zero, neg_zero]

def CanSend (B : Box) (g : Met) (p ξ : V 4) : Prop :=
  ∃ φ, B.Front g φ ∧ φ p = 0 ∧ grad φ p = ξ ∧
    ∀ᶠ x in 𝓝 (sp p), ContDiffAt ℝ ∞ (φ ∘ tx (p 0)) x

lemma canSend_lit {B : Box} {g : Met} {p ξ : V 4} {a : V 3 → ℝ}
    (l : ∀ q ∈ B.K, Lit (later g (p 0)) a (q + -dt (p 0)))
    (r : ∀ q ∈ B.K, Regular g q)
    (cd : ContDiff ℝ ∞ a) (zero : a (sp p) = 0) (k : grad a (sp p) = sp ξ)
    (hp : p ∈ B.K) (w : Wav (g p) ξ) :
    CanSend B g p ξ := by
  let φ := issue g (p 0) a
  have f : B.Front g φ :=
    ⟨fun q hq => (l q hq).sol (r q hq), fun q hq => (l q hq).angle⟩
  have t : φ ∘ tx (p 0) =ᶠ[𝓝 (sp p)] a := (l p hp).target
  refine ⟨φ, f, ?_, ?_, ?_⟩
  · have e := t.eq_of_nhds.trans zero
    rwa [Function.comp_apply, tx_sp] at e
  · have s := f.sol _ hp
    have e := sp_grad (by rw [tx_sp]; exact s.cd.differentiableAt (by decide)) t
    rw [tx_sp, k] at e
    exact ((wave s).eq (slice s)).trans ((congrArg _ e).trans (w.eq (slice s)).symm)
  · exact t.eventuallyEq_nhds.mono fun _ h => cd.contDiffAt.congr_of_eventuallyEq h

lemma Trial.aperture [Eikonal.API] (h : Trial B R e G A u g) :
    ∀ᶠ i in u, ∀ p ∈ (B i).K, ∀ ξ, Wav (g i p) ξ →
      dist ξ (grad ((B i).w (g i)) p) < (B i).T → CanSend (B i) (g i) p ξ := by
  refine ev_all fun p => Ultrafilter.eventually_imp.mpr fun hp =>
    ev_all fun ξ => Ultrafilter.eventually_imp.mpr fun w =>
      Ultrafilter.eventually_imp.mpr fun sm => ?_
  obtain ⟨z, z0, tp⟩ := h.limit_K hp
  obtain ⟨c, pos, eq⟩ := h.vertical _ z0
  have tk : Tendsto (fun i => sp (ξ i)) u (𝓝 (c • grad rho z)) := by
    rw [← eq]
    exact nearby (h.lit_center z0 tp).1 (h.short.mono_left h.finer)
      (sm.mono fun _ d => (dist_sp_le ..).trans d.le)
  have tx : Tendsto (fun i => sp (p i)) u (𝓝 z) := by
    have t := continuous_sp.continuousAt.tendsto.comp tp
    rwa [sp_tx] at t
  let k i := sp (ξ i) - c • grad rho (sp (p i))
  have tg : ContinuousAt (grad rho) z :=
    ((contDiff_rho (k := 1)).contDiffAt.grad (k := 0) le_rfl).continuousAt
  have t0 : Tendsto k u (𝓝 0) := by
    have t := tk.sub ((tg.tendsto.comp tx).const_smul c)
    rwa [sub_self] at t
  have td : Tendsto (dt ∘ fun i => p i 0) u (𝓝 0) := by
    have c' : Continuous dt := continuous_id.tx continuous_const
    have t := c'.continuousAt.tendsto.comp
      (((continuous_apply 0).continuousAt).tendsto.comp tp)
    have zero : dt 0 = 0 := by rw [dt, tx_single_zero, Pi.single_zero]
    rwa [tx_zero, zero] at t
  filter_upwards [h.lit_later td pos (tends_label c t0 tx z0), h.regular_all, hp, w]
    with i l r pi wi
  refine canSend_lit l r cd_label (add_neg_cancel _) ?_ pi wi
  rw [label_grad]
  exact add_sub_cancel _ _

lemma Collapse.safe [Eikonal.API] (h : Collapse B R e G A) :
    ∀ᶠ i in atTop, (B i).Safe := by
  have all : ∀ᶠ i in atTop, ∀ g, (B i).Fits 3 g →
      (∀ p ∈ band (B i).R, Angles (B i).ell g p) ∧
      ((B i).Front g ((B i).w g) ∧
        ∀ x, tx 0 x ∈ (B i).K → (B i).w g (tx 0 x) = (B i).A x) ∧
      ∀ p ∈ (B i).K, ∀ ξ, Wav (g p) ξ →
        dist ξ (grad ((B i).w g) p) < (B i).T → CanSend (B i) g p ξ := by
    refine ev_all_ultra fun u hu g => Ultrafilter.eventually_imp.mpr fun fit => ?_
    have t : Trial B R e G A u g := ⟨h, hu, fit⟩
    exact t.tests.and (t.front.and t.aperture)
  filter_upwards [h.layouts, all] with i s H
  refine ⟨s.1, fun f => (H _ f).1, fun f => (H _ f).2.1.1,
    fun f => (H _ f).2.1.2, fun f p hp => ?_⟩
  filter_upwards [Metric.ball_mem_nhds _ s.1.T_pos] with ξ d w
  exact (H _ f).2.2 p hp ξ w d

public theorem optics [Eikonal.API] [Lor.PathTheory] [Geometry.TubeAPI] : Optics where
  safe := Collapse.safe
  link s h := by
    obtain ⟨_, a, c⟩ := s.realize h
    exact ⟨c.left_mem, c.right_mem, a.past s c⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Record.Box.optics

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Box
