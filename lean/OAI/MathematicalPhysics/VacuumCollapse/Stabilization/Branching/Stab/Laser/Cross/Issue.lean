module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.After
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Profile.Through
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Cross.Passport
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Cross

/-!
# Traveling tests from the laser expansion

Profiles must agree with the fields up to negligible errors. We justify
passing this through the **linearization coefficients** (with polynomial
control of high jets), using a low jet and a compactified Hessian variable.
Then we extract profile data and the regular crossing test from regular-site
estimates. For red passage we prove a spill argument to manage different
types of smallness and different required neighborhoods: the same
coefficient comparison can be used, while the unzooming estimates built out
of the stripe data are needed *only on the halo of the tip*. We then verify
all profile requirements and special margins and give the passage tests
for the laser path.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

section
namespace Cert
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Cross

open _root_.Filter Topology SmoothBranching.Ultra SmoothBranching.WJ
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next SmoothBranching.Stab.Laser.Cross.Profile

open scoped SmoothBranching.FastInstances.Normed
local notation "∞" => (WithTop.some (⊤ : ℕ∞))

local notation "G" => Ten ℝ
local notation "E" => Reduced.Param

section
variable {ω : Scale}

local notation "Env" => E × Jet2 G

theorem lc_cd {z : Env} (h : Reduced.Good z.2.1.1) :
    ContDiffAt ℝ ∞ Reduced.form.lin z :=
  (Reduced.form_smoothAt h).lin

/-- Smooth version of the linearized coefficients with a scalar weight on the Hessian. -/
def compactify (v : ℝ × Env) : LC SymIx ℂ :=
  complexL (Reduced.form.lin v.2 - (1-v.1) • Reduced.form.lin (v.2.1, v.2.2.1, 0))

theorem compactify_cd {v : ℝ × Env} (h : Reduced.Good v.2.2.1.1) :
    ContDiffAt ℝ ∞ compactify v := by
  refine complexL.contDiff.contDiffAt.fun_comp _ (((lc_cd h).fun_comp _ contDiffAt_snd).sub
    ((contDiffAt_const.sub contDiffAt_fst).smul ?_))
  exact (lc_cd (z := (v.2.1, v.2.2.1, 0)) h).fun_comp (f := fun v => (v.2.1, v.2.2.1, 0)) v
    (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.fst.prodMk contDiffAt_const))

theorem compactify_eq (t : ℝ) (p : E) (j : Jet1 G) (H : Hess G) :
    compactify (t, p, j, t • H) = t • complexL (Reduced.form.lin (p, j, H)) := by
  have box (A : Mat 4 4) : boxJet A (t • H) = t • boxJet A H := by
    simp [boxJet, Finset.smul_sum, smul_comm t]
  have zero (A : Mat 4 4) : boxJet A (0 : Hess G) = 0 := by simp [boxJet]
  unfold compactify
  rw [← map_smul]
  congr 1
  unfold Form.lin
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [sub_smul]
  · simp [sub_smul]
  · ext
    simp [Form.linC, box, zero]
    ring

variable {k : ℕ} {x : Hy Sp} {b : Budget} {r : Hy ℝ} {f : Hy TenField}

theorem jetJ₁ (h : JetAt b (k + 1) r f x) : JetAt b k r (j1 f) x :=
  (h.of_le (.of_forall (Nat.le_succ k))).prodMk (.pi fun _ => h.pd _)

theorem jetJ₂ (h : JetAt b (k + 2) r f x) : JetAt b k r (j2 f) x :=
  (jetJ₁ (h.of_le (.of_forall (Nat.le_succ (k + 1))))).prodMk
    (.pi fun _ => .pi fun _ => (h.pd _).pd _)

theorem jet_sub₁ {f g : TenField} {x : Sp} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    j1 (f-g) x = j1 f x - j1 g x :=
  Prod.ext rfl (funext fun _ => pd_sub hf hg)

theorem jet_sub₂ {f g : TenField} {x : Sp} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    j2 (f-g) x = j2 f x - j2 g x := by
  refine Prod.ext (jet_sub₁ (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide))) ?_
  funext i j
  have h : pd j (f-g) =ᶠ[𝓝 x] pd j f - pd j g := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with y h k
    exact pd_sub (h.differentiableAt (by decide)) (k.differentiableAt (by decide))
  exact (h.pd_eq).trans (pd_sub ((hf.pd (m := 1) _ (by decide)).differentiableAt (by decide))
    ((hg.pd (m := 1) _ (by decide)).differentiableAt (by decide)))

/-- A polynomial-size field having an ordinary limit for the low jet. -/
structure Read (ω : Scale) (k : ℕ) (f : Hy TenField) (x : Hy Sp) (j : Jet1 G) : Prop where
  jet : JetAt ω.poly k 1 f x
  lim : Near (𝓝 j) (j1 f x)

variable {j : Jet1 G} {u : Hy TenField} {p : Hy (Sp → E)} {p₀ : E}

theorem TinyJet_iff {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {w : Hy (A → B)} {o : Hy A} :
    TinyJet ω k w o ↔ ∃ r : Hy ℝ, r ≺[ω.poly] 1 ∧ JetAt ω.poly k r w o :=
  ⟨fun h => ⟨_, h.tiny, h.cd, .refl _⟩,
   fun ⟨_, h, g⟩ => ⟨g.cd, by ugrow [g.bound, h]⟩⟩

theorem descend {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {w : Hy (A → B)} {o : Hy A}
    {k'} (h : TinyJet ω k w o) (le : k' ≤ k) : TinyJet ω k' w o :=
  let ⟨_, hr, g⟩ := TinyJet_iff.mp h
  TinyJet_iff.mpr ⟨_, hr, g.of_le (.of_forall le)⟩

def coeffR (p : Sp → E) (f : TenField) (x : Sp) := Reduced.form.lin (p x, j2 f x)
def coeffC (p : Sp → E) (f : TenField) (x : Sp) := complexL (coeffR p f x)

def feed (t : ℝ) (p : Sp → E) (f : TenField) (x : Sp) : ℝ × Env :=
  (t, p x, j1 f x, t • hess f x)

theorem eq_feed {t : ℝ} (ht : t ≠ 0) (p : Sp → E) (f : TenField) (x : Sp) :
    coeffC p f x = t⁻¹ • compactify (feed t p f x) := by
  rw [feed, compactify_eq, inv_smul_smul₀ ht]
  rfl

theorem feed_limit (hp : Near (𝓝 p₀) (p x)) (hf : Read ω (k + 2) f x j) :
    ∃ t : Hy ℝ, Ev (t ≠ 0) ∧ t ≲[ω.poly] 1 ∧ t⁻¹ ≲[ω.poly] 1 ∧
      Near (𝓝 (0, p₀, j, 0)) (feed t p f x) := by
  let H : Hy ℝ := 1 + ‖hess f x‖
  have hessJet : ‖hess f x‖ ≲[ω.poly] 1 := (jetJ₂ hf.jet).snd.val
  have h : H ≲[ω.poly] 1 := by unfold H; ugrow [hessJet]
  have low : 1 ≲ H := .of_le (.of_forall zero_le_one)
    (.of_forall (le_add_of_nonneg_right (norm_nonneg _)))
  have growth : ‖hess f x‖ ≲ H :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (le_add_of_nonneg_left zero_le_one))
  have gt : 1 ≺ ω.K := by ugrow [ω.huge.one_strict]
  refine ⟨(H * ω.K)⁻¹, ?_, by ugrow [low, gt], by ugrow [ω.K_poly, h], ?_⟩
  · unfold H
    filter_upwards [ω.K_pos] with i hi
    positivity
  refine (near_zero_iff.mpr (by ugrow [low, gt])).prodMk_nhds
    (hp.prodMk_nhds (hf.lim.prodMk_nhds ?_))
  refine near_iff.mpr ?_
  simp only [sub_zero, norm_smul]
  ugrow [low, growth, gt]

theorem Read.coeff (hf : Read ω (k + 2) f x j) (hp : Near (𝓝 p₀) (p x))
    (jp : JetAt ω.poly k 1 p x) (good : Reduced.Good j.1)
    (err : TinyJet ω (k + 2) (u-f) x) :
    JetAt ω.poly k 1 (coeffC p u) x ∧
    TinyJet ω k (coeffC p u - coeffC p f) x ∧
    Near (𝓝 (Reduced.psym j.1)) (coeffC p u x).a := by
  obtain ⟨t, ne, ht, i, L⟩ := feed_limit hp hf
  obtain ⟨r, small, err⟩ := TinyJet_iff.mp err
  have feed_jet (v : Hy TenField) (h : JetAt ω.poly (k + 2) 1 v x) :
      JetAt ω.poly k 1 (feed t p v) x :=
    (JetAt.const (by simpa using ht.abs)).prodMk (jp.prodMk ((jetJ₂ h).fst.prodMk
      (((jetJ₂ h).snd.const_smul ht).mono (by simp only [one_mul]; exact .refl _))))
  have ju : JetAt ω.poly (k + 2) 1 u x := by
    simpa only [Pi.sub_apply, sub_add_cancel] using (err.mono (by ugrow [small])).add hf.jet
  have change : JetAt ω.poly k r (feed t p u - feed t p f) x := by
    refine ((JetAt.zero (F := ℝ)).prodMk ((JetAt.zero (F := E)).prodMk ((jetJ₂ err).fst.prodMk
      (((jetJ₂ err).snd.const_smul ht).mono (by simp only [one_mul]; exact .refl _))))).congr ?_
    filter_upwards [ju.cd, hf.jet.cd] with a au af
    have le : (2:WithTop ℕ∞) ≤ ↑(k + 2) := by exact_mod_cast Nat.le_add_left _ _
    filter_upwards [(au.of_le le).eventually (by decide), (af.of_le le).eventually (by decide)]
      with y ay by'
    rw [jet_sub₂ ay by']
    simp [feed, j2, smul_sub]
  have Lu : Near (𝓝 (0, p₀, j, 0)) (feed t p u x) :=
    moveNear L (by ugrow [change.val, small])
  have cd (n : ℕ) : ContDiffAt ℝ n compactify (0, p₀, j, 0) :=
    (compactify_cd good).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨?_, TinyJet_iff.mpr ⟨_, small, ?_⟩, ?_⟩
  · have d := (feed_jet _ ju).comp_left (.of_near (cd k) Lu) (.const k)
    refine ((d.const_smul i).mono (by simp only [one_mul]; exact .refl _)).congr ?_
    exact ne.mono fun h => Eventually.of_forall (eq_feed h _ _)
  · have d := change.comp_sub_of_near (feed_jet _ ju) (feed_jet _ hf.jet) (cd _) Lu L
    refine ((d.const_smul i).mono (by simp only [one_mul]; exact .refl _)).congr ?_
    filter_upwards [ne] with i h
    exact Eventually.of_forall fun _ => by simp only [Pi.sub_apply, smul_sub, eq_feed h]
  · have c : ContinuousAt Reduced.psym j.1 :=
      (Reduced.psym_cd (n := 1) contDiffAt_id good).continuousAt
    exact Lu.snd.snd.fst.fst.map_nhds c

theorem compose {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F : Hy (A → B)} {J : Hy (B → D)} {s : Hy ℝ} {o : Hy A}
    (h : JetAt b k s F o) (g : JetAt b k r J (F o)) (low : 1 ≲[b] s) :
    JetAt b k (r * s ^ k) (J ∘ F) o := by
  apply JetAt.of_bound (((Budget.Bound.const _).mul_left g.bound).mul ((low.max h.bound).pow k))
  filter_upwards [h.cd, g.cd] with i h g
  exact ⟨g.comp _ h, jnorm_comp g h⟩

variable {R : Profile E SymIx} {d w : Hy ℝ} {h g : Hy (Sp → Sp)} {z : Hy Sp}

theorem wave (busy : Busy R ω x z h d w) (hx : Ev (g x = z))
    (inv : Ev (Function.LeftInverse h g)) (jg : AllJetAt .base d⁻¹ g x)
    (low : 1 ≲ d⁻¹) (bz : ‖z‖ ≲ 1) (weight : w * (d⁻¹) ^ k ≲ 1) :
    JetAt ω.sub k (ω.K⁻¹ * ω.a * ω.K ^ k) (R.eval ω - R.g) x := by
  let F : Hy (Sp → Sp × ℝ) := WJ.angle (R.φ ∘ h) ω.K⁻¹
  have fj : JetAt ω.sub k ω.K F z :=
    (JetAt.id (show ‖z‖ ≲[ω.sub] 1 by ugrow [bz])).mono (by ugrow [ω.K_sub]) |>.prodMk
      ((((busy.phase k).mono_budget (Budget.base_le _)).const_smul
        (B := ω.K) (by ugrow [])).mono (by ugrow []))
  have jet := compose fj (busy.amp (F z).2 k) (by ugrow [ω.K_sub])
  have back := compose ((jg k).mono_budget (Budget.base_le _))
    (jet.congr_point (hx.mono fun h => h.symm)) (by ugrow [low])
  refine ((back.const_smul (.refl (ω.K⁻¹))).mono (by ugrow [weight])).congr ?_
  filter_upwards [inv] with i hi
  exact Eventually.of_forall fun y => by simp [Profile.eval, Function.comp, F, WJ.angle, hi y]

theorem silent (ho : Ev (¬R.active x)) : Ev (R.eval ω =ᶠ[𝓝 x] R.g) :=
  ho.mono fun h => (not_not.mp h).mono fun y hy => by simp [Profile.eval, WJ.angle, hy]

theorem Read.eval_busy (hk : 1 ≤ k) (read : Read ω k R.g x j)
    (busy : Busy R ω x z h d w) (hx : Ev (g x = z))
    (inv : Ev (Function.LeftInverse h g)) (jg : AllJetAt .base d⁻¹ g x)
    (low : 1 ≲ d⁻¹) (bz : ‖z‖ ≲ 1)
    (weight : w * (d⁻¹) ^ k ≲ 1) :
    Read ω k (R.eval ω) x j := by
  have jp : JetAt ω.poly k 1 (R.eval ω) x := by
    have diff := (wave busy hx inv jg low bz weight).mono_budget ω.sub_le
    have pk := ω.K_poly.1.pow k
    simpa only [Pi.sub_apply, sub_add_cancel] using
      (diff.mono (by ugrow [pk, ω.K_poly, ω.a_poly])).add read.jet
  refine ⟨jp, moveNear read.lim ?_⟩
  have one : w * (d⁻¹) ^ 1 ≲ 1 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
    have gr : 1 ≲[.base] d⁻¹ := by ugrow [low]
    have pk := gr.pow s
    simp only [one_pow] at pk
    simp only [pow_add] at weight
    ugrow [weight, pk]
  have bump := jetJ₁ (k := 0) (wave busy hx inv jg low bz one)
  have eq : Ev (j1 (R.eval ω - R.g) x = j1 (R.eval ω) x - j1 R.g x) := by
    have hne : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    filter_upwards [jp.cd, read.jet.cd] with i h k
    exact jet_sub₁ (h.differentiableAt hne) (k.differentiableAt hne)
  have b := bump.val
  simp only [zero_add, pow_one] at b
  ugrow [b, ω.K_pos, ω.a_sub, show Ev (‖_‖ = ‖_‖) from eq.mono fun h => congrArg norm h]

theorem Read.congr (h : Read ω k f x j) (eq : Ev (u =ᶠ[𝓝 x] f)) :
    Read ω k u x j :=
  ⟨h.jet.congr eq, h.lim.congr' (eq.mono fun e => j1_congr e.symm)⟩

section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {v : Hy (Sp → A)} {v₀ : Sp → A}
variable {y : Sp}

theorem pd_tends {m n : WithTop ℕ∞} (i : Fin 4)
    (h : TendsCAt n uf (@v) v₀ y) (mn : m + 1 ≤ n) :
    TendsCAt m uf (fun _ => pd i v) (pd i v₀) y :=
  (h.fderiv_right mn).clm_apply tendsCAt_fixed

theorem j1_tends {m n : WithTop ℕ∞}
    (h : TendsCAt n uf (@v) v₀ y) (mn : m + 1 ≤ n) :
    TendsCAt m uf (fun _ => j1 v) (j1 v₀) y :=
  (h.of_le (le_trans le_self_add mn)).prodMk (.pi fun _ => pd_tends _ h mn)

theorem j2_tends (h : TendsCAt ∞ uf (@v) v₀ y) :
    TendsCAt ∞ uf (fun _ => j2 v) (j2 v₀) y :=
  have le : ∞ + 1 ≤ ∞ := by decide
  (j1_tends h le).prodMk (.pi fun _ => .pi fun _ => pd_tends _ (pd_tends _ h le) le)

theorem augment {g : Hy (Sp → A)} (h : TendsCAt ∞ uf (@v) v₀ y)
    (herr : ∀ x : Hy Sp, Near (𝓝 y) x → ∀ k : ℕ,
      ∃ r : Hy ℝ, r ≺ 1 ∧ JetAt .base k r (g-v) x) :
    TendsCAt ∞ uf (@g) v₀ y := by
  have t : TendsCAt ∞ uf (fun _ => g-v) 0 y := by
    refine .infty fun k => .of_near_jet contDiffAt_const fun x hx => ?_
    obtain ⟨r, hr, j⟩ := herr x hx k
    refine ⟨j.cd, fun a ha => near_iff.mpr ?_⟩
    simp only [iteratedFDeriv_zero, Pi.zero_apply, sub_zero]
    have le : a ≤ k := by exact_mod_cast ha
    ugrow [j.iter (.of_forall le), hr]
  simpa only [Pi.sub_apply, Pi.zero_apply, zero_add, sub_add_cancel] using t.add h

end

variable {y : Sp}

theorem spread_index (P : Hy (ℕ → Sp → Prop))
    (mono : Ev (∀ y, Monotone fun n => P n y))
    (h : ∀ x : Hy Sp, Near (𝓝 y) x → ∃ n : ℕ, Ev (P n x)) :
    ∀ᶠ s in 𝓝 y, ∀ x : Hy Sp, Near (𝓝 s) x → ∃ n : ℕ, Ev (P n x) := by
  obtain ⟨n, S, hs, H⟩ := uniformize_near P mono h
  filter_upwards [eventually_eventually_nhds.mpr hs] with s hs x hx
  exact ⟨n, (H.and (hx.mem hs)).mono fun a => a.1 _ a.2⟩

theorem spread (P : Hy (Sp → Prop))
    (h : ∀ x : Hy Sp, Near (𝓝 y) x → Ev (P x)) :
    ∀ᶠ s in 𝓝 y, ∀ x : Hy Sp, Near (𝓝 s) x → Ev (P x) := by
  simpa using spread_index (y := y) (fun _=>P)
    (.of_forall fun _=>monotone_const) (fun x hx => ⟨0, h x hx⟩)

/-- Reading on the halo gives good readings nearby. -/
theorem spread_read (D : Hy (Sp → Prop)) (hg : Reduced.Good j.1)
    (h : ∀ x : Hy Sp, Near (𝓝 y) x → Ev (D x) → Read ω k f x j) :
    ∀ᶠ s in 𝓝 y, ∀ x : Hy Sp, Near (𝓝 s) x → Ev (D x) →
      ∃ j' : Jet1 G, Reduced.Good j'.1 ∧ Read ω k f x j' := by
  obtain ⟨K, Kc, int, Ksub⟩ := exists_compact_subset
    (Reduced.isOpen_good.preimage continuous_fst) (show j ∈ _ from hg)
  let P : Hy (ℕ → Sp → Prop) := fun d x => D x →
    ContDiffAt ℝ k f x ∧ |jnorm k f x| ≤ ω.K ^ d ∧ j1 f x ∈ K
  have m : Ev (∀ x, Monotone fun n => P n x) := by
    filter_upwards [ω.huge.one_lt] with i hi x n r l a b
    exact ⟨(a b).1, (a b).2.1.trans (pow_le_pow_right₀ hi.le l), (a b).2.2⟩
  have g (x : Hy Sp) (hx : Near (𝓝 y) x) : ∃ n : ℕ, Ev (P n x) := by
    by_cases d : Ev (D x)
    case neg => exact ⟨0, (ev_not.mpr d).mono fun a b => (a b).elim⟩
    have H := h x hx d
    obtain ⟨n, hn, u⟩ := ω.huge.bound_poly_iff.mp H.jet.bound
    obtain ⟨b, e⟩ := std_zero_iff.mp hn
    obtain ⟨d, hd⟩ := exists_nat_gt b
    refine ⟨d, ?_⟩
    filter_upwards [ω.huge.one_lt, u, e, H.jet.cd, H.lim.mem (mem_interior_iff_mem_nhds.mp int)]
      with i hi a e c l _
    simp only [e, abs_one, mul_one] at a
    exact ⟨c, a.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hi.le hd.le), l⟩
  filter_upwards [spread_index P m g] with s hs x hx d
  obtain ⟨n, a⟩ := hs x hx
  have b := (a.and d).mono fun a => a.1 a.2
  obtain ⟨j, hj, nj⟩ := near_of_isCompact Kc (b.mono fun a => a.2.2)
  exact ⟨j, Ksub hj, ⟨b.mono And.left, ω.huge.bound_poly_iff.mpr
    ⟨n, .const _, b.mono fun a => by simpa using a.2.1⟩⟩, nj⟩

end

/-! ## Profiles of exterior type -/

open Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior Passport

variable {θ : Turf}

def param (τ : Take θ) := (τ.scene.env τ.u).uncurry
def field (τ : Take θ) := τ.u.uncurry

theorem real_eq (τ : Take θ) : real τ = coeffR (param τ) (field τ) := by
  ext1 x
  rw [coeffR, field, ←Ground.uncurry_j2]
  rfl

theorem eqn_eq (τ : Take θ) : eqn τ = coeffC (param τ) (field τ) := by
  unfold eqn; rw [real_eq]; rfl

def kino (B : Board θ) (τ : Hy (Take θ)) (r : Hy Rep) : Profile E SymIx :=
  ⟨Reduced.qform, B.key.param, B.key.base, param τ, r.g, r.amp, r.φ⟩

variable {B : Board θ} {τ : Hy (Take θ)} {r : Hy Rep}
variable {y : Sp} {x : Hy Sp} {k : ℕ} {j : Jet1 G}
variable {e : Hy (Sp → LC SymIx ℂ)}

theorem standard [Reduced.ReducedAPI] (tp : ∀ z, TendsCAt ∞ uf (fun _ => param τ) B.key.param z)
    (tg : ∀ᶠ z in 𝓝 y, TendsCAt 2 uf (fun _ => r.g) B.key.base z)
    (good : Reduced.Good (B.key.base y))
    {A} (ha : A =ᶠ[𝓝 y] symbol B) :
    (kino B τ r).Standard A y := by
  refine ⟨?_, ha, .of_forall tp, tg⟩
  unfold kino law
  have openGood := Reduced.isOpen_good.preimage (continuous_snd (X := E))
  simp only
  rw [Reduced.qform_one]
  exact (openGood.eventually_mem good).mono fun _ h =>
    ⟨Reduced.form_smoothAt h, (Reduced.Good.goodA h).1.isSymm⟩

theorem certify [Reduced.ReducedAPI]
    (tp : TendsCAt ∞ uf (fun _ => param τ) B.key.param y)
    (hx : Near (𝓝 y) x)
    (eq : Ev (e =ᶠ[𝓝 x] eqn τ))
    (err : TinyJet B.ω (k + 2) (field τ - r.eval B.ω.K) x)
    (read : Read B.ω (k + 2) (r.eval B.ω.K) x j) (good : Reduced.Good j.1) :
    TinyJet B.ω k (e - (kino B τ r).model B.ω) x ∧
    JetAt B.ω.poly k 1 e x ∧ Near (𝓝 (Reduced.psym j.1)) (e x).a := by
  have eq' : Ev (e =ᶠ[𝓝 x] coeffC (param τ) (field τ)) := by simpa only [eqn_eq] using eq
  obtain ⟨jet, tiny, lim⟩ := read.coeff (tp.near hx)
    ((tend_all tp hx k).mono_budget (Budget.base_le _)) good err
  refine ⟨TinyJet_iff.mpr ?_, jet.congr eq',
    lim.congr' (eq'.mono fun e => congrArg LC.a e.eq_of_nhds.symm)⟩
  obtain ⟨s, hs, g⟩ := TinyJet_iff.mp tiny
  refine ⟨s, hs, g.congr ?_⟩
  filter_upwards [eq'] with i he
  refine he.sub ?_
  unfold model coeff kino
  simp only
  rw [Reduced.qform_one]
  exact .rfl

section strict

variable {ω : Scale} {a : Hy ℝ}

theorem wean {A D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {v : Hy (A → D)} {o : Hy A} {b : Budget}
    (h : JetAt b k a v o) (ha : a ≺[b] 1) :
    ∃ r : Hy ℝ, r ≺ 1 ∧ JetAt .base k r v o :=
  ⟨jnorm k v o, by ugrow [ha, h.bound], h.cd, .refl _⟩

theorem tiny_base {A D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {v : Hy (A → D)} {o : Hy A}
    (h : TinyJet ω k v o) :
    ∃ r : Hy ℝ, r ≺ 1 ∧ JetAt .base k r v o :=
  let ⟨_, m, z⟩ := TinyJet_iff.mp h; wean z m

end strict

/-! ## Regular sites -/

structure Day (B : Board θ) (τ : Hy (Take θ)) (r : Hy Rep) (y : Sp) : Prop where
  core : B.key.Core
  zone : y ∈ B.D
  far : Far.Regular B.key Reduced.qform (param τ) (field τ) r y

namespace Day

variable (t : Day B τ r y)
include t

theorem slow : TendsCAt ∞ uf (fun _ => r.g) B.key.base y :=
  augment (t.core.base_cd t.zone).tendsCAt fun x hx k =>
    wean ((t.far x hx).slow k) (by ugrow [B.key.ω.a_sub])

theorem on (hx : Near (𝓝 y) x) (a : Ev ((kino B τ r).active x)) :
    y ∈ Far.spine B.key ∧ ‖grad r.φ x - B.fleet.k y‖ ≺ 1 ∧
    (kino B τ r).Busy B.ω x x id 1 1 := by
  have atx := t.far x hx
  have z : y ∈ Far.spine B.key := by
    by_contra hn
    exact ev_not.mp a (atx.support hn)
  have cone : y ∈ Far.rays B.key 9 := ⟨z.1, by rw [z.2]; norm_num [Ray.Fleet.size]⟩
  have ph : TendsCAt ∞ uf (fun _ => r.φ) B.key.fleet.phase y :=
    augment (t.core.geometry.smooth.phase z.1 (.inl t.zone)).tendsCAt fun u hu k =>
      wean ((t.far u hu).phase cone k) B.key.ω.a_sub
  have pg := ((j1_tends (m := ∞) ph (by decide)).near hx).snd
  refine ⟨z, near_iff.mp pg, ?_, tend_all ph hx, ?_, ?_, ?_, ?_⟩
  · exact atx.circular.mono fun e => e.mono fun _ a => a.1
  · intro θ; simp only [mul_one]; exact atx.amp θ
  · intro k
    exact (show JetAt B.key.ω.sub k ((B.key.ω.K ^ 2)⁻¹/1)
      (r.defect Reduced.qform B.key.ω.K (param τ)).2 x from
      ⟨(atx.eik cone k).1, by ugrow [(atx.eik cone k).2, B.key.ω.K_poly]⟩)
  · intro θ
    have h := (atx.del θ 1).1
    simp only [Nat.cast_one] at h
    exact h
  · intro θ k
    have h : JetAt B.key.ω.sub (k + 1) (B.key.ω.K⁻¹ * B.key.ω.a * 1 / 1)
        (r.defect Reduced.qform B.key.ω.K (param τ)).1 (x, θ) :=
      ⟨(atx.del θ _).1, by ugrow [(atx.del θ (k + 1)).2, B.key.ω.K_poly, B.key.ω.a_poly]⟩
    have d := h.fderiv.clm_apply_const (c := (0, 1)) (.const _)
    simp only [one_mul] at d
    exact d

theorem error (hx : Near (𝓝 y) x) :
    TinyJet B.ω k (field τ - r.eval B.ω.K) x :=
  ⟨((t.far x hx).eval k).1, ((t.far x hx).eval k).2⟩

theorem stamp [Reduced.ReducedAPI] (tp : TendsCAt ∞ uf (fun _ => param τ) B.key.param y)
    (hx : Near (𝓝 y) x)
    (eq : Ev (e =ᶠ[𝓝 x] eqn τ)) (k : ℕ) :
    TinyJet B.ω k (e - (kino B τ r).model B.ω) x ∧
    JetAt B.ω.poly k 1 e x ∧ Near (𝓝 (symbol B y)) (e x).a := by
  refine certify (j := j1 B.key.base y) tp hx eq (t.error hx) ?_ (t.core.base_good t.zone)
  have read : Read B.ω (k + 2) (kino B τ r).g x (j1 B.key.base y) :=
    ⟨((tend_all t.slow hx) _).mono_budget (Budget.base_le _),
      (j1_tends (m := ∞) t.slow (by decide)).near hx⟩
  by_cases a : Ev ((kino B τ r).active x)
  · exact Read.eval_busy (by omega) read (t.on hx a).2.2 (g := id)
      (.of_forall rfl) (.of_forall fun _ => rfl) (by rw [inv_one]; exact .id (near_bdd hx))
      (by ugrow []) (by ugrow [near_bdd hx]) (by simp; ugrow [])
  exact read.congr (silent (ω := B.ω) (ev_not.mpr a))

theorem clean (hc : y ∉ Far.spine B.key) :
    TendsCAt ∞ uf (fun _ => field τ) B.key.base y := by
  refine augment t.slow fun x hx k => tiny_base (ω := B.ω) ?_
  obtain ⟨s, p, g⟩ := TinyJet_iff.mp (t.error (k := k) hx)
  have eq : Ev (r.eval B.ω.K =ᶠ[𝓝 x] r.g) :=
    silent (ω := B.ω) (R := kino B τ r) (ev_not.mpr fun a => hc (t.on hx a).1)
  exact TinyJet_iff.mpr ⟨s, p, g.congr (eq.mono fun h => EventuallyEq.rfl.sub h.symm)⟩

theorem clean_real (hc : y ∉ Far.spine B.key)
    (tp : TendsCAt ∞ uf (fun _ => param τ) B.key.param y) :
    TendsCAt ∞ uf (fun _ => real τ) (real B.τ) y := by
  simp only [real_eq]
  exact (tp.prodMk (j2_tends (t.clean hc))).post
    (lc_cd (t.core.base_good t.zone))

end Day

theorem relay {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f g : Hy (Sp → A)}
    {f₀ : Sp → A} (h : TendsCAt ∞ uf (@f) f₀ y)
    (eq : ∀ x : Hy Sp, Near (𝓝 y) x → Ev (g =ᶠ[𝓝 x] f)) :
    TendsCAt ∞ uf (@g) f₀ y :=
  h.congr ((eventually_prod_near (fun x => f x = g x)).mpr fun x hx =>
    (eq x hx).mono fun h => h.eq_of_nhds.symm)
    .rfl

theorem regular [ProfileAPI] [Reduced.ReducedAPI]
    (day : ∀ᶠ z in 𝓝 y, Day B τ r z)
    (tp : ∀ z, TendsCAt ∞ uf (fun _ => param τ) B.key.param z)
    (he : Applies τ e y)
    {A} (ha : A =ᶠ[𝓝 y] symbol B)
    {dirty} (h : ∀ᶠ z in 𝓝 y, z ∈ Far.spine B.key → z ∈ dirty) (n : ℕ) :
    RegularCriterion B.ω A dirty B.fleet.k n e y := by
  have t := day.self_of_nhds
  refine ProfileAPI.regular (R := kino B τ r)
    (standard tp (day.mono fun _ d => d.slow.of_le (by decide)) (t.core.base_good t.zone) ha)
    ?_ ?_
  · filter_upwards [day, spread (fun x => e =ᶠ[𝓝 x] eqn τ) he] with z d eq x hx _
    exact (d.stamp (tp z) (near_iff.mpr hx) (eq x (near_iff.mpr hx)) _).1
  · filter_upwards [day, h] with z d h x hx
    have nx := near_iff.mpr hx
    exact ⟨tend_all d.slow nx, fun a =>
      ⟨h (d.on nx a).1, (d.on nx a).2⟩⟩

/-! ## Attestation through the red -/

open Branching.Wedge SmoothBranching.Wedge

section
variable {R : Profile E SymIx} {ω : Scale} {A : Sp → Mat 4 4}
variable {a n : ℕ} {d : Deck a SymIx} {D : Hy (Set Sp)}

theorem red_read (hs : R.Standard A y) (h : R.Red ω d n false D y)
    (hx : Near (𝓝 y) x) (m : Ev (x ∈ D)) :
    Read ω (n + 4) (R.eval ω) x (j1 R.g₀ y) := by
  have lim := (j1_tends (m := 1) hs.tends_g.self_of_nhds (by decide)).near hx
  obtain ⟨_, _, target⟩ := h.target
  obtain ⟨_, _, under⟩ := h.under
  let z : Hy Sp := d.Z x
  have dm : Ev (z ∈ d.S.domain) :=
    (target.self_of_nhds x (near_iff.mp hx) m).mono fun h => h.1
  have ju := ((tend_all under.self_of_nhds hx) (n + 4)).mono_budget ω.poly.base_le
  by_cases lo : Ev (z ∈ d.S.lower)
  · have l := h.low.self_of_nhds x (near_iff.mp hx) lo
    exact Read.congr ⟨ju.congr (l.mono And.left), lim⟩ (silent (l.mono And.right))
  have band : Ev (z ∈ d.S.band) := dm.and (ev_not.mpr lo)
  have tz : TendsCAt ∞ uf (@d.Z) d.Z₀ y := (slot_tends h.tends h.frame₀ y).2
  have nz : Near (𝓝 (tx d.t 0)) z := by
    have e : d.Z₀ y = tx d.t 0 := h.center.symm ▸ Frame.unchart_chart (h.frame₀ _)
    exact e ▸ tz.near hx
  have stripe := h.band z (near_iff.mp nz) band
  let s : Hy ℝ := d.S.ρ (sp z)
  let g : Hy (Sp → Sp) := d.S.unzoom z ∘ d.Z
  let launch : Hy (Sp → Sp) := d.X ∘ d.S.zoom z
  have range : Ev (0 < s ∧ s < 1) :=
    band.mono fun b => ⟨h.sector.ρ_pos b, h.sector.ρ_lt_one_band b⟩
  have lo : Ev (1 ≤ s⁻¹) := range.mono fun a => (one_lt_inv₀ a.1).mpr a.2 |>.le
  have low : 1 ≲[Budget.base] s⁻¹ := .of_le (.of_forall zero_le_one) lo
  have gx : Ev (g x = 0) := .of_forall (d.S.unzoom_self _)
  have xx : Ev (d.X z = x) := h.frame.mono fun a => Frame.chart_unchart (a.2 _)
  have inv : Ev (Function.LeftInverse launch g) := by
    filter_upwards [band, h.frame] with i b f a
    simp only [launch, g, Function.comp, h.sector.zoom_unzoom b]
    exact Frame.chart_unchart (f.2 _)
  have jg : AllJetAt .base s⁻¹ g x := by
    have jt := tend_all tz hx
    have norm : ‖d.S.r.scaleL s⁻¹‖ ≲[Budget.base] s⁻¹ :=
      .of_le (.of_forall (norm_nonneg _)) ((range.and lo).mono fun r =>
        (h.sector.weights.norm_scaleL (inv_pos.mpr r.1.1)).trans (max_le le_rfl r.2))
    have data := (jt.sub (.const (near_bdd nz))).clm_comp norm
    simp only [mul_one] at data
    exact data
  have weight : s ^ (n + 5) * s⁻¹ ^ (n + 4) ≲[Budget.base] 1 := by
    refine .of_abs_le ?_
    filter_upwards [range] with i a
    rw [show n + 5=n + 4 + 1 by rfl, pow_succ', mul_assoc, ←mul_pow,
      mul_inv_cancel₀ a.1.ne', one_pow, mul_one, abs_of_pos a.1, abs_one]
    exact a.2.le
  have diff := (compose (jg (n + 4)) ((stripe.1 _).congr_point (gx.mono Eq.symm)) low).mono weight
  have read : Read ω (n + 4) R.g x (j1 R.g₀ y) := by
    refine ⟨((diff.mono_budget ω.poly.base_le).add ju).congr ?_, lim⟩
    exact inv.mono fun a => Eventually.of_forall fun y => by
      change R.g y = (R.g-d.G) (launch (g y)) + d.G y
      rw [a y, Pi.sub_apply, sub_add_cancel]
  by_cases act : Ev (R.active x)
  case neg => exact read.congr (silent (ev_not.mpr act))
  have stamp := (stripe.2 ((act.and xx).mono fun e => e.2.symm ▸ e.1)).2.2
  have busy : Busy R ω x 0 launch s (s ^ (n + 5)) := {
    stamp with
    periodic := (stamp.periodic.and xx).mono fun e => e.2 ▸ e.1
    del_cd := fun θ => ((stamp.del_cd θ).and xx).mono fun e => e.2 ▸ e.1
  }
  exact Read.eval_busy (by omega) read busy gx inv jg (by ugrow [low]) (by simp; ugrow [])
    (by ugrow [weight])

theorem red_attested [Reduced.ReducedAPI]
    (hs : (kino B τ r).Standard A y)
    (good : Reduced.Good (B.key.base y))
    (h : (kino B τ r).Red B.ω d n false D y)
    (err : ∀ᶠ s in 𝓝 y, ∀ x : Hy Sp, Near (𝓝 s) x → Ev (x ∈ D) →
      Ev (e =ᶠ[𝓝 x] eqn τ) ∧ TinyJet B.ω (n + 4) (field τ - r.eval B.ω.K) x) :
    (kino B τ r).Attested B.ω n D e y := by
  have hread := spread_read (fun x => x ∈ D) (j := j1 B.key.base y) good
    (fun _ hx => red_read hs h hx)
  filter_upwards [hs.tends_p, hread, err] with s tp H E' x hx m
  obtain ⟨_, good, read⟩ := H x (near_iff.mpr hx) m
  obtain ⟨eq, err⟩ := E' x (near_iff.mpr hx) m
  exact (certify tp (near_iff.mpr hx) eq err read good).1

end

end Cert
end

namespace Issue
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Cross

open _root_.Filter Topology SmoothBranching.Ultra SmoothBranching.WJ
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Wedge SmoothBranching.Wedge SmoothBranching.Stab.Laser.Cross.Profile Passport Cert Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior

open scoped SmoothBranching.FastInstances.Normed
local notation "∞" => (WithTop.some (⊤ : ℕ∞))

theorem transport {ω : Scale} {A n D} {L : Hy (Sp → LC SymIx ℂ)} {y Z₀} {Z Z' : Hy (Sp → Sp)} {S}
    (real : RedCriterion ω A n D L y Z₀ Z S false) (hz : Ev (Z' = Z)) :
    RedCriterion ω A n D L y Z₀ Z' S false := by
  intro q l sign dot δ d
  filter_upwards [real q l sign dot δ d] with h a
  obtain ⟨P, g, h, i, j, k, s, b, m, endpt, w⟩ := a
  refine ⟨P, g, h, i, j, k, s, b, m, endpt, fun _ _ _ h₁ h₂ h₃ => ?_⟩
  obtain ⟨_, s, c, _⟩ := w _ _ _ h₁ h₂ h₃
  refine ⟨_, s, fun z a b => c z a ?_, by simp⟩
  filter_upwards [hz, b] with i e h
  rw [← e]; exact h

/-! ## Geometry at the red band -/

section
variable {θ : Turf} {b : Board θ} {x : Sp}

theorem size_cont (b : Board θ) : Continuous b.fleet.size := by
  unfold Ray.Fleet.size
  exact ((continuous_fst.pow _).add ((continuous_rad.comp continuous_snd).pow _)).div_const _

theorem size_small {l : Hy Ray.Label} (h : Near (𝓝 0) l) (b : Board θ) :
    Ev (b.fleet.size l < 1) :=
  ((size_cont b).continuousAt.tendsto.comp h).eventually (gt_mem_nhds (by simp [Ray.Fleet.size]))

theorem avoid (c : b.Basic) (hx : x ∈ b.E) (hn : x ∉ b.rays 9) :
    ∀ᶠ y in 𝓝 x, y ∈ b.fleet.lanes → 1 < b.fleet.size (b.fleet.label y) := by
  have g := c.core.geometry
  by_cases l : x ∈ b.fleet.lanes
  case neg =>
    exact g.off_ext (g.subset (subset_closure hx.1)) (g.finite hx.1) hx.2 l (by norm_num)
  have s : 9 ≤ b.fleet.size (b.fleet.label x) := le_of_not_gt fun h => hn ⟨hx, l, h⟩
  exact ((g.smooth.label l (.inl hx.1)).continuousAt.eventually
    ((size_cont b).continuousAt.eventually (lt_mem_nhds (lt_of_lt_of_le (by norm_num) s)))).mono
      fun _ a _ => a

theorem margin (c : b.Basic) (hr : 0 < b.M.rad) (t : ℝ) :
    ∀ᶠ z in 𝓝 (tx t 0 : Sp), ∀ (v : View) (x : Sp),
      v.coord x = sp z → v.r = b.tag.r → x ∈ b.M.D v 1 0 → inside b.S 1 z := by
  have h := c.sector_valid
  have n : Tendsto sp (𝓝 (tx t 0 : Sp)) (𝓝 0) := by
    simpa using continuous_sp.tendsto (tx t 0 : Sp)
  filter_upwards [
    n.norm.eventually (gt_mem_nhds (by simpa using hr : ‖(0 : V 3)‖ < b.M.rad)),
    n.eventually ((continuous_apply (0 : Fin 3)).continuousAt.eventually (lt_mem_nhds h.bot_neg)),
    n.eventually (h.continuous_ρ.continuousAt.eventually
      (gt_mem_nhds (by simpa [Sector.ρ] using h.R_pos : b.S.ρ 0 < b.S.R)))]
    with z hz hl hp v x a b' m
  have s := ((b.M.mem_D _ _ _ _).mp m).2 (a.symm ▸ hz.le)
  simp only [View.ρ, View.v, a, b', add_zero] at s
  change z 1 < b.S.ρ (sp z) * (b.M.hi - b.S.ρ (sp z) ^ b.S.δ) at s
  have hi : b.S.hi = b.M.hi + 1 := rfl
  have p := h.ρ_nonneg (sp z)
  refine ⟨⟨trivial, hp, hl, s.trans_le (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (by rw [hi]; simp) _) p)⟩, ?_⟩
  rw [hi, add_sub_cancel_right]
  exact s.le.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg p _)) p)

theorem tip (c : b.Basic) (t : ℝ) : tx t 0 ∈ closure b.S.lower := by
  let f (u : ℝ) : Sp := tx t (tx u 0)
  have n : Tendsto f (𝓝[<] 0) (𝓝 (tx t 0)) := by
    have cont : Continuous f := continuous_const.tx (continuous_id.tx continuous_const)
    simpa [f] using (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto n
  filter_upwards [Ioo_mem_nhdsLT c.sector_valid.bot_neg] with u hu
  refine ⟨trivial, ?_⟩
  simpa [f, Sector.lowerSpace, Sector.ρ] using
    And.intro c.sector_valid.R_pos (And.intro hu.1 hu.2)

theorem point_coord (c : b.Basic) (z : Sp) : b.tag.coord (b.X z) = sp z := by
  have eq := Frame.unchart_chart (z := z) (c.frame_ok _)
  have := congrArg sp eq
  rw [Frame.unchart, sp_tx] at this
  exact this

end

open Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout] [Plan] [Mount]
variable {e : Cal.Env}

local notation "B" => board e

section
open Cal
variable [SiteCore] [SiteData]

theorem tip_good (c : (B).Basic) (p : Plan.Good e) (story : Story e false (Base.show0 e)) (t : ℝ) :
    Reduced.Good ((B).key.base ((B).X (tx t 0))) := by
  let z := (B).X (tx t 0)
  have zero : (Base.show0 e).ref.view.coord z = 0 :=
    (point_coord c _).trans (sp_tx ..)
  have hr : 0 < (Plan.mold e).R := c.sector_valid.R_pos
  have hz : 0 < (Plan.mold e).Z := by
    unfold Mold.Z
    linarith only [p.built.hi, p.built.lo]
  have room : (Plan.mold e).f z < -2 := (p.built.box_fits z (by
    rw [zero]
    constructor
    · simpa using mul_nonneg hr.le hz.le
    · simpa using hr.le)).2
  have k : sp z ∈ Ha.ki :=
    (p.cap z (room.le.trans (by norm_num))).le.trans (by norm_num)
  have g : (Base.show0 e).site.i z = Reduced.decode ((B).key.base z) := story.mantle.i z k
  have reg : Bichar.Regular (Base.show0 e).site.i z := by
    have ez : z = ((B).frame t).pt t := by simp [z, Board.X, Frame.chart, Frame.Slot.pt]
    rw [ez]
    exact (story.aligned.good t).reg
  exact (Reduced.sliced_decode _).mp (g ▸ reg.sliced)

end

/-! ## Profile at a red hit -/

variable [Aperture.Data] [Wrap.Data] [Ray.Layout.Suit]

variable {p : Hy (Cue e)} {t : ℝ} {f : Hy TenField}

def run (e : Cal.Env) (p : Hy (Cue e)) : Hy (Take e.θ) :=
  ((Aperture.band e).fn p).take (board e).τ

def deck (e : Cal.Env) (p : Hy (Cue e)) (t : ℝ) : Deck e.θ.a SymIx :=
  ⟨Wrap.frame e p, (board e).frame, (board e).S, t, Wrap.under e p⟩

def cast (e : Cal.Env) (p : Hy (Cue e)) (f : Hy TenField) : Hy Rep :=
  (f, (Wrap.rep e p).2)

def depth (e : Cal.Env) := e.θ.S/10

local notation "S" => Board.S B
local notation "τ" => run e p
local notation "Y₀" => Board.X B (tx t 0)
local notation "s₀" => Aperture.view e p
local notation "X" => Wrap.X e p
local notation "Z" => Passport.Z τ
local notation "a₀" => Wrap.rep e p
local notation "r₁" => cast e p f
local notation "R" => kino B τ r₁

variable (e p t f) in
structure Note : Prop where
  frame : (B).Basic
  wrap : Wrap.Pose e B (Base.show0 e).ref (Ray.Layout.Suit.beam e).φ p
  wide : Ev (Set.EqOn f (a₀).g (Wrap.outside e B p))
  tends : ∀ᶠ y in 𝓝 (Y₀), TendsCAt 2 uf (@f) (B).key.base y
  radius : 0 < (B).M.rad
  good : Reduced.Good ((B).key.base Y₀)
  reserve : depth e + 5 ≤ e.θ.S/2
  align : ∃ δ > 0, Ev (∀ z, ‖sp z‖ < δ → Wrap.Y e p ((B).X z) = X z)
  shadow : ∃ g : TenField, g Y₀ = (B).key.base Y₀ ∧
    ∀ y, TendsCAt ∞ uf (fun _ => Wrap.under e p) g y

namespace Note

variable (N : Note e p t f) {z : Hy Sp}
include N

theorem param_ok (y) : TendsCAt ∞ uf (fun _ => param τ) (B).key.param y :=
  N.wrap.tends_param y

theorem slots : Ev (Continuous (Wrap.frame e p) ∧ ∀ t, (Wrap.frame e p t).OK) :=
  (N.wrap.reg.close_slots.diff.mono fun h => h.continuous).and N.wrap.reg.frame_ok

theorem XZ : Ev (Function.LeftInverse X Z) :=
  N.slots.mono fun h _ => Frame.chart_unchart (h.2 _)

theorem ZX : Ev (Function.LeftInverse Z X) :=
  N.slots.mono fun h _ => Frame.unchart_chart (h.2 _)

theorem cont : Ev (Continuous X ∧ Continuous Z) :=
  N.slots.mono fun h => slot_cont h.1 h.2

theorem back {y : Hy Sp} (hy : Near (𝓝 Y₀) y) :
    Near (𝓝 (tx t 0)) (Z y) := by
  have nz := (slot_tends N.wrap.reg.tends_frame N.frame.frame_ok Y₀).2.near hy
  unfold Board.X at nz
  rw [Frame.unchart_chart (N.frame.frame_ok _)] at nz
  exact nz

theorem inside_target (y : Hy Sp) (hy : Near (𝓝 Y₀) y)
    (m : Ev (y ∈ (B).M.D s₀ 1 0)) :
    Ev (inside S 1 (Z y)) := by
  obtain ⟨δ, hδ, F⟩ := N.align
  have nz := N.back hy
  have g : Ev (‖sp (Z y)‖ < δ) :=
    (nz.map_nhds continuous_sp.continuousAt).norm.eventually
      (gt_mem_nhds (by simpa using hδ))
  filter_upwards [nz.eventually (margin N.frame N.radius t), F, g, m,
    N.wrap.reg.coord, N.wrap.reg.rates, N.wrap.reg.left, N.XZ] with i u f g m c r l q
  have eq := (f (Z y) g).trans (q y)
  have b : Wrap.Z e p y = (B).X (Z y) :=
    (congrArg (Wrap.Z e p) eq.symm).trans (l _)
  refine u _ _ ?_ r m
  rw [c, Function.comp_apply, b, point_coord N.frame]

theorem low (y : Hy Sp) (m : Ev (Z y ∈ (S).lower)) :
    Ev ((R).g =ᶠ[𝓝 y] Wrap.under e p ∧ ¬(R).active y) := by
  filter_upwards [m, N.cont, N.XZ, N.wrap.lower, N.wide, N.wrap.sector] with i m c q l w s
  have a := c.2.continuousAt.eventually (N.frame.sector_valid.isOpen_lower.eventually_mem m)
  refine ⟨a.mono fun x h => ?_, not_not.mpr (a.mono fun x h => ?_)⟩
  · have e := (w (s (N.frame.sector_valid.lower_subset h))).trans (l _ h).1
    rwa [q x] at e
  · have e := (l _ h).2.2
    rwa [q x] at e

theorem general (m : Ev (z ∈ (S).domain)) :
    Wrap.General e B (Ray.Layout.Suit.beam e).φ p (X z) :=
  N.wrap.general _ ((m.and N.wrap.sector).mono fun a => a.2 a.1)

theorem lane : Ev (∀ z ∈ (S).domain, ∀ β, (a₀).amp (X z, β) ≠ 0 →
    (B).X z ∈ (B).fleet.lanes ∧ (B).fleet.size ((B).fleet.label ((B).X z)) < 1) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_forall.mpr fun β => ev_imp.mpr fun h => ?_
  obtain ⟨l, w⟩ := (N.general hz).support β h
  filter_upwards [l, size_small w B, N.wrap.reg.sector, hz, N.wrap.reg.left] with i l s a hz left
  have eq : Wrap.Z e p (X z) = (B).X z :=
    (congrArg (Wrap.Z e p) (a hz).symm).trans (left _)
  exact eq ▸ And.intro l s

theorem active (m : Ev (z ∈ (S).domain)) (u : Ev ((R).active (X z))) :
    Ev ((B).X z ∈ (B).rays 9) := by
  have contX := (slot_cont N.frame.frame_cd.continuous N.frame.frame_ok).1
  filter_upwards [m, u, N.lane, N.cont, N.XZ, N.ZX] with i hz u g c q l
  by_contra h
  have nz : Tendsto Z (𝓝 (X z)) (𝓝 z) := by
    simpa only [l z] using c.2.tendsto (X z)
  apply u
  filter_upwards [nz.eventually (N.frame.sector_valid.isOpen_domain.eventually_mem hz),
    ((contX.tendsto z).comp nz).eventually
      (avoid N.frame (N.frame.sector_sub ⟨z, hz, rfl⟩) h)] with y hy clear β
  by_contra no
  have lane := g _ hy β (by rw [q y]; exact no)
  exact lt_asymm (clear lane.1) lane.2

theorem near_all {P : Hy (Sp → Prop)} (m : Ev (z ∈ (S).domain))
    (h : Ev (∀ z ∈ (S).domain, P (X z))) : Ev (∀ᶠ y in 𝓝 (X z), P y) := by
  filter_upwards [m, h, N.cont, N.XZ, N.ZX] with i hz h c q l
  have nz : Tendsto Z (𝓝 (X z)) (𝓝 z) := by
    simpa only [l z] using c.2.tendsto (X z)
  exact (nz.eventually (N.frame.sector_valid.isOpen_domain.eventually_mem hz)).mono
    fun y hy => q y ▸ h _ hy

theorem match_germ (m : Ev (z ∈ (S).domain)) :
    Ev ((R).g =ᶠ[𝓝 (X z)] (a₀).g) :=
  N.near_all m ((N.wide.and N.wrap.sector).mono fun a _ h => a.1 (a.2 h))

theorem tiny (m : Ev (z ∈ (S).domain)) :
    TinyJet pulse (depth e + 4) (field τ - (r₁).eval (pulse).K) (X z) := by
  obtain ⟨d, hd, J⟩ := (TinyJet_iff (ω := pulse)).mp
    ⟨(N.general m).eval.1, (N.general m).eval.2⟩
  let n := e.θ.S/2
  have flat : JetAt pulse.poly n 1 (fun y => (p, y) - (p, X z)) (X z) := by
    have j : JetAt pulse.poly n 1 (fun y => -(X z) + y) (X z) :=
      (JetAt.id (by simp;ugrow [])).comp_add_left _
    simp only [Prod.mk_sub_mk, sub_self]
    simpa only [sub_eq_neg_add] using
      (JetAt.zero (F := Cue e)).prodMk j
  have wave := J.comp_centered (f := fun y => (p, y)) flat (.const n)
  refine descend (TinyJet_iff.mpr ⟨d, hd, wave.congr ?_⟩)
    ((Nat.add_le_add_left (by decide : 4 ≤ 5) _).trans N.reserve)
  filter_upwards [N.match_germ m] with i h
  refine h.mono fun y hy => ?_
  exact congrArg (fun a => field τ y -
    (a + (pulse).K⁻¹ • ((a₀).amp (WJ.angle (a₀).φ (pulse).K⁻¹ y)))) hy

theorem del (m : Ev (z ∈ (S).domain)) (β : Hy ℝ) :
    Ev ((R).del pulse =ᶠ[𝓝 (X z, β)] (Wrap.defect e B p).1) := by
  filter_upwards [N.match_germ m] with i h
  refine (continuous_fst.continuousAt.eventually h.eventuallyEq_nhds).mono fun y g => ?_
  dsimp only [Profile.del]
  rw [j2_congr g]
  rfl

theorem periodic (m : Ev (z ∈ (S).domain)) :
    Ev (∀ᶠ y in 𝓝 (X z), Function.Periodic (fun θ => (R).amp (y, θ)) (2 * Real.pi)) :=
  N.near_all m (ev_forall.mpr fun _ => ev_imp.mpr fun h =>
    (N.general h).circular.mono fun c => c.1)

theorem tendsto_zoom : Ev (Tendsto (Wrap.zoom e B p z) (𝓝 0) (𝓝 (X z))) :=
  N.cont.mono fun h => (h.1.tendsto z).comp ((S).tendsto_zoom z)

theorem stripe (hz : ‖z - tx t 0‖ ≺ 1) (band : Ev (z ∈ (S).band)) :
    (∀ i j : Fin 4, AllJetAt .base
      ((S).r.scale4 ((S).ρ (sp z)) i * (S).r.scale4 ((S).ρ (sp z)) j / (S).ρ (sp z))
      (fun y => inChart X Z (R).principal ((S).zoom z y) i j) 0) ∧
    (R).BandData pulse (deck e p t) (depth e) false z := by
  let d : Hy ℝ := (S).ρ (sp z)
  let w : Hy ℝ := d ^ (depth e + 5)
  have m : Ev (z ∈ (S).domain) := band.mono fun h => h.1
  have small := (near_iff.mpr hz).map_nhds continuous_sp.continuousAt
  simp only [sp_tx, near_iff, sub_zero] at small
  have h := N.wrap.stripe z band small
  have weight : Wrap.weight e d ≲[Budget.base] w := by
    have g := N.frame.sector_valid
    exact .of_le (band.mono fun a => pow_nonneg (g.ρ_pos a).le _) (band.mono fun a =>
      pow_le_pow_of_le_one (g.ρ_pos a).le (g.ρ_lt_one_band a).le N.reserve)
  have eq := (N.match_germ m).and (N.tendsto_zoom (z := z))
  constructor
  · intro i j
    refine (h.principal i j).congr ?_
    filter_upwards [eq] with u hu
    refine (hu.2.eventually hu.1).mono fun y g => ?_
    dsimp only [inChart, Profile.principal]
    unfold Wrap.zoom at g
    simp only [Function.comp_apply] at g
    rw [g]
    rfl
  refine ⟨(h.slow.mono weight).congr ?_, fun a => ?_⟩
  · filter_upwards [eq] with u hu
    exact (hu.2.eventually hu.1).mono fun _ g => congrArg (· - _) g
  have ray := N.active m a
  refine ⟨rfl, h.long ray, ?_⟩
  change Busy R pulse (X z) 0 (Wrap.zoom e B p z) d w
  refine ⟨N.periodic m, h.phase,
    fun θ => (h.amp θ).mono (by ugrow [weight]), ?_, ?_, ?_⟩
  · intro k
    have g := h.eik ray k
    have tiny := g.2
    change _ ≺[pulse.poly] 1/d at tiny
    refine JetAt.congr ⟨g.1, by ugrow [tiny, pulse.K_poly]⟩ ?_
    filter_upwards [eq] with u hu
    refine (hu.2.eventually hu.1).mono fun _ g => ?_
    dsimp only [Function.comp_apply, Profile.eik, Profile.principal]
    rw [g]
    rfl
  · intro θ
    filter_upwards [(N.general m).del_joint θ 1, N.del m θ] with i j g
    simp only [Nat.cast_one] at j
    exact (j.fun_comp (f:= fun y => (p, y)) (X z, θ)
      (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq g
  · intro θ k
    have g := h.angle θ k
    have tiny := g.2
    change _ ≺[pulse.poly] Wrap.weight e d / d at tiny
    refine JetAt.congr ⟨g.1, by ugrow [tiny, pulse.K_poly, pulse.a_poly, weight]⟩ ?_
    filter_upwards [N.tendsto_zoom (z := z), N.del m θ] with i h g
    have r : Tendsto (fun y : Sp × ℝ => (Wrap.zoom e B p z y.1, y.2))
        (𝓝 (0, θ)) (𝓝 (X z, θ)) :=
      (h.comp (continuous_fst.tendsto (0, θ))).prodMk_nhds (continuous_snd.tendsto (0, θ))
    refine (r.eventually g.eventuallyEq_nhds).mono fun y h => ?_
    dsimp only [WJ.dTheta]
    rw [h.fderiv_eq]

theorem red [ProfileAPI] [Reduced.ReducedAPI]
    {A} (ha : A =ᶠ[𝓝 (Y₀)] symbol B)
    {D : Hy (Set Sp)} {L : Hy (Sp → LC SymIx ℂ)}
    (he : ∀ x : Hy Sp, Near (𝓝 Y₀) x → Ev (x ∈ D) →
      Ev (x ∈ (B).M.D s₀ 1 0 ∧ L =ᶠ[𝓝 x] eqn τ))
    {Z' : Hy (Sp → Sp)} (hz : Ev (Z' = Z)) :
    RedCriterion pulse A (depth e) D L Y₀ (B).unX Z' S false := by
  have area : ∀ᶠ y in 𝓝 Y₀, ∀ x : Hy Sp, Near (𝓝 y) x →
      Ev (x ∈ D → inside S 1 (Z x) ∧ L =ᶠ[𝓝 x] eqn τ) :=
    spread (fun x => x ∈ D → inside S 1 (Z x) ∧ L =ᶠ[𝓝 x] eqn τ)
      fun x hx => ev_imp.mpr fun m =>
        (N.inside_target x hx ((he x hx m).mono And.left)).and ((he x hx m).mono And.right)
  obtain ⟨g, g₀, gUnder⟩ := N.shadow
  have h : Red R pulse (deck e p t) (depth e) false D Y₀ := {
    sector := N.frame.sector_valid
    time := trivial
    center := rfl
    frame := N.slots
    frame₀ := N.frame.frame_ok
    tends := N.wrap.reg.tends_frame
    under := ⟨g, g₀, .of_forall gUnder⟩
    low := .of_forall (fun _ y _ => N.low y)
    aligned := fun _ h m => (N.stripe h m).1
    band := fun _ h m => (N.stripe h m).2
    target := ⟨1, zero_lt_one, area.mono fun _ a x hx m =>
      ((a x (near_iff.mpr hx)).and m).mono fun b => (b.1 b.2).1⟩
  }

  have hs : (R).Standard A Y₀ := standard N.param_ok N.tends N.good ha
  have attested : (R).Attested pulse (depth e) D L Y₀ := by
    refine red_attested hs N.good h ?_
    filter_upwards [area] with y a x hx m
    have b := ((a x hx).and m).mono fun b => b.1 b.2
    refine ⟨b.mono And.right, ?_⟩
    have dm : Ev (Z x ∈ (S).domain) := b.mono fun g => g.1.1
    obtain ⟨_, s, j⟩ := TinyJet_iff.mp (N.tiny dm)
    exact TinyJet_iff.mpr ⟨_, s, j.congr_point (N.XZ.mono fun a => a x)⟩
  have real : RedCriterion pulse A (depth e) D L Y₀ (B).unX Z S false :=
    ProfileAPI.red (d := deck e p t) («R» := R) hs attested h
  exact transport real hz

end Note

/-! ## Assembly -/

variable [Requested] [Mount.API] [Plan.API] [Wrap.API]
variable [Cal.SiteCore] [Cal.SiteData] [Stab.Stage] [StoryAPI] [RenderBaseAPI]
variable (valid : Requested.valid e) (small : Ev (‖p‖ < 6))

include valid small in
theorem fresh (t : ℝ) : ∃ f : Hy TenField, Note e p t f := by
  have frame := (Mount.API.porch valid).toBasic
  have fits := Plan.good valid
  have story := (RenderBaseAPI.rendered valid).bare.story
  have wrap := Wrap.API.metadata valid
  have pose := wrap.pose p small
  obtain ⟨f, wide, tends⟩ := pose.wide
  obtain ⟨δ, hd, align⟩ := wrap.align
  obtain ⟨g, _, eq, h⟩ := wrap.shadow
  refine ⟨f, frame, pose, wide, tends t, fits.built.rad_pos, tip_good frame fits story t,
    ?_, ⟨δ, hd, align _ small⟩, ⟨g, eq (tip frame t), h _ small⟩⟩
  unfold depth
  upar at story.legit.farm.turf.tower

variable [Aperture.After] [ProfileAPI] [Reduced.ReducedAPI]

include valid small in
theorem sign : Passport B τ s₀ := by
  obtain ⟨_, info⟩ := fresh valid small 0
  have day (y : Sp) (hy : y ∈ (B).D) (hn : y ∉ (B).fleet.vertices) :
      ∃ r : Hy Rep, ∀ᶠ z in 𝓝 y, Day B τ r z := by
    obtain ⟨r, h⟩ := Aperture.far valid small hy hn
    have openD : IsOpen (B).D := info.frame.core.geometry.openD
    exact ⟨r, (h.and (openD.eventually_mem hy)).mono fun _ a =>
      ⟨info.frame.core, a.2, a.1⟩⟩
  constructor
  · intro y hy hn L he A ha dirty h n
    obtain ⟨_, d⟩ := day _ hy hn
    exact regular d info.param_ok he ha h n
  · intro y hy hn L he x hx
    obtain ⟨_, d⟩ := day _ hy hn
    have jet := d.self_of_nhds.stamp (info.param_ok _) hx (he x hx)
    exact ⟨fun k => (jet k).2.1, (jet 0).2.2⟩
  · intro y hy hn hc L he
    obtain ⟨_, d⟩ := day _ hy hn
    exact relay ((d.self_of_nhds.clean_real hc (info.param_ok _)).post
      complex_cd.contDiffAt) he
  · intro y hy hn hc L he
    obtain ⟨_, d⟩ := day _ hy hn
    exact relay (d.self_of_nhds.clean_real hc (info.param_ok _)) he
  · rintro t _ rfl A ha D L he Z' hz
    obtain ⟨_, N⟩ := fresh valid small t
    exact N.red ha he hz

theorem passport : PassportAPI where
  passport {_} h {p} hp := sign (p := p) h hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Cross.Issue.passport

end Issue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Cross
