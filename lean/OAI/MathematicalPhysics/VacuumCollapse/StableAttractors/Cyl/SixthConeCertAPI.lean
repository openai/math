module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeTrial
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux.Cast.SixthConeBlend -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux.Cast.SixthConeWeak -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare

-- internal

/-!
# Radial certificate API

* Elementary properties.
* Strong transfer (keeping an explicit defining function), e.g.
  `Cert.stable` at a fixed periodic model; simple certificates.
* Weak transfer (existence, with corrected ray comparison);
  `transfer_cert_simple` and `transfer_cert`.
* Position estimate for a new null graph, in any frozen family of
  old certified metrics.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set
open CertAux Filter Topology -- internal

variable {k j : ℕ∞} {s : Side}

section
variable {g : GField} {I J : Set ℝ} {h : Horizon} {f : X 4 → ℝ} {x : X 4}
variable {c L : ℝ}

namespace Cert

variable (hc : Cert k s g I h f c) (hk : 1 ≤ k) (hh : IsHorizon j s g I h)
  (ht : x 0 ∈ I)
include hc hk hh ht

-- begin internal

private lemma step (hp : 0 < rad x) {a b : ℝ} (ha : h x ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    c * (b-a) ≤ f (ray x b) - f (ray x a) := by
  have p := (hh.span ht).1.trans_le ha
  have d (r) (hr : r ∈ uIcc a b) :
      DifferentiableAt ℝ f (ray x r) ∧ c ≤ out f (ray x r) := by
    rw [uIcc_of_le hab] at hr
    have n := p.trans_le hr.1
    have t : ray x r 0 ∈ I := by rwa [ray_time]
    have i : ray x r ∈ tube 1 := (ray_rad hp n).le.trans (hr.2.trans hb)
    refine ⟨(hc.reg _ t i).diff hk, hc.slope _ t i ?_⟩
    rw [gap, ray_rad hp n, hh.ray_height x n]
    exact sub_nonneg.mpr (ha.trans hr.1)
  obtain ⟨r, hr, e⟩ := ray_mvt p (p.trans_le hab) fun r hr => (d r hr).1
  rw [e]
  exact mul_le_mul_of_nonneg_right (d r hr).2 (sub_nonneg.mpr hab)

-- end internal

lemma bound (hx : x ∈ tube 1) (ha : 0 ≤ gap h x) : c * gap h x ≤ f x - 0.25 := /-impl-/ by
  have p := hh.high_pos ht ha
  have d := hc.step hk hh ht p le_rfl hx (sub_nonneg.mp ha)
  rw [ray_self] at d
  rwa [← hc.foot_val ht hh p]

lemma le_rim {R : ℝ} (r : R ∈ Icc 0.49 1) (hx : x ∈ tube R) : f x ≤ R := /-impl-/ by
  have hx' : x ∈ tube 1 := (tube_mem.mp hx).trans r.2
  rcases lt_or_ge (gap h x) 0 with a|a
  · exact (((hc.lt _ ht hx').mpr a).le.trans (by norm_num : (0.25:ℝ) ≤ 0.49)).trans r.1
  have p := hh.high_pos ht a
  have d := hc.step hk hh ht p (sub_nonneg.mp a) r.2 hx
  have eq := ray_rad p (p.trans_le (tube_mem.mp hx))
  rw [ray_self, hc.rim _ (by rwa [ray_time]) (eq.le.trans r.2) (r.1.trans eq.ge), eq] at d
  exact sub_nonneg.mp ((mul_nonneg hc.pos.le (sub_nonneg.mpr hx)).trans d)

lemma le_one (hx : x ∈ tube 1) : f x ≤ 1 := /-impl-/
  hc.le_rim hk hh ht ⟨by norm_num, le_rfl⟩ hx

end Cert

lemma Cert.df (hc : Cert 1 s g univ h f c) (hh : IsHorizon 1 s g univ h)
    (hx : gap h x = 0) (v : X 4) :
    fderiv ℝ f x v = fderiv ℝ f x (radial x) * fderiv ℝ (gap h) x v := /-impl-/
  (hc.pin hh).normal hh le_rfl trivial hx v

lemma Trial.adapt_trial (hf : Trial k f) (hh : IsHorizon k s g univ h) :
    Trial k (adapt h f) := /-impl-/
  have a := pin_adapt hh hf
  ⟨fun x => a.reg x trivial, fun x => a.rim x trivial⟩

lemma Cert.adapt_eq (hc : Cert k s g univ h f c) (hh : IsHorizon j s g univ h) :
    adapt h f = f := /-impl-/
  (hc.pin hh).adapt_eq

lemma Periodic.adapt_cert (hp : Periodic f L) (hh : Periodic h L) :
    Periodic (adapt h f) L := /-impl-/ by
  intro x
  rw [adapt, adapt, periodic_rad_add (L := L) x, hp x, foot_eq, foot_eq, gap_periodic hh x,
    period_radial L x, add_sub_right_comm, hp _]

/-! ### Simple certificates -/

-- begin internal

private lemma seed_high (a : 0.20 < rad x) : seed =ᶠ[𝓝 x] rad := by
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds a)] with y j
  rw [seed, rise_one j.le, one_mul]

private lemma trialSeed : Trial k seed where
  reg x _ := by
    rcases lt_or_ge 0 (rad x) with p|n
    · exact ((rise_reg _).comp x (rad_cAt p)).mul (rad_cAt p)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have b : rad x < 0.10 := n.trans_lt (by norm_num)
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds b)] with y j
    rw [seed, rise_zero j.le, zero_mul]
  rim _ _ a := (seed_high (lt_of_lt_of_le (by norm_num) a)).eq_of_nhds

private lemma periodicSeed : Periodic seed L :=
  fun x => by rw [seed, seed, periodic_rad_add (L := L) x]

-- end internal

lemma IsHorizon.trial_simple (hh : IsHorizon k s g univ h) :
    Trial k (simpleCert h) := /-impl-/
  trialSeed.adapt_trial hh

lemma adapt_simple (hh : IsHorizon k s g univ h) :
    adapt h (simpleCert h) = simpleCert h := /-impl-/
  (pin_adapt hh trialSeed).adapt_eq

lemma Periodic.simple (hp : Periodic h L) : Periodic (simpleCert h) L := /-impl-/
  periodicSeed.adapt_cert hp

/-- Starting test for the spherical solution. -/
theorem simple_of_round (hr : h = fun _ => 0.25) (hc : 0 < c) (hc' : c ≤ 1)
    (hvel : ∀ x ∈ tube 1, x 0 ∈ I → 0.25 ≤ rad x →
      ∀ v : X 4, v 0 = 1 → Future (g x) dtCov v →
      c * (rad x - 0.25) ≤ -s.sign * fderiv ℝ rad x v) :
    Cert k s g I h (simpleCert h) c := /-impl-/ by
  have eq : simpleCert h = seed := adapt_eq_of (by
    intro x hp
    have r : rad (foot h x) = 0.25 := by rw [hr]; exact ray_rad hp (by norm_num)
    exact (seed_high (by rw [r]; norm_num)).eq_of_nhds.trans r)
  rw [eq]
  subst h
  have high (x) (a : 0.25 ≤ rad x) := seed_high (lt_of_lt_of_le (by norm_num) a)
  have low (x) (a : rad x < 0.25) : seed x < 0.25 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (rad_nonneg _) (Real.smoothTransition.le_one _)) a
  refine ⟨hc, fun x _ => trialSeed.reg x, fun x _ => (trialSeed (k := k)).rim x, ?_, ?_, ?_, ?_⟩
  · intro x _ _
    rw [gap, sub_eq_zero]
    rcases lt_or_ge (rad x) 0.25 with a|a
    · exact iff_of_false (low x a).ne a.ne
    rw [(high x a).eq_of_nhds]
  · intro x _ _
    rw [gap, sub_neg]
    constructor
    · exact fun h => lt_of_not_ge fun a => a.not_gt ((high x a).eq_of_nhds ▸ h)
    · exact low x
  · intro x _ _ hg
    have a := sub_nonneg.mp hg
    have p : 0 < rad x := lt_of_lt_of_le (by norm_num) a
    rwa [(high x a).fderiv_eq, fderiv_rad p, radial, X.tail_cons,
      dot_of_mem_shell (ang_mem (rad_pos.mp p))]
  · intro x t i hg
    have a := sub_nonneg.mp hg
    rw [(high x a).eq_of_nhds, (high x a).fderiv_eq]
    exact hvel _ i t a

end

section Strong

variable {g : ℋ GField} {h : ℋ Horizon} {f : ℋ (X 4 → ℝ)} {B : ℋ ℝ}
  {g₀ : GField} {h₀ : Horizon} {f₀ : X 4 → ℝ} {c₀ : ℝ}

lemma HorCmp.simple_cert (hh : HorCmp k h B h₀)
    (ha : Ev (IsHorizon k s g univ h)) (_ha₀ : IsHorizon k s g₀ univ h₀) :
    CertCmp k (simpleCert h) B (simpleCert h₀) := /-impl-/ by
  exact cmp_of_map (adapt_cmp ha (fun p => p.hor hh) fun p =>
    fixed p.cv (.all periodicSeed) (trialSeed.reg _ p.ref))

lemma CertCmp.adapt_cert (hf : CertCmp k f B f₀) (hh : HorCmp k h B h₀)
    (ha : Ev (IsHorizon k s g univ h)) (ha₀ : IsHorizon k s g₀ univ h₀)
    (hc₀ : Cert k s g₀ univ h₀ f₀ c₀) :
    CertCmp k (adapt h f) B f₀ := /-impl-/ by
  rw [← hc₀.adapt_eq ha₀]
  exact cmp_of_map (adapt_cmp ha (fun p => p.hor hh) (fun p => p.cert hf))

-- begin internal

private lemma adapted_passes {I : ℋ (Set ℝ)} {d : ℋ ℝ} (hd : Tiny d) (hk : 2 ≤ k)
    (good : Ev (∀ x ∈ tube 1, x 0 ∈ I → GoodAt 1 g x))
    (hor : Ev (IsHorizon k s g I h))
    (hf : Ev (Trial k f))
    (fr : CanFreeze fun B (M : Cast s) =>
      (∀ x ∈ tube 1, GoodAt 1 M.g x) ∧ IsHorizon 2 s M.g univ M.h ∧
      (∃ c, Cert 2 s M.g univ M.h M.f c) ∧
      Maps 1 I B g M.g ∧ Hor 2 I B h M.h ∧ Maps 2 I B f M.f) :
    Ev (Cert k s g I h (adapt h f) d) := by
  have j : (1 : ℕ∞) ≤ 2 := by decide
  have pin : Ev (Pin k I h (adapt h f)) := by evt [hor, hf]; exact pin_adapt hor hf
  refine Scene.passes (A := ⟨g, h, adapt h f⟩) (fun t => ?_) hd pin
  obtain ⟨B, M, cv, hg, hh, ⟨_, hc⟩, m, r, a⟩ := fr t
  have n : Maps 2 I B (adapt h f) M.f := by rw [← hc.adapt_eq hh]; exact adapt_cmp hor r a
  exact ⟨B, M, cv, {
    pin := pin.mono (·.lower (j.trans hk))
    hor := hor.mono (·.of_le (j.trans hk))
    temp := good.mono fun i _ x t => (i _ x t).temporal
    hor₀ := hh.of_le j
    temp₀ := fun _ x => (hg _ x).temporal
    cert₀ := ⟨_, hc.mono j subset_rfl⟩
    horCmp := fun p y => (r p y).lower j
    metCmp := fun p => (m p).val
    cmp := fun p => (n p).lower j
    higher := n
    met := m }⟩

-- end internal

/-- Strong transfer with no derivative loss and a uniform margin. -/
theorem transfer_cert_strong (hk : 2 ≤ k)
    (ha : Ev ((∀ x ∈ tube 1, GoodAt 1 g x) ∧ IsHorizon k s g univ h ∧ Trial k f))
    (freeze : ∀ A : ℋ ℝ, ∃ (B : ℋ ℝ) (g₀ : GField) (h₀ : Horizon) (f₀ : X 4 → ℝ) (c₀ : ℝ),
      (∃ a : ℝ, Cv (A-B) a) ∧
      (∀ x ∈ tube 1, GoodAt 1 g₀ x) ∧ IsHorizon 2 s g₀ univ h₀ ∧
      Cert 2 s g₀ univ h₀ f₀ c₀ ∧
      MetCmp 1 g B g₀ ∧ HorCmp 2 h B h₀ ∧ CertCmp 2 f B f₀) :
    ∃ c : ℝ, 0 < c ∧ Ev (Cert k s g univ h (adapt h f) c) := /-impl-/ by
  refine standardize _ fun _ hd => adapted_passes hd hk (ha.mono fun i _ x _ => i.1 _ x)
    (ha.mono fun i => i.2.1) (ha.mono fun i => i.2.2) fun t => ?_
  obtain ⟨_, G, H, F, _, cv, hg, hh, hc, m, r, a⟩ := freeze t
  exact ⟨_, ⟨G, H, F⟩, cv, hg, hh, ⟨_, hc⟩, fun p => p.met m, fun p => p.hor r, fun p => p.cert a⟩

/-- Strong transfer on arbitrary slabs at a fixed periodic model. -/
theorem Cert.stable {L : ℝ} (hc : Cert k s g₀ univ h₀ f₀ c₀) (hk : 2 ≤ k)
    (hg : ∀ x ∈ tube 1, GoodAt 1 g₀ x) (hh : IsHorizon 2 s g₀ univ h₀)
    (hL : 0 < L) (hpg : Periodic g₀ L) (hph : Periodic h₀ L) (hpf : Periodic f₀ L) :
    ∃ δ > (0:ℝ), ∃ c > (0:ℝ), ∀ (I : Set ℝ) (g : GField) (h : Horizon),
      (∀ x ∈ tube 1, x 0 ∈ I → GoodAt 1 g x) → IsHorizon k s g I h →
      (∀ x ∈ tube 1, x 0 ∈ I → ∀ w : List (Fin 4), w.length ≤ 1 →
        ‖pds w g x - pds w g₀ x‖ ≤ δ) →
      (∀ x : X 4, rad x = 1 → x 0 ∈ I → ∀ w : List (Fin 4), w.length ≤ 2 →
        |pds w h x - pds w h₀ x| ≤ δ) →
      Cert k s g I h (adapt h f₀) c := /-impl-/ by
  refine (standardize (fun δ => ∃ c > (0:ℝ), _) ?_).imp fun δ ⟨p, j⟩ => ⟨p, Ev.const_iff.mp j⟩
  intro d hd
  refine .of_ex ⟨d, hd.pos.and ?_⟩
  refine Ev.forall_iff.mpr fun I => Ev.forall_iff.mpr fun g => Ev.forall_iff.mpr fun h => ?_
  rw [Ev.imp_iff, Ev.imp_iff, Ev.imp_iff, Ev.imp_iff]
  intro good hor mg mh
  refine adapted_passes hd hk good hor (.all hc.trial) fun t => ?_
  -- Recenter in the periodic model.
  obtain ⟨n, _, cv⟩ := cv_echo t hL
  have c := hc.mono hk subset_rfl
  refine ⟨_, ⟨g₀, h₀, f₀⟩, ⟨_, cv⟩, hg, hh, ⟨_, c⟩, fun p => ?_, ?_, fun p => ?_⟩
  · refine close p.cv (.all (hpg.int_mul n)) (hg _ p.ref).smooth hd.cv ?_
    evt [good, mg, p.inside, p.slab] with good mg i t
    exact ⟨(good _ i t).smooth, fun w j => mg _ i t w (by exact_mod_cast j)⟩
  · refine hor_close (g := g) hd.cv ?_ hh (.all (hph.int_mul n))
    evt [hor, mh]
    exact ⟨hor.of_le hk, fun _ r t w j => mh _ r t w (by exact_mod_cast j)⟩
  · exact fixed p.cv (.all (hpf.int_mul n)) (c.reg _ trivial p.ref)

end Strong

section Weak
open scoped EO
variable {g : ℋ GField} {h : ℋ Horizon} {L : ℋ ℝ}

/-- Transfer with corrected comparison near generators (Course.3). -/
theorem transfer_cert (k : ℕ) (hk : 3 ≤ k) (f : ℋ (X 4 → ℝ))
    (ha : Ev (GoodSide ((k+1 : ℕ) : ℕ∞) s g ∧ IsHorizon k s g univ h ∧
      0 < L ∧ Periodic g L ∧ Periodic h L))
    (hf : Ev (Trial k f ∧ Periodic f L))
    (freeze : ∀ A : ℋ ℝ, ∃ (B : ℋ ℝ) (c : ℋ Corr) (g₀ : GField)
        (h₀ : Horizon) (f₀ : X 4 → ℝ) (d₀ : ℝ),
      (∃ a : ℝ, Cv (A-B) a) ∧ Ev (Corr.Regular 2 c) ∧
      GoodSide 3 s g₀ ∧ IsHorizon 3 s g₀ univ h₀ ∧
      Cert 1 s g₀ univ h₀ f₀ d₀ ∧
      WeakCmp g c B g₀ (horSet s h₀) ∧ HorCmp 1 h B h₀ ∧ CertCmp 1 f B f₀) :
    Ev (∃ f' d, Cert k s g univ h f' d ∧ Periodic f' L) := /-impl-/ by
  let A : ℋ (Cast s) := ⟨g, h, adapt h f⟩
  have one : 1 ≤ (k : ℕ∞) := by enat_omega
  have hg := ha.mono fun i => i.1
  have hh := ha.mono fun i => i.2.1
  have pin : Ev (Pin k univ h (adapt h f)) := by
    evt [hh, hf]
    exact pin_adapt hh hf.1
  have per : Ev (A.Period L) := by
    evt [ha, hf]
    obtain ⟨-, -, pos, p, q⟩ := ha
    exact ⟨pos, p, q, hf.2.adapt_cert q⟩
  refine (Cast.criterion (k := k) (A := A) (by omega) hg hh pin (fun t => ?_) per).mono
    fun ⟨_, t⟩ => t.cert
  obtain ⟨B, _, G, H, F, _, cv, corr, hg₀, hh₀, hc, w, r, j⟩ := freeze t
  have hh' := hh.mono fun i => i.of_le one
  have hh₀' := hh₀.of_le (show 1 ≤ _ by decide)
  have n : CertCmp 1 (adapt h f) B F := j.adapt_cert r hh' hh₀' hc
  refine ⟨_, ⟨G, H, F⟩, cv, {
    pin := pin.mono (·.lower one)
    hor := hh'
    temp := hg.mono fun t _ i _ => (t.good _ i).temporal
    hor₀ := hh₀'
    temp₀ := fun _ i => (hg₀.good _ i).temporal
    cert₀ := ⟨_, hc⟩
    horCmp := fun p => p.hor r
    metCmp := ?_
    cmp := fun p => p.cert n
    stage := ⟨le_rfl, hg₀.of_le (by decide), hh₀.of_le (by decide), hc.pin hh₀,
      fun x i => ⟨sub_neg.trans (hc.lt x trivial i), sub_eq_zero.trans (hc.eq x trivial i)⟩,
      fun x e => hc.pos.trans_le (hc.slope x trivial (hh₀.graph_mem trivial e) e.ge)⟩
    rays := ⟨_, corr.mono (fun j => j.of_le (by decide)), w⟩ }⟩
  intro y y₀ p
  have u := w.val p.time p.tail p.inside
  simpa only [X.cons_tail] using u

theorem transfer_cert_simple (k : ℕ) (hk : 3 ≤ k)
    (ha : Ev (GoodSide ((k+1 : ℕ) : ℕ∞) s g ∧ IsHorizon k s g univ h ∧
      0 < L ∧ Periodic g L ∧ Periodic h L))
    (freeze : ∀ A : ℋ ℝ, ∃ (B : ℋ ℝ) (c : ℋ Corr) (g₀ : GField)
        (h₀ : Horizon) (d₀ : ℝ),
      (∃ a : ℝ, Cv (A-B) a) ∧ Ev (Corr.Regular 2 c) ∧
      GoodSide 3 s g₀ ∧ IsHorizon 3 s g₀ univ h₀ ∧
      Cert 1 s g₀ univ h₀ (simpleCert h₀) d₀ ∧
      WeakCmp g c B g₀ (horSet s h₀) ∧ HorCmp 1 h B h₀) :
    Ev (∃ f' d, Cert k s g univ h f' d ∧ Periodic f' L) := /-impl-/ by
  refine transfer_cert k hk (simpleCert h) ha
    (ha.mono fun i => ⟨i.2.1.trial_simple, i.2.2.2.2.simple⟩) (fun t => ?_)
  obtain ⟨_, _, _, _, _, cv, corr, a, b, c, w, r⟩ := freeze t
  have hor := ha.mono fun j => j.2.1.of_le (show 1 ≤ (k : ℕ∞) by enat_omega)
  exact ⟨_, _, _, _, _, _, cv, corr, a, b, c, w, r, r.simple_cert hor (b.of_le (by decide))⟩

end Weak

section Position

variable {g : ℋ GField} {h : ℋ Horizon} {f : ℋ (X 4 → ℝ)}

variable (ha : Ev ((∀ x ∈ tube 1, GoodAt 1 g x) ∧ IsHorizon 1 s g univ h ∧
    ∃ c, Cert 2 s g univ h f c))
  (freeze : ∀ A : ℋ ℝ, ∃ (B : ℋ ℝ) (g₀ : GField) (h₀ : Horizon) (f₀ : X 4 → ℝ) (c₀ : ℝ),
    (∃ a : ℝ, Cv (A-B) a) ∧ (∀ x ∈ tube 1, GoodAt 1 g₀ x) ∧
    IsHorizon 1 s g₀ univ h₀ ∧ Cert 2 s g₀ univ h₀ f₀ c₀ ∧
    MetCmp 1 g B g₀ ∧ HorCmp 1 h B h₀ ∧ CertCmp 2 f B f₀)
include ha freeze

-- begin internal

private lemma position_scene : Scene (s := s) univ ⟨g, h, f⟩ := by
  intro t
  obtain ⟨_, G, H, F, _, cv, hg, hh, hc, m, r, a⟩ := freeze t
  have j : (1 : ℕ∞) ≤ 2 := by decide
  exact ⟨_, ⟨G, H, F⟩, cv, {
    pin := ha.mono fun i => (i.2.2.choose_spec.pin i.2.1).lower j
    hor := ha.mono fun i => i.2.1
    temp := ha.mono fun i _ x _ => (i.1 _ x).temporal
    hor₀ := hh
    temp₀ := fun _ x => (hg _ x).temporal
    cert₀ := ⟨_, hc.mono j subset_rfl⟩
    horCmp := fun p => p.hor r
    metCmp := fun p => (p.met m).val
    cmp := fun p => (p.cert a).lower j
    higher := fun p => p.cert a
    met := fun p => p.met m }⟩

-- end internal

/-- Comparison to gap; velocity inequality also on post side. -/
theorem post_speed : ∃ C > (0:ℝ), Ev (∀ x ∈ tube 1,
    |gap h x| ≤ C * |f x - 0.25| ∧ |f x - 0.25| ≤ C * |gap h x| ∧
    (gap h x ≤ 0 → ∀ v : X 4, v 0 = 1 → Future (g x) dtCov v →
      C * (f x - 0.25) ≤ -s.sign * fderiv ℝ f x v)) := /-impl-/
  (position_scene ha freeze).post

/-- Extremum argument at the new horizon (Course.3). A value error
in the metric gives an error of the same order in graph position.
One needs metric closeness only on that horizon. -/
theorem position_estimate :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), Ev (
      ∀ (g' : GField) (h' : Horizon) (ε L : ℝ),
        (∀ x ∈ tube 1, GoodAt 1 g' x) → IsHorizon 1 s g' univ h' →
        0 < L → Periodic f L → Periodic h' L →
        (∀ x : X 4, |h' x - h x| ≤ δ) →
        ε ≤ δ → (∀ x, gap h' x = 0 → ‖g' x - g x‖ ≤ ε) →
        ∀ x : X 4, |h' x - h x| ≤ C * ε) := /-impl-/ by
  obtain ⟨d, p, b⟩ := (position_scene ha freeze).position_bound
  refine ⟨d, p, d⁻¹, inv_pos.mpr p, ?_⟩
  evt [b]
  intro g' h' ε L a h Lp per ph close le m
  exact b g' h' ε L ⟨fun _ i => (a _ i).temporal, h, Lp, per, ph, close, le, m⟩

end Position

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
