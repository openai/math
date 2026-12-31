module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract.Engine

import OAI.MathematicalPhysics.NewtonianGravity.Convergence

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract
open Set Filter Metric Cplx
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast
open scoped Topology

variable {d : ℕ} {m : Machine d} {s : Scheme m}
local notation "E" => PC d
local notation "Ec" => Cplx E

namespace Prepared

variable {q : Problem d} {port : Door d} {M θ : ℝ} {k D : ℕ} {A A' : Fam m} {t δ : ℝ}

def rate (M : ℝ) (D i : ℕ) := (M⁻¹ ^ i) ^ D

section
variable (π : Prepared s q port M θ k D)

/-- Starting threshold, chosen for `Pair.Close.strong` with a factor two to
allow adding oscillations. -/
def γ : ℝ := π.p ^ 2 / 2 * π.ε / 2

/-- At real inputs we need a tighter tolerance to launch with threshold
γ on a complex tube. -/
def tolerance : ℝ := π.γ / (2 ^ k + 1)

/-- Comparison cost at the start. -/
def fee : ℝ := (2 ^ k + 1) / (π.p ^ 2 / 2)

def cost : ℝ := max π.B (π.B * π.fee)

theorem hp2 : 0 < π.p ^ 2 / 2 := half_pos (pow_pos π.hp.1 _)

theorem hγ : 0 < π.γ := half_pos (mul_pos π.hp2 π.hε)

theorem tol_pos : 0 < π.tolerance := div_pos π.hγ (by positivity)

theorem fee_pos : 0 < π.fee := div_pos (by positivity) π.hp2

theorem cost_pos : 0 < π.cost := π.hB.trans_le (le_max_left ..)

include π in
theorem radix_one : 1 ≤ M := one_le_two.trans π.plan.radix

include π in
theorem rate_pos (i : ℕ) : 0 < rate M D i :=
  pow_pos (pow_pos (inv_pos.mpr (one_pos.trans_le π.radix_one)) _) _

include π in
theorem rate_le (i : ℕ) : rate M D i ≤ 1 :=
  have h := inv_pos.mpr (one_pos.trans_le π.radix_one)
  pow_le_one₀ (pow_nonneg h.le i) (pow_le_one₀ h.le (inv_le_one_of_one_le₀ π.radix_one))

end

theorem rate_zero : rate M D 0 = 1 := by rw [rate, pow_zero, one_pow]
theorem rate_succ (i : ℕ) : rate M D (i + 1) = rate M D i * M⁻¹ ^ D := by
  rw [rate, pow_succ, mul_pow]; rfl

/-! ### Iteration -/

/-- A family which can be safely iterated. Preserve strong-norm estimates
simultaneously for the whole family, including oscillations. -/
structure Valid (π : Prepared s q port M θ k D) (t : ℝ) (i : ℕ) (A : Fam m) : Prop where
  width : t ∈ Ioc (0 : ℝ) π.ε
  regular : A.Regular t
  small (p : A.zone) : (Trial.refPair ⟨A, p⟩).Strong π.sh π.p k t
    (π.ε * rate M D i)
  osc (p : A.zone) : (Trial.oscPair ⟨A, p⟩).Strong π.sh π.p (k - 1) t
    (π.ε * t * rate M D i)

theorem level_succ (A : Fam m) (s : Scheme m) (i : ℕ) :
    A.level s (i + 1) = (A.level s i).next s :=
  congrArg (fun T => { A with T }) (funext fun _ => s.level_succ ..)

variable {π : Prepared s q port M θ k D} {i : ℕ}

namespace Valid

theorem good (h : Valid π t i A) : A.Good k t π.ε := by
  refine ⟨h.regular, fun p e b => ?_, fun p => ?_⟩
  · have hh := (h.small p).weak (mul_pos π.hε (π.rate_pos _)).le e b
    rw [Trial.diff_ref] at hh
    exact hh.mono (mul_le_of_le_one_right π.hε.le (π.rate_le _))
  · have hp := mul_pos π.hε h.width.1
    exact ((h.osc p).weak (mul_pos hp (π.rate_pos _)).le).mono
      (mul_le_of_le_one_right hp.le (π.rate_le _))

theorem next (h : Valid π t i A) : Valid π t (i + 1) (A.next s) := by
  have hg := h.good
  have ht := h.width.1
  refine ⟨h.width, (π.works h.width).step hg, fun p => ?_, fun p => ?_⟩
  · have hnext := π.shrinks h.width
      (Trial.usable_ref ⟨A, p⟩ hg ht.le π.hε.le) (h.small p) (mul_pos π.hε (π.rate_pos i))
    rw [Trial.next_ref _ π.plan] at hnext
    rw [rate_succ, ← mul_assoc]
    exact hnext
  · rw [rate_succ, ← mul_assoc]
    exact π.shrinks h.width (Trial.usable_osc ⟨A, p⟩ hg) (h.osc p)
      (mul_pos (mul_pos π.hε ht) (π.rate_pos i))

theorem level (h : Valid π t 0 A) (i : ℕ) : Valid π t i (A.level s i) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [level_succ]; exact ih.next

end Valid

def centers (A A' : Fam m) : Pair m := ⟨A.base, A'.base⟩

theorem centers_usable (h : Valid π t i A) (h' : Valid π t i A') :
    (centers A A').Usable k (k - 1) t π.ε :=
  ⟨h.good, h'.good, .inl rfl⟩

theorem centers_level (h : Valid π t 0 A) (h' : Valid π t 0 A')
    (h0 : (centers A A').Strong π.sh π.p (k - 1) t δ) (hδ : 0 < δ) (i : ℕ) :
    (centers (A.level s i) (A'.level s i)).Strong π.sh π.p (k - 1) t
      (δ * rate M D i) := by
  induction i with
  | zero => rw [rate_zero, mul_one]; exact h0
  | succ i ih =>
    rw [level_succ, level_succ, rate_succ, ← mul_assoc]
    exact π.shrinks h.width (centers_usable (h.level i) (h'.level i)) ih
      (mul_pos hδ (π.rate_pos i))

/-! ### Initialization: analytic estimates -/

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem on_small_ball {Z : Type} [PseudoMetricSpace Z] {P : Z → Prop} {z : Z}
    (h : ∀ᶠ y in 𝓝 z, P y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ ball z t, P y := by
  obtain ⟨b, hb, h⟩ := Metric.eventually_nhds_iff.mp h
  exact (eventually_Ioc hb).mono fun _ ht _ hy => h (ball_subset_ball ht.2 hy)

/-- Choose tube width, then parameter window; oscillation tolerance can depend
on tube width. -/
theorem initial_osc [FiniteDimensional ℝ X]
    {K : Set X} (hK : IsCompact K) {p : Cplx Y}
    {F : Cplx Y → Cplx X → Cplx X}
    (hf : ∀ x ∈ K, AnalyticAt ℂ (Function.uncurry F) (p, ofReal x))
    (k : ℕ) (α : ℝ → ℝ) (hα : ∀ t, 0 < t → 0 < α t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ w in 𝓝[>] (0 : ℝ),
      AnalyticOnNhd ℂ (Function.uncurry F) (ball p w ×ˢ tube t K) ∧
        ∀ q ∈ ball p w, ∀ z ∈ tube t K, CBound k (F q - F p) z (α t) := by
  have hk := real_compact hK
  let : CompleteSpace X := FiniteDimensional.complete ℝ X
  have ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ thickening t ({p} ×ˢ (ofReal '' K)),
      AnalyticAt ℂ (Function.uncurry F) z := by
    apply around_compact (isCompact_singleton.prod hk)
    rintro ⟨_, _⟩ ⟨rfl, x, hx, rfl⟩
    exact (hf x hx).eventually_analyticAt
  have hc : CConvOn k (𝓝 p) (ofReal '' K) F (F p) := by
    rintro _ ⟨x, hx, rfl⟩
    exact cConv_param ((hf x hx).eventually_analyticAt.mono fun _ h =>
      h.restrictScalars.contDiffAt) tendsto_id
  obtain ⟨U, ho, hu, _, _, hc⟩ := hc.uniform hk
  obtain ⟨b, hb, hbU⟩ := hk.exists_thickening_subset_open ho hu
  filter_upwards [eventually_Ioc hb, ha] with t ht ha
  filter_upwards [eventually_Ioc ht.1, on_small_ball (hc k le_rfl _ (hα t ht.1))]
    with w hw hc
  refine ⟨fun z hz => ha z ?_, fun q hq z hz =>
    hc q hq z (hbU (thickening_mono ht.2 _ hz))⟩
  obtain ⟨x, hx, hxz⟩ := tube_mem.mp hz.2
  refine mem_thickening_iff.mpr ⟨(p, ofReal x), ⟨rfl, _, hx, rfl⟩, ?_⟩
  exact max_lt ((mem_ball.mp hz.1).trans_le hw.2) hxz

theorem analytic_extend [CompleteSpace X]
    {p : Y} {x : X} {f : Y × X → X} (h : AnalyticAt ℝ f (p, x)) :
    AnalyticAt ℂ (extend f ∘ prodEquiv.symm) (ofReal p, ofReal x) := by
  exact (AnalyticAt.extend h).comp_of_eq
    ((prodEquiv («E» := Y) (F := X)).symm.analyticAt (ofReal p, ofReal x)) rfl

end

abbrev Start (π : Prepared s q port M θ k D) (A : Fam m) :=
  RootFamily A.T A.center k π.tolerance

theorem hol (h : Start π A) (e : m.Edge) (b : Bool) (x : E) (hx : x ∈ e.K) :
    AnalyticAt ℂ (Function.uncurry (A.eval (lookup e b))) (ofReal A.center, ofReal x) :=
  analytic_extend (h.analytic e b x hx)

/-- Holomorphic at the center parameter. -/
def Here (A : Fam m) :=
  ∀ (e : m.Edge) (b : Bool) (x : E), x ∈ e.K →
    AnalyticAt ℂ (A.base.eval (lookup e b)) (ofReal x)

theorem here (h : Start π A) : Here A :=
  fun e b x hx => (hol h e b x hx).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem nom_here (A : Fam m) : Here A.nom := by
  intro e b x _
  change AnalyticAt ℂ (A.nom.eval _ A.nom.centerPoint) _
  rw [A.flat_nom.lookup]
  exact analyticAt_id

theorem centers_diff (A A' : Fam m) (f : Obs m) (x : E) :
    (centers A A').diff f (ofReal x) =
      ofReal (f (A.T A.center) x - f (A'.T A'.center) x) := by
  rw [ofReal_sub, ← A.eval_real, ← A'.eval_real]; rfl

/-- Enlarge a secant estimate to sufficiently narrow tubes. -/
theorem centers_close {patch} (hm : m.Regular patch) (h : Here A) (h' : Here A')
    {l : ℕ} {δ δ' : ℝ} (hδ : 2 ^ l * δ < δ')
    (hc : (A.T A.center).Close (A'.T A'.center) l δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (centers A A').Close l t δ' := by
  have := hm.finite_edge
  refine eventually_all.mpr fun e => eventually_all.mpr fun b => ?_
  refine around_tube (hm.edge e).compact fun x hx => CBound.eventually ?_ hδ
  exact bound_complex_real (hc e b x hx) ((h e b x hx).sub (h' e b x hx))
    (centers_diff _ _ _)

def window (A : Fam m) (w : ℝ) (hw : 0 < w) : Fam m :=
  { A with width := w, width_pos := hw }

def fluct (π : Prepared s q port M θ k D) (t : ℝ) :=
  min π.γ (π.p ^ 2 / 2 * (π.ε * t))

theorem valid_init (ht : t ∈ Ioc (0 : ℝ) π.ε)
    (hr : A.Regular t) (h : (centers A A.nom).Close k t π.γ)
    (ho : ∀ p : A.zone, (Trial.oscPair ⟨A, p⟩).Close k t (fluct π t)) :
    Valid π t 0 A := by
  refine ⟨ht, hr, fun p => ?_, fun p => ?_⟩
  · rw [rate_zero, mul_one]
    refine Pair.Close.strong (fun e b z hz => ?_) π.hp ht.1 π.hε.le
    rw [Trial.diff_ref]
    have h1 : CBound k (A.eval (lookup e b) p - A.base.eval (lookup e b)) z π.γ :=
      (ho p e b z hz).mono (min_le_left ..)
    have h2 : CBound k (A.base.eval (lookup e b) - id) z π.γ := by
      rw [← Trial.diff_ref]
      exact h e b z hz
    have h3 := (h1.add h2).mono (show π.γ + π.γ ≤ _ from (add_halves _).le)
    exact h3.congr (Eventually.of_forall fun _ => (sub_add_sub_cancel _ _ _).symm)
  · rw [rate_zero, mul_one]
    refine Pair.Close.strong (fun e b => ?_) π.hp ht.1 (mul_pos π.hε ht.1).le
    exact ((ho p e b).mono (min_le_right ..)).of_le (Nat.sub_le ..)

/-- From any allowed root family (real data), choose widths so iteration
can be launched. -/
theorem launch (h : Start π A) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ w, ∃ hw : 0 < w, Valid π t 0 (window A w hw) := by
  have hm := π.plan.enlarges.toRegular
  have := hm.finite_edge
  have hu : 2 ^ k * π.tolerance < π.γ :=
    (mul_lt_mul_of_pos_right (lt_add_one _) π.tol_pos).trans_eq
      (mul_div_cancel₀ π.γ (by positivity))
  have hc := centers_close hm (here h) (nom_here A) hu h.small
  have hj : ∀ᶠ tw in (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ)),
      ∀ (e : m.Edge) (b : Bool),
        let F := A.eval (lookup e b)
        let p := ofReal A.center
        AnalyticOnNhd ℂ (Function.uncurry F) (ball p tw.2 ×ˢ tube tw.1 e.K) ∧
          ∀ q ∈ ball p tw.2, OnTube k tw.1 e.K (F q - F p) (fluct π tw.1) :=
    eventually_all.mpr fun e => eventually_all.mpr fun b => eventually_curry_iff.mpr
      (initial_osc (hm.edge e).compact (hol h e b) k (fluct π)
        fun _ ht => lt_min π.hγ (mul_pos π.hp2 (mul_pos π.hε ht)))
  filter_upwards [eventually_Ioc π.hε, hc, eventually_curry_iff.mp hj] with t ht hc hj
  obtain ⟨w, hw, hj, hr⟩ := ((eventually_Ioc π.hε).and
    (hj.and (on_small_ball h.regular))).exists
  exact ⟨w, hw.1, valid_init ht ⟨hr, fun e b => (hj e b).1⟩ hc
    (fun p e b => (hj e b).2 _ p.property)⟩

/-! ### Real conclusion -/

theorem Valid.safe (h : Valid π t i A) : s.Safe q.q M θ (A.T A.center) (port.band M) :=
  (π.works h.width).safe h.good

theorem Valid.bounded (h : Valid π t i A) :
    s.Bounds q.q M (fun f x => CBound (k - 1) (f (A.T A.center)) x π.cost) (port.band M) := by
  refine bounds_of_watch fun f K hw x hx => ?_
  have hb := ((π.works h.width).obs h.good hw).2 A.centerPoint _
    (tube_real (mul_pos π.ha h.width.1) hx)
  exact ((bound_real hb (A.eval_real f A.center)).of_le (Nat.sub_le ..)).mono (le_max_left ..)

theorem compared (h : Valid π t i A) (h' : Valid π t i A')
    (hc : (centers A A').Strong π.sh π.p (k - 1) t (π.fee * δ * rate M D i)) (hδ : 0 < δ) :
    s.Compared q.q M (A.T A.center) (A'.T A'.center) (k - 1)
      (π.cost * δ * rate M D i) (port.band M) := by
  have hr := π.rate_pos i
  have hd := mul_pos (mul_pos π.fee_pos hδ) hr
  have he : π.B * (π.fee * δ * rate M D i) ≤ π.cost * δ * rate M D i := by
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) hδ.le) hr.le
  obtain ⟨hs, hb⟩ := (π.works h.width).compare (centers_usable h h') (hc.weak hd.le) hd
  refine ⟨bounds_of_watch (fun f K hw x hx => ?_), ?_⟩
  · exact bound_real ((hb hw _ (tube_real (mul_pos π.ha h.width.1) hx)).mono he)
      (centers_diff A A' f)
  · rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
      ← A.scale_real, ← A'.scale_real]
    exact hs.trans he

/-- Launch two families simultaneously to compare at their centers;
choose a common tube width. -/
theorem start_compared (h : Start π A) (h' : Start π A')
    (hc : (A.T A.center).Close (A'.T A'.center) (k - 1) δ) (hδ : 0 < δ) (i : ℕ) :
    s.Compared q.q M (s.level (A.T A.center) i) (s.level (A'.T A'.center) i)
      (k - 1) (π.cost * δ * rate M D i) (port.band M) := by
  have hf : 2 ^ (k - 1) * δ < π.p ^ 2 / 2 * (π.fee * δ) := by
    rw [← mul_assoc, fee, mul_div_cancel₀ _ π.hp2.ne']
    exact mul_lt_mul_of_pos_right
      ((pow_le_pow_right₀ one_le_two (Nat.sub_le ..)).trans_lt (lt_add_one _)) hδ
  have hc := centers_close π.plan.enlarges.toRegular (here h) (here h') hf hc
  obtain ⟨t, hc, ⟨w, hw, ha⟩, ⟨w', hw', ha'⟩⟩ := (hc.and ((launch h).and (launch h'))).exists
  have hd := mul_pos π.fee_pos hδ
  apply compared (ha.level i) (ha'.level i) _ hδ
  refine centers_level ha ha' (Pair.Close.strong ?_ π.hp ha.width.1 hd.le) hd i
  exact hc

/-! ### Uniform analytic conclusion -/

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C r : ℝ}

/-- The scalar. -/
theorem abound_real {f : X → ℝ} {x : X} {g : Cplx X → ℂ} {w : ℝ}
    (hg : AnalyticOnNhd ℂ g (ball (ofReal x) w))
    (he : ∀ y, g (ofReal y) = (f y : ℂ))
    (hb : ∀ z ∈ ball (ofReal x) w, ‖g z‖ ≤ C) (hr : r ≤ w) :
    ABound r f x C := by
  refine analytic_bound (g := realEquiv.symm ∘ g)
    (fun z hz => (realEquiv.symm.analyticAt (g z)).comp (hg z (ball_subset_ball hr hz)))
    (fun y _ => congrArg realEquiv.symm (he y))
    (fun z hz => (realEquiv.symm.norm_map (g z)).le.trans (hb z (ball_subset_ball hr hz)))

/-- An observation. -/
theorem abound_obs {f : Y × X → X} {x : X} {p : Y}
    {g : Cplx Y × Cplx X → Cplx X} {w : ℝ} {K : Set X}
    (hg : AnalyticOnNhd ℂ g (ball (ofReal p) w ×ˢ tube t K))
    (hx : x ∈ K)
    (he : ∀ a b, g (ofReal a, ofReal b) = ofReal (f (a, b)))
    (hb : ∀ z ∈ ball (ofReal p) w ×ˢ tube t K, ‖g z‖ ≤ C) :
    ABound (min w t) f (p, x) C := by
  have hm : MapsTo prodEquiv (ball (ofReal (p, x)) (min w t))
      (ball (ofReal p) w ×ˢ tube t K) := by
    intro z hz
    have hd : dist (prodEquiv z) (ofReal p, ofReal x) < min w t :=
      (prodEquiv.isometry.dist_eq z (ofReal (p, x))).trans_lt hz
    exact ⟨(max_lt_iff.mp (lt_min_iff.mp hd).1).1, tube_ball hx
      (max_lt_iff.mp (lt_min_iff.mp hd).2).2⟩
  exact analytic_bound (fun _ hz => analytic_prod (hg _ (hm hz)))
    (fun y _ => he y.1 y.2) (fun _ hz => hb _ (hm hz))

end

def budget (π : Prepared s q port M θ k D) := max π.B (π.B * π.ε)

theorem Valid.uniform (h : Valid π t i A) :
    s.AErrors q.q M A.T A.center (min A.width (π.a * t)) (π.budget * rate M D i) (port.band M) ∧
    s.Bounds q.q M (fun f x =>
      ABound (min A.width (π.a * t)) (fun z => f (A.T z.1) z.2) (A.center, x) π.budget)
      (port.band M) := by
  have w := π.works h.width
  have hg := h.good
  have hn : A.nom.Good k t π.ε := A.flat_nom.good h.width.1.le π.hε.le
  have hd := mul_pos π.hε (π.rate_pos i)
  have hc (p : A.zone) := w.compare
    (Trial.usable_ref ⟨A, p⟩ hg h.width.1.le π.hε.le) ((h.small p).weak hd.le) hd
  have he : π.B * (π.ε * rate M D i) ≤ π.budget * rate M D i := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (π.rate_pos i).le
  refine ⟨⟨bounds_of_watch ?_, ?_⟩, bounds_of_watch ?_⟩
  · intro f K hw x hx
    have ha : AnalyticOnNhd ℂ (Function.uncurry (A.eval f)) (A.domain (π.a * t) K) :=
      (w.obs hg hw).1
    have hb : AnalyticOnNhd ℂ (Function.uncurry (A.nom.eval f)) (A.domain (π.a * t) K) :=
      (w.obs hn hw).1
    refine abound_obs (ha.sub hb) hx (fun a b => ?_) (fun z hz =>
      ((hc ⟨z.1, hz.1⟩).2 hw z.2 hz.2).norm_le.trans he)
    exact (congrArg₂ (· - ·) (A.eval_real f a b) (A.nom.eval_real f a b)).trans
      (ofReal_sub ..).symm
  · refine abound_real ((w.scale hg).sub (w.scale (A := A.nom) hn)) (fun y => ?_)
      (fun z hz => (hc ⟨z, hz⟩).1.trans he) (min_le_left ..)
    rw [← s.factor_nominal, Complex.ofReal_sub]
    exact congrArg₂ (· - ·) (A.scale_real s y) (A.nom.scale_real s y)
  · intro f K hw x hx
    exact abound_obs (w.obs hg hw).1 hx (A.eval_real f)
      (fun z hz => ((w.obs hg hw).2 ⟨z.1, hz.1⟩ z.2 hz.2).norm_le.trans (le_max_left ..))

/-! ### Assembly -/

def family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (T : P → Table m) (p : P) : Fam m where
  P := P
  T := T
  center := p
  width := 1
  width_pos := one_pos

theorem fixed (π : Prepared s q port M θ k D) {T : Table m} (h : Root T k π.tolerance) :
    Start π (family (fun _ => T) (0 : ℝ)) :=
  ⟨Eventually.of_forall (fun _ => h.regular), h.small,
    fun e b x hx => ((h.regular e b).analytic x hx).comp_of_eq analyticAt_snd rfl⟩

theorem ready (π : Prepared s q port M θ k D) :
    s.Ready q.q M θ k D π.tolerance π.cost q.patch q.holes (port.model M) (port.band M) where
  toPlanned := π.plan
  tolerance := π.tol_pos
  cost := π.cost_pos
  safe h i := by
    obtain ⟨_, _, _, ha⟩ := (launch (fixed π h)).exists
    exact (ha.level i).safe
  bounded h i := by
    obtain ⟨_, _, _, ha⟩ := (launch (fixed π h)).exists
    exact (ha.level i).bounded
  compare h h' := start_compared (fixed π h) (fixed π h')
  uniform {P} _ _ _ {T} {p} h := by
    obtain ⟨t, w, hw, ha⟩ := (launch (π := π) (A := family T p) h).exists
    exact ⟨_, lt_min hw (mul_pos π.ha ha.width.1), π.budget, π.hB.trans_le (le_max_left ..),
      fun i => (ha.level i).uniform⟩

end Prepared

/-- Iteration at a fixed radix. -/
public theorem ready_of_prepared {q : Problem d} {port : Door d} {M θ : ℝ} {k D : ℕ}
    (hp : Prepared s q port M θ k D) :
    ∃ η C, s.Ready q.q M θ k D η C q.patch q.holes (port.model M) (port.band M) :=
  ⟨_, _, hp.ready⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract
