module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardExactAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactShapeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactPeel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Weather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardHouseTiny
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CorePrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog.Gale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardPlaceFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreSeas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Steam

/-!
# From energy and WKB to exact inversion

Upgrading regularity to get exact inversion at a station of the periodic
solution construction. See PRS III.F,
energy solution proposition, III.I.

* `roughGauge` on forces (weighted L²).
* `Bridge`: chamber parameters in good standing. Then `Bearing` is
  precisely what is needed for `Tame`. And for rough testing in
  `Engine.solve` it suffices to test smooth forces.
* `Bridge.request`: closing the energy approximation argument will require
  the soft force response only.
* `PinStep.sharp`: implementation of high inversion in the pinned case.
* `Harness.solve`: the two-chamber inverse given Cartesian trial solutions.
* `Station.Scene.resolve`: seam solution for a smooth request, using
  conservation and overlap.
* `Station.Port.prism`: joint lift at high regularity.
* Wiring for pinned tests and exact nonlinear solve, at stations where
  both rough approximation and soft responses are available.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped FilterAll

/-! ## Preparing a peel: rough forces and high regularity -/

open scoped FastInstances Render.ModuleShortcut

section

open Ultra Storm Ground Set
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E]

def roughGauge (P : ℝ) (R : V 4 → ℝ) : Gauge (Ground E) :=
  ⟨fun u a => Continuous u.uncurry ∧ dn (cell P) R u.uncurry ≤ a⟩

variable [NormedSpace ℝ E]

theorem roughGauge_valid {P : ℝ} {R : V 4 → ℝ} (h : Weight P R) :
    (roughGauge (E := E) P R).Valid where
  nonneg _ _ hu := (dn_nonneg ..).trans hu.2
  mono _ _ _ hu hab := ⟨hu.1, hu.2.trans hab⟩
  closed {_ r} hu := ⟨(hu (r + 1) (lt_add_one r)).1,
    le_of_forall_gt_imp_ge_of_dense fun a ha => (hu a ha).2⟩
  zero := ⟨continuous_const, by simp [dn, uncurry]⟩
  add _ _ _ _ hu hv := ⟨hu.1.add hv.1, (dn_add (compact_cell _) h.cont.continuousOn
    (fun x _ => (h.pos x).le) hu.1.continuousOn hv.1.continuousOn).trans (add_le_add hu.2 hv.2)⟩
  smul a {_ _} hu := ⟨hu.1.const_smul a, (dn_smul _ _ a _).le.trans
    (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _))⟩

theorem continuous_class {s : ℕ} {u : Ground E} (hu : u.Class s univ) :
    Continuous u.uncurry := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  rw [← tx_sp y]
  exact (hu _ (mem_univ _) _).continuousAt

structure Bridge (K P : Hy ℝ) (z : Hy ℂ) (r : ℝ) (R : Hy (V 4 → ℝ)) : Prop
    extends Fund (.poly 0 K) P z where
  huge : Huge 1 K
  rim : r ∈ Icc 0.11 0.14
  weight : Ev (Weight P R)
  bounds : ∃ C : Hy ℝ, C ≲[Budget.poly 0 K] 1 ∧
    Ev (1 ≤ C ∧ ∀ x, R x ≤ C ∧ (R x)⁻¹ ≤ C)

variable {K P : Hy ℝ} {z : Hy ℂ} {r : ℝ} {R : Hy (V 4 → ℝ)}

omit [NormedSpace ℝ E] in
theorem roughGauge_iff {B : Budget} {rel} [GRel rel B] {u : Hy (Ground E)} {a : Hy ℝ} :
    GBound rel (roughGauge P R) u a ↔
    Ev (Continuous u.uncurry) ∧ rel (dn (cell P) R u.uncurry) a := by
  constructor
  · rintro ⟨_, h, hb⟩
    refine ⟨h.mono (fun h => h.1), GRel.pre (B.of_bound (.of_abs_le ?_)) hb⟩
    exact h.mono fun h => by rw [abs_of_nonneg (dn_nonneg ..)]; exact h.2.trans (le_abs_self _)
  · rintro ⟨hc, hb⟩
    exact ⟨_, hc.mono (fun h => ⟨h, le_rfl⟩), hb⟩

omit [NormedSpace ℝ E] in
theorem price_dn {B : Budget} {F : Type} [NormedAddCommGroup F]
    {L : Hy (V 4 → ℝ)} {f : Hy (V 4 → E)} {g : Hy (V 4 → F)}
    (hR : Ev (Continuous R)) (hL : Ev (Continuous L))
    (hf : Ev (Continuous f)) (hg : Ev (Continuous g))
    {C : Hy ℝ} (hc : C ≲[B] 1)
    (h : Ev (∀ x, R x * ‖f x‖ ^ 2 ≤ C ^ 2 * (L x * ‖g x‖ ^ 2))) :
    dn (cell P) R f ≲[B] dn (cell P) L g := by
  refine B.of_at (B.abs_ok (B.bound_one.mp hc)) ?_
  filter_upwards [hR, hL, hf, hg, h] with i hR hL hf hg h
  rw [abs_of_nonneg (dn_nonneg ..), abs_of_nonneg (dn_nonneg ..)]
  exact dn_le_mul (compact_cell _) hR.continuousOn hL.continuousOn
    hf.continuousOn hg.continuousOn (abs_nonneg _) fun x _ => by rw [sq_abs]; exact h x

namespace Bridge

variable (b : Bridge K P z r R)
include b

theorem valid : EvValid (roughGauge (E := E) P R) :=
  filter_all _ => roughGauge_valid ¡(b.weight)

theorem cont : Ev (Continuous R) := b.weight.mono fun h => h.cont

omit [NormedSpace ℝ E] in
theorem dn_same {f : Hy (V 4 → E)} (hf : Ev (Continuous f)) :
    dn (cell P) R f ≐[Budget.poly 0 K] dn (cell P) 1 f := by
  obtain ⟨C, hc, h⟩ := b.bounds
  have ho : Ev (Continuous (1 : V 4 → ℝ)) := .of_forall continuous_const
  refine ⟨price_dn b.cont ho hf hf hc ?_, price_dn ho b.cont hf hf hc ?_⟩
  · filter_upwards [h] with i h x
    rw [Pi.one_apply, one_mul]
    exact mul_le_mul_of_nonneg_right ((h.2 x).1.trans (le_self_pow₀ h.1 (by decide))) (sq_nonneg _)
  · filter_upwards [h, b.weight] with i h w x
    rw [Pi.one_apply, ← mul_assoc]
    have : 1 / R x ≤ C ^ 2 := by
      rw [one_div]
      exact (h.2 x).2.trans (le_self_pow₀ h.1 (by decide))
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (w.pos x)).mp this) (sq_nonneg _)

theorem inv : Bridge K P z r (fun x => (R x)⁻¹) where
  toFund := b.toFund
  huge := b.huge
  rim := b.rim
  weight := by
    filter_upwards [b.weight] with i w
    exact ⟨w.cont.inv₀ (fun x => (w.pos x).ne'), fun x => inv_pos.mpr (w.pos x),
      fun t ht x k => congrArg Inv.inv (w.per t ht x k),
      fun t => funext fun x => congrArg Inv.inv (congrFun (w.time t) x)⟩
  bounds := by
    obtain ⟨C, hc, h⟩ := b.bounds
    exact ⟨C, hc, h.mono fun h => by simpa [and_comm]⟩

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [ShapeAPI]
    {rel} [GRel rel (Budget.poly 0 K)] {u : Hy (Ground E)} {s : ℕ} {a : Hy ℝ}

theorem continuous (hu : Ev ((shaped P z r s).mem u)) :
    Ev (Continuous u.uncurry) :=
  (b.shape_cd (hu.mono fun h => (shaped_mem.mp h).2)).mono fun h => continuous_class h

theorem rough_iff (hu : Ev ((shaped P z r s).mem u)) :
    GBound rel (roughGauge P R) u a ↔ GBound rel (shaped P z r 0) u a := by
  have hc := b.continuous hu
  have hl : Ev ((shape P z 0).mem u) := hu.mono fun h =>
    (shaped_mem.mp (shaped_mem_lower h (Nat.zero_le _))).2
  have hb := hu.mono fun h => (shaped_mem.mp h).1
  rw [roughGauge_iff]
  exact ⟨fun hd => ((b.dn_iff hl).mp (GRel.pre (b.dn_same hc).2 hd.2)).to_shaped hb,
    fun hs => ⟨hc, GRel.pre (b.dn_same hc).1 ((b.dn_iff hl).mpr hs.from_shaped)⟩⟩

theorem rough (hu : GBound rel (shaped P z r s) u a) :
    GBound rel (roughGauge P R) u a :=
  (b.rough_iff hu.mem).mpr (hu.shaped_lower (Nat.zero_le _))

theorem state_price (hu : Ev ((shaped P z r 1).mem u)) (h1 : Ev (u.Class 1 univ))
    (hx : xn (cell P) R u.uncurry ≲[Budget.poly 0 K] 1)
    (hz : zn (cell P) R u.uncurry ≲[Budget.poly 0 K] 1) :
    u ≲g[Budget.poly 0 K, shaped P z r 1] 1 := by
  have hd := (b.inv.rough_iff hu).mp (roughGauge_iff.mpr ⟨b.continuous hu, hx⟩)
  have hm (i : Fin 4) : Ev ((shape P z 0).mem (curry (pd i u.uncurry))) := by
    obtain ⟨a, ha⟩ := ev_exists.mp hu
    exact (b.cost.deriv (GBound.from_shaped (.of_ball ha)) h1 i).mem
  have hc (i : Fin 4) : Ev (Continuous (pd i u.uncurry)) :=
    (b.shape_cd (hm i)).mono fun h => by simpa using continuous_class h
  have hg : Ev (Continuous (grad u.uncurry)) :=
    filter_all _ => continuous_pi (¡(pile_ev hc))
  refine (b.cost.of_deriv hd.from_shaped h1 ?_).to_shaped hd.shaped_ball
  intro i
  refine (b.dn_iff (hm i)).mp ?_
  simp only [uncurry_curry]
  have ho : Ev (Continuous (1 : V 4 → ℝ)) := .of_forall continuous_const
  refine (price_dn ho ho (hc i) hg (.refl _) ?_).trans ((b.inv.dn_same hg).2.trans ?_)
  · exact .of_forall fun x => by
      simp only [Pi.one_apply, one_pow, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (grad u.uncurry x) i) _
  · refine GRel.pre ((Budget.poly 0 K).of_bound (.of_abs_le (.of_forall ?_))) hz
    intro
    rw [abs_of_nonneg (dn_nonneg ..), abs_of_nonneg (zn_nonneg ..)]
    exact le_add_of_nonneg_right (xn_nonneg ..)

/-- Approximate while staying in the rough test ball. -/
theorem test_smooth (hs : 3 ≤ s) (hu : Ev ((shaped P z r s).mem u))
    (hd : Ev (roughGauge P R u 1)) :
    ∃ g : Hy (Ground E),
      Ev ((shaped P z r s).mem g) ∧ Ev (roughGauge P R g 1) ∧
      Ev (ContDiff ℝ ∞ g.uncurry) ∧ u - g ≺₀g[roughGauge P R] 1 := by
  obtain ⟨a, ha, ha'⟩ := (Budget.poly 0 K).exists_eps
  have : Ev (∃ v, (shaped P z r s).mem v ∧ ContDiff ℝ ∞ v.uncurry ∧
      shaped P z r s (v - u) a) := by
    filter_upwards [hu, ha', b.pos, b.ne] with i h ha hp hz
    obtain ⟨w, hw, hw'⟩ := shaped_approx hp hz b.rim hs h
    obtain ⟨n, hn⟩ := (hw a ha).exists
    exact ⟨_, (hw' n).1, (hw' n).2, hn⟩
  obtain ⟨v, hv⟩ := ev_exists.mp this
  obtain ⟨hm, hc, he⟩ := (ev_and.trans (and_congr_right fun _ => ev_and)).mp hv
  have small : u - v ≺₀g[roughGauge P R] 1 := by
    simpa using b.valid.neg ((b.rough (s := s) ⟨a, he, ha.little⟩).little_mono (Budget.base_le _))
  obtain ⟨m, hv', hm'⟩ := small
  let g : Hy (Ground E) := (1 + m)⁻¹ • v
  have pos : Ev (0 < 1 + m) :=
    filter_all _ => add_pos_of_pos_of_nonneg one_pos ((¡(b.valid (E := E))).nonneg ¡hv')
  have hg : Ev (roughGauge P R g 1) := by
    filter_upwards [hd, hv', pos, (b.valid (E := E)).ev] with i hd hv hp hb
    simpa only [abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne', sub_sub_cancel]
      using hb.smul (1 + m)⁻¹ (hb.sub hd hv)
  refine ⟨g, hm.mono (fun h => shaped_valid.smul_mem _ h), hg,
    hc.mono (fun h => h.const_smul _), ?_⟩
  have hmg : m • g ≺₀g[roughGauge P R] 1 := by
    simpa using b.valid.smul_left hm' (.of_ball hg)
  refine (b.valid.add ⟨_, hv', hm'⟩ hmg).congr ?_
  filter_upwards [pos] with i hp
  rw [show v = (1 + m) • g from (smul_inv_smul₀ hp.ne' v).symm, add_smul, one_smul]
  abel

end Bridge

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-! ## Each bearing is tame -/

private theorem make_inverse {P r : ℝ} {z : ℂ} {s : ℕ} {t : Ground E → Ground E} {C : ℝ}
    (h : Win P z r (s + 1) t C) (hl : GLin (shaped P z r (s + 1)) t)
    (hs : (shaped (E := E) P z r (s + 1)).Separated) :
    ∃ U, GLin (shaped P z r s) U ∧
      (∀ y, (shaped P z r s).mem y → (shaped P z r (s + 1)).mem (U y) ∧ t (U y) = y) ∧
      (∀ u, (shaped P z r (s + 1)).mem u → (shaped P z r s).mem (t u) → U (t u) = u) := by
  have unique {u v} (hu : (shaped P z r (s + 1)).mem u) (hv : (shaped P z r (s + 1)).mem v)
      (e : t u = t v) : u = v := by
    have eqn : t (u - v) = 0 := by rw [hl.sub shaped_valid hu hv, e, sub_self]
    have he := h.estimate (u - v) (shaped_valid.sub_mem hu hv)
    rw [eqn] at he
    exact sub_eq_zero.mp (hs (by
      simpa using he shaped_valid.zero_mem s (Nat.lt_succ_self _) 0 shaped_valid.zero))
  classical
  choose! U hu he using h.ex
  have hU (y) (hy) := And.intro (hu y hy) (he y hy)
  refine ⟨U, ⟨?_, ?_⟩, hU, fun u hu ht => unique (hU _ ht).1 hu (hU _ ht).2⟩
  · intro y v hy hv
    apply unique (hu _ (shaped_valid.add_mem hy hv)) (shaped_valid.add_mem (hu _ hy) (hu _ hv))
    rw [he _ (shaped_valid.add_mem hy hv), hl.add (hu _ hy) (hu _ hv), he _ hy, he _ hv]
  · intro a y hy
    apply unique (hu _ (shaped_valid.smul_mem a hy)) (shaped_valid.smul_mem a (hu _ hy))
    rw [he _ (shaped_valid.smul_mem a hy), hl.smul a (hu _ hy), he _ hy]

variable [FiniteDimensional ℝ E] [ShapeAPI]

theorem Bridge.tame (b : Bridge K P z r R)
    {op : Hy (Ground E → Ground E)} (h : Bearing K P z r op)
    {s : ℕ} (hs : 100000000 ≤ s + 1) :
    Tame (.poly 0 K) s (shaped P z r) (roughGauge P R) op where
  valid _ := shaped_evValid
  lower h hu := hu.shaped_lower h
  complete := b.toFund.complete (by omega)
  sep := b.shaped_sep
  d_valid := b.valid
  cost hu := b.rough hu
  cheap hu hd := (b.rough_iff hu).mp hd
  linear := (h.win _ hs).1
  resolvent := by
    obtain ⟨_, t, C, hC, hl, hw, hg⟩ := h.win _ hs
    have hu := filter_all _ => make_inverse ¡hw ¡hl ¡(b.shaped_sep)
    obtain ⟨U, hU⟩ := ev_exists.mp hu
    refine ⟨U, hU.mono (fun h => h.1), ?_, ?_⟩
    · intro j y a hj hy ha
      obtain ⟨d, hd, hd'⟩ := ha
      have pair := filter_all _ => (¡hU).2.1 _ ¡hy
      obtain ⟨hm, he⟩ := ev_and.mp pair
      have hv : U y ≲g[Budget.poly 0 K, shaped P z r (j + 1)] a := by
        refine ⟨C * d, ?_, by simpa using hC.mul hd'⟩
        filter_upwards [hy, hm, he, hw, hd] with i hy hm he hw hd
        have := hw.estimate _ hm
        rw [he] at this
        exact this hy _ (by omega) _ hd
      have v := hg (j + 1) (by omega) (by omega) _ _ hm hv
      refine ⟨hv, (shaped_evValid.neg v).congr (he.mono fun he => ?_)⟩
      rw [neg_sub, he]
    · intro u hm ha hp hp'
      have ht : Ev ((shaped P z r s).mem (t u)) := by
        obtain ⟨d, hd⟩ := ev_exists.mp hm
        have hg' := hg (s + 1) (by omega) le_rfl _ _ hm (.of_ball hd)
        filter_upwards [hp, (hg'.shaped_lower (show s ≤ s + 1 by omega)).mem] with i hp hd
        simpa using shaped_valid.sub_mem hp hd
      refine ⟨_, ht, ?_, (filter_all _ => (¡hU).2.2 _ ¡hm ¡ht)⟩
      simpa using shaped_evValid.sub hp'
        ((hg 1 le_rfl (by omega) _ _ hm ha).shaped_lower (by omega))

/-- Upgrade negligible errors from values if all higher orders are affordable. -/
theorem Fund.improve {B} (b : Fund B P z)
    {u : Hy (Ground E)} (hu : ∀ s : ℕ, u ≲g[B, shaped P z r s] 1)
    (he : ∀ (t : Hy ℝ) (x : Hy (V 3)), Ev (t ∈ Icc 0 P) → ‖u t x‖ ≺₀[B] 1)
    (s : ℕ) : u ≺₀g[B, shaped P z r s] 1 := by
  have hm := (hu 0).from_shaped.mem
  suffices u ≺₀g[B, shape P z 0] 1 from
    (this.shape_middle (hu (2 * s)).from_shaped).to_shaped (hu s).shaped_ball
  refine b.cost.of_iso ?_ (b.shape_turn hm) (b.shape_per hm) (b.shape_cd hm)
  obtain ⟨a, ha, ha', ha''⟩ := GRel.uniform (fun y : V 4 => y 0 ∈ Icc 0 P)
    (fun y => ‖u.uncurry y‖) (fun _ => 1) fun y hy => he (y 0) (sp y) hy
  refine ⟨a, ?_, ha⟩
  filter_upwards [ha', ha''] with i hp he
  refine Gauge.cube_zero_iff.mpr ⟨hp.le, fun x hx => ?_⟩
  simpa [Gauge.ofNorm] using he x hx

open WJ

variable {I : Type} [Fintype I] {L : Hy (Ground (LC I ℝ))}
    {op : Hy (Ground (I → ℂ) → Ground (I → ℂ))}
    {u : Hy (Ground (I → ℂ))}

theorem Fund.shape_player {B} (b : Fund B P z) (hu : Player r P z u) (s : ℕ) :
    Ev ((shaped P z r s).mem u) :=
  filter_all _ => shaped_mem.mpr
    ⟨¡(hu.ball), (¡(b.rules)).mem ¡(hu.twist) ¡(hu.per) ¡(hu.cd s)⟩

theorem Fund.pack {B rel} [GRel rel B] (b : Fund B P z) (hu : Player r P z u)
    {a : Hy ℝ} {s : ℕ} (h : GBound rel (Iso s (Icc 0 P)) u a) :
    GBound rel (shaped P z r s) u a :=
  (b.cost.of_iso h hu.twist hu.per (hu.cd s)).to_shaped hu.ball

theorem Ticket.pack (h : Ticket K P z r u) (b : Fund (.poly 0 K) P z) (s : ℕ) :
    u ≲g[Budget.poly 0 K, shaped P z r s] 1 :=
  b.pack h.toPlayer ((h.slow s).mono (Budget.subpow_le_poly ..))

section
omit [ShapeAPI]

private theorem log_small (hK : Huge 1 K) {a : Hy ℝ}
    (ha : Ev (0 ≤ a ∧ a ≤ (Real.log K)⁻¹)) :
    a ≺[Budget.level 1] 1 ∧ a ≺₀[Budget.base] 1 := by
  have h : a ≺[Budget.level 1] 1 := by
    refine Budget.infinitesimal_level_iff.mpr fun ε he hp => ?_
    filter_upwards [ha, hK.log.pos, hK.log ε⁻¹ (by ustd [he]), hp] with i ha hl he hp
    rw [abs_of_nonneg ha.1]
    exact ha.2.trans_lt ((inv_lt_comm₀ hl hp).mpr he)
  exact ⟨h, .inr fun hb => h (hb.mono (Budget.base_le _))⟩

/-- High-order image of a seal. -/
theorem Seal.maps (h : Seal K P z r op) (hu : ∀ s : ℕ, Ev ((shaped P z r s).mem u))
    (s : ℕ) : Ev ((shaped P z r s).mem (op u)) := by
  let j := max 100000000 (s + 2)
  filter_upwards [(h.runs j (le_max_left ..)).maps, hu j] with i hm hu
  exact shaped_mem_lower (hm _ hu) (by unfold j; omega)

theorem Seal.bound (h : Seal K P z r op)
    (hu : ∀ s : ℕ, u ≲g[Budget.poly 0 K, shaped P z r s] 1)
    (s : ℕ) : op u ≲g[Budget.poly 0 K, shaped P z r s] 1 := by
  let j := max 100000000 (s + 2)
  exact ((h.runs j (le_max_left ..)).bound (hu j)).shaped_lower (by unfold j; omega)

end

/-- Energy approximation: up to infinitesimal weighted force errors,
rough resolution leaves just a smooth request. We allow replacing the
operator by one with the same effect on the rough trials (`hush`). -/
theorem Bridge.request (b : Bridge K P z r R)
    (hw : Seal K P z r (wcC L))
    (hr : Rough K P z r R L)
    (maps : ∀ x : Hy (Ground (I → ℂ)), (∀ s : ℕ, Ev ((shaped P z r s).mem x)) →
      ∀ s : ℕ, Ev ((shaped P z r s).mem (op x)))
    (hush : ∀ x : Hy (Ground (I → ℂ)), (∀ s : ℕ, Ev ((shaped P z r s).mem x)) →
      xn (cell P) R x.uncurry ≺[Budget.level 1] 1 →
      dn (cell P) R (op x - wcC L x).uncurry ≺₀[Budget.base] 1)
    {s : ℕ} (hs : 3 ≤ s) {f : Hy (Ground (I → ℂ))}
    (hf : Ev ((shaped P z r s).mem f)) (hd : Ev (roughGauge P R f 1)) :
    ∃ u S : Hy (Ground (I → ℂ)), Ev ((shaped P z r (s + 1)).mem u) ∧
      u ≲g[Budget.poly 0 K, shaped P z r 1] 1 ∧ Ev ((shaped P z r s).mem (op u)) ∧
      Ticket K P z r S ∧ f - (op u + S) ≺₀g[roughGauge P R] 1 := by
  obtain ⟨g, hg, hg', hc, he⟩ := b.test_smooth hs hf hd
  have hg0 := hg.mono fun h => (shaped_mem.mp h).2
  have hgP : Player r P z g :=
    ⟨fun k => hc.mono fun h _ _ _ => (h.of_le (by exact_mod_cast le_top)).contDiffAt,
      b.shape_per hg0, b.shape_turn hg0, hg.mono fun h => (shaped_mem.mp h).1⟩
  obtain ⟨u, S, hu, hS, hSm, hSc, hz, hz'⟩ := hr g hgP (hg'.mono fun h => h.2)
  obtain ⟨hx, hx'⟩ := log_small b.huge (a := xn (cell P) R u.uncurry) (hz'.mono fun h =>
    ⟨xn_nonneg .., (le_add_of_nonneg_right (dn_nonneg ..)).trans h⟩)
  have hm := b.shape_player hu
  have hp := b.state_price (hm 1) (hu.cd 1) ((GRel.bound hx').mono (Budget.base_le _)) hz
  have hop := maps u hm s
  have hw := hw.maps hm s
  refine ⟨u, S, hm _, hp, hop, ⟨hS, hSm, hSc⟩, ?_⟩
  have h₁ : op u - wcC L u ≺₀g[roughGauge P R] 1 :=
    roughGauge_iff.mpr ⟨b.continuous (s := s) (filter_all _ => shaped_valid.sub_mem ¡hop ¡hw),
      hush u hm hx⟩
  have h₂ : wcC L u + S - g ≺₀g[roughGauge P R] 1 :=
    roughGauge_iff.mpr ⟨b.continuous (s := s) (filter_all _ => shaped_valid.sub_mem
      (shaped_valid.add_mem ¡hw ¡(b.shape_player hS s)) ¡hg),
      (log_small b.huge (hz'.mono fun h =>
        ⟨dn_nonneg .., (le_add_of_nonneg_left (xn_nonneg ..)).trans h⟩)).2⟩
  exact (b.valid.sub he (b.valid.add h₁ h₂)).congr (.of_forall (by intro; abel))

end

section
open Ultra Storm Ground WJ

/-! ## The pinned inversion -/

variable {I : Type} [Fintype I]

theorem shaped_csmul {P : ℝ} {z : ℂ} {r : ℝ} {s : ℕ} {u : Ground (I → ℂ)} {a : ℝ}
    (hu : shaped P z r s u a) (α : ℂ) :
    shaped P z r s (α • u) (‖α‖ * a) := by
  let L : (I → ℂ) →L[ℂ] (I → ℂ) := ContinuousLinearMap.lsmul ℂ ℂ α
  have hL : ‖L‖ ≤ ‖α‖ :=
    L.opNorm_le_bound (norm_nonneg _) fun x => (norm_smul α x).le
  exact ⟨hu.1.smul α, shape_valid.mono (shape_clm hu.2 L)
    (mul_le_mul_of_nonneg_right hL (shaped_valid.nonneg hu))⟩

/-- Prepared to peel, even if the WKB resolutions are at a
(negligibly) different metric. -/
structure PinStep (K P : Hy ℝ) (z : Hy ℂ) (r : ℝ) (R : Hy (V 4 → ℝ))
    (L L' : Hy (Ground (LC I ℝ))) (active : Bool)
    (col : Hy (Ground (I → ℂ))) (ψ : Hy (Ground (I → ℝ))) : Prop
    extends SoftPin K P z r L active col ψ where
  bridge : Bridge K P z r R
  rough : Rough K P z r R L'
  protectedOp : Seal K P z r (wcC L')
  close : SealNear K P z r (wcC L') (wcC L)
  leading : Bearing K P z r (wcC L')

namespace PinStep

/- When active, `rod` is the actuator and we report the observation.
When inactive, there is a dummy scalar control which we allow to affect
the observation (and nothing else). -/

private def latch (active : Bool) (α : ℂ) := if active then 0 else α
private def rod (col : Ground (I → ℂ)) (α : ℂ) : Ground (I → ℂ) := -(α • col)

private theorem cv : EvValid (Gauge.ofNorm (E := ℂ)) :=
  .of_forall Gauge.ofNorm_valid

variable [ShapeAPI] {K P : Hy ℝ} {z : Hy ℂ} {r : ℝ} {R : Hy (V 4 → ℝ)}
    {L L' : Hy (Ground (LC I ℝ))} {active : Bool}
    {col : Hy (Ground (I → ℂ))} {ψ : Hy (Ground (I → ℝ))}
    (h : PinStep K P z r R L L' active col ψ)
    {u f : Hy (Ground (I → ℂ))} {α w : Hy ℂ} {s : ℕ}

include h

private theorem move (s : ℕ) :
    Runs (.poly 0 K) Gauge.ofNorm (shaped P z r s) (rod col) where
  linear := .of_forall
    { add := by intros; simp [rod, add_smul, add_comm]
      smul := by intros; simp only [rod, smul_neg, smul_assoc] }
  bound {x a} hx := by
    obtain ⟨c, hc, hc'⟩ := h.bridge.pack h.player (h.bound s)
    refine shaped_evValid.neg ⟨_, hc.mono (fun h => shaped_csmul h x), ?_⟩
    simpa using (gbound_ofNorm_iff.mp hx).mul hc'

private theorem read {a : Hy ℝ} (hu : u ≲g[Budget.poly 0 K, shaped P z r s] a) :
    Cold.read P ψ u ≲g[Budget.poly 0 K, Gauge.ofNorm] a := by
  obtain ⟨A, hA, hA', hb⟩ := GRel.uniform (fun x => x ∈ cell P)
    (fun x => ‖ψ.uncurry x‖) (fun _ => 1) h.cost
  have hc : √P * Fintype.card I * A ≲[Budget.poly 0 K] 1 := by
    have hp : √P ≲[Budget.poly 0 K] 1 := by
      simp only [Real.sqrt_eq_rpow]
      simpa using GRel.rpow_pos h.bridge.upper (θ := 1 / 2) (by norm_num)
        (h.bridge.pos.mono fun h => h.le)
    have hi : Fintype.card I ≲[Budget.poly 0 K] 1 :=
      (Budget.bound_one _).mpr (Budget.const ..)
    simpa using (hp.mul hi).mul hA
  have hm := (hu.shaped_lower (Nat.zero_le _)).from_shaped
  have hd := (h.bridge.dn_iff hm.mem).mpr hm
  refine gbound_ofNorm_iff.mpr (GRel.pre ((Budget.poly 0 K).of_at
    ((Budget.bound_one _).mp hc) ?_) hd)
  filter_upwards [h.bridge.pos, h.cont, h.bridge.continuous hu.mem, hA', hb]
    with i hp hψ hu ha hb
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (dn_nonneg ..)]
  exact Cold.read_dn hp.le hψ hu.continuousOn ha.le (fun x hx => by simpa using hb x hx)

omit h [ShapeAPI] in
private theorem latched :
    Runs (.poly 0 K) Gauge.ofNorm Gauge.ofNorm (latch active) where
  linear := .of_forall
    { add := by intros; cases active <;> simp [latch]
      smul := by intros; cases active <;> simp [latch] }
  bound hx := by cases active; exact hx; exact cv.zero

variable (hs : 100000000 ≤ s)
include hs

private theorem engine :
    Engine (.poly 0 K) s (shaped P z r) Gauge.ofNorm Gauge.ofNorm (roughGauge P R)
      (wcC L') (rod col) (Cold.read P ψ) (latch active) where
  toTame := h.bridge.tame h.leading (by omega)
  c_valid := cv
  c_complete := .of_forall (Gauge.ofNorm_valid.complete_of_compact (fun a => by
    simpa [Metric.closedBall, Gauge.ofNorm] using isCompact_closedBall (0 : ℂ) a))
  e_valid := cv
  e_sep := .of_forall fun h => norm_le_zero_iff.mp h
  act := h.move s
  observe := by
    filter_upwards [h.bridge.rules (E := I → ℂ), h.cont] with i hr hc
    exact ⟨fun hx hy => Cold.read_add hc
      (continuous_class (hr.cd (shaped_mem.mp hx).2)).continuousOn
      (continuous_class (hr.cd (shaped_mem.mp hy).2)).continuousOn,
      fun a u _ => by simpa using Cold.read_smul P ψ (a:ℂ) u⟩
  read _ hu := h.read hu
  aux := latched

omit hs in
private theorem trial (q : ReplyPin K P z r L active col ψ f w α u) (j : ℕ) :
    u ≲g[Budget.poly 0 K, shaped P z r j] 1 :=
  h.bridge.pack q.toPlayer (q.bound j)

omit hs in
private theorem precise (hf : Ticket K P z r f)
    (q : ReplyPin K P z r L active col ψ f w α u) (j : ℕ) :
    f - (wcC L' u + rod col α) ≺₀g[Budget.poly 0 K, shaped P z r j] 1 := by
  have hu := h.trial q
  have close := h.close.near hu
  have hr (n : ℕ) : wcC L u - f + rod col α ≲g[Budget.poly 0 K, shaped P z r n] 1 := by
    refine shaped_evValid.add (shaped_evValid.sub ?_ (hf.pack h.bridge.toFund n))
      ((h.move n).bound (gbound_ofNorm_iff.mpr q.cheap))
    simpa using shaped_evValid.sub (h.protectedOp.bound hu n) (close n).bound
  have hr' := h.bridge.improve hr (by simpa [rod, sub_eq_add_neg] using q.residual) j
  exact (shaped_evValid.neg (shaped_evValid.add hr' (close j))).congr
    (.of_forall (by intro; abel))

omit hs in
private theorem actuator (q : ReplyPin K P z r L active col ψ f w α u)
    (hw : w ≲g[Budget.poly 0 K, Gauge.ofNorm] 1) :
    ∃ v : Hy ℂ,
      v ≲g[Budget.poly 0 K, Gauge.ofNorm] 1 ∧ Ev (rod col v = rod col α) ∧
      w - (Cold.read P ψ u + latch active v) ≺₀g[Budget.poly 0 K, Gauge.ofNorm] 1 := by
  cases active
  · refine ⟨_, cv.sub hw (h.read (h.trial q 0)), ?_, ?_⟩
    · exact (h.blank rfl).mono fun he => by simp [rod, he]
    · simp only [latch, Bool.false_eq_true, ↓reduceIte, add_sub_cancel, sub_self]
      exact cv.zero
  · refine ⟨α, gbound_ofNorm_iff.mpr q.cheap, .of_forall rfl, ?_⟩
    exact gbound_ofNorm_iff.mpr (by simpa [latch, norm_sub_rev] using q.read rfl)

/-- Scaled requests when the readout goal might be large. Use a *precise*
residual here (not just infinitesimal), so can afford any power. -/
private theorem soft_scale (hf : Ticket K P z r f) (hw : Ev (‖w‖ ≤ 1))
    {c : Hy ℝ} (hc : c ≲[Budget.poly 0 K] 1) :
    (h.engine hs).Matched (c • f) (c • w) := by
  obtain ⟨α, u, q⟩ := h.reply f w hf hw
  obtain ⟨v, hv, he, hread⟩ := h.actuator q (.of_ball hw)
  have hu := (h.trial q (s + 1)).mem
  have hc' (j : ℕ) : c • u ≲g[Budget.poly 0 K, shaped P z r j] 1 := by
    simpa using shaped_evValid.smul hc (h.trial q j)
  refine ⟨c • u, c • v, (hc' _).mem, hc' _, (h.protectedOp.bound hc' _).mem,
    by simpa using cv.smul hc hv, ?_, ?_⟩
  · have hr := h.bridge.rough (h.precise hf q s)
    have hm := h.bridge.valid.smul hc hr
    simp only [mul_one] at hm
    refine (hm.little_mono (Budget.base_le _)).congr ?_
    filter_upwards [(h.engine hs).linear, (h.engine hs).act.linear, he, hu, hv.mem]
      with i hl hr he hu hv
    rw [hl.smul c hu, hr.smul c hv, he, smul_sub, smul_add]
  · have hm := cv.smul hc hread
    simp only [mul_one] at hm
    refine hm.congr ?_
    filter_upwards [(h.engine hs).observe, (h.engine hs).aux.linear, hu, hv.mem]
      with i hl hr hu hv
    rw [hl.smul c hu, hr.smul c hv, smul_sub, smul_add]

private theorem soft (hf : Ticket K P z r f)
    (hw : w ≲g[Budget.poly 0 K, Gauge.ofNorm] 1) : (h.engine hs).Matched f w := by
  -- Use the scaled solution on force zero to achieve the desired readout.
  have first := h.soft_scale hs hf (w := 0) (.of_forall (by simp)) (.refl _)
  have hc : ‖w‖ + 1 ≲[Budget.poly 0 K] 1 := GRel.add (gbound_ofNorm_iff.mp hw) (.refl _)
  have ht : Ev (‖(‖w‖ + 1)⁻¹ • w‖ ≤ 1) := by
    refine .of_forall ?_
    intro
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    simp
  have second := h.soft_scale hs .zero ht hc
  have id (x : ℂ) : (‖x‖ + 1) • (‖x‖ + 1)⁻¹ • x = x := smul_inv_smul₀ (by positivity) _
  simpa only [id, one_smul, smul_zero, add_zero, zero_add]
    using first.add second

private theorem energy (f : Hy (Ground (I → ℂ))) (hf : Ev ((shaped P z r s).mem f))
    (hd : Ev (roughGauge P R f 1)) :
    (h.engine hs).Matched f 0 := by
  have hr := h.bridge.request h.protectedOp h.rough (fun _ => h.protectedOp.maps)
    (by
      intros
      simp only [sub_self, dn, uncurry, Pi.zero_apply, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        MeasureTheory.integral_zero, Real.sqrt_zero]
      exact GRel.zero)
    (by omega) hf hd
  obtain ⟨u, S, hu, hu', hp, hS, hf'⟩ := hr
  have sol := ((h.engine hs).state hu hu' hp).add (h.soft hs hS (cv.neg (h.read hu')))
  refine sol.transfer hf' (cv.zero.congr (.of_forall (by simp)))

private theorem solve {rel} [GRel rel (Budget.poly 0 K)] {a : Hy ℝ}
    (hf : GBound rel (shaped P z r s) f a) (hw : GBound rel Gauge.ofNorm w a) :
    ∃ (u : Hy (Ground (I → ℂ))) (α : Hy ℂ),
      GBound rel (shaped P z r (s + 1)) u a ∧ GBound rel Gauge.ofNorm α a ∧
      Ev (wcC L' u + rod col α = f) ∧ Ev (Cold.read P ψ u + latch active α = w) :=
  (h.engine hs).solve (h.energy hs)
    (fun _ hw => ⟨0, h.bridge.valid.zero, h.soft hs .zero hw⟩) hf hw

private theorem test (hu : Ev ((shaped P z r (s + 1)).mem u)) :
    Ev (Cold.Probe r P z 100 u ∧ op L' .off u = wcC L' u) := by
  filter_upwards [hu, h.bridge.rules (E := I → ℂ)] with i hu hr
  obtain ⟨hb, hm⟩ := shaped_mem.mp hu
  exact ⟨⟨(hr.cd hm).of_le (by omega), hr.per hm, hr.turn hm, hb⟩,
    op_off _ ((hr.cd hm).of_le (by omega))⟩

private theorem surj (ha : active = false) :
    Ev (Cold.CleanForceTest L' r P s z) := by
  refine ev_forall.mpr fun f => ev_imp.mpr fun hf => ?_
  have hm : Ev ((shaped P z r s).mem f) := by
    filter_upwards [hf, h.bridge.rules (E := I → ℂ)] with i hf hr
    exact shaped_mem.mpr ⟨hf.supp, hr.mem hf.twist hf.per hf.smooth⟩
  obtain ⟨a, hf⟩ := ev_exists.mp hm
  obtain ⟨u, α, hu, _, he, _⟩ := h.solve hs (.of_ball hf) cv.zero
  filter_upwards [he, h.test hs hu.mem, h.blank ha] with i he ht hz
  refine ⟨_, ht.1, ht.2.trans ?_⟩
  simpa [rod, hz] using he

private theorem preserve (ha : active = true) (α : Hy ℂ) (u : Hy (Ground (I → ℂ)))
    (q : ReplyPin K P z r L active col ψ 0 1 α u) :
    ∃ β : Hy ℂ, ‖β - α‖ ≺₀[Budget.poly 0 K] 1 ∧
      Ev (∃ v, Cold.Probe r P z 100 v ∧ Cold.read P ψ v = 1 ∧ op L' .off v = β • col) := by
  have hw : 1 - Cold.read P ψ u ≺₀g[Budget.poly 0 K, Gauge.ofNorm] 1 :=
    gbound_ofNorm_iff.mpr (by simpa [norm_sub_rev] using q.read ha)
  obtain ⟨v, β, hv, hβ, hf, hw⟩ := h.solve hs (h.precise .zero q s) hw
  refine ⟨β + α, by simpa using gbound_ofNorm_iff.mp hβ, ?_⟩
  have hu := h.trial q (s + 1)
  have ht := h.test hs (shaped_evValid.add hv.bound hu).mem
  filter_upwards [hv.mem, hu.mem, ht, hf, hw, (h.engine hs).linear, (h.engine hs).observe]
    with i hv hu ht hf hw hL hO
  refine ⟨_, ht.1, ?_, ?_⟩
  · simp only [latch, ha, ↓reduceIte, add_zero] at hw
    rw [hO.add hv hu, hw, sub_add_cancel]
  · rw [ht.2, hL.add hv hu, add_smul, (eq_sub_iff_add_eq).2 hf]
    unfold rod
    abel

omit hs in
theorem sharp : SharpPin K P z r L L' active col ψ where
  surj := h.surj le_rfl
  preserve := h.preserve le_rfl

end PinStep

end

/-!
## Controlled inverse by peeling on two chambers

Here we do one twist and one high regularity order at a time. Forces and
metric states are Cartesian fields paired for twist, and one pair per
orientation; we allow additional controls and additional goals.

For the peel argument itself:

* conjugate the problem to complex-valued fields on chambers;
* use rough resolution on each chamber as in the pinned solve;
* this leaves smooth requests, and we assume enough accuracy in replies
  from Cartesian trials.

That suffices to solve at high orders. See `Harness.solve`.
-/

section

open Ultra hiding Box
open EAlg Cyl Storm House Boiler
open Render (VField)

def twins {α β : Type} (f : α → β) (u : Fin 2 → α) (i : Fin 2) : β :=
  f (u i)

variable {Ctl Goal : Type} [AddCommGroup Ctl] [AddCommGroup Goal]
    [Module ℝ Ctl] [Module ℝ Goal]

local notation "W" => Fin 2 → Fabric
local notation "Y" => Ground (Ten ℂ)

/-- Hypotheses for the controlled inverse: a control drives one output
per chamber (operator `A`) as well as an auxiliary output (operator `T`).
`soft` is approximate resolution of each one-sided smooth request (to which
we associate a Cartesian force `p` on that side). -/
structure Harness (D : Desk) (B : Hy Box) (R : Bool → Hy (V 4 → ℝ)) (G : Hy Fabric)
    (z : Hy Circle) (n : ℕ) (c : Hy (Gauge Ctl)) (e : Hy (Gauge Goal))
    (A : Hy (Bool → Ctl → W)) (T : Hy (Ctl → Goal)) : Prop where
  high : 100000000 ≤ n
  c_valid : EvValid c
  c_complete : Ev c.Complete
  e_valid : EvValid e
  e_sep : Ev e.Separated
  bridge (i : Bool) : Bridge D.K D.P z 0.13 (R i)
  hud : Hud D B R G
  maps (i : Bool) : Seal D.K D.P z 0.13 (wcC (Ground.curry (Pof i G D.d)))
  rough (i : Bool) : Rough D.K D.P z 0.13 (R i) (Ground.curry (Pof i G D.d))
  state (i : Bool) (s : ℕ) (hs : 8 ≤ s) : Runs (.poly 0 D.K)
    (rooms D.p z (zone i 0.13) (s + 2))
    (rooms D.p z (zone i 0.13) s)
    (twins (B.addBand D.d G))
  act (i : Bool) : Runs (.poly 0 D.K) c (rooms D.p z (zone i 0.13) (n + 1)) (A i)
  aux : Runs (.poly 0 D.K) c e T
  extra (w : Hy Goal) : w ≲g[Budget.poly 0 D.K, e] 1 →
    ∃ v : Hy Ctl, v ≲g[Budget.poly 0 D.K, c] 1 ∧ Ev (T v = w)
  soft (b : Bool) (S : Hy Y) : Ticket D.K D.P z 0.13 S →
    ∃ (p : Hy W) (u : Hy (Bool → W)) (v : Hy Ctl),
      feed b G p - S ≺₀g[roughGauge D.P (R b)] 1 ∧
      (∀ i : Bool, u i ≲g[Budget.poly 0 D.K, rooms D.p z (zone i 0.13) (n + 3)] 1) ∧
      v ≲g[Budget.poly 0 D.K, c] 1 ∧ T v ≺₀g[Budget.poly 0 D.K, e] 1 ∧
      ∀ i : Bool, twins (B.addBand D.d G) (u i) + A i v - (if i = b then p else 0)
        ≺₀g[Budget.poly 0 D.K, rooms D.p z (zone i 0.13) (n + 1)] 1

namespace Harness

variable {D : Desk} {B : Hy Box} {R : Bool → Hy (V 4 → ℝ)} {G : Hy Fabric}
    {z : Hy Circle} {n : ℕ} {c : Hy (Gauge Ctl)} {e : Hy (Gauge Goal)}
    {A : Hy (Bool → Ctl → W)} {T : Hy (Ctl → Goal)}
    (h : Harness D B R G z n c e A T)

include h

private theorem plating (i : Bool) (s : ℕ) (hs : 8 ≤ s) :
    Runs (.poly 0 D.K) (shaped D.P z 0.13 (s + 2)) (shaped D.P z 0.13 s) (plate B D.d i G) :=
  (h.hud.feed i z s hs).forward.comp
    ((h.state i s hs).comp (h.hud.coat i z (s + 2) (by omega)).back)

private theorem old : 8 ≤ n := (by decide : 8 ≤ 100000000).trans h.high

private theorem ready : 8 ≤ n + 1 := Nat.le_succ_of_le h.old

private theorem action (i : Bool) :
    Runs (.poly 0 D.K) c (shaped D.P z 0.13 (n + 1)) (fun v => feed i G (A i v)) :=
  (h.hud.feed i z _ h.ready).forward.comp (h.act i)

variable [ShapeAPI]

private theorem engine :
    Engine (.poly 0 D.K) (n + 1) (fun s => Gauge.pi (fun _ : Bool => shaped D.P z 0.13 s))
      c e (Gauge.pi (fun i => roughGauge D.P (R i)))
      (fun u i => plate B D.d i G (u i)) (fun v i => feed i G (A i v)) (fun _ => 0) T where
  toTame := Tame.pi fun i => (h.bridge i).tame (h.hud.plating i z)
    (h.high.trans (by omega))
  c_valid := h.c_valid
  c_complete := h.c_complete
  e_valid := h.e_valid
  e_sep := h.e_sep
  observe := .of_forall ⟨by simp, by simp⟩
  read _ _ := h.e_valid.zero
  aux := h.aux
  act := {
    linear := by
      filter_upwards [pile_ev (fun i => (h.action i).linear)] with k hk
      exact ⟨fun hx hy => funext fun i => (hk i).add hx hy,
        fun a _ hx => funext fun i => (hk i).smul a hx⟩
    bound := fun hx => pile (fun _ => shaped_evValid) fun i => (h.action i).bound hx }

private theorem answer (b : Bool) (S : Hy Y) (hS : Ticket D.K D.P z 0.13 S) :
    h.engine.Matched (fun i => if i = b then S else 0) 0 := by
  obtain ⟨p, u, v, hp, hu, hv, hw, hr⟩ := h.soft b S hS
  have hj : 8 ≤ n + 3 := h.ready.trans (by omega)
  have hy (i : Bool) := (h.hud.coat i z _ hj).forward.bound (hu i)
  have hy' := pile (x := fun i => coat i G (u i)) (fun _ => shaped_evValid) fun i =>
    (hy i).shaped_lower (by omega : n + 2 ≤ n + 3)
  refine ⟨_, v, hy'.mem, h.engine.lower (by omega) hy',
    (pile (fun _ => shaped_evValid) (fun i => (h.plating i _ h.ready).bound (hy i))).mem,
    hv, ?_, by simpa using h.e_valid.neg hw⟩
  refine pile (fun i => (h.bridge i).valid) fun i => ?_
  have hf : (if i = b then S else 0) - feed i G (if i = b then p else 0)
      ≺₀g[roughGauge D.P (R i)] 1 := by
    by_cases hi : i = b
    · subst i
      simpa using (h.bridge b).valid.neg hp
    · simp only [ite_eq_right hi, map_zero, sub_zero]
      exact (h.bridge i).valid.zero
  have hb := (h.bridge i).rough ((h.hud.feed i z _ h.ready).forward.pass (hr i))
  refine ((h.bridge i).valid.sub hf (hb.little_mono (Budget.base_le _))).congr ?_
  filter_upwards [(h.hud.coat i z _ hj).left, (hu i).mem] with k hl hu
  simp only [Pi.sub_apply, Pi.add_apply, plate, hl _ hu, map_sub, map_add, sub_sub_sub_cancel_right]
  rfl

omit [ShapeAPI] in
private theorem all_maps (i : Bool) (u : Hy Y)
    (hu : ∀ s : ℕ, Ev ((shaped D.P z 0.13 s).mem u)) (s : ℕ) :
    Ev ((shaped D.P z 0.13 s).mem (plate B D.d i G u)) := by
  filter_upwards [(h.plating i _ (le_max_left 8 s)).maps, hu (max 8 s + 2)] with k hm hu
  exact shaped_mem_lower (hm _ hu) (le_max_right ..)

private theorem satisfy (S : Hy (Bool → Y))
    (hS : ∀ i : Bool, Ticket D.K D.P z 0.13 (S i)) :
    h.engine.Matched S 0 := by
  have hs := (h.answer false _ (hS false)).add (h.answer true _ (hS true))
  rw [zero_add] at hs
  exact hs.transfer (h.engine.d_valid.zero.congr
    (.of_forall (by intro; funext i; cases i <;> simp))) (by simpa using h.e_valid.zero)

private theorem energy (f : Hy (Bool → Y))
    (hf : Ev ((Gauge.pi (fun _ => shaped D.P z 0.13 (n + 1))).mem f))
    (hd : Ev (Gauge.pi (fun i => roughGauge D.P (R i)) f 1)) :
    h.engine.Matched f 0 := by
  have hs : 3 ≤ n + 1 := (by decide : 3 ≤ 8).trans h.ready
  choose u S hu hu' hp hS he using fun i : Bool =>
    (h.bridge i).request (h.maps i) (h.rough i) (h.all_maps i) (h.hud.hush i z) hs
      (ev_slot hf i) (hd.mono fun h => h.2 i)
  have hall := h.engine.state (u := fun i => u i) ?_
    (pile (fun _ => shaped_evValid) hu') ?_
  · exact (hall.add (h.satisfy _ hS)).transfer
      (pile (fun i => (h.bridge i).valid) he) (by simp; exact h.e_valid.zero)
  · exact filter_all _ => pile_mem (fun _ => shaped_valid) ¡(pile_ev hu)
  · exact filter_all _ => pile_mem (fun _ => shaped_valid) ¡(pile_ev hp)

private theorem bonus (w : Hy Goal) (hw : w ≲g[Budget.poly 0 D.K, e] 1) :
    ∃ f : Hy (Bool → Y), f ≲g[Budget.poly 0 D.K, Gauge.pi (fun i => roughGauge D.P (R i))] 1 ∧
      h.engine.Matched f w := by
  obtain ⟨v, hv, he⟩ := h.extra w hw
  exact ⟨_, h.engine.cost (h.engine.act.bound hv),
    (h.engine.control hv).transfer (by simp; exact h.engine.d_valid.zero)
      (h.e_valid.zero.congr (he.mono fun e => by rw [e, sub_self]))⟩

/-- High-order lift. Pull the state back by uncoating and verify
the equation by unfeeding at order `n` (not `n+1`: allow for
derivative loss). -/
theorem solve {f : Hy (Bool → W)} {w : Hy Goal} {a : Hy ℝ}
    (hf : ∀ i : Bool, f i ≲g[Budget.poly 0 D.K, rooms D.p z (zone i 0.13) (n + 1)] a)
    (hw : w ≲g[Budget.poly 0 D.K, e] a) :
    ∃ (u : Hy (Bool → W)) (v : Hy Ctl),
      (∀ i : Bool, u i ≲g[Budget.poly 0 D.K, rooms D.p z (zone i 0.13) (n + 2)] a) ∧
      v ≲g[Budget.poly 0 D.K, c] a ∧
      Ev (∀ i, twins (B.addBand D.d G) (u i) + A i v = f i) ∧
      Ev (T v = w) := by
  obtain ⟨x, v, hx, hv, he, he'⟩ := h.engine.solve (f := fun i => feed i G (f i)) h.energy h.bonus
    (pile (fun _ => shaped_evValid) fun i => (h.hud.feed i z _ h.ready).forward.bound (hf i)) hw
  have hu (i : Bool) := (h.hud.coat i z _ (Nat.le_succ_of_le h.ready)).back.bound (hx.slot i)
  refine ⟨fun i => uncoat i G (x i), v, hu, hv, pile_ev fun i => ?_, by simpa using he'⟩
  have hm := ((h.state i n h.old).bound (hu i)).mem
  have ha := ((h.act i).bound hv).mem
  filter_upwards [he, hm, ha, (hf i).mem,
    (h.hud.feed i z n h.old).left, (h.hud.feed i z _ h.ready).left]
    with k he hm ha hf hl hl'
  have he : feed i G (twins (B.addBand D.d G) (uncoat i G (x i))) +
      feed i G (A i v) = feed i G (f i) :=
    congrFun he i
  rw [← hl _ hm, ← hl' _ ha, ← map_add, he, hl' _ hf]

end Harness

end

/-! ## Working at a station

Weather estimates, dimensions, taking care of the two regularity scales.
`soft` dispatches WKB responses even though computed at a related metric.
Next the seam construction; then we have all responses to lift.
-/

section

open Ultra hiding Box
open EAlg Cyl Storm House Boiler
open Render (VField grav gravLin)

variable {D : Desk} {B : Hy Box} {R : Bool → Hy (V 4 → ℝ)} {G H : Hy Fabric}

namespace Station
open scoped VacuumCollapse.Extensions.Matrix

open Ultra.Budget

theorem ladder (d : D.RawOK) : level 1 ≤ subpow 0 D.K := by
  refine le_trans ?_ (d.huge.subpow_anti (Nat.zero_le _))
  rintro x ⟨c, hc, h⟩
  exact Budget.down _ (h.mono fun h => h.trans (le_abs_self _)) (hc.subpow_ok _)

theorem climb (d : D.RawOK) : level 1 ≤ poly 0 D.K :=
  (ladder d).trans (subpow_le_poly ..)

theorem stdB {x : Hy ℝ} (h : Std 1 x) : (level 1).ok x :=
  ⟨|x|, by ustd [h], .of_forall le_rfl⟩

theorem purse (d : D.RawOK) : Purse (.level 1) D.P := by
  have hp : Ev (0 < D.P) := by
    filter_upwards [d.two_le_p] with i h
    exact shift_pos (by omega)
  have h : Std 1 D.P := by unfold Desk.P; ustd [d.p_std]
  refine ⟨hp, (bound_one _).mpr (stdB h), of_at _ (stdB (x := D.P⁻¹) (by ustd [h])) ?_⟩
  filter_upwards [hp] with i hp
  rw [abs_one, abs_of_pos hp, inv_mul_cancel₀ hp.ne']

private theorem weight_inv {K : ℝ} {R : V 4 → ℝ} {A} {c δ : ℝ}
    (hK : 1 < K) (h : Reach K R A c δ) :
    1 ≤ c * K ∧ ∀ x, R x ≤ c * K ∧ (R x)⁻¹ ≤ c * K := by
  have hc := lt_of_lt_of_le zero_lt_one h.one
  have hk := zero_lt_one.trans hK
  have top := le_mul_of_one_le_right hc.le hK.le
  refine ⟨h.one.trans top, fun x => ⟨(h.bound x).trans top, ?_⟩⟩
  have hx : ‖x - x‖ < c⁻¹ := by simpa
  rcases h.patches x with hs | ⟨_, _, hs⟩
  · exact ((inv_le_comm₀ (h.pos x) hc).mpr (hs x hx)).trans top
  · rw [inv_le_iff_one_le_mul₀ (h.pos x), mul_right_comm, ← inv_le_iff_one_le_mul₀ hk]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hs x hx)

theorem bridge (d : D.RawOK) (hr : D.WeightOK R)
    {z : Hy ℂ} (hz : Ev (1 ≤ ‖z‖)) (hp : ‖z‖ ≲[poly 0 D.K] 1)
    (b : Bool) {r : ℝ} (h : r ∈ Set.Icc 0.11 0.14) :
    Bridge D.K D.P z r (R b) where
  pos := (purse d).pos
  upper := (purse d).upper.mono (climb d)
  lower := (purse d).lower.mono (climb d)
  ne := hz.mono fun h => norm_pos_iff.mp (zero_lt_one.trans_le h)
  zupper := hp
  zlower := .of_le (.of_forall zero_le_one) hz
  huge := d.huge
  rim := h
  weight := hr.weight b
  bounds := by
    obtain ⟨c, _, hc, -, h⟩ := hr.reach b
    refine ⟨c * D.K, ?_, filter_all _ => weight_inv ¡(d.huge.one_lt) ¡h⟩
    have hc' := ((bound_one _).mpr (stdB hc)).mono (climb d)
    simpa using hc'.mul (d.huge.of_level (Nat.zero_le _)).same_poly.1

theorem circle_bridge (d : D.RawOK) (hr : D.WeightOK R)
    (z : Hy Circle) (b : Bool) : Bridge D.K D.P z 0.13 (R b) :=
  bridge d hr (.of_forall (by simp)) (by simp; exact .refl _) b ⟨by norm_num, by norm_num⟩

theorem relocate {b : Bool} {z : Hy Circle} {S : Hy (Ground (Ten ℂ))}
    {h : Hy (Fin 2 → Fabric)} {c : Hy (Fin 2 → VField)} {p : Hy (Fin 2 → Fabric)}
    (hf : D.Fade (.poly 0 D.K) H G) (hn : FeedNear D H G)
    (s : ReplyCtrl D B G b z S h c p) :
    ReplyCtrl D B H b z S h c p where
  h_twists := s.h_twists
  c_twists := s.c_twists
  p_twists := s.p_twists
  h_poly := s.h_poly
  c_poly := s.c_poly
  p_poly := s.p_poly
  p_support := s.p_support
  rim := s.rim
  stress i := by
    have ha : CdNegl _ _ := hf.gravLin (s.h_poly i) (CdNegl.refl _ _)
    have hc : CdNegl _ _ := hf.cut hf.right.d (CdNegl.refl _ _) (s.c_poly i) (CdNegl.refl _ _)
    refine ((ha.add hc).add (s.stress i)).congr (.of_forall ?_)
    intro
    simp only [Box.addCut]
    abel
  close x hx := by
    have he := hn b p s.p_support s.p_poly x hx
    exact ((Tiny.strict_one he).antitone (subpow_le_poly ..)).norm_gap_trans (s.close x hx)

theorem soft [WeatherAPI] (hc : D.RawOK) (hr : D.WeightOK R) (hg : D.Gust G R)
    (s : SoftCtrl D B G) (hΔ : CdNegl D.K (H - G))
    (hn : ∀ G' : Hy Fabric, D.Gust G' R → CdNegl D.K (H - G') → FeedNear D H G')
    {b : Bool} {z : Hy Circle} {S : Hy (Ground (Ten ℂ))} (hS : Ticket D.K D.P z 0.13 S) :
    ∃ h c p, ReplyCtrl D B H b z S h c p := by
  obtain ⟨G', h, c, p, he, hc', hs⟩ := s b z S hS
  have hg' := hc.report.gust_transfer hr.cover hg he hc'
  have hΔ' := hΔ.trans hc'.symm
  exact ⟨_, _, _, relocate (hc.report.fade (hc.report.gust hg') hΔ') (hn _ hg' hΔ') hs⟩

/-! ## Support and negligible errors on pairs -/

open Render (divert)

variable {z : Hy Circle}

local notation "J" => Fin 2
local notation "X" => V 4

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def Stores (D : Desk) (z : Hy Circle) (A : Set X) (x : Hy (J → X → E)) : Prop :=
  ∀ n : ℕ, x ≲g[poly 0 D.K, rooms D.p z A n] 1

def Dust (D : Desk) (x : Hy (J → X → E)) : Prop :=
  ∀ j : J, CdNegl D.K (x j)

def Route (D : Desk) (A : Set X) (L : Hy ((X → E) → X → F)) : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ s, Works (poly 0 D.K) D.p A s n L

variable {A A' A'' : Set X} {x y : Hy (J → X → E)}
    {L : Hy ((X → E) → X → F)}

namespace Stores

theorem zero : Stores D z A (E := E) 0 :=
  fun _ => rooms_evValid.zero

theorem add (hx : Stores D z A x) (hy : Stores D z A y) : Stores D z A (x + y) :=
  fun n => rooms_evValid.add (hx n) (hy n)

theorem sub (hx : Stores D z A x) (hy : Stores D z A y) : Stores D z A (x - y) :=
  fun n => rooms_evValid.sub (hx n) (hy n)

theorem widen (hx : Stores D z A x) (h : A ⊆ A') : Stores D z A' x :=
  fun n => (hx n).rooms_widen (.of_forall fun hx => h hx)

theorem outer (hx : Stores D z A x) : Stores D z Set.univ x :=
  hx.widen (Set.subset_univ _)

theorem support (hx : Stores D z A x) (j : J) : Ev (Function.support (x j) ⊆ A) :=
  (rooms_gbound.mp (hx 0)).2.1.mono fun h => h j

theorem mk (ht : Ev (Twists D.p z x)) (hp : ∀ j : J, CdPoly D.K (x j))
    (hs : Ev (∀ j, Function.support (x j) ⊆ A)) : Stores D z A x :=
  fun n => rooms_gbound.mpr ⟨ht, hs, fun j => (hp j n).cd_loc⟩

theorem full (ht : Ev (Twists D.p z x)) (hp : ∀ j : J, CdPoly D.K (x j)) :
    Stores D z Set.univ x :=
  mk ht hp (.of_forall fun _ => Set.subset_univ _)

theorem negligible (hx : Stores D z A x) (hd : Dust D x) (n : ℕ) :
    x ≺₀g[poly 0 D.K, rooms D.p z A n] 1 :=
  let ⟨he, hs, _⟩ := rooms_gbound.mp (hx 0)
  rooms_gbound.mpr ⟨he, hs, fun j => (hd j n).cd_loc⟩

theorem cost [FiniteDimensional ℝ E] (hx : Stores D z A x) (j : J) : CdPoly D.K (x j) :=
  fun n => ((rooms_gbound.mp (hx (n + 3))).2.2 j).h4_cd le_rfl

end Stores

theorem Dust.add (hx : Dust D x) (hy : Dust D y) : Dust D (x + y) :=
  fun j => (hx j).add (hy j)

theorem Dust.sub (hx : Dust D x) (hy : Dust D y) : Dust D (x - y) :=
  fun j => (hx j).sub (hy j)

theorem Dust.congr (hx : Dust D x) (e : Ev (x = y)) : Dust D y :=
  fun j => (hx j).congr (e.mono fun e => congrFun e j)

namespace Route

variable (h : Route D A L)
include h

theorem outer : Route D Set.univ L := by
  intro n hn
  obtain ⟨s, w⟩ := h n hn
  exact ⟨_, w.univ⟩

theorem send (hx : Stores D z A x) : Stores D z A (twins L x) := by
  intro n
  obtain ⟨s, w⟩ := h (max n 4) (le_max_right ..)
  exact (w.rooms.bound (hx s)).rooms_lower (le_max_left ..)

theorem add (hx : Stores D z A' x) (hy : Stores D z A'' y) :
    Ev (twins L (x + y) = twins L x + twins L y) := by
  obtain ⟨s, w⟩ := h.outer 4 le_rfl
  filter_upwards [(w.rooms (z := z)).linear, (hx.outer s).mem, (hy.outer s).mem] with _ h hx hy
  exact h.add hx hy

theorem sub (hx : Stores D z A' x) (hy : Stores D z A'' y) :
    Ev (twins L (x - y) = twins L x - twins L y) := by
  filter_upwards [h.add (hx.outer.sub hy.outer) hy] with _ h
  rw [eq_sub_iff_add_eq, ← h, sub_add_cancel]

theorem erase [FiniteDimensional ℝ F] (d : Dust D x) : Dust D (twins L x) := by
  intro j n
  obtain ⟨s, w⟩ := h (n+4) (by omega)
  exact (w.runs.pass (d j s).cd_loc).h4_cd (by omega)

end Route

theorem separate [FiniteDimensional ℝ E] (hx : Stores D z A x) (hy : Stores D z A' y)
    (h : Dust D (x + y)) (hd : interior (A ∩ A') = ∅) : Dust D x := by
  intro j
  refine (hx.cost j).negl fun u =>
    Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) ?_) ((h j).eval u)
  filter_upwards [hx.support j, hy.support j, (hx.cost j).isCd 0, (hy.cost j).isCd 0]
    with _ hx hy cx cy
  simp only [Pi.add_apply]
  by_cases h₁ : x j u = 0
  · simp [h₁]
  by_cases h₂ : y j u = 0
  · simp [h₂]
  have hu : u ≠ 0 := fun he => h₁ (by rw [he, cx.at_zero])
  have hm : u ∈ interior (A ∩ A') := mem_interior_iff_mem_nhds.mpr (Filter.inter_mem
    (((cx.contDiffAt hu).continuousAt.eventually_ne h₁).mono fun _ h => hx h)
    (((cy.contDiffAt hu).continuousAt.eventually_ne h₂).mono fun _ h => hy h))
  simp [hd] at hm

end

/-! ## Shifted seam -/

def lip (b i : Bool) : ℝ := if i = b then 0.13 else 0.125 ^ 2 / 0.13

abbrev sector (b i : Bool) := zone i (lip b i)

theorem sector_sub (b i : Bool) : sector b i ⊆ wing i :=
  Set.image_mono fun _ h => LE.le.trans h (show lip b i ≤ 0.13 by unfold lip; split <;> norm_num)

open Filter Topology in
theorem apart (b : Bool) : interior (sector b false ∩ sector b true) = ∅ := by
  have hl : 0 < lip b false := by unfold lip; split <;> norm_num
  have ho : lip b true ∈ Set.Icc 0.110 0.1425 := by unfold lip; split <;> constructor <;> norm_num
  have he : lip b false = 0.125 ^ 2 / lip b true := by cases b <;> norm_num [lip]
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  obtain ⟨⟨y, -, rfl⟩, h⟩ := interior_subset hx
  have hle : lip b false ≤ rad (sp y) := he ▸ (zone_other (b := false) ho).mp h
  have hct : ContinuousAt (fun r : ℝ => putAt false (r • y)) 1 :=
    ((contDiff_putAt _).continuous.comp (continuous_id.smul continuous_const)).continuousAt
  have hev := hct (mem_interior_iff_mem_nhds.mp (by simpa only [one_smul] using hx))
  obtain ⟨r, hr, hp⟩ := ((eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)).and
    (mem_nhdsWithin_of_mem_nhds hev)).exists
  change 1 < r at hr
  have hge := putAt_mem_zone.mp hp.1
  rw [sp_smul, rad_smul, abs_of_pos (zero_lt_one.trans hr)] at hge
  exact (lt_mul_of_one_lt_left (hl.trans_le hle) hr).not_ge (hge.trans hle)

structure Scene (D : Desk) (B : Hy Box) (G : Hy Fabric) : Prop where
  huge : Huge 1 D.K
  price : Price (poly 0 D.K) D.p D.d G
  amp : Amp (poly 0 D.K) D.p B
  playing : Ev (B.Playing D.p)
  vac : CdNegl D.K (grav G)

local notation "W" => J → Fabric
local notation "VF" => J → VField

theorem flick {n : ℕ} {x : Hy W} {a : Hy ℝ}
    (hx : x ≲g[poly 0 D.K, rooms D.p z overlap n] a) (i : Bool) :
    swing i x ≲g[poly 0 D.K, rooms D.p z (wing i) n] a := by
  have h := hx.rooms_widen (.of_forall fun h => overlap_sub i h)
  cases i
  · exact h
  · exact rooms_evValid.neg h

namespace Scene

variable (s : Scene D B G)

include s

theorem keen (b i : Bool) : Route D (sector b i) (B.addCut D.d G) := by
  intro n hn
  refine ⟨_, (s.price.cut hn (.of_forall (boundary_zone i (lip b i)))).add ?_⟩
  exact { s.amp.run (t := n) i (Nat.le_succ_of_le hn) with
    support := s.playing.mono fun h _ =>
      h.region (by unfold lip; split <;> constructor <;> norm_num) }

theorem depth {A : Set X} (ha : Boundary A) : Route D A (divert G) :=
  fun _ hn => ⟨_, s.price.divert hn (.of_forall ha)⟩

omit s in
theorem splice [Brick.Splice] (hk : Huge 1 D.K) {c : Hy VF} {b : Bool}
    (hc : Ev (Twists D.p z c)) (hp : ∀ j : J, CdPoly D.K (c j))
    (hr : ∀ j : J, Brick.RimNegl D.K b 0.13 (c j)) :
    ∃ d : Hy (Bool → VF), (∀ i : Bool, Stores D z (sector b i) (d i)) ∧
      Dust D (c - (d false + d true)) := by
  obtain ⟨l, r, lt, rt, ls, rs, lp, rp, he⟩ :=
    Brick.Splice.split hk D.p z b _ (Or.inr (by norm_num)) c hc hp hr
  have hl := Stores.mk lt lp ls
  have hr := Stores.mk rt rp rs
  have he : Dust D (c - (l + r)) := by simp only [← sub_sub]; exact he
  refine ⟨fun i => if i = b then l else r, ?_, ?_⟩
  · intro i
    cases b <;> cases i <;> first | exact hl | exact hr
  · cases b
    · exact he
    · exact he.congr (.of_forall (by intro; rw [add_comm]; rfl))

/-- Splice the gauge field and hence assign two shifted stresses.
These plus gravity spell out a negligible total error. -/
theorem split [Brick.Splice] {b : Bool} {S : Hy (Ground (Ten ℂ))} {h p : Hy W} {c : Hy VF}
    (r : ReplyCtrl D B G b z S h c p) :
    ∃ d : Hy (Bool → VF), ∃ y : Hy (Bool → W),
      (∀ i : Bool, Stores D z (wing i) (d i)) ∧
      (∀ i : Bool, Stores D z (sector b i) (y i)) ∧
      Dust D (twins (gravLin G) h + (y false + y true)) ∧
      Ev (∀ i, y i = twins (B.addCut D.d G) (d i) - if i = b then p else 0) := by
  obtain ⟨d, hd, he⟩ := splice s.huge r.c_twists r.c_poly r.rim
  have hc := Stores.full r.c_twists r.c_poly
  refine ⟨d, _, fun i => (hd i).widen (sector_sub ..), ?_, ?_, .of_forall fun _ => rfl⟩
  · intro i
    refine ((s.keen b i).send (hd i)).sub ?_
    by_cases hi : i = b
    · subst i
      simpa [sector, lip] using Stores.mk r.p_twists r.p_poly r.p_support
    · simp only [ite_eq_right hi]; exact Stores.zero
  · have ht : Dust D (twins (gravLin G) h + twins (B.addCut D.d G) c - p) := r.stress
    have k := s.keen b b
    apply (ht.sub (k.erase he)).congr
    filter_upwards [k.add (hd _) (hd _), k.sub hc ((hd false).outer.add (hd true).outer)]
      with _ ha hs
    rw [hs, ha]
    cases b <;> simp <;> abel

theorem mass {A : Set X} (ha : Boundary A) : Route D A (gravLin G) :=
  fun _ hn => ⟨_, s.price.gravLin hn (.of_forall ha)⟩

section

variable [DilationAPI] [Micro.TorBoxAPI] [Render.Gravity.UltraAPI] [Render.Gravity.API]

theorem bianchi {A : Set X} {x : Hy W} (hx : Stores D z A x) :
    Dust D (twins (divert G) (twins (gravLin G) x)) :=
  fun j => s.price.bianchi_negl s.vac (hx.cost j)

/-- Conservation on one side of the shifted seam: the divergences
of the two stresses must cancel. But they are separated by support. -/
theorem conserve {b : Bool} {x : Hy W} {y : Hy (Bool → W)}
    (hx : Stores D z Set.univ x) (hy : ∀ i : Bool, Stores D z (sector b i) (y i))
    (he : Dust D (twins (gravLin G) x + (y false + y true))) :
    Dust D (twins (divert G) (y false)) := by
  have k i := (s.depth (boundary_zone i (lip b i))).send (hy i)
  refine separate (k false) (k true) ?_ (apart b)
  have d := s.depth Boundary.univ
  apply ((d.erase he).sub (s.bianchi hx)).congr
  filter_upwards [d.add ((s.mass Boundary.univ).send hx)
    ((hy false).outer.add (hy true).outer), d.add (hy _) (hy _)] with _ ha ha'
  rw [ha, add_sub_cancel_left, ha']

end

/-! ## Seam exchange -/

def veil (i : Bool) (x : W) : W := fun j => paint i (x j)

omit s

theorem veil_add (i : Bool) (x y : W) : veil i (x + y) = veil i x + veil i y :=
  funext fun _ => funext fun _ => smul_add ..

variable {A : Set X} {x : Hy W}

theorem unveil (hx : Stores D z A x) : Ev (veil false x + veil true x = x) := by
  filter_upwards [pile_ev fun j => (hx.cost j).isCd 0] with _ h
  exact funext fun j => getPaint.pair (h j).at_zero

variable [DilationAPI] [Micro.TorBoxAPI]

theorem keep {T : Set X} (hx : Stores D z A x) (i : Bool) (hi : wing i ∩ A ⊆ T) :
    Stores D z T (veil i x) := by
  intro n
  have h := (getPaint.cost (n := max n 4) i).rooms_bilin (hx _) (le_max_right ..)
    (U := T) (.of_forall fun hx => hi hx) (ContinuousLinearMap.lsmul ℝ ℝ)
  simp only [mul_one] at h
  exact h.rooms_lower (le_max_left ..)

theorem hide (hx : Stores D z A x) (hd : Dust D x) (i : Bool) :
    Dust D (veil i x) := by
  intro j n
  have h := (getPaint.cost (n := n+4) i).rooms_bilin (hx.negligible hd _) (by omega)
    (.of_forall fun h => h) (ContinuousLinearMap.lsmul ℝ ℝ)
  simp only [mul_one] at h
  exact ((rooms_gbound.mp h).2.2 j).h4_cd (by omega)

/-- Exact overlap support via the partition: a single seam
exchange matching both stresses. -/
theorem stitch {m : Hy (Bool → W)} (hm : ∀ i : Bool, Stores D z (wing i) (m i))
    (he : Dust D (m false + m true)) :
    ∃ e : Hy W, Stores D z overlap e ∧ ∀ i : Bool, Dust D (m i + swing i e) := by
  refine ⟨_, (keep (hm true) false (fun _ h => h)).sub
    (keep (hm false) true (fun _ h => ⟨h.2, h.1⟩)), fun i => ?_⟩
  apply (hide ((hm false).outer.add (hm true).outer) he i).congr
  filter_upwards [unveil (hm i)] with _ h
  rw [veil_add]
  conv => rhs; lhs; rw [← h]
  cases i <;> simp only [swing_false, swing_true] <;> abel

include s

variable [PriceAPI] [Render.Gravity.UltraAPI] [Render.Gravity.API]

theorem exchange {b : Bool} {y : Hy (Bool → W)}
    (hx : Stores D z Set.univ x) (hy : ∀ i : Bool, Stores D z (sector b i) (y i))
    (he : Dust D (twins (gravLin G) x + (y false + y true))) :
    ∃ u : Hy (Bool → W), ∃ e : Hy W, (∀ i : Bool, Stores D z (wing i) (u i)) ∧
      Stores D z overlap e ∧ Dust D (twins (divert G) e) ∧
      ∀ (i : Bool) (n : ℕ), twins (gravLin G) (u i) + y i + swing i e
        ≺₀g[poly 0 D.K, rooms D.p z (wing i) n] 1 := by
  have hu i := keep hx i Set.inter_subset_left
  have hg i := (s.mass (PriceAPI.wing i)).send (hu i)
  have hm i := (hg i).add ((hy i).widen (sector_sub ..))
  obtain ⟨e, h, herr⟩ := stitch hm (he.congr (by
    filter_upwards [(s.mass Boundary.univ).add (hu false) (hu true), unveil hx] with _ ha hx
    rw [hx] at ha
    rw [ha, add_add_add_comm]))
  refine ⟨_, e, hu, h, ?_, fun i =>
    ((hm i).add (fun n => flick (h n) i)).negligible (herr i)⟩
  have d := s.depth Boundary.univ
  -- Divergence of exchange from the first side's equation.
  apply ((d.erase (herr false)).sub
    ((s.bianchi (hu false)).add (s.conserve hx hy he))).congr
  filter_upwards [d.add (hm false) h, d.add (hg false) (hy false)] with _ ha ha'
  rw [swing_false, ha, ha', add_sub_cancel_left]

/-- Seam resolution of a smooth WKB response, modulo negligible errors. -/
theorem resolve [Brick.Splice] {b : Bool} {S : Hy (Ground (Ten ℂ))}
    {h p : Hy W} {c : Hy VF} (r : ReplyCtrl D B G b z S h c p) :
    ∃ u : Hy (Bool → W), ∃ v : Hy (Bool → VF), ∃ e : Hy W,
      (∀ i : Bool, Stores D z (wing i) (u i)) ∧
      (∀ i : Bool, Stores D z (wing i) (v i)) ∧
      Stores D z overlap e ∧
      (∀ n : ℕ, twins (divert G) e ≺₀g[poly 0 D.K, rooms D.p z overlap n] 1) ∧
      ∀ (i : Bool) (n : ℕ), twins (B.addBand D.d G) (u i) +
          (twins (B.addCut D.d G) (v i) + swing i e) - (if i = b then p else 0)
          ≺₀g[poly 0 D.K, rooms D.p z (wing i) n] 1 := by
  obtain ⟨d, y, hd, hy, he, hey⟩ := s.split r
  obtain ⟨u, e, hu, he, he', herr⟩ := s.exchange (Stores.full r.h_twists r.h_poly) hy he
  have g (i : Bool) : Route D (wing i) (lin D.d G) :=
    fun _ hn => ⟨_, s.price.lin hn (wing_ev i)⟩
  have bd : Boundary overlap := (PriceAPI.wing false).inter (PriceAPI.wing true)
  refine ⟨u, _, e, hu, fun i => (hd i).sub ((g i).send (hu i)), he,
    ((s.depth bd).send he).negligible he', fun i n => (herr i n).congr ?_⟩
  filter_upwards [hey, (s.keen b i).sub (hd i) ((g i).send (hu i))] with _ hey ha
  have ha' : twins (B.addBand D.d G) (u i) = twins (gravLin G) (u i) +
      twins (B.addCut D.d G) (twins (lin D.d G) (u i)) := rfl
  rw [hey i, ha, ha']
  abel

end Scene

/-! ## Closing the harness -/

theorem cheap {E : Type} [NormedAddCommGroup E] {b : Bool} {f : Hy (Ground E)}
    (d : D.RawOK) (hr : D.WeightOK R) (hc : Ev (Continuous f.uncurry))
    (h : ∀ x : Hy X, Ev (x ∈ cell D.P) → ‖f.uncurry x‖ ≺[subpow 0 D.K] 1) :
    f ≺₀g[roughGauge D.P (R b)] 1 := by
  obtain ⟨C, hC, hC', he⟩ := GRel.uniform (R := (level 1).Little) (fun x => x ∈ cell D.P)
    (fun x => (1 + R b x) * ‖f.uncurry x‖) (fun _ => 1) (fun x hx => by
      simpa using GRel.mul_right (Budget.Bound.add (.refl _) (hr.cover b x))
        ((h x hx).antitone (ladder d)).little)
  have hs : dn (cell D.P) 1 (fun _ => (1 : ℝ)) ≲[level 1] 1 :=
    Std.level_bound (by unfold Desk.P; ustd [d.p_std])
  refine GBound.little_mono (roughGauge_iff.mpr ⟨hc, ?_⟩) (base_le (level 1))
  have hz := GRel.mul_left hC hs
  simp only [one_mul] at hz
  refine GRel.pre (.of_le (.of_forall (dn_nonneg ..)) ?_) hz
  filter_upwards [hc, hC', he, hr.weight b] with _ hc hC he w
  refine dn_le_mul (compact_cell _) w.cont.continuousOn continuousOn_const
    hc.continuousOn continuousOn_const hC.le (fun x hx => ?_)
  simp
  calc
    _ ≤ (1 + R b x)^2 * _ := by gcongr; nlinarith [w.pos x]
    _ ≤ _ := by
      rw [← mul_pow]
      exact sq_le_sq.mpr (by simpa [abs_of_pos hC] using he x hx)

/-- The controls: gauge controls in each chamber, and seam exchange. -/
abbrev Controls := (Bool → VF) × (J → Fabric)

def controls (p : ℕ) (z : Circle) (n : ℕ) : Gauge Controls :=
  (Gauge.pi fun i => rooms p z (wing i) (n + 2)).prod (rooms p z overlap (n + 1))

variable {n : ℕ}

theorem controls_snug {p : ℕ} {w : Circle} (h : 4 ≤ n) : Snug (controls p w n) :=
  (Snug.pi fun _ => rooms_snug (by omega)).prod (rooms_snug (by omega))

theorem controls_iff {x : Hy Controls} {a : Hy ℝ} :
    x ≲g[poly 0 D.K, controls D.p z n] a ↔
    (∀ i : Bool, x.1 i ≲g[poly 0 D.K, rooms D.p z (wing i) (n + 2)] a) ∧
    x.2 ≲g[poly 0 D.K, rooms D.p z overlap (n + 1)] a :=
  ((pile_valid fun _ => rooms_evValid).prod_iff rooms_evValid).trans
    (and_congr ⟨fun h => h.slot, pile (fun _ => rooms_evValid)⟩ Iff.rfl)

theorem controls_fst (i : Bool) :
    Runs (poly 0 D.K) (controls D.p z n) (rooms D.p z (wing i) (n + 2)) (fun x => x.1 i) where
  linear := .of_forall ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  bound hx := (controls_iff.mp hx).1 i

theorem controls_snd :
    Runs (poly 0 D.K) (controls D.p z n) (rooms D.p z overlap (n + 1)) Prod.snd where
  linear := .of_forall ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  bound hx := (controls_iff.mp hx).2

theorem swing_runs (i : Bool) :
    Runs (poly 0 D.K) (rooms D.p z overlap n) (rooms D.p z (wing i) n)
      (swing i (E := W)) where
  linear := .of_forall ⟨by cases i <;> simp [add_comm], by cases i <;> simp⟩
  bound hx := flick hx i

def Tidal (D : Desk) (G : Hy Fabric) : Prop :=
  ∀ s : ℕ, 5 ≤ s → ∃ L : Hy (VField →ₗ[ℝ] Fabric), Bog.Gale (poly 0 D.K) G s L

/-- All contemporaneous inputs to the peel, for a fixed metric. -/
structure Port (D : Desk) (B : Hy Box) (G : Hy Fabric) (R : Bool → Hy (X → ℝ)) :
    Prop extends Scene D B G where
  desk : D.RawOK
  weight : D.WeightOK R
  gale : Tidal D G
  hud : Hud D B R G
  maps (i : Bool) (z : Hy Circle) :
    Seal D.K D.P z 0.13 (wcC (Ground.curry (Pof i G D.d)))
  rough (i : Bool) (z : Hy Circle) :
    Rough D.K D.P z 0.13 (R i) (Ground.curry (Pof i G D.d))
  soft (i : Bool) (z : Hy Circle) (S : Hy (Ground (Ten ℂ))) :
    Ticket D.K D.P z 0.13 S → ∃ h c p, ReplyCtrl D B G i z S h c p

section

variable [PriceAPI] [DilationAPI] [Micro.TorBoxAPI] [Render.Gravity.UltraAPI] [Render.Gravity.API]
    [Brick.Splice] [ShapeAPI]

theorem Port.fit (h : Port D B G R) (hn : 100000000 ≤ n) :
    Harness D B R G z n (controls D.p z n) (rooms D.p z overlap n)
      (fun i x => twins (B.addCut D.d G) (x.1 i) + swing i x.2)
      (fun x => twins (divert G) x.2) where
  high := hn
  c_valid := .of_forall (controls_snug (by omega)).valid
  c_complete := .of_forall (controls_snug (by omega)).complete
  e_valid := rooms_evValid
  e_sep := .of_forall fun hx => rooms_sep hx
  bridge := circle_bridge h.desk h.weight z
  hud := h.hud
  maps i := h.maps i z
  rough i := h.rough i z
  state i s hs := (h.price.addBand h.amp (by omega) i).rooms
  act i := ((h.price.addCut h.amp (by omega) i).rooms.comp (controls_fst i)).add
    ((swing_runs i).comp controls_snd) rooms_evValid
  aux := (h.price.divert (by omega) overlap_ev).rooms.comp controls_snd
  extra w hw := by
    obtain ⟨L, hL⟩ := h.gale n (by omega)
    rw [← seam_overlap] at hw
    obtain ⟨he, he'⟩ := hL.rooms h.price.echo (by omega) le_rfl hw
    rw [seam_overlap] at he
    exact ⟨(0, _), controls_iff.mpr ⟨fun _ => rooms_evValid.zero, he⟩, he'.mono fun e => funext e⟩
  soft b S hS := by
    obtain ⟨x, c, p, r⟩ := h.soft b z S hS
    obtain ⟨u, v, e, hu, hv, he, he', heq⟩ := h.resolve r
    refine ⟨p, u, (v, e), cheap h.desk h.weight ?_ r.close, fun i => hu i _,
      controls_iff.mpr ⟨fun i => hv i _, he _⟩, he' _, fun i => heq i _⟩
    have hy := (h.hud.feed b z _ le_rfl).forward.bound
      (Stores.mk r.p_twists r.p_poly r.p_support 8)
    exact filter_all _ =>
      (¡((circle_bridge h.desk h.weight z b).continuous hy.mem)).sub (¡(hS.smooth)).continuous

theorem Port.prism (h : Port D B G R) : Prism (poly 0 D.K) D.p D.d G B := by
  intro n hn z f q hf hq
  obtain ⟨u, v, hu, hv, he, he'⟩ := (h.fit hn).solve hf hq
  obtain ⟨hv, hv'⟩ := controls_iff.mp hv
  refine ⟨u, v.1, v.2, hu, hv, hv', ?_, he'.mono fun h j => congrFun h j⟩
  filter_upwards [he] with _ he i j
  rw [add_assoc]
  cases i
  · exact congrFun (he false) j
  · exact congrFun (he true) j

end

/-! ## Assembly -/

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

theorem tidal [WeatherAPI] [Bog.API] (d : D.RawOK) (hg : D.Gust G R)
    (hw : Ev (Bog.SeamWitness D.raw))
    (hγ : ∀ x : Hy X, Ev (x ∈ Bog.seam) →
      ‖Bog.gamma G x - Bog.gamma D.raw x‖ ≺[level 1] 1) : Tidal D G := by
  intro s hs
  apply Bog.gale (p := D.p) (climb d) hs d.raw_std _ hγ ((d.report.gust hg).chr s)
  filter_upwards [d.two_le_p, d.echo_raw, d.good_raw, d.cd_raw 16, hw]
    with _ hp he hg hc hw
  exact ⟨by omega, he, hg, hc, hw⟩

theorem implementation
    [DilationAPI] [Micro.TorBoxAPI] [Render.Gravity.UltraAPI] [Render.Gravity.API]
    [PriceAPI] [CoreAPI] [WeatherAPI] [Boiler.SteamAPI] [Brick.Splice] [Brick.Sense]
    [Knit.API] [ShapeAPI] [Bog.API] : API where
  pin {D _ _ _ _ b z _ _ _} hc hr hg hh hd hΔ hz hp rough pin := by
    have d := hc.toRawOK
    have lo : (0.12 : ℝ) ∈ Set.Icc 0.12 0.13 := by constructor <;> norm_num
    have hb := Boiler.SteamAPI.get (z := z) d hc.stock hr hh hd b lo hz hp
    exact PinStep.sharp {
      toSoftPin := pin
      bridge := bridge d hr hz hp b (by constructor <;> norm_num)
      rough := rough
      protectedOp := hb.2
      close := Boiler.SteamAPI.near d hc.stock hr hh hd b lo hz hp hg hΔ
      leading := hb.1 }
  safe {D B R G} hc hr hg hd hf hv hw hγ rough ctrl := by
    have d := hc.toRawOK
    have ht (H : Hy Fabric) (hh : D.Gust H R) := tidal d hh hw (hγ H hh)
    refine CoreAPI.safe (B := B) {
      raw := d
      cover := hr.cover
      gust := hg
      residual := hv
      std := hc.std
      playing := hc.playing
      scribe := (Knit.API.get hc hr hg hd hf).1
      seas := Exact.seas hg.echo (ht G hg)
      prism := ?_
      aux := fun hh => hc.safe hh hr hf }
    intro H hΔ hh
    have hm := d.report.gust hg
    have ha := d.report.dew_transfer hm hd hΔ
    have hn : CdNegl D.K (grav H - grav G) := (d.report.fade hm hΔ).grav
    obtain ⟨_, hu, hnear⟩ := Knit.API.get hc hr hh ha hf
    exact Port.prism {
      huge := d.huge
      price := PriceAPI.gust d hh
      amp := Exact.amp d.p_std hc.std hc.playing (climb d)
      playing := hc.playing
      vac := by simpa using hn.add hv
      desk := d
      weight := hr
      gale := ht H hh
      hud := hu
      maps := fun i z => (Boiler.SteamAPI.get d hc.stock hr hh ha i
        (by constructor <;> norm_num) (.of_forall (by simp)) (by simp; exact .refl _)).2
      rough := rough H hΔ hh ha
      soft := fun _ _ _ => soft d hr hg ctrl hΔ hnear }

end Station

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Outward.Exact.Station.implementation

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact
