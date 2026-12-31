module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Flux.HighSpeeds
import OAI.MathematicalPhysics.NewtonianGravity.One.SC.Flight
import OAI.MathematicalPhysics.NewtonianGravity.One.Occupation
import OAI.MathematicalPhysics.NewtonianGravity.One.UTrop
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic

/-!
# High speeds in bounded time

Joint-level cost of launches that get to high speed. Paper I
§§Flux, Planar (also used for space) with input from the speed
proof (SA–SC).

1. Two tests up to first double encounter. Each gets a bill;
   in five bodies, the bill for the double encounter needs
   extra control at exterior modes.
2. Annulus argument giving that control. Time budget for expansion
   and a flight argument at an adapted speed.
3. Averaging over annuli, with funding via occupation.
4. Transfer and conclusion: `highSpeeds`.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Flux

open Ul Box Occupation Set
open scoped Gauge

abbrev Body (k : ℕ) := Fin (k + 4)

variable {k d : ℕ} {m : Mass (Body k)} {T : ℝ}

section
variable [World] {X Y : Ul ℝ} {z : Ul (Phase (Body k) d)} {A : UArc m d}

/-! ## Scales and bills -/

def P (X : Ul ℝ) := X ^ 4
def b (X : Ul ℝ) := (P X ^ 2)⁻¹
def S (k : ℕ) (X : Ul ℝ) := if k = 1 then X else P X

abbrev W (k d : ℕ) (X : Ul ℝ) := std (threshold (k + 4) d) X
abbrev R (k d : ℕ) (X : Ul ℝ) := std (rate (k + 4) d) X
abbrev Large (X : Ul ℝ) := 0 < X ∧ 1 ≺₀ X

attribute [local utrop] b P Large

theorem W_eq : W k d X =
    if k = 0 then (if d = 2 then X ^ 28 else X ^ 16)
    else if d = 2 then X ^ 48 else X ^ 28 := by
  unfold W
  transfer
  simp [threshold]
  congr!

theorem R_eq : R k d X =
    if k = 0 then (if d = 2 then (X ^ 4)⁻¹ else (X ^ 8)⁻¹)
    else if d = 2 then (log X)⁻¹ else X⁻¹ := by
  unfold R
  transfer
  simp [rate]
  congr!

theorem R_pos (hx : Large X) : 0 < R k d X := by
  rw [R_eq]; split_ifs <;> utrop [hx, log_inf hx]

theorem cheap (hk : k = 0 ∨ k = 1) (hd : d = 2 ∨ d = 3) (hx : Large X) :
    bill k d 0 (W k d X) (P X) (P X) ≼₀ R k d X ∧
    bill k d 1 (P X) (S k X) (S k X) ≼₀ R k d X := by
  have bound := log_pow_bound (show 1 ≤ X by utrop [hx]) 1
  rcases hk with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp +decide only [bill, Widths.expense, Widths.rest, Widths.area, widths, W_eq, R_eq, S,
      Fin.prod_univ_zero, Fin.prod_univ_one, ↓reduceIte, Nat.reduceSub] <;>
    utrop [hx, log_inf hx, bound]

/-! ## Tests -/

omit [World] in
theorem many : 2 < Fintype.card (Body k) := by simp [Body]

abbrev Menu (k : ℕ) := Bool × Jacobi (Body k) (Slot k)

/-- Probe single (false) or double (true) encounters on
the physical scale. -/
def menu (m : Mass (Body k)) (X : Ul ℝ) :
    Menu k → Ul (Probe (Phase (Body k) d × ℝ))
  | (false, J) => uprobe m J (widths k 0 (W k d X) (P X) (P X))
  | (true, J) => uprobe m J (widths k 1 (P X) (S k X) (S k X))

def Early (X : Ul ℝ) (A : UArc m d) := ∀ t ∈ A.I, b X ≤ ugap 1 (A.q t)

theorem coarse (hx : Large X) (s : Start A) (h : Early X A) :
    Cap ⊥ A (b X) (P X) :=
  s.cap many (by utrop [hx]) (by utrop [hx]) (by utrop [hx]) h

/-- A second cap that works at all exterior gaps (those past
index l), hence at all modes not being charged as short. -/
def Exterior (A : UArc m d) (l : ℕ) (U : Ul ℝ) : Prop :=
  ∃ η, 0 < η ∧ η ≼₀ 1 ∧ Cap ⊥ A η U ∧
    ∀ t ∈ A.I, η ≤ ugap (l+1) (A.q t)

variable {B : Ul ℝ}

theorem test (hd : d = 2 ∨ d = 3)
    (s : Start A) {l} (hl : l ≤ 1) {V U} (hv : Large V) (hu : Large U)
    (fund : Funded B (fun J => uprobe m J (widths k l V U U)) A)
    (early : ∀ t ∈ A.I, (V ^ 2)⁻¹ ≤ ugap 1 (A.q t)) (outer : Exterior A l U)
    (hit : ugap l (A.q A.hi) ≼₀ (V ^ 2)⁻¹) :
    B ≼₀ bill k d l V U U := by
  obtain ⟨η, hp, h, aux, far⟩ := outer
  have cap : Cap ⊥ A (V ^ 2)⁻¹ V :=
    s.cap many (by utrop [hv]) (by utrop [hv]) (by utrop [hv]) early
  exact cap.bill hd (Fintype.card_fin _).symm (by omega) (by omega)
    (by utrop [hv]) hu.1 hu.1 fund s.energy (by utrop [hv, s.sep]) (by utrop [hv])
    (fun _ => aux.positions s hp h hu.1 (by utrop [hu]))
    aux (fun t ht _ => far t ht) A.hi_mem hit

abbrev initialArc (A : UArc m d) {t} (ht : t ∈ A.I) :=
  A.subarc ht.1 le_rfl ht.2

theorem initialStart (s : Start A) {t} (ht : t ∈ A.I) :
    Start (initialArc A ht) :=
  ⟨show t - A.lo ≼₀ 1 from by
    utrop [sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 A.lo, s.duration],
    s.position, s.speed, s.sep, s.energy⟩

/-- Physical-scale tests settle the cases given extra exterior control
on the way to a double encounter (needed in five bodies only). -/
theorem arc_cost
    (hk : k = 0 ∨ k = 1) (hd : d = 2 ∨ d = 3) (hx : Large X)
    (f : Follows (Icc 0 T) z A) (s : Start A) (high : W k d X < un (A.v A.hi))
    (fund : Funded B (menu m X) A)
    (extra : k = 1 → ∀ A : UArc m d, Follows (Icc 0 T) z A → Start A →
      Cap ⊥ A (b X) (P X) → ugap 1 (A.q A.hi) = b X → Exterior A 1 X) :
    B ≼₀ R k d X := by
  have hp : Large (P X) := by utrop [hx]
  by_cases early : Early X A
  · -- No double yet required; test at high speed.
    have hw : Large (W k d X) ∧ P X ≺₀ W k d X := by
      rw [W_eq]; split_ifs <;> utrop [hx]
    have outer : Exterior A 0 (P X) :=
      ⟨b X, by utrop [hx], by utrop [hx], coarse hx s early, early⟩
    refine (test hd s (Nat.zero_le _) hw.1 hp (fund.reindex (Prod.mk false))
      (fun t ht => le_trans (by utrop [hx, hw]) (early t ht)) outer ?_).trans (cheap hk hd hx).1
    rw [ugap_zero]
    utrop [hw, high, s.energy, A.speed_bound A.hi_mem]
  -- Test instead at first double.
  unfold Early at early
  push Not at early
  obtain ⟨t, ht, h⟩ := early
  obtain ⟨u, hu, eq, near⟩ := first_gap many
    (by utrop [hx, s.sep, A.sep_pos A.lo_mem]) ht h.le
  have su := initialStart s hu
  have hs : Large (S k X) := by unfold S; split <;> assumption
  have outer : Exterior (initialArc A hu) 1 (S k X) := by
    have cap := coarse hx su near
    unfold S
    split
    · exact extra ‹_› _ (fun t ht => f t ⟨ht.1, ht.2.trans hu.2⟩) su cap eq
    · exact ⟨b X, by utrop [hx], by utrop [hx], cap, fun t ht => (near t ht).trans
        (ugap_mono (by simp [Body]) (by decide) _)⟩
  exact (test hd su le_rfl hp hs ((fund.subarc hu.1 le_rfl hu.2).reindex (Prod.mk true))
    near outer (show ugap 1 (A.q u) ≼₀ b X by rw [eq])).trans (cheap hk hd hx).2

/-! ## One annulus on the way to a double encounter

Suppose the arc ends with a double encounter at distance b,
with speed cap P at b. Under suitable funding, we aim to bound
exterior speeds much better. Suppose also that if we cross the
annulus [r, 16r] then it's in a time much less than r/v.

Through such a crossing (or the end if no crossing), look for a
high-speed trigger, with baseline v. Consider dyadic multiples
of v. At a step where we trigger but then the next trigger is
missing (or we've come to the top of the speed range), we can
apply flight, ruling out that trigger after all.

So in fact we have speed control on that prefix at v scale.
That contradicts such a crossing; so it's control through the
whole arc. And thanks to the third-mode exclusion we can use
this control at exterior gaps.
-/

@[ultra] def dyadic : Ul (ℕ → ℝ) := std (fun j => 2 ^ j)

@[ultra] def Trigger (A : UArc m d) (D t w : Ul ℝ) : Prop :=
  ∃ s ∈ Icc A.lo t, ∃ I, USep (A.q s) (D/w^2) I ∧ w ≤ un (m.uc I (A.v s))

omit [World] in
theorem adapt_real (fire : ℝ → Prop) (x y : ℝ) (xp : 0 < x) (le : x ≤ y) :
    ∃ (j : ℕ) (w : ℝ), w = x * 2^j ∧
      w ≤ y ∧ (w = x ∨ fire w) ∧ (2*w ≤ y → ¬ fire (2*w)) := by
  by_contra! h
  have all (j : ℕ) : x*2^j ≤ y ∧ (x*2^j = x ∨ fire (x*2^j)) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, mul_comm]
      exact (h j _ rfl ih.1 ih.2).imp_right Or.inr
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (y / x) (show (1:ℝ) < 2 by norm_num)
  exact ((div_lt_iff₀' xp).mp hj).not_ge (all j).1

variable {D r v w t : Ul ℝ} {g : Gauge (Ul ℝ)}

theorem speed_step (A : UArc m d) (vp : 0 < v) (vx : v ≤ P X) :
    ∃ j w, w = v * dyadic j ∧ w ≤ P X ∧ (w = v ∨ Trigger A D t w) ∧
      (2*w ≤ P X → ¬ Trigger A D t (2*w)) := by
  transfer [vp, vx]
  exact adapt_real _ _ _

lemma sep_scale (q : Ul (Config (Body k) d)) {W} (wp : 0 < W) (d S) :
    USep (W^2 • q) d S ↔ USep q (d/W^2) S := by
  simp only [USep, smul_at, ← smul_sub, un_smul, abs_of_pos (pow_pos wp _),
    div_le_iff₀' (pow_pos wp _)]

/-- Control on the prefix at a chosen speed w, beyond which
we don't have the next trigger. -/
theorem control (ht : t ∈ A.I)
    (hd : d = 2 ∨ d = 3) (count : Fintype.card (Body k) = 5) (total : m.total = 1)
    (start : Start A) (coarse : Cap ⊥ A (b X) (P X))
    (hit : ugap 1 (A.q A.hi) = b X)
    (wp : 0 < w) (large : 1 ≺⟦g⟧ w) (wx : w ≤ P X) (cutoff : Large D ∧ D ≼⟦g⟧ 1)
    (size : ∀ s ∈ Icc A.lo t, un (A.q s) ≤ 16*r)
    (budget : SC.Budget 5 g (r*w^2) B)
    (fund : Funded B (fun i => std (SC.flightProbe (m := m) i) (r*w^2)) (A.scale wp))
    (higher : 2*w ≤ P X → ¬ Trigger A D t (2*w)) :
    ¬ Trigger A D t w ∧ Exterior (initialArc A ht) 1 w := by
  -- Speed ceiling on prefix.
  have cap : Cap ⊥ (initialArc A ht) (D/4/w^2) w := by
    intro s hs I sep
    rcases le_total (2*w) (P X) with le | ge
    · have h : un (m.uc I ((initialArc A ht).v s)) < 2*w := by
        by_contra! bad
        refine higher le ⟨s, hs, I, ?_, bad⟩
        rw [mul_pow, show (2:Ul ℝ)^2 = 4 by norm_num, ← div_div]
        exact sep
      trop [h]
    · refine (coarse s ⟨hs.1, hs.2.trans ht.2⟩ I
        ⟨sep.1, fun a ha b hb => le_trans ?_ (sep.2 a ha b hb)⟩).trans ?_
      all_goals utrop [wx, wp, cutoff, ge]
  -- Apply flight at w.
  have cancel (s : Ul ℝ) := mul_div_cancel_left₀ s (pow_pos wp 3).ne'
  have pre (s) : s ∈ Icc (A.scale wp).lo (w^3*t) ↔ s/w^3 ∈ Icc A.lo t := by
    simp only [mem_Icc, UArc.scale_lo, div_le_iff₀' (pow_pos wp _), le_div_iff₀' (pow_pos wp _)]
  have mem : w^3*t ∈ (A.scale wp).I := by rwa [A.mem_scale, cancel]
  have main := SC.flight total hd (.inl count) (count.symm ▸ budget)
    cutoff.1.1 cutoff.1.2 cutoff.2 fund ?_ ?_ ?_ mem ?_ ?_
  · obtain ⟨gaps, fly⟩ := main
    constructor
    · -- A trigger would preclude our double encounter.
      rintro ⟨s, hs, I, sep, reach⟩
      have high := (fly ⟨w^3*s, by rwa [pre, cancel], I, ?_, ?_⟩ _ (A.scale wp).hi_mem mem.2).1
      · rw [UArc.scale_q, UArc.scale_hi, cancel, ugap_smul many, hit] at high
        utrop [wx, wp, high]
      · rwa [UArc.scale_q, cancel, sep_scale _ wp]
      · rw [UArc.scale_v, cancel, Mass.uc_smul]
        trop [reach, wp]
    · -- Exterior gaps are large enough to use our cap.
      refine ⟨_, by utrop [cutoff, wp], by utrop [cutoff, large], cap, fun s hs => ?_⟩
      have gap := gaps (w^3*s) (by rw [pre, cancel]; exact hs)
      rw [UArc.scale_q, cancel, ugap_smul (by omega)] at gap
      change _ ≤ ugap 2 (A.q s)
      utrop [gap, wp, cutoff]
  · rw [UArc.scale_energy]
    trop [large, start.energy]
  · rw [UArc.scale_v, UArc.scale_lo, cancel]
    trop [start.speed, large]
  · rw [UArc.scale_q, UArc.scale_lo, cancel, uminSep_smul]
    trop [large, start.sep]
  · intro s hs
    rw [UArc.scale_R]
    trop [size _ ((pre _).mp hs), A.R_asymp (s/w^3)]
  · intro s hs I sep
    rw [UArc.scale_q, sep_scale _ wp] at sep
    rw [UArc.scale_v, Mass.uc_smul]
    have bound : un (m.uc I (A.v (s/w^3))) ≼₀ w := cap _ ((pre _).mp hs) I sep
    trop [bound]

/-- Funding at a radius, for baseline speed v and dyadic multiples
M thereof. The probe uses position bound r in defining scaled size L;
tax B/M. -/
@[ultra] def Ready (m : Mass (Body k)) (T : ℝ) (z : Ul (Phase (Body k) d))
    (B r v : Ul ℝ) : Prop :=
  ∀ j, let w := v * dyadic j
       USolvent m (Icc 0 T) w (B / dyadic j)
         (fun i => std (SC.flightProbe (m := m) i) (r*w^2)) z

theorem annulus (hd : d = 2 ∨ d = 3) (hk : k = 1) (total : m.total = 1)
    (hy : Large Y) (xy : Y ≤ X) (tax : B = Y * R k d X)
    (range : 0 < r ∧ X ≤ r^2 ∧ r^4 ≤ X^3) (ratio : v = r * (log X / log Y))
    (f : Follows (Icc 0 T) z A)
    (start : Start A) (coarse : Cap ⊥ A (b X) (P X)) (hit : ugap 1 (A.q A.hi) = b X)
    (ready : Ready m T z B r v)
    {u} (hl : A.lo ≤ u) (hut : u ≤ t) (th : t ≤ A.hi)
    (size : ∀ s ∈ Icc A.lo t, un (A.q s) ≤ 16*r)
    (cross : t = A.hi ∨ un (A.q u) ≤ r ∧ 16*r ≤ un (A.q t))
    (short : t-u ≺₀ log Y / log X) :
    Exterior A 1 X := by
  -- Choose speed.
  have hx : Large X := by utrop [hy, xy]
  have dx := log_inf hx
  have dy := log_inf hy
  have vp : 0 < v ∧ v ≼₀ X := by
    utrop [ratio, range, dy, dx, hx, log_pow_bound (x := X) (by utrop [hx]) 4]
  obtain ⟨j, w, eq, wx, fire, higher⟩ :=
    speed_step (X := X) (D := log Y) (t := t) A vp.1 (by utrop [hx, vp])
  have hm : 1 ≤ dyadic j := by transfer; exact one_le_pow₀ (by norm_num)
  have wp := eq.symm ▸ mul_pos vp.1 (zero_lt_one.trans_le hm)

  -- Check budget at w. L² log L is at most
  -- order w⁶ / (M² log X), ignoring powers of log Y.
  let g := fog (log Y)
  have grows : 1 ≺⟦g⟧ Y := fog_log hy
  have cut : log Y ≼⟦g⟧ 1 := (Gauge.Scale.height_unit dy.1 dy.2).1
  have rad : 1 ≺⟦g⟧ r := by utrop [grows, xy, hy, range]
  have speed : w ≍⟦g⟧ r * log X * dyadic j := by trop [eq, ratio, cut, dy]
  have large : 1 ≺⟦g⟧ w := by trop [speed, rad, hm, dx]
  have lp : 1 ≤ r*w^2 ∧ 1 ≺⟦g⟧ r*w^2 := by trop [large, range, rad]
  have cost : log (r*w^2) ≼₀ log X :=
    log_ratio_bound (n := 9) lp.1 hx (by utrop [wx, range, wp, hx])
  have budget : SC.Budget 5 g (r*w^2) (B / dyadic j * w ^ jointExp 5 d) := by
    refine ⟨by trop [lp], lp.2, fun _ => ?_, nofun⟩
    rw [tax, R_eq, ite_eq_right (by omega)]
    rcases hd with rfl | rfl
    · rw [show jointExp 5 2 = ((6:ℕ):ℤ) from by decide, zpow_natCast, ite_eq_left rfl]
      trop [speed, large, dx, hm, cost, grows]
    · rw [show jointExp 5 3 = ((8:ℕ):ℤ) from by decide, zpow_natCast, ite_eq_right (by decide)]
      utrop [speed, large, dx, hm, cost, grows, range, hx]

  -- Apply control.
  have ht : t ∈ A.I := ⟨hl.trans hut, th⟩
  have count : Fintype.card (Body k) = 5 := by rw [Fintype.card_fin, hk]
  have solv := ready j
  dsimp only at solv
  rw [← eq] at solv
  have fund := (solv.scale A.pos total wp
    (by rw [tax]; utrop [hy, hm, R_pos (k := k) (d := d) hx]) f).1
  rw [count] at fund
  obtain ⟨no, η, hp, small, cap, far⟩ := control ht hd count total start coarse hit wp large wx
    ⟨dy, cut⟩ size budget fund higher
  rw [fire.resolve_right no] at cap

  rcases cross with rfl | ⟨low, high⟩
  · exact ⟨η, hp, small, fun s hs I sep => (cap s hs I sep).trans vp.2, far⟩
  exfalso
  have bound : un (A.q t - A.q u) ≼₀ η + (t-u)*v :=
    cap.move hp vp.1 ⟨hl, hut⟩ (initialArc A ht).hi_mem hut
  trop [bound, ratio, short, dx, dy, low, high, rad, small]

end

attribute [local utrop] Large

/-! ## Time budget -/

def Thick (n : ℕ) (s : Finset ℕ) : Prop := n ≤ 2*s.card

/-- Stopping times for crossing radius thresholds. -/
lemma stops {lo hi : ℝ} (h : lo ≤ hi) {q : ℝ → ℝ} (hc : ContinuousOn q (Icc lo hi)) :
    ∃ f : ℝ → ℝ, Monotone f ∧ (∀ x, f x ∈ Icc lo hi) ∧
      (∀ x, f x = hi ∨ x ≤ q (f x)) ∧
      ∀ x, q lo ≤ x → ∀ t ∈ Icc lo (f x), q t ≤ x := by
  have first (x : ℝ) : ∃ t ∈ Icc lo hi, (t = hi ∨ x ≤ q t) ∧
      ∀ s ∈ Icc lo hi, x ≤ q s → t ≤ s := by
    by_cases ne : ∃ t ∈ Icc lo hi, x ≤ q t
    · obtain ⟨t, ⟨ht, hx⟩, hm⟩ :=
        (isCompact_Icc.of_isClosed_subset
          (isClosed_Icc.isClosed_le continuousOn_const hc) (fun _ h => h.1)).exists_isLeast ne
      exact ⟨t, ht, .inr hx, fun _ hs hx => hm ⟨hs, hx⟩⟩
    · exact ⟨hi, right_mem_Icc.mpr h, .inl rfl, fun s hs hx => (ne ⟨s, hs, hx⟩).elim⟩
  choose f hf endpt min using first
  have mono : Monotone f := by
    intro x y le
    rcases endpt y with e | e
    · rw [e]; exact (hf x).2
    · exact min x _ (hf y) (le.trans e)
  have bound x (hx : q lo ≤ x) t (ht : t ∈ Icc lo (f x)) : q t ≤ x := by
    by_contra! lt
    have sub := Icc_subset_Icc (le_refl lo) (ht.2.trans (hf x).2)
    obtain ⟨s, hs, eq⟩ := intermediate_value_Icc ht.1 (hc.mono sub) (mem_Icc.mpr ⟨hx, lt.le⟩)
    obtain rfl : s = t := hs.2.antisymm (ht.2.trans (min x _ (sub hs) eq.ge))
    exact absurd eq.le lt.not_ge
  exact ⟨f, mono, hf, endpt, bound⟩

open Finset in
/-- Among at least half the annuli, find one where crossing
(if it happens) is sufficiently quick. -/
theorem crossing {lo hi : ℝ} (h : lo ≤ hi) {q : ℝ → ℝ}
    (hc : ContinuousOn q (Set.Icc lo hi))
    (r : ℕ → ℝ) {n : ℕ} (hn : 0 < (n : ℝ))
    (data : ∀ i < n, 0 < r i ∧ q lo ≤ r i ∧ r (i+1) = 16*r i)
    {G : Finset ℕ} (good : Thick n G) (sub : ∀ i ∈ G, i < n) :
    ∃ i ∈ G, ∃ u t, lo ≤ u ∧ u ≤ t ∧ t ≤ hi ∧
      (∀ s ∈ Set.Icc lo t, q s ≤ 16*r i) ∧
      (t = hi ∨ q u ≤ r i ∧ 16*r i ≤ q t) ∧
      n*(t-u) ≤ 2*(hi-lo) := by
  obtain ⟨f, mono, hf, endpt, bound⟩ := stops h hc
  have inc i (hi : i < n) : r i ≤ r (i+1) := by
    rw [(data i hi).2.2]; linarith only [(data i hi).1]
  have ne : G.Nonempty := card_pos.mp (by unfold Thick at good; have := Nat.cast_pos.mp hn; omega)
  obtain ⟨i, hi', best⟩ := G.exists_min_image (fun i => f (r (i+1)) - f (r i)) ne
  obtain ⟨_, small, eq⟩ := data i (sub i hi')
  have le := inc i (sub i hi')
  refine ⟨i, hi', ?_⟩
  rw [← eq]
  refine ⟨_, _, (hf _).1, mono le, (hf _).2, bound _ (small.trans le),
    (endpt _).imp_right (fun h => ⟨bound _ small _ ⟨(hf _).1, le_rfl⟩, h⟩), ?_⟩
  have card : (n : ℝ) ≤ 2*G.card := by unfold Thick at good; exact_mod_cast good
  refine (mul_le_mul_of_nonneg_right card (sub_nonneg.mpr (mono le))).trans ?_
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine (sum_le_sum best).trans ((sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_range.mpr (sub j hj)) (fun j hj _ =>
      sub_nonneg.mpr (mono (inc j (mem_range.mp hj))))).trans ?_)
  rw [sum_range_sub (fun j => f (r j))]
  exact sub_le_sub (hf _).2 (hf _).1

section
variable [World] {X Y B : Ul ℝ} {z : Ul (Phase (Body k) d)} {A : UArc m d}

@[ultra] def N : Ul (ℕ → ℝ) := std Nat.cast
@[ultra] def length : Ul (ℝ → ℕ) := std (fun x => ⌈Real.log x / 64⌉₊)
@[ultra] def radii : Ul (ℝ → ℕ → ℝ) := std (fun x i => Real.sqrt x * 16^i)

lemma radii_range (hx : 0 < X) :
    ∀ i < length X, 0 < radii X i ∧ X ≤ radii X i ^ 2 ∧ radii X i ^ 4 ≤ X^3 := by
  transfer [hx]
  intro hx i hi
  refine ⟨by positivity, ?_, ?_⟩
  · rw [mul_pow, Real.sq_sqrt hx.le]
    exact le_mul_of_one_le_right hx.le (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt hx.le, Real.log_pow]
    have le := Nat.lt_ceil.mp hi
    have cost := Real.log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)
    push_cast
    linarith only [le, mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg i),
      Nat.cast_nonneg (α := ℝ) i]

theorem long (hx : Large X) : 0 < N (length X) ∧ log X ≼₀ N (length X) := by
  have size : log X / 64 ≤ N (length X) := by transfer; exact Nat.le_ceil _
  trop [log_inf hx, size]

/-- No fast motion given solvency for half the annuli
(and for physical probes). -/
theorem many_annuli
    (hk : k = 0 ∨ k = 1) (hd : d = 2 ∨ d = 3) (total : m.total = 1)
    (hy : Large Y) (xy : Y ≤ X) (tax : B = Y * R k d X)
    (f : Follows (Icc 0 T) z A) (s : Start A) (high : W k d X < un (A.v A.hi))
    (G : Ul (Finset ℕ)) (thick : std Thick (length X) G) (sub : ∀ i ∈ G, i < length X)
    (good : ∀ i ∈ G, USolvent m (Icc 0 T) 1 B (menu m X) z ∧
      Ready m T z B (radii X i) (radii X i * (log X / log Y))) :
    False := by
  have hx : Large X := by utrop [hy, xy]
  obtain ⟨j, hj⟩ : ∃ j, j ∈ G := by
    transfer [thick, (long hx).1]
    intro h pos
    exact Finset.card_pos.mp (by unfold Thick at h; have := Nat.cast_pos.mp pos; omega)
  have hp : 0 < R k d X := R_pos hx
  have phys := (good j hj).1.funded A.pos total (by utrop [tax, hy, hp]) f
  refine (show R k d X ≺₀ B by utrop [hy, tax, hp])
    (arc_cost hk hd hx f s high phys ?_)
  intro five C follow start cap hit
  obtain ⟨i, hi, u, t, hl, hut, ht, size, cross, short⟩ :
      ∃ i ∈ G, ∃ u t, C.lo ≤ u ∧ u ≤ t ∧ t ≤ C.hi ∧
        (∀ a ∈ Icc C.lo t, un (C.q a) ≤ 16*radii X i) ∧
        (t = C.hi ∨ un (C.q u) ≤ radii X i ∧ 16*radii X i ≤ un (C.q t)) ∧
        N (length X) * (t-u) ≤ 2 * (C.hi-C.lo) := by
    have data : ∀ i < length X, 0 < radii X i ∧ un (C.q C.lo) ≤ radii X i ∧
        radii X (i+1) = 16 * radii X i := by
      intro i hi
      have range := radii_range hx.1 i hi
      refine ⟨range.1, by utrop [hx, range, start.position], ?_⟩
      transfer; rw [pow_succ, ← mul_assoc, mul_comm]
    have cont := fun a (ha : a ∈ C.I) => (C.deriv_q ha).continuous.un
    transfer [C.le, cont, (long hx).1, data, thick, sub]
    intro le cont pos data good
    exact crossing le (fun a ha => (cont a ha).2.continuousWithinAt) _ pos data good
  exact annulus hd five total hy xy tax (radii_range hx.1 _ (sub i hi)) rfl
    follow start cap hit (good i hi).2 hl hut ht size cross (by
      trop [sub_nonneg.mpr hut, short, long hx, log_inf hy, log_inf hx, start.duration])

/-! ## From fast orbit to arc -/

variable {K : Set (Phase (Body k) d)}

theorem compact_start (hK : IsCompact K) (ho : K ⊆ ordinary)
    (hd : A.hi - A.lo ≼₀ 1) (hz : z ∈ std K) (he : A.z A.lo = z) :
    Start A := by
  rw [← he] at hz
  obtain ⟨C, h⟩ : ∃ C : ℝ, ∀ z ∈ K, ‖(z, m.H z, (minSep z.1)⁻¹)‖ ≤ C :=
    hK.exists_bound_of_continuousOn fun z hz =>
      (continuousAt_id.prodMk ((m.differentiableAt_H (ho hz)).continuousAt.prodMk
        (((continuous_minSep.comp continuous_fst).continuousAt).inv₀
          (minSep_pos_iff.mpr (ho hz)).ne'))).continuousWithinAt
  have h' : un (A.q A.lo) ≤ std C ∧ un (A.v A.lo) ≤ std C ∧
      |A.energy| ≤ std C ∧ |(uminSep (A.q A.lo))⁻¹| ≤ std C := by
    rw [← A.H_eq A.lo_mem]
    transfer [hz]
    intro hz
    have b := h _ hz
    simp only [Prod.norm_def, max_le_iff] at b
    exact ⟨b.1.1, b.1.2, b.2⟩
  refine ⟨hd, ?_, ?_, ?_, ?_⟩ <;> trop [h', A.sep_pos A.lo_mem]

@[ultra] def fast (m : Mass (Body k)) (K : Set (Phase (Body k) d)) (T : ℝ) (X : Ul ℝ) :=
  std (fun x => {z ∈ K | Fast m (Icc 0 T) (threshold (k + 4) d x) z}) X

theorem fast_arc (hm : m.Pos) (hK : IsCompact K) (ho : K ⊆ ordinary)
    (hz : z ∈ fast m K T X) :
    ∃ A : UArc m d, Follows (Icc 0 T) z A ∧ Start A ∧ W k d X < un (A.v A.hi) := by
  obtain ⟨h, t, ht, hu, i, hi⟩ :
      z ∈ std K ∧ ∃ t ∈ Icc 0 (std T), t ∈ m.utimes z ∧
      ∃ i, W k d X < un ((m.uflow t z).snd.at i) := by
    unfold W; transfer [hz]; exact id
  have h0 : 0 ∈ m.utimes z :=
    Mass.zero_mem_utimes.mpr (by transfer [h]; exact fun h => ho h)
  refine ⟨UArc.ofFlow hm z ht.1 h0 hu, fun u h => ?_, ?_, ?_⟩
  · have le : u ∈ Icc 0 (std T) := ⟨h.1, h.2.trans ht.2⟩
    exact ⟨by transfer [le]; exact id, Mass.Icc_utimes h0 hu h, UArc.ofFlow_z ..⟩
  · refine compact_start hK ho (show t - 0 ≼₀ 1 by utrop [ht.1, ht.2]) h ?_
    rw [UArc.ofFlow_lo, UArc.ofFlow_z, Mass.uflow_zero]
  · rw [UArc.v, UArc.ofFlow_hi, UArc.ofFlow_z]
    exact hi.trans_le (un_at_le ..)

end

/-! ## Averaging costs -/

open MeasureTheory Filter
open scoped ENNReal
open ENNReal (ofReal)

open Finset in
/-- If no member of F is good at half the indices, its volume is
at most twice the worst single-index failure volume. -/
theorem average {E : Type} [MeasurableSpace E] {μ : Measure E} {F : Set E}
    (ok : ℕ → E → Prop) {n : ℕ} (hn : 0 < n)
    {c : ℝ≥0∞} (cost : ∀ i < n, μ {z | ¬ ok i z} ≤ c)
    (no : ∀ z ∈ F, ∀ G, Thick n G → (∀ i ∈ G, i < n) → ¬ ∀ i ∈ G, ok i z) :
    μ F ≤ 2*c := by
  classical
  let s i := toMeasurable μ {z | ¬ ok i z}
  have hs i : MeasurableSet (s i) := measurableSet_toMeasurable ..
  let f i := (s i).indicator fun _ => (2 : ℝ≥0∞)
  have hf i : Measurable (f i) := measurable_const.indicator (hs i)
  apply (ENNReal.mul_le_mul_iff_right (a := (n : ℝ≥0∞)) (by positivity) (by finiteness)).mp
  have markov := mul_meas_ge_le_lintegral (μ := μ)
    (show Measurable (fun z => ∑ i ∈ range n, f i z) by fun_prop) n
  refine le_trans (mul_le_mul_right (measure_mono ?_) _) (markov.trans ?_)
  · intro z hz
    change ↑n ≤ ∑ i ∈ range n, if z ∈ s i then (2:ℝ≥0∞) else 0
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    let p i := z ∈ s i
    have e := card_filter_add_card_filter_not (s := range n) p
    rw [card_range] at e
    have sparse : ¬ Thick n ((range n).filter fun i => ¬ p i) :=
      fun hg => no z hz _ hg (fun _ hi => mem_range.mp (mem_filter.mp hi).1)
        (fun i hi => by_contra fun h => (mem_filter.mp hi).2 (subset_toMeasurable μ _ h))
    unfold Thick at sparse
    exact_mod_cast (show n ≤ ((range n).filter p).card * 2 by omega)
  · rw [lintegral_finsetSum _ (fun i _ => hf i)]
    have eq : ∑ _i ∈ range n, 2*c = n*(2*c) := by rw [sum_const, card_range, nsmul_eq_mul]
    rw [← eq]
    refine sum_le_sum fun i hi => ?_
    rw [lintegral_indicator (hs i), setLIntegral_const]
    exact mul_le_mul_right ((measure_toMeasurable ..).trans_le (cost i (mem_range.mp hi))) _

def fee (κ ι : Type) (T : ℝ) :=
  2 * (factor κ T + factor ι T * 2)

/-- Cost for physical solvency and the adaptation array.
The tax for higher speeds decays geometrically. -/
theorem funds {κ ι : Type} [Finite κ] [Finite ι]
    (hm : m.Pos) (e : ℝ) (j : Biv d)
    (ht : 0 < T) {n : ℕ} (hn : 0 < n)
    {B : ℝ} (hp : 0 < B) {v : ℕ → ℝ} (hv : ∀ i < n, 0 < v i)
    (phys : κ → Probe (Phase (Body k) d × ℝ))
    (adapt : ℕ → ℕ → ι → Probe (Phase (Body k) d × ℝ))
    {F : Set (Phase (Body k) d)}
    (no : ∀ z ∈ F, ∀ G, Thick n G → (∀ i ∈ G, i < n) →
      ¬ ∀ i ∈ G, Solvent m (Icc 0 T) 1 B phys z ∧
        ∀ l : ℕ, Solvent m (Icc 0 T) (v i * 2^l) (B / 2^l) (adapt i l) z) :
    m.vol (.joint e j) F ≤ ofReal (fee κ ι T * B) := by
  have pos (ι : Type) : 0 ≤ factor ι T := by unfold factor; positivity
  rw [fee, mul_assoc, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  apply average (fun i z => Solvent m (Icc 0 T) 1 B phys z ∧
    ∀ l, Solvent m (Icc 0 T) (v i * 2^l) (B / 2^l) (adapt i l) z) hn _ no
  intro i hi
  simp only [not_and_or, not_forall, ofPred_or, ofPred_exists, add_mul, mul_assoc]
  rw [ENNReal.ofReal_add (mul_nonneg (pos κ) hp.le)
    (mul_nonneg (pos ι) (mul_nonneg zero_le_two hp.le))]
  refine (measure_union_le ..).trans (add_le_add (cost hm e j ht.le zero_lt_one _ _)
    ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun l =>
      cost hm e j ht.le (mul_pos (hv i hi) (pow_pos zero_lt_two l)) _ _).trans ?_)))
  have h := hasSum_geometric_two' (2*B)
  rw [mul_div_cancel_left₀ B two_ne_zero] at h
  have sum := h.mul_left (factor ι T)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun _ => mul_nonneg (pos ι) (by positivity)) sum.summable, sum.tsum_eq]

/-! ## Conclusion -/

@[ultra] def vol [World] (m : Mass (Body k)) (e : Ul ℝ) (j : Ul (Biv d)) :=
  std (fun e (j : Biv d) s => m.vol (.joint e j) s) e j

/-- The bound for ordinary compact and hyperreal parameters.
Internal volume estimate: the motion argument puts every fast
member in an exceptional set (not enough solvent annuli). -/
theorem bound [World] {X Y : Ul ℝ} (hy : Large Y) (xy : Y ≤ X)
    (hk : k = 0 ∨ k = 1) (hd : d = 2 ∨ d = 3) (hm : m.Pos) (total : m.total = 1)
    {K : Set (Phase (Body k) d)} (hK : IsCompact K) (ho : K ⊆ ordinary)
    (ht : 0 < T) (e : Ul ℝ) (j : Ul (Biv d)) :
    vol m e j (fast m K T X) ≤ std ofReal (Y ^ 2 * R k d X) := by
  have : Finite (Jacobi (Body k) (Slot k)) := jacobi_finite
  let B := Y * R k d X
  have no : ∀ z ∈ fast m K T X, ∀ G, std Thick (length X) G →
      (∀ i ∈ G, i < length X) →
      ¬ ∀ i ∈ G, USolvent m (Icc 0 T) 1 B (menu m X) z ∧
        Ready m T z B (radii X i) (radii X i * (log X / log Y)) := by
    intro z hz
    obtain ⟨A, f, s, high⟩ := fast_arc hm hK ho hz
    exact many_annuli hk hd total hy xy rfl f s high
  have hx : Large X := by utrop [hy, xy]
  have hv : ∀ i < length X, 0 < radii X i * (log X / log Y) :=
    fun i hi => by trop [radii_range hx.1 i hi, log_inf hx, log_inf hy]
  have hp : 0 < B := mul_pos hy.1 (R_pos hx)
  have le : std (fee (Menu k) (SC.Tag m) T) * B ≤ Y ^ 2 * R k d X := by utrop [hy, hp]
  transfer [(long hx).1, hv, hp, le, no]
  intro hn hv hp le no
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal le)
  simp only [← funext_iff, exists_eq_left] at no
  exact funds hm _ _ ht (Nat.cast_pos.mp hn) hp hv _ _ no

/-- Thus for some real Y we can take Y² as constant and Y
as threshold for X in the bound. -/
theorem countProof : CountSpec := by
  intro n d hn hd
  obtain ⟨k, hk, rfl⟩ : ∃ k, (k = 0 ∨ k = 1) ∧ n = k + 4 := by
    rcases hn with rfl | rfl
    · exact ⟨0, .inl rfl, rfl⟩
    · exact ⟨1, .inr rfl, rfl⟩
  intro m hm hunit K hK ho T ht
  let := World.standard
  obtain ⟨Y, hy⟩ := exists_unlimited
  have h : 0 < Y ^ 2 ∧ ∀ X ≥ Y, ∀ e j,
      vol m e j (fast m K T X) ≤ std ofReal (Y ^ 2 * R k d X) :=
    ⟨by utrop [hy], fun _ le => bound hy le hk hd hm hunit hK ho ht⟩
  unfold R at h
  transfer [h]
  exact fun h => ⟨_, h.1, eventually_atTop.mpr ⟨_, h.2⟩⟩

/-- Paper I `thm:volume`. -/
public theorem highSpeeds : HighSpeeds := countProof.highSpeeds

end OAI.MathematicalPhysics.NewtonianGravity.One.Flux
