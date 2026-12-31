module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Indix.SecondTailIndix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Lifting conormal tails to all orders

Internal to the tip lift ([V] H2).
Uses the local theory in `Indix` for fields with a single echo twist.
`Setup.Seed.global` bridges from the weaker axis-at-each-time
notion `Deep` to symbol bounds uniform to the past.
At high enough order `b`:

* `Setup.damp`: `P u` flat implies `u` flat by bootstrapping through `I`.
* `Setup.borel`: solve `P u = v` up to flat remainder with conormal `u`
  of order `b`, given `v` of order `b - 1`. Iterate the local solver
  with cutoff; diagonalize (`Quiet`) to sum.

Throughout, flat means `Deep` to all orders.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Indix

set_option autoImplicit false

open scoped Dominance Est Price
open Set Filter Topology Wedge
open scoped EstAuto Accelerate FastAdditive

variable {D : Drum} {a b d : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : X 4 → E}

/-! ## Echo algebra -/

variable {u v : Bool → X 4 → E}

/-- Twist relation from x to y. -/
def Twist (z : ℂ) (u : Bool → X 4 → E) (x y : X 4) :=
  ∀ i, u i y = spin z u i x

theorem Twist.act {z : ℂ} {x y : X 4} (h : Twist z u x y) (w : ℂ) (i : Bool) :
    spin w u i y = spin (w * z) u i x := by
  unfold Twist at h
  simp only [spin_apply, h, spin_mul]

theorem Twist.trans {z w : ℂ} {x y t : X 4} (h : Twist z u x y) (h' : Twist w u y t) :
    Twist (z * w) u x t := by
  rw [mul_comm]
  exact fun i => (h' i).trans (h.act w i)

theorem Twist.inv {z : ℂ} {x y : X 4} (h : Twist z u x y) (hne : z ≠ 0) : Twist z⁻¹ u y x := by
  intro i
  rw [h.act, inv_mul_cancel₀ hne, spin_one]

/-! ### Translates in time -/

def sh (t : ℝ) (x : X 4) := x + X.cons t 0

section Shift
variable (D) (t s : ℝ) (x : X 4)

theorem sh_t : sh t x 0 = x 0 + t := by simp [sh]

theorem sh_sh : sh s (sh t x) = sh (t + s) x := by simp [sh, add_assoc, ← X.cons_add]

theorem sh_zero : sh 0 x = x := by simp [sh]

theorem sh_rel : D.rel (sh t x) = D.rel x := by simp [Drum.rel, sh]

theorem sh_v : D.v (sh t x) = D.v x := by simp [Drum.v, sh_rel]

theorem sh_θ : D.θ (sh t x) = D.θ x := by simp [Drum.θ, sh_rel]

theorem sh_ρ : D.ρ (sh t x) = D.ρ x := by simp [Drum.ρ, sh_θ]

theorem sh_cost : D.cost (sh t x) = D.cost x := by simp [Drum.cost, sh_ρ]

theorem sh_low : low D (sh t x) ↔ low D x := by simp [low, sh_v, sh_θ]

variable {D x}

theorem In.shift (hx : In D d x) : In D d (sh t x) where
  pos := by simpa [sh_ρ] using hx.pos
  lt := by simpa [sh_ρ] using hx.lt
  bot := by simpa [Indix.bot, sh_ρ, sh_v] using hx.bot
  hi := by simpa [sh_v, sh_θ] using hx.hi

theorem Test.shift {x : ℋ (X 4)} (hx : Test D x) (t : ℋ ℝ)
    (ht : ∃ T : ℝ, Ev (sh t x 0 ≤ T)) : Test D (sh t x) where
  loc := hx.loc.mono fun h => h.shift _
  small := by simpa [sh_ρ] using hx.small
  time := ht

theorem Tail.shift (hf : Tail D d b f) : Tail D d b (f ∘ sh t) where
  reg y hy := (hf.reg _ (In.shift t hy)).chain (by unfold sh; est)
  zero _ hx hl := hf.zero _ (hx.shift t) ((sh_low ..).mpr hl)
  size y hy := by
    obtain ⟨T, ht⟩ := hy.time
    have hh := hf.size _ (hy.shift t ⟨T+t, by
      simp only [sh_t]
      exact ht.mono fun h => by gcongr⟩)
    simp only [sh_ρ, sh_cost] at hh
    exact Gauge.Sym.translate hh

end Shift

namespace Setup

variable [CompleteSpace E] (S : Setup D E)

theorem A_shift (f : X 4 → E) : S.A (f ∘ sh S.L) = S.A f ∘ sh S.L := by
  funext x
  simp only [A, flow, Function.comp_apply, sh_t, S.form.echoR _, sh_rel]
  unfold Function.comp sh
  rw [fderiv_comp_add_right]

theorem I_shift (f : X 4 → E) : S.I (f ∘ sh S.L) = S.I f ∘ sh S.L := by
  funext x
  simp only [I, Function.comp_apply, sh_t, S.form.periodic _, S.A_shift]
  unfold pd Function.comp sh
  rw [fderiv_comp_add_right]

/-- Uniqueness gives echo for the model solution. -/
theorem onto_twist (hd : Small D d) (hb : S.High b)
    (hv : ∀ i, Tail D d (b - 1) (v i))
    (he : ∀ x, In D d x → Twist S.z v x (sh S.L x)) :
    ∃ u, (∀ i, Tail D d b (u i)) ∧
      (∀ i, EqOn (S.I (u i)) (v i) (zone D d)) ∧
      (∀ x, In D d x → Twist S.z u x (sh S.L x)) := by
  choose u hu heq using fun i => S.onto hd hb (hv i)
  refine ⟨u, hu, heq, ?_⟩
  intro x hx i
  have h0 := (hu false).scale (row S.z i false)
  have h1 := (hu true).scale (-row S.z i true)
  rw [spin, ← sub_neg_eq_add, ← neg_smul]
  refine S.inject hd hb ((hu i).shift S.L) (h0.sub h1) ?_ hx
  intro y hy
  rw [S.I_shift, Function.comp_apply, heq i (In.shift _ hy), he y hy i,
    S.I_sub (thick_zone S.sound) h0.reg h1.reg hy, S.I_smul, S.I_smul]
  simp [heq _ hy, spin]

/-! ## Global tails; uniformizing by echo -/

/-- Global regularity, echo and vanishing low near the axis. -/
structure Seed (u : Bool → X 4 → E) : Prop where
  polite : ∀ i, Polite D (u i)
  echo : Echo D S.L S.z u
  under : ∀ i, Under D (u i) 0

/-- Seed with conormal estimates uniform to the past. -/
structure Global (b : ℝ) (u : Bool → X 4 → E) : Prop extends S.Seed u where
  size : ∀ i, Size D b (u i)

theorem zne : S.z ≠ 0 := by
  intro he
  have hz := S.norm_z
  norm_num [he] at hz

theorem center (T : ℝ) (x : X 4) : ∃ n : ℤ, sh (n • S.L) x 0 ∈ Icc T (T + S.L) := by
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico S.period_pos (x 0) T).exists
  exact ⟨n, by rw [sh_t]; exact ⟨hn.1, hn.2.le⟩⟩

namespace Seed

variable {S} (h : S.Seed u)

include h

theorem twist {x : X 4} (hx : In D D.tail x) : Twist S.z u x (sh S.L x) :=
  h.echo x (hx.mem (small S.sound))

theorem ztwist (n : ℤ) {x : X 4} (hx : In D D.tail x) :
    Twist (S.z ^ n) u x (sh (n • S.L) x) := by
  induction n using Int.induction_on with
  | zero => simp [Twist, sh_zero, spin_one]
  | succ i ih =>
    rw [zpow_add₀ S.zne, zpow_one, add_smul, one_smul, ← sh_sh]
    exact ih.trans (h.twist (hx.shift _))
  | pred i ih =>
    rw [zpow_sub₀ S.zne, zpow_one, div_eq_mul_inv]
    refine ih.trans (Twist.inv ?_ S.zne)
    simpa only [sh_sh, sub_smul, one_smul, sub_add_cancel] using
      h.twist (hx.shift ((-(i : ℤ) - 1) • S.L))

theorem zero_compact (i : Bool) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ x, In D d x → low D x → x 0 ∈ Icc 0 S.L → u i x = 0 := by
  apply eventually_of_follows
  intro d hd
  refine Ev.forall_imp.mpr fun x hx => Ev.imp_iff.mpr fun hl =>
    Ev.imp_iff.mpr fun ht => ?_
  have cd : Cv d 0 := (tendsto_nhdsWithin_iff.mp hd).1
  have hh : Test D x := by
    constructor
    · evt [hx, cd.ev (eventually_lt_nhds S.sound.tail_pos)] with hx hd
      exact hx.mono hd.le
    · exact squeeze_zero' (hx.mono fun h => h.pos.le) (hx.mono fun h => h.lt.le) cd
    · exact ⟨_, ht.mono fun h => h.2⟩
  obtain ⟨t, _, ct⟩ := exists_cv_mem isCompact_Icc ht
  -- Extend inlet vanishing to the rim by continuity.
  evt [hh.loc, hl, (hh.cv S.sound ct).ev (eventually_nhds_nhdsWithin.mpr (h.under i t))]
    with hx hl he
  have := bay_neBot hl
  have hc := (h.polite i _ (hx.mem (small S.sound))).continuousAt
  exact tendsto_nhds_unique_of_eventuallyEq hc.continuousWithinAt tendsto_const_nhds he

theorem zero_uniform :
    ∃ d, Small D d ∧ ∀ i x, In D d x → low D x → u i x = 0 := by
  have he : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioc 0 D.tail := Ioc_mem_nhdsGT S.sound.tail_pos
  obtain ⟨d, hd, hz⟩ := (he.and (eventually_all.mpr h.zero_compact)).exists
  refine ⟨d, ⟨S.sound, hd.1, hd.2⟩, ?_⟩
  intro i x hx hl
  obtain ⟨n, hn⟩ := S.center 0 x
  rw [zero_add] at hn
  have he := ((h.ztwist n (hx.mono hd.2)).inv (zpow_ne_zero _ S.zne)) i
  simp only [he, spin, Pi.add_apply, Pi.smul_apply,
    fun j => hz j _ (hx.shift _) ((sh_low ..).mpr hl) hn, smul_zero, add_zero]

theorem reg (hd : Small D d) (i : Bool) : COn ⊤ (u i) (zone D d) :=
  fun x hx => h.polite i x (In.mem hx hd)

theorem sym_compact (hg : ∀ i, Deep D b (u i)) (i : Bool) {x : ℋ (X 4)} (hx : Test D x)
    {t : ℝ} (ht : Cv (x 0) t) :
    ordinary.Sym ⊤ (u i) x (D.cost x) (D.ρ x ^ b) := by
  by_cases hl : Ev (low D x)
  · obtain ⟨d, hd, hz⟩ := h.zero_uniform
    refine (thick_low S.sound).sym ((hx.in_zone hd.pos).and hl) .zero
      ((hx.in_zone hd.pos).mono fun hm => h.reg hd i _ hm) ?_
    exact .all (fun hm => (hz i _ hm.1 hm.2).symm)
  · refine hg i _ _ (hx.cv S.sound ht) ?_
    evt [hx.loc, Ev.not_iff.mpr hl] with hm hn
    exact ⟨⟨hm.lt.le, (lt_of_not_ge hn).le, hm.hi⟩, punct hm.pos⟩

/-- Transfer estimates via possibly unbounded forward shift to compact time. -/
theorem global (hg : ∀ i, Deep D b (u i)) : S.Global b u := by
  refine ⟨h, ?_⟩
  intro i x hx
  obtain ⟨T, ht⟩ := hx.time
  obtain ⟨n, hn⟩ := Ev.exists_iff.mp (Ev.all (S.center T x))
  let w : ℋ ℂ := (S.z ^ n)⁻¹
  have hw : ordinary.Dom w 1 := by
    apply Gauge.Dom.of_le
    evt [hn, ht]
    rw [sh_t, zsmul_eq_mul] at hn
    have hpos : 0 ≤ n := by price only [ht, hn, S.period_pos]
    simp only [w, norm_inv, norm_zpow, abs_one]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ S.norm_z hpos)
  obtain ⟨t, _, hc⟩ := exists_cv_mem isCompact_Icc hn
  have hy := hx.shift (n • S.L) ⟨_, hn.mono fun hn => hn.2⟩
  have hu j : ordinary.Sym ⊤ (fun y => u j (sh (n • S.L) y)) x (D.cost x) (D.ρ x ^ b) := by
    have hh := h.sym_compact hg j hy hc
    simp only [sh_cost, sh_ρ] at hh
    exact Gauge.Sym.translate hh
  have hr : ordinary.Dom w.re 1 := hw.mono_left (.all (Complex.abs_re_le_norm _))
  have hi : ordinary.Dom w.im 1 := hw.mono_left (.all (Complex.abs_im_le_norm _))
  have hm : ordinary.Sym ⊤ (fun y => spin w u i (sh (n • S.L) y)) x (D.cost x) (D.ρ x ^ b) := by
    simp only [spin_apply]
    cases i <;> simp only [spin_false, spin_true] <;> est
  refine (thick_zone S.sound).sym hx.loc hm
    (hx.loc.mono fun hm => h.reg (small S.sound) i _ hm) ?_
  evt []
  intro y hy
  exact ((h.ztwist n hy).inv (zpow_ne_zero _ S.zne) i).symm

theorem applyP : S.Seed (S.P ∘ u) where
  polite i := S.form.polite (h.polite i)
  echo := S.form.echo h.polite h.echo
  under i := S.form.under S.sound (h.under i)

theorem sub (hv : S.Seed v) : S.Seed (u - v) where
  polite i x hx := (h.polite i x hx).sub (hv.polite i x hx)
  echo := h.echo.sub hv.echo
  under i t := by simpa only [sub_zero] using! (h.under i t).sub (hv.under i t)

end Seed

variable {S}

theorem Global.tail (h : S.Global b u) : ∃ d, Small D d ∧ ∀ i, Tail D d b (u i) := by
  obtain ⟨d, hd, hz⟩ := h.zero_uniform
  exact ⟨d, hd, fun i => ⟨h.reg hd i, hz i, h.size i⟩⟩

/-- Improving the order, step `β`. -/
def ord (S : Setup D E) (b : ℝ) (n : ℕ) := b + n * S.β

theorem ord_mono (S : Setup D E) (b : ℝ) : Monotone (S.ord b) := by
  intro n m hm
  unfold ord
  price only [hm, S.gain]

theorem ord_zero (S : Setup D E) (b : ℝ) : S.ord b 0 = b := by simp [ord]

theorem ord_succ (S : Setup D E) (b : ℝ) (n : ℕ) :
    S.ord b (n+1) = S.ord b n + S.β := by
  simp [ord, add_mul, add_assoc]

theorem ord_large (S : Setup D E) (b a : ℝ) : ∃ n, a ≤ S.ord b n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((a - b)/S.β)
  rw [div_lt_iff₀ S.gain] at hn
  exact ⟨n, by unfold ord; price⟩

theorem High.ord (hb : S.High b) (n : ℕ) : S.High (S.ord b n) :=
  hb.mono (by nth_rw 1 [← S.ord_zero b]; exact S.ord_mono b (Nat.zero_le n))

/-- Damping at the tip. -/
theorem damp (hb : S.High b) (h : S.Global b u) (hp : ∀ i a, Deep D a (S.P (u i)))
    (i : Bool) (a : ℝ) : Deep D a (u i) := by
  obtain ⟨d, hd, hu⟩ := h.tail
  have ht (n : ℕ) : Tail D d (S.ord b n) (u i) := by
    induction n with
    | zero => rw [ord_zero]; exact hu i
    | succ n ih =>
      rw [ord_succ]
      exact S.improve hd (hb.ord n) ih ((h.applyP.global (fun j => hp j _)).size i)
  obtain ⟨n, hn⟩ := S.ord_large b a
  exact ((ht n).size.mono hn).deep S.sound

end Setup

/-! ## Cutting out a global correction -/

def roof (D : Drum) (x : X 4) := D.ρ x * (D.upper + 1)

def slope (D : Drum) (x : X 4) :=
  0 < D.ρ x ∧ D.v x ∈ Icc (base D x) (roof D x)

/-- Spatial support of a correction is contained in such a cap. -/
def cap (D : Drum) (ε : ℝ) :=
  {x | D.ρ x ≤ ε ∧ D.v x ∈ Icc (base D x) (roof D x)}

section Cap

variable {ε : ℝ} {x : X 4}

theorem base_ct (h : D.Sound) : Continuous (base D) :=
  h.ρ_reg.continuous.mul continuous_const

theorem roof_ct (h : D.Sound) : Continuous (roof D) :=
  h.ρ_reg.continuous.mul continuous_const

theorem cap_closed (h : D.Sound) (ε : ℝ) : IsClosed (cap D ε) := by
  have hv : Continuous D.v := continuous_iff_continuousAt.mpr fun y => (v_smooth D y).continuousAt
  exact (isClosed_le h.ρ_reg.continuous continuous_const).inter
    ((isClosed_le (base_ct h) hv).inter (isClosed_le hv (roof_ct h)))

theorem cap_mono (h : ε ≤ d) : cap D ε ⊆ cap D d :=
  fun _ hx => ⟨hx.1.trans h, hx.2⟩

theorem slope_pos (h : D.Sound) (hp : x ∈ D.punct)
    (hx : D.v x ∈ Icc (base D x) (roof D x)) : 0 < D.ρ x := by
  apply h.ρ_pos.mpr
  intro hz
  have hv : D.v x = 0 := by simpa [base, roof, Drum.ρ, hz] using hx
  apply hp
  simpa [hz, hv, Drum.axis] using congrArg X.tail (D.pt_proj x).symm

theorem cap_miss (h : D.Sound) (hp : x ∈ D.punct) :
    ∃ ε > 0, x ∉ cap D ε := by
  by_cases hx : D.v x ∈ Icc (base D x) (roof D x)
  · have hv := slope_pos h hp hx
    exact ⟨_, half_pos hv, fun hm => (half_lt_self hv).not_ge hm.1⟩
  · exact ⟨1, one_pos, fun hm => hx hm.2⟩

theorem cap_in (hd : Small D d) (he : ε < d) (hx : x ∈ D.wedge ∩ D.punct)
    (hm : x ∈ cap D ε) : In D d x := by
  have hp := slope_pos hd.toSound hx.2 hm.2
  have hl := hm.1.trans_lt he
  have hb := ((base_mem hd.toSound hp (hl.le.trans hd.le)).1).trans_le hm.2.1
  have hu : D.v x ≤ D.ρ x * (D.upper + 2) :=
    hm.2.2.trans (by unfold roof; price only [hp])
  have hc := cove20 hd.toSound (cove hd.toSound (hl.le.trans hd.le) hb.le hu)
  exact ⟨hp, hl, hb, (hd.wedge_on_cove hc).mp hx.1⟩

end Cap

def tap (D : Drum) (ε : ℝ) (x : X 4) :=
  Real.smoothTransition (2 - 2 * (ε⁻¹ * D.ρ x))

open Classical in
/-- We can just truncate sharply in slope: the lower edge falls in an open
set of vanishing, the upper edge beyond the zone. -/
def mask (D : Drum) (ε : ℝ) (x : X 4) :=
  if slope D x then tap D ε x else 0

def cut (D : Drum) (ε : ℝ) (f : X 4 → E) (x : X 4) :=
  mask D ε x • f x

section Cut

variable {x : X 4} {ε : ℝ}

theorem tap_one (he : 0 < ε) (hx : D.ρ x < ε/2) : tap D ε x = 1 :=
  Real.smoothTransition.one_of_one_le (by price +ideal)

theorem tap_reg (h : D.Sound) (ε : ℝ) (hp : 0 < D.ρ x) : CAt ⊤ (tap D ε) x := by
  unfold tap
  refine CAt.chain (f := fun y => 2 - 2 * (ε⁻¹ * D.ρ y))
    Real.smoothTransition.contDiff.contDiffAt ?_
  est [ρ_smooth h hp]

set_option backward.isDefEq.respectTransparency.types false in
theorem mask_shift (D : Drum) (ε t : ℝ) (x : X 4) :
    mask D ε (sh t x) = mask D ε x := by
  simp only [mask, slope, base, roof, tap, sh_v, sh_ρ]

theorem mask_support (he : 0 < ε) (hn : mask D ε x ≠ 0) :
    x ∈ cap D ε ∩ D.punct := by
  unfold mask at hn
  split at hn
  next h =>
    refine ⟨⟨?_, h.2⟩, punct h.1⟩
    by_contra! hr
    exact hn (Real.smoothTransition.zero_of_nonpos (by price +ideal))
  next => exact False.elim (hn rfl)

theorem cut_germ (hd : Small D d) (hf : Tail D d b f) (ε : ℝ) (hx : In D d x) :
    cut D ε f =ᶠ[𝓝 x] fun y => tap D ε y • f y := by
  have cr := hd.ρ_reg.continuous.continuousAt (x := x)
  have cb : ContinuousAt (bot D) x := cr.mul continuousAt_const
  have cv := (v_smooth D x).continuousAt
  have hv : D.v x < roof D x := by unfold roof; price only [hx.upper, hx.pos]
  filter_upwards [cr (Ioo_mem_nhds hx.pos hx.lt), cb.eventually_lt cv hx.bot,
    cv.eventually_lt (roof_ct hd.toSound).continuousAt hv] with y hr hb hu
  unfold cut mask
  split
  · rfl
  next hy =>
    have hl : D.v y ≤ base D y := le_of_not_ge fun h => hy ⟨hr.1, h, hu.le⟩
    have hlo := hl.trans (base_mem hd.toSound hr.1 (hr.2.le.trans hd.le)).2.le
    simp [hf.zero y ⟨hr.1, hr.2, hb, hlo.trans (hd.lo_le_hi _)⟩ hlo]

theorem cut_germ_zero (h : D.Sound) (f : X 4 → E) (he : 0 < ε) (hx : x ∉ cap D ε) :
    cut D ε f =ᶠ[𝓝 x] 0 := by
  filter_upwards [(cap_closed h ε).isOpen_compl.mem_nhds hx] with y hy
  have hz : mask D ε y = 0 := by
    by_contra h
    exact hy (mask_support he h).1
  simp [cut, hz]

variable (hd : Small D d) (he : ε ∈ Ioo 0 d)
include hd he

theorem cut_polite (hf : Tail D d b f) : Polite D (cut D ε f) := by
  intro x hx
  by_cases hm : x ∈ cap D ε
  · have hz := cap_in hd he.2 hx hm
    exact ((tap_reg hd.toSound ε hz.pos).smul (hf.reg _ hz)).congr_of_eventuallyEq
      (cut_germ hd hf ε hz)
  · exact contDiffAt_const.congr_of_eventuallyEq (cut_germ_zero hd.toSound f he.1 hm)

theorem cut_core (hf : Tail D d b f) :
    EqOn (cut D ε f) 0 (D.core ∩ D.punct) := by
  intro x hx
  by_cases h : mask D ε x = 0
  · simp [cut, h]
  · have hz := cap_in hd he.2 ⟨hd.core_subset_wedge hx.1, hx.2⟩ (mask_support he.1 h).1
    simp [cut, hf.zero x hz ((hz.core hd).mp hx.1)]

theorem cut_eq (hf : Tail D d b f) : EqOn (cut D ε f) f (zone D (ε/2)) := by
  intro x hx
  change In D _ _ at hx
  rw [(cut_germ hd hf ε (hx.mono (by price only [he]))).self_of_nhds]
  dsimp only
  rw [tap_one he.1 hx.lt, one_smul]

theorem cut_echo {L : ℝ} {z : ℂ}
    (ht : ∀ x, In D d x → Twist z u x (sh L x)) :
    Echo D L z (fun i => cut D ε (u i)) := by
  intro x hx i
  change cut D ε (u i) (sh L x) = _
  simp only [spin_apply, cut, mask_shift, spin_smul]
  by_cases h : mask D ε x = 0
  · simp [h]
  · rw [ht x (cap_in hd he.2 hx (mask_support he.1 h).1) i, spin_apply]

end Cut

theorem cut_sym (hd : Small D d) (hf : Tail D d b f) {ε : ℋ ℝ} (he : Ev (0 < ε))
    {x : ℋ (X 4)} (hx : Test D x) :
    ordinary.Sym ⊤ (cut D ε f) x (D.cost x) (D.ρ x ^ b) := by
  by_cases hm : Ev (x ∈ cap D ε)
  · have hh : ordinary.Sym ⊤ (fun y => 2 - 2 * (ε⁻¹ * D.ρ y)) x (D.cost x) 1 := by
      have hl := hm.mono fun h => h.1
      est [sym_ρ hd.toSound hx.pos]
      dominance +logs [hx.pos]
    obtain ⟨a, ha⟩ := hh.val.exists_cv
    have ht := sym_cv ha (Real.smoothTransition.contDiff.contDiffAt (x := a))
    have hs : ordinary.Sym ⊤ (tap D ε) x (D.cost x) 1 :=
      ht.comp (f := fun y => 2 - 2 * (ε⁻¹ * D.ρ y)) (x := x) hh.drift.fits_one
    refine ((hs.smul (hf.size x hx)).mono (by dominance)).congr ?_
    evt [hx.in_zone hd.pos] with hx
    exact cut_germ hd hf ε hx
  · refine Gauge.Sym.zero.congr ?_
    evt [he, Ev.not_iff.mpr hm] with he hm
    exact cut_germ_zero hd.toSound f he hm

def tiny (n : ℕ) : ℝ := (1/2 : ℝ) ^ n

theorem tiny_pos (n : ℕ) : 0 < tiny n := by unfold tiny; positivity

theorem tiny_sum : Summable tiny := summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- Quantitative control, with loss of one order and gain of
a summable numerical factor. -/
def Quiet (D : Drum) (n : ℕ) (b : ℝ) (f : X 4 → E) :=
  ∀ x, In D D.tail x → x 0 ≤ n →
  ∀ w : List (Fin 4), w.length ≤ n →
    ‖pds w f x‖ ≤ |tiny n * D.ρ x ^ (b - 1) * (w.map (D.cost x)).prod|

omit [NormedSpace ℝ E] in
theorem ease (n : ℕ) {x : ℋ (X 4)} (hx : Test D x) {a : ℋ ℝ} {v : ℋ E}
    (h : ordinary.Dom v (D.ρ x ^ b * a)) :
    Ev (‖v‖ ≤ |tiny n * D.ρ x ^ (b - 1) * a|) := by
  obtain ⟨C, hc⟩ := h
  have cs : Cv (C * D.ρ x) 0 := by simpa using hx.small.const_mul C
  evt [cs.ev (eventually_lt_nhds (tiny_pos n)), hx.pos, hc] with hs hp hc
  price +logs only [hs, hp, hc, tiny_pos n]

theorem cut_quiet (hd : Small D d) (hf : Tail D d b f) (n : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Quiet D n b (cut D ε f) := by
  apply eventually_of_follows
  intro ε hε
  obtain ⟨hc, hp⟩ := tendsto_nhdsWithin_iff.mp hε
  change Ev (0 < ε) at hp
  refine Ev.forall_imp.mpr fun x hx => Ev.imp_iff.mpr fun ht => Ev.forall_words fun w _ => ?_
  by_cases hm : Ev (x ∈ cap D ε)
  · have htest : Test D x := by
      refine ⟨hx, ?_, _, ht⟩
      exact squeeze_zero' (hx.mono fun h => h.pos.le) (hm.mono fun h => h.1) hc
    exact ease n htest ((cut_sym hd hf hp htest).bound w le_top)
  · evt [hp, Ev.not_iff.mpr hm] with hp hm
    rw [pds_congr _ (cut_germ_zero hd.toSound f hp hm)]
    change ‖pds w (fun _ => (0 : E)) x‖ ≤ _
    rw [pds_zero, norm_zero]
    exact abs_nonneg _

omit [NormedSpace ℝ E] in
theorem under_of_core (h : D.Sound) (hf : EqOn f 0 (D.core ∩ D.punct)) : Under D f 0 :=
  fun _ => (hf.eventuallyEq.filter_mono inf_le_right).filter_mono (inlet_lower h)

namespace Setup

variable [CompleteSpace E] (S : Setup D E)

/-! ## Borel summation -/

/-- A term satisfying the support and quantitative conditions needed
for summation. -/
structure Piece (n : ℕ) (b : ℝ) (u : Bool → X 4 → E) : Prop extends S.Global b u where
  quiet : ∀ i, Quiet D n b (u i)
  support : ∀ i x, x ∉ cap D (tiny n) ∩ D.punct → u i x = 0
  core : ∀ i, EqOn (u i) 0 (D.core ∩ D.punct)

theorem cut_piece (n : ℕ) (hd : Small D d) (hu : ∀ i, Tail D d b (u i))
    (ht : ∀ x, In D d x → Twist S.z u x (sh S.L x)) :
    ∃ ε ∈ Ioo 0 d, S.Piece n b (cut D ε ∘ u) := by
  have hh := eventually_all.mpr fun i => cut_quiet hd (hu i) n
  have he : ∀ᶠ ε in 𝓝[>] 0, ε ∈ Ioo 0 d := Ioo_mem_nhdsGT hd.pos
  have hm : ∀ᶠ ε in 𝓝[>] 0, ε ∈ Ioc 0 (tiny n) := Ioc_mem_nhdsGT (tiny_pos n)
  obtain ⟨ε, hh, he, hm⟩ := (hh.and (he.and hm)).exists
  have hc i := cut_core hd he (hu i)
  have hs : S.Seed (cut D ε ∘ u) :=
    ⟨fun i => cut_polite hd he (hu i), cut_echo hd he ht, fun i => under_of_core S.sound (hc i)⟩
  have hz i : Size D b (cut D ε (u i)) := fun _ hx =>
    cut_sym hd (hu i) (ε := ε) (Ev.const_iff.mpr he.1) hx
  refine ⟨ε, he, ⟨hs, hz⟩, hh, ?_, hc⟩
  intro i x hx
  have hz : mask D ε x = 0 := by
    by_contra h
    obtain ⟨hc, hp⟩ := mask_support he.1 h
    exact hx ⟨cap_mono hm.2 hc, hp⟩
  simp [cut, hz]

/-- One correction: solve the model with twist, cut off sufficiently small
and improve the order of the error. -/
theorem correct (n : ℕ) (hb : S.High b) (hv : S.Global (b-1) v) :
    ∃ u, S.Piece n b u ∧ S.Global (b + S.β - 1) (v - S.P ∘ u) := by
  obtain ⟨d, hd, hz⟩ := hv.tail
  obtain ⟨w, hw, hwv, ht⟩ :=
    S.onto_twist hd hb hz fun _ hx => hv.twist (hx.mono hd.le)
  obtain ⟨ε, he, hu⟩ := S.cut_piece n hd hw ht
  let u := cut D ε ∘ w
  have hs : S.Seed (v - S.P ∘ u) := hv.sub hu.applyP
  have le : ε/2 ≤ d := by price only [he]
  have hsm : Small D (ε/2) := ⟨S.sound, half_pos he.1, le.trans hd.le⟩
  refine ⟨u, hu, hs, ?_⟩
  intro i
  have heq : EqOn (S.I (u i)) (v i) (zone D (ε/2)) :=
    (S.I_congr (thick_zone S.sound) (hu.reg hsm i)
      (fun _ hx => (hw i).reg _ (In.mono hx le))
      (cut_eq hd he (hw i))).trans (fun _ hx => hwv i (In.mono hx le))
  have hf : Size D (b + S.β - 1) (-(S.P (u i) - S.I (u i))) :=
    fun x hx => (S.size_error (hu.size i) x hx).neg
  apply hf.congr hsm (hs.reg hsm i)
  intro x hx
  simp [heq hx]

/-- A sequence of corrections, tracking the residual. -/
structure Series (b : ℝ) where
  term : ℕ → Bool → X 4 → E
  rem : ℕ → Bool → X 4 → E
  piece (n) : S.Piece n (S.ord b n) (term n)
  resid (n) : S.Global (S.ord b n - 1) (rem n)
  step (n) : rem (n+1) = rem n - S.P ∘ term n

theorem series (hb : S.High b) (hv : S.Global (b-1) v) :
    ∃ Q : S.Series b, Q.rem 0 = v := by
  let A (n : ℕ) := {v // S.Global (S.ord b n - 1) v}
  choose w hw hg using fun (n : ℕ) (a : A n) => S.correct n (hb.ord n) a.property
  let next (n : ℕ) (a : A n) : A (n+1) := ⟨a.val - S.P ∘ w n a, by
    rw [ord_succ]
    exact hg n a⟩
  let R (n : ℕ) : A n := Nat.rec (motive := A) ⟨v, by simpa [ord_zero]⟩ next n
  exact ⟨⟨fun n => w n (R n), fun n => (R n).val, fun n => hw n _, fun n => (R n).property,
    fun _ => rfl⟩, rfl⟩

namespace Series

variable {S} (Q : S.Series b)

/-- Tail sum from term `N` inclusive. -/
def total (N : ℕ) (i : Bool) (x : X 4) :=
  ∑' k, Q.term (N+k) i x

theorem locally_fin (N : ℕ) (i : Bool) {x : X 4} (hx : x ∈ D.punct) :
    ∃ t : Finset ℕ, ∀ᶠ y in 𝓝 x, ∀ k ∉ t, Q.term (N+k) i y = 0 := by
  obtain ⟨ε, he, hm⟩ := cap_miss S.sound hx
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (tiny_sum.tendsto_atTop_zero.eventually (eventually_lt_nhds he))
  refine ⟨Finset.range K, ?_⟩
  filter_upwards [(cap_closed S.sound ε).isOpen_compl.mem_nhds hm] with y hy k hk
  have hl : K ≤ k := by simpa using hk
  apply (Q.piece _).support
  exact fun h => hy (cap_mono (hK (N+k) (by omega)).le h.1)

theorem finite_germ (N : ℕ) (i : Bool) {x : X 4} (hx : x ∈ D.punct) :
    ∃ t : Finset ℕ, Q.total N i =ᶠ[𝓝 x] fun y => ∑ k ∈ t, Q.term (N+k) i y := by
  obtain ⟨t, ht⟩ := Q.locally_fin N i hx
  exact ⟨t, ht.mono fun _ h => tsum_eq_sum h⟩

theorem summable (N : ℕ) (i : Bool) (x : X 4) :
    Summable (fun k => Q.term (N+k) i x) := by
  by_cases hx : x ∈ D.punct
  · obtain ⟨t, ht⟩ := Q.locally_fin N i hx
    exact (hasSum_sum_of_ne_finset_zero ht.self_of_nhds).summable
  · simp [(fun k => (Q.piece k).support i x (fun h => hx h.2))]

theorem total_step (N : ℕ) (i : Bool) :
    Q.total N i = Q.term N i + Q.total (N+1) i := by
  funext x
  simpa only [total, Pi.add_apply, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1] using
    (Q.summable N i x).tsum_eq_zero_add

theorem total_seed (N : ℕ) : S.Seed (Q.total N) where
  polite i x hx := by
    obtain ⟨t, ht⟩ := Q.finite_germ N i hx.2
    exact (ContDiffAt.sum fun k _ => (Q.piece (N+k)).polite i x hx).congr_of_eventuallyEq ht
  under i := by
    refine under_of_core S.sound fun x hx => ?_
    simp [total, fun k => (Q.piece k).core i hx]
  echo x hx i := by
    simp only [spin, total, Pi.add_apply, Pi.smul_apply, fun k => (Q.piece k).echo x hx i]
    exact (((Q.summable N false x).hasSum.const_smul _).add
      ((Q.summable N true x).hasSum.const_smul _)).tsum_eq

/-- At standard indices use the original bound; at infinite indices
the one-order loss in the quantitative bound is immaterial. -/
theorem term_sym (N : ℕ) (i : Bool) {x : ℋ (X 4)} (hx : Test D x)
    (k : ℋ ℕ) (hk : Ev (N ≤ k)) :
    ordinary.Sym ⊤ (Q.term k i) x (D.cost x) (tiny k * D.ρ x ^ S.ord b N) := by
  by_cases h : ∀ n : ℕ, Ev (n ≤ k)
  · have hs : ordinary.Sym ⊤ (Q.term k i) x (D.cost x) (tiny k * D.ρ x ^ (S.ord b k - 1)) := by
      obtain ⟨T, ht⟩ := hx.time
      obtain ⟨m, hm⟩ := exists_nat_gt T
      refine ⟨.of_ev (hx.loc.mono fun hz => (Q.piece _).reg (small S.sound) i _ hz), ?_⟩
      intro w _ _
      apply Gauge.Dom.of_le
      evt [hx.loc, ht, h m, h w.length] with hz ht hm' hw
      exact (Q.piece k).quiet i _ hz ((ht.trans hm.le).trans (by exact_mod_cast hm')) w hw
    refine hs.mono (Gauge.Dom.mul .refl ?_)
    obtain ⟨m, hm⟩ := S.ord_large b (S.ord b N + 1)
    exact order_dom hx ((h m).mono fun hk => le_sub_iff_add_le.mpr (hm.trans (S.ord_mono b hk)))
  · obtain ⟨m, hm⟩ := not_forall.mp h
    obtain ⟨n, _, he⟩ := Ev.exists_mem_const (finite_Iio m)
      (x := k) ((Ev.not_iff.mpr hm).mono fun h => not_le.mp h)
    have hl : N ≤ n := Ev.const_iff.mp (by evt [he, hk]; rwa [he] at hk)
    have hs := ((Q.piece n).size i).mono (S.ord_mono b hl) x hx
    refine (hs.mono ?_).congr (by evt [he]; rw [he])
    have ht : ordinary.Dom ((tiny n)⁻¹ : ℋ ℝ) 1 := .const _
    dominance only [ht, tiny_pos n, he.mono (congrArg tiny)]

theorem sum_dom (N : ℕ) (r : ℋ ℝ) :
    ordinary.SumDom (fun k => tiny (N+k) * r) r := by
  have hs : Summable (fun k => ‖tiny (N+k)‖) :=
    tiny_sum.norm.comp_injective (show Function.Injective (fun k => N+k) from
      fun _ _ h => Nat.add_left_cancel h)
  constructor
  · evt []
    simp only [norm_mul]
    exact hs.mul_right _
  · simp only [norm_mul, tsum_mul_right]
    exact ((Gauge.Dom.const _).mul (by dominance : ordinary.Dom ‖r‖ r)).trans (by dominance)

/-- The sum retains the order by summing symbols with summable weights. -/
theorem total_global (N : ℕ) : S.Global (S.ord b N) (Q.total N) := by
  refine ⟨Q.total_seed N, ?_⟩
  intro i x hx
  obtain ⟨t, ht⟩ := Ev.exists_iff.mp
    (hx.loc.mono fun hz => Q.finite_germ N i (punct hz.pos))
  exact (Gauge.sym_finsetSum_of_sumDom (f := fun y k => Q.term (N+k) i y)
    t (sum_dom N _) (fun k _ => Q.term_sym N i hx _ (.all (Nat.le_add_right ..)))).congr ht

def defect (N : ℕ) := Q.rem N - S.P ∘ Q.total N

theorem defect_global (N : ℕ) : S.Global (S.ord b N - 1) (Q.defect N) := by
  refine ⟨(Q.resid N).sub (Q.total_seed N).applyP, ?_⟩
  intro i x hx
  exact ((Q.resid N).size i x hx).sub
    (S.size_P ((Q.total_global N).size i) x hx)

theorem telescope (i : Bool) (N : ℕ) :
    EqOn (Q.defect N i) (Q.defect 0 i) (D.wedge ∩ D.punct) := by
  induction N with
  | zero => intro _ _; rfl
  | succ n ih =>
    refine EqOn.trans ?_ ih
    intro x hx
    have he := (S.form.add_germ hx
      (((Q.piece n).polite i x hx).lower le_top)
      (((Q.total_seed (n+1)).polite i x hx).lower le_top) .rfl).self_of_nhds
    simp only [defect, Q.step n, Pi.sub_apply, Function.comp_apply]
    rw [Q.total_step n, he, Pi.add_apply, sub_add_eq_sub_sub]

theorem flat (i : Bool) (a : ℝ) : Deep D a (Q.defect 0 i) := by
  obtain ⟨N, hn⟩ := S.ord_large b (a+1)
  have hd := small S.sound
  have hs := ((Q.defect_global N).size i).mono (le_sub_iff_add_le.mpr hn)
  exact (hs.congr hd ((Q.defect_global 0).reg hd i)
    (fun _ hx => Q.telescope i N (In.mem hx hd))).deep S.sound

end Series

/-- Borel lifting, with conormal remainder and flat defect. -/
theorem borel (hb : S.High b) (hv : S.Global (b-1) v) :
    ∃ u, S.Global b u ∧ ∀ i a, Deep D a (v i - S.P (u i)) := by
  obtain ⟨Q, he⟩ := S.series hb hv
  refine ⟨Q.total 0, ?_, ?_⟩
  · simpa only [ord_zero] using Q.total_global 0
  · rw [← he]
    exact Q.flat

end Setup

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Indix
