module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalProgramFast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationParams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationPack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationSimple
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.RecordApprox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Hardware and advice

Select firmware, a generic station at the script-prescribed rate, and a
converging sequence of simple recipes at this station. See Vp.

These choices are first made for ordinary stations. We use priming, solver
and persistence; the genericity construction enters just via the
spotlight. For forcing the preset and firmware, perturb a primed
station and run the solver. No rationality is needed of the result of
solving: we round only solver inputs, and in particular the knobs to
preset are locked in the recipe. At this stage tape can remain in the
class with compact primitives. After genericity we start rounding tape
as well, with band-limited approximants.

In fact this step allows a band of κ's.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
noncomputable section
open scoped FilterAll

section
namespace Advice
open scoped Ultra.UPar

open Ultra Filter Topology Cal
open scoped FastInstances Weyl.Fast

variable {θ : Turf} {s : Console θ} {c : Recipe} {n : ℕ}

/-! ## Transcribing recipes -/

def toll (m : ℕ) : ℝ := (↑m + 1)⁻¹

lemma toll_pos (m : ℕ) : 0 < toll m := by unfold toll; positivity

lemma toll_little {m : Hy ℕ} (h : Near atTop m) :
    toll m ≺₀[Budget.base] 1 := by
  rw [Budget.little_base, little_one_iff, ← near_zero_iff]
  have : Tendsto toll atTop (𝓝 0) := by
    unfold toll
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact this.comp h.tendsto

lemma pick (x : ℝ) {ε : ℝ} (h : 0 < ε) : ∃ q : ℚ, dist (q : ℝ) x < ε := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (lt_add_of_pos_right x h)
  refine ⟨q, ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h₁)]
  exact sub_lt_iff_lt_add'.mpr h₂

structure Rationalized (m : ℕ) (x y : ℝ) : Prop where
  rat : ∃ q : ℚ, y = q
  fix : (∃ q : ℚ, x = q) → y = x
  le : |y - x| ≤ toll m

lemma rat_exists (m : ℕ) (x : ℝ) : ∃ y, Rationalized m x y := by
  by_cases h : ∃ q : ℚ, x = q
  · exact ⟨x, h, fun _ => rfl, by simpa using (toll_pos m).le⟩
  · obtain ⟨q, hq⟩ := pick x (toll_pos m)
    exact ⟨q, ⟨q, rfl⟩, fun e => (h e).elim, hq.le⟩

def writeQ (m : ℕ) (x : ℝ) := (rat_exists m x).choose

lemma spec (m x) : Rationalized m x (writeQ m x) := (rat_exists m x).choose_spec

lemma write_zero (m : ℕ) : writeQ m 0 = 0 :=
  (spec m 0).fix ⟨0, by simp⟩

section
variable (T : ℕ → Page → Page)

def row (m : ℕ) (e : Entry) : Entry :=
  (T m e.1, (fun j i => writeQ m (e.2.1 j i)), fun k => writeQ m (e.2.2 k))

def draft (m : ℕ) (c : Recipe) : Recipe where
  seed := row T m c.seed
  wires i := T m (c.wires i)
  rods j := row T m (c.rods j)
  bias := c.bias

lemma row_ready (m : ℕ) {P east job} {e : Entry} (h : e.Ready P east job) :
    (row T m e).Ready P east job where
  valid := ⟨fun j => funext fun i =>
      congrArg (writeQ m) (congrFun (h.valid.1 j) i),
    fun j i hi => (congrArg (writeQ m) (h.valid.2 j i hi)).trans (write_zero m)⟩
  off k hk := (congrArg (writeQ m) (h.off k hk)).trans (write_zero m)

lemma row_le (m : ℕ) {e : Entry}
    (h : Page.gauge (Page.cost θ) (T m e.1 - e.1) (toll m)) :
    Entry.gauge θ (row T m e - e) (toll m) :=
  ⟨h, ⟨(toll_pos m).le, fun _ => ⟨(toll_pos m).le, fun _ => (spec m _).le⟩⟩,
    (toll_pos m).le, fun _ => (spec m _).le⟩

lemma routed (m : ℕ) (h : c.Routed s) : (draft T m c).Routed s where
  seed := row_ready T m h.seed
  rods i := row_ready T m (h.rods i)
  locked i k hk := (congrArg (writeQ m) (h.locked i k hk)).trans (write_zero m)

lemma tapes {m B} {g : Page → Prop} (h : c.Tapes B n (fun p => g (T m p))) :
    (draft T m c).Tapes B n g :=
  ⟨h.seed, h.wires, h.rods⟩

lemma faint (hc : c.Routed s) {R} (hR : 0 < R)
    (hf : ∀ m, (draft T m c).Tapes s.board n (Page.In R))
    (ht : ∀ m, c.Tapes s.board n (fun p =>
      Page.gauge (Page.cost θ) (T m p - p) (toll m)))
    {m : Hy ℕ} (hm : Near atTop m) (r : ℕ) :
    c.Faint s n r (draft T m c) where
  routed := Ev.of_forall (routed T _ hc)
  footprint := ⟨R, hR, Ev.of_forall (hf _)⟩
  seed := ⟨_, Ev.of_forall (row_le T _ (ht _).seed), toll_little hm⟩
  wires i := ⟨_, Ev.of_forall ((ht _).wires i), toll_little hm⟩
  rods i := ⟨_, Ev.of_forall (row_le T _ ((ht _).rods i)), toll_little hm⟩
  bias i j := by
    simp only [draft, sub_self, strict_zero_iff]
    exact Ev.of_forall one_ne_zero

end

lemma preview (hc : c.Legal s n) {m : Hy ℕ} (hm : Near atTop m) (r : ℕ) :
    c.Faint s n r (draft (fun _ => id) m c) := by
  obtain ⟨R, hR, h⟩ := hc.2
  refine faint _ hc.1 hR (fun _ => tapes _ h) (fun j => h.mono fun p _ => ?_) hm r
  rw [sub_self]
  have hv := Page.gauge_valid (Page.cost θ)
  exact hv.mono hv.zero (toll_pos j).le

/-! ## Firmware

At priming we can perturb through arbitrary rates sufficiently close,
while choosing recordable settings and rational presets. Use this to
choose firmware.
-/

def prefeed (d : Desk θ) (m : ℕ) (w e : Ha.Setup) (r : Frame.Rates) : Feed where
  west := w
  east := e
  rates := r
  recipe := draft (fun _ => id) m d.recipe
  k := 0
  slip := 0
  tilt := 0

section
variable [Ha.Recorder]

lemma preview_preset {d : Desk θ} (hrout : d.recipe.Routed d.base)
    {m w e r} {t : Shot θ d.n d.B}
    (hw : Ha.Recordable d.base.P w) (he : Ha.Recordable d.base.P e)
    (h : t.Cast d.base (prefeed d m w e r)) :
    t.Preset where
  west := by rw [h.period, Take.setup, h.scene]; exact hw
  east := by rw [h.period, h.east]; exact he
  presets k hk := by
    rw [h.job] at hk
    have routed' : (prefeed d m w e r).recipe.Routed d.base := routed _ _ hrout
    rw [h.knobs, routed'.preset _ hk]
    exact (spec m _).rat

variable [DeskService] [Cusp.Engine] [DeskAPI] [Costumer] [CostumerAPI] [Ha.RecordApprox]

lemma perturb {e : Env} {d} (h : Staffed e d) :
    ∀ᶠ r in 𝓝 d.base.rates, ∃ s, Primed e s ∧ s.Preset ∧
      s.P = d.base.P ∧ s.rates = r := by
  have a := CostumerAPI.gift h
  have legal := DeskAPI.legal a.works
  obtain ⟨u, v, hu, hv, huv⟩ :=
    Ha.RecordApprox.dense (DeskAPI.air a.works).union.cipher
  obtain ⟨m, hm⟩ := exists_near (atTop : Filter ℕ)
  apply eventually_iff_near.mpr
  intro r hr
  let x : Hy Feed := prefeed d m (u m) (v m) r
  have rates : ‖r - d.base.rates‖ ≺₀ 1 := by
    simp only [← dist_eq_norm, little_one_iff]
    exact near_nhds_iff.mp hr
  have variant : d.Variant x :=
    { cipher := Ev.of_forall (huv _)
      west := hu.approx le_top hm.tendsto
      east := hv.approx le_top hm.tendsto
      recipe := preview legal hm _
      rates := rates
      range := Ev.of_forall (Or.inl ⟨rfl, rfl⟩)
      baffled := fun _ => a.baffled
      freq := by simpa only [x, prefeed, inv_zero] using (Little.zero (y := 1))
      slip := dialGauge_valid.evValid.zero
      tilt := dialGauge_valid.evValid.zero }
  let t : Hy (Shot e.θ d.n d.B) := d.deck.play x 0
  have flow : d.Flow x 0 t := DeskAPI.play a.works variant (by simp only [norm_zero]; exact .zero)
  have built : Ev (Page.Built e.θ t.tape) := flow.cast.mono fun hc => by
    rw [hc.tape]
    have hb : x.recipe.Built d.base d.n := tapes _ a.built
    exact hb.play ..
  have primed := CostumerAPI.persist h flow (Ev.of_forall ⟨rfl, rfl, rfl⟩) built
  exact filter_all _i =>
    let hc := ¡flow.cast
    ⟨_, ¡primed, preview_preset legal.1 (hu.code _) (hv.code _) hc, hc.period, hc.rates⟩

end

def dials (p : ℝ × ℝ × ℝ × ℝ) : Frame.Rates :=
  (p.1, ![p.1 * p.2.1, p.1 * p.2.2.1], p.2.2.2)

lemma either : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

lemma dials_continuous : Continuous dials := by
  refine continuous_fst.prodMk ((continuous_pi ?_).prodMk continuous_snd.snd.snd)
  intro i
  rcases either i with rfl | rfl
  · exact continuous_fst.mul continuous_snd.fst
  · exact continuous_fst.mul continuous_snd.snd.fst

lemma dials_eq {r : Frame.Rates} {a} (h : r.Valid a) :
    dials (r.κ, r.α 0, r.α 1, r.ω) = r := by
  refine Frame.Rates.ext rfl (funext fun i => ?_) rfl
  rcases either i with rfl | rfl
  · exact h.κ_mul_α 0
  · exact h.κ_mul_α 1

lemma widen (x : ℝ) {ε : ℝ} (h : 0 < ε) :
    ∃ lo hi : ℚ, lo < hi ∧ ∀ y ∈ Set.Icc (lo : ℝ) hi, dist y x < ε := by
  obtain ⟨hi, h₁, h₂⟩ := exists_rat_btwn (lt_add_of_pos_right x h)
  obtain ⟨lo, h₀, h₃⟩ := exists_rat_btwn h₁
  refine ⟨lo, hi, Rat.cast_lt.mp h₃, fun y hy => ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (h₀.trans_le hy.1))]
  exact sub_lt_iff_lt_add'.mpr (hy.2.trans_lt h₂)

lemma choose_dials {r : Frame.Rates} {a} (h : r.Valid a) (hκ : r.κ < 2)
    {p : Frame.Rates → Prop} (hp : ∀ᶠ r' in 𝓝 r, p r') :
    ∃ k l lo hi b w : ℚ, k < l ∧ lo < hi ∧ ∀ κ ∈ Set.Icc k l,
      (κ : ℝ) ∈ Set.Ioo 0 2 ∧ ∀ y ∈ Set.Icc (lo : ℝ) hi, p (dials (κ, y, b, w)) := by
  let x := (r.κ, r.α 0, r.α 1, r.ω)
  have hd : Tendsto dials (𝓝 x) (𝓝 r) :=
    (dials_eq h) ▸ dials_continuous.continuousAt (x := x)
  have he := (hd.eventually hp).and
    (continuous_fst.continuousAt (x := x) (Ioo_mem_nhds h.κ_pos hκ))
  obtain ⟨ε, hε, hh⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨k, l, hkl, hk⟩ := widen r.κ hε
  obtain ⟨lo, hi, hlt, hy⟩ := widen (r.α 0) hε
  obtain ⟨b, hb⟩ := pick (r.α 1) hε
  obtain ⟨w, hw⟩ := pick r.ω hε
  refine ⟨k, l, lo, hi, b, w, hkl, hlt, fun κ hmκ => ?_⟩
  have hκ' := hk κ ⟨Rat.cast_le.mpr hmκ.1, Rat.cast_le.mpr hmκ.2⟩
  have mem : ∀ y ∈ Set.Icc (lo : ℝ) hi,
      ((κ : ℝ), y, (b : ℝ), (w : ℝ)) ∈ Metric.ball x ε := by
    intro y hmem
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hκ', hy y hmem, hb, hw⟩
  exact ⟨(hh (mem _ ⟨le_rfl, Rat.cast_le.mpr hlt.le⟩)).2,
    fun y hmem => (hh (mem y hmem)).1⟩

lemma κ_small {r : Frame.Rates} (hθ : θ.Valid) (h : r.Valid θ.a)
    (hp : |r.s - θ.Splan| < (θ.S : ℝ)⁻¹) : r.κ < 2 := by
  have h₁ : (θ.S : ℝ)⁻¹ + 2 < θ.Splan := by
    unfold Turf.Splan
    upar at hθ.tower
  rw [← inv_inv (2 : ℝ), lt_inv_comm₀ h.κ_pos (by norm_num)]
  unfold Frame.Rates.s at hp
  linarith only [(abs_lt.mp hp).1, h₁]

section
variable [Ha.Recorder]

public structure Fits (f : Firmware) (a : ℝ) (s : Console θ) : Prop where
  period : s.P = f.P * Real.log 2
  κ : s.rates.κ = f.κ
  alpha1 : s.rates.α 0 = a
  rat : ∃ b w : ℚ, s.rates.α 1 = b ∧ s.rates.ω = w
  preset : s.Preset

lemma Fits.preserved {f a} (h : Fits f a s) {t} (hp : Console.Preserves t s) :
    Fits f a t where
  period := hp.period.trans h.period
  κ := by rw [hp.rates]; exact h.κ
  alpha1 := by rw [hp.rates]; exact h.alpha1
  rat := by rw [hp.rates]; exact h.rat
  preset :=
    { west := by rw [hp.period, Take.setup, hp.scene]; exact h.preset.west
      east := by rw [hp.period, hp.east]; exact h.preset.east
      presets := fun k hk => by
        rw [hp.job] at hk
        rw [hp.presets k hk]
        exact h.preset.presets k hk }

variable [Costumer]

public structure Cartridge (e : Env) (bY : ℕ) (f : Firmware) : Prop where
  valid : f.Valid
  years : f.bY = bY
  choose (a : ℝ) : a ∈ Set.Icc (f.lo : ℝ) f.hi → ∃ s, Primed e s ∧ Fits f a s

variable [DeskService] [Cusp.Engine] [DeskAPI] [CostumerAPI] [Ha.RecordApprox]

public theorem exists_cartridge {e : Env} (h : ∃ s, Primed e s) {bY : ℕ} (hy : 0 < bY) :
    DialBand (Cartridge e bY) := by
  obtain ⟨s₀, hs₀⟩ := h
  obtain ⟨d, hd, -⟩ := CostumerAPI.desk hs₀
  have a := CostumerAPI.gift hd
  have hon := (DeskAPI.air a.works).on
  obtain ⟨m, hm⟩ := a.period
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun hzero =>
    hon.red.pos.ne' (hm.trans (by simp [hzero]))
  have hlong : 2 ≤ m := by
    by_contra! hn
    have one := hon.one
    rw [hm, show m = 1 by omega, Nat.cast_one, one_mul] at one
    have lt : Real.log 2 < 1 := by
      exact (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)).trans_le (by norm_num)
    exact lt.not_ge one
  have hvalid := hon.red.valid
  obtain ⟨k, l, lo, hi, b, w, hkl, hwide, band⟩ :=
    choose_dials hvalid (κ_small hon.valid hvalid a.planned) (perturb hd)
  refine ⟨⟨m, bY, k, lo, hi⟩, l, hlong, hkl, fun κ hmκ => ?_⟩
  obtain ⟨hκ, hc⟩ := band κ hmκ
  have hκ₁ : 0 < κ := by exact_mod_cast hκ.1
  have hκ₂ : κ < 2 := by exact_mod_cast hκ.2
  refine ⟨⟨hmpos, hy, hκ₁, hκ₂, hwide⟩, rfl, fun y hmem => ?_⟩
  obtain ⟨s, hs, hp, he, hr⟩ := hc y hmem
  refine ⟨s, hs, he.trans hm, ?_, ?_, ?_, hp⟩
  · rw [hr]; rfl
  · rw [hr]
    exact mul_div_cancel_left₀ y hκ.1.ne'
  · rw [hr]
    exact ⟨b, w, mul_div_cancel_left₀ (b : ℝ) hκ.1.ne', rfl⟩

end

/-! ## Copying -/

variable [Page.Alphabet]

structure Copy (θ : Turf) (R : ℝ) (m : ℕ) (p q : Page) : Prop where
  bound : Page.gauge (Page.cost θ) (q - p) (toll m)
  ink : Page.In (R + 1) q
  simple : Page.Simple q
  band : ∃ B > 0, Page.Band B q

lemma copy [Page.Copy] (hθ : θ.Valid) {R} (hR : 0 < R) (m : ℕ) (p : Page)
    (hb : Page.Built θ p) (hi : Page.In R p) : ∃ q, Copy θ R m p q := by
  have hcost : Page.cost θ ≤ θ.μ := by
    unfold Page.cost
    upar at hθ.tower
  obtain ⟨q, hi', hlt, hs, h⟩ :=
    Page.Copy.approx hb hi hR (lt_add_one _) (toll_pos m)
  exact ⟨q, (Weyl.size_mono hcost _).trans hlt.le, hi', hs, h⟩

structure Copier (c : Recipe) (s : Console θ) (n : ℕ) (R : ℝ) (T : ℕ → Page → Page) :
    Prop where
  pos : 0 < R
  ok (m) : c.Tapes s.board n (fun p => Copy θ R m p (T m p))

lemma exists_copier [Page.Copy] (hθ : θ.Valid) (hc : c.Built s n) :
    ∃ R T, Copier c s n R T := by
  obtain ⟨R, hR, h⟩ := hc.footprint
  choose! T ht using copy hθ hR
  exact ⟨R, T, hR, fun m =>
    ⟨ht m _ hc.seed h.seed,
      fun i => ht m _ (hc.wires i) (h.wires i),
      fun i => ht m _ (hc.rods i) (h.rods i)⟩⟩

lemma row_simple {T : ℕ → Page → Page} {m} {e : Entry}
    (h : Page.Simple (T m e.1)) : (row T m e).Simple :=
  ⟨h, fun _ _ => (spec _ _).rat, fun _ => (spec _ _).rat⟩

namespace Copier

variable {R T} (h : Copier c s n R T)
include h

lemma simple (m : ℕ) : (draft T m c).Simple s.board n where
  seed := row_simple (h.ok m).seed.simple
  wires i := ((h.ok m).wires i).simple
  rods i := row_simple ((h.ok m).rods i).simple
  band := by
    have ht : ∀ᶠ K in atTop, c.Tapes s.board n (fun p => Page.Band K (T m p)) := by
      apply (h.ok m).eventually
      intro p hp
      obtain ⟨B, hB, hb⟩ := hp.band
      exact (eventually_ge_atTop B).mono (fun _ hk => hb.mono hB hk)
    obtain ⟨K, hK, hb⟩ := ((eventually_gt_atTop 0).and ht).exists
    exact ⟨K, hK, tapes _ hb⟩

lemma footprint (m : ℕ) : (draft T m c).Tapes s.board n (Page.In (R + 1)) :=
  tapes _ ((h.ok m).mono fun _ hp => hp.ink)

lemma faint_at (hc : c.Routed s) {m : Hy ℕ} (hm : Near atTop m) (r : ℕ) :
    c.Faint s n r (draft T m c) :=
  faint _ hc (add_pos h.pos one_pos) h.footprint
    (fun j => (h.ok j).mono fun _ hp => hp.bound) hm r

end Copier

variable [Ha.Recorder] [Costumer] [DeskService]

public structure Chosen [Spotlight] (e : Env) (f : Firmware) (a : ℝ) (p : Press e.θ) :
    Prop where
  fits : Fits f a p.base
  featured : Featured e p.base
  staffed : Staffed e p.desk
  loaded : p.Loaded
  simple (m) : (p.series m).Simple p.desk.B p.desk.n

variable [Page.Copy] [Cusp.Engine] [DeskAPI] [CostumerAPI] [Spotlight] [SpotlightAPI]

public theorem exists_chosen {e : Env} {bY : ℕ} {f} (h : Cartridge e bY f) {a : ℝ}
    (ha : a ∈ Set.Icc (f.lo : ℝ) f.hi) : ∃ p, Chosen e f a p := by
  obtain ⟨s₀, hp₀, hf₀⟩ := h.choose a ha
  obtain ⟨s, hp, hfeat, hpres⟩ := SpotlightAPI.select e s₀ hp₀
  obtain ⟨d, hd, rfl⟩ := CostumerAPI.desk hp
  have hf := hf₀.preserved hpres
  have g := CostumerAPI.gift hd
  have hc := (DeskAPI.legal g.works).1
  obtain ⟨R, T, ht⟩ := exists_copier (DeskAPI.air g.works).on.valid g.built
  refine ⟨⟨d, fun m => draft T m d.recipe⟩, hf, hfeat, hd, ?_, ht.simple⟩
  refine
    { works := g.works
      built := g.built
      pins := g.pins
      baffled := g.baffled
      routed := fun m => routed T m hc
      footprint := ⟨_, add_pos ht.pos one_pos, ht.footprint⟩
      faint := fun hm => ht.faint_at hc hm _
      presets := fun m k hk => ?_ }
  change writeQ m (d.recipe.seed.2.2 k) = _
  rw [DeskAPI.seed g.works]
  exact (spec m _).fix (hf.preset.presets k hk)

end Advice
end

public section

section

open Advice Ultra Cal Filter

/-! ## The selected device and studio -/

/-- Last ordinary solver step: any loaded press works well late in the roll. -/
class Production [DeskService] [Cusp.Engine] : Prop where
  pack {θ : Turf} {p : Press θ} : p.Loaded → p.Packed

namespace Projection

section Device

variable [CoreSeed] [Costumer] [Ha.Recorder]

class DeviceStory [Device] : Prop where
  std : Std Param.YY Device.fw
  story : Ev (Cartridge (CoreSeed.env.adapt Param.turf) Param.bY Device.fw)

section

variable [Prize]

def firmware (e : Env) (bY : ℕ) : Firmware :=
  Classical.epsilon fun f => Cartridge e bY f ∧ (Prize.goal f → DialBand Prize.goal)

/-- Switch used at assembly time (for VI). -/
class CalendarMode where
  freeze : Bool

@[expose, instance_reducible] def runningMode : CalendarMode := ⟨false⟩

@[expose, instance_reducible] def frozenMode : CalendarMode := ⟨true⟩

@[expose, instance_reducible] def makeDevice [CalendarMode] : Device where
  fw := firmware (CoreSeed.env.adapt Param.turf) Param.bY
  freeze := CalendarMode.freeze

attribute [local instance] makeDevice

theorem makeRunning : @Running (letI := runningMode; makeDevice) := by
  let := runningMode
  exact ⟨rfl⟩

theorem makeFrozen : @Frozen (letI := frozenMode; makeDevice) := by
  let := frozenMode
  exact ⟨rfl⟩

variable [CalendarMode]

variable [PrimedBoot] [Ha.RecordApprox] [DeskService] [Cusp.Engine] [DeskAPI] [CostumerAPI]

private lemma focused :
    Ev (Cartridge (CoreSeed.env.adapt Param.turf) Param.bY Device.fw ∧
      (Prize.goal Device.fw → DialBand Prize.goal)) :=
  PrimedBoot.exists_primed.mono fun h =>
    Classical.epsilon_spec ((exists_cartridge h Param.bY_pos).focused Prize.goal)

theorem makeCritical : Critical where
  band h := by
    obtain ⟨i, ⟨-, hg⟩, h⟩ := (focused.and h).exists_point
    exact hg h

theorem makeDeviceStory [Fork] [CoreSeedOK] : DeviceStory where
  std := by
    change Std _ (firmware (CoreSeed.env.adapt Param.turf) Param.bY)
    ustd [CoreSeedOK.std, Param.std_turf.mono (by decide), Param.std_bY.mono (by decide)]
  story := focused.left

end

theorem makeDeviceOK [Device] [DeviceStory] : DeviceOK where
  std_fw := DeviceStory.std
  valid := DeviceStory.story.mono (fun h => h.valid)

end Device

private theorem giant_ticket :
    NearAt Param.YY atTop (giant Param.TicketLvl) := by
  intro s hs h
  simp only [mem_atTop_sets] at h
  rw [Std.ev_exists] at h
  · obtain ⟨n, hn, h⟩ := h
    have hlt := hn.lt_giant (show Param.YY < Param.TicketLvl from by decide)
    exact filter_all _i => (¡h) _ (¡hlt).le
  · ustd [hs]

/-- Bridge from the choice of studio to the actual projection.
`issue` vast relative to the generic level means we can always use
arguments "sufficiently good approximation" with no effective modulus. -/
class Provenance [Device] [Program] [Studio] : Prop where
  std_turf : Std Param.YY Param.turf
  std_machine : Std Param.YY Studio.machine
  std_issue : Std Param.TicketLvl Studio.issue
  vast : NearAt Param.YY atTop Studio.issue
  period : Ev (press.base.P = Cal.Device.fw.P * Real.log 2)
  center : Ev (press.center = baseReq)

variable [CoreSeed] [Costumer] [Ha.Recorder] [Device] [Program] [Page.Alphabet]
variable [DeskService] [Spotlight]

class Origin [Studio] : Prop where
  story : Ev (Chosen (CoreSeed.env.adapt Param.turf) Device.fw Program.script.lim press)
  std : Std Param.YY Studio.machine
  std_issue : Std Param.TicketLvl Studio.issue
  vast : NearAt Param.YY Filter.atTop Studio.issue

def machine (e : Env) (f : Firmware) (a : ℝ) (θ : Turf) : Press θ :=
  Classical.epsilon (Chosen (e.adapt θ) f a)

@[expose, instance_reducible] def makeStudio : Studio where
  machine := machine CoreSeed.env Device.fw Program.script.lim
  issue := giant Param.TicketLvl

section

attribute [local instance] makeStudio

theorem makeOrigin [Cusp.Engine] [DeskAPI] [CostumerAPI] [SpotlightAPI]
    [Fork] [CoreSeedOK] [DeviceStory] [ProgramOK] [Page.Copy] : Origin where
  story := filter_all _i => Classical.epsilon_spec
    (exists_chosen ¡DeviceStory.story (¡ProgramOK.allows).lim_mem)
  std := by
    change Std _ (machine CoreSeed.env Device.fw Program.script.lim)
    ustd [CoreSeedOK.std, DeviceStory.std, ProgramOK.std_script]
  std_issue := std_giant (k := Param.TicketLvl) (by decide)
  vast := giant_ticket

end

variable [Studio] [Origin]

theorem makeProvenance : Provenance where
  std_turf := Param.std_turf.mono (by decide)
  std_machine := Origin.std
  std_issue := Origin.std_issue
  vast := Origin.vast
  period := Origin.story.mono fun h => h.fits.period
  center := Origin.story.mono fun h => congrArg Req.base h.fits.alpha1

theorem makeCasting : MasterCasting where
  staffed := Origin.story.mono fun h => h.staffed
  featured := Origin.story.mono fun h => h.featured

theorem makeSimple : MasterSimple where
  simple := Origin.story.mono fun h => h.simple
  preset := Origin.story.mono fun h => h.fits.preset

theorem makePressing [Cusp.Engine] [Production] : Pressing where
  packed := Origin.story.mono fun h => Production.pack h.loaded

end Projection

/-! ## Projection and master data

Implementation of the master roles and projection to the ticket
calendar. Includes small request and near-pair lemmas.
-/

namespace Req

theorem Tight.mono {Λ P a ε ε' : ℝ} {q : Req}
    (h : q.Tight Λ P a ε) (he : ε ≤ ε') :
    q.Tight Λ P a ε' :=
  ⟨h.ok, h.h.trans_le he, h.alpha1.trans_le he, h.pin.trans_le he, fun i => (h.tilt i).trans_le he⟩

theorem mem_small {Λ P a : ℝ} {S : Set Req} :
    S ∈ small Λ P a ↔ ∃ ε > (0 : ℝ), {q : Req | q.Tight Λ P a ε} ⊆ S := by
  rw [small, mem_iInf_of_directed]
  · constructor
    · rintro ⟨n, hn⟩
      exact ⟨_, inv_pos.mpr (by positivity), mem_principal.mp hn⟩
    · rintro ⟨ε, hε, h⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      rw [one_div] at hn
      exact ⟨n, mem_principal.mpr (fun _ ht => h (Tight.mono ht hn.le))⟩
  · apply Antitone.directed_ge
    intro i j hij
    apply principal_mono.mpr
    intro _ ht
    exact Tight.mono ht (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))

theorem eventually_tight (Λ P a : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q in small Λ P a, q.Tight Λ P a ε :=
  mem_small.mpr ⟨ε, he, Set.Subset.rfl⟩

end Req

/-- Pair of near points. -/
private theorem nearAt_pair {α β : Type*} {j : ℕ} {x : Hy α} {y : Hy β}
    {L : Hy (Filter α)} {M : Hy (Filter β)} (hl : Std j L) (hm : Std j M)
    (hx : NearAt j L x) (hy : NearAt j M y) :
    NearAt j (L ×ˢ M) (x, y) := by
  intro S hs h
  simp only [mem_prod_iff] at h
  rw [Std.ev_exists] at h
  · obtain ⟨t, ht, h⟩ := h
    obtain ⟨h₁, h⟩ := ev_and.mp h
    rw [Std.ev_exists] at h
    · obtain ⟨u, hu, h⟩ := h
      filter_upwards [h, hx _ ht h₁, hy _ hu h.left] with _ h hx hy
      exact h.2 ⟨hx, hy⟩
    · ustd [hm, ht, hs]
  · ustd [hl, hm, hs]

namespace Projection

section
variable [Cal.Device] [Cal.Program]

private theorem tight {j : ℕ} {q : Hy Req} (hq : TinyReq j q)
    {ε : Hy ℝ} (he : Std j ε) (hp : Ev (0 < ε)) :
    Ev (q.Tight Param.Λ (Cal.Device.fw.P * Real.log 2) Cal.Program.script.lim ε) := by
  have ht : Ev (∀ i, |q.tilt i| < ε) :=
    ev_forall.mpr fun i => Budget.infinitesimal_level_iff.mp (hq.tilt i) _ he hp
  filter_upwards [hq.ok, Budget.infinitesimal_level_iff.mp hq.h _ he hp,
      Budget.infinitesimal_level_iff.mp hq.alpha1 _ he hp,
      Budget.infinitesimal_level_iff.mp hq.pin _ he hp, ht]
    with _ ho hh ha hp ht
  exact ⟨ho, hh, ha, hp, ht⟩

variable [Studio]

variable [Provenance]

private theorem std_pulse : Std Param.YY press.pulse := by
  unfold press
  ustd [Provenance.std_machine, Provenance.std_turf]

private theorem near_pulse {j : ℕ} (hj : Param.YY ≤ j) {q : Hy Req} (hq : TinyReq j q) :
    NearAt j press.pulse q := by
  intro S hs h
  simp only [Press.pulse, Req.mem_small] at h
  rw [Std.ev_exists] at h
  · obtain ⟨ε, he, h⟩ := h
    filter_upwards [h, tight hq he h.left, Provenance.period, Provenance.center]
      with i h ht hp hc
    apply h.2
    have ha : press.alpha = Cal.Program.script.lim := congrArg Req.alpha1 hc
    rw [Set.mem_ofPred_eq, hp, ha]
    exact ht
  · unfold press
    ustd [hs, Provenance.std_machine.mono hj, Provenance.std_turf.mono hj]

end

/-! ## Storage

Just a sigma-type, so a full observation is transparent at the
parameter used to store. Slot readings outside this specification
are left arbitrary.
-/

@[expose, instance_reducible] def makeBench : Bench where
  Station := (θ : Turf) × Console θ
  nonempty := ⟨⟨default, default⟩⟩

attribute [local instance] makeBench

@[expose, instance_reducible] def makeScope : Scope where
  P s := s.2.P
  scene s := s.2.scene
  damp s := s.2.damp
  k s := s.2.k
  rates s := s.2.rates
  tape s := s.2.tape
  u s := s.2.u
  cap s := s.2.cap
  east s := s.2.east
  xi s := s.2.xi
  v s := s.2.v

@[expose, instance_reducible] def makeVenue : Venue where
  site s := s.2.site

open Classical in
@[expose, instance_reducible] def makeDisplay : Display where
  cut s := s.2.cut
  cmd s := s.2.cmd
  slots s θ := if h : s.1 = θ then h ▸ s.2.slots else 0

attribute [local instance] makeScope makeVenue makeDisplay

private theorem view_pack (θ : Turf) (s : Console θ) :
    @view makeBench makeScope makeVenue makeDisplay ⟨θ, s⟩ θ = s := by
  have hslots : @Display.slots makeBench makeDisplay ⟨θ, s⟩ θ = s.slots := by
    simp [Display.slots]
  rw [view, hslots]
  rfl

@[expose, instance_reducible] def makeStock [Studio] : Stock where
  generic := ⟨Param.turf, press.base⟩
  factory q := ⟨Param.turf, press.ticket Studio.issue q⟩

attribute [local instance] makeStock

variable [Studio] [Cal.Device] [Cal.Program] [Provenance]

theorem makeStockOK : StockOK where
  std_generic := by
    change Std _ (fun [_i : UIdx] => (⟨Param.turf, press.base⟩ : Station))
    unfold press
    ustd [Provenance.std_turf, Provenance.std_machine]
  std_factory := by
    have h : Param.YY ≤ Param.TicketLvl := by decide
    change Std _ (fun q => (⟨Param.turf, press.ticket Studio.issue q⟩ : Station))
    unfold press
    ustd [Provenance.std_turf.mono h, Provenance.std_machine.mono h, Provenance.std_issue]

theorem makeMaster : Master where
  std_turf := Provenance.std_turf
  std_machine := Provenance.std_machine
  std_issue := Provenance.std_issue
  vast := Provenance.vast
  generic := .of_forall (view_pack _ _)
  factory := .of_forall (fun _ => view_pack _ _)
  period := Provenance.period
  center := Provenance.center
  tiny hq := nearAt_pair (.const _) std_pulse Provenance.vast (near_pulse le_rfl hq)
  late hq := near_pulse (by decide) hq

end Projection

/-! ## Parameters -/

theorem redial_spec {r : Frame.Rates} (hr : 0 < r.κ) (a : ℝ) :
    (redial r a).κ = r.κ ∧
    (redial r a).α 0 = a ∧
    (redial r a).α 1 = r.α 1 ∧
    (redial r a).ω = r.ω :=
  ⟨rfl, mul_div_cancel_left₀ a hr.ne', rfl, rfl⟩

theorem redial_self {r : Frame.Rates} (hr : 0 < r.κ) :
    redial r (r.α 0) = r := by
  refine Frame.Rates.ext rfl ?_ rfl
  funext i
  fin_cases i
  · exact mul_div_cancel₀ _ hr.ne'
  · rfl

namespace Projection

variable [DeskService] [Cusp.Engine] [DeskAPI]

private structure Exact {θ : Turf} (p : Press θ) (s : Console θ) (q : Req) : Prop where
  period : s.P = p.base.P
  scene : s.scene = p.base.scene
  damp : s.damp = p.base.damp
  cap : s.cap = p.base.cap
  east : s.east = p.base.east
  k : s.k = q.h ^ (-Param.bStar)
  κ : s.rates.κ = p.base.rates.κ
  alpha1 : s.rates.α 0 = q.alpha1
  alpha2 : s.rates.α 1 = p.base.rates.α 1
  spin : s.rates.ω = p.base.rates.ω
  valid : s.rates.Valid θ.a

section
variable {θ : Turf} {p : Press θ} (h : p.Packed)
include h

private theorem center_exact : Exact p p.base p.center := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, (DeskAPI.air h.works).on.red.valid⟩
  have hb : 0 < Param.bStar := by unfold Param.bStar; positivity
  exact (DeskAPI.cold h.works).1.trans (Real.zero_rpow (neg_ne_zero.mpr hb.ne')).symm

private theorem shot_exact {n q} {t : Shot θ p.desk.n p.desk.B}
    (hc : t.Cast p.base (p.feed n q)) (ha : t.OnAir) :
    Exact p t.toConsole q := by
  have hb := (DeskAPI.air h.works).on
  have spec := redial_spec hb.red.valid.κ_pos q.alpha1
  refine ⟨hc.period, hc.scene.trans hb.shrink.symm, hc.damp, hc.cap, hc.east, hc.k,
    ?_, ?_, ?_, ?_, ha.on.red.valid⟩ <;> rw [hc.rates]
  · exact spec.1
  · exact spec.2.1
  · exact spec.2.2.1
  · exact spec.2.2.2

private theorem roll_exact : ∀ᶠ x in p.roll, Exact p (p.ticket x.1 x.2) x.2 := by
  apply eventually_iff_near.mpr
  intro x hx
  have f := h.flow (n := x.1) (q := x.2) hx
  exact filter_all _i => shot_exact h ¡f.cast ¡f.air

end

attribute [local instance] makeBench makeScope makeVenue makeDisplay makeStock

variable [CoreSeed] [Costumer] [Ha.Recorder] [Device] [Program] [Page.Alphabet]
variable [Spotlight] [Studio] [Origin] [CostumerAPI]

omit [DeskAPI] in
private theorem parameters {s : [UIdx] → Console Param.turf} {q : Hy Req}
    (h : Ev (Exact press s q)) :
    Parameters ⟨Param.turf, s⟩ q where
  period := filter_all _i => (¡h).period.trans (¡Origin.story).fits.period
  scene := h.mono fun hx => hx.scene
  damp := h.mono fun hx => hx.damp
  cap := h.mono fun hx => hx.cap
  east := h.mono fun hx => hx.east
  k := h.mono fun hx => hx.k
  κ := filter_all _i => (¡h).κ.trans (¡Origin.story).fits.κ
  alpha1 := h.mono fun hx => hx.alpha1
  alpha2 := h.mono fun hx => hx.alpha2
  spin := h.mono fun hx => hx.spin
  valid := h.mono fun hx => hx.valid
  s_plan := by
    filter_upwards [h, Origin.story] with i hx ho
    change |s.rates.s - _| < _
    rw [Frame.Rates.s, hx.κ]
    exact (CostumerAPI.gift ho.staffed).planned

theorem makeStockParams [DeviceStory] [Pressing] [Master] : StockParams where
  bY := DeviceStory.story.mono fun h => h.years
  rat := Origin.story.mono fun h => h.fits.rat
  standard := parameters (s := press.base) (by
    filter_upwards [Master.center, Pressing.packed] with i hc hp
    rw [← hc]
    exact center_exact hp)
  ticket q hq := parameters (s := press.ticket Studio.issue q) ((Master.tiny hq).ev
    (p := fun x => Exact press (press.ticket x.1 x.2) x.2) (by
      unfold press
      ustd [Master.std_turf, Master.std_machine])
    (Pressing.packed.mono fun h => roll_exact h))

end Projection
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Stab.Projection.runningMode
  SmoothBranching.Stab.Projection.makeRunning
  SmoothBranching.Stab.Projection.makeDevice
  SmoothBranching.Stab.Projection.makeCritical
  SmoothBranching.Stab.Projection.makeDeviceStory
  SmoothBranching.Stab.Projection.makeDeviceOK
  SmoothBranching.Stab.Projection.makeStudio
  SmoothBranching.Stab.Projection.makeOrigin
  SmoothBranching.Stab.Projection.makeProvenance
  SmoothBranching.Stab.Projection.makeCasting
  SmoothBranching.Stab.Projection.makeSimple
  SmoothBranching.Stab.Projection.makePressing
  SmoothBranching.Stab.Projection.makeBench
  SmoothBranching.Stab.Projection.makeScope
  SmoothBranching.Stab.Projection.makeVenue
  SmoothBranching.Stab.Projection.makeDisplay
  SmoothBranching.Stab.Projection.makeStock
  SmoothBranching.Stab.Projection.makeStockOK
  SmoothBranching.Stab.Projection.makeMaster
  SmoothBranching.Stab.Projection.makeStockParams

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
