module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.End
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.QuietProps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Gamble
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.MusicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickWickAPI

/-!
# Final step of V.D: rendering the vacuum family

Use the master estimates (`Quiet`) over a calendar. With high probability
we have a successful readout (`Signal`) at every point on a given mesh,
including the segment tests (using spectral agreement). This supplies the
remaining seeds for Picard iteration at any one point. We record the results
of a solve, and a high-order decomposition criterion for the anchor.

Turn the Album (effective solution family data) into a Catalog (calendar
and mesh). We interpolate over the mesh as in `Blend`, solve exactly, and
obtain the kernel tests and continuous parameter dependence. We obtain
arbitrarily high anchor estimates by choosing the tuning high enough.
See `Catalog.snapshot`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Render.ModuleShortcut
open Filter

/-! ## Signals -/

/-- Wave recipe at a master, feeding in the crop of the iteration variable. -/
def act {ι : Type} [Fintype ι] (n : ℝ) (t : Tune) (M : Master ι) (g : ι → ℝ)
    (d : Core) (y : Y) : Tensor :=
  (M d (crop (cropFreq n t.beta) y)).X n g

/-- The page obtained by applying a splitter at one macro datum. -/
def pageAt (L : Splitter) (d : Core) (X : Y → Tensor) : Page :=
  ⟨d, X, L d X⟩

section

variable [Freq]

local notation "N" => Freq.N

/-- A short segment witness for a statistical wave. -/
def Spoken (t : Tune) (x : Hy Tensor) : Prop :=
  ∃ a : Hy Tensor, Music a ∧ CNice subpow N (N ^ (-1 - t.δ / 2)) (x - a)

/-- Inputs for a vacuum solve including the short segment witness. -/
structure Page.Green (C : Hy Calendar) (t : Tune) (D : Hy Page) (P : Hy ℕ) : Prop where
  mem : Ev (D.d ∈ C.K)
  ready : Ready C t D.d D.X D.V
  loops : ReadyLoops C t D.d P D.X D.V
  hear {y : Hy Y} : BudgetY C t D.d bottomLevel y → Spoken t (D.X y)

/-- Success of a wave recipe at a single point in parameter space.
`a` is the reference wave for short segments (think: leading
wave at zero correction). -/
structure Signal (C : Hy Calendar) (t : Tune) (d : Hy Core) (P : Hy ℕ)
    (X : Hy (Y → Tensor)) (a : Hy Tensor) : Prop where
  mem : Ev (d ∈ C.K)
  polynomial : ∃ n : ℕ, Ev (LinePoly n X)
  loops {y : Hy Y} : BudgetY C t d bottomLevel y → Ev (Loops P y) → Ev (Loops P (X y))
  music : Music a
  harvest {y : Hy Y} : BudgetY C t d bottomLevel y → ∃ b : Hy Tensor,
    Yield d t.ag t.δ (cropFreq N t.beta) (crop (cropFreq N t.beta) y) (X y) b a

variable {C : Hy Calendar} {t : Tune} {d : Hy Core} {P : Hy ℕ} {X : Hy (Y → Tensor)}
    {L : Hy Splitter} {a x z : Hy Tensor} {y : Hy Y}

theorem Spoken.fade [MusicAPI] (h : Spoken t x) (ht : t.Good) : LineFade x :=
  let ⟨_, hm, hn⟩ := h
  MusicAPI.fade hm (half_pos ht.delta.1) hn

theorem Spoken.move (h : Spoken t x)
    (hx : CNice subpow N N⁻¹ x) (hz : CNice subpow N N⁻¹ z)
    (he : z ≋ x) :
    Spoken t z := by
  obtain ⟨a, hm, hn⟩ := h
  have hreg := (hz.sub hx).reg subpow_le_poly Freq.tame Freq.tame.inv.1
  exact ⟨_, hm, CNice.congr (((hreg.cnice_of_tiny (Fuzz.sub_zero_iff.mpr he)
    (freq_tame _)).mono_freq (.of_forall one_ne_zero)
      (by dgrow [freq_hints])).add hn) (.of_forall (sub_add_sub_cancel ..))⟩

theorem Signal.jump (h : Signal C t d P X a) (ht : t.Good)
    (hy : BudgetY C t d bottomLevel y) :
    CNice subpow N (N ^ (-1 - t.δ / 2)) (X y - a) :=
  let ⟨_, hb⟩ := h.harvest hy
  CNice.congr ((hb.rest.mono (by
    dgrow [freq_hints, ht.delta.powers, ht.ag.powers])).add hb.jump)
    (.of_forall (sub_add_sub_cancel ..))

theorem GoodSplitter.green [MusicAPI] (hl : GoodSplitter C t L) (ht : t.Good)
    (hp : Ev (C.p ∣ P)) (hd : Ev (d ∈ C.K))
    (hx : ∃ n : ℕ, Ev (LinePoly n X))
    (loops : ∀ y : Hy Y, BudgetY C t d bottomLevel y →
      Ev (Loops P y) → Ev (Loops P (X y)))
    (h : ∀ y : Hy Y, BudgetY C t d bottomLevel y →
      Spoken t (X y) ∧ MainWave d (X y) ∧ PaidSplit t d y (X y) (L d X y)) :
    Page.Green C t (pageAt L d X) P where
  mem := hd
  hear hy := (h _ hy).1
  ready :=
    { polynomial := by
        obtain ⟨n,hn⟩ := hx
        exact ⟨3*(n+1), (hn.mono fun hn => hn.mono (by omega)).and
          (hl.polynomial _ _ _ hd hn)⟩
      fade := fun _ hy => (h _ hy).1.fade ht
      wave := fun _ hy => (h _ hy).2.1
      paid := fun _ hy => (h _ hy).2.2 }
  loops := fun y hy hy' =>
    (loops y hy hy').and (hl.loops hd hy hp hy' (loops y hy hy'))

theorem Signal.green [MusicAPI] (h : Signal C t d P X a) (ht : t.Good)
    (hp : Ev (C.p ∣ P)) (hl : GoodSplitter C t L) :
    Page.Green C t (pageAt L d X) P :=
  hl.green ht hp h.mem h.polynomial (fun _ => h.loops) fun _ hy =>
    let ⟨_, hb⟩ := h.harvest hy
    ⟨⟨_, h.music, h.jump ht hy⟩,
      ⟨_, hb.packet, hb.amplitude, hb.eqn, hb.rest⟩,
      hl.split h.mem hy hb⟩

end

/-! ## Readout on a net -/

section

variable [Freq]
local notation "N" => Freq.N

private theorem transferMusic {x y : Hy Tensor} (h : Music x) (e : Ev (x = y)) : Music y where
  nice := h.nice.congr e
  cancel i _ _ hx := fun h' => h.cancel i hx
    (h'.trans (.of_ev_eq (e.mono fun e => by rw [e])))
  stable i j _ _ _ _ hx hy hb := fun h' => h.stable i j hx hy hb
    (h'.trans (.of_ev_eq (e.mono fun e => by rw [e])))

namespace Catalog

def depth : Hy ℝ := Real.log N ^ 3 + 1

theorem deep : Real.log N ≲ max 1 depth := by
  have h := Freq.huge.log.one_lt
  exact .of_le (h.mono fun h => by positivity)
    (h.mono fun h => le_max_of_le_right (by
      unfold depth
      linarith only [pow_le_pow_right₀ h.le (by decide : 1 ≤ 3)]))

theorem depth_small : depth ≲ₛ 1 := by
  have h : Real.log N ≲ₛ 1 := Freq.huge.log_subpow
  exact (show Real.log N ^ 3 ≲ₛ 1 by dgrow [h]).add (.refl _)

theorem odds_le (D : Hy ℝ) : odds ≤ gauss NoiseSlot D := by
  intro S hs q
  obtain ⟨s,h,hs⟩ := hs q
  refine ⟨s, h.mono (fun h => ?_), hs⟩
  exact le_trans h (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (by simp) (Nat.cast_nonneg _))))

open Classical in
def restrictBatch (n : ℝ) (l : ℕ) (δ : ℝ) (d : Core) (u : Parts) : Parts :=
  if u ∈ batch n l δ d then u else 0

omit [Freq] in
theorem restrictBatch_mem {n : ℝ} (l : ℕ) (δ : ℝ) (d : Core) (hn : 1 ≤ n) (u : Parts) :
    restrictBatch n l δ d u ∈ batch n l δ d := by
  rw [restrictBatch]
  split
  · assumption
  · exact zero_in_batch hn

end Catalog

open Catalog

variable [Later] [YSpaceAPI]
    {C : Hy Calendar} {P : Hy ℕ} {s : Hy (Finset Core)}
    {ag δ : ℝ} {t : Tune}
    {w : Family (Core → Seed → NoiseSlot → Tensor)} {M : Family (Master NoiseSlot)}

theorem Quiet.read_net (hq : Quiet C.K P ag δ w M)
    (hc : Calendar.Good C) (ha : GoodAg ag) (hδ : GoodDelta ag δ)
    (hp : Ev (C.p ∣ P)) (hs : NetSize depth s) :
    ∀ᶠ g in odds, ∀ d : Hy Core, Ev (d ∈ s) → Ev (d ∈ C.K) → ∀ u : Hy Parts,
      Ev (u ∈ batch N C.l δ d) → Readout ag δ M d u g := by
  classical
  filter_upwards [(gaussNet.all
    (hs.image fun d => (d, restrictBatch N C.l δ d))
    (hq.readout Parts deep depth_small)).filter_mono (odds_le depth)]
    with g hg d hx hm u hu
  -- Override off an eventual set to sample u exactly.
  let U : Hy (Parts → Parts) := if u ∈ batch N C.l δ d then restrictBatch N C.l δ d else id
  have he : Ev (U = restrictBatch N C.l δ d) := hu.mono fun hu => ite_eq_left hu
  have hs : Ev (∀ v, U v ∈ batch N C.l δ d) := by
    filter_upwards [he, Freq.huge.one_lt] with _ he hn
    rw [he]; exact restrictBatch_mem _ _ _ hn.le
  have hu' : @u = (U u : Hy Parts) := by
    funext i
    unfold U
    split
    · rw [restrictBatch, ite_eq_left (by assumption)]
    · rfl
  rw [hu']
  refine hg (d, U) ?_ hm ?_ ?_ u
  · exact (hx.and he).mono fun h => Finset.mem_image.mpr ⟨_,h.1,Prod.ext rfl h.2.symm⟩
  · exact fun v => YSpaceAPI.batch_allowed hc ha hδ hm (hs.mono fun h => h v)
  · filter_upwards [hp, he, hs, hc.loops hm] with _ hp he hs hl j hj v
    refine ⟨scroll j (U v), ?_⟩
    change U _ = scroll j (U v)
    rw [he, restrictBatch]
    rw [← he]
    exact ite_eq_left (by
      obtain ⟨m, rfl⟩ := hj
      rw [mul_comm]
      exact ((hl.of_dvd hp).scroll_mul m) ▸ batch_scroll (hs v) _)

private theorem crop_ok {d : Hy Core} {y : Hy Y}
    (hc : Calendar.Good C) (ht : t.Good)
    (hd : Ev (d ∈ C.K)) (hy : BudgetY C t d bottomLevel y) :
    CanUse d t.δ (crop (cropFreq N t.beta) y) :=
  YSpaceAPI.batch_allowed hc ht.ag ht.delta hd (ht.in_batch hy)

theorem Quiet.sync {d d' : Hy Core} {g : Family Dice} {y : Hy Y}
    (hq : Quiet C.K P t.ag t.δ w M)
    (hc : Calendar.Good C) (ht : t.Good)
    (cost : ∀ i : Family NoiseSlot, g i ≲[poly] 1)
    (hd : Ev (d ∈ C.K)) (hd' : Ev (d' ∈ C.K)) (hn : Nearby C d d')
    (hy : BudgetY C t d bottomLevel y) :
    act N t M g d y ≋ act N t M g d' y :=
  hq.nudge hd hd' (hc.nudge hn)
    (crop_ok hc ht hd hy)
    (crop_ok hc ht hd' (hy.move hn hc ht hd hd' ht.bot_run)) cost

open Micro

/-- Sampling success, now including music, simultaneously on a fine net. -/
theorem Quiet.signals [MusicAPI] [WickTheory] (hq : Quiet C.K P t.ag t.δ w M)
    (hc : Calendar.Good C) (ht : t.Good)
    (hr : Regime C.K P) (hp : Ev (C.p ∣ P)) (hs : NetSize depth s)
    (spec : ∀ d : Hy Core, Ev (d ∈ C.K) → Spectral (w d 0))
    (rep : ∀ d : Hy Core, Ev (d ∈ C.K) → Ev (∀ i, Loops P (w d 0 i))) :
    ∀ᶠ (g : Family Dice) in odds, ∀ d : Hy Core, Ev (d ∈ s) → Ev (d ∈ C.K) →
      Signal C t d P (act N t M g d) ((M d 0).readA g) := by
  classical
  filter_upwards [hq.read_net hc ht.ag ht.delta hp hs, (gaussNet.all
    (hs.image fun d => w d 0)
    (MusicAPI.realize depth_small)).filter_mono (odds_le depth)]
    with g read sing d hx hd
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · obtain ⟨n,hn⟩ := hq.polynomial
    exact ⟨n*1, (hn.and hd).mono fun a => (a.1 _ a.2 g).comp (.linear _)⟩
  · intro y _ hy
    filter_upwards [hq.echo, hd, hy] with _ he hd hy
    rw [Loops, act, ← he _ hd P (dvd_refl _), ← crop_scroll, hy.eq]
  · have hcombo : Ev ((M d 0).readA g = Mass.combo (w d 0) g) := by
      filter_upwards [hd,hq.origin] with _ hd o
      rw [Pieces.readA, wick1_apply, (o _ hd _).A, map_zero]
      rfl
    refine transferMusic (sing _ (hx.mono fun hx => Finset.mem_image.mpr ⟨_,hx,rfl⟩)
      (spec d hd) ?_ ?_) (hcombo.mono Eq.symm)
    · refine ⟨P, hr.small.1.mono subpow_le_poly, ?_⟩
      filter_upwards [hr.huge.pos, rep d hd] with _ hp hh
      refine ⟨by exact_mod_cast hp, ?_⟩
      rw [Loops, Mass.combo, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, (hh i).eq]
    · have hz : Ev (0 ∈ batch N C.l t.δ d) :=
        Freq.huge.one_lt.mono fun hn => zero_in_batch hn.le
      exact ((read d hx hd _ hz).yield (.top ht.delta.1.le)
        (YSpaceAPI.batch_allowed hc ht.ag ht.delta hd hz)).amplitude.congr hcombo
  · intro y hy
    exact ⟨_, (read d hx hd _ (ht.in_batch hy)).yield ht.crop_cut
      { (crop_ok hc ht hd hy) with stop := .of_forall (crop_stop _ _) }⟩

end

namespace Catalog
open Filter Micro

variable [Freq] [WickTheory] [MaskTheory]

theorem noise : ∀ᶠ g in odds, ∀ i : Family NoiseSlot, g i ≲[poly] 1 := by
  have hc : ↑(Fintype.card NoiseSlot) ≲[poly] 1 :=
    (Budget.Bound.of_le (.of_forall (Nat.cast_nonneg _)) noise_card).trans (by dgrow [Freq.tame])
  filter_upwards [gauss_ball (b := poly) (D := 1)] with g hg i
  have hi := hg.coord i
  simp only [Wt.one_apply, Complex.norm_real, one_mul, Real.norm_eq_abs, max_self,
    Real.sqrt_one, mul_one] at hi
  dgrow [hi,hc]

end Catalog

/-! ## Output after the Picard solve -/

open Cyl

namespace Page

variable [Freq]
local notation "N" => Freq.N

/-- The metric is now fit for geometric use at any positive multiple of the period. -/
structure Finished (C : Hy Calendar) (D : Hy Page) (P : Hy ℕ) (i : ℕ) (y : Hy Y) : Prop where
  good : Ev (Cyl.Good (D.metric y))
  echo : Ev (Echo P (D.metric y))
  vac : Ev (Vac C.α (D.metric y))
  intrinsic : Ev (∀ q, 0 < q → P ∣ q → Intrinsic C.α q (D.metric y))
  cap : Ev (grav (D.metric y) = newCap D.d (D.X y) y)
  stress : grav (D.metric y) - D.d.stress ≲g[subpow, cdGauge 0] N ^ (-0.1 : ℝ)
  reg {k : ℕ} : k + 5 ≤ i → Ev ((cdGauge k).mem (D.metric y))

theorem Green.tuned {C : Hy Calendar} {t : Tune} {D : Hy Page} {P : Hy ℕ} {i : ℕ} {y : Hy Y}
    (h : Green C t D P) (hc : Calendar.Good C) (ht : t.Good)
    (hy : BudgetY C t D.d bottomLevel y) (hf : Finished C D P i y) :
    Tuned D.d (D.metric y) where
  bg := hc.bg h.mem
  good := hf.good
  stress := hf.stress
  wave := by
    obtain ⟨a,hm,hn⟩ := h.hear hy
    refine ⟨_, _, hm, half_pos ht.delta.1, ?_⟩
    have hm' : 2000 ≤ midLevel bottomLevel := by
      unfold midLevel
      have := bottomLevel_lb
      omega
    have hn' : Ev (1 ≤ N) := Freq.huge.one_lt.mono fun h => h.le
    refine (scC_evValid.add (((peak_of_y hy.soft).map (.of_forall fun _ =>
      scC_mono hm')).trans (by dgrow [freq_hints, ht.delta.powers])) (hn.scC hn' 2000)).congr ?_
    refine .of_forall ?_
    intro
    change _ = (D.d.g + (y.u + _) - D.d.g) - a
    abel

end Page

open Page

/-- The single-background specification after a vacuum solve. -/
class SealAPI : Prop where
  finish [Freq] [Later] {C : Hy Calendar} {t : Tune} {D : Hy Page} {P : Hy ℕ} {a : Hy Pair}
      {p : Hy Proposal} {pipe : Hy Pipe} {z : Hy Y} {i : ℕ} :
    Calendar.Classic C → Solved C t p pipe D (.flat z) i 0 a → auxLevel ≤ i →
    Ev (C.p ∣ P) → Ev (Loops P z) → Ev (z.c = (0 : Tensor)) →
    ReadyLoops C t D.d P D.X D.V → Finished C D P i a.1

/-! ## Anchor decomposition -/

def AnchorSpec {ι : Type} [Fintype ι] (n : ℝ) (i : ℕ) (d : Core) (l : ℕ)
    (δ : ℝ) (M : Master ι) (g : ι → ℝ) (h : Tensor)
    (arg : Parts) (u c : Tensor) : Prop :=
  let x := (M d arg).X n g
  arg ∈ batch n l δ d ∧
    h = d.g + u + x ∧ grav h = d.stress + c + impost d x ∧
    scC n i u (radius n (δ/2)) ∧
    metricG n (i+1) u (radius n (δ/2)) ∧
    plusG n (i+1) c (radius n (δ/2))

/-- The metric has a high-order decomposition suitable for
anchoring the disk construction. -/
def Anchorage {ι : Type} [Fintype ι] (n : ℝ) (i : ℕ) (d : Core) (l : ℕ)
    (δ : ℝ) (M : Master ι) (g : ι → ℝ) (h : Tensor) : Prop :=
  ∃ arg u c, AnchorSpec n i d l δ M g h arg u c

private theorem lowerAnchor {n : ℝ} (hn : 0 < n) {i j : ℕ} {u c : Tensor} {s : ℝ}
    (hi : 1 ≤ i) (hj : i ≤ j) (hu : metricG n j u s) (hc : plusG n j c s) :
    metricG n i u s ∧ plusG n i c s :=
  ⟨twoG_mono hn (add_le_add_left (sExp_le hi) _) (by gcongr) hu,
    twoG_mono hn (sExp_le hi) (by gcongr) hc⟩

theorem AnchorSpec.mono {ι : Type} [Fintype ι] {n δ : ℝ} {i j l : ℕ} {d : Core}
    {M : Master ι} {g : ι → ℝ} {h u c : Tensor} {arg : Parts}
    (ha : AnchorSpec n j d l δ M g h arg u c) (hn : 0 < n) (hi : i ≤ j) :
    AnchorSpec n i d l δ M g h arg u c :=
  have ⟨a,b,c,e,f,g⟩ := ha
  ⟨a,b,c,scC_mono hi e,lowerAnchor hn (by omega) (by omega : i+1 ≤ j+1) f g⟩

local notation "N" => Freq.N

theorem Page.Finished.anchorage [Freq] {C : Hy Calendar} {t : Tune} {D : Hy Page}
    {P : Hy ℕ} {y : Hy Y} {j i : ℕ}
    {M : Family (Master NoiseSlot)} {g : Family Dice}
    (hf : Finished C D P j y) (ht : t.Good)
    (hy : BudgetY C t D.d t.k y)
    (he : Ev (D.X = act N t M g D.d)) (hi : 2*i+1 ≤ t.k) :
    Ev (Anchorage N i D.d C.l t.δ M g (D.metric y)) := by
  have hq : Ev (0 ≤ radius N (t.δ/2)) := (radius_pos _).mono fun h => h.le
  have hr : radius N t.δ ≺₀[subpow] radius N (t.δ/2) := by dgrow [ht.powers]
  have hb := cash scC_evValid (peak_of_y hy.soft) hr hq zero_lt_one
  have hc := cash twoG_evValid (gbound_yG.mp hy.soft).2.2.2.1 hr hq zero_lt_one
  have hu := cash twoG_evValid (sob_of_y ht hy.soft (by omega))
    (by dgrow [ht.powers]) hq zero_lt_one
  simp only [div_one] at hb hc hu
  filter_upwards [hb, hc, hu, he, hf.cap, ht.in_batch (hy.bot ht.top_run), Freq.huge.pos]
    with _ hb hc hu he ha hm hn
  have hm' : D.metric y = D.d.g + y.u + D.X y := (add_assoc ..).symm
  rw [he] at ha hm'
  exact ⟨_, _, _, hm, hm', ha,
    scC_mono (by unfold midLevel; omega) hb,
    lowerAnchor hn (by omega) (by omega) hu hc⟩

/-! ## Interpolating on a reel -/

theorem Reel.green {A : Type*} [NormedAddCommGroup A] [Freq] [Later] [YSpaceAPI] [ProjectionAPI]
    {C : Hy Calendar} {t : Tune} {K : Hy (Set A)} {s : Hy (Finset A)}
    {g : Hy (A → Page)} {P : Hy ℕ}
    (h : Reel C t K s g) (hg : ∀ x : Hy A, Ev (x ∈ s) → Green C t (g x) P)
    {x : Hy A} (hx : Ev (x ∈ K)) : Green C t (readPage N s g x) P where
  mem := h.mem hx
  ready := h.ready hx
  loops := h.ready_loops hx fun _ hz => (hg _ hz).loops
  hear hy := by
    obtain ⟨z,hz,hd⟩ := h.toGrid.exists_near hx
    have hyz := h.send hx hy hz hd
    exact ((hg z hz).hear hyz).move ((h.node hz).wave hyz).nice
      (h.nice hx hy) (h.fuzz_node hx hy hz hd)

end

/-! ## From Album to Catalog -/

open Ultra Render
open scoped FastInstances Render.ModuleShortcut

/-- The macro data keyed to the Album. -/
def entry (μ : Album) (x : Par) : Core := stationed (μ.σ x)

/-- Calendar at budget level `l`. -/
def catalog (μ : Album) (l : ℕ) : Calendar where
  α := μ.α
  p := μ.p
  l := l
  K := stationed '' (μ.σ '' μ.K)

theorem entry_mem {μ : Album} {x : Par} (hx : x ∈ μ.K) (l : ℕ) :
    entry μ x ∈ (catalog μ l).K :=
  ⟨_, ⟨_, hx, rfl⟩, rfl⟩

structure Catalog [Freq] (μ : Hy Album) (l : Hy ℕ) (s : Hy (Finset Par)) : Prop
    extends Calendar.Classic (catalog μ l) where
  grid : Grid μ.K s
  anchor : Ev (μ.a₀ ∈ s)
  lip ⦃x z : Hy Par⦄ : Ev (x ∈ μ.K) → Ev (z ∈ μ.K) →
    entry μ x - entry μ z ≲g[poly, (catalog μ l).macroG] dist x z

namespace Catalog

private theorem slow (f : ℕ → ℕ) {n : Hy ℕ} (sn : Std 1 n) (hn : Huge 0 ↑n) :
    ∃ l : Hy ℕ, Std 1 l ∧ Huge 0 ↑l ∧ Ev (f l ≤ n) := by
  let l : Hy ℕ := Nat.findGreatest (fun i => f i ≤ n) n
  have h := not_std_iff.mp (huge_natCast_iff.mp hn)
  refine ⟨l, sn.map (fun n => Nat.findGreatest (fun i => f i ≤ n) n), huge_natCast_iff.mpr (not_std_iff.mpr ?_), ?_⟩
  · intro k hk
    filter_upwards [h k hk, h _ (hk.map fun k => f (k+1))] with _ hk hf
    exact Nat.le_findGreatest hk hf.le
  · filter_upwards [h _ (.const (f 0))] with _ hn
    exact Nat.findGreatest_spec (P := fun i => f i ≤ n) (Nat.zero_le _) hn.le

private def price (l : ℕ) := max (4000+l) (gasBudget (4000+l))

private def Lip (μ : Album) (l : ℕ) (c : ℝ) :=
  ∀ ⦃x z⦄, x ∈ μ.K → z ∈ μ.K →
    (catalog μ l).macroG (entry μ x - entry μ z) (c * dist x z)

variable [Render.BridgeAPI] [StationAPI]

private theorem build {μ : Album} {n l : ℕ} (h : μ.Good n) (hl : 100+densityLevel ≤ l)
    (hp : price l ≤ n) :
    Setup (gasMode μ.α) μ.p l (catalog μ l).K ∧ ∃ c, Lip μ l c := by
  obtain ⟨hm, hg⟩ := max_le_iff.mp hp
  have hc := (h.of_le hm).compact_image
  have h₀ : 1000 + (3000+l) ≤ 4000+l := by omega
  have hr : ∀ y ∈ μ.σ '' μ.K, GasReg μ.α μ.p y := by
    rintro _ ⟨x,hx,rfl⟩
    exact h.reg hx
  have hgg : ∀ y ∈ μ.σ '' μ.K, Damping.Gentle (gasBudget (4000+l)) y.1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact (h.gentle hx).of_le hg
  constructor
  · refine setup_stationed_plot h.hα h.hp hl h₀ hc hr ?_ (fun y hy _ => hgg y hy)
    rintro _ ⟨x,hx,rfl⟩
    exact ((h.gentle hx).of_le (by omega)).damped
  · obtain ⟨_, c, _, lip⟩ := StationAPI.high_plot h₀ hc hr fun y hy _ => hgg y hy
    obtain ⟨b, _, hb⟩ := (h.of_le hm).lip
    refine ⟨c*b, fun x z hx hz => ?_⟩
    rw [mul_assoc]
    exact lip ⟨_, hx, rfl⟩ ⟨_, hz, rfl⟩ (hb hx hz)

theorem obtain_catalog [Freq] [Later] {μ : Hy Album} {n : Hy ℕ}
    (sμ : Std 1 μ) (sn : Std 1 n) (hn : Huge 0 ↑n) (h : Ev (μ.Good n)) :
    ∃ l s, Catalog μ l s := by
  obtain ⟨l, sl, hl, hp⟩ := slow price sn hn
  have hb : Ev (∀ x ∈ μ.K, ‖x‖ ≤ Freq.N) := by
    obtain ⟨b,sb,hb⟩ := (sμ.map (fun μ b => ∀ x ∈ μ.K, ‖x‖ ≤ b)).ev_exists.mp
      (h.mono fun h => h.compact.exists_bound_of_continuousOn continuousOn_id)
    filter_upwards [hb, Later.huge b (sb.mono (by decide))] with _ hb he x hx
    exact (hb x hx).trans he.le
  obtain ⟨s, hs, ha⟩ := Grid.exists_at hb (x := μ.a₀) (h.mono fun h => h.anchor)
  have hg : Ev (Setup (catalog μ l).c μ.p l (catalog μ l).K ∧ ∃ c, Lip μ l c) := by
    filter_upwards [h, hp, hl.const_lt ((100+densityLevel : ℕ) : ℝ)] with _ h hp hl
    exact build h (by exact_mod_cast hl.le) hp
  refine ⟨l, s, Calendar.classic (sμ.map₂ sl catalog) hl (hg.mono And.left) ?_, hs, ha, ?_⟩
  · refine .of_forall ?_
    rintro _ _ ⟨_, -, rfl⟩
    rfl
  · intro x z hx hz
    obtain ⟨c,sc,hc⟩ := (sμ.map₂ sl Lip).ev_exists.mp (hg.mono And.right)
    have hcost : c ≲[sharp] 1 := by
      have hu : Halo 2 Set.univ c :=
        .of_std (sc.mono (by decide)) (.of_forall (Set.mem_univ _))
      fgrow [hu.bound]
    refine ⟨c * dist x z, ?_, by fgrow [hcost.mono (sharp_le.trans subpow_le_poly)]⟩
    filter_upwards [hc,hx,hz] with _ hc hx hz using hc hx hz

end Catalog

namespace Catalog
open Filter

variable [Freq] {μ : Hy Album} {l : Hy ℕ} {s : Hy (Finset Par)}
local notation "N" => Freq.N

theorem net (h : Catalog μ l s) : NetSize depth s := by
  refine Bound.of_le (.of_forall (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s.card]))) ?_
  filter_upwards [h.grid.cost, Freq.huge.log.one_lt] with _ hc hn
  apply le_max_of_le_right
  rw [Real.log_le_iff_le_exp (by positivity), depth, Real.exp_add]
  nlinarith only [hc, Real.add_one_le_exp 1,
    Real.one_le_exp (by positivity : 0 ≤ Real.log N ^ 3)]

end Catalog

/-! ## Rendering at the catalog -/

def frontPage {ι : Type} [Fintype ι] (n : ℝ) (μ : Album) (t : Tune)
    (L : Splitter) (M : Master ι) (g : ι → ℝ) (x : Par) : Page :=
  let d := entry μ x
  pageAt L d (act n t M g d)

namespace Catalog

open Page Cyl Filter

variable [Freq] [Later] [MusicAPI] [YSpaceAPI] [ProjectionAPI] [SealAPI] [ProposalAPI]
    [DefectAPI] [ModelAPI] [CageAPI] [CrudeAPI]
    {μ : Hy Album} {l P : Hy ℕ} {s : Hy (Finset Par)} {t : Tune}
    {M : Family (Master NoiseSlot)}

local notation "N" => Freq.N
local notation "C" => catalog μ l

theorem render {L : Hy Splitter} {g : Family Dice}
    (h : Catalog μ l s) (hP : Ev (0 < P)) (hd : Ev (μ.p ∣ P))
    (hr : Reel C t μ.K s (frontPage N μ t L M g))
    (hg : ∀ x : Hy Par, Ev (x ∈ s) → Green C t (frontPage N μ t L M g x) P)
    (i k m : ℕ) (A : Hy ℝ) (hA : Ev (2 ≤ A)) (hB : A ≲ₛ 1)
    (hi : 2*i+1 ≤ t.k) (hk : k+110 ≤ t.k) :
    Ev (∃ v : Vacuum, v.OK k m μ A ∧
      Anchorage N i (entry μ μ.a₀) l t.δ M g (v.h μ.a₀)) := by
  obtain ⟨p,pipe,hp⟩ := ProposalAPI.make h.toClassic hr.tune
  let D : Hy (Par → Page) := readPage N s (frontPage N μ t L M g)
  let J : Hy (Par → Tensor) := renderPage N C t p s (frontPage N μ t L M g)
  have done {x : Hy Par} (hx : Ev (x ∈ μ.K)) :
      Finished C (D x) P t.k ((D x).central N C t p).1 :=
    SealAPI.finish h.toClassic (hr.good hp hx).central_solved hr.tune.aux_le hd
      (.of_forall .zero) (.of_forall (map_zero Y.c)) (hr.green hg hx).loops
  have he : Ev (∀ x ∈ μ.K,
      Echo P (J x) ∧ Cyl.Good (J x) ∧ Vac μ.α (J x) ∧ Intrinsic μ.α P (J x) ∧
      (cdGauge k).mem (J x)) := by
    simp only [ev_forall, ev_imp, ev_and]
    intro x hx
    have f := done hx
    exact ⟨f.echo, f.good, f.vac,
      (f.intrinsic.and hP).mono fun h => h.1 _ h.2 (dvd_refl _), f.reg (by omega)⟩
  have ht : ∀ x : Hy Par, Ev (x ∈ μ.K) → Tuned (entry μ x) (J x) :=
    fun _ hx => (hr.green hg hx).tuned h.toGood hr.tune
      (((hr.good hp hx).central_solved.inside.y).bot hr.tune.top_run) (done hx)
  have hx := hr.sub h.anchor
  have ha : Ev (Anchorage N i (entry μ μ.a₀) l t.δ M g (J μ.a₀)) :=
    (done hx).anchorage hr.tune (hr.good hp hx).central_solved.inside.y
      ((hr.at_node h.anchor).mono fun e => congrArg Page.X e) hi
  filter_upwards [he, hr.render_continuous hp hk, ha, hP, hd,
    MusicAPI.tests (K := μ.K) (d := entry μ) (h := J) ht m A hA hB]
    with _ he hc ha hP hd hz
  obtain ⟨z,hz,hz',hz'',tests⟩ := hz
  refine ⟨⟨P,J,z⟩, ?_, ha⟩
  exact ⟨hP,hd,hz,hz',hz'',
    fun _ hx => (he _ hx).1, fun _ hx => (he _ hx).2.1, fun _ hx => (he _ hx).2.2.1,
    fun _ hx => (he _ hx).2.2.2.1, fun _ hx => (he _ hx).2.2.2.2, fun _ => hc _,
    fun _ hx _ hr _ => tests _ hx _ hr _⟩

/-- A successful rendering with anchor decomposition through any
specified order. The rendering may depend on this order. -/
theorem snapshot [WickTheory] [MaskTheory]
    {ag δ : ℝ} {w : Family (Core → Seed → NoiseSlot → Tensor)}
    (h : Catalog μ l s) (ha : GoodAg ag) (hδ : GoodDelta ag δ)
    (hr : Regime (C).K P) (hd : Ev (μ.p ∣ P))
    (hq : Quiet (C).K P ag δ w M)
    (hs : ∀ d : Hy Core, Ev (d ∈ (C).K) → Spectral (w d 0))
    (hl : ∀ d : Hy Core, Ev (d ∈ (C).K) → Ev (∀ i, Loops P (w d 0 i)))
    (k m : ℕ) (A : Hy ℝ) (hA : Ev (2 ≤ A)) (hB : A ≲ₛ 1) (i : ℕ) :
    ∀ᶠ (g : Family Dice) in odds, Ev (∃ v : Vacuum, v.OK k m μ A ∧
      Anchorage N i (entry μ μ.a₀) l δ M g (v.h μ.a₀)) := by
  classical
  let j := 100 + auxLevel + 2*i+1 + k+110
  let t : Tune := ⟨ag,δ,j⟩
  have ht : t.Good := ⟨ha,hδ, show _ ≤ j from by omega⟩
  have hp : Ev (0 < P) := hr.huge.pos.mono fun hp => by exact_mod_cast hp
  obtain ⟨L, hL⟩ := ProjectionAPI.plan h.toGood ht
  have mem {x : Hy Par} (hx : Ev (x ∈ μ.K)) : Ev (entry μ x ∈ (C).K) :=
    hx.mono fun hx => entry_mem hx _
  filter_upwards [noise, Quiet.signals hq h.toGood ht hr hd
    (h.net.image (entry μ)) hs hl] with g cost sig
  have hg (x : Hy Par) (hx : Ev (x ∈ s)) : Green C t (frontPage N μ t L M g x) P :=
    (sig (entry μ x) (hx.mono fun hx => Finset.mem_image.mpr ⟨_, hx, rfl⟩)
      (mem (h.grid.sub hx))).green ht hd hL
  refine h.render hp hd ?_ hg i k m A hA hB (by change _ ≤ j; omega) (by change _ ≤ j; omega)
  refine ⟨h.grid, h.toClassic, ht, fun _ => mem, h.lip, fun _ hx => (hg _ hx).ready, ?_⟩
  intro x z y hx hz htiny hy
  have hx' := h.grid.sub hx
  have hz' := h.grid.sub hz
  exact Quiet.sync hq h.toGood ht cost (mem hx') (mem hz')
    ((h.lip hx' hz').trans_rel (Budget.StrictBound.little htiny)) hy

end Catalog

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
