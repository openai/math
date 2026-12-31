module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err.Finale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Show

/-!
# One gate for the explicit tape

We need a small exponent for the mean cancellation estimate that
works without knowing any calendar, path, backdrop family or
frequency in advance. We do **not** ask for arbitrary tuning:
fix a divider recipe for all frequencies. Allow arbitrary valid
palettes. We show that, with the safeguards in `Guard`, a single
positive exponent can serve.

This replaces the `SmoothKit` choice in the statistical construction
for a given family and frequency. As there, we use `Venue.anticipate`
to reason at a stage before fixing another small exponent (and
hence before setting iteration depth). Here we also allow frequency
to change, keeping track of regularity hypotheses.

Particularly compare PRS I.K.2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render Stat Stat.D
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Gate
open scoped Ultra.LocalTactic

local notation "N" => Freq.N

/-! ## Frequency as data

Write out the key cancellation test as an ordinary predicate on all
the parameters — in particular removing the implicit `Freq` (and
`UIdx`) in the `Venue` formula.
-/

section
variable [Wave.Data]
variable (n : ℝ) (c : Chart) (op : Divider) (p : Palette (Slot n) Note)
    (d : Core) (u : Seed)

@[irreducible] def rail (n : ℝ) (c : Chart) : Finset (Λ 3) :=
  open Classical in (freqBall 3 (100 * c.buffer * n)).filter fun k => freq k ∈ Wave.ann c n 100

def preview (j : ℤ) (y : V 4) : Lens :=
  let score := Kino.score n c op p d j
  let start : ChordOp := gop (n^100) (rail n c) (1/2) (rowId (score.page u))
  let jets := (Kino.f n c op d j).J (Wave.enter c j u.1) (y 0)
  let C := predict (score.G u) 0 (start ∘ₗ start) (y 0)
  let U := gop (n^100) (rail n c) 0 jets
  glimpse n (sp y) (sp y) ((U ∘ₗ C) ∘ₗ adj U)

def Test : Prop :=
  ∀ x, ‖exposeRaw (Cyl.puncture (sprayRow d u.1 n⁻¹) x)
        (album c (preview n c op p d u) x)
    + mist d u.1 u.2 x‖ ≤ n ^ (-1.8 : ℝ)

theorem test_iff [Freq] [UIdx] (P : ℕ) (p : Palette NoiseSlot Note) :
    Test N c op p d u ↔ ∀ x,
      ‖(Venue.build c P op p d).anticipate u.1 u x + mist d u.1 u.2 x‖ ≤ N ^ (-1.8 : ℝ) := by
  have e : rail N c = fence c := by rw [rail, fence]
  have h : preview N c op p d u = (Venue.build c P op p d).preview u := by
    funext j y
    rw [preview, e]
    rfl
  unfold Test
  rw [h]
  rfl

end

/-! ## A countable satisfaction principle -/

/-- Finitely satisfiable family of conditions, each local at level
two, is satisfiable.

Indeed choose a sequence solving the first m conditions at step m.
Make it internal without changing any ordinary entries. Each
condition on sequence entries has a standardized version for
level-two standard inputs. Overspill now gives a level-one standard
but unlimited m where the standardized conditions hold through m.
-/
theorem satisfy {A : Hy (Type*)} (q : ℕ → Family A → Prop)
    (hq : ∀ i, Local 2 (q i)) (h : ∀ m, ∃ y, ∀ i ≤ m, q i y) :
    ∃ y, ∀ i, q i y := by
  choose y hy using h
  let x : Family (ℕ → A) := fun m => y m
  choose p _ hp using fun i => ((hq i).comp (.internal x)).standardize
  let test : Hy (ℕ → Prop) := fun m => ∀ i ≤ m, p i m
  suffices ht : ∀ m : Hy ℕ, Std 0 m → Ev (test m) by
    obtain ⟨m,hm,big,e⟩ := std_overspill test ht
    refine ⟨x m, fun i => (hp i m (hm.mono (by decide))).mpr ?_⟩
    have hi : Ev (¬ m ≤ i) := ev_not.mpr (fun he => big ((Std.const i).of_le he))
    filter_upwards [e,hi] with _ e hi using e i (le_of_not_ge hi)
  · intro m hm
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
    obtain ⟨n,he⟩ := std_zero_iff.mp hm
    obtain ⟨j,hj⟩ := std_zero_iff.mp (hm.of_le hi)
    have hle : j ≤ n := ev_const.mp (by
      filter_upwards [hi, he, hj] with _ hi he hj
      rwa [← hj, ← he])
    filter_upwards [he, hj, (hp j n (.const n)).mp (hy n j hle)] with _ he hj hv
    rwa [hj, he]

/-! ## Local tests for regularity

We want to apply `satisfy`, so we write some predicates used in the
statistical arguments as countable intersections of local predicates
at level two. For example, we can test regularity (`CNice`) at each
ordinary natural-number order separately (`jet`).

* `∀ k, valid …` ≃ validity of the chart.
* `∀ k, climate …` ≃ clear day when we also know validity.

Similarly package some conditions (`slow`) on a seed at a trial
frequency scale.
-/

theorem local_sharp : Local₂ 2 (fun x y => x ≲[sharp] y) := by
  show_local

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def jet (k : ℕ) (p A : Hy ℝ) (f : Hy (V 4 → E)) : Prop :=
  Ev (f 0 = 0) ∧ ∀ x : Hy (V 4), Ev (x ≠ 0) →
    JetAt sharp k A (fun y => f (x + (rad x / p) • y)) 0

theorem jets {p A : Hy ℝ} {f : Hy (V 4 → E)} :
    (∀ k, jet k p A f) ↔ CNice sharp p A f :=
  ⟨fun h => ⟨(h 0).1, fun _ hx k => (h k).2 _ hx⟩,
   fun h k => ⟨h.zero, fun _ hx => h.at_pt hx k⟩⟩

private theorem jetAt_iff (k : ℕ) (A : Hy ℝ) (f : Hy (V 4 → E)) :
    JetAt sharp k A f 0 ↔ Ev (ContDiffAt ℝ k f 0) ∧ jnorm k f 0 ≲[sharp] A :=
  ⟨fun h => ⟨h.cd,h.bound⟩, fun h => ⟨h.1,h.2⟩⟩

theorem local_jet {X : Type} (k : ℕ) (p A : X → ℝ) (f : X → V 4 → E) :
    Local 2 (fun x : Hy X => jet k (p x) (A x) (f x)) := by
  simp only [jet, jetAt_iff]
  show_local [local_sharp]

end

def backdrop (k : ℕ) (d : Hy Core) : Prop :=
  jet k 1 1 d.g ∧
  jet k 1 1 d.stress ∧
  jet k 1 1 d.block ∧
  d.launch ≲g[sharp, Gas.phaseGauge 1 k] 1 ∧
  (∀ x : Hy (V 4), Ev (x ≠ 0) → Halo 2 {a | Sliced (EAlg.mat a)} (d.g x)) ∧
  (∀ x : Hy (V 4), Ev (x ≠ 0) → Halo 2 {a | Block.Pos a} (d.block x)) ∧
  Ev (Cyl.Good d.g) ∧ Ev (BlockField.Pos d.block)

theorem backdrop_iff {d : Hy Core} : (∀ k, backdrop k d) ↔ Background d := by
  simp only [backdrop, forall_and, forall_const, jets]
  exact ⟨fun ⟨a,b,c,e,f,g,h,i⟩ => ⟨a,b,c,e,f,g,h,i⟩,
    fun h => ⟨h.g,h.stress,h.block,h.launch,h.metric,h.blockPos,h.good,h.pos⟩⟩

theorem local_backdrop (k : ℕ) : Local 2 (backdrop k) := by
  unfold backdrop
  refine (local_jet k (fun _ => 1) (fun _ => 1) Core.g).and ?_
  refine (local_jet k (fun _ => 1) (fun _ => 1) Core.stress).and ?_
  refine (local_jet k (fun _ => 1) (fun _ => 1) Core.block).and ?_
  show_local [local_sharp]

def climate (k : ℕ) (c : Hy Chart) (d : Hy Core) : Prop :=
  backdrop k d ∧
  (∃ (K : Hy (Set Seed)) (p : Hy (ℝ × ℝ)), Std 2 p ∧
    Ev (d.1 ∈ K ∧ 0 < p.1 ∧ Gas.Uniform 1 k (Gas.tube 1 (k+8) K p.1) p.2)) ∧
  Ev (∀ x, x ≠ 0 → Chart.Roomy c.B (d.g x)) ∧
  (∃ (m : Hy ℕ) (δ C : Hy ℝ), Std 2 δ ∧ Std 2 C ∧
    Ev (0 < δ ∧ c.m ≤ m ∧ Chart.Mild m δ C d.g))

theorem local_climate (k : ℕ) : Local₂ 2 (climate k) := by
  show_local [local_backdrop k]

theorem climate_iff [Freq] {c : Hy Chart} {d : Hy Core} (hc : Chart.Valid c) :
    (∀ k, climate k c d) ↔ ClearDay c d := by
  simp only [climate, forall_and, forall_const, backdrop_iff]
  exact ⟨fun ⟨bg,w,r,m⟩ => ⟨bg,w,hc,r,m⟩,
    fun h => ⟨h.bg,h.weather,h.room,h.mild⟩⟩

theorem clear_congr [Freq] {c : Hy Chart} {d d' : Hy Core} (h : ClearDay c d)
    (e : Ev (d = d')) : ClearDay c d' := by
  have ce : Ev ((c,d) = (c,d')) := e.mono fun e => Prod.ext rfl e
  exact (climate_iff h.valid).mp fun k =>
    ((local_climate k).congr ce).mp ((climate_iff h.valid).mpr h k)

def valid (k : ℕ) (n : Hy ℝ) (c : Hy Chart) : Prop :=
  Ev (10^6 ≤ c.B) ∧ c.B ≲[sharp] 1 ∧
  Ev (k < c.m) ∧ c.m ≲[sharp] 1 ∧
  Ev (c.D = Real.log n * Real.sqrt c.m)

theorem local_valid (k : ℕ) : Local₂ 2 (valid k) := by
  show_local [local_sharp]

theorem valid_iff [Freq] {c : Hy Chart} : (∀ k, valid k N c) ↔ Chart.Valid c := by
  simp only [valid, forall_and, forall_const]
  constructor
  · rintro ⟨a,b,hk,m,d⟩
    refine ⟨a,b,fun x hx => ?_,m,d⟩
    obtain ⟨s,he⟩ := std_zero_iff.mp hx
    obtain ⟨k,hs⟩ := exists_nat_gt s
    filter_upwards [he, hk k] with _ he hk using he.trans_lt (hs.trans hk)
  · exact fun h => ⟨h.bLarge,h.bBound,fun k => h.mHuge.const_lt k,h.mBound,h.duration⟩

/-- Degenerating seed. Though `p` is its own scale, for a fixed
counterexample here the tests also make it subpower. -/
def slow (k : ℕ) (n p : Hy ℝ) (u : Hy Seed) : Prop :=
  jet k p n⁻¹ u.1 ∧
  u.2 ≲g[sharp, Gas.phaseGauge 1 k] n⁻¹ ∧
  Ev (0 < p ∧ p ≤ n ^ (1 / (k + 1 : ℝ)))

theorem soft [Freq] [Later] {p : Hy ℝ} {u : Hy Seed}
    (h : ∀ k, slow k N p u) : SoftSeed u := by
  simp only [slow, forall_and, jets] at h
  obtain ⟨hm,hl,hp⟩ := h
  refine ⟨(hm.mono_budget sharp_le).mono_freq ((hp 0).mono fun h => h.1.ne') ?_,
    LightCost.mono hl sharp_le⟩
  exact bound_subpow_iff.mpr fun k => (hp k).mono fun h => by
    rw [abs_of_pos h.1, abs_one, mul_one, ← one_div]
    exact h.2

/-- Slow seeds pass the k-test if ag is small enough.
Here we sharpen both their metric and launch charges; this is possible
because of the extra gain of a positive power. -/
theorem slow_at [Freq] {u : Hy Seed} {ag δ : ℝ}
    (hu : Troupe.Slow ag δ u) (hδ : 0 < δ) (k : ℕ) (ha : ag ≤ 1 / (k + 1 : ℝ)) :
    slow k N (N ^ ag) u := by
  have sharpens {x : Hy ℝ} (hx : x ≲ₛ radius N δ) : x ≲[sharp] N⁻¹ := by
    fgrow [hx, fee_radius hδ]
  obtain ⟨r,hr,h⟩ := hu.launch k
  refine ⟨⟨hu.metric_slow.zero, fun x hx => ?_⟩, ⟨r,hr,sharpens h⟩, ?_⟩
  · have g := hu.metric_slow.at_pt hx k
    exact ⟨g.cd, sharpens g.bound⟩
  · filter_upwards [Freq.huge.one_lt] with _ hn
    exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans hn) _, Real.rpow_le_rpow_of_exponent_le hn.le ha⟩

/-! ## Compactness for the gate

For fixed divider recipe, `failure` tests for failure of the
anticipated cancellation estimate. It includes many successful
conditions — the guards and hypotheses we want to have at such
a failure — but tested at only one order k. The point is to get
a local predicate.

A failure at all orders would contradict the softer-seed estimates.
Here we set up on a singleton: our one station still has all the
`Venue` hypotheses.
-/

structure Trial where
  n : ℝ
  c : Chart
  P : ℕ
  pal : Palette (Slot n) Note
  d : Core
  p : ℝ
  u : Seed

variable [Wave.Data] (op : ℝ → Divider)

def failure (k : ℕ) (x : Hy Trial) : Prop :=
  Huge 2 x.n ∧ valid k x.n x.c ∧ climate k x.c x.d ∧ slow k x.n x.p x.u ∧
  Ev ((Real.log x.n)^2 ≤ x.P ∧ x.P ≤ (Real.log x.n)^4) ∧
  Ev (Loops x.P x.d) ∧
  Ev (x.pal.Ok x.P (Wave.box x.c x.n) (Paint.pool x.n)) ∧
  ¬ Ev (Test x.n x.c (op x.n) x.pal x.d x.u)

theorem local_failure (k : ℕ) : Local 2 (failure op k) := by
  have h : Local 2 (fun x : Hy Trial => slow k x.n x.p x.u) := by
    unfold slow
    refine (local_jet k Trial.p (fun x => x.n⁻¹) (fun x => x.u.1)).and ?_
    show_local [local_sharp]
  unfold failure
  refine Local.and ?_ (Local.and ?_ (Local.and ?_ (h.and ?_)))
  · show_local
  · exact (local_valid k).comp (.internal fun x : Trial => (x.n,x.c))
  · exact (local_climate k).comp (.internal fun x : Trial => (x.c,x.d))
  · show_local

variable {op}
variable [RoomAPI] [Wave.API] [Wave.CenterAPI] [Wave.PolarBase]
  [Mass.BrightTheory] [Mass.ForceTheory] [TransportAPI] [SymbolAPI] [HardAPI]
  [PacketAPI] [EgorovAPI]

theorem impossible (hop : ∀ [Freq] [Later], Divider.Good (op N)) (x : Hy Trial)
    (h : ∀ k, failure op k x) : False := by
  simp only [failure, forall_and, forall_const] at h
  obtain ⟨hn,hc,hday,hu,hP,hloop,hcol,hfail⟩ := h
  let : Freq := ⟨x.n, fun a ha => hn a (ha.mono (by decide))⟩
  have : Later := ⟨hn⟩
  have hc' := valid_iff.mp hc
  have day {d : Hy Core} (e : Ev (d = x.d)) : ClearDay x.c d :=
    clear_congr ((climate_iff hc').mp hday) (e.mono Eq.symm)
  have hs : Venue.Setup {x.d} x.c x.P (op N) x.pal := by
    refine ⟨⟨hP, ?_, fun _ hd => (day hd).bg⟩, hc', fun _ hd => RoomAPI.day (day hd), hop, hcol⟩
    intro d hd
    filter_upwards [hloop, hd] with _ hl (e : d = x.d)
    rwa [e]
  let v : Family Venue := Venue.build x.c x.P (op N) x.pal x.d
  have hv : Venue.Valid v := hs.get (.of_forall rfl)
  apply hfail
  suffices e : Ev (∀ z, ‖v.anticipate x.u.1 x.u z + mist v.d x.u.1 x.u.2 z‖ ≤ N ^ (-1.8 : ℝ)) from
    e.mono fun hz => (test_iff _ _ _ _ x.P _).mpr hz
  refine ev_forall.mpr fun z => ?_
  fgrow [hv.soft_mean (soft hu) z, Freq.large, Freq.huge.pos]

/-- A single positive exponent serves at every station of every
guarded set. -/
theorem universal (hop : ∀ [Freq] [Later], Divider.Good (op N)) :
    ∃ ag, GoodAg ag ∧
      ∀ [Freq] [Later] {K : Hy (Set Core)} {c : Hy Chart} {P : Hy ℕ}
        {p : Family (Palette NoiseSlot Note)} {d : Hy Core} {δ : ℝ} {u : Hy Seed},
        Guard K c P → Ev (p.Ok P (Wave.box c N) Venue.pool) →
        Ev (d ∈ K) → 0 < δ → Troupe.Slow ag δ u →
        Ev (Test N c (op N) p d u) := by
  -- So passing a *finite* list of checks suffices to avoid failure of `Test`.
  have : ∃ m, ¬∃ x, ∀ k ≤ m, failure op k x := by
    by_contra h
    obtain ⟨x,hx⟩ := satisfy (failure op) (local_failure op)
      (fun m => not_not.mp (fun hm => h ⟨m,hm⟩))
    exact impossible hop x hx
  obtain ⟨m,hm⟩ := this
  obtain ⟨ag,hpos,hag⟩ := exists_between
    (lt_min (by norm_num [gap] : 0 < gap) (by positivity : 0 < 1 / (m + 1 : ℝ)))
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hag
  refine ⟨ag, ⟨hpos,ha⟩, ?_⟩
  intro _ _ K c P p d δ u hc hp hd hδ hu
  by_contra e
  exact hm ⟨⟨N,c,P,p,d,N^ag,u⟩, fun k hk =>
    ⟨Later.huge, valid_iff.mpr hc.valid k, (climate_iff hc.valid).mpr (hc.clear hd) k,
      slow_at hu hδ k (hb.le.trans (by gcongr)), hc.reg.size, hc.reg.loops hd, hp, e⟩⟩

variable [Duhamel]

def Opens (op : ℝ → Divider) (ag : ℝ) : Prop :=
  ∀ [Freq] [Later] {K : Hy (Set Core)} {c : Hy Chart} {P : Hy ℕ}
    {p : Family (Palette NoiseSlot Note)} {d : Hy Core} {δ : ℝ},
    Guard K c P → Venue.Setup K c P (op N) p → Ev (d ∈ K) →
    GoodDelta ag δ → Venue.Clear (Venue.build c P (op N) p d) ag δ

variable [Wave.Stitches] [DuhamelAPI] [TravelAPI] [Stat.BridgeAPI]

theorem opens (hop : ∀ [Freq] [Later], Divider.Good (op N)) : ∃ ag, GoodAg ag ∧ Opens op ag := by
  obtain ⟨ag,hag,test⟩ := universal hop
  refine ⟨ag,hag,?_⟩
  intro _ _ K c P p d δ hc hs hd hδ u hu x
  let v : Family Venue := Venue.build c P (op N) p d
  have hv : Venue.Active v δ u := ⟨hs.get hd,hδ.1,Venue.delta_lt hag hδ,hu.toSmall⟩
  have hw := hu.metric.mono_freq knee_high.scale.tame.nz knee_dist.bound
  have hb := hv.bg.dial_turn (hw.mono (by fgrow [fee_radius hδ.1, Freq.large]))
  have h := (hv.anticipation x _ (hb.val x)).trans
    (show _ ≲ₛ N ^ (-1.8 : ℝ) by fgrow [Freq.large, Freq.huge.pos])
  have g : ‖v.anticipate u.1 u x + mist v.d u.1 u.2 x‖ ≲ₛ N ^ (-1.8 : ℝ) :=
    .of_le (.of_forall (norm_nonneg _))
      ((test hc hs.colors hd hδ.1 hu).mono fun h => (test_iff _ _ _ _ P _).mp h x)
  simpa only [← add_assoc, sub_add_cancel] using Pay.add h g

end Gate

local notation "N" => Freq.N

/-! ## Kit

Instantiate the explicit solver and divider recipes. This step also
chooses `δ` — unlike the more delicate choice of `ag`, this is a
numbers-only matter. All the proofs at a guarded set are now direct
uses of the statistical arguments upstream.
-/

section

variable [RoomAPI] [Wave.Data] [Duhamel] [Wave.API] [Wave.CenterAPI] [Wave.Stitches]
    [PacketAPI] [HardAPI] [SymbolAPI] [DuhamelAPI] [TravelAPI] [Stat.BridgeAPI]
    [Venue.MaskKit] [Venue.ShadowKit] [Venue.RoughKit]
    [Mass.BrightTheory] [Mass.ForceTheory] [Mass.FirstTheory] [Mass.PlanesAPI]
    [MaskTheory] [WickTheory] [SliceFeeAPI] [LPAPI] [ExchangeAPI]

theorem Rig.success (r : Rig) (gate : Gate.Opens r.op r.ag)
    [Freq] [Later] {K : Hy (Set Core)} {c : Hy Chart} {P : Hy ℕ}
    {p : Family (Palette NoiseSlot Note)}
    (hc : Guard K c P) (hp : Ev (p.Ok P (Wave.box c N) Venue.pool))
    (hop : Divider.Good (r.op N)) (hR : Wave.Solves K (r.solve N c)) :
    r.Success K c P p := by
  have hs : Venue.Setup K c P (r.op N) p :=
    ⟨hc.reg, hc.valid, fun _ hd => RoomAPI.day (hc.clear hd), hop, hp⟩
  obtain ⟨cast,scene⟩ := hs.launch r.goodAg r.goodDelta
    (fun _ hd => gate hc hs hd r.goodDelta)
  have compat (d : Hy Core) (hd : Ev (d ∈ K)) :=
    compatibility hc.reg hop (hs.day hd) (scene hd)
  obtain ⟨m,he⟩ := cast.exact
  have depth : 100 ≤ Venue.depth r.δ * r.δ := by
    have h := (div_le_iff₀ r.goodDelta.1).mp (Nat.le_ceil (600 / r.δ))
    rw [Venue.depth, Venue.steps, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [h, r.goodDelta.1]
  have plan : Err.Setup ⟨K,P,r.ag,r.op N,r.solve N c,Venue.depth r.δ,m⟩ r.δ
      (r.engine N c p) :=
    ⟨hc.reg, r.goodAg, r.goodDelta, cast, hop, hR, fun _ hd => (compat _ hd).1,
      depth, he, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  let := r.tape
  refine ⟨?_, fun _ hd => hs.get hd, scene⟩
  exact ⟨plan.quiet (fun h => h.ensemble), fun _ hd => (compat _ hd).2,
    fun _ hd => repeats cast _ hd, _, _, _, _, plan⟩

theorem makeKit [AngularStandardAPI] [Wave.SolverExplicit]
    [Wave.PolarBase] [TransportAPI] [EgorovAPI] : Kit := by
  obtain ⟨op,hl,hop⟩ := AngularStandardAPI.divide
  obtain ⟨R,hR,hp⟩ := Wave.SolverExplicit.solve
  obtain ⟨a,ha,gate⟩ := Gate.opens hop
  obtain ⟨δ,hδ,h⟩ := exists_between (div_pos ha.1 (by norm_num : (0 : ℝ) < 1000000000))
  let r : Rig := ⟨op,R,a,δ,ha,hδ,h⟩
  refine ⟨r,hl,hp,?_⟩
  intro _ _ K c P pal hc col
  refine r.success gate hc col hop (hR hc.valid ?_)
  intro d hd
  have day := RoomAPI.day (hc.clear hd)
  exact ⟨day.background,day.calibrated.base⟩

end

/-! ## Room

Supply regularity and calibration, including for classic calendars.
Since we will use moving charts, we give a threshold for the aperture
rather than making a single chart choice.
-/

theorem makeRoom [Damping.GasAPI] [Damping.TransferAPI]
    [Gas.BoundsAPI] [Chart.FairAPI] : RoomAPI where
  day h := by
    obtain ⟨m,δ,B,hδ,hB,hm⟩ := h.mild
    simp only [ev_and] at hm
    obtain ⟨hp,hk,hm⟩ := hm
    exact ⟨h.bg, h.weather, Chart.calibrated_of_mild h.valid h.bg.g h.room hk hδ hp hB hm⟩
  room h := by
    obtain ⟨B,s,b,u⟩ := Chart.roomy_uniform_of_halo h.image_halo
    exact ⟨B,s,b,u.mono fun h _ hd => h _ ⟨_,hd,rfl⟩⟩
  clear := by
    intro _ _ C c d h hd hc hm hr
    obtain ⟨p,hp,e⟩ := (h.old'.map fun C (p : ℝ × ℝ) =>
      0 < p.1 ∧ ∀ g ∈ Core.g '' C.K, Chart.Mild C.l p.1 p.2 g).ev_exists.mp
        ((h.images.1.and h.images.2).mono fun h =>
          let ⟨δ,hδ,B,_,hm⟩ := Chart.mild_of_compact h.1 h.2
          ⟨(δ,B),hδ,hm⟩)
    refine ⟨h.bg hd, h.weather hd, hc, hr, C.l, _, _, hp.map Prod.fst, hp.map Prod.snd, ?_⟩
    filter_upwards [hm, hd, e] with _ hm hd e
    exact ⟨e.1,hm,e.2 _ ⟨_,hd,rfl⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance]
  SmoothBranching.PRS.Vacuum.Studio.makeRoom SmoothBranching.PRS.Vacuum.Studio.makeKit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio
