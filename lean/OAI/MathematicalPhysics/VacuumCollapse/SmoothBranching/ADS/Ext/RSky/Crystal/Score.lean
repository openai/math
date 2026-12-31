module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.CrystalAPI

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal.Cone

/-!
# From the legacy to transport: frequencies and schedules

Bridging the legacy estimates and transport solvers
(ADS `roptic`). Still separate from calendar price comparisons;
their requirements are collected in `Score` and `Concert`.

* From legacy through the slanted block: pulse and band properties;
  music (`Score.music`).
* Beat and chord flow stability (`Arena`, `Ready`).
* Linear transport on the campaign schedules (`Concert.plays`),
  given the clearance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Set

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Zoom] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]

abbrev shelf : Set K := Icc 0.092 0.25
abbrev house := slab shelf

/-- Price details needed to play the legacy. -/
structure Score (a : Wave) : Prop where
  valid : a.Valid
  core : a.core ⊆ shelf
  ridge : a.ridge ⊆ a.core
  zone : ∀ c ∈ a.ridge, |c - 0.24| ≤ 0.0001
  buffer : Buffered a.mist a.core
  buffer_axis : Buffered a.mist a.axis
  buffer_ridge : Buffered a.mist a.ridge
  w : 0 ≤ a.p.w
  reserve : a.p.w ≤ 0.05 * a.baseCost
  cheap : a.p.w ≤ a.mist
  delay : a.p.delay ≤ a.j
  j : 0 ≤ a.j
  fog : a.j ≤ a.mist
  gap : a.w 39 + a.j + a.mist ≤ a.w 40
  spare : 10 * a.mist ≤ a.w 39
  chord : a.w 38 ≤ a.w 40
  beat : a.w 180 ≤ a.w 181
  late : a.mist ≤ a.w 181
  τpos : 0 < a.τ
  period : ∃ l, 0 ≤ l ∧ l ≤ a.j ∧ ExactPrice (-(a.baseCost+l)) a.τ
  clock_add : ∀ x y, a.clock (x+y) = a.clock x + a.clock y
  loop {k} : a.Loop k → a.p.Time (a.clock k)
  turn {k} : a.Turn k → a.p.Time (a.clock k)
  slow : ExactPrice a.baseCost a.p.slow
  power : Price (1.9*a.baseCost) (a.p.pow (1.9*s 800))
  spin : a.p.s ∈ Icc 0 1
  gap1 : 4 * a.d 259 ≤ a.d 258
  gap2 : a.d 258 + 4 * a.d 640 ≤ a.d 257
  tiny : a.d 257 ≤ 0.0001
  tiny2 : a.d 640 ≤ a.p.s^2 / 2000
  nonneg : 0 ≤ a.d 640

variable (a : Wave)

-- Local implementation lemmas allow the ambient classes throughout.

set_option linter.unusedSectionVars false

theorem chord_pane : Pane a.chord a.core a.chordCost := ⟨rfl,rfl⟩
theorem beat_pane : Pane a.beat a.core a.beatCost := ⟨rfl,rfl⟩

namespace Score
variable {a} (h : Score a)
include h

theorem fog_le : a.mist ≤ a.w 40 := by linarith only [h.j,h.fog,h.gap,h.spare]
theorem q : 0 ≤ a.baseCost := by linarith only [h.w,h.reserve]
theorem tj : a.crystalTime ≤ a.j := sub_le_self _ h.q

theorem tariff : Tariff a where
  j := h.j
  cheap := h.fog
  q := h.q
  gap := h.gap
  spare := h.spare
  buffer := fun _ hx _ hy => h.buffer_ridge hx (mem_disc.mpr (mem_disc.mp hy).fst)
  τpos := h.τpos
  period := h.period
  chime := by
    refine (rect a).openFee (h.buffer_ridge.weaken h.fog_le) ?_ le_rfl
      (h.fog.trans h.fog_le) (h.tj.trans (h.fog.trans h.fog_le))
    intro x y d p _
    change a.Turn (_ - _)
    rw [add_sub_add_right_eq_sub]
    exact p.rel

theorem chordOpen : a.chord.Open (a.w 40) := by
  refine (chord_pane a).openFee (h.buffer.weaken h.fog_le) ?_ h.chord h.chord h.chord
  intro x y d p _
  refine ⟨congrArg (· + d.c) p.rel.1, ?_⟩
  simp only [lab,add_sub_add_right_eq_sub]
  exact p.rel.2

theorem beatOpen : a.beat.Open (a.w 181) := by
  refine (beat_pane a).openFee (h.buffer.weaken h.late) ?_ h.beat h.beat h.beat
  intro x y d p hd
  rcases p.rel with r | ⟨g,ψ,rfl⟩
  · left
    rw [add_sub_add_right_eq_sub]
    exact r
  · right
    exact ⟨h.buffer_axis g (add_mem_disc (hd.fst.mono h.late)),ψ+d.ψ,rfl⟩

end Score

/-! ## Slanted block -/

abbrev spot2 (x : Label K) := (a.clock x, x.c)

theorem spot2_c (x : Label K) (t : K) :
    spot2 a (x + t • Label.dc) = spot2 a x + t • (0,1) := by
  simp [spot2,Wave.clock,Label.dc,lab]

theorem tune_speed (x : Label K) : a.tune.Ω x = a.p.lens.speed (spot2 a x) :=
  congrArg Neg.neg (difZ_congr_line (Filter.Eventually.of_forall
    (fun t => congrArg a.p.lens.freq (spot2_c a x t))))

abbrev slope (f : Note) (x : Label K) := -difZ f.Ω x Label.dc

theorem tune_slope (x : Label K) :
    slope a.tune x = -difZ a.p.lens.speed (spot2 a x) (0,1) :=
  congrArg Neg.neg (difZ_congr_line (Filter.Eventually.of_forall
    (fun t => by rw [tune_speed,spot2_c])))

theorem ω_eq (f : Note) (x) : f.ω x = f x + x.c * f.Ω x := by
  rw [Note.ω,Note.Ω,mul_neg,sub_eq_add_neg]

def point (z : (K × K) × K) := (z.1.1 + z.2/a.p.slow, z.1.2)
abbrev strip (x : Label K) :=
  disc a.p.w (spot2 a x) ×ˢ disc a.p.delay (0:K)

theorem point_c (z : (K × K) × K) (t : K) :
    point a (z + t • ((0,1),0)) = point a z + t • (0,1) := by simp [point]

theorem freq_mem {z : K × K} (hz : z.2 ∈ Icc 0.08 0.26) : z ∈ a.p.freqDom :=
  ⟨hz.1,hz.2.trans (le_add_of_le_of_nonneg (by norm_num) (by positivity))⟩

theorem on_shelf {x} (hx : x ∈ shelf) : x ∈ Icc 0.08 0.26 :=
  ⟨(le_trans (by norm_num) hx.1),hx.2.trans (by norm_num)⟩

theorem spot_mem {x} (hx : x ∈ house) : spot2 a x ∈ a.p.freqDom :=
  freq_mem _ (on_shelf hx)

theorem shift_lifts : Lifts a.shift := by
  unfold Wave.shift
  by_cases hy : a.y.age = 0
  · simp only [ite_eq_left hy,div_eq_mul_inv]
    exact LiftsOn.id.mul (.const _)
  · simp only [ite_eq_right hy]
    exact .const _

def compensate (x y : Label K) : K := (a.clock y - a.clock x) * a.p.slow

namespace Score
variable {a} (h : Score a)
include h

theorem lifts : LiftsOn a.tune house :=
  h.valid.optic.worthy.freq_lifts.comp
    ((LiftsOn.id.snd.snd.snd.add
      ((shift_lifts a).comp LiftsOn.id.snd.fst (mapsTo_univ ..))).pair LiftsOn.id.fst)
    (fun _ => spot_mem a)

theorem strip_freq {x} (hx : x ∈ house) :
    Hol (fun z => a.p.lens.freq (point a z)) (strip a x) := by
  have p := h.valid.optic.worthy.freq_hol _ (spot_mem a hx)
  rwa [Harbor.Port.fee,ite_eq_left (on_shelf hx).2] at p

theorem strip_speed [ArcTheory] {x} (hx : x ∈ house) :
    Hol (fun z => a.p.lens.speed (point a z)) (strip a x) :=
  ((h.strip_freq hx).hol_difZ_const (.prod (.disc ..) (.disc ..)) ((0,1),0)).neg.congr
    (fun _ _ => congrArg Neg.neg
      (difZ_congr_line (Filter.Eventually.of_forall
        (fun t => congrArg a.p.lens.freq (point_c _ _ t)))))

/-- Return to the strip by compensating the entire clock motion in
the slanted variable. -/
theorem compensate_tremor (x : Label K) {y : K → Label K}
    (hv : Tremor a.p.delay (fun s => (y s).v))
    (ht : Tremor (a.p.delay-a.baseCost) (fun s => (y s).t)) :
    Tremor a.p.delay (fun s => compensate a x (y s)) := by
  have hs : Tremor (a.p.delay-a.baseCost) (fun s => a.shift (y s).v) := by
    unfold Wave.shift
    by_cases hy : a.y.age = 0
    · simp only [ite_eq_left hy,div_eq_mul_inv]
      exact hv.mul h.slow.low.inv
    · simp only [ite_eq_right hy]
      exact .const _
  exact (((ht.add hs).sub (.const _)).mul h.slow.price).mono (by linarith only)

/-- The prism of probes. The angles need not be controlled. -/
theorem prism [ArcTheory] {x : K → Label K} (h0 : x 0 ∈ house)
    (hc : Tremor a.p.w (fun s => (x s).c))
    (hv : Tremor a.p.delay (fun s => (x s).v))
    (ht : Tremor (a.p.delay-a.baseCost) (fun s => (x s).t)) :
    Arc (fun s => a.tune (x s)) ∧ Arc (fun s => a.tune.ω (x s)) ∧
    Arc (fun s => a.tune.Ω (x s)) := by
  let z s := ((a.clock (x 0), (x s).c), compensate a (x 0) (x s))
  have k := h.compensate_tremor (x 0) hv ht
  have za : Arc z := .pair (.pair (.const _) hc.arc) k.arc
  have zm : MapsTo z delta (strip a (x 0)) := fun s hs =>
    ⟨mem_disc.mpr (.pair (by dsimp; rw [sub_self]; exact .zero) (hc.high _ hs)),
      mem_disc.mpr (by simpa [z,compensate] using k.high _ hs)⟩
  have e (s) : point a (z s) = spot2 a (x s) := by
    simp [z,point,spot2,compensate,h.slow.low.ne_zero]
  have f : Arc (fun s => a.tune (x s)) :=
    (h.strip_freq h0 za zm).congr (fun s _ => congrArg a.p.lens.freq (e s))
  have g : Arc (fun s => a.tune.Ω (x s)) :=
    (h.strip_speed h0 za zm).congr (fun s _ => by rw [tune_speed,← e])
  simp only [ω_eq]
  exact ⟨f,f.add (hc.arc.mul g),g⟩

theorem paid [ArcTheory] : Paid a.mist house a.tune where
  lifts := h.lifts
  eq p := p.rel.elim
  arc hx :=
    (h.prism (hx.maps zero_mem_delta)
      ⟨hx.arc.fst,fun _ hs => (mem_disc.mp (hx.probe hs)).fst.mono h.cheap⟩
      ⟨hx.arc.snd.fst,fun _ hs => (mem_disc.mp (hx.probe hs)).snd.fst.mono
        (h.delay.trans h.fog)⟩
      ⟨hx.arc.snd.snd.snd,fun _ hs => (mem_disc.mp (hx.probe hs)).snd.snd.snd.mono
        ((sub_le_self _ h.q).trans (h.delay.trans h.fog))⟩).1

theorem clock_period {x} (hx : x ∈ house) {k : Label K}
    (hc : k.c = 0) (ht : a.p.Time (a.clock k)) :
    a.tune (x+k) = a.tune x := by
  unfold Wave.tune Wave.note
  rw [h.clock_add,show (x+k).c = x.c by simp [lab,hc]]
  exact h.valid.optic.worthy.freq_time _ (spot_mem _ hx) _ ht

/-! ### Quiet variation -/

theorem frequency_price {z} (hz : z ∈ a.p.freqDom) :
    Price (1.9*a.baseCost) (a.p.lens.freq z - a.p.lens.freq (0,z.2)) :=
  h.power.of_abs_le ((h.valid.optic.freq_variation z hz).trans (le_abs_self _))

theorem inner {x} (hx : x ∈ shelf) {c} (hc : c ∈ disc a.p.w x) :
    c ∈ Icc 0.08 0.26 := by
  have d : |c-x| < |(0.001:K)| := ((mem_disc.mp hc).mono h.w).abs_lt (by zprice [])
  rw [abs_of_pos (show (0:K) < 0.001 by norm_num)] at d
  constructor <;> linarith only [hx.1,hx.2,abs_lt.mp d]

abbrev vary (a : Wave) (x : Label K) (c : K) := a.p.lens.freq (a.clock x,c)

theorem vary_hol {x} (hx : x ∈ house) :
    Hol (vary a x) (disc a.p.w x.c) := by
  intro z hz hm
  have p : Arc (fun t => ((a.clock x,z t), (0:K))) :=
    .pair (.pair (.const _) hz) (.const _)
  have q := h.strip_freq hx p
    (fun _ ht => ⟨mem_disc.mpr
      (.pair (by dsimp; rw [sub_self]; exact .zero) (mem_disc.mp (hm ht))),mem_disc_self⟩)
  simpa only [point,zero_div,add_zero] using q

omit h in
theorem vary_der (x : Label K) : difZ (vary a x) x.c 1 = -a.tune.Ω x := by
  rw [tune_speed,Harbor.Lens.speed,neg_neg]
  exact difZ_congr_line (Filter.Eventually.of_forall (fun _ => by simp [vary,spot2]))

theorem dale [ArcTheory] {x} (hx : x ∈ house) (y : Label K) (e : y.c = x.c) :
    Price (1.85*a.baseCost) (a.tune y - a.tune x) ∧
    Price (1.85*a.baseCost) (a.tune.ω y - a.tune.ω x) ∧
    Price (1.85*a.baseCost) (a.tune.Ω y - a.tune.Ω x) := by
  have p (c) (hc : c ∈ disc a.p.w x.c) :
      Price (1.9*a.baseCost) (vary a y c - vary a x c) := by
    have q (z) : Price (1.9*a.baseCost) (vary a z c - a.p.lens.freq (0,c)) :=
      h.frequency_price (freq_mem _ (h.inner hx hc))
    simpa using (q y).sub (q x)
  have u := h.vary_hol hx
  have v := h.vary_hol (x := y) (show y.c ∈ shelf from e.symm ▸ hx)
  rw [e] at v
  have d := (v.sub u).price_difZ_disc p mem_disc_self .one
  have vy := vary_der (a := a) y
  rw [e] at vy
  rw [HolAt.difZ_sub ⟨_,v⟩ ⟨_,u⟩,vy,vary_der,neg_sub_neg,← neg_sub (a.tune.Ω y),price_neg_iff] at d
  have s := d.mono (show 1.85*a.baseCost ≤ _ by linarith only [h.reserve])
  have f : Price (1.85*a.baseCost) (a.tune y - a.tune x) := by
    unfold Wave.tune Wave.note
    rw [e]
    exact (p _ mem_disc_self).mono (by linarith only [h.q])
  refine ⟨f,?_,s⟩
  rw [ω_eq,ω_eq,e,add_sub_add_comm,← mul_sub]
  exact f.add (by zprice +sign [s,hx.1,hx.2])

/-! ## Bands -/

theorem twist {x} (hx : x ∈ slab (Icc 0.239 0.241)) :
    a.tune.Ω x ∈ Icc (a.p.s / 1000) a.p.s ∧
    slope a.tune x ∈ Icc (a.p.s^2 / 1000) (a.p.s^2) := by
  rw [tune_speed,tune_slope]
  have hm : x ∈ house := ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩
  exact h.valid.optic.worthy.twist _ (spot_mem a hm) hx

omit h in
private theorem smallc {c} (hc : c ∈ shelf) (v : K) : |c*v| ≤ |v| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
    ⟨le_trans (by norm_num) hc.1,hc.2.trans (by norm_num)⟩)

abbrev distance (f : Note) (x) :=
  |f x - Harbor.weight| + |f.ω x - Harbor.weight| + |f.Ω x|

theorem close {x} (hx : x ∈ house) : distance a.tune x ≤ a.d 258 := by
  have r : |a.tune x - Harbor.weight| + |a.tune.Ω x| ≤ a.d 259 := by
    rw [tune_speed]
    exact h.valid.optic.worthy.freq_close _ (spot_mem _ hx)
  rw [distance,ω_eq,add_sub_right_comm]
  linarith only [h.gap1,r,abs_add_le (a.tune x - Harbor.weight) (x.c * a.tune.Ω x),
    smallc hx (a.tune.Ω x),abs_nonneg (a.tune.Ω x),abs_nonneg (a.tune x - Harbor.weight)]

omit h in
theorem weight_bounds : Harbor.weight ∈ Icc 0.19 0.195 := by
  have p : 0 ≤ Harbor.weight := inv_nonneg.mpr (K.sqrt_nonneg _)
  have e : Harbor.weight ^ 2 = 27⁻¹ := by
    rw [Harbor.weight,inv_pow,K.sq_sqrt (by norm_num)]
  exact ⟨(sq_le_sq₀ (by norm_num) p).mp (by rw [e]; norm_num),
    (sq_le_sq₀ p (by norm_num)).mp (by rw [e]; norm_num)⟩

theorem tempo {f : Note} {x} (hx : distance f x ≤ a.d 257) :
    f.ω x ∈ Icc 0.18 0.2 :=
  have p : |f.ω x - Harbor.weight| ≤ 0.0001 :=
    le_trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _))) (hx.trans h.tiny)
  ⟨by linarith only [weight_bounds.1,(abs_le.mp p).1],
   by linarith only [weight_bounds.2,(abs_le.mp p).2]⟩

/-- Enough for a band: at each point we match the legacy at some
point (same inclination), to low jet precision. -/
structure Match (a : Wave) (f : Note) (x y : Label K) : Prop where
  mem : y ∈ house
  c : y.c = x.c
  val : |f x - a.tune y| ≤ a.d 640
  speed : |f.Ω x - a.tune.Ω y| ≤ a.d 640
  slope : |slope f x - slope a.tune y| ≤ a.d 640

theorem match_close {f x y} (p : Match a f x y) :
    distance f x ≤ a.d 257 := by
  have r : |f.ω x - a.tune.ω y| ≤ a.d 640 + a.d 640 := by
    rw [ω_eq,ω_eq,← p.c,add_sub_add_comm,← mul_sub]
    exact (abs_add_le ..).trans (add_le_add p.val ((smallc p.mem _).trans p.speed))
  have d := h.close p.mem
  have s : |f.Ω x| ≤ a.d 640 + |a.tune.Ω y| := by
    simpa using (abs_sub_le (f.Ω x) (a.tune.Ω y) 0).trans (add_le_add_left p.speed _)
  unfold distance at d ⊢
  linarith only [d,h.gap2,s,p.val,r,abs_sub_le (f x) (a.tune y) Harbor.weight,
    abs_sub_le (f.ω x) (a.tune.ω y) Harbor.weight]

omit h in
private theorem widen {x y s : K} (hx : x ∈ Icc (s / 1000) s)
    (e : |y-x| ≤ s / 2000) : y ∈ Icc (s / 2000) (2*s) := by
  constructor <;> linarith only [hx.1,hx.2,abs_le.mp e]

theorem band {D} {f : Note} (ht : ∀ x ∈ slab D, f.toric x)
    (hm : ∀ x ∈ slab D, ∃ y, Match a f x y) : a.Band D f where
  toric := ht
  close x hx := (hm x hx).elim fun _ p => h.match_close p
  tempo x hx := (hm x hx).elim fun _ p => h.tempo (h.match_close p)
  twist x hx hi := by
    obtain ⟨y,p⟩ := hm x hx
    have z := h.twist (x := y) (show y.c ∈ _ by rw [p.c]; exact hi)
    have e : a.d 640 ≤ a.p.s / 2000 :=
      h.tiny2.trans (div_le_div_of_nonneg_right
        (by rw [sq]; exact mul_le_of_le_one_right h.spin.1 h.spin.2) (by norm_num))
    exact ⟨widen z.1 (p.speed.trans e),widen z.2 (p.slope.trans h.tiny2)⟩

theorem tuneBand : a.Band shelf a.tune :=
  h.band (fun _ _ _ _ => rfl)
    (fun x hx => ⟨x,hx,rfl,(by simpa using h.nonneg),(by simpa using h.nonneg),
      (by simpa using h.nonneg)⟩)

end Score

/-! ### Mute: stationary sample -/

def still (x : Label K) : Label K := (x.c,0,(0,0),0)

theorem still_c (x : Label K) (t : K) :
    still (x + t • Label.dc) = still x + t • Label.dc := by simp [still,Label.dc,lab]

theorem mute_speed (x) : a.mute.Ω x = a.tune.Ω (still x) :=
  congrArg Neg.neg (difZ_congr_line (Filter.Eventually.of_forall
    (fun t => congrArg a.tune (still_c x t))))

theorem mute_slope (x) : slope a.mute x = slope a.tune (still x) :=
  congrArg Neg.neg (difZ_congr_line (Filter.Eventually.of_forall
    (fun t => by rw [mute_speed,still_c])))

namespace Score
variable {a} (h : Score a)
include h

theorem muteBand : a.Band a.core a.mute := by
  refine h.band (fun _ _ _ _ => rfl) (fun x hx => ⟨still x,h.core hx,rfl,?_,?_,?_⟩)
  · change |a.mute x - a.mute x| ≤ _
    simpa using h.nonneg
  · rw [mute_speed,sub_self,abs_zero]
    exact h.nonneg
  · rw [mute_slope,sub_self,abs_zero]
    exact h.nonneg

theorem mute_lifts : LiftsOn a.mute (slab a.core) :=
  h.lifts.comp (f := still) (.pair LiftsOn.id.fst (.const _)) (fun _ hx => h.core hx)

variable [ArcTheory]

theorem mute_arc {x : K → Label K} (hx : x 0 ∈ slab a.core)
    (hc : Tremor a.mist (fun s => (x s).c)) : Arc (fun t => a.mute (x t)) :=
  (h.prism (x := fun t => still (x t)) (h.core hx)
    (hc.mono h.cheap) (.const _) (.const _)).1

theorem mutePaid : Paid a.mist (slab a.core) a.mute where
  lifts := h.mute_lifts
  eq p := p.rel.elim
  arc hx := h.mute_arc (hx.maps zero_mem_delta)
    ⟨hx.arc.fst,fun _ ht => (mem_disc.mp (hx.probe ht)).fst⟩

theorem chordWage : Wage a.chord a.mute where
  lifts := h.mute_lifts
  eq p := congrArg (fun c => a.tune (c,0,(0,0),0)) p.rel.1
  arc hx := h.mute_arc (hx.maps zero_mem_delta)
    (((chord_pane a).pass hx).c.mono h.fog_le)

end Score

/-! ### Corrections small through low jets -/

section
variable [ArcTheory] {a}

theorem speed_add {f g : Note} {x} (hf : HolAt f x) (hg : HolAt g x) :
    (f+g).Ω x = f.Ω x + g.Ω x :=
  (congrArg Neg.neg (hf.difZ_add hg _)).trans (neg_add ..)

theorem hol_speed {f : Note} {x} (hf : HolAt f x) : HolAt f.Ω x :=
  (hf.holAt_difZ_const _).neg

theorem slope_add {f g : Note} {x} (hf : HolAt f x) (hg : HolAt g x) :
    slope (f+g) x = slope f x + slope g x := by
  have e := difZ_congr ((hf.eventually.and hg.eventually).mono
    (fun _ p => speed_add p.1 p.2)) Label.dc
  rw [slope,e,(hol_speed hf).difZ_add (hol_speed hg),neg_add]

variable [GenericAPI.SizeTheory]

theorem low_iter {C r slack x} (h : a.low C r slack x) (hs : 0 ≤ slack)
    (j : ℕ) (hj : j ≤ 2) :
    |iterZ j r x (fun _ => Label.dc)| ≤ a.d 640 := by
  have p : Cart.size (fun _ : Fin j => (Label.dc : Label K)) ≤ 1 := by
    rw [Cart.size_le_iff]
    refine ⟨zero_le_one, ?_⟩
    rintro ⟨_,(_|_|(_|_)|_)⟩ <;> first
      | exact (abs_one (α := K)).le
      | exact (abs_zero (α := K)).le.trans zero_le_one
  have q := Cart.abs_coord_le_size
    (iterZ j C x (fun _ => Label.dc),iterZ j r x (fun _ => Label.dc)) (Sum.inr ())
  exact ((h j hj _ p).trans (sub_le_self _ hs)).trans' q

theorem low_slope {C r slack x} (h : a.low C r slack x) (hs : 0 ≤ slack) (hr : HolAt r x) :
    |r x| ≤ a.d 640 ∧ |r.Ω x| ≤ a.d 640 ∧ |slope r x| ≤ a.d 640 := by
  unfold slope Note.Ω
  rw [(hr.holAt_difZ_const _).difZ_neg,neg_neg,abs_neg]
  simpa only [iterZ_succ,iterZ_zero] using
    And.intro (low_iter h hs 0 (by decide))
      (And.intro (low_iter h hs 1 (by decide)) (low_iter h hs 2 le_rfl))

end

namespace Score
variable {a} (h : Score a)
include h

theorem buffer_core : Buffered a.mist (slab a.core) :=
  fun _ hx _ hy => h.buffer hx (mem_disc.mpr (mem_disc.mp hy).fst)

variable [ArcTheory]

theorem tunePaid : Paid a.mist (slab a.core) a.tune :=
  h.paid.mono (fun _ hx => h.core hx)

theorem mix [GenericAPI.SizeTheory] {C r w slack}
    (g : a.Clear C r w slack) (hw : a.mist ≤ w) (hs : 0 ≤ slack) :
    a.Band a.core (a.tune + r) := by
  refine h.band (fun x hx θ ψ => congrArg (a.tune x + ·) (g.toric x hx θ ψ)) ?_
  intro x hx
  have ht := h.tunePaid.holAt h.buffer_core hx
  have hr := g.rent.holAt (h.buffer_core.weaken hw) hx
  obtain ⟨u,v,p⟩ := low_slope (g.low x hx) hs hr
  refine ⟨x,h.core hx,rfl,by simpa using u,?_,?_⟩
  · rw [speed_add ht hr,add_sub_cancel_left]
    exact v
  · rw [slope_add ht hr,add_sub_cancel_left]
    exact p

/-! ## The fresh band -/

theorem home : field a ⊆ house :=
  fun _ hx => h.core (h.ridge hx)

theorem on_turn {x} (hx : x ∈ house) (k) (hk : a.Turn k) :
    a.tune (x+k) = a.tune x := h.clock_period hx hk.c (h.turn hk)

theorem listen {x} (hx : (listener a).Trial x) :
    Arc (fun s => a.tune (x s)) ∧ Arc (fun s => a.tune.ω (x s)) ∧
      Arc (fun s => a.tune.Ω (x s)) :=
  h.prism (h.home (hx.maps zero_mem_delta))
    (hx.probe.1.mono h.cheap)
    (hx.probe.2.1.mono (h.delay.trans h.fog))
    (hx.probe.2.2.mono (sub_le_sub_right h.delay _))

theorem quiet : Wage (listener a) a.tune where
  lifts := h.lifts.mono h.home
  arc hx := (h.listen hx).1
  eq p := by
    simpa using (h.on_turn (h.home p.left) _ p.rel).symm

theorem move {m : a.Move} (g : m.Correct) {x} (hx : m.schedule.Trial x) :
    (listener a).Trial x := by
  have px := h.tariff.accept (g.back.trial hx)
  have e (t) (ht : t ∈ delta) := g.cv _ (px.maps ht)
  refine ⟨hx.arc,hx.maps,px.probe.1.congr ?_,px.probe.2.1.congr ?_,
    hx.arc.snd.snd.snd,g.time hx⟩
  · exact fun t ht => (e t ht).1.symm.trans (congrArg _ (g.right _ (hx.maps ht)))
  · exact fun t ht => (e t ht).2.symm.trans (congrArg _ (g.right _ (hx.maps ht)))

/-- Music on this score. -/
theorem music [GenericAPI.SizeTheory] : a.Music where
  prism hx h0 hc hv ht := h.prism h0
    ⟨hx.fst,hc⟩ ⟨hx.snd.fst,hv⟩ ⟨hx.snd.snd.snd,ht⟩
  paid := h.paid
  omega _ _ := tune_speed ..
  close _ := h.close
  twist _ := h.twist
  band := h.tuneBand
  dale _ := h.dale
  loop _ hx _ hk := h.clock_period hx hk.c (h.loop hk)
  turn _ := h.on_turn
  chordOpen := h.chordOpen
  muteBand := h.muteBand
  mutePaid := h.mutePaid
  chordWage := h.chordWage
  beatOpen := h.beatOpen
  mix := h.mix
  chimeOpen := h.tariff.chime
  chimeWage := h.tariff.wage h.quiet
  moveWage _ g :=
    ⟨h.quiet.lifts,fun hx => h.quiet.arc (h.move g hx),
      fun p => h.quiet.eq ⟨p.left,p.right,p.rel⟩⟩

theorem easy_speed {f : Note} {x} (hx : distance f x ≤ a.d 257) :
    Price 0 (f.Ω x) := by
  have g : |f.Ω x| ≤ |0.0001| :=
    ((le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans
      (hx.trans h.tiny)).trans (le_abs_self _)
  exact (show Price 0 (0.0001:K) by zprice []).of_abs_le g

end Score

/-! ## Further schedule consequences -/

structure Deck (P : Board) (w : ℝ) : Prop where
  openFee : P.Open w
  c {x y} : P.Pair x y → y.c = x.c

namespace Deck
variable {P : Board} {w} (h : Deck P w)
include h

theorem wageC : Wage P (fun x => x.c) :=
  ⟨LiftsOn.id.fst,fun hx => hx.arc.fst,fun p => (h.c p).symm⟩

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem speed {f : Note} (hf : Wage P f) : Wage P f.Ω :=
  (hf.dif h.openFee _).neg

theorem tempo {f : Note} (hf : Wage P f) : Wage P f.ω :=
  hf.sub (h.wageC.mul (hf.dif h.openFee _))

end Deck

namespace Score
variable {a} (h : Score a)
include h

theorem chimeDeck : Deck a.chime (a.w 40) :=
  ⟨h.tariff.chime,fun p => (turn_cv p.rel).1⟩

theorem chordDeck : Deck a.chord (a.w 40) :=
  ⟨h.chordOpen,fun p => p.rel.1.symm⟩

theorem beatDeck : Deck a.beat (a.w 181) := by
  refine ⟨h.beatOpen,?_⟩
  intro x y p
  rcases p.rel with r | ⟨_,_,rfl⟩
  · exact sub_eq_zero.mp r.c
  · rfl

theorem slack : a.baseCost ≤ 1.85*a.baseCost := by linarith only [h.q]

omit h in
theorem toQuiet {g : Note} (hg : Wage a.chime g)
    (ha : ∀ x, (listener a).Trial x → Arc (fun t => g (x t))) :
    Wage (listener a) g :=
  ⟨hg.lifts,fun hx => ha _ hx,fun p => hg.eq ⟨p.left,p.right,p.rel⟩⟩

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem beatFreq {x} (hx : x ∈ field a) : a.tune.ω x ∈ Icc 0.18 0.2 :=
  h.tuneBand.tempo x (h.home hx)

theorem melody_speed : Melody a a.tune.Ω where
  wage := toQuiet (h.chimeDeck.speed (h.tariff.wage h.quiet)) fun _ hx => (h.listen hx).2.2
  toric _ _ _ _ := by rw [tune_speed,tune_speed]
  price _ hx := h.easy_speed (h.tuneBand.close _ (h.home hx))
  slow _ hx _ := (h.dale (h.home hx) (pin _ _) rfl).2.2.mono h.slack

theorem melody_tempo : Melody a a.tune.ω where
  wage := toQuiet (h.chimeDeck.tempo (h.tariff.wage h.quiet)) fun _ hx => (h.listen hx).2.1
  toric _ _ _ _ := by rw [ω_eq,ω_eq,tune_speed,tune_speed]; rfl
  price _ hx := (Temper.stamp_tempo (h.beatFreq hx)).price
  slow _ hx _ := (h.dale (h.home hx) (pin _ _) rfl).2.1.mono h.slack

theorem firm [GenericAPI.SizeTheory] : Firm a where
  toTariff := h.tariff
  Ω := h.melody_speed
  ω := h.melody_tempo
  tempo _ := h.beatFreq
  valid := h.valid
  music := h.music
  little := Price.one.of_le h.spin.1 h.spin.2
  zone _ := h.zone _

end Score

/-! ## Beat and chord flow stability

Here the schedules see angular and temporal motions at the same
rate. Their higher price on parameter motions leaves room for
substantial flow time. Unlike the fresh case no time change is needed.
-/

abbrev fare (w p : ℝ) : WindowCost := ⟨w,p,p,p⟩

structure Arena (P : Board) (D : Set K) (w p b : ℝ) : Prop where
  pane : Pane P D (fare w p)
  deck : Deck P w
  buf : Buffered b (slab D)
  pos : 0 < b
  cheap : 4*b ≤ p
  high : p + 2*b ≤ w
  parallel {x y} : P.Pair x y → ∀ θ ψ t,
    P.Pair (x + drift θ ψ t) (y + drift θ ψ t)

namespace Arena
variable {P D w p b} (h : Arena P D w p b)
include h

theorem bp : b ≤ p := by linarith only [h.pos,h.cheap]
theorem pw : p ≤ w := by linarith only [h.pos,h.high]
theorem dom {x} : x ∈ P.dom ↔ x ∈ slab D := h.pane.mem

theorem test {x} (hx : P.Trial x) {t} (ht : t ∈ delta) :
    High p (x t - x 0) :=
  have g := (h.pane.pass hx).sees t ht
  .pair (g.c.mono h.pw) (.pair (g.v.mono h.pw) (.pair (g.θ.pair g.ψ) g.t))

theorem accept {f : Note} (hf : Paid b (slab D) f) {x} (hx : P.Trial x) :
    Arc (fun t => f (x t)) :=
  hf.arc ⟨hx.arc,fun _ ht => h.dom.mp (hx.maps ht),
    fun _ ht => mem_disc.mpr ((h.test hx ht).mono h.bp)⟩

theorem wage {f : Note} (hf : Paid b (slab D) f)
    (eq : ∀ {x y}, P.Pair x y → f x = f y) : Wage P f :=
  ⟨hf.lifts.mono (fun _ => h.dom.mp),fun hx => h.accept hf hx,eq⟩

variable [ArcTheory] [IntegrationTheory] [GenericTheory]
variable {g : Note} (hg : Paid b (slab D) g) (hp : ∀ x ∈ slab D, Price 0 (g x))
include hg hp

theorem motion {x y} (hx : x ∈ slab D) {u} (hu : b ≤ u) (he : High u (y - x)) :
    High (u-b) (g y - g x) :=
  ((hg.hol h.buf hx).high_sub_disc (fun _ hz => hp _ (h.buf hx hz))
    (mem_disc.mpr (he.mono hu)) mem_disc_self he).mono (by linarith only)

theorem slip {x} (hx : P.Trial x) {t} (ht : t ∈ delta) :
    Price (3*b) (g (x t) - g (x 0)) :=
  (h.motion hg hp (h.dom.mp (hx.maps zero_mem_delta)) h.bp
    (h.test hx ht)).price.mono (by linarith only [h.cheap])

variable (htor : ∀ x ∈ slab D, g.toric x)
include htor

theorem map_motion {x} (hx : P.Trial x) {t} (ht : t ∈ delta) (s) :
    High (w-b) (g ((x t).atT s) - g ((x 0).atT s)) := by
  have x0 : (x 0).atT s ∈ slab D := (h.dom (x:=x 0)).mp (hx.maps zero_mem_delta)
  have xt : (x t).atT s ∈ slab D := (h.dom (x:=x t)).mp (hx.maps ht)
  rw [← htor _ xt 0 0, ← htor _ x0 0 0]
  have e := (h.pane.pass hx).sees t ht
  exact h.motion hg hp (x := pin (x 0) s) x0 (h.bp.trans h.pw)
    (.pair e.c (.pair e.v (by rw [sub_self]; exact .zero)))

theorem advance {x} (hx : P.Trial x) {r} (hr : Price (-b) r) :
    Tremor p (fun t => g.advance r (x t)) := by
  have xm : MapsTo x delta (slab D) := fun _ ht => h.dom.mp (hx.maps ht)
  have xp := h.pane.pass hx
  constructor
  · refine Note.arc_advance hg.lifts (.const _) hx.arc xm ?_
    intro s _
    exact h.accept hg (h.pane.trial
      ⟨xp.c,xp.v,xp.θ,xp.ψ,xp.t.add (.const _)⟩ (fun _ ht => h.dom.mpr (xm ht)))
  intro t ht
  let a := (x 0).t
  let c := (x t).t
  let u (s) := g ((x t).atT s)
  let v (s) := g ((x 0).atT s)
  have ul : Lifts u := Note.lifts_time hg.lifts (xm ht)
  have vl : Lifts v := Note.lifts_time hg.lifts (xm zero_mem_delta)
  have d : High p (c-a) := xp.t.high _ ht
  have e : High p (cup a (a+r) u - cup a (a+r) v) := by
    rw [← cup.sub]
    exact (cup.high (a := a) (b := a+r) (ul.sub vl) (p := -b) (by simpa using hr)
      (fun _ _ => h.map_motion hg hp htor hx ht _)).mono (by linarith only [h.high])
  have endcap (l k) (q : High p (k-l)) : High p (cup l k u) :=
    (cup.high_length ul q
      (fun s => hp ((x t).atT s) (xm ht))).mono (add_zero _).ge
  have eq : cup c (c+r) u - cup a (a+r) v =
      (cup a (a+r) u - cup a (a+r) v) - cup a c u + cup (a+r) (c+r) u := by
    have h₁ := cup.add ul a c (c+r)
    have h₂ := cup.add ul a (a+r) (c+r)
    linear_combination h₁ - h₂
  change High p (cup c (c+r) u - cup a (a+r) v)
  rw [eq]
  exact (e.sub (endcap a c d)).add (endcap _ _ (by simpa using d))

end Arena

/-- Flow assumptions. -/
structure Ready (P D w p b) (f : Note) : Prop extends Arena P D w p b where
  paid : Paid b (slab D) f
  wage : Wage P f
  toric : ∀ x ∈ slab D, f.toric x
  tempo : ∀ x ∈ slab D, ExactPrice 0 (f.ω x)
  speed : ∀ x ∈ slab D, Price 0 (f.Ω x)

theorem add_drift (x : Label K) (θ ψ r) :
    x + drift θ ψ r = (x.c,x.v,(x.θ+θ,x.ψ+ψ),x.t+r) := by
  apply extL <;> simp [drift,lab]

theorem orbit_eq (f : Note) (x : Label K) (r) :
    f.orbit r x = x + drift (Note.advance f.ω r x) (Note.advance f.Ω r x) r :=
  (add_drift ..).symm

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]

theorem advance_eq {D} {g : Note} (hg : LiftsOn g (slab D))
    {x} (hx : x ∈ slab D) (r) :
    g.advance r x = cup 0 r (fun s => g (x + drift 0 0 s)) := by
  have p := cup.shift (Note.lifts_time hg hx) 0 r x.t
  rw [zero_add,add_comm r] at p
  refine p.symm.trans (cup.congr fun s => ?_)
  rw [add_drift,add_zero,add_zero,add_comm s]

namespace Ready
variable {P D w p b} {f : Note} (h : Ready P D w p b f)
include h

theorem sails : f.Sails D := Note.sails h.buf h.paid h.toric

theorem pair {x y} (q : P.Pair x y) (r) : P.Pair (f.orbit r x) (f.orbit r y) := by
  have e {g : Note} (hg : Wage P g) : g.advance r x = g.advance r y :=
    have l := hg.lifts.mono (fun _ => h.dom.mpr)
    (advance_eq l (h.dom.mp q.left) r).trans
      ((cup.congr (fun s => hg.eq (h.parallel q 0 0 s))).trans
        (advance_eq l (h.dom.mp q.right) r).symm)
  rw [orbit_eq,orbit_eq,e (h.deck.tempo h.wage),e (h.deck.speed h.wage)]
  exact h.parallel q _ _ _

theorem maps (r) : MapsTo (f.orbit r) P.dom P.dom :=
  fun x hx => h.dom.mpr ((h.dom (x:=x)).mp hx)

theorem trial {x} (hx : P.Trial x) {r} (hr : Price (-b) r) :
    P.Trial (fun s => f.orbit r (x s)) :=
  have xp := h.pane.pass hx
  have pp := Note.pay_speed h.buf h.paid
  have t := h.advance pp.1 (fun _ hz => (h.tempo _ hz).price)
    (fun _ => h.sails.toric_ω) hx hr
  have s := h.advance pp.2 h.speed (fun _ => h.sails.toric_Ω) hx hr
  h.pane.trial ⟨xp.c,xp.v,xp.θ.add t,xp.ψ.add s,xp.t.add (.const _)⟩
    (fun _ hs => h.maps r (hx.maps hs))

theorem route : Route P f (fun _ => 1) f.orbit where
  lifts := h.sails.lifts LiftsOn.id.fst LiftsOn.id.snd (fun _ hz => h.dom.mp hz.2)
  maps := h.maps
  c _ _ := rfl
  zero hx := h.sails.zero (h.dom.mp hx)
  add hx t u := (add_comm t u).symm ▸ h.sails.add (h.dom.mp hx) u t
  rate := .const _
  range _ := ⟨le_rfl,by norm_num⟩
  dif hx := by
    have m := h.dom.mp hx
    simpa only [one_smul,h.sails.zero m] using h.sails.dif m 0
  pair := h.pair
  trial hx ht := h.trial hx (ht.mono (neg_nonpos.mpr h.pos.le))

theorem slow {u} {x} (hx : x ∈ slab D) {s} (hs : Price u s) :
    Price u (f.orbit s x - x) := by
  have p {g : Note} (gl : LiftsOn g (slab D)) (gp : ∀ z ∈ slab D, Price 0 (g z)) :
      Price u (g.advance s x) :=
    (cup.price (Note.lifts_time gl hx) (p := u)
      (by simpa using hs) (fun _ => gp _ hx)).mono (add_zero _).ge
  rw [orbit_eq,add_sub_cancel_left]
  exact .pair .zero (.pair .zero (.pair
    ((p h.sails.lifts_ω (fun _ hz => (h.tempo _ hz).price)).pair
      (p h.sails.lifts_Ω h.speed)) hs))

end Ready

/-! ## Assembling the strings -/

structure Concert (a : Wave) : Prop extends Score a where
  fog_pos : 0 < a.mist
  chord_cheap : 4*a.mist ≤ a.w 38
  chord_high : a.w 38 + 2*a.mist ≤ a.w 40
  beat_fog : a.mist ≤ a.w 160
  beat_cheap : 4*a.w 160 ≤ a.w 180
  beat_high : a.w 180 + 2*a.w 160 ≤ a.w 181
  beat_fee : 4*a.w 160 ≤ a.w 185
  travel : Price (-(a.w 160)) a.travel
  duration : 2 * mon (2*a.w 160) ≤ a.travel
  open_pos : 0 ≤ a.w 48
  chime_fee : 5*a.w 40 + a.j + a.w 48 ≤ a.w 50

namespace Concert
variable {a} (h : Concert a)
include h

theorem chime_pos : 0 ≤ a.w 50 :=
  by linarith only [h.fog_pos,h.fog_le,h.open_pos,h.j,h.chime_fee]

theorem bpos : 0 < a.w 160 := h.fog_pos.trans_le h.beat_fog

theorem chordArena : Arena a.chord a.core (a.w 40) (a.w 38) a.mist where
  pane := chord_pane a
  deck := h.chordDeck
  buf := h.buffer_core
  pos := h.fog_pos
  cheap := h.chord_cheap
  high := h.chord_high
  parallel q θ ψ t := by
    rw [add_drift,add_drift]
    refine ⟨q.left,q.right,q.rel.1,?_⟩
    simp only [Label.θ,add_sub_add_right_eq_sub]
    exact q.rel.2

theorem beatArena : Arena a.beat a.core (a.w 181) (a.w 180) (a.w 160) where
  pane := beat_pane a
  deck := h.beatDeck
  buf := h.buffer_core.weaken h.beat_fog
  pos := h.bpos
  cheap := h.beat_cheap
  high := h.beat_high
  parallel q θ ψ t := by
    refine ⟨by rw [add_drift]; exact q.left,by rw [add_drift]; exact q.right,?_⟩
    rcases q.rel with r | ⟨i,v,rfl⟩
    · left
      rw [add_sub_add_right_eq_sub]
      exact r
    · right
      rw [add_drift,add_drift]
      exact ⟨i,v+ψ,rfl⟩

theorem chordReady : Ready a.chord a.core (a.w 40) (a.w 38) a.mist a.mute where
  toArena := h.chordArena
  paid := h.mutePaid
  wage := h.chordWage
  toric := h.muteBand.toric
  tempo _ hx := Temper.stamp_tempo (h.muteBand.tempo _ hx)
  speed _ hx := h.easy_speed (h.muteBand.close _ hx)

theorem beatReady {f g} (d : a.Drive f g) :
    Ready a.beat a.core (a.w 181) (a.w 180) (a.w 160) f where
  toArena := h.beatArena
  paid := d.paid
  wage := h.beatArena.wage d.paid d.eq
  toric := d.band.toric
  tempo _ hx := Temper.stamp_tempo (d.band.tempo _ hx)
  speed _ hx := h.easy_speed (d.band.close _ hx)

theorem stroke {f g} (d : a.Drive f g) :
    Stroke.Ready a.beat f g f.orbit (a.w 160) a.travel := by
  have r := h.beatReady d
  have pg : ∀ x ∈ slab a.core, Price 0 (g x) :=
    fun _ hx => Price.one.of_le (d.range _ hx).1 (d.range _ hx).2
  refine ⟨r.route,h.beatArena.wage d.patch_paid d.patch_eq,
    fun hx => d.range _ hx,fun hx => d.hit _ hx,h.duration,h.travel,
    ?_,fun hx => r.trial hx,h.beatArena.slip d.patch_paid pg⟩
  intro x s t hx hd
  have y := r.maps t hx
  have z := r.slow y hd
  rw [← r.route.add hx,sub_add_cancel] at z
  exact (h.beatArena.motion d.patch_paid pg y le_rfl
    (z.high (by linarith only [h.bpos]))).mono (sub_nonneg.mpr le_rfl)

end Concert

variable [Glow.Theory]

theorem Route.strings {P f k R} (h : Route P f k R) {b} (ho : P.Open b)
    {fee} (he : 0 ≤ fee) {patch}
    (val : ∀ g : Note, Wage P g → ∃ v l : Note, Wage P v ∧ Wage P l ∧
      (∀ x ∈ P.dom, difZ v x (f.X x) + l x = g x ∧ Allowed patch l x ∧
        (patch = none → v x.anchor = 0)) ∧
      (∀ p c, Slice P p g c → Slice P (p-fee) v c ∧ Slice P (p-fee) l c)) :
    Strings P fee f patch where
  value g hg _ := val g hg
  normal _ _ hm hn hg hp :=
    let ⟨_,a,b,s⟩ := h.normal ho hm hn hg hp
    ⟨_,a,b,fun _ _ i => slice_lower (s _ _ i) (sub_le_self _ he)⟩

namespace Concert
variable {a} (h : Concert a)
include h

theorem stringsChord : Strings a.chord (a.w 50) a.mute none := by
  have r := h.chordReady
  refine r.route.strings h.chordOpen h.chime_pos ?_
  intro g hg
  obtain ⟨_,_,hv,hl,e,s⟩ := Opening.solve (chord_pane a) (fun _ _ => Iff.rfl)
    (h.chordDeck.tempo h.chordWage) (fun _ => r.sails.toric_ω) r.tempo hg
  refine ⟨_,_,hv,hl,fun _ hx => ⟨(e _ hx).1,(e _ hx).2.1,fun _ => (e _ hx).2.2⟩,
    fun p c hp => ?_⟩
  obtain ⟨sv,sl⟩ := s p c hp
  have k := sub_le_self p h.chime_pos
  exact ⟨slice_lower sv k,slice_lower sl k⟩

theorem stringsBeat {f patch} (d : a.Drive f patch) :
    Strings a.beat (a.w 185) f (some {x | patch x ≠ 0}) := by
  have r := h.stroke d
  refine r.route.strings h.beatOpen (by linarith only [h.bpos,h.beat_fee]) ?_
  intro g hg
  obtain ⟨_,_,hv,hl,e,s⟩ := r.solve hg h.beatOpen
  refine ⟨_,_,hv,hl,
    fun _ hx => ⟨(e _ hx).1,fun hz => (e _ hx).2 (not_not.mp hz),nofun⟩,
    fun p c hp => ?_⟩
  obtain ⟨sv,sl⟩ := s p c hp
  exact ⟨slice_lower sv (by linarith only [h.beat_fee]),
    slice_lower sl (by linarith only [h.beat_fee,h.bpos])⟩

variable [FourierTheory]

theorem stringsChime (hc : Cone.Clearance a)
    (m : a.Move) (hm : m.Correct) :
    Strings m.schedule (a.w 50) a.tune none := by
  have r : StageOK m := ⟨h.firm.toTemper,hm⟩
  refine r.route.strings hm.openFee h.chime_pos ?_
  intro g hg
  obtain ⟨_,_,hv,hl,e,s⟩ := r.solve (Cone.solve h.firm.toTemper hc) h.open_pos hg
  refine ⟨_,_,hv,hl,fun _ hx => ⟨(e _ hx).1,(e _ hx).2.1,fun _ => (e _ hx).2.2⟩,
    fun p c hp => ?_⟩
  obtain ⟨sv,sl⟩ := s p c hp
  have k : p - a.w 50 ≤ p - 5*a.w 40 - a.j - a.w 48 := by
    linarith only [h.chime_fee]
  exact ⟨slice_lower sv k,slice_lower sl k⟩

theorem plays (hc : Choir a.p a.peak → Cone.Clearance a) : a.Plays where
  chord := h.stringsChord
  beat := h.stringsBeat
  chime hp := h.stringsChime (hc hp)

end Concert

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal
