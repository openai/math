module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutInvoice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPISprig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPIRendering

/-!
# Transition waves: marker pixels

ADS `dann`, F.C2. Proof of Sprig (marker warranty).

* Write the glued marker seed by an individual pixel through any lit point.
* For each mode on the clocks except the mask (a slice), nonvanishing implies
  an active slot (pinned note), the right integrality, and the satellite
  condition. The remaining (mask) mode is bounded since we have some
  regularity in mask position, given by the shape of the smooth badge cutoff.
* For raw weather: wipe off the phase (paying the currency difference as
  in Invoice), so the active slot now stays fixed.
* For TT clearance: an active mode has to be a pure solo, even though it
  may have some mask frequency too. Use an exact formula for the
  seed coefficient after taking out the carrier; what remains (other than
  the polarized spatial badge and some cutoffs) is constant on the ruling.
  Get projection to itself; on the full shutter, a pure waveform germ.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] {m : Menu}

namespace Yard
open scoped ZoomCalc.KGrow

variable [Zoom] {ρ : Type} {y : Yard m ρ} {h : Hue m}

-- Uniform internal context.

set_option linter.unusedSectionVars false

variable [Finite ρ] [Flute] [E.Size]
variable [Pen.Press] [Camera] [Heads] [CameraLaw] [Return] [Lyre.Theory]

namespace Proper

variable (hy : y.Proper)
include hy

theorem pkg : y.skin.Package hy.year.A :=
  Lyre.Theory.furnish hy.ready hy.roll hy.scale hy.skin

theorem propels (en : y.skin.enjoys h) : y.skin.Propels h y.route :=
  hy.pkg.propels h en

theorem stage (en : y.skin.enjoys h) {a} (ha : y.b.Lit h a) :
    y.skin.Stage ((y.b.chart h).pos a) :=
  ⟨h, en, ((hy.coast h).chart.pad_at ha.light_pos).symm ▸ ha⟩

theorem canopy {x a} (hx : x ∈ y.patch h) (ha : y.Witness h x a) :
    (y.b.wing h).canvas a = 1 := by
  have p := hy.propels hx.1
  rw [← ha.2] at hx
  exact (p.beam ha.1.shine_pos).canvas ⟨p.lit ha.1, hx.2.1⟩

end Proper

section Glue
variable {M : Type} [AddCommGroup M] [Module KC M]

def glue (y : Yard m ρ) (h : Hue m) (f : Coord K → M) (x : K4) : M :=
  let c := y.b.chart h
  flare 5 (c.pad x) • ∑ j, (c.share j x : KC) • f (c.back j x)

structure Seamless (y : Yard m ρ) (h : Hue m) (f : Coord K → M) : Prop where
  support {a} : y.b.Lit h a → f a ≠ 0 → (y.b.chart h).pos a ∈ y.patch h
  duplicate {x a a'} : x ∈ y.patch h → y.Witness h x a → y.Witness h x a' → f a = f a'

private theorem flare_five {u} (g : flare 5 u ≠ 0) : Stave.Bright u := by
  have p : 1 / 64 ≤ u := by
    by_contra! n
    apply g
    rw [flare, K.smoothTransition.zero_of_nonpos (by norm_num; linarith only [n])]
    simp
  exact ⟨1 / 64, by norm_num, by rw [map_div₀, map_one, map_ofNat]; exact p⟩

namespace Seamless

variable (hy : y.Proper) {f : Coord K → M} (s : y.Seamless h f)
include hy s

theorem active {x} (n : y.glue h f x ≠ 0) : x ∈ y.patch h := by
  simp only [glue, ne_eq, smul_eq_zero, not_or] at n
  have p := flare_five n.1
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero n.2
  rw [Ne, smul_eq_zero, not_or] at hj
  have c := (hy.coast h).chart
  have hp : 0 < (y.b.chart h).share j x :=
    lt_of_le_of_ne (c.share j x).1 (fun e => hj.1 (by rw [← e]; simp))
  rw [← c.pos_back p.pos hp]
  exact s.support (by rw [Roll.Lit, c.light_back p.pos hp]; exact p) hj.2

theorem on {x a} (hx : x ∈ y.patch h) (ha : y.Witness h x a) :
    y.glue h f x = f a := by
  have c := (hy.coast h).chart
  have p : (y.b.chart h).pad x = 1 := by rw [← ha.2, c.pad_at (hy.witness_lit ha).light_pos,
    (hy.coast h).light ha.1]
  have u : 0 < (y.b.chart h).pad x := p.symm ▸ zero_lt_one
  simp only [glue]
  rw [p, flare, K.smoothTransition.one_of_one_le (by norm_num)]
  calc
    _ = ∑ j, ((y.b.chart h).share j x : KC) • f a := by
      simp only [KC.ofK_one, one_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases (c.share j x).1.eq_or_lt with e | e
      · simp [← e]
      rw [s.duplicate hx _ ha]
      exact hy.patch_of_lit hx (by rw [Roll.Lit, c.light_back u e, p]; exact Stave.bright_one)
        (c.pos_back u e)
    _ = f a := by rw [← Finset.sum_smul, ← KC.ofK_sum, c.sum_share u, KC.ofK_one, one_smul]

theorem lit {a} (ha : y.b.Lit h a) : y.glue h f ((y.b.chart h).pos a) = f a := by
  by_cases hx : (y.b.chart h).pos a ∈ y.patch h
  · exact s.on hy hx (hy.patch_of_lit hx ha rfl)
  exact (not_ne_iff.mp (mt (s.active hy) hx)).trans (not_ne_iff.mp (mt (s.support ha) hx)).symm

end Seamless
end Glue

/-! ## Support and duplicates -/

namespace Proper
open scoped ZoomCalc.ZRead
variable (hy : y.Proper)

theorem shine {l} (s : y.sprout h l ≠ 0) {r : ℝ} (hr : r < 0.8) :
    K.real r ≤ (y.b.wing h).shine l := by
  refine (K.real_strictMono hr).le.trans ?_
  by_contra! n
  unfold sprout at s
  apply s
  apply K.smoothTransition.zero_of_nonpos
  norm_num [map_ofNat] at n
  linarith only [n]

include hy

theorem patch_tint {a} (en : y.skin.enjoys h) (s : y.tint h a ≠ 0) :
    y.Witness h ((y.b.chart h).pos a) a ∧ (y.b.chart h).pos a ∈ y.patch h := by
  simp only [tint, ne_eq, mul_eq_zero, not_or] at s
  obtain ⟨⟨s, p⟩, c⟩ := s
  have m : 0 < (y.b.wing h).canvas a := by
    by_contra! n
    exact p (K.smoothTransition.zero_of_nonpos (by linarith only [n]))
  have l : y.b.Lit h a := by
    rw [Roll.Lit, (hy.coast h).light_canvas m]
    exact Stave.bright_one
  have b := hy.skin.supp _ (hy.stage en l) c
  have w : y.Witness h ((y.b.chart h).pos a) a :=
    ⟨((hy.propels en).attach ⟨l, b⟩
      (fun _ hr => shine s (lt_trans hr (by norm_num)))).1, rfl⟩
  exact ⟨w, en, b, a, w⟩

variable {P : Post m K} {e : Leaf m} {I : Ink ρ}

theorem pop_attached {a} (g : Attached (y.b.wing h) a) : y.pop h a = 1 := by
  have u := g.2 0.8 (by norm_num)
  norm_num [map_ofNat] at u
  exact K.smoothTransition.one_of_one_le (by linarith only [u])

theorem glint (e : Leaf m) : y.skin.Glint e.hue (y.b.vel e.pool e.val) e.pol :=
  hy.pkg.glint _ _ _

theorem duplicate_brace (e : Leaf m) {x a a'} (ha : y.Witness e.hue x a)
    (ha' : y.Witness e.hue x a') : y.brace e a = y.brace e a' := by
  obtain ⟨_, t⟩ := hy.related ha' ha
  have b := (hy.glint e).slide (φ := Rotate.Map.ident) ⟨0, 0, Rotate.Iso.az_zero.symm⟩
    (hy.witness_lit ha') (hy.witness_lit ha) (by rw [ha.2, ha'.2]; simp)
  unfold brace tint emblem sprout pop
  rw [t.shine, t.canvas, ha.2, ha'.2, b, Rotate.Map.mat_ident]

variable (w : y.Launches P e I)
include w

theorem duplicate_flag (θ σ) {x a a'} (hx : x ∈ y.patch e.hue)
    (ha : y.Witness e.hue x a) (ha' : y.Witness e.hue x a') :
    y.flag P e I θ σ a = y.flag P e I θ σ a' := by
  have s := hy.witness_seam ha ha' σ
  let ψ := θ (clock e.hue .mask) + y.psi e.hue σ a'.1
  let n := Post.note y.b e.hue e.pool ψ
  have m : IntK (θ (clock e.hue .mask) + y.psi e.hue σ a.1 - ψ) := by
    unfold ψ
    rw [add_sub_add_left_eq_sub]
    exact s.mask
  obtain ⟨u, v⟩ := P.period y.b e.hue e.pool ψ m
  rw [add_sub_cancel] at u v
  simp only [flag, u, v]
  by_cases d : P.badge y.b e.hue e.pool ψ = 0
  · unfold ψ at *
    simp [d]
  obtain ⟨i, p, _⟩ := Post.badge_on d
  have g : KC.phase (y.gust e σ a n) = KC.phase (y.gust e σ a' n) :=
    Roll.Seam.phase_eq (s.vertex _ _ _ _ .one i)
  rw [g, w.dye.duplicate σ _ p.le _ hx a ha a' ha']

theorem seamless_pixel (θ σ) :
    y.Seamless e.hue (y.pixel P e I θ σ) where
  support _ n := (hy.patch_tint w.enjoys (fun z => n (by simp [pixel, brace, z]))).2
  duplicate p t u := by
    rw [pixel, pixel, hy.duplicate_brace e t u, hy.duplicate_flag w θ σ p t u]

theorem seed_lit (θ σ) {a} (ha : y.b.Lit e.hue a) :
    y.seed P e I (θ, σ, (y.b.chart e.hue).pos a) = y.pixel P e I θ σ a :=
  (hy.seamless_pixel w θ σ).lit hy ha

theorem seed_witness (θ σ) {x a} (ha : y.Witness e.hue x a) :
    y.seed P e I (θ, σ, x) = y.pixel P e I θ σ a :=
  ha.2 ▸ hy.seed_lit w θ σ (hy.witness_lit ha)

theorem seed_support {θ σ x} (n : y.seed P e I (θ, σ, x) ≠ 0) :
    x ∈ y.patch e.hue :=
  (hy.seamless_pixel w θ σ).active hy n

theorem seed_sprout {θ σ x} (n : y.seed P e I (θ, σ, x) ≠ 0)
    {a} (ha : y.Witness e.hue x a) : y.sprout e.hue a.1 ≠ 0 :=
  fun z => n (by rw [hy.seed_witness w θ σ ha]; simp [pixel, brace, tint, z])

theorem seed_symm (θ σ x) : (y.seed P e I (θ, σ, x)).IsSymm := by
  by_cases n : y.seed P e I (θ, σ, x) = 0
  · rw [n]
    exact Matrix.isSymm_zero
  obtain ⟨a, ha⟩ := (hy.seed_support w n).2.2
  rw [hy.seed_witness w θ σ ha]
  exact ((hy.glint e).symm a).smul _ |>.smul _

omit w in
theorem lifts_brace (e : Leaf m) : Lifts (y.brace e) := by
  unfold brace tint sprout pop emblem
  have u := hy.copy.wing e.hue
  zread [hy.skin.lifts, u.shine, u.canvas, u.chart.pos, (hy.glint e).lifts]

theorem lifts_pixel :
    Lifts (fun z : Mode m K × (ρ → K) × Coord K => y.pixel P e I z.1 z.2.1 z.2.2) := by
  have p : Lifts (fun z : K × Roll.Packet K => y.b.pen e.hue e.pool e.val 1 z.1 z.2) := by
    refine ⟨fun z => hy.year.punch.pen e.hue e.pool e.val 1 z.1 z.2, ?_⟩
    intro _ _ _ h
    exact hy.copy.pen _ _ _ .one h.fst trivial h.snd
  unfold pixel flag gust
  have t : Lifts (fun z : Mode m K × (ρ → K) × Coord K => z) := .id
  have a := t.snd.snd
  have m := (t.fst.apply (clock e.hue .mask)).add ((hy.lifts_psi e.hue).comp
    (t.snd.fst.pair a.fst) (Set.mapsTo_univ _ _))
  have b := (Post.lifts_badge hy.register P e.hue e.pool).comp m (Set.mapsTo_univ _ _)
  have n := (Post.lifts_note y.b e.hue e.pool).comp m (Set.mapsTo_univ _ _)
  have v := (hy.copy.plot e.hue).lifts.comp n (Set.mapsTo_univ _ _)
  have i := w.dye.lifts.comp (t.snd.fst.pair (a.fst.pair v)) (Set.mapsTo_univ _ _)
  have g := p.comp (n.pair ((hy.lifts_packet e.hue).comp t.snd (Set.mapsTo_univ _ _)))
    (Set.mapsTo_univ _ _)
  have l := e.model_tone.lifts.comp n (Set.mapsTo_univ _ _)
  exact (((b.ofK.mul i).mul g.phase).mul (LiftsOn.sum
    (fun j _ => (l.apply j).mul (t.fst.apply j))).wave).smul
      ((hy.lifts_brace e).comp a (Set.mapsTo_univ _ _))

theorem lifts_seed : Lifts (y.seed P e I) := by
  have u := (hy.copy.wing e.hue).chart
  have t : Lifts (fun z : Mode m K × (ρ → K) × K4 => z) := .id
  have p := LiftsOn.sum (s := Finset.univ) fun j _ =>
    ((u.share j).lifts.comp t.snd.snd (Set.mapsTo_univ _ _)).ofK.smul
      ((hy.lifts_pixel w).comp (t.fst.pair (t.snd.fst.pair
        ((u.back j).lifts.comp t.snd.snd (Set.mapsTo_univ _ _)))) (Set.mapsTo_univ _ _))
  have k : Lifts (fun z : Mode m K × (ρ → K) × K4 => flare 5 ((y.b.chart e.hue).pad z.2.2)) := by
    unfold flare Roll.chart
    zread [u.pad]
  exact k.smul p

/-! ## Phase calculation -/

end Proper

variable {P : Post m K} {e : Leaf m} {I : Ink ρ}

/-- Paid slot of this marker. -/
structure Pick (y : Yard m ρ) (e : Leaf m) (n : K) : Prop where
  int : IntK n
  plot : |y.b.plot e.hue n| ≤ 2

theorem tone_score (e : Leaf m) (n : K) : score (e.tone n) e.hue = (e.hard n, 0) := by
  rw [← Row.read_write (score (e.tone n) e.hue)]
  conv_rhs => rw [← Row.read_write (e.hard n, 0)]
  exact congrArg Row.read (funext fun i => (row_entry _ _ i).symm.trans (embed_clock ..))

theorem tone_mask (e : Leaf m) (n : K) : e.tone n (clock e.hue .mask) = 0 := by
  rw [row_entry (e.tone n), tone_score]; rfl

theorem tone_other (e : Leaf m) (n : K) {h} (t : h ≠ e.hue) : score (e.tone n) h = 0 := by
  rw [← Row.read_write (score (e.tone n) h)]
  conv_rhs => rw [← Row.read_write 0]
  apply congrArg
  funext i
  rw [← row_entry, Leaf.tone, embed_ne _ t]
  cases i <;> rfl

theorem tone_ne (e : Leaf m) (n : K) : e.tone n ≠ 0 := by
  have p : (e.hard n).play :=
    Hard.play_of_sec (Hard.strum_spec e.pool e.val one_ne_zero n).2.2.1
  have c : (score (e.tone n)).hard e.hue = e.hard n := congrArg Prod.fst (tone_score ..)
  intro z
  rw [← c, z, show (score (m := m) (R := K) 0).hard e.hue = 0 from rfl, Hard.play_zero] at p
  contradiction

namespace Pick
variable (hy : y.Proper) (w : y.Launches P e I) {n} (t : y.Pick e n)
include t

theorem paid : y.b.plot e.hue n ≲ₖ 1 := by kgrow [t.plot]

include hy w

theorem plays : y.b.Plays e.hue (e.hard n) :=
  Roll.Plays.strum hy.register w.valid t.int t.paid

theorem tone : CartInt (e.tone n) := by
  have d := (t.plays hy w).1
  refine cartInt_pi.mpr fun i => cartInt_k.mpr ?_
  obtain ⟨⟨h, i⟩ | j, rfl⟩ := (dial m).surjective i
  · by_cases u : h = e.hue
    · rw [show dial m _ = clock h i from rfl, u, row_entry (e.tone n), tone_score]
      cases i
      · exact IntK.zero
      · exact d.int_knot _ _
      · exact d.int_tick _ _
    rw [Leaf.tone, show dial m _ = clock h i from rfl, embed_ne _ u]
    exact IntK.zero
  rw [Leaf.tone, embed_extra]
  exact IntK.zero

/-- Smallness improved to working yard limits. -/
theorem local_knot (p i) : Roll.Small ((e.hard n).knot p i) y.limit := by
  by_cases hp : p = e.pool
  · rw [hp, Leaf.hard, Hard.knot_strike, Roll.small_pos_iff hy.limit_pos]
    have k (i) : (if e.val = i then 1 else 0) ≺ₖ y.limit := by
      split
      · exact hy.growing
      · exact kstrict_zero_iff.mpr hy.limit_pos.ne'
    exact (k _).sub (k _)
  rw [Leaf.hard, Hard.knot_strike' _ _ _ hp]
  exact Roll.Small.zero hy.limit_pos.le

theorem local_tick (p i) :
    Roll.Small ((e.hard n).tick p i) (y.b.tau * y.b.mesh e.hue * y.limit) := by
  have u := hy.register.tau_pos
  have v := hy.register.mesh_pos e.hue
  rw [Roll.small_pos_iff (mul_pos (mul_pos u v) hy.limit_pos)]
  change n * (e.hard n).knot p i ≺ₖ _
  have s := t.paid
  unfold Roll.plot at s
  kgrow [u, v, s, (Roll.small_pos_iff hy.limit_pos).mp (t.local_knot hy w p i)]

end Pick

namespace Proper
variable (hy : y.Proper) (w : y.Launches P e I)
include hy w

/-- What is left in a vertex phase on wiping off the gear.
We physically slide to use the payment identity in the presence of wind. -/
theorem wiped {a} (ha : y.b.Lit e.hue a) (σ n) :
    KC.phase (y.gust e σ a n) =
      waveZ (e.tone n) (y.gear e.hue σ a) *
        KC.phase (y.cash e.hue (e.hard n).knot (e.hard n) a) := by
  let c := y.b.surf e.hue (y.wind σ).1 (y.wind σ).2 a
  have s := (hy.coast e.hue).surf ha (y.wind σ).1 (y.wind σ).2
  have q : y.packet e.hue σ a = y.b.packet e.hue c := by
    unfold c packet Roll.packet
    rw [s.center, s.w]; rfl
  rw [waveZ, pairZ_mode, dot_gear]
  unfold Score.hard Score.mask
  rw [tone_score]
  rw [zero_mul, zero_add, KC.wave, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne'),
    ← KC.phase_add, gust, q]
  have v : y.b.song e.hue (e.hard n) c = _ :=
    (y.b.song_strum e.hue e.pool e.val c w.valid 1 n).trans (one_mul _)
  have r : (e.hard n).Unison := Hard.unison_strum w.valid 1 n
  change KC.phase (y.b.vertex e.hue e.pool e.val 1 n c) = _
  rw [← v, hy.well.ink.balanced.song_pay e.hue r]
  rw [Roll.music_line]
  have wx : (y.b.packet e.hue c).2.2 = y.W e.hue a := s.w
  rw [wx]
  rfl

omit hy w in
theorem int_sum {ι : Type} (s : Finset ι) {f : ι → K} (n : ∀ i, IntK (f i)) :
    IntK (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h t => rw [Finset.sum_insert h]; exact (n i).add t

/-- Integer shifts in the marker clocks do nothing. -/
theorem flag_shift {θ η} (diff : ∀ i, IntK (θ (clock e.hue i) - η (clock e.hue i)))
    (σ a) : y.flag P e I θ σ a = y.flag P e I η σ a := by
  let ψ := η (clock e.hue .mask) + y.psi e.hue σ a.1
  let n := Post.note y.b e.hue e.pool ψ
  obtain ⟨u, v⟩ := P.period y.b e.hue e.pool ψ (diff .mask)
  unfold ψ at u v
  rw [add_right_comm, add_sub_cancel] at u v
  simp only [flag, u, v]
  by_cases g : P.badge y.b e.hue e.pool ψ = 0
  · unfold ψ at g; simp [g]
  refine congrArg₂ (· * ·) rfl ?_
  change KC.wave (e.tone n ⬝ᵥ θ) = KC.wave (e.tone n ⬝ᵥ η)
  obtain ⟨dn, b, _⟩ := Post.badge_on g
  have t : y.Pick e n := ⟨dn, b.le⟩
  rw [KC.wave_eq_wave_iff, ← dotProduct_sub, dotProduct_comm, Leaf.tone, dot_embed]
  refine int_sum _ fun i => (diff i).mul ?_
  rw [← embed_clock e.hue (Row.write (e.hard n, 0)) i]
  exact cartInt_k.mp (cartInt_pi.mp (t.tone hy w) _)

theorem seed_periodic : Clock.Periodic (y.seed P e I) := by
  intro z θ k ik
  have u (σ a) : y.flag P e I (θ + k) σ a = y.flag P e I θ σ a := by
    apply hy.flag_shift w
    intro i
    rw [Pi.add_apply, add_sub_cancel_left]
    exact cartInt_k.mp (cartInt_pi.mp ik _)
  simp only [seed, pixel, u]

theorem wiping (θ σ) {a} (ha : y.b.Lit e.hue a) :
    let ψ := θ (clock e.hue .mask)
    let n := Post.note y.b e.hue e.pool ψ
    y.flag P e I (θ - y.gear e.hue σ a) σ a =
      ((P.badge y.b e.hue e.pool ψ : KC) * I σ a.1 (y.b.plot e.hue n)) *
      KC.phase (y.cash e.hue (e.hard n).knot (e.hard n) a) * waveZ (e.tone n) θ := by
  dsimp only [flag]
  have u : y.gear e.hue σ a (clock e.hue .mask) = y.psi e.hue σ a.1 :=
    embed_clock .. |>.trans (by rfl)
  rw [Pi.sub_apply, u, sub_add_cancel, hy.wiped w ha,
    mul_comm (waveZ ..), ← pairZ_mode, ← waveZ,
    mul_assoc, mul_assoc (KC.phase _), ← waveZ_add_right, add_sub_cancel, ← mul_assoc]

variable [ArcTheory] [ElemTheory] {z a}

omit w in
theorem arc_brace (g : y.Flight e.hue z a) : Arc (fun t => y.brace e (a t)) := by
  have b := (hy.glint e).hol (fun t ht => hy.witness_lit (g.witness t ht)) g.pol.hol g.ijac.hol
  have c : Arc (fun t => y.emblem e (a t)) := b.arc Arc.id (fun _ ht => ht)
  have s : Arc (fun t => y.sprout e.hue (a t).1) := by
    refine Arc.smoothTransition (((Arc.const _).mul g.shine).sub (.const _)) ?_
    obtain ⟨_, u, _⟩ := (hy.coast e.hue).equipped
    have v (t) : Price 0 ((y.b.wing e.hue).shine (a t).1) := by
      obtain ⟨l, r⟩ := u.shine (a t).1
      kgrow [l, r]
    intro t _
    zprice [v t, v 0]
  have f := (s.mul (hy.arc_cut g.pose e.hue (g.patch 0 zero_mem_delta))).ofK
  have r : Arc (fun t => (y.tint e.hue (a t) : KC)) :=
    f.congr fun t ht => by
      dsimp only
      rw [tint, hy.pop_attached (g.witness t ht).1, (g.witness t ht).2, mul_one]
  intro i j
  exact r.mul (c i j)

theorem arc_flag (g : y.Flight e.hue z a) {q} (o : y.Outfit z q) (θ) :
    Arc (fun t => y.flag P e I (θ - q t) (z t).1 (a t)) := by
  let ψ := θ (clock e.hue .mask)
  let d := P.badge y.b e.hue e.pool ψ
  let n := Post.note y.b e.hue e.pool ψ
  let r := e.hard n
  let c t := KC.phase (y.cash e.hue r.knot r (a t))
  let i t := I (z t).1 (a t).1 (y.b.plot e.hue n)
  have u : Arc (fun t => (d : KC) * i t * c t) := by
    by_cases p : d = 0
    · simp [p]
      exact .const _
    obtain ⟨j, b, _⟩ := Post.badge_on p
    have t : y.Pick e n := ⟨j, b.le⟩
    exact ((Arc.const _).mul (w.dye.arc g _ t.plot)).mul (hy.cash_arc g (t.plays hy w).1 _)
  refine (u.mul (Arc.const (waveZ (e.tone n) θ))).congr fun t ht => ?_
  have b := g.witness t ht
  refine (hy.wiping w θ _ (hy.witness_lit b)).symm.trans (hy.flag_shift w ?_ _ _)
  obtain ⟨_, b', eq⟩ := o.match_shift t ht e.hue (g.patch t ht)
  intro j
  rw [Pi.sub_apply, Pi.sub_apply, eq, gear, embed_clock, sub_sub_sub_cancel_left]
  exact hy.shift_jump b' b _ j

theorem seed_weather (hz : z ∈ y.poses) {q} (o : y.Outfit z q) (θ) :
    Arc (fun t => y.seed P e I (θ - q t, z t)) := by
  by_cases r : ∃ t ∈ delta, (z t).2 ∈ y.patch e.hue
  swap
  · refine (Arc.const 0).congr fun t ht => Eq.symm (by_contra fun s => ?_)
    exact r ⟨t, ht, hy.seed_support w (θ := θ - q t) (σ := (z t).1) s⟩
  obtain ⟨t, ht, p⟩ := r
  obtain ⟨a, g⟩ := hy.day.kin hz ht p
  have c : Arc (fun t => y.pixel P e I (θ - q t) (z t).1 (a t)) := by
    intro i j
    exact (hy.arc_flag w g.toFlight o θ).mul ((hy.arc_brace g.toFlight) i j)
  exact c.congr (fun t ht => (hy.seed_witness w _ _ (g.witness t ht)).symm)

theorem pick_pay {n} (t : y.Pick e n) :
    Price (-(y.skin.f * e.hue.band.pulse)) (e.tone n) := by
  intro i
  obtain ⟨⟨h, i⟩ | j, rfl⟩ := (dial m).surjective i
  · change Price _ (e.tone n (clock h i))
    by_cases u : h = e.hue
    · rw [u, row_entry (e.tone n), tone_score]
      have v := (t.plays hy w).1
      cases i with
      | mask => exact Price.zero
      | knot p i => exact (v.knot_price hy.register p i).mono (by eprice [hy.register.pos, e.hue.band.gap_pos])
      | tick p i => exact (v.tick_price hy.register p i).mono (by eprice [hy.register.pos, e.hue.band.gap_pos])
    rw [Leaf.tone, embed_ne _ u]
    exact Price.zero
  rw [Leaf.tone, embed_extra]
  exact Price.zero

open scoped BandPrice

/-- Vertical width: at fixed position, allow the auxiliary parameter
to vary narrowly and clocks to vary at pulse width. -/
theorem vertical {σ : K → (ρ → K)} {θ : K → Mode m K}
    (v : Arc σ) (va : ∀ t ∈ delta, σ t ∈ disc y.skin.cost (σ 0))
    (u : Arc θ) (ua : ∀ t ∈ delta, High (y.skin.f * e.hue.band.pulse) (θ t - θ 0)) (x) :
    Arc (fun t => y.seed P e I (θ t, σ t, x)) := by
  by_cases hx : x ∈ y.patch e.hue
  swap
  · exact (Arc.const 0).congr (fun _ _ => Eq.symm (by_contra fun s => hx (hy.seed_support w s)))
  obtain ⟨a, ha⟩ := hx.2.2
  have l := hy.witness_lit ha
  suffices k : Arc (fun t => y.flag P e I (θ t) (σ t) a) by
    intro i j
    exact (k.mul (Arc.const (y.brace e a i j))).congr (fun _ _ => by dsimp only; rw [hy.seed_witness w _ _ ha]; rfl)
  let η t := θ t + y.gear e.hue (σ t) a
  have r : Arc η := by
    unfold η
    simp only [gear_calm]
    exact u.add ((Arc.const _).add (((hy.wind.hol _).arc v (fun _ ht => va _ ht)).linear _))
  have ra (t) (ht : t ∈ delta) : High (y.skin.f * e.hue.band.pulse) (η t - η 0) := by
    unfold η
    rw [add_sub_add_comm]
    exact (ua t ht).add ((hy.tiny_sky l (va t ht)).high (by eprice [hy.register.pos]))
  let j := clock e.hue .mask
  let d t := P.badge y.b e.hue e.pool (η t j)
  let n t := Post.note y.b e.hue e.pool (η t j)
  let c b := KC.phase (y.cash e.hue (e.hard b).knot (e.hard b) a)
  have clean (t) : y.flag P e I (θ t) (σ t) a =
      ((d t : KC) * I (σ t) a.1 (y.b.plot e.hue (n t))) * c (n t) * waveZ (e.tone (n t)) (η t) := by
    rw [show θ t = η t - y.gear e.hue (σ t) a by simp [η]]
    exact hy.wiping w (η t) _ l
  simp only [clean]
  by_cases p : ∀ t ∈ delta, d t = 0
  · exact (Arc.const 0).congr (fun t ht => by simp [p t ht])
  push Not at p
  obtain ⟨s, hs, p⟩ := p
  have stable (t) (ht : t ∈ delta) : n t = n s :=
    Post.badge_stable hy.register w.length p
      (by simpa using ((ra t ht).sub (ra s hs)).apply j)
  obtain ⟨i, v', _⟩ := Post.badge_on p
  have sp := hy.pick_pay w (n := n s) ⟨i, v'.le⟩
  have wave : Arc (fun t => waveZ (e.tone (n s)) (η t)) := by
    simp only [waveZ, pairZ_mode, dotProduct]
    refine Arc.wave (.sum fun i _ => (Arc.const _).mul (r.apply i)) fun t ht => ?_
    rw [← Finset.sum_sub_distrib]
    refine Price.sum fun i _ => ?_
    rw [← mul_sub]
    exact ((sp.apply i).mul ((ra t ht).apply i).price).mono (by rw [neg_add_cancel])
  have b : Arc d := Post.arc_badge hy.register w.length _ (r.apply j) (fun t ht => (ra t ht).apply j)
  have f := (w.dye.hol _ _ v'.le _ hx _ ha).arc v (fun _ ht => va _ ht)
  exact (((b.ofK.mul f).mul (.const (c (n s)))).mul wave).congr
    (fun t ht => by dsimp only; rw [stable t ht])

end Proper

abbrev blade (y : Yard m ρ) (P : Post m K) (e : Leaf m) (I : Ink ρ) (i j : Fin 4) :
    Surface m ρ := fun z => y.seed P e I z i j

variable [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory]

namespace Proper

variable (hy : y.Proper) (w : y.Launches P e I) (i j : Fin 4)
include hy w

theorem lifts_blade (σ x) : Lifts (fun θ => y.blade P e I i j (θ, σ, x)) :=
  ((hy.lifts_seed w).entry i j).comp (LiftsOn.id.pair (.const _)) (Set.mapsTo_univ _ _)

theorem periodic_blade : Clock.Periodic (y.blade P e I i j) :=
  fun z θ v iv => congrArg (· i j) (hy.seed_periodic w z θ v iv)

theorem pay_blade {k} (ik : CartInt k) {σ x}
    (n : Clock.mode (y.blade P e I i j) k (σ, x) ≠ 0) :
    Price (-(y.skin.f * e.hue.band.pulse)) k := by
  refine (hol_iff_fourierCoeffZ (hy.lifts_blade w i j σ x)
    (hy.periodic_blade w i j (σ, x))).mp ?_ _ ik n
  intro _ θ u ua
  exact hy.vertical w (.const σ) (fun _ _ => mem_disc_self) u
    (fun _ ht => by rw [← mem_disc, disc_eq (ua zero_mem_delta)]; exact ua ht) x i j

theorem slice_formula {k} (ik : CartInt k) (θ σ) {x a} (ha : y.Witness e.hue x a) :
    slice e.hue (y.blade P e I i j) k (θ, σ, x) =
      if k = e.tone (Post.note y.b e.hue e.pool (θ (clock e.hue .mask) + y.psi e.hue σ a.1))
      then y.pixel P e I θ σ a i j else 0 := by
  let ψ := θ (clock e.hue .mask) + y.psi e.hue σ a.1
  let d := P.badge y.b e.hue e.pool ψ
  let n := Post.note y.b e.hue e.pool ψ
  let b := y.pixel P e I θ σ a i j
  have remove (η) : waveZ (e.tone n) (trim e.hue η) = waveZ (e.tone n) η := by
    rw [waveZ, pairZ_trim, trim_sub, tone_mask]
    simp [spot, waveZ]
  have value (η) :
      y.blade P e I i j (θ + trim e.hue η, σ, x) = waveZ (e.tone n) η • b := by
    rw [blade, hy.seed_witness w _ _ ha]
    have h : y.flag P e I (θ + trim e.hue η) σ a = waveZ (e.tone n) η * y.flag P e I θ σ a := by
      dsimp only [flag]
      rw [Pi.add_apply, trim_mask, add_zero, ← pairZ_mode, ← waveZ, waveZ_add_right, remove,
        ← mul_assoc, mul_comm]
      rw [← pairZ_mode, ← waveZ]
    rw [pixel, h, mul_smul]
    rfl
  dsimp only [slice]
  simp only [value]
  change _ = if k = e.tone n then b else 0
  by_cases dd : d = 0
  · have bb : b = 0 := by unfold d ψ at dd; simp [b, pixel, flag, dd]
    simp [bb, fourierCoeffZ_zero]
  obtain ⟨i, p, _⟩ := Post.badge_on dd
  have t : y.Pick e n := ⟨i, p.le⟩
  rw [fourierCoeffZ_waveZ_smul b (t.tone hy w) ik]
  split_ifs <;> rfl

theorem blade_slice {k} (ik : CartInt k) {θ σ x}
    (s : slice e.hue (y.blade P e I i j) k (θ, σ, x) ≠ 0) {a}
    (ha : y.Witness e.hue x a) :
    (∃ n, y.Pick e n ∧ k = e.tone n) ∧ y.Orbit e.hue ((score k).hard e.hue) θ σ a := by
  let ψ := θ (clock e.hue .mask) + y.psi e.hue σ a.1
  let d := P.badge y.b e.hue e.pool ψ
  let n := Post.note y.b e.hue e.pool ψ
  rw [hy.slice_formula w i j ik _ _ ha] at s
  have dd : d ≠ 0 := by
    intro u
    unfold d ψ at u
    apply s
    simp [pixel, flag, u]
  obtain ⟨i, p, _⟩ := Post.badge_on dd
  have t : y.Pick e n := ⟨i, p.le⟩
  have kEq : k = e.tone n := by_contra fun q => s (ite_eq_right q)
  refine ⟨⟨_, t, kEq⟩, ?_⟩
  rw [kEq, Score.hard, tone_score, Orbit, w.fixed]
  exact Roll.Satellite.strum hy.register w.valid i t.paid
    ((Post.badge_active dd).address hy.register w.length)

omit hy w in
theorem flavor_other {k n} (tone : trim e.hue k = e.tone n) {h} (t : h ≠ e.hue) :
    score k h = 0 := by
  have s : score (trim e.hue k) h = 0 := tone.symm ▸ tone_other _ _ t
  rw [← s, ← Row.read_write (score k h), ← Row.read_write (score (trim e.hue k) h)]
  apply congrArg
  funext b
  rw [← row_entry, ← row_entry, trim, Function.update_of_ne]
  exact fun eq => t (congrArg Prod.fst (Sum.inl.inj ((dial m).injective eq)))

theorem flavor {k} (ik : CartInt k) {σ x}
    (d : Clock.mode (y.blade P e I i j) k (σ, x) ≠ 0) :
    y.Has x k ∧ (∃ n, y.Pick e n ∧ trim e.hue k = e.tone n) := by
  obtain ⟨θ, g⟩ : ∃ θ, y.seed P e I (θ, σ, x) ≠ 0 := by
    by_contra! v
    apply d
    simp [Clock.mode, blade, v, fourierCoeffZ_zero]
  have hx := hy.seed_support w g
  obtain ⟨_, ha⟩ := hx.2.2
  obtain ⟨_, s⟩ := mode_ne_slice e.hue (hy.lifts_blade w ..) (hy.periodic_blade w _ _ _) ik d
  obtain ⟨n, p, eq⟩ := (hy.blade_slice w i j (cartInt_trim _ ik) s ha).1
  have hard : (score k).hard e.hue = e.hard n := by
    rw [← hard_trim, eq, Score.hard, tone_score]
  have zero {h} (t : h ≠ e.hue) : (score k).hard h = 0 := by rw [Score.hard, flavor_other eq t]; rfl
  refine ⟨?_, n, p, eq⟩
  constructor
  · intro l
    have v := congrFun eq (dial m (.inr l))
    rwa [trim, Function.update_of_ne (by simp [clock]), Leaf.tone, embed_extra] at v
  · intro h r l
    by_cases t : h = e.hue
    · rw [t, hard]; exact p.local_knot hy w _ _
    rw [zero t]
    exact Roll.Small.zero hy.limit_pos.le
  · intro h r l
    by_cases t : h = e.hue
    · rw [t, hard]; exact p.local_tick hy w _ _
    rw [zero t]
    exact Roll.Small.zero (mul_pos (mul_pos hy.register.tau_pos (hy.register.mesh_pos h)) hy.limit_pos).le
  · intro h
    by_cases t : h = e.hue
    · rw [t]
      refine ((hy.pay_blade w _ _ ik d).apply (clock _ .mask)).mono
        (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hy.register.pos.le))
      norm_num [Band.pulse, Band.grid, ← add_one_mul]
      exact mul_le_mul_of_nonneg_right hy.mask.1 (Band.gap_pos _).le
    rw [Score.mask, flavor_other eq t]
    exact Price.zero
  · intro h a
    obtain rfl := by_contra fun t => a (flavor_other eq t)
    exact hx
  · intro h a
    obtain rfl := by_contra fun t => a (zero t)
    exact fun a ha _ hr => shine (hy.seed_sprout w g ha) (hr.trans_le hy.gleam)

theorem blade_grows : y.Grows (y.blade P e I i j) where
  lifts := (hy.lifts_seed w).entry i j
  periodic := hy.periodic_blade w i j
  has _ ik _ _ d := (hy.flavor w _ _ ik d).1
  sat h _ ik _ _ _ s _ ha := by
    by_cases t : h = e.hue
    · subst h
      exact (hy.blade_slice w _ _ ik s ha).2
    obtain ⟨_, il, rfl, d⟩ := slice_ne_mode h (hy.lifts_blade w ..)
      (hy.periodic_blade w _ _ _) ik s
    obtain ⟨_, _, eq⟩ := (hy.flavor w _ _ il d).2
    rw [hard_trim, Score.hard, flavor_other eq t]
    exact Roll.Satellite.zero hy.register
  weather _ hz _ o θ := hy.seed_weather w hz o θ i j

open scoped BandPrice

theorem seed_uniform : UniformZ y.skin.cost (y.seed P e I) where
  lifts := hy.lifts_seed w
  hol p z v va := by
    have b (t) (ht : t ∈ delta) : High y.skin.cost (z t - z 0) := by
      rw [← mem_disc, disc_eq (va zero_mem_delta)]
      exact va ht
    apply arc_diag (fun t u => y.seed P e I ((z t).1, (z t).2.1, (z u).2.2))
    · intro t _ i j
      exact (hy.x_width (hy.blade_grows w i j) _ _ _
        (fun x n => hy.seed_support w (fun e => n (by rw [blade, e]; rfl)))).arc v.snd.snd
          (fun _ ht => (b _ ht).snd.snd)
    intro u _
    exact hy.vertical w v.snd.fst (fun t ht => (b t ht).snd.fst)
      v.fst (fun t ht => (b t ht).fst.mono (by eprice [hy.register.pos])) _

theorem seed_flavor {k} (ik : CartInt k) {σ x}
    (d : Clock.mode (y.seed P e I) k (σ, x) ≠ 0) :
    y.Has x k ∧ (∃ n, y.Pick e n ∧ trim e.hue k = e.tone n) := by
  by_contra g
  apply d
  ext i j : 1
  rw [Clock.mode_entry]
  exact by_contra fun n => g (hy.flavor w i j ik n)

theorem seed_zero (σ x) : Clock.mode (y.seed P e I) 0 (σ, x) = 0 := by
  by_contra d
  obtain ⟨n, _, eq⟩ := (hy.seed_flavor w CartInt.zero d).2
  exact tone_ne e n (by rw [← eq, trim_sub]; simp [spot])

theorem harvest (q : y.Quiet (y.seed P e I)) : y.Planted P e I where
  uniform := hy.seed_uniform w
  symm _ := hy.seed_symm w _ _ _
  periodic := hy.seed_periodic w
  support _ _ _ := hy.seed_support w
  lit _ _ _ := hy.seed_lit w _ _
  modes _ ik _ _ d := by
    obtain ⟨n, p, eq⟩ := (hy.seed_flavor w ik d).2
    exact ⟨n, p.int, eq⟩
  grows := hy.blade_grows w
  quiet := q

end Proper

/-! ## Quiet -/

abbrev Plays (e : Leaf m) (k : Mode m K) :=
  ∃ n, trim e.hue k = e.tone n

structure Solo (e : Leaf m) (k : Mode m K) : Prop where
  anchor : (score k).anchor = e.hue
  pattern : (score k).pattern = .single
  sec : (score k).sec
  ident : ((score k).hard e.hue).pool = e.pool ∧ ((score k).hard e.hue).vertex = e.val
  pure : Kit.pure (score k) (whistle k)

variable {k : Mode m K}

theorem Plays.solo (p : Plays e k) : Solo e k := by
  obtain ⟨n, eq⟩ := p
  have hard : (score k).hard e.hue = e.hard n := by
    rw [← hard_trim, eq, Score.hard, tone_score]
  have f := Hard.strum_spec e.pool e.val one_ne_zero n
  change _ = Hard.strum e.pool e.val 1 n at hard
  rw [← hard] at f
  obtain ⟨pool, _, sec, vertex, _⟩ := f
  have pegs : (score k).pegs = {e.hue} := by
    ext h
    rw [Score.mem_pegs, Finset.mem_singleton]
    by_cases t : h = e.hue
    · simp [t, Hard.play_of_sec sec]
    rw [Score.hard, Proper.flavor_other eq t]
    exact iff_of_false (by exact fun v => Bool.false_ne_true (Hard.play_zero.symm.trans v)) t
  have a := Score.anchor_of_singleton pegs
  have pat := Score.single_iff.mpr (by rwa [a])
  have s := Score.sec_iff.mpr ⟨pat, by rwa [a]⟩
  have d : (score k).driver = none := Score.driver_none_iff.mpr (by
    rw [a]
    exact fun h m => by_contra fun t => Score.mem_masks.mp m
      (by rw [Score.mask, Proper.flavor_other eq t]; rfl))
  have v := congrFun eq (dial m (.inr none))
  rw [trim, Function.update_of_ne (by simp [clock]), Leaf.tone, embed_extra] at v
  exact ⟨a, pat, s, ⟨pool, vertex⟩, by simp [Kit.pure, s, d, whistle, v]⟩

theorem Solo.emblem_eq (s : Solo e k) (y : Yard m ρ) (a) :
    y.emblem e a = (y.kit.cell (score k) a).emit (Pi.single e.pol 1) := by
  have b : y.b.beta (score k) = y.b.alpha := by rw [Roll.beta, s.pattern]
  rw [emblem, ← Kit.badge_eq _ _ b, Kit.vel, s.anchor, s.ident.1, s.ident.2]

/-- Scalar slice, after removing the oscillator carrier.
Only depends on launch, not ruling position. -/
def signal (y : Yard m ρ) (P : Post m K) (e : Leaf m) (I : Ink ρ)
    (k : Mode m K) (σ : ρ → K) (l : Launch K) (θ : Mode m K) : KC :=
  let ψ := θ (clock e.hue .mask) + y.psi e.hue σ l
  let n := Post.note y.b e.hue e.pool ψ
  if trim e.hue k = e.tone n then
    (P.badge y.b e.hue e.pool ψ : KC) * I σ l (y.b.plot e.hue n) *
      KC.phase (penLinear y.b e.hue ((y.b.spindle e.hue).center l) e.pool e.val 1 n
        (y.displacement e.hue σ l, 0)) *
      KC.wave (e.tone n ⬝ᵥ θ)
  else 0

namespace Proper
variable (hy : y.Proper) (w : y.Launches P e I)
include hy w

theorem carrier (ik : CartInt k) {x a} (ha : y.Witness e.hue x a) (σ θ i j) :
    slice e.hue (y.blade P e I i j) (trim e.hue k) (θ, σ, x) =
      (y.b.sing (score k) true e.hue a * y.brace e a i j) *
        y.signal P e I k σ a.1 θ := by
  rw [hy.slice_formula w i j (cartInt_trim _ ik) _ _ ha]
  dsimp only [signal]
  split_ifs with eq
  swap
  · rw [mul_zero]
  let n := Post.note y.b e.hue e.pool (θ (clock e.hue .mask) + y.psi e.hue σ a.1)
  let L := penLinear y.b e.hue ((y.b.spindle e.hue).center a.1) e.pool e.val 1 n
  have hard : (score k).hard e.hue = Hard.strum e.pool e.val 1 n := by
    rw [← hard_trim, eq, Score.hard, tone_score]; rfl
  have sum : y.gust e σ a n = y.b.song e.hue ((score k).hard e.hue) a +
      L (y.displacement e.hue σ a.1, 0) := by
    rw [hard, Roll.song_strum _ _ _ _ _ w.valid, one_mul]
    change L (_, _) = L (a.1, y.W e.hue a) + _
    rw [← map_add, Prod.mk_add_mk, add_zero]
    rfl
  dsimp only [pixel, Matrix.smul_apply, smul_eq_mul, flag]
  unfold L n at sum
  rw [sum, KC.phase_add, Roll.sing, ite_eq_left rfl]
  ring

theorem mode_brace (ik : CartInt k) {x a} (ha : y.Witness e.hue x a) (σ) :
    Clock.mode (y.seed P e I) k (σ, x) =
      (y.b.sing (score k) true e.hue a * fourierCoeffZ (y.signal P e I k σ a.1) k) • y.brace e a := by
  ext i j : 1
  have v := mode_slice e.hue (hy.lifts_blade w i j σ x)
    (hy.periodic_blade w i j _) ik (cartInt_trim e.hue ik)
  rw [ite_eq_left rfl] at v
  rw [Clock.mode_entry]
  refine v.symm.trans ?_
  simp only [Clock.mode, hy.carrier w ik ha, Matrix.smul_apply, smul_eq_mul]
  refine (fourierCoeffZ_smul _ (y.signal P e I k σ a.1) k).trans ?_
  rw [smul_eq_mul, mul_right_comm]

theorem sings (ik : CartInt k) (s : Solo e k) (σ) {a}
    (ha : Attached (y.b.wing e.hue) a)
    (f : NearZ ((y.b.chart e.hue).pos a) {p | y.kit.cut p = 1}) :
    y.skin.Sings (score k) (fun x => Clock.mode (y.seed P e I) k (σ, x)) a := by
  let b : KC := y.sprout e.hue a.1
  let g := fourierCoeffZ (y.signal P e I k σ a.1) k
  refine ⟨g • b • Pi.single e.pol 1, ?_⟩
  rw [s.anchor]
  have p := hy.propels w.enjoys
  have full : y.kit.cut ((y.b.chart e.hue).pos a) = 1 := f.mem
  have ta : a ∈ (y.skin.perch e.hue).tent :=
    ⟨ha, hy.skin.supp _ (hy.stage w.enjoys (p.lit ha)) (full.symm ▸ one_ne_zero)⟩
  obtain ⟨_, _, q, _⟩ := (hy.coast e.hue).equipped
  have h : HolAt (y.b.chart e.hue).pos a :=
    ((q.chart.pos.hol (0, a)).atZ (.disc ..)).comp ((HolAt.const 0).pair .id)
  rw [← mem_nhdsZ]
  have l := (HolAt.const a.1).pair (HolAt.id (x := a.2))
  filter_upwards [l.contAtZ.tendsto (mem_nhdsZ.mpr (.disc y.route _)),
    (h.comp l).contAtZ.tendsto (mem_nhdsZ.mpr f)] with u near cut
  have atU := (p.tent ta near).1
  change y.kit.cut ((y.b.chart e.hue).pos (a.1, u)) = 1 at cut
  rw [hy.mode_brace w ik ⟨atU, rfl⟩, brace, s.emblem_eq, tint, cut, hy.pop_attached atU, mul_one, mul_one,
    Axis.Pixel.linear_emit _ |>.map_smul, Axis.Pixel.linear_emit _ |>.map_smul, mul_smul]

theorem solo_of_mode (ik : CartInt k) {σ x}
    (d : Clock.mode (y.seed P e I) k (σ, x) ≠ 0) : Solo e k := by
  obtain ⟨n, _, eq⟩ := (hy.seed_flavor w ik d).2
  exact Plays.solo ⟨n, eq⟩

theorem seed_idle (ik : CartInt k) (σ x)
    (f : NearZ x {p | y.kit.cut p = 1}) :
    y.skin.Idle k (fun x => Clock.mode (y.seed P e I) k (σ, x)) x where
  full := f
  root t := by
    by_contra d
    rw [(hy.solo_of_mode w ik d).pure] at t
    contradiction
  lane _ a ha eq := by
    by_cases s : Solo e k
    · rw [Kit.wing, s.anchor] at ha
      rw [s.anchor] at eq
      exact hy.sings w ik s σ ha (eq.symm ▸ f)
    refine ⟨0, (NearZ.disc 0 _).mono fun u _ => ?_⟩
    simp only [Set.mem_ofPred_eq, (Axis.Pixel.linear_emit _).map_zero, smul_zero]
    exact by_contra fun d => s (hy.solo_of_mode w ik d)

theorem buzz (ik : CartInt k) (σ) :
    let u := fun x => Clock.mode (y.seed P e I) k (σ, x)
    y.kit.buzz k u = u := by
  intro u
  funext x
  by_cases d : u x = 0
  · simp only [Kit.buzz, Axis.Kernel.localOp, d]
    split
    · exact (y.kit.linear_ttOp _ _).map_zero
    · rfl
  have s := hy.solo_of_mode w ik d
  obtain ⟨θ, g⟩ : ∃ θ, y.seed P e I (θ, σ, x) ≠ 0 := by
    by_contra! z
    exact d (by simp [u, Clock.mode, z, fourierCoeffZ_zero])
  obtain ⟨a, ha⟩ := (hy.seed_support w g).2.2
  have nk : k ≠ 0 := fun z => d (by unfold u; rw [z, hy.seed_zero w])
  obtain ⟨hk, m⟩ : y.skin.plan.Has k ∧ x ∈ y.skin.plan.face k := by
    by_contra n
    apply d
    unfold u
    ext i j : 1
    rw [Clock.mode_entry]
    exact by_contra fun c => n (hy.range (hy.blade_grows w i j) ik nk c)
  have aPos : (y.b.chart (score k).anchor).pos a = x := s.anchor.symm ▸ ha.2
  have b : a ∈ y.skin.patches (score k) (whistle k) :=
    ⟨by rw [Kit.wing, s.anchor]; exact ha.1, aPos.symm ▸ m⟩
  have tap := (hy.pkg.issued.responds k hk).tap s.pure a b u
  rw [aPos] at tap
  refine tap.trans ?_
  unfold u
  rw [hy.mode_brace w ik ha, brace, s.emblem_eq, smul_smul, ← (Axis.Pixel.linear_emit _).map_smul,
    hy.pkg.issued.label_emit hk s.sec b]

theorem quiet : y.Quiet (y.seed P e I) :=
  ⟨hy.seed_zero w, fun _ => hy.buzz w, fun _ => hy.seed_idle w⟩

end Proper
end Yard

theorem makeSprig [Flute] [E.Size] [Pen.Press] [Camera] [Heads] [CameraLaw] [Return]
    [Lyre.Theory] [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory] : Sprig where
  planted h _ _ _ w := h.harvest w (h.quiet w)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.makeSprig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
