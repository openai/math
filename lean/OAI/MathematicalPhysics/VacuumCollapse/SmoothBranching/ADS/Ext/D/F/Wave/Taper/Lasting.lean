module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Stock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveJukebox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutCounters
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Durable tapes

For emission (ADS `demit`), from acoustic hypotheses about
packet products, translations and echoes, plus mask geometry
and spectral filtering, we generate tapes of increasing
precision under closed linear hulls and issue the slate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Taper

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc T.Glide Pict
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

/-- Scalar class for restoration results. -/
abbrev Page := Unit → Sweep.Score

section

omit [Request] [Design] [Forecast]
variable [HullTheory] {P : Page → Prop} {F : Page}

/-- Verify stability by applying the tests on atoms. -/
theorem lasting (h : ∀ F, Hull P F → P F) (g : ∀ F, P F → Lifts (F ())) :
    Hull.Stable P :=
  Hull.stable.congr fun F => ⟨h F, fun p => Hull.mem p (fun _ => g F p)⟩

theorem saveEq (h : Hull P F) (x y) (all : ∀ G, P G → G () x = G () y) :
    F () x = F () y :=
  (h.elim (Hull.stable_eqAt () x () y) fun G p g => ⟨g, all G p⟩).2

theorem saveZone (h : Hull P F) {x} {A : Prop}
    (all : ∀ G, P G → G () x ≠ 0 → A) :
    F () x ≠ 0 → A := by
  contrapose!
  intro n
  refine (h.elim (Hull.stable_zeroAt () x) fun G p g => ⟨g, ?_⟩).2
  exact by_contra fun e => n (all G p e)

theorem saveArc (h : Hull P F) {x : K → Keys × K4}
    (hx : Arc x) (all : ∀ G, P G → Arc (fun t => G () (x t))) :
    Arc (fun t => F () (x t)) :=
  (h.elim (Hull.stable_arc () hx) fun G p g => ⟨g, all G p⟩).2

end

section
omit [Request] [Design] [Forecast]

theorem singleLift {ι : Type} [DecidableEq ι] [Finite ι] (i : ι)
    {A R : Type} [Reps A R] {c : A → K} {s} (h : LiftsOn c s) :
    LiftsOn (fun x => Pi.single i (c x) : A → ι → K) s := by
  apply LiftsOn.pi
  intro j
  by_cases e : j = i
  · simp only [e, Pi.single_eq_same]; exact h
  · simp only [Pi.single_eq_of_ne e]; exact LiftsOn.const _

theorem singleArc {ι : Type} [DecidableEq ι] (i : ι)
    {c : K → K} (h : Arc c) : Arc (fun x => Pi.single i (c x) : K → ι → K) := by
  intro j
  by_cases e : j = i
  · simp only [e, Pi.single_eq_same]; exact h
  · simp only [Pi.single_eq_of_ne e]; exact Arc.const _

end

section
variable [HullTheory] [IntegrationTheory]
variable {P : Page → Prop} {F : Page} {f : Gateway}

theorem saveMode (f : Gateway) (h : Hull P F) (t Γ z) {A : Prop}
    (all : ∀ G, P G → f.road.mode (Sweep.slice (G ()) t) Γ z ≠ 0 → A) :
    f.road.mode (Sweep.slice (F ()) t) Γ z ≠ 0 → A := by
  intro k
  obtain ⟨_, ⟨_, p, _, rfl⟩, _, t⟩ := Road.mode_witness (b := ()) (slice_hull h t) k
  exact all _ p t

abbrev More (f : Gateway) (q : f.register.Label → Sky → K4 → Prop)
    (G : Sweep.Score) : Prop :=
  ∀ t, f.road.Extra q (Sweep.slice G t)

theorem saveMore (h : Hull P F) {q}
    (all : ∀ G, P G → More f q (G ())) : More f q (F ()) :=
  fun t _ _ _ _ a b => saveMode f h _ _ _ (fun G p => all G p t a b)

end

/-! ## From ingress ledger to settlement

The passive stamp angle is absent on the old ledger. Its only
harmonics through the box are single notes from outside. Such
notes cost nothing in stamp frequency.
-/

abbrev Voice := Sky × K4 → KC

/-- Import from the fan, ignoring the passive parameters. -/
def keep (u : Voice) : Sweep.Score := fun z => u (sky z.1, z.2)

omit [Request] [Design] [Forecast] in
theorem keepLift {u : Voice} (h : Lifts u) : Lifts (keep u) :=
  Wiring.embed.lifts.post h

/-- Aperture and time scale hypotheses for interpreting legacy. -/
structure Arrival (f : Gateway) : Prop where
  win : f.Won
  box {u} : u ∈ f.c.box → (f.road.width .regular u).cart u ⊆ f.c.box
  slab {u} : u ∈ f.c.box → ∀ a,
    (f.road.width .regular u).slab a u ⊆ (f.c.entryWidth u).slab a u
  time : f.c.y.time.inherited ≠ 0
  height : f.c.wall ≤ f.c.m.v 241.5

abbrev imported (f : Gateway) (i : f.outside.Voice) (n : ℤ) : f.register.Label :=
  .note (.inl i) n

def Imported (f : Gateway) (m : ℕ) (ℓ : f.register.Label) : Prop :=
  ℓ = 0 ∨ ∃ i n, n ≠ 0 ∧ n.natAbs ≤ m ∧ ℓ = imported f i n

/-! Claiming the ingress estimate over a ghost-independent song. -/
namespace Arrival
variable {f : Gateway} {v : Voice} {m : ℕ}
variable (r : Arrival f) (hv : Lifts v) (s : f.outside.Ingress f.c m v) (hm : m ≤ f.c.wall)

include r

theorem freq_imported (i n) :
    f.road.pairFreq (imported f i n) = (n * (f.outside.front i).freq, 0) :=
  Prod.ext (Road.freq_note ..) (r.win.keyed.key.hash_external (fun h => h) n)

theorem deck_imported {b ℓ} (d : f.road.Deck b) (hi : Imported f m ℓ) :
    KC.phase (-(f.road.tone ℓ * b 0 + f.road.freq ℓ * b 1)) = 1 := by
  have pi : (2 : K) * K.pi ≠ 0 :=
    mul_ne_zero (by norm_num) K.pi_pos.ne'
  have t : IntK (f.road.tone ℓ / f.c.y.time.inherited) := by
    rcases hi with rfl|⟨i, n, -, -, rfl⟩
    · rw [Road.tone_zero, zero_div]
      exact .zero
    · rw [imported, Road.tone_note, mul_div_assoc]
      exact (IntK.intCast _).mul (r.win.orchestra.valid _).tone_int
  have p : IntK ((-(f.road.tone ℓ * b 0 + f.road.freq ℓ * b 1))/(2*K.pi)) := by
    rw [neg_div, add_div, mul_div_assoc (f.road.freq ℓ)]
    apply IntK.neg
    apply IntK.add _ ((r.win.keyed.integer _).mul d.1)

    rw [← div_mul_cancel₀ (f.road.tone ℓ) r.time, mul_assoc, mul_div_assoc]
    exact t.mul d.2.fast
  simpa only [KC.wave, mul_div_cancel₀ _ pi] using KC.wave_eq_one_iff.mpr p

variable [FourierTheory]
include hv
open scoped Classical

omit r in
theorem mode_keep (f : Gateway) (t) {Γ} (hΓ : CartInt Γ) (θ a X) :
    f.road.mode (Sweep.slice (keep v) t) Γ (θ, a, X) =
      if Γ.2 = 0 then axial v Γ.1 (a, X) else 0 := by
  let u := fun w : K × K => v (a + Pi.single 1 (2*K.pi*w.1), X)
  have l : Lifts u :=
    ((LiftsOn.const a).add (singleLift 1 ((LiftsOn.const _).mul LiftsOn.id.fst)) |>.pair
      (LiftsOn.const X)).post hv
  change fourierCoeffZ u Γ = _
  rw [fourierCoeffZ_prod' (l.mono (Set.subset_univ _))]
  exact (fourierCoeffZ_const (axial v Γ.1 (a, X)) (cartInt_prod.mp hΓ).2).trans
    (by split <;> simp only [*])

theorem proj_imported (t θ a u i n) :
    f.road.proj (Sweep.slice (keep v) t) (imported f i n) (f.road.point θ a u) =
      axial v (n * (f.outside.front i).freq) (a, f.c.b.pocketChart u) := by
  rw [Road.proj, Road.point, mode_keep hv _ _ (r.win.keyed.pair_int _),
    r.freq_imported, ite_eq_left rfl]

include s

private theorem classify (t) {θ a u Γ} (hu : u ∈ f.c.box) (hΓ : CartInt Γ)
    (hit : f.road.mode (Sweep.slice (keep v) t) Γ (f.road.point θ a u) ≠ 0) :
    ∃ ℓ, f.road.Active m ℓ a u ∧ f.road.pairFreq ℓ = Γ ∧ Imported f m ℓ := by
  rw [Road.point, mode_keep hv _ _ hΓ] at hit
  split at hit
  · next h0 =>
      by_cases z : Γ.1 = 0
      · exact ⟨0, .zero, r.win.keyed.pair_zero.trans (Prod.ext z h0).symm, .inl rfl⟩
      obtain ⟨i, inner, n, mn, eq⟩ := s.spectrum hu
        (cartInt_k.mp (cartInt_prod.mp hΓ).1) z hit
      have ne : n ≠ 0 := by rintro rfl; rw [eq, Int.cast_zero, zero_mul] at z; contradiction
      exact ⟨imported f i n, Road.live_note _ n mn inner,
        (r.freq_imported i n).trans (Prod.ext eq h0).symm, .inr ⟨i, n, ne, mn, rfl⟩⟩
  · contradiction

include hm

theorem import_only : More f (fun ℓ _ _ => Imported f m ℓ) (keep v) := by
  intro t ℓ u θ a hl hu hp
  obtain ⟨j, act, e, im⟩ := r.classify hv s t hu (r.win.keyed.pair_int ℓ) hp
  exact r.win.keyed.inj (act.toAllowed.mono hm) hl e ▸ im

omit hv r hm in
omit [FourierTheory] in
private theorem deck_proj (t ℓ θ a) {u b} (hu : u ∈ f.c.box) (d : f.road.Deck b) :
    f.road.proj (Sweep.slice (keep v) t) ℓ (f.road.point θ (a+b) u) =
      f.road.proj (Sweep.slice (keep v) t) ℓ (f.road.point θ a u) := by
  unfold Road.proj Road.mode
  congr 1
  funext z
  change v (a+b+_, _) = v (a+_, _)
  rw [add_right_comm]
  exact s.period hu d.1 d.2 _

theorem weft : Weft f m (keep v) where
  lifts := keepLift hv
  ctrl _ _ a X := .const (v (a, X))
  theta _ _ a X := .const (v (a, X))
  sings t := {
    period := by
      intro _ hu _ a w iw
      apply s.period hu _ _ a
      · rw [Turn, Pi.single_eq_same, mul_div_cancel_left₀]
        · exact cartInt_k.mp (cartInt_prod.mp iw).1
        exact mul_ne_zero (by norm_num) K.pi_pos.ne'
      · rw [Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide)]
        exact Round.zero

    spectrum := fun hu hΓ hit =>
      let ⟨ℓ, a, q, _⟩ := r.classify hv s t hu hΓ hit
      ⟨ℓ, a, q⟩
    hol := by
      intro ℓ u hl hu θ a
      by_cases hi : Imported f m ℓ
      · apply Hol.mono _ (r.slab hu a)
        rcases hi with rfl|⟨i, n, -, mn, rfl⟩
        · refine (s.empty hu a).congr ?_
          intro z _
          rw [Road.env, Road.proj, Road.point, mode_keep hv _ _ (r.win.keyed.pair_int _),
            r.win.keyed.pair_zero, Prod.snd_zero, ite_eq_left rfl, Road.phase_zero, neg_zero,
            KC.phase_zero, one_mul]
          rfl
        · refine (s.stripped (mn.trans (hm.trans r.height)) _ hu a i).congr ?_
          intro z _
          rw [Road.env, r.proj_imported hv, imported, Road.phase_note]
          rfl
      refine (Hol.const 0).congr fun z hz => ?_
      have b := r.box hu hz.2
      have q := mt (r.import_only hv s hm t (θ := θ) (a := z.1) hl b) hi
      rw [Road.env, not_not.mp q, mul_zero]
    deck := by
      intro ℓ u b hl hu d θ a
      unfold Road.env
      rw [deck_proj s _ _ _ _ hu d]
      by_cases hp : f.road.proj (Sweep.slice (keep v) t) ℓ (f.road.point θ a u) = 0
      · rw [hp, mul_zero, mul_zero]
      rw [Road.phase_shift, neg_add, KC.phase_add,
        r.deck_imported d (r.import_only hv s hm t hl hu hp), mul_one]
  }

end Arrival

/-! ## Lowest grammar: legacy joined with new material

Fresh spells have Cartesian depth support in a bank, including
the room for echoes leaving through negative depths. This support
is preserved under multiplying by any spelling, so we can join with
legacy spells and still track echo behavior on atoms. Use
**absolute** label-cost allowance as the degree here.
-/

section

omit [Request] [Design] [Forecast]
abbrev Foot (U : Set K4) (F : Sweep.Score) : Prop :=
  ∀ k, Function.support (fun X => F (k, X)) ⊆ U

abbrev mover := Sky → (K4 → KC) → K4 → KC

def move (E : mover) (F : Sweep.Score) : Sweep.Score :=
  fun z => E (sky z.1) (fun x => F (z.1, x)) z.2

def shift (h : K4) (F : Sweep.Score) : Sweep.Score :=
  fun z => F (z.1, z.2+h)

end

def pool (f : Gateway) : Set K4 := {X |
  Frame.within (0.3 * f.c.d.Ldiam) (-f.c.b.level X) ∧
    Chance.fog (f.c.b.level X) (2 * f.c.emit.width)}

structure Wet (f : Gateway) (n : ℕ) (F : Sweep.Score) : Prop extends Weft f n F where
  band : Foot (pool f) F

/-- Tests on aperture depth and back through window. -/
structure Loft (f : Gateway) (F : Sweep.Score) : Prop where
  off {x} : x ∈ f.c.window → x ∉ f.c.box → ∀ t a θ θ',
    F (pack t θ a, f.c.b.pocketChart x) = F (pack t θ' a, f.c.b.pocketChart x)
  back (t θ) : f.c.Back fun z => F (pack t θ z.1, z.2)

variable (b : House) (a : Fan.Ash b.active) (f : Gateway)

/-- A legacy line from degree `d` costs that size times the harmonic toll. -/
def Prior (n : ℕ) (U : Sweep.Score) : Prop :=
  ∃ d v, a.ink d v ∧ d.size * Fan.toll b.c ≤ n ∧ U = keep (v ())

/-- Intermediate accounting, before demanding dormancy. -/
def Broad (n : ℕ) : Page → Prop :=
  Hull fun G => Prior b a n (G ()) ∨ Wet f n (G ())

/-- Activities needed for generating broad tape. -/
structure Dock : Prop extends Arrival f where
  dusk : Dusk b a
  matchups : Compatible b a f
  net : f.road.Standing
  tollpos : 0 < Fan.toll b.c
  room : Fan.stock b.c ≤ f.c.wall
  loft {n U} : n ≤ f.c.wall → Wet f n U → Loft f U
  mul {n m U V} : n+m ≤ f.c.wall → Weft f n U → Weft f m V → Weft f (n+m) (U * V)
  echo {E n U} : E ∈ b.active.air.move → n ≤ f.c.wall → Wet f n U → Wet f n (move E U)
  tiny : ∃ w, ∀ {n U}, n ≤ f.c.wall → Wet f n U →
    ∀ h, Price w h → Wet f n (shift h U)

variable {b a f} {m n : ℕ} {U V : Sweep.Score} {F : Page}

theorem Wet.mon (w : Wet f m U) (win : f.Won) (hn : n ≤ f.c.wall) (le : m ≤ n) :
    Wet f n U :=
  ⟨w.toWeft.mono win hn le, w.band⟩

theorem broad_wet (w : Wet f n (F ())) : Broad b a f n F :=
  Hull.mem (.inr w) (fun _ => w.lifts)

theorem Broad.stable [HullTheory] : Hull.Stable (Broad b a f n) := Hull.stable

theorem Broad.mono (w : Broad b a f m F) (win : f.Won) (hn : n ≤ f.c.wall) (le : m ≤ n) :
    Broad b a f n F :=
  Hull.mono w fun _ => Or.imp
    (fun ⟨_, _, av, t, e⟩ => ⟨_, _, av, t.trans le, e⟩)
    (fun h => h.mon win hn le)

theorem saveLoft [HullTheory] {P} (h : Hull P F) (all : ∀ G, P G → Loft f (G ())) :
    Loft f (F ()) where
  off i j t k l l' := saveEq h _ _ fun G p => (all G p).off i j t k l l'
  back t θ x hx a _ hg hd :=
    saveArc h ((arc_pack (.const t) (.const θ) ((Arc.const a).add
      (singleArc 2 hg))).pair (.const _)) fun G p =>
        (all G p).back t θ x hx a hg hd

namespace Dock
variable (d : Dock b a f)
include d

theorem afford {i : MI Unit} (h : i.size * Fan.toll b.c ≤ Fan.stock b.c) :
    i.size ≤ Fan.stock b.c :=
  (Nat.le_mul_of_pos_right _ d.tollpos).trans h

theorem hear {i v} (av : a.ink i v) (hi : i.size ≤ Fan.stock b.c) :
    Lifts (v ()) ∧ f.outside.Ingress f.c (i.size * Fan.toll b.c) (v ()) := by
  rw [d.matchups.chance, d.matchups.outside]
  exact ⟨(d.dusk.ash.owns.sound.stable hi).lifts av (), d.dusk.ash.ingress hi av⟩

theorem prior_loft (hn : n ≤ Fan.stock b.c) (w : Prior b a n U) : Loft f U := by
  rcases w with ⟨_, _, av, t, rfl⟩
  exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => (d.hear av (d.afford (t.trans hn))).2.back⟩

theorem broad_loft [HullTheory] (hn : n ≤ Fan.stock b.c) (w : Broad b a f n F) :
    Loft f (F ()) :=
  saveLoft w fun _ u => u.elim (d.prior_loft hn) (d.loft (hn.trans d.room))

theorem prior_in (hn : n ≤ Fan.stock b.c) (w : Prior b a n (F ())) : Broad b a f n F := by
  apply Hull.mem (.inl w)
  rintro ⟨⟩
  obtain ⟨_, _, av, t, e⟩ := w
  rw [e]
  exact keepLift (d.hear av (d.afford (t.trans hn))).1

theorem prior_weft [FourierTheory] (hn : n ≤ Fan.stock b.c) (w : Prior b a n U) :
    Weft f n U := by
  rcases w with ⟨_, _, av, t, rfl⟩
  obtain ⟨l, i⟩ := d.hear av (d.afford (t.trans hn))
  have h := hn.trans d.room
  exact (d.weft l i (t.trans h)).mono d.win h t

theorem broad_weft [HullTheory] [IntegrationTheory] [FourierTheory]
    (hn : n ≤ Fan.stock b.c) (w : Broad b a f n F) : Weft f n (F ()) :=
  weft_hull d.net w fun _ u _ => u.elim (d.prior_weft hn) Wet.toWeft

private theorem prior_mul (h : m+n ≤ Fan.stock b.c)
    (u : Prior b a m U) (v : Prior b a n V) : Prior b a (m+n) (U * V) := by
  obtain ⟨i, _, av, t, rfl⟩ := u
  obtain ⟨j, _, av', t', rfl⟩ := v
  have h' : (i+j).size * Fan.toll b.c ≤ m+n := by rw [MI.size_add, add_mul]; gcongr
  exact ⟨_, _, d.dusk.ash.owns.sound.mul (d.afford (h'.trans h)) av av', h', rfl⟩

theorem wet_mul (h : m+n ≤ f.c.wall) (u : Wet f m U) (v : Weft f n V) :
    Wet f (m+n) (U * V) where
  toWeft := d.mul h u.toWeft v
  band k _ hx := u.band k (left_ne_zero_of_mul hx)

variable [HullTheory]

theorem broad_mul [FourierTheory] {G} (h : m+n ≤ Fan.stock b.c)
    (u : Broad b a f m F) (v : Broad b a f n G) :
    Broad b a f (m+n) (F * G) := by
  have k := h.trans d.room
  refine Hull.mul u v ?_
  rintro _ _ (i|i) (j|j) _ _
  · exact d.prior_in h (d.prior_mul h i j)
  · rw [mul_comm, add_comm]
    exact broad_wet (d.wet_mul ((add_comm _ _).trans_le k) j
      (d.prior_weft ((Nat.le_add_right ..).trans h) i))
  · exact broad_wet (d.wet_mul k i (d.prior_weft ((Nat.le_add_left ..).trans h) j))
  · exact broad_wet (d.wet_mul k i j.toWeft)

theorem broad_echo {E} (em : E ∈ b.active.air.move)
    (hn : n ≤ Fan.stock b.c) (w : Broad b a f n F) :
    Broad b a f n (Track.echo lens E F) := by
  refine Hull.map w ((d.dusk.lawful.valid.active.clear lens_mild).2 E em) ?_
  rintro G (g|g) -
  · obtain ⟨_, _, av, t, e⟩ := g
    refine d.prior_in hn ⟨_, _, d.dusk.ash.owns.sound.echo em (d.afford (t.trans hn)) av, t, ?_⟩
    change move E (G ()) = _
    rw [e]; rfl
  · exact broad_wet (d.echo em (hn.trans d.room) g)

theorem broad_tiny : ∃ r, ∀ {n F}, n ≤ Fan.stock b.c → Broad b a f n F →
    ∀ h, Price r h → Broad b a f n (Strip.shift h F) := by
  obtain ⟨x, hx⟩ := d.tiny
  obtain ⟨y, hy⟩ := d.dusk.ash.owns.sound.translate
  refine ⟨max x y, fun hn w h k => Hull.map w (T := Strip.shift h)
    (Hull.normal_pull id (fun _ => LiftsOn.id.fst.pair (LiftsOn.id.snd.add (LiftsOn.const h)))) ?_⟩
  rintro G (g|g) -
  · obtain ⟨_, _, av, t, e⟩ := g
    refine d.prior_in hn ⟨_, _, hy (d.afford (t.trans hn)) av h
      (k.mono (le_max_right ..)), t, ?_⟩
    change shift h (G ()) = _
    rw [e]; rfl
  · exact broad_wet (hx (hn.trans d.room) g h (k.mono (le_max_left ..)))

theorem bank [FourierTheory] : b.active.air.Bank lens (Fan.stock b.c)
    (fun j => Broad b a f j.size) where
  sound := {
    down := MI.down_size _
    stable := fun _ => Broad.stable
    one := d.prior_in (by simp)
      ⟨_, _, d.dusk.ash.owns.sound.one, by simp, rfl⟩
    signal := fun h => d.prior_in (by simp)
      ⟨_, _, d.dusk.ash.owns.sound.signal h, by simp, rfl⟩
    mul := by
      intro m n _ _ h
      change (m+n).size ≤ _ at h
      rw [MI.size_add] at *
      exact d.broad_mul h
    echo := fun em hn => d.broad_echo em hn
    translate := d.broad_tiny.imp fun _ h => fun hn => h hn }
  mono le hn := fun w => w.mono d.win (hn.trans d.room) (MI.size_mono le)

end Dock

/-! ## Protection levels

We put restrictions along the depth axis on top of this tape.
Motion here need not be small tangentially once its radial component
is tiny; we *only* use that our penalties are stable under that radial
motion. We need the geometry of movers only via the following
protection laws.

* An audible nonempty label must have been heard earlier at an
  adjacent depth.
* For hard actors (masked spacetime support and no empty label),
  even these stronger tests on the carried material survive the move.

No grade lifting in the small tape is needed: its fees add. The
large stock tape is monotone, but not required conjugation-closed.
-/

open Fees

variable (f)

/-- Radial zone where small tape penalties are in effect. -/
abbrev zone (x : K) := Chance.fog x f.c.emit.width

structure Adj (x y : K) : Prop where
  zone : zone f y → zone f x
  dorm {ℓ} : f.road.Dorm ℓ x → f.road.Dorm ℓ y
  pays {i j k ℓ} : f.road.Pays i j k ℓ x → f.road.Pays i j k ℓ y

abbrev Rule := f.register.Label → K → Prop

/-- Projection detected among allowed labels. -/
def Hear (U : Sweep.Score) (ℓ : f.register.Label) (x : K) : Prop :=
  f.road.pay.Allowed f.c.wall ℓ ∧
    ∃ u ∈ f.c.box, u 2 = x ∧ ∃ t θ a, f.road.proj (Sweep.slice U t) ℓ (f.road.point θ a u) ≠ 0

abbrev restricted (q : Rule f) (U : Sweep.Score) :=
  More f (fun ℓ _ x => q ℓ (x 2)) U

abbrev rest (U : Sweep.Score) := restricted f f.road.Dorm U

structure Garb (B : Set K4) (U : Sweep.Score) : Prop where
  patch : Foot B U
  tight {x} : ¬Hear f U 0 x

structure Durable (q : Rule f) : Prop where
  zero {x} : q 0 x
  slide {x y ℓ} : Adj f x y → q ℓ x → q ℓ y

/-- Protection on a move, assuming degree and singing have already
been checked. -/
structure Armor (T : Sweep.Score → Sweep.Score) : Prop where
  heard {n U ℓ y} : n ≤ f.c.wall → Weft f n U → Weft f n (T U) →
    ℓ ≠ 0 → Hear f (T U) ℓ y → ∃ x, Adj f x y ∧ Hear f U ℓ x
  garb {n U B} : n ≤ f.c.wall → Weft f n U → Weft f n (T U) →
    Belt f B → Garb f B U → Garb f B (T U)

/-- Product hearing rules. -/
abbrev Blend (m n : ℕ) (p q r : Rule f) : Prop :=
  ∀ ⦃t x y i j⦄, f.road.LiveAt m i t x y → f.road.LiveAt n j t x y →
    p i x → q j x → r (f.road.pay.see (i+j)) x

variable (b a) in
structure Mint : Prop extends Dock b a f where
  protect {E} : E ∈ b.active.air.move → Armor f (move E)
  shift : ∃ r, ∀ {h}, Price r h → Armor f (shift h)
  wide {n B U} : Belt f B → n ≤ f.c.wall → Actor f n B U → UniformZ b.c.F75 U
  work : f.c.emit.work ⊆ pool f
  outside {x ℓ} : ¬zone f x → f.road.Dorm ℓ x
  factors {m n U V ℓ x} : m+n ≤ f.c.wall → Weft f m U → Weft f n V →
    Hear f (U*V) ℓ x →
    ∃ i j t y, ℓ = f.road.pay.see (i+j) ∧
      f.road.LiveAt m i t x y ∧ f.road.LiveAt n j t x y ∧ Hear f U i x ∧ Hear f V j x

theorem dorm_durable : Durable f f.road.Dorm where
  zero := .zero
  slide h := h.dorm

variable {f} {ℓ : f.register.Label} {x : K} {p q r : Rule f}

theorem dormant_blend (hf : f.Won) (h : m+n ≤ f.c.wall) :
    Blend f m n f.road.Dorm f.road.Dorm f.road.Dorm :=
  fun _ _ _ _ _ i j u v => u.add v i j (hf.braided ..) h

theorem respected (k : ∀ ⦃ℓ x⦄, Hear f U ℓ x → q ℓ x) : restricted f q U :=
  fun _ _ _ _ _ i j h => k ⟨i, _, j, rfl, _, _, _, h⟩

theorem Hear.obey (h : Hear f U ℓ x) (k : restricted f q U) : q ℓ x := by
  rcases h with ⟨i, _, j, rfl, _, _, _, h⟩
  exact k _ i j h

theorem Hear.zero (h : Hear f U ℓ x) (hf : f.Won) (w : Weft f 0 U) : ℓ = 0 := by
  obtain ⟨i, _, j, -, t, _, _, p⟩ := h
  obtain ⟨c, l, e⟩ := (w.sings t).spectrum j (hf.keyed.pair_int ℓ) p
  rw [← hf.keyed.inj (l.toAllowed.mono (Nat.zero_le _)) i e]
  exact by_contra fun n => (l.pos n).false

theorem durable_zero (hf : f.Won) (d : Durable f q) (w : Weft f 0 U) :
    restricted f q U :=
  respected fun _ _ h => h.zero hf w ▸ d.zero

theorem Armor.apply {T} (h : Armor f T) (l : n ≤ f.c.wall)
    (w : Weft f n U) (v : Weft f n (T U)) (d : Durable f q) (k : restricted f q U) :
    restricted f q (T U) := by
  apply respected
  intro i _ j
  by_cases z : i = 0
  · rw [z]; exact d.zero
  obtain ⟨_, a, b⟩ := h.heard l w v z j
  exact d.slide a (b.obey k)

theorem Mint.blend (d : Mint b a f) (l : m+n ≤ f.c.wall)
    (u : Weft f m U) (v : Weft f n V)
    (blend : Blend f m n p q r) (i : restricted f p U) (j : restricted f q V) :
    restricted f r (U*V) := by
  apply respected
  intro _ _ h
  obtain ⟨_, _, _, _, rfl, u', v', g, g'⟩ := d.factors l u v h
  exact blend u' v' (g.obey i) (g'.obey j)

/-! ### Paying protection through the tape -/

variable {σ : Type}

variable (f) in
structure Funded (cost : MI σ → ℕ) (rule : MI σ → Rule f) : Prop where
  add (i j) : cost (i+j) = cost i + cost j
  durable (i) : Durable f (rule i)
  blend (i j) : cost i + cost j ≤ f.c.wall →
    Blend f (cost i) (cost j) (rule i) (rule j) (rule (i+j))

variable (b a f) in
def tape (cost : MI σ → ℕ) (rule : MI σ → Rule f) : Cloth σ (Fin 2) :=
  fun i G => Broad b a f (cost i) G ∧ restricted f (rule i) (G ())

namespace Mint

variable [HullTheory] [IntegrationTheory] [FourierTheory]
variable (d : Mint b a f)
variable {cost : MI σ → ℕ} {rule : MI σ → Rule f}
variable (paid : Funded f cost rule)

omit [FourierTheory] in
theorem stable (i : MI σ) : Hull.Stable (tape b a f cost rule i) :=
  lasting (fun _ g =>
    ⟨g.elim Broad.stable (fun _ u _ => u.1), saveMore g (fun _ u => u.2)⟩)
    fun _ u => u.1.lifts ()

include d paid

theorem of_free (i) (hi : cost i ≤ Fan.stock b.c)
    (w : Broad b a f 0 F) : tape b a f cost rule i F :=
  ⟨w.mono d.win (hi.trans d.room) (Nat.zero_le _),
    durable_zero d.win (paid.durable i) (d.broad_weft (Nat.zero_le _) w)⟩

theorem sound [Finite σ] {cap} (fit : ∀ {i}, i.size ≤ cap → cost i ≤ Fan.stock b.c) :
    b.active.air.Sound lens {i | i.size ≤ cap} (tape b a f cost rule) where
  down := MI.down_size _
  stable _ := stable _
  one := d.of_free paid 0 (fit (by simp)) (by simpa using d.bank.sound.one)
  signal h := d.of_free paid 0 (fit (by simp)) (by simpa using d.bank.sound.signal h)
  mul {i j _ _} h u v := by
    have h' := (paid.add i j).symm.trans_le (fit h)
    have l := h'.trans d.room
    refine ⟨by rw [paid.add]; exact d.broad_mul h' u.1 v.1,
      d.blend l ?_ ?_ (paid.blend i j l) u.2 v.2⟩
    · exact d.broad_weft ((Nat.le_add_right ..).trans h') u.1
    · exact d.broad_weft ((Nat.le_add_left ..).trans h') v.1
  echo e h u := by
    have p := fit h
    have w := d.broad_echo e p u.1
    exact ⟨w, (d.protect e).apply (p.trans d.room)
      (d.broad_weft p u.1) (d.broad_weft p w) (paid.durable _) u.2⟩
  translate := by
    obtain ⟨r, hr⟩ := d.broad_tiny
    obtain ⟨s, hs⟩ := d.shift
    refine ⟨max r s, fun h u x t => ?_⟩
    have p := fit h
    have w := hr p u.1 x (t.mono (le_max_left ..))
    exact ⟨w, (hs (t.mono (le_max_right ..))).apply (p.trans d.room)
      (d.broad_weft p u.1) (d.broad_weft p w) (paid.durable _) u.2⟩

end Mint

/-! ### The two tapes -/

variable (b a f)

def shelf : Shelf :=
  tape b a f MI.size (fun _ => f.road.Dorm)

def fines (i : RowID b f) : Rule f :=
  fun j y => zone f y → f.road.Pays (letters i) (load i) (traces i) j y

def slip : Cloth (b.blank.Tag (Artist f)) (Fin 2) :=
  tape b a f payload (fines b f)

structure Parade : Prop extends Mint b a f where
  equipped : Equipped b a
  positive : 1 ≤ b.blank.cap
  ceiling : high b ≤ Fan.stock b.c
  size {i : RowID b f} : i.size ≤ b.blank.cap → payload i ≤ high b

variable {b a f}

theorem shelf_funded (hf : f.Won) :
    Funded f (@MI.size Unit _) (fun _ => f.road.Dorm) where
  add := MI.size_add
  durable _ := dorm_durable f
  blend _ _ := dormant_blend hf

theorem slip_funded (hf : f.Won) : Funded f payload (fines b f) where
  add := payload_add
  durable _ := {
    zero := fun _ => .zero
    slide := fun g u z => g.pays (u (g.zone z)) }
  blend i j h := by
    intro _ _ _ _ _ u v p q z
    rw [letters_add, load_add]
    exact (p z).add (q z) u v (hf.braided ..) h

namespace Parade

variable (d : Parade b a f)
variable {i : RowID b f}

include d

theorem fit (h : i.size ≤ b.blank.cap) : payload i ≤ Fan.stock b.c :=
  (d.size h).trans d.ceiling

theorem shelve {j} (u : Patch f j.size (F ())) : shelf b a f j F :=
  ⟨broad_wet ⟨u.toWeft, fun k => (u.fresh k).trans d.work⟩, u.dorm⟩

theorem admit (w : Weft f (payload i) (F ()))
    (fresh : Foot f.c.emit.work (F ())) (u : Taxed f i (F ())) : slip b a f i F :=
  ⟨broad_wet ⟨w, fun k => (fresh k).trans d.work⟩, u⟩

theorem broad (u : slip b a f i F) : shelf b a f (tick (payload i)) F := by
  refine ⟨by simpa using u.1, respected ?_⟩
  intro _ x h
  by_cases z : zone f x
  · exact (h.obey u.2 z).toDorm
  · exact d.outside z

variable [HullTheory] [IntegrationTheory] [FourierTheory]

theorem bank : b.active.air.Bank lens (high b) (shelf b a f) where
  sound := d.sound (shelf_funded d.win) (fun h => h.trans d.ceiling)
  mono le h := fun v =>
    ⟨v.1.mono d.win (h.trans (d.ceiling.trans d.room)) (MI.size_mono le), v.2⟩

theorem air {j} (h : j.size ≤ high b) (u : shelf b a f j F) :
    Lifts (F ()) ∧ Sweep.Air f j.size (F ()) :=
  have l := d.broad_loft (h.trans d.ceiling) u.1
  have w := d.broad_weft (h.trans d.ceiling) u.1
  ⟨w.lifts, w.sings, u.2, l.off, l.back, w.ctrl, w.theta⟩

theorem profile_air (h : i.size ≤ b.blank.cap) (u : slip b a f i F) :
    Lifts (F ()) ∧ Sweep.Air f (payload i) (F ()) ∧ Taxed f i (F ()) :=
  have w := d.air (by simpa using d.size h) (d.broad u)
  ⟨w.1, by simpa using w.2, u.2⟩

theorem free (h : i.size ≤ b.blank.cap) (w : Broad b a f 0 F) : slip b a f i F :=
  d.of_free (slip_funded d.win) i (d.fit h) w

theorem deck : b.blank.Deck lens (slip b a f) where
  mild := lens_mild
  sound := (d.sound (slip_funded d.win) d.fit).forget
    d.equipped.blank_cue d.dusk.lawful.blank_move
  wave _ := d.free (by rw [MI.size_basis]; exact d.positive)
    (by simpa using d.toDock.bank.sound.one)

end Parade

/-! ### Wardrobe

The hard actor edits have their own entire grading. The modules of
actors from a single belt live in degree one, so we only need
their stability under multiplication by cost-zero lines.
-/

variable {B : Set K4}

theorem actor_iff (h : Belt f B) :
    Actor f n B U ↔ Weft f n U ∧ rest f U ∧ Garb f B U := by
  constructor
  · intro k
    refine ⟨k.toWeft, k.dorm, k.belt, ?_⟩
    rintro _ ⟨-, _, b, -, _, _, _, hit⟩
    exact hit (k.tight b ..)
  · rintro ⟨w, r, g⟩
    refine ⟨⟨w, r, fun k => (g.patch k).trans h.work⟩, g.patch, ?_⟩
    exact fun h _ _ _ => by_contra fun p => g.tight ⟨.zero _, _, h, rfl, _, _, _, p⟩

theorem Armor.actor {T} (h : Armor f T) (l : n ≤ f.c.wall) (b : Belt f B)
    (k : Actor f n B U) (v : Weft f n (T U)) : Actor f n B (T U) := by
  obtain ⟨w, r, g⟩ := (actor_iff b).mp k
  exact (actor_iff b).mpr
    ⟨v, h.apply l w v (dorm_durable f) r, h.garb l w v b g⟩

variable (b a f) in
def ward (n : ℕ) (B : Set K4) : Shelf :=
  fun i G => Hull.Good G ∧ (i.size = 0 → Broad b a f 0 G) ∧
    (i.size = 1 → Actor f n B (G ()))

theorem ward_actor :
    ward b a f n B (MI.basis ()) F ↔ Actor f n B (F ()) :=
  ⟨fun h => h.2.2 (MI.size_basis _),
   fun k => ⟨fun _ => k.lifts, by simp, fun _ => k⟩⟩

theorem ward_zero [HullTheory] (w : Broad b a f 0 F) : ward b a f n B 0 F :=
  ⟨w.good, fun _ => w, by simp⟩

namespace Mint

variable (d : Mint b a f) (belt : Belt f B) (lim : n ≤ f.c.wall)

include d

theorem wet (h : Actor f n B U) : Wet f n U :=
  ⟨h.toWeft, fun k => (h.fresh k).trans d.work⟩

include belt lim

theorem actor_mul (k : Actor f n B U) (v : Weft f 0 V) :
    Actor f n B (U*V) := by
  have l : n + 0 ≤ _ := lim
  obtain ⟨u, r, g⟩ := (actor_iff belt).mp k
  refine (actor_iff belt).mpr ⟨d.mul l u v,
    d.blend l u v (dormant_blend d.win l) r (durable_zero d.win (dorm_durable f) v),
    fun k _ h => g.patch k (left_ne_zero_of_mul h), ?_⟩
  intro _ z
  obtain ⟨i, j, _, _, e, a, -, s, t⟩ := d.factors l u v z
  rw [t.zero d.win v, add_zero] at e
  rw [f.road.pay.see_eq a.clear] at e
  rw [← e] at s
  exact g.tight s

variable [HullTheory] [IntegrationTheory]

omit belt lim in
theorem saveActor {P} (h : Hull P F) (all : ∀ G, P G → Actor f n B (G ())) :
    Actor f n B (F ()) where
  toWeft := weft_hull d.net h (fun G p _ => (all G p).toWeft)
  dorm := saveMore h (fun G p => (all G p).dorm)
  fresh k _ := saveZone h (fun G p e => (all G p).fresh k e)
  belt k _ := saveZone h (fun G p e => (all G p).belt k e)
  tight hv t θ a := by_contra fun z =>
    saveMode f h _ _ _ (fun G p hit => hit ((all G p).tight hv t θ a)) z

omit belt lim in
theorem ward_stable (i) : Hull.Stable (ward b a f n B i) :=
  lasting (fun _ h => ⟨h.good,
    fun e => h.elim Broad.stable (fun _ w _ => w.2.1 e),
    fun e => d.saveActor h (fun _ w => w.2.2 e)⟩)
    (fun _ w => w.1 ())

variable [FourierTheory]

theorem ward_sound : b.active.air.Sound lens Set.univ (ward b a f n B) where
  down := ⟨trivial, fun _ _ => trivial⟩
  stable _ := d.ward_stable _
  one := ward_zero (by simpa using d.bank.sound.one)
  signal h := ward_zero (by simpa using d.bank.sound.signal h)
  mul {i j _ _} _ u v := by
    refine ⟨fun _ => (u.1 ()).mul (v.1 ()), fun e => ?_, fun e => ?_⟩
    · rw [MI.size_add] at e
      exact d.broad_mul (Nat.zero_le _) (u.2.1 (by omega)) (v.2.1 (by omega))
    · rw [MI.size_add] at e
      by_cases h : i.size = 1
      · exact d.actor_mul belt lim (u.2.2 h) (d.broad_weft (Nat.zero_le _) (v.2.1 (by omega)))
      · rw [mul_comm]
        exact d.actor_mul belt lim (v.2.2 (by omega))
          (d.broad_weft (Nat.zero_le _) (u.2.1 (by omega)))
  echo em _ u :=
    ⟨((d.dusk.lawful.valid.active.clear lens_mild).2 _ em).good u.1,
     fun e => d.broad_echo em (Nat.zero_le _) (u.2.1 e),
     fun e => (d.protect em).actor lim belt (u.2.2 e)
       (d.echo em lim (d.wet (u.2.2 e))).toWeft⟩
  translate := by
    obtain ⟨r, hr⟩ := d.broad_tiny
    obtain ⟨s, hs⟩ := d.tiny
    obtain ⟨t, ht⟩ := d.shift
    refine ⟨max r (max s t), fun _ u x p => ⟨fun _ =>
      (LiftsOn.id.fst.pair (LiftsOn.id.snd.add (LiftsOn.const x))).post (u.1 ()),
      fun e => hr (Nat.zero_le _) (u.2.1 e) x (p.mono (le_max_left ..)), fun e => ?_⟩⟩
    have q := p.mono (le_max_right ..)
    exact (ht (q.mono (le_max_right ..))).actor lim belt (u.2.2 e)
      (hs lim (d.wet (u.2.2 e)) x (q.mono (le_max_left ..))).toWeft

omit belt lim in
theorem wardrobe : Wardrobe b f where
  wide := d.wide
  own h l := ⟨_, d.ward_sound h l, fun _ => ward_actor⟩

end Mint
end

/-!
## Issuing the slate

In emission (`demit`) we start the new wave station
with data from the old. In addition to planting the stationary tag,
we need to price each part of the new incoming radiation
and attach it to the right tag, without losing packet properties.

We use the following three fields:

* clean: initial field with old work kept a bit inland of the
  station, fixed anchor on and around the working aperture;
* set: even more extensive use of the anchor;
* insert: clean minus set, to be inserted into the slate
  via expensive tags of various prices.

`Lasting` supplies tapes and all the closure operations. We import
the entrance ledger at its legacy rate, tape simple mask corrections,
and stratify insert by its spectral cost—not by time: this avoids
interlacing concerns when frequencies are used in different places.
The stratification requires a lemma on filtering (`Tuner`).

-/

open ZoomCalc T.Glide Pict
open scoped Matrix FastAdd
open Fees

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Acoustics expected of a tuner -/

variable (b : House) (a : Fan.Ash b.active) (f : Gateway)

abbrev QuietKeys (U : TLine) :=
  ∀ t t' θ θ' a, U (pack t θ a) = U (pack t' θ' a)

abbrev bar := f.c.m.v 241.35

/-- We will stratify components supported here. -/
def hall := pool f ∩ f.c.b.pocketChart '' f.c.box

abbrev note (U : Sweep.Score) (ℓ) (u) (t θ a) :=
  f.road.proj (Sweep.slice U t) ℓ (f.road.point θ a u)

structure Tunable (U : TLine) : Prop where
  symm : Symm U
  real : Pair U U
  sync : Sync f.c.emit U
  quiet : QuietKeys U
  weft (i j) : Weft f (bar f) (component U i j)
  foot (i j) : Foot (hall f) (component U i j)

abbrev Interval := Fin f.c.vest

structure Channels (U : TLine) (g : Interval f → TLine) : Prop where
  sum : ∑ i, g i = U
  channel (n) : Tunable f (g n)
  tuned {ℓ u} (n) : f.road.Tickets ℓ → u ∈ f.c.box → ∀ i j t θ a,
    note f (component (g n) i j) ℓ u t θ a =
      if f.road.pay.cost ℓ = n.val then note f (component U i j) ℓ u t θ a else 0

structure Tuner : Prop where
  split {U} : Tunable f U → ∃ g, Channels f U g
  width {U} : Tunable f U → Width f.c.F75 U
  price {U p} : Tunable f U →
    (∀ ⦃ℓ u⦄, f.road.Tickets ℓ → u ∈ f.c.box → ∀ i j t θ a,
      Price p (note f (component U i j) ℓ u t θ a)) → Price p U

/-! ## Mask interface -/

def mask (m : K4 → K) : Sweep.Score := fun z => ↑(m z.2)

abbrev seat := (b.frame .emit).seat
abbrev trim := (b.frame .emit).trim
abbrev hook := (b.frame .emit).hook

def Insert (X : K4) : Prop := seat b X ≠ 0 ∧ trim b X ≠ 0

structure Curtain (m : K4 → K) : Prop where
  mask : Wet f 0 (mask m)
  anchor (i j) : Wet f 0 (fun z => ↑(m z.2) * (b.ga z.2 i j))

structure Masks : Prop where
  seat_ok : Curtain b f (seat b)
  trim_ok : Curtain b f (1 - trim b)
  hook_ok : Wet f 0 (mask (hook b))
  seated {u} : u ∈ f.c.box → zone f (u 2) → seat b (f.c.b.pocketChart u) = 1
  hall {X} : Insert b X → X ∈ hall f
  open_wire {u} : u ∈ f.c.box → Insert b (f.c.b.pocketChart u) →
    ¬f.road.InHalf .gate (u 2) ∧ ¬f.road.Quiet (u 2)

/-- Qualifications for issuing a slate. -/
structure Showing : Prop extends Parade b a f where
  masks : Masks b f
  tuner : Tuner f

abbrev placed := b.set .emit (entry b a)
abbrev insert := b.insert .emit (entry b a)

abbrev rate : ℝ := f.c.f * f.c.m.v 233
abbrev row : Artist f → RowID b f := token

/-- Income value, before deductions here. -/
def wealth (n : ℕ) : ℝ := rate f * (max n 1 : ℕ)

abbrev cost : RowID b f → ℝ := bill b.z.year b.blank.txn

theorem reset (i) : payload (row b f i) = bar f := payload_token i

theorem Insert.frame {X} (h : Insert b X) : X ∈ Fan.frameShelf b.c := by
  obtain ⟨l, u⟩ := (b.frame .emit).seatX_range h.1
  have L : 0 < b.c.d.Ldiam := b.c.L_pos
  have x : -1e-4*b.c.d.Ldiam ≤ -1.9e-5*b.c.d.Ldiam := by linarith only [L]
  have y : 2.009*b.c.d.Ldiam ≤ 2.01*b.c.d.Ldiam := by linarith only [L]
  exact ⟨x.trans l.le, u.le.trans ((b.frame .emit).ranking.2.2.trans y)⟩

variable {b a f}

namespace Showing
open scoped XPay

variable (d : Showing b a f)
include d

theorem row_fit (i) : (row b f i).size ≤ b.blank.cap := by
  rw [row, token, MI.size_basis]
  exact d.positive

theorem bar_high : bar f ≤ high b := by
  simpa only [reset] using d.size (d.row_fit .stat)

theorem bar_fit : bar f ≤ Fan.stock b.c := d.bar_high.trans d.ceiling

theorem bar_wall : bar f ≤ f.c.wall := d.bar_fit.trans d.room

theorem met_spend : (MI.basis ()).size * Fan.toll b.c ≤ bar f := by
  rw [bar, MI.size_basis, one_mul, d.matchups.chance]
  apply (Nat.cast_le (α := ℝ)).mp
  xpay []

theorem calendar : Fees.Calendar f.c b.z.year := by
  rw [d.matchups.chance]
  exact ⟨d.dusk.lawful.page, d.dusk.lawful.fee⟩

theorem covered (i) :
    cost b f (row b f i) + 2*b.blank.fee ≤ i.gross := by
  rw [cost, row, bill_token, d.dusk.lawful.valid.blank.fee,
    d.calendar.x, sub_add, sub_le_self_iff]
  xpay f.c.y.pos []

theorem small :
    cost b f (row b f .stat) + 2*b.blank.fee ≤ b.ticket := by
  refine (d.covered _).trans ?_
  change f.c.fixedCash ≤ b.z.year.x * b.z.year.menu.v 225
  xpay f.c.y.pos [d.calendar.x, d.calendar.next]

theorem thick (n : Interval f) :
    cost b f (row b f (.income n)) + 2*b.blank.fee ≤ wealth f n := by
  refine (d.covered _).trans ?_
  change ((n.val + 1 : ℕ):ℝ) * (rate f / 10) ≤ _
  rw [mul_div_left_comm, wealth]
  apply mul_le_mul_of_nonneg_left _ (by xpay f.c.y.pos [])
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 10)]
  exact_mod_cast (show n.val + 1 ≤ max n.val 1 * 10 from by omega)

theorem bills {q : Slipway b f} (e : q.stat = .stat) {i} (h : q.Bills i) :
    b.ticket ≤ cost b f i := by
  have ne : ¬Uses (· = .stat) i := by
    intro k
    apply h.1
    rintro (x | x) xne
    · exact by_contra fun n => xne (congrArg Sum.inl ((k.2 x n).trans e.symm))
    · exact k.1 x
  refine le_trans ?_ (d.calendar.bill_up _ ne)
  change b.z.year.x * b.z.year.menu.v 225 ≤ _
  xpay f.c.y.pos [d.calendar.x, d.calendar.next]

theorem entrance : b.Entry .emit (entry b a) :=
  House.entry_emit d.dusk.lawful d.dusk.storm d.dusk.ash.no_voice

theorem insert_price : Price (rate f) (insert b a) :=
  House.insert_price (fun k X s t => by
    rw [rate, d.matchups.chance]
    exact d.dusk.ash.ga (sky k) X (Insert.frame b ⟨s, t⟩))

end Showing

def met (b : House) (a : Fan.Ash b.active) (i j : Fin 4) : Voice :=
  fun z => a.wind.metric z.1 z.2 i j

def sheet (F : Sweep.Score) : Page := fun _ => F

abbrev field (U : TLine) (i j) := sheet (component U i j)

variable (b a f) in
abbrev standard (U : TLine) := ∀ i j, Broad b a f (bar f) (field U i j)

namespace Showing

variable (d : Showing b a f) {U : TLine}
include d

theorem base_entry : standard b a f (entry b a) :=
  fun i j => d.prior_in d.bar_fit ⟨_, _, d.dusk.ash.owns.met i j, d.met_spend, rfl⟩

theorem met_ingress (i j) : Lifts (met b a i j) ∧
    f.outside.Ingress f.c ((MI.basis ()).size * Fan.toll b.c) (met b a i j) :=
  d.hear (d.dusk.ash.owns.met i j) (d.afford (d.met_spend.trans d.bar_fit))

theorem met_paid (i j) : f.outside.Paid f.c (met b a i j) := by
  rw [d.matchups.outside, d.matchups.chance]
  exact d.dusk.ash.paid i j

section

variable [HullTheory] [FourierTheory]

theorem base_curtain {m} (mc : Curtain b f m) (h : standard b a f U) :
    standard b a f (b.blend m U) := by
  intro i j
  let M := sheet (mask m)
  let C := sheet fun z => ↑(m z.2) * b.ga z.2 i j
  have hM : Broad b a f 0 M := broad_wet mc.mask
  have hC : Broad b a f (bar f) C :=
    broad_wet ((mc.anchor i j).mon d.win d.bar_wall (Nat.zero_le _))
  have w : Broad b a f (bar f) (M * field U i j) := by
    simpa only [zero_add] using d.broad_mul (by rw [zero_add]; exact d.bar_fit) hM (h i j)
  have eq : field (b.blend m U) i j = field U i j + (C - M * field U i j) := by
    funext _ z
    rw [field, sheet, component, House.blend, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Algebra.smul_def, mul_sub]
    rfl
  rw [eq]
  exact Broad.stable.add (h i j) (Broad.stable.sub hC w)

theorem base_clean : standard b a f (clean b a) := by
  rw [clean, House.clean_blend]
  exact d.base_curtain d.masks.trim_ok d.base_entry

theorem base_set : standard b a f (placed b a) := by
  rw [placed, House.set_blend]
  exact d.base_curtain d.masks.seat_ok d.base_clean

theorem base_insert : standard b a f (insert b a) :=
  fun i j => Broad.stable.sub (d.base_clean i j) (d.base_set i j)

end

/-! ## Acoustic costs of the stock -/

variable {ℓ : f.register.Label} {u : K4} [FourierTheory]

omit d [FourierTheory] in
private theorem insert_at (b a i j k X) :
    component (insert b a) i j (k, X) = (↑(seat b X) : KC) •
      ((↑(trim b X) : KC) • (component (entry b a) i j (k, X) - b.ga X i j)) := by
  rw [component, insert, House.insert_apply,
    Matrix.smul_apply, Algebra.smul_def, Matrix.smul_apply, Algebra.smul_def]
  rfl

omit [FourierTheory] in
theorem insert_foot (i j) : Foot (hall f) (component (insert b a) i j) := by
  intro k X h
  change component (insert b a) i j (k, X) ≠ 0 at h
  rw [insert_at] at h
  apply d.masks.hall
  exact ⟨fun e => h (by rw [e]; simp), fun e => h (by rw [e]; simp)⟩

private theorem coeff_const (tix : f.road.Tickets ℓ) (ne : ℓ ≠ 0) (x : KC) :
    fourierCoeffZ (fun _ => x) (f.road.pairFreq ℓ) = 0 :=
  (fourierCoeffZ_const x (d.win.keyed.pair_int _)).trans <|
    ite_eq_right fun h => ne (d.win.keyed.inj tix (.zero _) (h.trans d.win.keyed.pair_zero.symm))

theorem note_insert (tix : f.road.Tickets ℓ) (ne : ℓ ≠ 0)
    (i j u t θ z) :
    note f (component (insert b a) i j) ℓ u t θ z =
      ↑(seat b (f.c.b.pocketChart u)) * (↑(trim b (f.c.b.pocketChart u)) *
        note f (component (entry b a) i j) ℓ u t θ z) := by
  simp only [note, Road.proj, Road.mode, Sweep.slice, Road.scroll, Road.point, insert_at]
  rw [fourierCoeffZ_smul, fourierCoeffZ_smul, fourierCoeffZ_sub, d.coeff_const tix ne, sub_zero]
  rfl

theorem placed_taxed (j) (i k) :
    Taxed f (j : RowID b f) (component (placed b a) i k) := by
  intro t ℓ u θ z tix hu hi zone
  by_cases e : ℓ = 0
  · rw [e]; exact .zero
  exfalso
  apply hi
  unfold Road.proj Road.mode
  refine Eq.trans ?_ (d.coeff_const tix e (b.ga (f.c.b.pocketChart u) i k))
  congr 1
  funext v
  have sit : (b.frame .emit).seat (f.road.c.b.pocketChart u) = 1 := d.masks.seated hu zone
  simp only [Sweep.slice, component, Road.scroll, Road.point, placed, House.set,
    sit, one_smul, sub_sub_cancel]

variable {i j : Fin 4} {t θ : K} {z : Sky}

theorem quote_entry (tix : f.road.Tickets ℓ) (hu : u ∈ f.c.box) (ne : ℓ ≠ 0)
    (hit : note f (component (entry b a) i j) ℓ u t θ z ≠ 0) :
    Price (wealth f (f.road.pay.cost ℓ))
      (note f (component (entry b a) i j) ℓ u t θ z) ∧
    ∃ v, ∃ n : ℤ, f.road.pay.cost ℓ = n.natAbs ∧ ℓ = imported f v n := by
  obtain ⟨l, s⟩ := d.met_ingress i j
  have only := d.import_only l s (d.met_spend.trans d.bar_wall)
  obtain ⟨v, n, nz, mn, rfl⟩ := (only t tix hu hit).resolve_left ne
  have cost : f.road.pay.cost (imported f v n) = n.natAbs :=
    (f.road.pay.cost_of_D rfl).trans (Register.Label.size_note ..)
  refine ⟨?_, v, n, cost, rfl⟩
  change Price _ (f.road.proj (Sweep.slice (keep (met b a i j)) _) _ _)
  rw [wealth, cost, max_eq_left (by omega), d.proj_imported l]
  exact d.met_paid i j n (mn.trans d.met_spend) nz _ hu z v

theorem insert_pays (tix : f.road.Tickets ℓ) (hu : u ∈ f.c.box)
    (hit : note f (component (insert b a) i j) ℓ u t θ z ≠ 0) (k) :
    f.road.Pays (f.road.pay.cost ℓ) (2 * f.c.singers * f.road.pay.cost ℓ) k ℓ (u 2) := by
  by_cases e : ℓ = 0
  · rw [e]; exact .zero
  rw [d.note_insert tix e] at hit
  obtain ⟨mid, out⟩ := d.masks.open_wire hu
    ⟨fun h => hit (by rw [h]; simp), fun h => hit (by rw [h]; simp)⟩
  obtain ⟨v, n, c, rfl⟩ := (d.quote_entry tix hu e
    (right_ne_zero_of_mul (right_ne_zero_of_mul hit))).2
  rw [c, mul_comm (2*_)]
  exact Road.pays_note _ _ le_rfl
    (fun _ _ => Nat.mul_le_mul_left _ (f.toll_le ..))
    (fun h => (mid h).elim) out (fun h => (mid (.inr h)).elim)

theorem tin (i j) : rest f (component (insert b a) i j) :=
  fun _ _ _ _ _ w h x => (d.insert_pays w h x 0).toDorm

omit d in
theorem note_price {W : Sweep.Score} {p}
    (lift : Lifts W) (price : Price p W) :
    Price p (note f W ℓ u t θ z) := by
  unfold note Road.proj Road.mode
  apply price_fourierCoeffZ
  swap; · exact fun _ _ => price _
  exact ((LiftsOn.const _).pair
    (((LiftsOn.const _).pair LiftsOn.id).post f.road.lifts_scroll)).post (lift_slice lift)

variable [HullTheory]

theorem quote_insert (tix : f.road.Tickets ℓ) (hu : u ∈ f.c.box)
    (i j t θ z) :
    Price (wealth f (f.road.pay.cost ℓ)) (note f (component (insert b a) i j) ℓ u t θ z) := by
  by_cases e : ℓ = 0
  · rw [e, wealth]
    rw [show f.road.pay.cost 0 = 0 by simp, max_eq_right (Nat.zero_le _), Nat.cast_one, mul_one]
    exact note_price ((d.base_insert i j).lifts ()) (fun _ => d.insert_price _ _ i j)
  rw [d.note_insert tix e]
  have entry : Price (wealth f (f.road.pay.cost ℓ))
      (note f (component (entry b a) i j) ℓ u t θ z) := by
    by_cases n : note f (component (entry b a) i j) ℓ u t θ z = 0
    · rw [n]; exact Price.zero
    · exact (d.quote_entry tix hu e n).1
  let X := f.c.b.pocketChart u
  have s : Price 0 (seat b X) := (b.frame .emit).seatX_price _
  have g : Price 0 (trim b X) := (b.frame .emit).trimX_price _
  simpa only [zero_add] using s.ofK.mul (g.ofK.mul entry)

/-! ## Issue -/

theorem stock_placed : Taped (slip b a f) (row b f .stat) (placed b a) :=
  fun i j => ⟨(reset b f _).symm ▸ d.base_set i j, d.placed_taxed _ i j⟩

theorem stock_insert : Taped (shelf b a f) (tick (bar f)) (insert b a) :=
  fun i j => ⟨(tick_size (bar f)).symm ▸ d.base_insert i j, d.tin i j⟩

variable [IntegrationTheory]

theorem stock_flat : Taped (slip b a f) (row b f .stat) (b.flat .emit (entry b a)) :=
  Taped.sub (d.deck.sound.stable (d.row_fit .stat)) d.stock_placed fun i j => by
    apply d.free (d.row_fit .stat)
    simpa using! d.toDock.bank.sound.signal
      (d.equipped.blank_cue (d.dusk.lawful.valid.blank.venue_cue i j))

theorem hook : Hook (b.frame .emit) (slip b a f) :=
  d.free (by simp) (broad_wet d.masks.hook_ok)

theorem store : Store b a f (shelf b a f) where
  bank := d.toParade.bank
  hook := by
    have h := d.broad d.hook
    rwa [payload_zero, tick_zero] at h
  bed := by
    have s : Taped (shelf b a f) (tick (payload (row b f .stat))) (placed b a) :=
      fun i j => d.broad (d.stock_placed i j)
    rw [reset] at s
    have fee : houseSize b = bar f := by rw [bar, d.matchups.chance]
    rw [fee, show clean b a = placed b a + insert b a by exact (add_sub_cancel ..).symm]
    exact s.add (Mint.stable _) d.stock_insert
  stock_air := d.air
  patch _ := d.shelve

variable {g : Interval f → TLine} (h : Channels f (insert b a) g)

variable (b a f) in
def slate (g : Interval f → TLine) : Slipway b f :=
  b.sheet .emit (entry b a) .stat Token.income g (cost b f) (slip b a f)

theorem issue (g) : b.Issue .emit (entry b a) (slate b a f g) where
  entry := d.entrance
  budget := budget d.dusk.lawful.valid.blank
  small := d.small
  warm _ := d.calendar.bill_cool ..
  bills _ := d.bills rfl
  deck := d.deck
  hook := d.hook
  static := d.stock_flat

include h

omit [IntegrationTheory] in
theorem expense (n) : b.Expense .emit (.income n) (g n) (slate b a f g) where
  symm := (h.channel n).symm
  real := (h.channel n).real
  sync := (show f.c.emit = b.frame .emit by rw [d.matchups.chance]; rfl) ▸ (h.channel n).sync
  width := by
    have w := d.tuner.width (h.channel n)
    rwa [d.matchups.chance] at w
  price := by
    apply Price.mono _ (d.thick n)
    apply d.tuner.price (h.channel n)
    intro ℓ u tix hu i j t θ z
    rw [h.tuned n tix hu]
    split
    · next e =>
        simpa only [e] using d.quote_insert tix hu i j t θ z
    · exact Price.zero
  taped := by
    intro i j
    change slip _ _ _ (row b f (.income n)) (field (g n) i j)
    constructor
    · rw [reset]
      exact broad_wet ⟨(h.channel n).weft i j, fun k _ y => ((h.channel n).foot i j k y).1⟩
    · intro t ℓ u θ z tix hu hit _
      change note f (component (g n) i j) ℓ u t θ z ≠ 0 at hit
      rw [h.tuned n tix hu] at hit
      split at hit
      · next e =>
          rw [row, letters_token, load_token]
          exact (d.insert_pays tix hu hit _).mono e.le (Nat.mul_le_mul_left _ e.le) le_rfl
      · contradiction

omit d [IntegrationTheory] [HullTheory] [FourierTheory] in
theorem base : b.Sheet .emit (entry b a) Token.income g (slate b a f g) :=
  ⟨fun _ _ => Token.income.inj, fun _ => nofun, h.sum, rfl⟩

theorem profile : Profile b a f (slate b a f g) where
  stat := rfl
  cost := rfl
  quiet := (base h).cases (P := fun _ => QuietKeys)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun n => (h.channel n).quiet) (fun _ _ _ _ _ _ => rfl)
  basis_stat := (base h).static
  basis_other := (base h).other
  admit _ := d.admit
  air := d.profile_air

variable [ElemTheory] [RawTheory]

theorem stores : Stores b a f (slate b a f g) (shelf b a f) where
  toStore := d.store
  toProfile := d.profile h
  plan := (base h).plan d.dusk.lawful (d.issue g) (d.expense h)
  broad _ := d.broad

omit h

omit [RawTheory] in
theorem tunable : Tunable f (insert b a) := by
  have l := d.dusk.lawful
  have c := l.clean_bed d.entrance.toBed
  have s := l.set_bed d.entrance.toBed
  exact {
    symm := c.symm.sub s.symm
    real := c.real.sub s.real
    sync := by rw [d.matchups.chance]; exact c.sync.sub s.sync
    quiet := fun _ _ _ _ _ => rfl
    weft := fun i j => d.broad_weft d.bar_fit (d.base_insert i j)
    foot := d.insert_foot }

theorem stock : ∃ q P, Stores b a f q P :=
  (d.tuner.split d.tunable).elim fun _ s => ⟨_, _, d.stores s⟩

end Showing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Taper
