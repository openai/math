module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Gateway.WaveHymnal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WavePacket

/-!
# Testing packets by scrolling

Through the spectral box, it suffices to test a packet at each
point by scrolling the passive and axial angles. We can apply the
pointwise calculation laws of Spectra to these harmonic signatures.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

namespace Road

variable (r : Road)

/-- A two-variable torus observable on rolling through a point. -/
def loop (f : Song) (θ : K) (a : Sky) (u : K4) (t : Pair) :=
  f (r.scroll (r.point θ a u) t)

/-- A pocket Tuning. -/
def pitch (a : Sky) (u : K4) : r.Tuning :=
  fun ℓ => r.phase ℓ a u

theorem scroll_zero (z) : r.scroll z 0 = z := by
  simp [scroll]

theorem scroll_scroll (z t s) : r.scroll (r.scroll z t) s = r.scroll z (t + s) := by
  simp only [scroll, Prod.snd_add, Prod.fst_add, mul_add, add_assoc, Pi.single_add]

theorem scroll_point (θ a u t) : r.scroll (r.point θ a u) t =
    r.point (θ + r.key.period * t.2) (a + Pi.single 1 (2*K.pi*t.1)) u := rfl

theorem lifts_scroll : Lifts (Function.uncurry r.scroll) := by
  open ZoomCalc.LiftsOn in
    have l : Lifts fun z : Point × Pair =>
        (Pi.single 1 (2*K.pi*z.2.1) : Sky) := by
      apply pi; intro i; simp only [Pi.single_apply]
      split
      · exact (LiftsOn.const _).mul LiftsOn.id.snd.fst
      · exact .const _
    exact (LiftsOn.id.fst.fst.add ((LiftsOn.const _).mul LiftsOn.id.snd.snd)).pair
      ((LiftsOn.id.fst.snd.fst.add l).pair LiftsOn.id.fst.snd.snd)

theorem lifts_loop {f : Song} (h : Lifts f) (θ a u) : Lifts (r.loop f θ a u) :=
  ((((LiftsOn.const _).pair LiftsOn.id).post r.lifts_scroll).post h)

variable (f : Song)

theorem loop_zero (θ a u) :
    r.loop f θ a u 0 = f (r.point θ a u) := by rw [loop, scroll_zero]

theorem proj_point (ℓ θ a u) :
    r.proj f ℓ (r.point θ a u) = r.chime (r.loop f θ a u) ℓ := rfl

theorem env_point (ℓ θ a u) :
    r.env f ℓ θ (a, u) = r.sound (r.pitch a u) (r.loop f θ a u) ℓ := rfl

theorem proj_env (ℓ θ a u) :
    r.proj f ℓ (r.point θ a u) =
      KC.phase (r.phase ℓ a u) * r.env f ℓ θ (a, u) := by
  rw [proj_point, env_point, chime_sound (r.pitch a u) ℓ]
  rfl

theorem Sings.of_loop {n}
    (h : ∀ ⦃u⦄, u ∈ r.c.box → ∀ θ a, r.Hums n (r.c.place a u) (r.loop f θ a u))
    (hol : ∀ ⦃ℓ u⦄, r.Tickets ℓ → u ∈ r.c.box → ∀ θ a,
      Hol (r.env f ℓ θ) ((r.width .regular u).slab a u))
    (deck : ∀ ⦃ℓ u s⦄, r.Tickets ℓ → u ∈ r.c.box → r.Deck s → ∀ θ a,
      r.env f ℓ θ (a+s, u) = r.env f ℓ θ (a, u)) :
    r.Sings n f where
  period hu θ a t ht := by
    have e := (h hu θ a).period 0 t ht
    rw [zero_add, loop_zero] at e
    exact e
  spectrum hu hk hm := (h hu _ _).spectrum hk hm
  hol h := hol h
  deck h := deck h

variable {r f} {m n : ℕ} {u : K4}

/-- Lifting packet through the spectral box. -/
structure Hears (r : Road) (n : ℕ) (f : Song) : Prop where
  sings : r.Sings n f
  lifts : Lifts f

theorem Hears.loop (h : r.Hears n f) (hu : u ∈ r.c.box) (θ a) :
    r.Hums n (r.c.place a u) (r.loop f θ a u) where
  lifts := r.lifts_loop h.lifts ..
  period t s hs := by
    rw [Road.loop, Road.loop, ← scroll_scroll, scroll_point]
    exact h.sings.period hu _ _ _ hs
  spectrum _ hk hm := h.sings.spectrum hu hk hm

variable [FourierTheory]

theorem Hears.expand (h : r.Hears n f) (hu : u ∈ r.c.box) (θ a)
    (ch : r.Chamber (r.c.place a u)) (hn : n ≤ r.c.wall) :
    f (r.point θ a u) =
      ∑ ℓ ∈ r.roll (r.c.place a u), r.proj f ℓ (r.point θ a u) :=
  (r.loop_zero ..).symm.trans ((h.loop hu θ a).expand_zero ch hn)

end Road

namespace Gateway.Won

variable [FourierTheory] {f : Gateway}

/-- Lifting projection even off the box. -/
theorem lifts_proj (w : f.Won) {g : Road.Song} (lift : Lifts g) :
    Lifts (Function.uncurry (f.road.proj g)) := by
  exact liftsOn_fourierCoeffZ (f := fun (z : _ × _) t => g (f.road.scroll z.2 t))
    (((LiftsOn.id.fst.snd.pair LiftsOn.id.snd).post f.road.lifts_scroll).post lift)
    (LiftsOn.id.fst.post w.pairs)

end Gateway.Won

namespace Wave
variable {f : Gateway}

open Sweep

omit [Request] [Design] [Forecast] in
theorem lift_pack : Lifts fun z : K × K × Sky => pack z.1 z.2.1 z.2.2 := by
  apply LiftsOn.pi
  rintro (i|i)
  · exact LiftsOn.id.snd.snd.apply i
  · fin_cases i
    · exact LiftsOn.id.snd.fst
    · exact LiftsOn.id.fst

omit [Request] [Design] [Forecast] in
theorem lift_slice {F : Sweep.Score} (h : Lifts F) :
    Lifts (Function.uncurry (slice F)) :=
  ((((LiftsOn.id.fst.pair
    (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.fst)).post lift_pack).pair
    LiftsOn.id.snd.snd.snd).post h)

theorem Weft.hears {n F} (h : Weft f n F) (t) :
    f.road.Hears n (slice F t) :=
  ⟨h.sings t, ((LiftsOn.const t).pair LiftsOn.id).post (lift_slice h.lifts)⟩

variable [FourierTheory]

theorem Weft.proj_lifts {n F} (h : Weft f n F) (w : f.Won) :
    Lifts (fun z : _ × _ × _ => f.road.proj (slice F z.1) z.2.1 z.2.2) := by
  refine liftsOn_fourierCoeffZ (f := fun (z : _ × _ × _) t =>
    slice F z.1 (f.road.scroll z.2.2 t)) ?_ (LiftsOn.id.snd.fst.post w.pairs)
  exact (LiftsOn.id.fst.fst.pair
    ((LiftsOn.id.fst.snd.snd.pair LiftsOn.id.snd).post f.road.lifts_scroll)).post
    (lift_slice h.lifts)

theorem Weft.proj_ctrl {n F} (h : Weft f n F) (k : f.road.Keyed)
    {u} (hu : u ∈ f.c.box) (t θ a ℓ) :
    Hol (fun t' => f.road.proj (slice F t') ℓ (f.road.point θ a u)) (disc 0 t) := by
  intro b hb hd
  have g (t) := (h.hears (b t)).loop hu θ a
  exact (arc_iff_fourierCoeffZ (f := fun t => f.road.loop (slice F (b t)) θ a u)
    (fun _ _ => (g _).lifts)
    (fun _ _ => (g _).period)).mp (fun _ => h.ctrl _ _ _ _ hb hd)
    _ (k.pair_int ℓ)

end Wave

namespace Road

variable [FourierTheory] {r : Road} {f : Song} {n : ℕ}

theorem Hears.proj_theta (h : r.Hears n f) (k : r.Keyed)
    {u} (hu : u ∈ r.c.box) (θ a ℓ) :
    r.proj f ℓ (r.point θ a u) =
      KC.phase (r.stamp ℓ * θ) * r.proj f ℓ (r.point 0 a u) := by
  let t : Pair := (0, θ / r.key.period)
  have e := (lt_of_lt_of_le zero_lt_one k.key.period).ne'
  have eq : r.scroll (r.point 0 a u) t = r.point θ a u := by
    simp [scroll_point, t, mul_div_cancel₀ _ e]
  have g : r.loop f θ a u = fun x => r.loop f 0 a u (x+t) := by
    funext x
    rw [Road.loop, Road.loop, add_comm x, ← scroll_scroll, eq]
  rw [proj_point, proj_point, g, (h.loop hu 0 a).chime_translate k]
  change KC.phase (2*K.pi*pairZ (r.pairFreq ℓ) t) * _ = _
  have : 2*K.pi*pairZ (r.pairFreq ℓ) t = r.stamp ℓ * θ := by
    simp [t, pairZ_prod, pairFreq, stamp]
    ring
  rw [this]

end Road

/-! ## Hull stability -/

open Hull
namespace Road

variable [HullTheory] [IntegrationTheory] (r : Road) {β : Type}

theorem mode_normal (Γ) : IsNormal (fun (f : β → Song) b => r.mode (f b) Γ) := by
  have g := normal_kernel (β := β) unitZ id
    (k := fun _ _ t => waveZ (-Γ) t)
    (u := fun _ z t => r.scroll z t)
  unfold mode
  simp only [ fourierCoeffZ_apply, smul_eq_mul]
  apply g
  · intro c
    simp only [waveZ, pairZ_prod, pairZ_k]
    exact (((LiftsOn.const _).mul LiftsOn.id.snd.fst).add
      ((LiftsOn.const _).mul LiftsOn.id.snd.snd)).wave
  · intro c
    exact r.lifts_scroll.mono (Set.subset_univ _)

variable {r} {Q : (β → Song) → Prop} {b : β} {f : β → Song}

theorem mode_witness (hf : Hull Q f) {Γ z} (h : r.mode (f b) Γ z ≠ 0) :
    ∃ g, Q g ∧ Good g ∧ r.mode (g b) Γ z ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h (hf.mapElim (stable_zeroAt b z) (r.mode_normal Γ) fun g hg gg =>
    ⟨(r.mode_normal Γ).good gg, hn g hg gg⟩).2

theorem extra_hull (hf : Hull Q f) {P} (h : ∀ g, Q g → Good g → r.Extra P (g b)) :
    r.Extra P (f b) := by
  intro _ _ _ _ tk bx nz
  obtain ⟨g, hg, gg, e⟩ := mode_witness hf nz
  exact h g hg gg tk bx e

private def padded (r : Road) (f : Song) (ℓ : r.r.Label) (θ : K)
    (z : (Sky × K4) × K4) :=
  KC.phase (-r.phase ℓ z.1.1 z.1.2) * r.proj f ℓ (θ, z.1.1, z.2)

/-- Minimal regularity needed for hull stability. -/
structure Standing (r : Road) : Prop where
  phase (ℓ) : Lifts (Function.uncurry (r.phase ℓ))
  chart {u} : u ∈ r.c.box → ∀ a,
    Hol (fun z => r.c.b.pocketChart z.2) ((r.width .regular u).slab a u)

private theorem padded_normal (s : Standing r) (ℓ θ) :
    IsNormal (fun f : β → Song => fun b => r.padded (f b) ℓ θ) := by
  have m := r.mode_normal (β := β) (r.pairFreq ℓ)
  have p := normal_pull (β := β) id
    (u := fun _ (z : (Sky × K4) × K4) => (θ, z.1.1, z.2))
    fun _ => (LiftsOn.const θ).pair (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
  have w := normal_mul (β := β) (g := fun _ (z : (Sky × K4) × K4) =>
    KC.phase (-r.phase ℓ z.1.1 z.1.2))
    fun _ => (LiftsOn.id.fst.post (s.phase ℓ)).neg.phase
  exact w.seq (p.seq m)

theorem sings_hull {n} (s : Standing r) (hf : Hull Q f)
    (h : ∀ g, Q g → Good g → r.Sings n (g b)) :
    r.Sings n (f b) where
  period hu θ a t ht :=
    (hf.elim (stable_eqAt b _ b _) fun g hg gg =>
      ⟨gg, (h g hg gg).period hu θ a t ht⟩).2
  spectrum hu hk en := by
    obtain ⟨g, hg, gg, e⟩ := mode_witness hf en
    exact (h g hg gg).spectrum hu hk e
  hol {ℓ u} tk hu θ a _ ha hd := by
    have p := padded_normal (β := β) s ℓ θ
    exact (hf.mapElim (stable_arc b (ha.pair (s.chart hu a ha hd))) p fun g hg gg =>
      ⟨p.good gg, (h g hg gg).hol tk hu θ a ha hd⟩).2
  deck {ℓ u t} tk hu d θ a := by
    have p := padded_normal (β := β) s ℓ θ
    exact (hf.mapElim
      (stable_eqAt b ((a+t, u), _) b ((a, u), _)) p fun g hg gg =>
        ⟨p.good gg, (h g hg gg).deck tk hu d θ a⟩).2

end Road

namespace Wave

variable [HullTheory] {f : Gateway} {β : Type} {Q : (β → Sweep.Score) → Prop}
  {b : β} {F : β → Sweep.Score}

omit [Request] [Design] [Forecast] in
theorem slice_hull (hf : Hull Q F) (t) :
    Hull (fun G => ∃ H, Q H ∧ Good H ∧ (fun b => Sweep.slice (H b) t) = G)
      (fun b => Sweep.slice (F b) t) := by
  have k := normal_pull (β := β) id
    (u := fun _ (z : Road.Point) => (pack t z.1 z.2.1, z.2.2)) fun _ =>
      (((LiftsOn.const _).pair (LiftsOn.id.fst.pair LiftsOn.id.snd.fst)).post lift_pack).pair
        LiftsOn.id.snd.snd
  exact hf.map k fun H h g => Hull.mem ⟨_, h, g, rfl⟩ (k.good g)

variable [IntegrationTheory]

theorem extra_hull (hf : Hull Q F) (t) {P}
    (h : ∀ H, Q H → Good H → f.road.Extra P (Sweep.slice (H b) t)) :
    f.road.Extra P (Sweep.slice (F b) t) := by
  refine Road.extra_hull (b := b) (slice_hull hf t) ?_
  rintro _ ⟨_, e, g, rfl⟩ _
  exact h _ e g

omit [Request] [Design] [Forecast] [HullTheory] [IntegrationTheory] in
theorem arc_pack {t θ a} (ht : Arc t) (hθ : Arc θ) (ha : Arc a) :
    Arc (fun s => pack (t s) (θ s) (a s)) := by
  rintro (i|i)
  · exact ha.apply i
  · fin_cases i
    · exact hθ
    · exact ht

theorem weft_hull {n} (s : f.road.Standing) (hf : Hull Q F)
    (h : ∀ H, Q H → Good H → Weft f n (H b)) :
    Weft f n (F b) where
  lifts := hf.good b
  sings t := by
    refine Road.sings_hull (b := b) s (slice_hull hf t) ?_
    rintro _ ⟨_, e, g, rfl⟩ _
    exact (h _ e g).sings _
  ctrl t θ a X _ ha hd :=
    (hf.elim (stable_arc b ((arc_pack ha (.const _) (.const _)).pair (.const _)))
      fun H e g => ⟨g, (h H e g).ctrl t θ a X ha hd⟩).2
  theta t θ a X _ ha hd :=
    (hf.elim (stable_arc b ((arc_pack (.const _) ha (.const _)).pair (.const _)))
      fun H e g => ⟨g, (h H e g).theta t θ a X ha hd⟩).2

end Wave

/-! ## Product -/

namespace Road

variable {r : Road} {f : Song} {m : ℕ} {u : K4}

/-- Stability of stages across a spectral slab. -/
structure Hall (r : Road) : Prop where
  box {u a z} : u ∈ r.c.box → z ∈ (r.width .regular u).slab a u → z.2 ∈ r.c.box
  active {u a z m ℓ} :
    u ∈ r.c.box → z ∈ (r.width .regular u).slab a u → m ≤ r.c.wall →
    r.Active m ℓ z.1 z.2 → r.Active m ℓ a u

theorem Hears.envelopes (h : r.Hears m f) (v : r.Hall)
    (hu : u ∈ r.c.box) (hm : m ≤ r.c.wall) (θ a) :
    r.Envelopes m (r.c.place a u) ((r.width .regular u).slab a u)
      (Function.uncurry r.pitch) (fun z => r.loop f θ z.1 z.2) where
  hums z hz :=
    let e := h.loop (v.box hu hz) θ z.1
    { lifts := e.lifts
      period := e.period
      spectrum := fun _ k en =>
        let ⟨_, p, g⟩ := e.spectrum k en
        ⟨_, v.active hu hz hm p, g⟩ }
  hol _ tk := h.sings.hol tk hu θ a

theorem pitch_additive (r : Road) (a u) : (r.pitch a u).Additive :=
  fun _ _ => r.phase_add ..

theorem Hears.offdeck (h : r.Hears m f) (k : r.Keyed)
    (hu : u ∈ r.c.box) (hm : m ≤ r.c.wall) (θ a) {s} (d : r.Deck s) :
    r.Hums m (r.c.place a u) (r.loop f θ (a+s) u) where
  lifts := (h.loop hu θ (a+s)).lifts
  period := (h.loop hu θ (a+s)).period
  spectrum _ hi hp := by
    obtain ⟨ℓ, v, rfl⟩ := (h.loop hu θ (a+s)).spectrum hi hp
    have tk := v.toAllowed.mono hm
    refine ⟨ℓ, (h.loop hu θ a).plays k hm tk ?_, rfl⟩
    change r.proj _ _ (r.point θ a u) ≠ 0
    rw [proj_env, ← h.sings.deck tk hu d θ a]
    exact mul_ne_zero (KC.phase_ne_zero _) (mul_ne_zero (KC.phase_ne_zero _) hp)

end Road

namespace Gateway.Won

variable {f : Gateway} (w : f.Won) {m n : ℕ}

include w

theorem pitch_change (a u τ) :
    f.road.pitch a u (f.road.pay.change τ) =
      f.road.space (f.road.pay.change τ) (tailXY u) := by
  rw [Road.pitch, w.phase_change, Gateway.ripple]
  simp [tailXY]

theorem pitch_beat [ElemTheory] (v : f.c.Valid) (hm : m+n ≤ f.c.wall)
    {a u i j} (hi : f.road.Active m i a u) (hj : f.road.Active n j a u) :
    Hol (fun z => f.road.beat (f.road.pitch z.1 z.2) i j)
      ((f.road.width .regular u).slab a u) := by
  refine Road.Tuning.beat_hol (p := f.c.place a u)
    (fun _ => f.road.pitch_additive _ _) hi hj fun τ mt => ?_
  simp only [w.pitch_change]
  have c : f.Cross τ (tailXY u) := w.cross hm mt
  have d := (hol_phase _).comp (w.hol_change (w := .regular) c)
    fun _ => w.small_change v c
  refine d.comp ((Hol.id.snd.apply 2).pair (Hol.id.snd.apply 3)) fun z hz => ?_
  exact Road.tail_cell hz.2

variable [FourierTheory] {g g' : Road.Song}

theorem pitch_deck {u} (hg : f.road.Hears m g) (hg' : f.road.Hears n g')
    (hm : m+n ≤ f.c.wall) (hu : u ∈ f.c.box)
    (θ a) {s ℓ} (d : f.road.Deck s) (tk : f.road.Tickets ℓ) :
    f.road.env (g*g') ℓ θ (a+s, u) = f.road.env (g*g') ℓ θ (a, u) := by
  have m1 : m ≤ f.road.c.wall := (Nat.le_add_right ..).trans hm
  have n1 : n ≤ f.road.c.wall := (Nat.le_add_left ..).trans hm
  refine Road.Hums.sound_product_eq (LinearMap.mul KC KC)
    (hg.offdeck w.keyed hu m1 θ a d) (hg'.offdeck w.keyed hu n1 θ a d)
    (w.chamber _) hm tk
    (hg.loop hu θ a) (hg'.loop hu θ a)
    (t := f.road.pitch (a+s) u) (t' := f.road.pitch a u)
    (fun _ h => hg.sings.deck h hu d θ a)
    (fun _ h => hg'.sings.deck h hu d θ a) fun i j hi hj => ?_
  refine Road.Tuning.beat_eq (f.road.pitch_additive _ _) (f.road.pitch_additive _ _)
    hi hj fun _ _ => ?_
  simp only [w.pitch_change]

end Gateway.Won

namespace Road

variable [FourierTheory] {m n : ℕ} {g g' : Song}

theorem Hears.mul [ElemTheory] {f : Gateway}
    (hg : f.road.Hears m g) (hg' : f.road.Hears n g')
    (v : f.c.Valid) (w : f.Won) (s : f.road.Hall) (hm : m+n ≤ f.c.wall) :
    f.road.Hears (m+n) (g*g') where
  lifts := hg.lifts.mul hg'.lifts
  sings := by
    refine Sings.of_loop _ _
      (fun _ hu θ a => (hg.loop hu θ a).product (LinearMap.mul KC KC)
        (hg'.loop hu θ a) (w.chamber _) hm)
      (fun _ _ tk hu θ a => ?_) (fun _ _ _ tk hu d θ a => w.pitch_deck hg hg' hm hu θ a d tk)
    exact ((hg.envelopes s hu ((Nat.le_add_right ..).trans hm) θ a).product
      (LinearMap.mul KC KC)
      (hg'.envelopes s hu ((Nat.le_add_left ..).trans hm) θ a)
      (w.chamber _) hm fun _ _ => w.pitch_beat v hm).hol _ tk

variable {r : Road}

theorem Hears.of_proj_mul_ne (hg : r.Hears m g) (hg' : r.Hears n g')
    (hm : m+n ≤ r.c.wall) {u a θ ℓ} (c : r.Chamber (r.c.place a u))
    (hu : u ∈ r.c.box) (tk : r.Tickets ℓ)
    (ne : r.proj (g*g') ℓ (r.point θ a u) ≠ 0) :
    ∃ i j, r.Active m i a u ∧ r.Active n j a u ∧ r.pay.see (i+j) = ℓ ∧
      r.proj g i (r.point θ a u) ≠ 0 ∧ r.proj g' j (r.point θ a u) ≠ 0 := by
  have e := (hg.loop hu θ a).convolution (LinearMap.mul KC KC) (hg'.loop hu θ a) c hm tk
  obtain ⟨i, hi, ni⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.symm.trans_ne ne)
  obtain ⟨j, hj, nj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ni
  split at nj
  · rename_i see
    have n1 := left_ne_zero_of_mul nj
    have n2 := right_ne_zero_of_mul nj
    exact ⟨i, j, (hg.loop hu θ a).plays c.toKeyed (by omega) (c.tickets hi) n1,
      (hg'.loop hu θ a).plays c.toKeyed (by omega) (c.tickets hj) n2, see, n1, n2⟩
  · contradiction

end Road

/-! ## Conjugation -/

open scoped ComplexConjugate

omit [Request] [Design] [Forecast] in
private theorem arc_star {f : K → KC} (h : Arc f) :
    Arc (fun t => conj (f t)) :=
  ⟨by simpa using h.1, by simpa using h.2.neg⟩

namespace Road

variable {r : Road}

theorem mode_star (r : Road) (g : Song) (Γ) (z) :
    r.mode (star g) Γ z = conj (r.mode g (-Γ) z) := by
  rw [mode, mode, conj_fourierCoeffZ, neg_neg]
  rfl

theorem Keyed.proj_star (k : r.Keyed) (g : Song) (ℓ z) :
    r.proj (star g) ℓ z = conj (r.proj g (-ℓ) z) := by
  rw [proj, proj, mode_star, k.pair_neg]

theorem Keyed.env_star (k : r.Keyed) (g : Song) (ℓ θ) :
    r.env (star g) ℓ θ = fun z => conj (r.env g (-ℓ) θ z) := by
  funext z
  rw [env, env, k.proj_star, map_mul, phase_neg, neg_neg, KC.conj_phase]

variable {g : Song} {n : ℕ}

theorem Sings.star (h : r.Sings n g) (k : r.Keyed) : r.Sings n (star g) where
  period hu θ a t ht := congrArg conj (h.period hu θ a t ht)
  spectrum hu hi hz := by
    rw [mode_star] at hz
    obtain ⟨ℓ, e, f⟩ := h.spectrum hu hi.neg (fun m => hz (by rw [m, map_zero]))
    exact ⟨-ℓ, e.neg, by rw [k.pair_neg, f, neg_neg]⟩
  hol tk hu θ a := by
    rw [k.env_star]
    exact fun _ ha hd => arc_star (h.hol tk.neg hu θ a ha hd)
  deck tk hu d θ a := by rw [k.env_star]; exact congrArg conj (h.deck tk.neg hu d θ a)

theorem Extra.star {P} (h : r.Extra P g) (k : r.Keyed)
    (inv : ∀ ℓ a u, P (-ℓ) a u → P ℓ a u) : r.Extra P (star g) := by
  intro ℓ _ _ _ tk hu hz
  rw [k.proj_star] at hz
  exact inv _ _ _ (h tk.neg hu (fun m => hz (by rw [m, map_zero])))

end Road

namespace Wave
variable {f : Gateway} {m n : ℕ} {G G' : Sweep.Score}

theorem Weft.star (h : Weft f n G) (k : f.road.Keyed) : Weft f n (star G) where
  lifts := h.lifts.conj
  sings t := (h.sings t).star k
  ctrl t θ a X _ ha hd := arc_star (h.ctrl t θ a X ha hd)
  theta t θ a X _ ha hd := arc_star (h.theta t θ a X ha hd)

theorem Weft.mul [FourierTheory] [ElemTheory] (h : Weft f m G) (h' : Weft f n G')
    (v : f.c.Valid) (w : f.Won) (s : f.road.Hall) (hm : m+n ≤ f.c.wall) :
    Weft f (m+n) (G*G') where
  lifts := h.lifts.mul h'.lifts
  sings t := ((h.hears t).mul (h'.hears t) v w s hm).sings
  ctrl t θ a X := (h.ctrl t θ a X).mul (h'.ctrl ..)
  theta t θ a X := (h.theta t θ a X).mul (h'.theta ..)

theorem Patch.star (h : Patch f n G) (k : f.road.Keyed) : Patch f n (star G) where
  toWeft := h.toWeft.star k
  dorm t := (h.dorm t).star k (fun _ _ _ e => by simpa using e.neg)
  fresh i _ e := h.fresh i (fun m => e ((congrArg conj m).trans (map_zero _)))

end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
