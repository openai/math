module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveBench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutRadar

/-!
# Hymn book of an emission gateway

The layout and kinematic laws give a stable choir, in which all
spectral calculations in the solver can be performed without loss,
even for very many stations and carriers and for holomorphic
calculations. We record:

* chambers (pointwise finite label support) and catalog (lifting of sums);
* frequencies, deck periods, beats;
* widths for envelopes and modulated fields;
* the central bench used in ledger comparisons.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Gateway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

open scoped ZoomCalc.Tablet
open J

section
namespace Won
variable {f : Gateway} (h : f.Won)
include h

theorem chamber (p) : f.road.Chamber p where
  toKeyed := h.keyed
  braid := h.braided _ _ _
  finite := Road.finite_live h.bound (h.braided _ _ _) (h.sparse _ _ _ le_rfl)

section

open Function

variable [GenericTheory] {A B V S : Type} [Reps A B]
  [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V] [Reps V S]
  [AddCommGroup S] [Module ℝ S] [RepsCart V S]
  {U : Set A}

/-- Catalog: summation over all labels at a point, using only joint
lifting within the allowed labels. The support can vary with the
point, as can even the number of live labels. -/
theorem lift_catalog {G : A → Subtype f.road.Tickets → V}
    (g : LiftsOn (uncurry G) (U ×ˢ Set.univ))
    (finite : ∀ a ∈ U, HasFiniteSupport (G a)) :
    LiftsOn (fun a => ∑ᶠ ℓ, G a ℓ) U := by
  have : Tabular (Subtype f.road.Tickets) := h.pay.tabular _
  refine g.tabIntOn.congr fun a ha => ?_
  have b : (support (G a)).Finite := finite a ha
  rw [finsum_eq_sum _ b]
  exact tabInt_finset _ fun _ h => notMem_support.mp (b.mem_toFinset.not.mp h)

variable {G : A → f.register.Label → V}

theorem lift_sumOn
    (g : LiftsOn (uncurry G) (U ×ˢ {ℓ | f.road.Tickets ℓ}))
    (finite : ∀ a ∈ U, HasFiniteSupport (G a))
    (ok : ∀ a ∈ U, ∀ ℓ, G a ℓ ≠ 0 → f.road.Tickets ℓ) :
    LiftsOn (fun a => ∑ᶠ ℓ, G a ℓ) U := by
  refine (h.lift_catalog (G := fun a i => G a i.1) (g.comp
    (LiftsOn.id.fst.pair LiftsOn.id.snd.val) fun x hx => ⟨hx.1, x.2.2⟩) fun a ha =>
      (Set.Finite.preimage Subtype.val_injective.injOn (finite a ha))).congr fun a ha => ?_
  refine (finsum_subtype_eq_finsum_cond (f := G a) f.road.Tickets).trans ?_
  apply finsum_congr
  intro ℓ
  by_cases z : G a ℓ = 0
  · simp [z]
  · simp [ok a ha ℓ z]

theorem lift_sum
    (g : LiftsOn (uncurry G) (Set.univ ×ˢ {ℓ | f.road.Tickets ℓ}))
    (finite : ∀ a, HasFiniteSupport (G a))
    (ok : ∀ a ℓ, G a ℓ ≠ 0 → f.road.Tickets ℓ) :
    Lifts (fun a => ∑ᶠ ℓ, G a ℓ) :=
  h.lift_sumOn g (fun a _ => finite a) fun a _ => ok a

end

/-! ### Frequencies -/

open ZoomCalc.LiftsOn renaming id → lid

theorem lift_freq : Lifts f.road.freq :=
  Score.Portable.read (s := f.road.freqS)
    ⟨(LiftsOn.const 0).congr fun i _ => (h.rays i).freq.symm, h.orchestra.freq, h.nails.freq⟩

theorem lift_tone : Lifts f.road.tone :=
  Score.Portable.read (s := f.road.toneS) ⟨h.travel.tone, h.orchestra.tone, h.nails.tone⟩

theorem lift_hash : Lifts f.road.hash :=
  h.keyed.key.hash_lifts h.pay

theorem pairs : Lifts f.road.pairFreq :=
  h.lift_freq.pair h.lift_hash

theorem lift_stamp : Lifts f.road.stamp := by
  unfold Road.stamp; simp only [div_eq_mul_inv]
  exact ((LiftsOn.const _).mul h.lift_hash).mul (LiftsOn.const _)

theorem lift_space : Lifts (Function.uncurry f.road.space) :=
  by
    apply LiftsOn.label_read (s := fun a => f.road.spaceS a.2) (ℓ := Prod.fst) lid.fst
    · exact (lid.snd.pair lid.fst.snd).post h.travel.space
    · exact (lid.snd.pair lid.fst.snd).post h.orchestra.space
    · exact (lid.snd.pair lid.fst.snd).post h.nails.space

theorem arg : Lifts (Function.uncurry f.road.arg) :=
  ((((lid.fst.post h.lift_tone).mul lid.snd.snd.snd.fst.fst).add
      ((lid.fst.post h.lift_freq).mul lid.snd.snd.fst)).add
      ((lid.fst.pair lid.snd.snd.snd.snd).post h.lift_space)).add
    ((lid.fst.post h.lift_stamp).mul lid.snd.fst)

omit h [Request] [Design] [Forecast] in
theorem dot_int {ι : Type} {g : ι → K} {r : K}
    (e : ∀ i, IntK (g i / r)) (w : Word ι) : IntK (w.dot g / r) := by
  unfold Word.dot Finsupp.sum
  rw [Finset.sum_div]
  refine Finset.sum_induction _ IntK (fun _ _ => IntK.add) IntK.zero fun i _ => ?_
  change IntK (w i • g i / r)
  rw [zsmul_eq_mul, mul_div_assoc]
  exact (IntK.intCast _).mul (e i)

omit h [Request] [Design] [Forecast] in
theorem read_int {r : Register} {s : Score r K} {x : K}
    (d : ∀ i, IntK (s.d i / x)) (e : ∀ i, IntK (s.e i / x))
    (g : ∀ i, IntK (s.g i / x)) (ℓ) : IntK (s.read ℓ / x) := by
  rw [Score.read, add_div, add_div]
  exact ((dot_int d _).add (dot_int e _)).add (dot_int g _)

theorem freq_mesh (ℓ) : IntK (f.road.freq ℓ / f.c.mz) :=
  read_int (s := f.road.freqS)
    (fun i => by
      change IntK ((f.arrow i).chirp.freq / _)
      rw [(h.rays i).freq, zero_div]
      exact IntK.zero)
    (fun i => (h.orchestra.valid i).freq_int)
    h.nails.mesh _

omit h [Request] [Design] [Forecast] in
private theorem finer {x y z : K} (p : 0 < y) (i : IntK (y / z))
    (v : IntK (x / y)) : IntK (x / z) := by
  rw [← div_mul_div_cancel₀ p.ne']
  exact v.mul i

theorem note_coarse (v : f.c.Valid) (i) : IntK ((f.front i).tone / f.c.y.time.coarse) := by
  obtain ⟨_, t⟩ := v.time
  exact finer t.inherited_pos t.coarse_div (h.orchestra.valid i).tone_int

theorem tone_fine (v : f.c.Valid) (ℓ) : IntK (f.road.tone ℓ / f.c.y.time.fine) := by
  obtain ⟨_, t⟩ := v.time
  exact read_int (s := f.road.toneS)
    (fun i => finer t.coarse_pos t.fine_div (h.rays i).tone)
    (fun i => finer t.coarse_pos t.fine_div (h.note_coarse v i))
    h.nails.fine _

theorem tone_coarse (v : f.c.Valid) {ℓ : f.register.Label} (q : ℓ.G = 0) :
    IntK (f.road.tone ℓ / f.c.y.time.coarse) := by
  rw [Road.tone, Score.read, q, Word.zero_dot, add_zero, add_div]
  exact (dot_int (g := f.road.toneS.d) (fun i => (h.rays i).tone) _).add
    (dot_int (g := f.road.toneS.e) (h.note_coarse v) _)

omit h [Request] [Design] [Forecast] in
theorem read_turn {r : Register} {s s' : Score r K}
    (d : ∀ i, Turn (s.d i - s'.d i)) (e : ∀ i, Turn (s.e i - s'.e i))
    (g : ∀ i, Turn (s.g i - s'.g i)) (ℓ) :
    Turn (s.read ℓ - s'.read ℓ) := by
  let t : Score r K := ⟨s.d - s'.d, s.e - s'.e, s.g - s'.g⟩
  have E : s.read ℓ - s'.read ℓ = t.read ℓ := by
    simp only [t, Score.read, Word.dot_sub]
    abel
  rw [E]; exact read_int (s := t) d e g _

theorem space_deck {p : K × K} (hp : Price (0.01 * f.c.ω) p.1)
    {y} (hy : f.c.DeckY y) (ℓ) : Turn (f.road.space ℓ (p + (0, y)) - f.road.space ℓ p) := by
  apply read_turn
  · intro i
    change Turn ((f.arrow i).chirp.space _ - (f.arrow i).chirp.space _)
    rw [(h.rays i).deck hy, sub_self]
    simp only [Turn, zero_div]; exact IntK.zero
  · intro i
    change Turn ((f.road.orchestra.front i).space _ - (f.road.orchestra.front i).space _)
    rcases hy with ⟨_, t, rfl⟩
    rw [(h.orchestra.valid i).space_deck t, sub_self]
    simp only [Turn, zero_div]; exact IntK.zero
  · intro i
    obtain ⟨_, v, e⟩ := h.nails.deck i y hy
    change Turn ((f.g i).space _ - (f.g i).space _)
    change Turn ((f.g i).space (p.1 + 0, p.2 + y) - (f.g i).space (p.1, p.2))
    rw [add_zero, e _ _ hp, add_sub_cancel_left]
    exact v

/-! ### Beats -/

variable (v : f.c.Valid)
include v

omit h in
theorem whistle_small (τ : f.Txn) {x x'}
    (hx : High f.c.glowWidth (x'-x)) :
    High 0 (f.whistle τ x' - f.whistle τ x) := by
  cases τ with
  | inr => rw [Press.whistle, Pi.zero_apply, Pi.zero_apply, sub_self]; exact High.zero
  | inl d =>
    have P : Price 0 (((d.2 : ℕ) : K) + 1) := (Price.natCast _).add Price.one
    simp only [Press.whistle, Kiosk.signal]
    rw [← sub_div, ← mul_sub, sub_sub_sub_cancel_right]
    refine ((P.sqrt.mul_high hx).div (v.annFee_exact.mul (.mon _)).2).mono ?_
    unfold Chance.glowWidth
    eprice []

omit h v in
theorem whistle_hol (τ : f.Txn) : Hol (f.whistle τ) Set.univ := by
  cases τ with
  | inr => exact Hol.const 0
  | inl =>
    unfold Press.whistle Kiosk.signal
    simp only [div_eq_mul_inv]
    exact ((Hol.const _).mul (Hol.id.sub (Hol.const _))).mul (Hol.const _)

variable {w : GaugeWidth}

omit h v in
theorem space_change (τ : f.Txn) (q) :
    f.road.space (f.pay.change τ) q = -(f.whistle τ q.1 + f.ripple τ q) := by
  rw [Gateway.ripple]
  abel

theorem transverse {τ q} (c : f.Cross τ q) : f.c.Transverse f.center q.1 :=
  (h.good.halo_middle v.room (v.room.beam_halo (h.exchange c).radial)).transverse

omit v in
theorem hol_change {τ q} (c : f.Cross τ q) :
    Hol (f.road.space (f.pay.change τ)) (f.road.cellXY w q) := by
  rw [funext (space_change τ)]
  exact (((whistle_hol τ).comp Hol.id.fst fun _ _ => trivial).add
    ((h.exchange c).hol _)).neg

theorem small_change {τ p q} (c : f.Cross τ p) (hq : q ∈ f.road.cellXY w p) :
    High 0 (f.road.space (f.pay.change τ) q - f.road.space (f.pay.change τ) p) := by
  rw [space_change, space_change, ← neg_sub_neg, neg_neg, neg_neg, add_sub_add_comm]
  -- p−q
  refine (whistle_small v τ ((High.mono hq.1 ((h.transverse v c).le _)).sub_symm)).add ?_
  obtain ⟨k, _, g⟩ := (h.exchange c).small w
  exact ((g _ Road.cell_self).sub_trans (g _ hq).sub_symm).high (by eprice [f.c.y.pos])

omit v in
theorem tuning_change (τ) (p) :
    f.road.tuning (origin p) (f.road.pay.change τ) =
      f.road.space (f.pay.change τ) p.2 := by
  rw [Road.tuning, f.road.arg_def]
  have e : f.road.tone (f.road.pay.change τ) = 0 := h.tone τ
  rw [e]
  simp only [origin, zero_mul, mul_zero, zero_add, add_zero]

omit v in
theorem cross {n τ t x y} (hn : n ≤ f.c.wall)
    (m : f.road.Meets n τ t x y) : f.Cross τ (x, y) :=
  fun i => (h.braided t x y).mono le_rfl hn (((h.braided _ _ _).clears hn m).tube i)

theorem beat [ElemTheory] {m n p a b}
    (hm : m + n ≤ f.c.wall) (ha : f.road.Plays m p a) (hb : f.road.Plays n p b) :
    Hol (fun q => f.road.beat (f.road.tuning (origin q)) a b) (f.road.hood w p) := by
  refine Road.Tuning.beat_hol (fun _ _ _ => h.keyed.arg_add ..) ha hb fun τ mt => ?_
  simp only [h.tuning_change]
  have cr := h.cross hm mt
  exact (hol_phase _).comp
    ((h.hol_change cr).comp Hol.id.snd fun _ => Road.hood_cell)
    fun _ hq => h.small_change v cr (Road.hood_cell hq)

end Won
end

/-! ## Widths -/

open scoped DPrice

variable (f : Gateway)

/-- The stage for envelopes through the whole spectral box. -/
def arena : Set Place := {z | Price (0.270 * f.c.ω) z.2.1}

/-- Restriction to the emitting bed. -/
def bed : Set Place := {z | f.c.Bed z.2.1}

theorem bed_subset : f.bed ⊆ f.arena := fun _ h =>
  (Chance.Bed.price h).mono (by eprice [])

theorem bench_subset : f.bench ⊆ f.bed := fun _ h => h.1

theorem arena_subset : f.arena ⊆ f.c.rock := by
  intro p hp
  change Price (0.270*f.c.ω) p.2.1 at hp
  exact hp.mono (by eprice [f.c.y.pos])

variable {f} {p : Place} (r : f.c.Room)
include r

theorem hood_arena (hp : p ∈ f.arena) (w) : f.road.hood w p ⊆ f.arena := by
  change Price (0.270*f.c.ω) p.2.1 at hp
  intro q hq
  have lo := Chance.Radial.lo r (Road.hood_radial (r := f.road) hq)
  have e := hp.add (lo.mono (by eprice [f.c.y.pos, r.1]))
  rwa [add_sub_cancel] at e

theorem hood_bed (hp : p ∈ f.bed) (w) : f.road.hood w p ⊆ f.bed :=
  fun _ hq => Chance.Radial.bed r (Road.hood_radial (r := f.road) hq) hp

theorem hood_bench (hp : p ∈ f.bench) (w) : f.road.hood w p ⊆ f.bench := by
  intro q hq
  refine ⟨hood_bed r hp.1 w hq, Chance.Radial.range r (Road.hood_radial (r := f.road) hq) hp.2 ?_⟩
  change Low _ (mon (f.c.ω*0.275)/2)
  dprice f.c.y.pos []

theorem brush_hood (hp : p ∈ f.arena) (w) :
    disc f.brush p ⊆ f.road.hood w p := by
  have e : Price (0.270*f.c.ω) p.2.1 := hp
  have t : 0 ≤ f.c.turnPrice f.center p.2.1 :=
    (f.c.le_turn_iff _).mpr ⟨by eprice [f.c.y.pos],
     .inr ((Price.sub ((Price.mon _).mono (by eprice [f.c.y.pos])) e).mono
       (by eprice [f.c.y.pos]))⟩
  intro q hq
  obtain ⟨h1, h2⟩ := high_prod_iff.mp (mem_disc.mp hq)
  obtain ⟨hx, hy⟩ := high_prod_iff.mp h2
  change High f.brush (q.1 - p.1) at h1
  change High f.brush (q.2.1 - p.2.1) at hx
  change High f.brush (q.2.2 - p.2.2) at hy
  exact ⟨h1.mono (by eprice [f.c.y.pos]),
    hx.mono ((r.normal_le ..).trans (by eprice [f.c.y.pos, r.2])),
    hy.mono (by eprice [f.c.y.pos, r.2, t])⟩

omit r

namespace Usable
variable (u : f.Usable)
include u

section
variable [ElemTheory]

theorem stage {A : Set Place} (sub : A ⊆ f.arena) (w)
    (cl : ∀ p ∈ A, f.road.hood w p ⊆ A) : f.road.Stage A w where
  toKeyed := u.won.keyed
  room p _ := u.won.chamber p
  closed := cl
  stable {p q _ _} _ hq hn := by
    have hp : p ∈ f.road.hood w q := by rw [Road.hood_eq u.valid.room hq]; exact Road.hood_self
    exact ⟨u.won.live_hood u.valid.room hn hq, u.won.live_hood u.valid.room hn hp⟩
  space {p a} hp ha := by
    have e := (u.rig.here (ℓ := a) (z := p) ⟨sub hp, ha⟩).space
    cases w
    · exact e.mono Road.cell_anti
    · exact e
  beat {_ _ _ _ _} _ := u.won.beat u.valid

theorem stage_arena (w) : f.road.Stage f.arena w :=
  u.stage Set.Subset.rfl w fun _ hp => hood_arena u.valid.room hp w

theorem stage_bed (w) : f.road.Stage f.bed w :=
  u.stage f.bed_subset w fun _ hp => hood_bed u.valid.room hp w

end

variable {ℓ : f.register.Label}

theorem momentum_price (hp : f.RigStage ℓ p) :
    Price (-f.c.Hfreq) (f.road.momentum ℓ p) := by
  by_cases hd : ℓ.D = 0
  · have g := (u.rig.here hp).diff
    rw [hd, Word.zero_dot, sub_zero] at g
    exact g.mono (by eprice [f.c.y.pos])
  · obtain ⟨_, ⟨ge, _⟩, _, h⟩ := ((u.rig.here hp).d hd).base
    exact (h _ rfl _ Road.hood_self).price.mono ge

theorem price_tone (hp : f.RigStage ℓ p) :
    Price (-1.1*f.c.Hfreq) (f.road.tone ℓ) := by
  have g := price_pi_iff.mp (u.momentum_price hp) 0
  change Price _ (f.road.tone ℓ * f.c.b.pocketUnit * f.c.b.red) at g
  rw [← mul_div_cancel_right₀ (f.road.tone ℓ)
    (mul_ne_zero u.valid.regular.pocketUnit_pos.ne' u.valid.regular.red_pos.ne'),
    ← mul_assoc (f.road.tone ℓ)]
  exact (g.div (u.valid.unit_low.mul u.valid.red_exact.2)).mono (by eprice [f.c.y.pos])

theorem price_freq (hp : f.RigStage ℓ p) :
    Price (-1.1*f.c.Hfreq) (f.road.freq ℓ) := by
  have g := price_pi_iff.mp (u.momentum_price hp) 1
  change Price _ (f.road.freq ℓ * f.c.b.pocketUnit / 3) at g
  have e := g.mul (Price.ofNat (A := K) 3)
  rw [div_mul_cancel₀ _ (by norm_num : (3 : K) ≠ 0)] at e
  rw [← mul_div_cancel_right₀ (f.road.freq ℓ) u.valid.regular.pocketUnit_pos.ne']
  exact (e.div u.valid.unit_low).mono (by eprice [f.c.y.pos])

theorem rig_hood {q w} (hp : f.RigStage ℓ p) (hq : q ∈ f.road.hood w p) :
    f.RigStage ℓ q :=
  ⟨hood_arena u.valid.room hp.1 w hq, u.won.live_hood u.valid.room le_rfl hq hp.2⟩

theorem hood_at {p} (hp : p ∈ f.arena) {xy} (hxy : xy ∈ disc f.brush p.2) :
    (p.1, xy) ∈ f.road.hood .glow p := by
  apply brush_hood u.valid.room hp
  refine high_prod_iff.mpr ⟨?_, hxy⟩
  change High _ (p.1 - p.1)
  rw [sub_self]
  exact High.zero

theorem space (hp : f.RigStage ℓ p) :
    Hol (f.road.space ℓ) (disc f.brush p.2) :=
  (u.rig.here hp).space.mono fun _ h =>
    Road.hood_cell (r := f.road) (u.hood_at hp.1 h)

variable [ArcTheory]

theorem price_space (hp : f.RigStage ℓ p) (v : K × K) (hv : Price 0 v) :
    Price (-f.c.Hfreq) (difZ (f.road.space ℓ) p.2 v) := by
  have g := price_pi_iff.mp (u.momentum_price hp)
  have h : HolAt (f.road.space ℓ) p.2 := ⟨_, u.space hp⟩
  obtain ⟨h1, h2⟩ := price_prod_iff.mp hv
  have e : v = v.1 • ((1, 0) : K × K) + v.2 • (0, 1) := by ext <;> simp
  rw [e, h.difZ_dir_add, h.difZ_dir_smul, h.difZ_dir_smul]
  rw [← zero_add (-f.c.Hfreq)]
  exact (h1.smul (g 2)).add (h2.smul (g 3))

theorem high_space (hp : f.RigStage ℓ p) {xy} (hxy : xy ∈ disc f.brush p.2) :
    High 0 (f.road.space ℓ xy - f.road.space ℓ p.2) := by
  have h := (u.space hp).high_sub_of_difZ
    (p := -f.c.Hfreq) (fun w h => u.price_space (p := (p.1, w))
      (u.rig_hood (w := .glow) hp (u.hood_at hp.1 h)))
    hxy mem_disc_self hxy
  exact h.mono (by eprice [f.c.y.pos])

omit [ArcTheory] in
theorem price_stamp (ℓ : f.register.Label) : Price 0 (f.road.stamp ℓ) := by
  rw [Road.stamp, mul_div_assoc]
  have e : Price 0 (2 * K.pi) := by zprice []
  exact (e.mul (u.won.keyed.key.hash_price f.pay ℓ)).mono (by rw [zero_add])

theorem high_arg {z y : Cyl} (hp : f.RigStage ℓ z.2.2) (hy : y ∈ disc f.brush z) :
    High 0 (f.road.arg ℓ y - f.road.arg ℓ z) := by
  obtain ⟨h0, h⟩ := high_prod_iff.mp (mem_disc.mp hy)
  obtain ⟨h1, h⟩ := high_prod_iff.mp h
  obtain ⟨ht, hxy⟩ := high_prod_iff.mp h
  obtain ⟨ht, _⟩ := high_prod_iff.mp ht
  rw [Road.arg_def, Road.arg_def, add_sub_add_comm]
  apply High.add
  · rw [add_sub_add_comm]
    refine High.add ?_ (u.high_space hp hxy)
    rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
    exact (((u.price_tone hp).mul_high ht).add
      ((u.price_freq hp).mul_high h1)).mono (by eprice [f.c.y.pos])
  · rw [← mul_sub]
    exact ((u.price_stamp ℓ).mul_high h0).mono (by eprice [f.c.y.pos])

omit [ArcTheory] in
theorem arg {z : Cyl} (hp : f.RigStage ℓ z.2.2) :
    Hol (f.road.arg ℓ) (disc f.brush z) := by
  rw [funext (f.road.arg_def ℓ)]
  refine ((((Hol.const _).mul Hol.id.snd.snd.fst.fst).add
    ((Hol.const _).mul Hol.id.snd.fst)).add
    ((u.space hp).comp Hol.id.snd.snd.snd ?_)).add ((Hol.const _).mul Hol.id.fst)
  intro y hy
  exact (high_prod_iff.mp (high_prod_iff.mp (high_prod_iff.mp (mem_disc.mp hy)).2).2).2

variable [ElemTheory]

theorem wave {z : Cyl} (hp : f.RigStage ℓ z.2.2) :
    Hol (fun x => KC.phase (f.road.arg ℓ x)) (disc f.brush z) :=
  (hol_phase _).comp (u.arg hp) fun _ => u.high_arg hp

theorem benched : f.Benched where
  rock := f.bench_subset.trans (f.bed_subset.trans f.arena_subset)
  shoe _ _ _ _ h := ⟨trivial, Road.cell_flag u.valid.room (Road.hood_cell h)⟩
  pairs := u.won.pairs
  arg := u.won.arg
  stage w := u.stage (f.bench_subset.trans f.bed_subset) w
    fun _ hp => hood_bench u.valid.room hp w
  tone := u.won.tone
  regular _ := Road.hood_anti
  brush hp := brush_hood u.valid.room (f.bed_subset (f.bench_subset hp))
  wave hp _ hm := u.wave ⟨f.bed_subset (f.bench_subset hp), (u.won.chamber _).mem.mp hm⟩

end Usable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Gateway
