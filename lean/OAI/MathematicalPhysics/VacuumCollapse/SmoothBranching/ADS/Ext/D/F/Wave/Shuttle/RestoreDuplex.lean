module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Shuttle.RestoreShuttle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveJukebox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Shuttle: Fourier switching and synthesis on cylinder

At a fixed place reached by a sky evaluation, spinning the cylinder corresponds
to sweeping the Cartesian family through its Fourier scroll. Up to a tensor
matricization constant on that orbit. This gives both projections and
envelopes in either description, even over a passive control parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Shuttle

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool Pict
open scoped Matrix ComplexConjugate FastAdd

variable [Request] [Design] [Forecast] [Zoom]

open Sweep

variable (f : Gateway)

def loop (F : TLine) (t θ : K) (a : Sky) (u : K4) (x : K × K) : KM :=
  Matrix.of fun i j => f.road.loop (slice (component F i j) t) θ a u x

def envelope (F : TLine) (t θ : K) (ℓ : f.register.Label) (a : Sky) (u : K4) : KM :=
  Matrix.of fun i j => f.road.env (slice (component F i j) t) ℓ θ (a, u)

/-- Cylinder represents the pullback of a Cartesian family. -/
structure Duplex (F : TLine) (t : K) (v : Cyl → KM) (u : K4)
    (L B : KM →ₗ[KC] KM) : Prop where
  inv (m) : B (L m) = m
  reach (θ a) : L (F (pack t θ a) (f.c.b.pocketChart u)) = v (eval f.c θ a u)

variable {f} {F : TLine} {t : K} {v : Cyl → KM} {u : K4} {L B : KM →ₗ[KC] KM}

theorem chime (θ a ℓ) :
    proj f F ℓ t θ a (f.c.b.pocketChart u) = f.road.chime (loop f F t θ a u) ℓ := by
  ext i j : 1
  exact f.road.chime_linear (Matrix.entryLinearMap KC KC i j) (loop f F t θ a u) ℓ

theorem chime_envelope (θ a ℓ) :
    proj f F ℓ t θ a (f.c.b.pocketChart u) =
      KC.phase (f.road.phase ℓ a u) • envelope f F t θ ℓ a u := by
  ext i j : 1
  exact f.road.proj_env (slice (component F i j) t) ℓ θ a u

variable {n : ℕ}

theorem hums_weft (h : ∀ i j, Weft f n (component F i j)) (hu : u ∈ f.c.box) (θ a) :
    f.road.Hums n (f.c.place a u) (loop f F t θ a u) := by
  let M := loop f F t θ a u
  have : M = fun x => ∑ i, ∑ j, Matrix.single i j (M x i j) := by
    funext x; exact Matrix.matrix_eq_sum_single (M x)
  change f.road.Hums _ _ M
  rw [this]
  refine Road.Hums.sum fun i _ => Road.Hums.sum fun j _ => ?_
  exact (((h i j).hears t).loop hu θ a).linear (Matrix.singleLinearMap KC i j)

namespace Duplex
variable (d : Duplex f F t v u L B)
include d

theorem orbit (θ a x) :
    L (loop f F t θ a u x) = v (f.road.spin (eval f.c θ a u) x) := by
  simp only [loop, Road.loop, Road.scroll_point]
  refine (d.reach (θ+_ * _) (a+_)).trans ?_
  congr 1
  simp [eval, Chance.place, Road.spin, add_assoc]

theorem spin (θ a) {s} (hs : f.road.spin (origin (f.c.place a u)) s = eval f.c θ a u) (x) :
    L (loop f F t θ a u x) = f.road.wheel v (f.c.place a u) (x+s) := by
  rw [d.orbit, Road.wheel, add_comm x, Road.spin_add, hs]

variable [FourierTheory] (k : f.road.Keyed)
include k

def Carrier (f : Gateway) (n : ℕ) (v : Cyl → KM) (p : Place) : Prop :=
  f.road.Hums n p (f.road.wheel v p)

theorem carries (h : ∀ i j, Weft f n (component F i j)) (hu : u ∈ f.c.box) (a) :
    Carrier f n v (f.c.place a u) := by
  obtain ⟨s, hs⟩ := k.exists_spin (eval f.c 0 a u)
  have eq : f.road.wheel v (f.c.place a u) = fun x => L (loop f F t 0 a u (x + -s)) := by
    funext x
    rw [d.spin 0 a hs, add_assoc, neg_add_cancel, add_zero]
  rw [Carrier, eq]
  exact ((hums_weft h hu 0 a).linear L).translate _

variable {a : Sky} (hv : Carrier f n v (f.c.place a u))
include hv

theorem loop_hums (θ i j) : f.road.Hums n (f.c.place a u)
    (f.road.loop (slice (component F i j) t) θ a u) := by
  obtain ⟨s, hs⟩ := k.exists_spin (eval f.c θ a u)
  have eq : loop f F t θ a u = fun x => B (f.road.wheel v (f.c.place a u) (x+s)) :=
    funext fun x => by rw [← d.spin θ a hs, d.inv]
  have h : f.road.Hums n (f.c.place a u) (loop f F t θ a u) := by
    rw [eq]; exact (Road.Hums.translate hv s).linear B
  exact h.linear (Matrix.entryLinearMap KC KC i j)

theorem stage (θ ℓ) :
    L (proj f F ℓ t θ a (f.c.b.pocketChart u)) =
      f.road.stage ℓ (f.road.band ℓ v) (eval f.c θ a u) := by
  obtain ⟨s, hs⟩ := k.exists_spin (eval f.c θ a u)
  have e := funext (d.spin θ a hs)
  rw [chime, ← Road.chime_linear, e, Road.Hums.chime_translate hv k,
    ← hs, k.stage_spin]
  apply congrArg (_ • ·)
  exact Road.chime_sound (f.road.tuning (origin (f.c.place a u))) ℓ

theorem transfer (θ ℓ) :
    L (envelope f F t θ ℓ a u) =
      KC.phase (f.road.stamp ℓ * θ) • f.road.band ℓ v (f.c.place a u) := by
  have e := d.stage k hv θ ℓ
  rw [chime_envelope, map_smul, Road.stage_def] at e
  have hk := f.road.arg_eval ℓ θ a u
  change f.road.arg ℓ (eval f.c θ a u) = _ at hk
  rw [hk, KC.phase_add, mul_smul] at e
  exact smul_right_injective _ (KC.phase_ne_zero _) e

theorem forward (ℓ) :
    f.road.band ℓ v (f.c.place a u) =
      L (envelope f F t 0 ℓ a u) := by
  simp [d.transfer k hv]

theorem backward (θ ℓ) :
    envelope f F t θ ℓ a u =
      B (KC.phase (f.road.stamp ℓ * θ) • f.road.band ℓ v (f.c.place a u)) := by
  rw [← d.transfer k hv, d.inv]

end Duplex

/-! ## Synthesis with control -/

open Classical

/-- Pad with silent keys off-ticket and on slot zero. -/
def pad (G : Fleet f) (ℓ : f.register.Label) : Car :=
  if ℓ ∈ slots f then G ℓ else 0

theorem pad_zero (G : Fleet f) : pad G 0 = 0 := by simp [pad, slots]

variable {G : Fleet f} {ℓ : f.register.Label}

theorem convoy_eq (w : f.Won) (G : Fleet f) (t) :
    convoy f G t = f.road.play (fun ℓ => pad G ℓ t) := by
  funext z
  have e0 (s : Finset f.register.Label) : s.erase 0 = s.filter (· ≠ 0) := by
    ext; rw [Finset.mem_erase, Finset.mem_filter, and_comm]
  rw [convoy, Road.play, e0, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ℓ h
  by_cases e : ℓ = 0
  · subst ℓ; simp [pad_zero, Road.stage_def]
  · have s : ℓ ∈ slots f := ⟨(w.chamber _).tickets h, e⟩
    simp [e, pad, s]

theorem ticket_zero (w : f.Won) : f.road.Tickets 0 :=
  (w.chamber 0).tickets ((w.chamber 0).mem.mpr Road.LiveAt.zero)

open scoped ZoomCalc.Tablet in
theorem lift_ticket_zero (w : f.Won) : LiftsOn (· = 0) {ℓ | f.road.Tickets ℓ} := by
  let z : Subtype f.road.Tickets := ⟨0, ticket_zero w⟩
  have : Tabular (Subtype f.road.Tickets) := w.pay.tabular _
  obtain ⟨y, hy⟩ := exists_reads z
  refine ⟨fun x => x = y, fun ℓ h x hx => ?_⟩
  let a : Subtype f.road.Tickets := ⟨ℓ, h⟩
  change Reads (ℓ = 0) _
  rw [show (ℓ = 0) = (a = z) from (propext Subtype.ext_iff).symm (a := a = z)]
  exact Reads.eq_prop (a := a) hx hy

theorem fit_zero : Fit f n ℓ 0 := by
  refine ⟨fun t => ⟨.const 0, fun _ => Matrix.isSymm_zero, ?_⟩,
    fun _ _ h => (h rfl).elim, fun _ _ => .const 0⟩
  exact ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, fun _ => .const 0, fun _ _ _ => rfl⟩

namespace Stock
variable (h : Stock f n G)
include h

theorem fits (ℓ) : Fit f n ℓ (pad G ℓ) := by
  unfold pad
  split
  · exact h.fit ‹_›
  · exact fit_zero

theorem lane (ℓ t) : f.road.LaneAt n ℓ .regular (pad G ℓ t) := ((h.fits ℓ).lane t).lane

theorem plays {p} (ne : pad G ℓ t p ≠ 0) : f.road.Plays n p ℓ := (h.lane ℓ t).live ne

variable (w : f.Won)
include w

theorem carries [FourierTheory] (t p) : Duplex.Carrier f n (convoy f G t) p := by
  rw [convoy_eq w]
  exact Road.hums_play (w.chamber p) _ fun _ _ => h.plays

theorem band [FourierTheory] (hn : n ≤ f.c.wall) (tk : f.road.Tickets ℓ) (t) :
    f.road.band ℓ (convoy f G t) = pad G ℓ t := by
  rw [convoy_eq w]
  exact funext fun p => Road.band_play (w.chamber p) _ tk
    fun ne => (w.chamber p).mem_of (h.plays ne) hn

theorem bed {z} (ne : convoy f G t z ≠ 0) : z.2.2 ∈ f.bed := by
  rw [convoy_eq w, Road.play] at ne
  obtain ⟨ℓ, _, nℓ⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  apply (h.lane ℓ t).bed
  exact fun e => nℓ (by rw [Road.stage_def, e, smul_zero])

theorem ctrl (t z) : Hol (fun r => convoy f G r z) (disc 0 t) := by
  simp only [convoy_eq w, Road.play, Road.stage_def]
  exact .sum fun ℓ _ => .smul' (.const _) ((h.fits ℓ).ctrl t _)

theorem symm (t z) : (convoy f G t z).IsSymm := by
  rw [convoy_eq w, Road.play, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Road.stage_def]
  exact (((h.fits ℓ).lane t).symm _).smul _

omit h in
theorem price {r} (hg : ∀ ℓ ∈ slots f, Price r (G ℓ)) : Price r (convoy f G) := by
  intro t z
  refine Price.sum fun ℓ hℓ => ?_
  rw [Road.stage_def]
  have ⟨e,c⟩ := Finset.mem_erase.mp hℓ
  exact ((Price.phase _).smul (hg ℓ ⟨(w.chamber _).tickets c,e⟩ t _)).mono (zero_add _).ge

variable (hn : n ≤ f.c.wall)
include hn

theorem support (t z) :
    Function.support (fun ℓ => f.road.stage ℓ (pad G ℓ t) z) ⊆ f.road.roll z.2.2 := by
  intro ℓ hℓ
  change f.road.stage ℓ (pad G ℓ t) z ≠ 0 at hℓ
  refine (w.chamber _).mem_of (h.plays (t := t) ?_) hn
  exact fun e => hℓ (by rw [Road.stage_def, e, smul_zero])

theorem finsum (t z) :
    convoy f G t z = ∑ᶠ ℓ, f.road.stage ℓ (pad G ℓ t) z := by
  rw [convoy_eq w]
  exact (finsum_eq_sum_of_support_subset _ (h.support w hn t z)).symm

open ZoomCalc.LiftsOn renaming id → lid

theorem lift [GenericTheory] : Lifts (Function.uncurry (convoy f G)) := by
  unfold Function.uncurry
  simp only [h.finsum w hn]
  apply w.lift_sum
  · unfold Function.uncurry
    simp only [Road.stage_def]
    refine (w.arg.comp (lid.snd.pair lid.fst.snd) (fun _ _ => trivial)).phase.smul ?_
    refine ((lift_ticket_zero w).comp lid.snd (fun _ hx => hx.2)).split ?_ ?_
    · exact (LiftsOn.const 0).congr fun x hx => by rw [hx.2, pad_zero]; rfl
    · exact (h.lifts.comp (lid.snd.pair (lid.fst.fst.pair lid.fst.snd.snd.snd))
        (fun _ hx => ⟨⟨hx.1.2,hx.2⟩, trivial⟩)).congr fun x hx => by
        rw [pad, ite_eq_left ⟨hx.1.2,hx.2⟩]
  · exact fun _ => (Finset.finite_toSet _).subset (h.support w hn _ _)
  · exact fun _ _ ne => (w.chamber _).tickets (h.support w hn _ _ ne)

omit w hn
variable [ElemTheory] (g : f.Usable)
include g

omit h in
theorem theta (t θ ζ p) :
    Hol (fun r => convoy f G t (r, ζ, p)) (disc 0 θ) := by
  simp only [convoy, Road.stage_def, Road.arg_def]
  refine Hol.sum fun j _ => .smul' ?_ (.const _)
  have P (c : K) : Hol (fun r => KC.phase (c + f.road.stamp j * r)) (disc 0 θ) := by
    refine (hol_phase (c + f.road.stamp j * θ)).comp
      ((Hol.const _).add ((Hol.const _).mul .id)) ?_
    intro r hr
    rw [mem_disc, add_sub_add_left_eq_sub, ← mul_sub]
    exact ((g.price_stamp j).mul_high (mem_disc.mp hr)).mono (zero_add _).ge
  exact P _

variable [ArcTheory]

theorem hol_bed (t) {z : Cyl} (hz : z.2.2 ∈ f.bed) :
    Hol (convoy f G t) (disc f.brush z) := by
  have ar := f.bed_subset hz
  have sh {y} (hy : y ∈ disc f.brush z) :=
    Gateway.brush_hood g.valid.room ar .regular (mem_disc.mp hy).snd.snd
  rw [convoy_eq g.won]
  have holo : Hol (fun x => ∑ ℓ ∈ f.road.roll z.2.2, f.road.stage ℓ (pad G ℓ t) x)
      (disc f.brush z) := by
    simp only [Road.stage_def]
    refine Hol.sum fun ℓ hℓ => (g.wave ⟨ar, (g.won.chamber _).mem.mp hℓ⟩).smul' ?_
    exact ((h.lane ℓ t).hol hz).comp Hol.id.snd.snd (fun _ => sh)
  exact holo.congr fun y hy => by rw [Road.play, (g.stage_bed _).roll_eq hz (sh hy)]

theorem hol (t z) : Hol (convoy f G t) (disc f.brush z) := by
  by_cases hzy : ∃ y ∈ disc f.brush z, convoy f G t y ≠ 0
  · obtain ⟨y, hy, ne⟩ := hzy
    rw [← disc_eq hy]
    exact h.hol_bed g t (h.bed g.won ne)
  exact (Hol.const 0).congr fun y hy =>
    (not_ne_iff.mp (fun ne => hzy ⟨y, hy, ne⟩)).symm

end Stock

theorem Mates.convoy_eq {H : Fleet f} (h : Mates f G H) (w : f.Won) (t z) :
    convoy f H t z = (convoy f G t z).map conj := by
  have c := w.chamber z.2.2
  have neg : ∀ ℓ ∈ (f.road.roll z.2.2).erase 0, -ℓ ∈ (f.road.roll z.2.2).erase 0 := by
    simp only [Finset.mem_erase, neg_ne_zero, c.mem]
    exact fun ℓ h => ⟨h.1,h.2.neg⟩
  symm
  ext i j : 1
  simp only [convoy, Matrix.map_apply, Matrix.sum_apply, map_sum]
  refine Finset.sum_nbij' (-·) (-·) neg neg (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) ?_
  intro ℓ hℓ
  obtain ⟨h0,hroll⟩ := Finset.mem_erase.mp hℓ
  rw [h ℓ ⟨c.tickets hroll, h0⟩ t]
  simp only [Road.stage_def, Matrix.smul_apply, smul_eq_mul, map_mul, KC.conj_phase,
    w.keyed.arg_neg, ED.barLane, Matrix.map_apply]

/-! ## Rounds and deck identities -/

theorem deckY_zero (c : Chance) : c.DeckY 0 :=
  ⟨0, by simp [Turn], by rw [mul_zero]⟩

theorem loop_zero (c : Chance) : c.Loop 0 :=
  ⟨by simp, by simp⟩

section
omit [Request] [Design] [Forecast]

theorem turn_phase {x y : K} (h : Turn (x-y)) : KC.phase x = KC.phase y := by
  have e := IntK.wave_eq_one h
  rw [KC.wave, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne')] at e
  calc
    _ = KC.phase ((x-y) + y) := by rw [sub_add_cancel]
    _ = _ := by rw [KC.phase_add, e, one_mul]

theorem turn_prod {x y : K} (i : IntK x) (j : Turn y) : Turn (x*y) := by
  rw [Turn, mul_div_assoc]
  exact i.mul j

theorem turn_stride {x y k : K} (hk : 0 < k) (i : IntK (x/k)) (j : Turn (k*y)) :
    Turn (x*y) := by
  simpa only [← mul_assoc, div_mul_cancel₀ _ hk.ne'] using turn_prod i j

end

theorem shift_place (c : Chance) (a d : Sky) (u) :
    c.place (d+a) u = c.place a u + ((d 0, d 2), 0, 0) := by
  rw [add_comm d]
  simp [Chance.place, add_assoc]

namespace Stock

variable (g : f.Usable) (h : Stock f n G) (hn : n ≤ f.c.wall)
include g

theorem wave_period (ℓ) (z : Cyl) {τ : K} {q : Spool.Pair} {y}
    (hτ : Turn (f.c.mz*τ)) (hq : Turn (f.c.y.time.fine*q.1)) (hy : f.c.DeckY y)
    (hz : Price (0.01*f.c.ω) z.2.2.2.1) :
    KC.phase (f.road.arg ℓ (z + (0, τ, q, 0, y))) = KC.phase (f.road.arg ℓ z) := by
  apply turn_phase
  obtain ⟨_, ti⟩ := g.valid.time
  have T := turn_stride ti.fine_pos (g.won.tone_fine g.valid ℓ) hq
  have F := turn_stride g.valid.mz_pos (g.won.freq_mesh ℓ) hτ
  have S := g.won.space_deck hz hy ℓ
  simp only [Road.arg_def, Prod.fst_add, Prod.snd_add, add_zero]
  rw [add_sub_add_right_eq_sub, add_sub_add_comm, add_sub_add_comm, ← mul_sub,
    add_sub_cancel_left, ← mul_sub, add_sub_cancel_left, Turn, add_div, add_div]
  exact (IntK.add T F).add S

include h hn

theorem period (z : Cyl) {τ : K} {q : Spool.Pair} {y}
    (hτ : Turn (f.c.mz*τ)) (hq : Round f.c.y.time.fine f.c.y.time.slow q.2 q.1)
    (hy : f.c.DeckY y) :
    convoy f G t (z + (0, τ, q, 0, y)) = convoy f G t z := by
  rw [h.finsum g.won hn, h.finsum g.won hn]
  apply finsum_congr
  intro ℓ
  obtain ⟨_, ti⟩ := g.valid.time
  have hq' : f.c.Loop q :=
    ⟨turn_stride ti.fine_pos ti.inherited_fine hq.fast, hq.slow⟩
  simp only [Road.stage_def, Prod.snd_add]
  rw [(h.lane ℓ t).period hq' hy]
  by_cases e : pad G ℓ t z.2.2 = 0
  · simp [e]
  have hp := Chance.Bed.price ((h.lane ℓ t).bed e)
  rw [wave_period g ℓ z hτ hq.fast hy (hp.mono (by eprice [f.c.y.pos]))]

theorem beat {a} (ha : f.c.emit.beat a) (θ b u) :
    convoy f G t (eval f.c θ (a+b) u) = convoy f G t (eval f.c θ b u) := by
  have e : eval f.c θ (a+b) u = eval f.c θ b u + (0, a 1, (a 0, a 2), 0, 0) := by
    rw [eval, shift_place, eval, add_comm a b]
    simp [add_assoc]
  rw [e]
  exact h.period g hn _ ha.spin ha.round (deckY_zero _)

theorem deck {u u'} (hu : u ∈ f.c.b.pocketBand) (hu' : u' ∈ f.c.b.pocketBand)
    (he : f.c.b.pocketChart u = f.c.b.pocketChart u') (θ a) :
    convoy f G t (eval f.c θ a u) = convoy f G t (eval f.c θ a u') := by
  have d : Deck (f.c.b.pocket u - f.c.b.pocket u') :=
    (g.valid.regular.chart_eq hu hu').mp he
  simp only [Deck, Pi.sub_apply, sub_eq_zero] at d
  obtain ⟨dt, dz, dx, dy⟩ := d
  have ha := g.valid.regular.a.pos.ne'
  have dx' : u 2 = u' 2 := by
    rw [← f.c.b.x_atDepth ha (u 2), ← f.c.b.x_atDepth ha (u' 2)]; exact congrArg _ dx
  have dy' : f.c.DeckY (u 3 - u' 3) := by
    refine ⟨_, dy, ?_⟩
    change _ = _ * (_ / f.c.b.a - _ / f.c.b.a)
    rw [← sub_div, mul_div_cancel₀ _ ha]
  have : eval f.c θ a u = eval f.c θ a u' +
      (0, f.c.b.pocket u 1 - f.c.b.pocket u' 1, 0, 0, u 3 - u' 3) := by
    apply Prod.ext
    · simp [eval]
    · simp [eval, Chance.place, dt, dx']
      abel
  rw [this]
  exact h.period g hn _ (turn_prod g.valid.mz_int dz)
    ⟨by simp, by simp⟩ dy'

end Stock

/-! ## Holomorphy even after phase reattachment (narrow width) -/

def optic (f : Gateway) : (Keys × K4) →ₗ[K] (K × Cyl) where
  toFun p := (ctrl p.1, eval f.c (headKey p.1) (Pict.sky p.1) p.2)
  map_add' x y := by
    simp [ctrl, pass, headKey, eval, Chance.place, Pict.sky, Ann.pocket,
      add_mul, add_div]
    constructor <;> rw [add_add_add_comm]
  map_smul' k x := by
    simp [ctrl, pass, headKey, eval, Chance.place, Pict.sky, Ann.pocket,
      smul_eq_mul, mul_add, mul_assoc, mul_div_assoc]

abbrev film (f : Gateway) := f.c.F75 * 0.5

theorem high_optic [PouchTheory] (g : f.Usable) {p : Keys × K4}
    (h : High (film f) p) : High f.brush (optic f p) := by
  have red : Price 0 f.c.b.red := by
    rw [g.valid.regular.red]
    simpa only [zero_div] using (show Price 0 (3 : K) by zprice []).sqrt
  have unit := (Pouch.rates g.valid.regular).unit
  have unit' (i) : High f.brush (p.2 i * f.c.b.pocketUnit) :=
    ((h.snd.apply i).mul_price unit.val).mono (by eprice [f.c.y.pos])
  have w := h.mono (show f.brush ≤ film f by eprice [f.c.y.pos])
  have t : High f.brush (f.c.b.pocket p.2 0) :=
    ((unit' 0).mul_price red).mono (add_zero _).ge
  have z : High f.brush (f.c.b.pocket p.2 1) := by
    change High _ (_ / (3 : K))
    rw [div_eq_mul_inv]
    exact ((unit' 1).mul_price (show Price 0 (3 : K)⁻¹ by zprice [])).mono (add_zero _).ge
  exact .pair (w.fst.apply _) (.pair (w.fst.apply _) (.pair (z.add (w.fst.apply _))
    (.pair (.pair (t.add (w.fst.apply _)) (w.fst.apply _)) (.pair (w.snd.apply _) (w.snd.apply _)))))

def motet (G : Fleet f) (k : Keys) (u) :=
  Function.uncurry (convoy f G) (optic f (k,u))

theorem Stock.motet_uniform [ArcTheory] [ElemTheory] [PouchTheory] [GenericTheory]
    (g : f.Usable) (h : Stock f n G) (hn : n ≤ f.c.wall) :
    UniformZ (film f) (Function.uncurry (motet G)) where
  lifts := (h.lift g.won hn).comp (LiftsOn.id.linear (optic f)) (fun _ _ => trivial)
  hol p := by
    have C := hol_prod (f := Function.uncurry (convoy f G))
      (fun _ _ => h.hol g _ (optic f p).2) (fun _ _ => h.ctrl g.won (optic f p).1 _)
    refine C.comp (Hol.id.linear (optic f)) ?_
    intro q hq
    have e := high_optic g (mem_disc.mp hq)
    rw [map_sub] at e
    exact ⟨e.fst.mono (by eprice [f.c.y.pos]), e.snd⟩

/-! ## Control over bands -/

namespace Duplex

variable {p : Place}

theorem Carrier.plays (hv : Carrier f n v p)
    (k : f.road.Keyed) (hn : n ≤ f.c.wall) (tk : f.road.Tickets ℓ)
    (ne : f.road.band ℓ v p ≠ 0) :
    f.road.Plays n p ℓ :=
  Road.Hums.plays hv k hn tk (fun e => ne (by rw [Road.band_sound]; exact Road.sound_eq_zero.mpr e))

theorem Carrier.price [FourierTheory] (hv : Carrier f n v p) {r}
    (pr : ∀ x, Price r (f.road.wheel v p x)) :
    Price r (f.road.band ℓ v p) := by
  unfold Carrier at hv
  refine ((Price.phase _).smul ?_).mono (zero_add r).ge
  exact price_fourierCoeffZ (hv.lifts.mono (Set.subset_univ _)) (fun x _ => pr x) _

theorem Carrier.ctrl [FourierTheory] (k : f.road.Keyed) {w : K → Cyl → KM}
    (hw : ∀ s, Carrier f n (w s) p)
    (hol : ∀ x, Hol (fun s => f.road.wheel (w s) p x) (disc 0 t)) :
    Hol (fun s => f.road.band ℓ (w s) p) (disc 0 t) := by
  unfold Carrier at hw
  simp only [Road.band]
  refine Hol.smul' (.const _) ?_
  intro b hb hd
  exact (arc_iff_fourierCoeffZ (f := fun r => f.road.wheel (w (b r)) p)
    (fun _ _ => (hw _).lifts)
    (fun _ _ => (hw _).period)).mp (fun _ => hol _ hb hd) _ (k.pair_int ℓ)

theorem band_entry (i j) :
    f.road.band ℓ v p i j =
      KC.phase (-f.road.arg ℓ (origin p)) *
        f.road.chime (fun x => f.road.wheel v p x i j) ℓ :=
  (congrFun (Road.band_linear (R := f.road) (ℓ := ℓ) (Matrix.entryLinearMap KC KC i j) v) p).symm

theorem band_symm (hv : ∀ x, (f.road.wheel v p x).IsSymm) :
    (f.road.band ℓ v p).IsSymm := by
  ext i j : 1
  rw [Matrix.transpose_apply, band_entry, band_entry]
  have e : (fun x => f.road.wheel v p x j i) = (fun x => f.road.wheel v p x i j) :=
    funext fun x => (hv x).apply i j
  rw [e]

theorem band_pair (k : f.road.Keyed) {w}
    (hv : ∀ x, f.road.wheel w p x = (f.road.wheel v p x).map conj) :
    f.road.band (-ℓ) w p = (f.road.band ℓ v p).map conj := by
  ext i j : 1
  simp only [Matrix.map_apply, band_entry, hv, map_mul, KC.conj_phase, Road.chime_conj k,
    k.arg_neg, neg_neg]

theorem band_ne {a} (d : Duplex f F t v u L B)
    (k : f.road.Keyed) (hv : Carrier f n v (f.c.place a u)) [FourierTheory] (θ) :
    f.road.band ℓ v (f.c.place a u) ≠ 0 ↔
      proj f F ℓ t θ a (f.c.b.pocketChart u) ≠ 0 := by
  have e := d.stage k hv θ ℓ
  rw [Road.stage_def] at e
  have inj : Function.Injective L :=
    Function.LeftInverse.injective (g := B) d.inv
  exact (not_congr (by
    rw [← inj.eq_iff (a := proj f F ℓ t θ a _), e, map_zero, smul_eq_zero]
    simp; rfl))

/-- A pure y-deck turn through the taper. -/
theorem band_deck (w : f.Won)
    (hp : Price (0.01* f.c.ω) p.2.1) {y} (hy : f.c.DeckY y)
    (hw : f.road.wheel v (p + (0, 0, y)) = f.road.wheel v p) :
    f.road.band ℓ v (p + (0, 0, y)) = f.road.band ℓ v p := by
  rw [Road.band_sound, Road.band_sound, hw, Road.sound, Road.sound]
  congr 1
  apply turn_phase
  simp only [Road.tuning, Road.arg_def, origin, Prod.fst_add, add_zero, Prod.snd_add]
  rw [← neg_sub', add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, Turn, neg_div]
  exact IntK.neg (w.space_deck hp hy ℓ)

end Duplex

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Shuttle
