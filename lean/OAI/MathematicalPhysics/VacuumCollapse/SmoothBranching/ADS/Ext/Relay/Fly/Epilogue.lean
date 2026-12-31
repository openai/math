module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Adjustment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Waketide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Ending
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Closing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Lining
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Finance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlacierChock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlacierPass
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Epilogue: final glider clearance and pose checks

After a bit of environment preparation (`makeCeiling`, `funded`):

Geometry for comparing two glider pencils, especially when images
coincide. This is for weak clearance around the A layer of ADS
rgeo, notably roll with phase slip and persistence on high marker;
compare the same-tube case with drift in ADS breact.

We reduce this comparison to a small set of criteria about
the change of viewing coordinates: `Stunt.Aligned`,
`Stunt.Pairing`.

Then we complete the glider layer checks (`Closing`): see
`Stagecast.Finale`. After checking the pair conditions, we
fold them into the final checks using `Waketide`. We then verify
the outstanding readiness hypothesis on pairs, culminating
in the two-year viewing-coordinate comparison `years`
(carry the second-year view through the reverse camera
of the first year with high precision).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped KArith RealArith
section
open Ultra ZoomCalc DSL Geod T.Glide Stage Silo Rotate

public section
variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

/-! ## Preparing the environment -/

@[instance_reducible, expose] def makeCeiling : Ceiling where
  val := min 1e-200 (min FlightTheory.threshold Cinema.threshold)
  pos := lt_min (by norm_num) (lt_min FlightTheory.pos Cinema.pos)
  tiny := min_le_left ..

section
attribute [local instance] makeCeiling

theorem funded : Funded where
  flight := le_trans (min_le_right ..) (min_le_left ..)
  camera := le_trans (min_le_right ..) (min_le_right ..)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.makeCeiling SmoothBranching.ADS.Ext.Relay.Fly.funded

end

/-! ## Directions

For the glider layer's weak overlap criterion, two rays
through a common bright point need to have nearly parallel
directions. It suffices to know the launches nearly determine
each other throughout brightness.

To see this, vary along the first ray for a tiny time interval
and observe using the second chart backwards. Then differentiate.
-/

namespace Stunt
open Stave Lens

variable [Zoom]

variable {w p : ℝ}

theorem share {g : Chart K} (hg : g.Legal) {x} (h : Bright (g.pad x)) :
    ∃ j, Bright (g.share j x) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le
    (f := fun _ : Branch => (1 : K) / 1000) (g := fun j => g.share j x) Finset.univ_nonempty
    (by rw [hg.sum_share h.pos]; norm_num [Branch])
  exact ⟨j, Bright.milli hj⟩

section
variable [ArcTheory]

theorem persist {A : Type} [AddCommGroup A] [Module K A] [Arcs A] [Prices A] [Cart A]
    {x y : A} {f : A → K} (u : Hol f (disc w x)) (h : ∀ z, f z ∈ Set.Icc 0 1)
    (hx : Bright (f x)) (hy : y ∈ disc w x) : Bright (f y) := by
  apply hx.congr
  apply High.mono (u.high_sub_disc (p := 0) (fun z _ => ?_) hy (by simp) (mem_disc.mp hy))
    (by simp)
  exact Price.one.of_abs_le (by rw [abs_of_nonneg (h _).1, abs_one]; exact (h _).2)

/-- A little chart data. -/
structure Image (w : ℝ) (f : Shot K) : Prop where
  nonneg : 0 ≤ w
  rich : f.chart.Rich w w
  embark {p a} : w ≤ p → Bright (f.chart.light a) →
    Set.MapsTo f.chart.pos (disc (p+w) a) (disc p (f.chart.pos a))
  land {p x j} : w ≤ p → Bright (f.chart.pad x) → Bright (f.chart.share j x) →
    Set.MapsTo (f.chart.back j) (disc (p+w) x) (disc p (f.chart.back j x))
  head {a} : Bright (f.chart.light a) → f.head 0 a = difZ f.chart.pos a (0, 1)

theorem image [ChartTheory] {ρ : Type} [Finite ρ] {F : (ρ → K) → Shot K}
    {r h} (hF : Shot.Quality h r F) (h₀ : 0 ≤ r.b) (v) : Image r.b (F v) := by
  have hv := hF.chart.chartVision h₀ h₀
  have leg := hv.rich v
  refine ⟨h₀, leg, ?_, ?_, ?_⟩
  · intro _ _ hp ha b hb
    exact (mem_disc.mp (hv.maps_embark hp (v := v) (visible_iff.mpr ha) (a := _) (show
      (v, b) ∈ disc _ _ from High.pair (by simp) (mem_disc.mp hb)))).snd
  · intro _ _ j hp hx hj y hy
    exact (mem_disc.mp (hv.maps_land hp (v := v) (j := j) (visible_iff.mpr hx)
      (visible_iff.mpr hj) (show (v, y) ∈ disc _ _ from High.pair (by simp) (mem_disc.mp hy)))).snd
  · intro a ha
    apply difZ_congr
    filter_upwards [NearZ.disc r.b a] with b hb
    have h := persist (leg.light_reg.hol a) leg.light ha hb
    apply ((hF.meets v).center _).zero
    rw [Shot.Filled, (hF.meets v).aperture.extend h.pos]
    exact bright_one

variable {f g : Shot K} {a b : Coord K} {z : ℝ}

def Meets (f g : Shot K) (a b : Coord K) : Prop :=
  Bright (f.chart.light a) ∧ Bright (g.chart.light b) ∧ f.chart.pos a = g.chart.pos b

/-- Along one ruling, launches are determined locally up to small error. -/
def Pins (p : ℝ) (f g : Shot K) : Prop :=
  ∀ ⦃a b c d⦄, Meets f g a b → Meets f g c d → c.1 = a.1 →
    High 0 (d.1 - b.1) → Price p (d.1 - b.1)

theorem parallel (hf : Image w f) (hg : Image z g)
    (hw : w ≤ p) (hz : z ≤ p) (pin : Pins (100*p) f g) (hm : Meets f g a b) :
    ∃ d : Coord K, f.head 0 a = difZ g.chart.pos b d ∧ Price (90*p) d.1 := by
  let x := f.chart.pos a
  have pad : Bright (g.chart.pad x) := by
    rw [show x = _ from hm.2.2, hg.rich.pad_at hm.2.1.pos]; exact hm.2.1
  obtain ⟨j, hj⟩ := share hg.rich.toLegal pad
  let l : K → Coord K := fun t => (a.1, t)
  let y := f.chart.pos ∘ l
  let u := g.chart.back j ∘ y

  let D := disc (10*p) a.2
  have center : a.2 ∈ D := by simp [D]
  have hp := hf.nonneg.trans hw
  have lbl : ∀ {r}, r ≤ 10*p → Set.MapsTo l D (disc r a) := by
    intro r hr t ht
    exact High.pair (show High r (a.1-a.1) by simp) ((mem_disc.mp ht).mono hr)
  have img : ∀ {r}, r ≤ 5*p → Set.MapsTo y D (disc r x) := by
    intro r hr t ht
    exact disc_anti hr (hf.embark (by rarith [hw, hp]) hm.1 (lbl (by rarith [hw, hp]) ht))
  have lw := lbl (r := w) (by rarith [hw, hp])
  have yz := img (r := z) (by rarith [hz, hp])

  have hy : Hol y D := (hf.rich.pos.hol a).comp (.pair (.const _) .id) lw
  have hu : Hol u D := ((hg.rich.back j).hol x).comp hy yz
  have meets {t} (ht : t ∈ D) : Meets f g (l t) (u t) := by
    have h₁ := persist (hf.rich.light_reg.hol a) hf.rich.light hm.1 (lw ht)
    have h₂ := persist (hg.rich.pad_reg.hol x) hg.rich.pad pad (yz ht)
    have h₃ := persist ((hg.rich.share_reg j).hol x) (hg.rich.share j) hj (yz ht)
    exact ⟨h₁, (hg.rich.light_back h₂.pos h₃.pos).symm ▸ h₂, (hg.rich.pos_back h₂.pos h₃.pos).symm⟩

  let d := difZ u a.2 1
  have du : HasDifZ u a.2 1 d := (hu.at_disc center).hasDifZ _
  refine ⟨d, ?_, ?_⟩
  · have same : g.chart.Same b (u a.2) := ⟨hm.2.1.pos, (meets center).2.1.pos,
      hm.2.2.symm.trans (meets center).2.2⟩
    have dl : HasDifZ l a.2 1 (0, 1) := .pair (.const _) .id
    have dy : HasDifZ y a.2 1 (difZ f.chart.pos a (0, 1)) :=
      dl.comp ((hf.rich.pos.hol a).at_disc (lw center))
    rw [hf.head hm.1, hg.rich.deck_dif same, ← dy.difZ,
      ← (du.comp ((hg.rich.pos.hol (u a.2)).at_disc (by simp))).difZ]
    apply difZ_congr
    filter_upwards [NearZ.disc (10*p) a.2] with t ht
    exact (meets ht).2.2
  · let F := fun t => (u t).1 - (u a.2).1
    have hF : Hol F D := hu.fst.sub (.const _)
    have price (t) (ht : t ∈ D) : Price (100*p) (F t) := by
      apply pin (meets center) (meets ht) rfl
      exact (mem_disc.mp (hg.land hz pad hj (img (by rarith [hz, hp]) ht))).fst.mono hp
    have dF : HasDifZ F a.2 1 d.1 := by simpa using du.fst.sub (.const (u a.2).1)
    rw [← dF.difZ]
    exact (hF.price_difZ_disc price center .one).mono (by rarith [])

theorem direction (hf : Image w f) (hg : Image z g)
    (hw : w ≤ p) (hz : z ≤ p) (pin : Pins (100*p) f g) (hm : Meets f g a b)
    (ha : Low p (f.time a)) (hb : Low p (g.time b)) :
    Price (4*p) (f.dir a - g.dir b) := by
  have hp := hf.nonneg.trans hw
  obtain ⟨d, hd, hd'⟩ := parallel hf hg hw hz pin hm
  have hol := (hg.rich.pos.hol b).at_disc (y := b) (by simp)

  let E := f.head 0 a - d.2 • g.head 0 b
  have form : E = difZ g.chart.pos b (d.1, 0) := by
    unfold E
    rw [hd, hg.head hm.2.1, ← hol.difZ_dir_smul,
      ← hol.difZ_dir_sub]
    congr 1
    apply Prod.ext <;> simp
  have err : Price (80*p) E := by
    have r := ExactPrice.mon (90*p)
    have h : Price 0 ((mon (90*p))⁻¹ • (d.1, (0 : K))) :=
      (r.low.inv.smul (hd'.pair .zero)).mono (by rarith)
    have j := r.price.smul (hg.rich.dif_pos hm.2.1.pos h)
    rw [hol.difZ_dir_smul, smul_inv_smul₀ r.low.ne_zero, ← form] at j
    exact j.mono (by rarith [hz, hp])
  have normalize : f.dir a - g.dir b = (f.time a)⁻¹ • (E - E 0 • g.dir b) := by
    rw [show E 0 = f.time a - d.2 * g.time b by rfl]
    unfold E Shot.dir
    rw [sub_smul, mul_smul, smul_inv_smul₀ hb.ne_zero, sub_sub_sub_cancel_right,
      smul_sub, inv_smul_smul₀ ha.ne_zero]
  have dir : Price (-(2*p)) (g.dir b) := by
    unfold Shot.dir
    rw [hg.head hm.2.1]
    exact (hb.inv.smul (hg.rich.dif_pos hm.2.1.pos (.pair .zero .one))).mono (by rarith [hz])
  have h : Price (50*p) (E - E 0 • g.dir b) :=
    (err.mono (by rarith [hp])).sub (((err.apply 0).smul dir).mono (by rarith [hp]))
  rw [normalize]
  exact (ha.inv.smul h).mono (by rarith [hp])

end

/-! ## Keeping track of the deck ambiguity -/

open Wing (sign)
variable {e i : Bool}

/-- Undo sign convention on labels. -/
def key (e : Bool) (l : Launch K) : Launch K :=
  fun j => if j = 2 then l j else sign e * l j

theorem key_key (l) : key e (key e l) = l := by
  ext j
  cases e <;> simp +contextual [key, sign]

theorem key_add (l m) : key e (l+m) = key e l + key e m := by
  ext j; by_cases j = 2 <;> simp [key, *, mul_add]

theorem key_sub (l m) : key e (l-m) = key e l - key e m := by
  ext j; by_cases j = 2 <;> simp [key, *, mul_sub]

theorem key_high {l : Launch K} (h : High p l) (e) : High p (key e l) := by
  refine high_pi_iff.mpr fun j => ?_
  unfold key
  have := h.apply j
  split
  · exact this
  · cases e <;> simp [sign, this]

theorem key_arc {l : K → Launch K} (h : Arc l) (e) : Arc (fun t => key e (l t)) := by
  refine arc_pi_iff.mpr fun j => ?_
  by_cases j = 2
  · simpa [key, *] using h.apply j
  · simpa [key, *] using (Arc.const (sign e : K)).mul (h.apply j)

structure Coil (u : Launch K) : Prop where
  turn : Turn (u 0)
  time : u 1 = 0
  last : u 2 = 0

/-- Warp up to high price. -/
def Lag (p : ℝ) (u : Launch K) : Prop :=
  ∃ n, Coil n ∧ High p (u-n)

variable {u v : Launch K}

theorem Coil.sub (h : Coil u) (g : Coil v) : Coil (u-v) := by
  constructor
  · rw [Turn, Pi.sub_apply, sub_div]
    exact IntK.sub h.turn g.turn
  · rw [Pi.sub_apply, h.time, g.time, sub_self]
  · rw [Pi.sub_apply, h.last, g.last, sub_self]

theorem whole {x : K} (hx : IntK x) (g : High 0 x) : x = 0 := by
  rcases lt_trichotomy x 0 with h|h|h
  · exact False.elim ((bright_one.gt_high g.neg).not_ge (by karith [hx.add_one_le .zero h]))
  · exact h
  · exact False.elim ((bright_one.gt_high g).not_ge (by simpa using IntK.zero.add_one_le hx h))

theorem Coil.zero (h : Coil u) (g : High 0 u) : u = 0 := by
  have pi : Low 0 (2*K.pi) := .of_abs_le ExactPrice.pi_const.low
    (by rw [abs_mul, abs_two]; karith [abs_nonneg K.pi])
  ext j; fin_cases j
  · have eq := whole h.turn (by simpa using (g.apply 0).div pi)
    exact (div_eq_zero_iff.mp eq).resolve_right pi.ne_zero
  · exact h.time
  · exact h.last

theorem Lag.sub (h : Lag p u) (g : Lag p v) : Lag p (u-v) := by
  obtain ⟨m, hm, eu⟩ := h
  obtain ⟨n, hn, ev⟩ := g
  exact ⟨m-n, hm.sub hn, by rw [sub_sub_sub_comm]; exact eu.sub ev⟩

theorem Lag.high (h : Lag p u) (hp : 0 ≤ p) (g : High 0 u) : High p u := by
  obtain ⟨m, hm, e⟩ := h
  rw [hm.zero (by simpa using g.sub (e.mono hp)), sub_zero] at e
  exact e

theorem pins {f g : Shot K} (hp : 0 ≤ p)
    (lag : ∀ {a b}, Meets f g a b → Lag p (key e a.1 - key i b.1)) :
    Pins p f g := by
  intro a b c d hab hcd eq h₀
  have h := (lag hab).sub (lag hcd)
  rw [eq, sub_sub_sub_cancel_left, ← key_sub] at h
  have h := key_high (h.high hp (key_high h₀ i)) i
  rw [key_key] at h
  exact h.price

/-! ## Rolling the strips

The tile at a guard is a fixed linear function of two label components.
After undoing the signs it is the same linear function even for the
opposite pen. So the pair-slip just uses key differences; now we can
handle rolling in the overlap, even with probe path arguments.
-/

section
variable [Request] [Design]

variable (k : Wheel K) (j : Year.Color) (c : K)

theorem grid_key (l) :
    k.grid j c (key e l) = sign e * k.grid j c l := by
  simp [Wheel.grid, key]
  karith

theorem grid_sub (l m) :
    k.grid j c (l-m) = k.grid j c l - k.grid j c m := by
  simp only [Wheel.grid, Pi.sub_apply]; karith

theorem grid_smul (a : K) (l) :
    k.grid j c (a • l) = a * k.grid j c l := by
  simp only [Wheel.grid, Pi.smul_apply, smul_eq_mul]; karith

theorem grid_arc {l : K → Launch K} (h : Arc l) :
    Arc (fun t => k.grid j c (l t)) :=
  ((Arc.const _).mul (h.apply 0)).add ((Arc.const _).mul (h.apply 1))

/-- Rather than price the coefficients directly, apply the
required tile derivative bound to a Killing line. -/
theorem grid_price {ρ : Type} [Finite ρ] {F : (ρ → K) → Shot K}
    {r a v} (rate : Shot.Rates w r F v a)
    (tile : ∀ l, l 2 = a.1 2 → (F v).tile l = k.grid j c l) (hu : Price p u) :
    Price (p-w) (k.grid j c u) := by
  let b := (mon p)⁻¹ • u
  let d : Launch K := fun i => if i = 2 then 0 else b i
  have hb : Price 0 b := ((ExactPrice.mon p).low.inv.smul hu).mono (by rarith)
  have hd : Price 0 d := price_pi_iff.mpr fun i => by
    unfold d; split
    · exact .zero
    · exact hb.apply i

  have line :
      difZ (fun t => k.grid j c a.1 + t * k.grid j c b) (0 : K) 1 = k.grid j c b := by
    simpa using ((HasDifZ.const (x := (0 : K)) (v := 1) (k.grid j c a.1)).add
      (HasDifZ.id.mul (.const (k.grid j c b)))).difZ

  have eq :
      difZ (fun z : (ρ → K) × Launch K => (F z.1).tile z.2) (v, a.1) (0, d) =
        k.grid j c b := by
    rw [← line]
    refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_zero, add_zero, smul_eq_mul, mul_one, zero_add]
    rw [tile _ (by simp [d]), Wheel.grid_add, grid_smul]
    simp [d, Wheel.grid]

  have h := (ExactPrice.mon p).price.mul (rate.tile (.pair .zero hd))
  rw [eq, ← grid_smul, smul_inv_smul₀ (ExactPrice.mon p).low.ne_zero] at h
  exact h.mono (by rarith)

variable {k j c} {τ ratio : K}

theorem grid_int (h : k.Periodic j c τ ratio) (g : Coil u) :
    IntK (k.grid j c u / τ) :=
  h.tile _ g.turn (by rw [g.time]; simp [Turn])

theorem grid_phase (h : k.Periodic j c τ ratio) {q s' : ℝ}
    (g : Lag p u) (bounds : ∀ l, Price p l → Price (p-w) (k.grid j c l))
    (scale : Low q τ) (fee : s' < p-w-q) :
    ∃ n, IntK n ∧ High s' (k.grid j c u / τ - n) := by
  obtain ⟨v, hv, e⟩ := g
  refine ⟨_, grid_int h hv, ?_⟩
  rw [← sub_div, ← grid_sub]
  exact ((bounds _ e.price).div scale).high fee

end

/-! ## Decoding a key from any view -/

theorem Coil.keyed (h : Coil u) (e) : Coil (key e u) := by
  constructor
  · change Turn (sign e * u 0)
    cases e
    · simpa only [sign, one_mul] using h.turn
    · rw [sign, neg_one_mul, Turn, neg_div]
      exact IntK.neg h.turn
  · simp [key, h.time]
  · exact h.last

theorem key_relabel (a) : key i (relabel e i a).1 = key e a.1 := by
  ext j
  cases i <;> fin_cases j <;> simp [key, relabel, sign]

end Stunt

namespace Stunt
variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory]
variable [Zoom]
variable {h : Hall K} {dw : ℝ} {u v : View} {m : Model} {e : Bool}

def code (h : Hall K) (v : View) : Launch K :=
  let m := v.leg.pair
  let e := v.leg.bit
  key e ((Table.of h m).entry h m e v).1

structure Reader (h : Hall K) (dw : ℝ) : Prop where
  circuit (m : Model) (e : Bool) : Circuit h m (Table.of h m) e dw
  rules : ViewRules h

namespace Reader

theorem read (R : Reader h dw) {a}
    (hu : u.Span h) (ha : (Table.of h m).view h m e a = u) :
    code h u = key e a.1 := by
  have leg : u.leg = m.leg e := ha ▸ rfl
  have pair : u.leg.pair = m := by rw [leg, Leg.pair_leg]
  let i := u.leg.bit
  have eq : m.leg i = m.leg e :=
    ((congrArg (fun b : Model => b.leg i) pair.symm).trans (Leg.runs _)).trans leg
  have cast : (Table.of h m).view h m i (relabel e i a) = u :=
    ((R.circuit m e).swap eq (ha.symm ▸ hu)).trans ha
  have entry := (R.circuit m i).entry_cast (a := relabel e i a) (cast.symm ▸ hu)
  rw [cast] at entry
  dsimp only [code]
  rw [pair, entry, key_relabel]

theorem deck (R : Reader h dw) (hu : u.Span h) (hv : v.Span h)
    (eq : u.cart h.ann = v.cart h.ann) :
    Coil (code h u - code h v) := by
  have leg := (R.rules.uniq hu hv eq).1
  let m := v.leg.pair
  let i := v.leg.bit
  have C := R.circuit m i
  have vu := C.cast_entry hu (leg.trans (Leg.runs _).symm)
  have vv := C.cast_entry hv (Leg.runs _).symm
  have hd := C.deck (a := (Table.of h m).entry h m i u)
    (b := (Table.of h m).entry h m i v)
  rw [vu, vv] at hd
  obtain ⟨e₂, e₁, -, turn⟩ := (hd hu hv).mp eq
  rw [R.read hu vu, R.read hv vv, ← key_sub]
  exact Coil.keyed ⟨turn, sub_eq_zero.mpr e₁, sub_eq_zero.mpr e₂⟩ i

theorem read_frame {j d a} (R : Reader h dw)
    (hu : u.Span h) (eq : Drum.frame h j e d a = u) :
    code h u = key e a.1 :=
  R.read hu (m := model j) (e := e) (a := scaleTime h d.gain a) eq

theorem realize {j : Year.Color} (R : Reader h dw) (hu : u.Span h)
    (leg : u.leg = (model j).leg e) (d : Drum) (gain : ∀ x, d.gain x ≠ 0) :
    ∃ a, Drum.frame h j e d a = u := by
  let b := (Table.of h (model j)).entry h (model j) e u
  refine ⟨⟨b.1, b.2 / d.gain (level h.ann b.1)⟩, ?_⟩
  dsimp only [Drum.frame, scaleTime]
  rw [mul_div_cancel₀ _ (gain _)]
  exact (R.circuit ..).cast_entry hu leg

open ZoomCalc.Cart

theorem lip [GenericTheory] (R : Reader h dw)
    (hu : u.Span h) (hv : v.Span h) (leg : u.leg = v.leg) {p z}
    (g : High p (u.q - v.q)) (fee : Price z (tax h)) :
    High (z+p) (code h u - code h v) := by
  dsimp only [code]
  rw [leg, ← key_sub]
  have bound := (R.circuit v.leg.pair v.leg.bit).lip hu hv
    (leg.trans (Leg.runs _).symm) (Leg.runs _).symm
  have e := (fee.mul_high (high_size.mpr g)).of_abs_le
    (((abs_of_nonneg (size_nonneg _)).trans_le bound).trans (le_abs_self _))
  exact key_high (high_size.mp e).fst _

end Reader

end Stunt
namespace Stunt
open Lens
open Wing (sign)
variable [Request] [Design] [Forecast] [PiecerAll]
variable [Zoom]

/-- Weak clearance: compute a tile phase of a using b's label.
In this pair's overlap it will nearly match a's actual tile phase
(in the sense needed for a roll). -/
def pact (a : Take) (i : Bool) : Spark.Bond K :=
  ⟨true, fun v l => sign i * (a.half i v).shot.tile l / a.tau⟩

theorem uniform {a : Take} {t : Toll} (h : a.Solo t) (i) {p : ℝ}
    (hp : bid (a.gear t) ≤ p) :
    UniformZ p (Function.uncurry (pact a i).roll) := by
  have tile : UniformZ (bid (a.gear t))
      (fun z : K × Launch K => (a.half i z.1).shot.tile z.2) :=
    (h.fit.broad i).platform.tile
  change UniformZ p (fun z : K × Launch K => sign i * (a.half i z.1).shot.tile z.2 / a.tau)
  simp only [div_eq_mul_inv]
  exact ⟨.mul (.mul (.const _) tile.lifts) (.const _),
    fun x => .mul (.mul (.const _) ((tile.hol x).mono (disc_anti hp))) (.const _)⟩

variable [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Spindle]

structure Strips (a : Take) : Prop where
  cut : Cut a
  bare (e v) : (a.half e v).bare = spindleBare a e v

variable {a : Take} {c : K} {e i : Bool}

/-- Through post c on a strip. -/
abbrev label (a : Take) (l : Launch K) (c : K) :=
  spindleGuard a 46 (level a.b.hall.ann l) c

abbrev grid (a : Take) (c : K) :=
  (wheel a.b).grid a.color c

namespace Strips
variable (s : Strips a)
include s

theorem tau (e v) : (a.half e v).shot.tau = a.tau := by
  change (a.half e v).bare.tau = _
  rw [s.bare, s.cut.tau]

theorem tile {l} (h : label a l c) (e v) :
    (a.half e v).shot.tile l = grid a c l := by
  change (a.half e v).bare.fringe.tile l = _
  rw [s.bare, s.cut.fringe]
  dsimp only [Wheel.fringe]
  have eq := (s.cut.phase.field h).1
  unfold tape at eq
  rw [eq]
  rfl

theorem roll {l} (h : label a l c) (i v) :
    (pact a i).roll v l = grid a c (key i l) / a.tau := by
  dsimp only [pact, grid]
  rw [s.tile h, grid_key]

theorem slip {x y : Coord K} (h : label a x.1 c) (g : label a y.1 c) (e i v) :
    Spark.slip e (a.half e v) ((pact a i).roll v) x y =
      grid a c (key e x.1 - key i y.1) / a.tau := by
  rw [Spark.slip, s.roll g, Shot.theta, s.tile h, s.tau, ← mul_div_assoc, ← sub_div]
  unfold grid
  rw [grid_sub, grid_key, grid_key]

theorem phase {x y : Coord K} {w p q z : ℝ}
    (h : label a x.1 c) (g : label a y.1 c)
    (lag : Lag p (key e x.1 - key i y.1))
    (fee : z < p-w-q) (scale : Low q a.tau) {r v}
    (rate : Shot.Rates w r (fun _ : Empty → K => (a.half e v).shot) 0 x) :
    ∃ n, IntK n ∧
      High z (Spark.slip e (a.half e v) ((pact a i).roll v) x y - n) := by
  rw [s.slip h g]
  refine grid_phase (s.cut.periods h.1 h.2.1) lag
    (fun _ hu => grid_price _ _ _ rate ?_ hu) scale fee
  intro l hl
  exact s.tile (by simpa only [label, level, hl] using h) e v

theorem agree {x y} (h : label a x c)
    (coil : Coil (key i x - key i y)) (v) :
    IntK ((pact a i).roll v x - (pact a i).roll v y) := by
  have eq : y 2 = x 2 := (sub_eq_zero.mp coil.last).symm
  have g : label a y c := by simpa only [label, level, eq] using h
  rw [s.roll h, s.roll g, ← sub_div]
  unfold grid
  rw [← grid_sub]
  exact grid_int (s.cut.periods h.1 h.2.1) coil

end Strips
end Stunt

/-! ## Keeping the high mark across the overlap -/

namespace Stunt

open Spark Stave

variable [Zoom]

theorem Lag.last {p : ℝ} {l} (h : Lag p l) : High p (l 2) := by
  obtain ⟨m, hm, e⟩ := h
  simpa only [Pi.sub_apply, hm.last, sub_zero] using e.apply 2

theorem bright {x : K} (h : NearOne x) : Bright x :=
  ⟨1 / 2, by norm_num, h _ (by norm_num)⟩

theorem close {x y : K} (h : NearOne x) (g : High 0 (y-x)) : NearOne y := by
  intro t ht
  obtain ⟨s, ht, hs⟩ := exists_between ht
  have d := (Bright.real (sub_pos.mpr ht)).gt_high g.sub_symm
  rw [map_sub] at d
  exact (sub_lt_sub_iff_right _).mp (show K.real t - x < y - x by karith [d, h _ hs]) |>.le

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory]
variable [Cinema] [Spindle] [Show] [PiecerAll]
variable {a b : Take} {t : Toll} {v : K} {w p : ℝ} {e i : Bool} {x y : Coord K}

/-- At a point in the haze. -/
def Glow (a : Take) (e : Bool) (v : K) (x : Coord K) : Prop :=
  0 < (a.half e v).haze a.short x

abbrev Hood (a : Take) : View → Prop :=
  Viewer.Envelope a.b.hall a.b.slip.dial a.crop

abbrev aim (a : Take) (v : K) := observed a.b.hall (a.b.nom v)
abbrev index (a : Take) := code a.b.hall

structure Soloist (a : Take) (t : Toll) : Prop where
  read : ∃ w, Reader a.b.hall w
  gap : 0 < gap a.b.hall
  inj (v : K) : Function.Injective (viewer a.b.hall (a.b.nom v)).map
  solo : a.Solo t
  paint : ∃ P, Illuminated a P

namespace Soloist
variable (s : Soloist a t)
include s

theorem span {u} (hu : Hood a u) : u.Span a.b.hall :=
  ⟨hu.good.1, lt_of_lt_of_le (mul_pos (by norm_num) s.gap) hu.good.2⟩

theorem light (h : 0 < (a.half e v).light x) : Glow a e v x :=
  zero_lt_one.trans_eq (((s.solo.fit.broad e).groom v).haze_light a.short h).symm

theorem mark (h : 0 < (a.half e v).mark a.short x) : Glow a e v x :=
  zero_lt_one.trans_eq (((s.solo.fit.broad e).groom v).haze_mark h).symm

theorem ink (h : Glow a e v x) : (a.half e v).ink x = 1 :=
  ((s.solo.fit.broad e).groom v).check (.inl (.inl ⟨_, h⟩))

theorem seen : Seen a :=
  let ⟨_, hp⟩ := s.paint
  hp.seen

theorem shows (h : Glow a e v x) :
    Hood a (frame a e x) ∧ aim a v (frame a e x) = (a.half e v).win.pos x :=
  (s.seen.lights e v).shows (.inr (.inr ⟨_, h⟩))

theorem framed (h : Glow a e v x) : Framed a e x :=
  let ⟨_, hp⟩ := s.paint
  hp.ink e v (zero_lt_one.trans_eq (s.ink h).symm)

theorem stamped (h : Glow a e v x) : index a (frame a e x) = key e x.1 :=
  let ⟨_, r⟩ := s.read
  r.read_frame (s.span (s.shows h).1) rfl

theorem deck (h : Glow a e v x) (g : Glow a i v y)
    (eq : (a.half e v).win.pos x = (a.half i v).win.pos y) :
    Coil (key e x.1 - key i y.1) := by
  obtain ⟨_, r⟩ := s.read
  rw [← s.stamped h, ← s.stamped g]
  rw [← (s.shows h).2, ← (s.shows g).2] at eq
  exact r.deck (s.span (s.shows h).1) (s.span (s.shows g).1) (s.inj v eq)

/-- Shift the mark to any appropriate angle and nearby launch
depth. Compare at the original affine time to see the radial
amplitude must still be near one. -/
theorem shift [ArcTheory] {u : View}
    (hu : u.Span a.b.hall) (leg : u.leg = (model a.color).leg e)
    (with_ : Within a a.short u)
    (inc : High (ask (a.gear t)) (index a u 2 - x.1 2))
    (h : NearOne ((a.half e v).mark a.short x)) :
    HighMark a.short (fun e => a.half e v) (aim a v u) := by
  obtain ⟨P, hp⟩ := s.paint
  obtain ⟨_, r⟩ := s.read
  obtain ⟨z, ez⟩ := r.realize hu leg (drum a) (fun l =>
    (lt_of_lt_of_le (by norm_num) ((s.seen.lights e v).gain l).1).ne')
  change frame a e z = u at ez
  have dz : High (ask (a.gear t)) (z.1 2 - x.1 2) := by
    unfold index at inc
    rw [r.read_frame hu ez] at inc
    exact inc
  let m : Coord K := (Function.update x.1 2 (z.1 2), x.2)
  have d : High (ask (a.gear t)) ((v, m) - (v, x)) := by
    rw [Prod.mk_sub_mk, sub_self]
    refine High.pair .zero (High.pair (high_pi_iff.mpr fun j => ?_) (by simp [m]))
    by_cases hj : j = 2
    · simpa [m, hj] using dz
    · simp [m, hj]

  have broad : Half.Broad (a.gear t) (a.half e) := s.solo.fit.broad e
  have hi : NearOne ((a.half e v).mark a.short m) := by
    apply close h
    apply High.mono (((broad.mark a.short).hol (v, x)).high_sub_disc (p := 0)
      (fun t _ => ?_) (mem_disc.mpr d) (by simp) d) (by simp)
    have lim := (broad.groom t.1).mark a.short t.2
    exact Price.one.of_abs_le (by rw [abs_of_nonneg lim.1, abs_one]; exact lim.2)
  have hz : NearOne ((a.half e v).mark a.short z) := by
    rw [hp.within e v a.short (ez.symm ▸ with_)]
    intro w hw
    have bound := hp.radial e v a.short m
    rw [show (pair a m).1 = (pair a z).1 by simp [pair, m, level]] at bound
    exact (hi w hw).trans bound
  have eq := (s.shows (s.mark (bright hz).pos)).2
  rw [ez] at eq
  exact ⟨e, z, eq.symm, hz⟩

end Soloist

/-- Enough matching to lift a view of the second lamp through
the first lamp's camera. -/
structure ShuttleView (p : ℝ) (a b : Take) (v : K) (u z : View) : Prop where
  span : u.Span a.b.hall
  leg : u.leg = z.leg
  pos : aim a v u = aim b v z
  height : High p (u.x - z.x)
  match_key : High p (index a u - index b z)
  carry : -3 ≤ z.clear b.b.hall b.b.slip.dial → Within a a.short u

structure Aligned (p : ℝ) (a b : Take) : Prop where
  ride (v : K) {z} : Hood b z → ∃ u, ShuttleView p a b v u z

/-- A match for coincident lamps. -/
structure Twin (p : ℝ) (a b : Take) (e i : Bool) (x y : Coord K) : Prop where
  leg : (model a.color).leg e = (model b.color).leg i
  height : High p (level a.b.hall.ann x.1 - level b.b.hall.ann y.1)
  lag : Lag p (key e x.1 - key i y.1)

namespace Aligned
variable (r : Aligned p a b) (A : Soloist a t) (B : Soloist b t)
include r A B

theorem twin (h : Glow a e v x) (g : Glow b i v y)
    (eq : (a.half e v).win.pos x = (b.half i v).win.pos y) :
    Twin p a b e i x y := by
  obtain ⟨u, s⟩ := r.ride v (B.shows g).1
  have cart := A.inj v (((A.shows h).2.trans eq).trans
    (((B.shows g).2.symm).trans s.pos.symm))
  obtain ⟨_, reader⟩ := A.read
  have span := A.span (A.shows h).1
  have uniq := reader.rules.uniq span s.span cart
  constructor
  · exact uniq.1.trans s.leg
  · change High p ((frame a e x).x - (frame b i y).x)
    rw [uniq.2.1]; exact s.height
  · rw [← A.stamped h, ← B.stamped g]
    exact ⟨index a (frame a e x) - index a u, reader.deck span s.span cart,
      by rw [sub_sub_sub_cancel_left]; exact s.match_key⟩

theorem holds [ArcTheory] (fee : ask (a.gear t) ≤ p) (v : K) (i) :
    Holds a.short (fun e => a.half e v) (b.half i v) := by
  intro y z eq light light'
  rintro ⟨e, x, pos, hm⟩
  have pair := r.twin A B (A.mark (bright hm).pos) (B.light light.pos) pos
  have g := B.light light'.pos
  obtain ⟨u, s⟩ := r.ride v (B.shows g).1
  rw [← (B.shows g).2, ← s.pos]
  apply A.shift s.span (s.leg.trans pair.leg.symm)
    (s.carry ((B.seen.lights i v).short light'.pos)) _ hm
  have mk := s.match_key
  rw [B.stamped g, ← eq] at mk
  have hi := (mk.apply 2).sub pair.lag.last
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at hi
  exact hi.mono fee

end Aligned

/-! ## Bringing the conditions together -/

open Lens

abbrev fee (a : Take) (t : Toll) := (a.costume t).h

structure Starring (a : Take) (t : Toll) : Prop
    extends Soloist a t, Strips a where
  lens (e : Bool) (v : K) :
    Shot.Solo (fee a t) (a.gear t) (a.half e v).shot
  time (e : Bool) (v : K) {x} :
    Bright ((a.half e v).light x) → Low (a.gear t).b ((a.half e v).shot.time x)

theorem Starring.nn (A : Starring a t) : 0 ≤ (a.gear t).b :=
  (A.lens false 0).valid.cap_nonneg.trans (A.lens false 0).valid.cap_le

def reach (a : Take) (t : Toll) :=
  100 * (a.gear t).pitch

/-- The criteria.

We suppose any good view seen through the second glider
can be transferred into the scene of the first glider,
with very high agreement on key and height. This will imply
agreement, even of the key (up to a deck shift), when actually
lit up from both gliders.

Part of that agreement to pay attention to is how close
the two heights are; this is also measured by `reach`, and
has to suffice to transfer through the post of the first
glider (`post`). We won't need this at the second one.

`carry` remembers that the transfer also leaves us within
an angle good for marking (if the second lamp can shine there).

We assume some solo criteria as well, in particular
availability of the branch geometry that made it very
simple to estimate directional agreement.
-/
structure Pairing (a b : Take) (t : Toll) : Prop
    extends Aligned (reach a t) a b where
  left : Starring a t
  right : Starring b t
  widths : (a.gear t).b = (b.gear t).b
  post {x y : Launch K} {c} :
    High (reach a t) (level a.b.hall.ann x - level b.b.hall.ann y) →
    spindleGuard a 45 (level a.b.hall.ann x) c → label a x c ∧ label a y c

namespace Pairing
variable (r : Pairing a b t)
include r

theorem twin (h : Glow a e v x) (g : Glow b i v y)
    (eq : (a.half e v).win.pos x = (b.half i v).win.pos y) :
    Twin (reach a t) a b e i x y :=
  r.toAligned.twin r.left.toSoloist r.right.toSoloist h g eq

theorem pitch : (a.gear t).b ≤ (a.gear t).pitch := by
  rarith [r.left.nn, (r.left.lens false 0).valid.lt_pitch]

theorem dir [ArcTheory] [ChartTheory]
    (h : Bright ((a.half e v).light x)) (g : Bright ((b.half i v).light y))
    (eq : (a.half e v).win.pos x = (b.half i v).win.pos y) :
    Price (4*(a.gear t).pitch) ((a.half e v).shot.dir x - (b.half i v).shot.dir y) := by
  have p := r.pitch
  have q := r.widths ▸ p
  refine direction (image (r.left.lens e v) r.left.nn 0) (image (r.right.lens i v) r.right.nn 0)
    p q ?_ ⟨h, g, eq⟩ ((r.left.time e v h).mono p) ((r.right.time i v g).mono q)
  refine pins (e := e) (i := i) (by rarith [p, r.left.nn]) fun {x y} m => ?_
  exact (r.twin (r.left.light m.1.pos) (r.right.light m.2.1.pos) m.2.2).lag

theorem labels (h : Glow a e v x) (tw : Twin (reach a t) a b e i x y) :
    ∃ c, label a x.1 c ∧ label a y.1 c := by
  obtain ⟨c, hc, -⟩ := (r.left.framed h).2
  exact ⟨c, r.post tw.height hc.post⟩

theorem rolled (e i v) :
    Rolled (a.gear t).cap a.short b.short e (a.half e v) (b.half i v)
      ((pact a i).roll v) := by
  constructor
  · intro x y h g eq
    have hx := r.left.mark h.pos
    have tw := r.twin hx g.pos eq
    obtain ⟨c, a₁, b₁⟩ := r.labels hx tw
    have lens := r.left.lens e v
    have scale : Low (a.gear t).pitch a.tau :=
      r.left.tau e v ▸ (lens.meets 0).tau.low
    have filled : (a.half e v).shot.Filled x := by
      change Bright ((a.half e v).ink x)
      rw [r.left.ink hx]
      exact bright_one
    exact r.left.phase a₁ b₁ tw.lag
      (by unfold reach; rarith [lens.valid.lt_pitch, r.left.nn, lens.valid.cap_le, lens.room])
      scale (lens.rates filled)
  · intro x y z h g eq g' eq'
    have hx := r.left.mark h.pos
    obtain ⟨c, -, b₁⟩ := r.labels hx (r.twin hx g.pos eq)
    exact r.left.agree b₁ (r.right.deck g.pos g'.pos eq'.symm) v

theorem keeps [ArcTheory] (i v) :
    Holds a.short (fun e => a.half e v) (b.half i v) :=
  r.toAligned.holds r.left.toSoloist r.right.toSoloist
    (by unfold ask reach; rarith [r.pitch, r.left.nn]) v i

end Pairing

end Stunt
end

section
namespace Stunt
open ZoomCalc DSL Geod T.Glide Rotate Stage Silo

/-! ## Through axial shifts -/

open Spark Lens Stave

variable [Zoom]

theorem key_offset (e) (r z) : key e (offset r z e) = ![z, r, 0] := by
  ext j
  cases e <;> fin_cases j <;> simp [key, offset, Wing.sign]

variable [Request] [Design] [Forecast] [Block] [PiecerAll]
variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [Show] [Spindle]

section
variable {e i : Bool} {a b : Take} {t : Toll}

theorem Pairing.agree (P : Pairing a b t) (v w i r z) :
    a.Agree b v w i (pact a i).roll (offset r z) (offset r z) := by
  intro e x y h g pos
  have f := P.left.mark h.pos
  obtain ⟨c, hx, hy⟩ := P.labels f (P.twin f g.pos pos)
  let X : Coord K := offsetAt r z e x
  let Y : Coord K := offsetAt r z i y
  have end_ (e) : offset r z e 2 = 0 := by simp [offset]
  have hx' : label a X.1 c := by
    simpa only [label, X, offsetAt, level, Pi.add_apply, end_, add_zero] using hx
  have hy' : label a Y.1 c := by
    simpa only [label, Y, offsetAt, level, Pi.add_apply, end_, add_zero] using hy
  rw [mul_sub, sub_eq_sub_iff_sub_eq_sub]
  change slip e _ _ X Y = slip e _ _ x y
  rw [P.left.slip hx' hy', P.left.slip hx hy]
  simp only [X, Y, offsetAt, key_add, key_offset, add_sub_add_right_eq_sub]

/-- In pose tests use the marker information in Swayed,
not persistent brightness of the mark. -/
theorem Pairing.arc (P : Pairing a b t)
    {r z : K → K} {v : K → K} {x y : Label}
    (meet : ∀ u ∈ delta,
      Glow a e (v u) (x u) ∧ Glow b i (v u) (y u) ∧
      (a.half e (v u)).win.pos (x u) = (b.half i (v u)).win.pos (y u))
    (hx : Arc (fun u => (x u).1 - offset (r u) (z u) e))
    (hy : Arc (fun u => (y u).1 - offset (r u) (z u) i))
    (post : ∃ c, ∀ u ∈ delta, Notches a (x u) c) :
    Arc (fun u => slip e (a.half e (v u)) ((pact a i).roll (v u)) (x u) (y u)) := by
  obtain ⟨c, post⟩ := post
  have g : Arc (fun u => key e (x u).1 - key i (y u).1) := by
    simpa only [key_sub, key_offset, sub_sub_sub_cancel_right] using (key_arc hx e).sub (key_arc hy i)
  refine ((grid_arc (wheel a.b) a.color c g).mul (Arc.const a.tau⁻¹)).congr fun u hu => ?_
  obtain ⟨f, h, pos⟩ := meet _ hu
  obtain ⟨g₁, g₂⟩ := P.post (P.twin f h pos).height (post u hu)
  rw [P.left.slip g₁ g₂, div_eq_mul_inv]

theorem Pairing.double (P : Pairing a b t)
    {v : K → Passport.Sky} {r z : K → K} {x}
    (f : Swayed a t ((a.booth t).pull v) x r z)
    (g : Swayed b t ((b.booth t).pull v) x r z)
    (i) :
    Double t.wide ((a.booth t).pull v) ((b.booth t).pull v) i
      ((pact a i).pull (fun u => v u 2)) x := by
  obtain ⟨_, hf, -, hi⟩ := f
  obtain ⟨_, hg, -, hj⟩ := g
  refine ⟨_, _, _, hf, hg, ?_⟩
  intro e y w h k
  obtain ⟨firm, -, arc, post⟩ := hi _ _ h
  refine ⟨(by intro he; cases he), (by intro he; cases he), fun _ _ _ => firm.sep, fun _ _ => ?_⟩
  refine P.arc (v := fun u => v u 2) (fun u hu => ?_) arc (hj _ _ k).2.2.1 post
  refine ⟨(h.hazy.fires u hu).pos, (k.hazy.fires u hu).pos, ?_⟩
  let j := Passport.wind (v u)
  rw [← j.pos_pos_symm ((a.half _ _).win.pos _), ← j.pos_pos_symm ((b.half _ _).win.pos _)]
  exact congrArg j.pos ((h.pos u hu).trans (k.pos u hu).symm)

theorem Pairing.calm (P : Pairing a b t) {v : K → K} {x}
    (f : Swayed a t ((a.costume t).pull v) x 0 0)
    (g : Swayed b t ((b.costume t).pull v) x 0 0)
    (i) :
    Double t.wide ((a.costume t).pull v) ((b.costume t).pull v) i
      ((pact a i).pull v) x := by
  rw [← Costume.pull_sky_calm] at f g
  have h := P.double f g i
  rw [Take.booth, Take.booth, Costume.pull_sky_calm, Costume.pull_sky_calm] at h
  exact h

def Open (a : Take) (t : Toll) : Prop :=
  ∀ e v x, Bright ((a.half e v).light x) → Low (fee a t) ((a.half e v).shot.separation x)

variable [ArcTheory] [ChartTheory]

theorem Pairing.pledge (P : Pairing a b t) (ho : Open a t) (ha : a.role = .fly) (i) :
    Pledge (a.costume t) (b.costume t) i (pact a i) := by
  have n : 0 ≤ (b.costume t).h := div_nonneg P.right.nn (by norm_num)
  refine ⟨?_, fun _ e v => ⟨?_, fun h g eq => P.dir h g eq⟩,
    ?_, ?_, fun _ e => P.rolled e i, fun _ => P.keeps i⟩
  · intro h; cases h
  · intro x y h _ _
    exact (ho e v x h).mono (le_add_of_nonneg_right n)
  · intro _
    change a.role.tiled = _
    rw [ha]; rfl
  · intro _
    refine uniform P.left.solo i (le_add_of_le_of_nonneg ?_ n)
    exact div_le_div_of_nonneg_left P.left.nn (by norm_num) (by norm_num)

end

/-! ## Putting it together -/

section
variable [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar]
variable [Blend] [Ember] [Waketide] [ReelEnd] [Adjustment]
variable [ArcTheory] [ChartTheory]

def ReadyPairs (p : Province) : Prop :=
  ∀ ⦃g : Ensemble⦄, g.OK p →
    ∀ ⦃d a d' b t⦄, Versus g d a d' b → a.role = .fly → b.role = .fly →
      a.At (g.day d) t → b.At (g.day d') t → Pairing a b t ∧ Open a t

theorem finish {p : Province} (hp : p.OK) (ready : ReadyPairs p) : Finale p := by
  constructor
  case token =>
    intro s hs a t ha h e
    rw [Take.booth, (Ember.dressed hp hs h.pays).stave]
    exact Adjustment.token hp hs ha h e
  case wake =>
    intro s hs a t ha h v x hx
    obtain ⟨_, c, l, -⟩ := Waketide.wake hp hs ha h v x hx
    exact ⟨_, c, l⟩
  case quiet =>
    intro s hs warm a t ha h v x hx
    obtain ⟨_, c, l, -⟩ := Waketide.quiet hp hs warm ha h v x hx
    exact ⟨_, c, l⟩
  case heat => intro s; exact Waketide.heat hp
  case duets =>
    intro g hg d a d' b t vs ha hb h k i
    have hs := hg.day d
    have hs' := hg.day d'
    obtain ⟨P, ho⟩ := ready hg vs ha hb h k
    refine ⟨pact a i, ⟨P.pledge ho ha i, ?_, ?_⟩, ?_, ?_⟩
    · intro _ v w r z _ _
      exact ⟨_, _, ReelEnd.spin hp (h.valid hs) ha v w r z,
        ReelEnd.spin hp (k.valid hs') hb v w r z, P.agree v w i r z⟩
    · intro rank; rw [ha] at rank
      exact False.elim ((by decide : ¬6 ≤ Role.fly.rank) rank)
    · intro v x hx hx'
      exact P.double (Waketide.wake hp hs ha h v x hx)
        (Waketide.wake hp hs' hb k v x hx') i
    · rintro rfl warm v x hx
      have e := h.eq.trans k.eq.symm
      exact P.calm (Waketide.quiet hp hs warm ha h v x hx)
        (Waketide.quiet hp hs warm hb k v x (e ▸ hx)) i
  case rim =>
    intro s hs warm a b t ha hb h k crop short v x hx gentle i
    obtain ⟨_, charge, -, firm⟩ := Waketide.quiet hp hs warm ha h v x hx
    obtain ⟨_, charge', gentle⟩ := gentle
    refine ⟨_, _, _, charge, charge', ?_⟩
    intro e y z f g
    obtain ⟨h₁, h₂, -⟩ := firm _ _ f
    refine Blend.sync hp hs ha hb h k crop short v e i y z
      (fun u hu => (f.pos u hu).trans (g.pos u hu).symm) h₁.pointers ?_ (gentle i g)
    intro u hu
    let half := a.half e ∘ v
    have pos (r) (hr : r ∈ delta) : (half r).win.pos (y r) = x r := f.pos r hr
    dsimp only
    rw [pos u hu, pos 0 zero_mem_delta]
    exact h₂ u hu

end

/-! ## Accounts -/

end Stunt
end

section
namespace Stunt
open ZoomCalc DSL T.Glide Stage Silo

variable [Zoom]

theorem small {x y : K} {p : ℝ} (h : High p x) (g : Low p y) (s : 0 < y) :
    |x| < y := (h.abs_lt g).trans_eq (abs_of_pos s)

variable [Request] [Design] [Forecast]

theorem delta_pos (b : Brochure) : 0 < b.slip.dial.Δ := mon_pos _
theorem delta_cost (b : Brochure) : ExactPrice b.slip.dialPrices.Δ b.slip.dial.Δ := .mon _

variable [Block] [Desk] [Calendar]

abbrev cheap : ℝ := Calendar.dw * s 650

theorem cheap_nn : 0 ≤ cheap :=
  mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _)

theorem rate_delta {y : Slip} (f : Capital y) : cheap < y.dialPrices.Δ := by
  have j : (1 : ℝ) ≤ c 60 := by
    exact_mod_cast (c_pos (q := 60) (by decide))
  have g : cheap < y.year.η := by
    apply lt_of_le_of_lt _ f.η
    exact le_mul_of_one_le_left cheap_nn (by norm_num)
  have i := le_mul_of_one_le_right (cheap_nn.trans g.le) j
  rarith [i, cheap_nn, g, f.Δ]

/-- A few consequences of our expense coverage. -/
structure Bank (b : Brochure) : Prop where
  d : 0 < b.hall.d
  bound : b.hall.d ≤ 1
  cost : ExactPrice Calendar.dw b.hall.d
  delta : cheap < b.slip.dialPrices.Δ

namespace Bank
variable {b : Brochure} (h : Bank b)
include h

theorem low (j : ℚ) (hj : Slot.Valid j) (hj' : j < 650) :
    Low cheap (b.hall.d ^ s j) := by
  apply (h.cost.pow _).low.mono
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) Calendar.dw_nonneg
  exact (Slot.lt_step _).le.trans (s_step hj (by decide) hj')

theorem delta_pos' : 0 < b.slip.dialPrices.Δ := cheap_nn.trans_lt h.delta

theorem high : High cheap b.slip.dial.Δ := (delta_cost b).price.high h.delta

theorem mild : b.slip.dial.Δ ≤ 1 :=
  (le_abs_self _).trans (small (h.high.mono cheap_nn) ExactPrice.one.low zero_lt_one).le

theorem gap : 0 < Fly.gap b.hall := pow_pos h.d _

end Bank

variable [PiecerAll]

structure Backing (a : Take) (t : Toll) : Prop extends Bank a.b where
  pitch : 10 * a.b.slip.dialPrices.Δ < (a.gear t).pitch
  room : Low (a.gear t).pitch
    (Wheel.cutoff a.b.hall a.b.slip.dial a.crop)

namespace Backing

variable {a : Take} {t : Toll} (h : Backing a t)
include h

theorem cost_margin : cheap < (a.gear t).pitch := by
  rarith [h.delta, h.pitch, cheap_nn]

variable [Spindle]

/-- The very small launch discrepancy (even in an encounter between
adjacent years) means that if through a post, both labels are
evaluated through it by the first wheel. -/
theorem post (shelves : (wheel a.b).Shelves a.b.hall a.b.slip.dial)
    {x y : Launch K} {c} (near : High (reach a t) (level a.b.hall.ann x - level a.b.hall.ann y))
    (g : spindleGuard a 45 (level a.b.hall.ann x) c) :
    label a x c ∧ label a y c := by
  have good := shelves.good a.crop
  have r := Strip.Tape.Guard.mono g good (show (45:K) ≤ 46 from by norm_num)
  refine ⟨r, g.1, g.2.1, ?_⟩

  have lower : Low (reach a t) ((tape a.b a.crop).width * c) := by
    have room := h.room
    rw [← shelves.low] at room
    have lc : Low (a.gear t).pitch c :=
      room.of_abs_le (by
        rw [abs_of_pos good.low]
        exact (good.bound g.1 g.2.1).1.trans (le_abs_self _))
    rw [tape, shelves.width]
    apply Low.mono (((delta_cost a.b).pow 6).low.mul lc)
    unfold reach
    push_cast
    rarith [h.pitch, h.toBank.delta_pos']
  have d := (show Price 0 (100 : K) from Price.ofNat _).mul_high near
  rw [zero_add] at d
  have d' := small d lower (mul_pos good.pos (good.post_pos g.1))
  obtain ⟨w, q⟩ := abs_lt.mp d'
  obtain ⟨z, v⟩ := abs_lt.mp g.2.2
  exact abs_lt.mpr ⟨by karith [q, z], by karith [w, v]⟩

/-- Separation clearance. `Dialed` gives that the
rescaled separation (times the square of the angular defect
scale) is large; much more than we need. -/
theorem unlock (shelves : (wheel a.b).Shelves a.b.hall a.b.slip.dial)
    {x y : K} {c} (g : spindleGuard a 45 x c)
    (sep : Between (allowance a.b.hall) (y * slack a.b c ^ 2)) :
    Low 0 y := by
  have good := shelves.good a.crop
  have c₁ : c ≤ 1 := by
    have bound := (good.bound g.1 g.2.1).2
    rw [shelves.high] at bound
    exact bound.trans ((sub_le_self _ (mul_nonneg (by norm_num) (delta_pos _).le)).trans
      (pow_le_one₀ h.d.le h.bound))
  have p := delta_pos a.b
  have s₀ : 0 < slack a.b c := mul_pos (good.post_pos g.1) (pow_pos p _)
  have m := h.toBank.mild
  have s₁ : slack a.b c ≤ a.b.slip.dial.Δ :=
    (mul_le_of_le_one_left (pow_nonneg p.le 4) c₁).trans
      (pow_le_of_le_one p.le m (by decide))
  have d := small h.toBank.high (h.toBank.low 610 (by decide) (by decide)) (pow_pos h.d _)
  have goal := sep.1
  rw [allowance, one_div, inv_inv] at goal
  have o : 1 ≤ y :=
    le_of_mul_le_mul_right
      (by
        rw [one_mul]
        exact le_trans (pow_le_of_le_one s₀.le (s₁.trans m) (by decide))
          (s₁.trans (((le_abs_self _).trans d.le).trans goal)))
      (pow_pos s₀ 2)
  exact ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact o.trans (le_abs_self _))
end Backing

variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable [Spindle] [Show]
open Lens

/-- Backing and optics delivered at a glider ticket. -/
structure Act (a : Take) (t : Toll) : Prop extends Backing a t, Starring a t where
  dialed : Dialed a
  projects (v) :
    Projects a.b.hall (a.b.nom v) (Cinema.camera.move a.b.hall (a.b.nom v))

theorem Act.opening {a : Take} {t : Toll} (A : Act a t) : Open a t := by
  intro e v z hz
  obtain ⟨c, g, -⟩ := (A.framed (A.light hz.pos)).2
  have sep := (A.dialed.clock e v g).separation
  rw [← A.bare] at sep
  exact (A.unlock A.cut.shelves g.post sep).mono
    (div_nonneg A.nn (by norm_num))

section
variable [Aperture] [Vista] [Bell] [Rider] [AlmanacTables]

variable [Margin] [T.Bridge.Outlook] [Geod.RoundTheory] [Province.Trust]

variable {p : Province} {u : Stagebill} {a : Take} {t : Toll}

variable [Fit] [Chest] [Shuttle] [Lining] [Ember] [Cash]

theorem act (hp : p.OK) (hu : u.OK p) (role : a.role = .fly) (h : a.At u t) :
    Act a t := by
  have hall : a.b.hall = p.hall := h.eq.symm ▸ hu.hall
  have bank : Bank a.b := by
    have d := hp.depot
    constructor
    · rw [hall]; exact d.d_pos
    · rw [hall]; exact d.d_small.trans (by norm_num)
    · rw [hall, d.d_eq]; exact Calendar.stamp_scale.exactPrice
    · rw [h.eq]; exact rate_delta (Cash.audit hp hu).capital
  have color := h.plays
  rw [Take.plays, role, Fit.eq, Show.colors] at color
  have spun := Shuttle.pencils hp hu ⟨h.eq, role, color⟩
  obtain ⟨_, scene⟩ := Lining.scene hp
  have glow := scene.lit (h.valid hu) role
  have dress := Ember.dressed hp hu h.pays
  have solo (e v) : Shot.Solo (fee a t) (a.gear t) (a.half e v).shot :=
    (dress.calm v).shot e
  have reserve := Chest.reserves hp
  have studio : Studio a.b.hall Calendar.dw Cinema.camera :=
    Cinema.plays (hall.symm ▸ reserve.camera)
  have reel (v) : ∃ w, Reel a.b.hall Calendar.dw w (a.b.nom v) := by
    rw [h.eq]
    exact ⟨_, (reserve.film hu).reel v (le_max_left ..) (le_max_right ..)⟩
  have proj (v) := studio.projects (reel v).choose_spec

  have vert : Soloist a t :=
    ⟨⟨Calendar.dw, studio.circuit (reel 0).choose_spec, studio.rules⟩, bank.gap,
      fun v => (proj v).left.injective, Lining.runs hp hu role h, ⟨_, glow⟩⟩
  have valid := (solo false 0).valid
  refine ⟨?_, ⟨vert, ⟨spun.cut, glow.bare⟩, solo, ?_⟩, spun.dialed, proj⟩
  · have costs := reserve.depths hu
    have room := h.roomy
    rw [role, h.eq] at room
    have f := costs.bound room
    have g := (costs.cutoff a.crop).2.2
    rw [← h.eq] at f g
    change 10^95 * (_ + cheap + u.w + _) < (a.gear t).b at f
    refine ⟨bank, ?_, g.2.low.mono ?_⟩ <;>
      rarith [f, g.1, cheap_nn, hu.nonneg, bank.delta_pos', valid.lt_pitch]
  · intro e v z hz
    have weights := (dress.entry.escort e).weights (Passport.calm v)
    rw [Costume.sky_half_calm] at weights
    refine (weights.time hz).mono ?_
    exact div_le_self (valid.cap_nonneg.trans valid.cap_le) (by norm_num)

end

/-! ## Comparing the views in the two glider shots -/

section
variable {a b : Take} {t : Toll}
open ZoomCalc.Cart

theorem matched (A : Act a t) (B : Act b t) (hall : a.b.hall = b.b.hall)
    (h : Aligned (reach a t) a b) : Pairing a b t := by
  refine ⟨h, A.toStarring, B.toStarring, rfl, ?_⟩
  intro x y c d g
  rw [← hall] at d
  exact A.post A.cut.shelves d g

theorem sameYear (A : Act a t) (B : Act b t) (eq : a.b = b.b)
    (margin : ∀ x, gap a.b.hall ≤ gapAt a.b.hall a.b.slip.dial x) :
    Pairing a b t := by
  refine matched A B (by rw [eq]) ⟨fun v {z} hz => ⟨z, ?_, rfl, ?_, by simp, ?_, ?_⟩⟩
  · rw [eq]
    exact B.span hz
  · unfold aim; rw [eq]
  · unfold index; rw [eq]; simp
  · rw [← eq, View.clear, le_div_iff₀ (delta_pos _)]
    intro h
    unfold Within
    split <;> karith [h, margin z.x, delta_pos a.b]

variable [GenericTheory]

/-- Across years: completely different cameras! Still,
on any appropriate view of b, camera alignment lets us lift a
matching view of a. The precision cost is much better than
a's grid spacing, allowing our marker and persistence argument
even though b's grid may be much finer still. -/
theorem years (A : Act a t) (B : Act b t) (hall : b.b.hall = a.b.hall) (short : a.short = false)
    (bound : ∀ {z}, Hood b z → |z.x| ≤ tip b.b.hall)
    (kin : Ann.Kinematics a.b.hall.ann a.b.hall.d)
    (next : High a.b.slip.dialPrices.Δ b.b.slip.dial.Δ)
    (close : ∀ v x,
      High (3 * reach a t) (reverseMap a.b.hall (a.b.nom v) x - reverseMap b.b.hall (b.b.nom v) x)) :
    Pairing a b t := by
  refine matched A B hall.symm ⟨fun v {z} hz => ?_⟩
  let x := aim b v z
  let y := reverseMap a.b.hall (a.b.nom v) x
  have back : reverseMap b.b.hall (b.b.nom v) x = z.cart a.b.hall.ann := by
    rw [← hall]; exact (B.projects v).left _
  have d := close v x
  rw [back] at d
  have m : High (3 * reach a t) (size (y - z.cart a.b.hall.ann)) := high_size.mpr d
  have reach_pos : cheap < reach a t := by
    unfold reach
    rarith [cheap_nn, A.cost_margin]
  have band := bound hz
  rw [hall] at band
  have hx : |z.q 2| ≤ a.b.hall.d ^ s 602 :=
    band.trans (pow_le_pow_of_le_one A.d.le A.bound
      ((Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide))))

  have a₁ : size (y - z.cart a.b.hall.ann) ≤ a.b.hall.d ^ s 602 := by
    apply le_trans (le_abs_self _)
    exact (small (m.mono (by rarith [cheap_nn, reach_pos]))
      (A.low 602 (by decide) (by decide)) (pow_pos A.d _)).le
  obtain ⟨q, -, cart, bq⟩ := kin.lift hx a₁
  let u : View := ⟨z.leg, q⟩
  change u.cart a.b.hall.ann = y at cart
  have h : High (2 * reach a t) (u.q - z.q) := by
    have val := m.div (A.low 601 (by decide) (by decide))
    rw [← high_size]
    exact (val.of_abs_le
      (((abs_of_nonneg (size_nonneg _)).trans_le bq).trans (le_abs_self _))).mono
      (by rarith [reach_pos])
  have h₂ : High (reach a t) (u.x - z.x) :=
    (h.apply 2).mono (by rarith [cheap_nn, reach_pos])
  have h₃ : |u.Y - z.Y| ≤ a.b.slip.dial.Δ :=
    (small ((h.apply 3).mono (by unfold reach; rarith [A.pitch, A.delta_pos']))
      (delta_cost a.b).low (delta_pos a.b)).le
  have band' : |u.x| ≤ 2 * tip a.b.hall := by
    have d₂ : |u.x - z.x| ≤ tip a.b.hall :=
      (small (h₂.mono reach_pos.le) (A.low 612 (by decide) (by decide)) (pow_pos A.d _)).le
    have d₂ := abs_le.mp d₂
    have bz := abs_le.mp band
    exact abs_le.mpr ⟨by karith [d₂.1, bz.1], by karith [d₂.2, bz.2]⟩

  have margin : gap a.b.hall - 4 * a.b.slip.dial.Δ ≤ u.margin a.b.hall.ann := by
    have g := hz.margin
    rw [hall, View.margin, le_min_iff] at g
    have next := (show Price 0 (9:K) from Price.ofNat _).mul_high next
    rw [zero_add] at next
    have rate := (le_abs_self _).trans (small next (delta_cost a.b).low (delta_pos a.b)).le
    have y₁ := abs_le.mp h₃
    rw [View.margin, le_min_iff, show u.leg = z.leg from rfl]
    exact ⟨by karith [g.1, y₁.1, rate, delta_pos a.b],
      by karith [g.2, y₁.2, rate, delta_pos a.b]⟩
  have span : u.Span a.b.hall := by
    have high := (show Price 0 (4:K) from Price.ofNat _).mul_high A.toBank.high
    rw [zero_add] at high
    exact ⟨band', (sub_pos.mpr ((le_abs_self _).trans_lt
      (small high (A.low _ (by decide) (by decide)) A.toBank.gap))).trans_le margin⟩
  refine ⟨u, span, rfl, ?_, h₂, ?_, fun _ => by rw [short]; exact margin⟩
  · unfold aim observed Viewer.pos
    rw [cart]
    exact (A.projects v).right x
  · obtain ⟨_, reader⟩ := A.read
    unfold index
    rw [hall]
    exact (reader.lip (v := z) span (hall ▸ B.span hz) rfl h
      (A.low 616 (by decide) (by decide)).inv).mono (by rarith [reach_pos])
end

/-! ## The glider check -/

variable [Aperture] [Vista] [Bell] [Rider] [AlmanacTables]

variable [Margin] [T.Bridge.Outlook] [Geod.RoundTheory] [Province.Trust]
variable [Fit] [Chest] [Shuttle] [Lining] [Ember] [Cash]
variable [Chock] [Slide] [GenericTheory]
open ZoomCalc.Cart

theorem ready {p : Province} (hp : p.OK) : ReadyPairs p := by
  intro g hg d a e b t vs ha hb h k
  have A := act hp (hg.day d) ha h
  have B := act hp (hg.day e) hb k
  have C : Spray a.b.hall a.b.slip.dial := h.eq.symm ▸ Chock.event hp (hg.day d)
  refine ⟨?_, A.opening⟩
  rcases vs with ⟨rfl, -⟩ | ⟨pair, rfl, rfl, short, -⟩
  · exact sameYear A B (h.eq.trans k.eq.symm) (fun x => (C.gap_room x).1)
  have ab : a.b = g.y.b := h.eq
  have bb : b.b = g.z.b := k.eq
  refine years A B (by rw [bb, ab, hg.z.hall, hg.y.hall]) short ?_ C.kin ?_ ?_
  · intro z hz
    have D : Spray b.b.hall b.b.slip.dial := bb.symm ▸ Chock.event hp hg.z
    obtain ⟨lo, hi⟩ := D.envelope hz
    chill! D.frost [lo, hi]
  · refine (delta_cost _).price.high ?_
    have more := (Cash.move hp hg pair).Δ
    rw [← ab, ← bb] at more
    exact lt_of_le_of_lt (le_mul_of_one_le_left A.delta_pos'.le (by norm_num)) more
  · intro v x
    have cmp := Slide.across hp hg v x
    have money := (Cash.audit hp hg.y).capital.moveFee_pitch a.cell
    rw [← ab] at money
    change 10^100 * (a.gear t).pitch < _ at money
    rw [← ab, ← bb] at cmp
    refine high_size.mp (((ExactPrice.mon _).price.high ?_).of_abs_le
      ((abs_of_nonneg (size_nonneg _)).trans_le (cmp.trans (le_abs_self _))))
    have step : moveFee a.b.slip < a.b.slip.x * (a.b.slip.page.v 219) := by
      apply mul_lt_mul_of_pos_left _ a.b.slip.pos
      rw [← a.b.slip.page.agree (by decide)]
      exact Nat.cast_lt.mpr (Menu.lt _ (by decide) (by decide) (by decide))
    unfold reach
    rarith [money, step, A.cost_margin, cheap_nn]

end Stunt
end

public section
section
open ZoomCalc DSL T.Glide Stage Silo

theorem closing
    [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
    [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [Spindle] [Show]
    [Margin] [T.Bridge.Outlook] [Geod.RoundTheory] [Province.Trust]
    [Fit] [Chest] [Shuttle] [Lining] [Ember] [Cash]
    [Chock] [Slide] [Blend] [Waketide] [ReelEnd] [Adjustment]
    [GenericTheory] [ArcTheory] [ChartTheory] : Closing where
  finale hp := Stunt.finish hp (Stunt.ready hp)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.closing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
