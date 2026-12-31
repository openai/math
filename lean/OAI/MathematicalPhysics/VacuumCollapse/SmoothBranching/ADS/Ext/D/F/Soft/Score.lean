module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.SoftDoors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Soft interval calculus for emission

See `Core` for the solver objective (ADS demit). We'll use iteration:
invert the top radial coefficient in the linearized equation and take
two radial primitives. This leaves an error, but it has *gained*
due to the short interval length.

Here are the internal rules we'll need for this. All internal work is
on an interval strip called the zone, in pocket coordinates. We apply
no cutoffs until iteration is complete. So here the lower margin is
determined by the strip, not by support preservation.

* Probe property: arcs preserved along a path, including testing at
  the same tangential locus and constant depths back to the reference end.
* Operations: `Score` formulates preservation requirements together
  with an estimate on prices.
* We state this at the scalar level, with a matrix version entry by entry.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc T.Glide

open scoped XPay
open Ultra Set
open Raw (PriceOn)
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]
variable (p : Frame)

abbrev bar : K := 3 * p.width

def zone : Set K4 :=
  {u | p.wake (u 2) (u 3) ∧ Fuzzy (u 2) (bar p)}

/-- Depth replacement. -/
abbrev put (u : K4) (x : K) := Function.update u (2 : Fin 4) x

/-- Region for price improvement. -/
structure Tail (V : Set K4) : Prop where
  sub : V ⊆ zone p
  up {u x} : u ∈ V → x ∈ uIcc (bar p) (u 2) → put u x ∈ V
  thick {u v} : u ∈ V → v 2 = u 2 → High p.tang (v-u) → v ∈ V

/-- Translation in time and axial angle and/or deck shift. -/
def Move (d : K4) : Prop :=
  d 2 = 0 ∧ ∃ t, Turn t ∧ d 3 = p.b.a * t

/-- Internal probe. Use the whole zone, so this subsumes both the
width tests there and the external probes. -/
structure Trip (u : K → K4) (r : ℝ) : Prop where
  start : u 0 ∈ zone p
  high (t) : t ∈ delta → High p.dfee (u t - u 0)
  edge : p.wfee ≤ r
  endpt : Low r (max |u 0 2| (p.neg (u 0 3)))

/-- Test path at a given probe. -/
structure Track (u : K → K4) (r : ℝ) (v : K → K4) : Prop where
  arc : Arc v
  near (t) : t ∈ delta → ∀ i, i ≠ 2 → High p.tang (v t i - u t i)
  radial : (∃ x ∈ uIcc (bar p) (u 0 2), ∀ t ∈ delta, v t 2 = x) ∨
    (∀ t ∈ delta, High r (v t 2 - u 0 2))

abbrev tile (r : ℝ) : K4 → Set K4 := box (fun i : Fin 4 => if i = 2 then r else p.tang)

/-! ### Fields on the zone -/

structure Thin {A B : Type} [Reps A B] [Arcs A] [Prices A] (f : K4 → A) : Prop where
  lifts : LiftsOn f (zone p)
  wide : ∀ u ∈ zone p, Hol f (tile p (cap p) u)
  bound : ∃ q, PriceOn (zone p) q f

/-- Passes the width test at a probe. -/
def Flows (u : K → K4) (r : ℝ) {A : Type} [Arcs A] (f : K → K4 → A) : Prop :=
  ∀ v, Track p u r v → Arc (fun t => f t (v t))

structure Uniform {α A B : Type} [Reps A B] [Arcs A] [Prices A]
    (U : Set α) (f : α → K4 → A) : Prop where
  thin : ∀ t ∈ U, Thin p (f t)
  bound : ∃ q, ∀ t ∈ U, PriceOn (zone p) q (f t)

/-- Score `a` for a scalar operation `C`: a real linear operation
(complexified) on the pocket strip which acts well on families,
intertwines motions, and gains at least `a`. -/
structure Score (a : ℝ) (C : MF → K4 → KC) : Prop where
  lin {f g h : MF} : Thin p f → Thin p g → Thin p h →
    ∀ x y : KC, EqOn f (x • g + y • h) (zone p) →
    EqOn (C f) (x • C g + y • C h) (zone p)
  pair {f g : MF} : Thin p f → Thin p g →
    (∀ u ∈ zone p, ∀ i j, conj (f u i j) = g u i j) →
    ∀ u ∈ zone p, conj (C f u) = C g u
  move {f g d} : Thin p f → Thin p g → Move p d →
    (∀ u ∈ zone p, f u = g (u+d)) →
    ∀ u ∈ zone p, C f u = C g (u+d)
  price {f V q} : Thin p f → Tail p V → PriceOn V q f →
    PriceOn V (q + a) (C f)
  flow {u r f} : Trip p u r → Uniform p delta f → Flows p u r f →
    Flows p u r (C ∘ f)
  joint {α A : Type} [Reps α A] {f : α → MF} :
    Uniform p univ f →
      LiftsOn (Function.uncurry f) (univ ×ˢ zone p) →
      LiftsOn (Function.uncurry (C ∘ f)) (univ ×ˢ zone p)

/-- Score for the operation, entry by entry. -/
def Grade (a : ℝ) (C : MF → MF) : Prop :=
  ∀ i j, Score p a (fun f u => C f u i j)

/-- A scalar coefficient. Acts on operations by multiplication. -/
structure Tone (a : ℝ) (c : K4 → KC) : Prop where
  real : ∀ u ∈ zone p, conj (c u) = c u
  move {d} : Move p d → ∀ u ∈ zone p, c u = c (u+d)
  price : PriceOn (zone p) a c
  flow {u r} : Trip p u r → Flows p u r (fun _ => c)
  lifts : LiftsOn c (zone p)

/-! ## Zone geometry -/

/-- Working in the frame. -/
class Live : Prop where
  valid : p.Valid
theorem valid [Live p] : p.Valid := Live.valid

-- Internal section. Usually include these instances without trimming
-- them even in lemmas where one of the laws is not needed.

set_option linter.unusedSectionVars false
variable [ArcTheory] [ElemTheory] [Live p] {r : ℝ}

theorem bar_exact : ExactPrice p.wfee (bar p) := by zprice [p.width_exact]

theorem bar_price : Price p.len (bar p) :=
  (bar_exact p).price.mono p.sizes.2.2.2.2.1

theorem bar_pos : 0 < bar p := mul_pos (by norm_num) p.width_pos

theorem dfee_tang : p.dfee ≤ p.tang :=
  p.sizes.1.le.trans p.tang_bounds.1

theorem dfee_wfee : p.dfee ≤ p.wfee :=
  (dfee_tang p).trans (p.sizes.2.2.1.le.trans p.sizes.2.2.2.2.1)

theorem tang_cap : p.tang ≤ cap p := by
  unfold cap
  xpay p.y.pos [p.tang_bounds]

theorem wfee_coarse : p.wfee ≤ p.f*10 := by xpay p.y.pos [p.wfee_bounds]

theorem coarse_cap : p.f*10 ≤ cap p := by unfold cap; xpay p.y.pos []

variable {p} {u v : K4} {x : K}

theorem zone_iff :
    u ∈ zone p ↔ Fuzzy (-(u 2)) (p.base (u 3)) ∧ Fuzzy (u 2) (bar p) :=
  and_congr_left' (p.wake_iff (valid p))

theorem zone_price (h : u ∈ zone p) : Price p.len (u 2) := by
  rcases le_total 0 (u 2) with e | e
  · exact h.2.price e (bar_price p)
  · simpa only [neg_neg] using
      ((zone_iff.mp h).1.price (neg_nonneg.mpr e) (p.base_price (valid p) _)).neg

theorem zone_halo (h : u ∈ zone p) : p.halo (u 2) :=
  p.db_halo₂ ((zone_price h).mono p.len_bounds.1)

theorem zone_band (h : u ∈ zone p) : u ∈ p.b.pocketBand :=
  (valid p).halo_band (zone_halo h)

theorem zone_of_work (h : p.workX (u 2)) (g : p.wake (u 2) (u 3)) : u ∈ zone p :=
  ⟨g, (p.workX_iff.mp h).2.trans_right (by unfold bar; linarith only [p.width_pos])⟩

theorem zone_work (h : u ∈ zone p) (g : Fuzzy (u 2) p.width) : p.workX (u 2) := by
  refine p.workX_iff.mpr ⟨(zone_iff.mp h).1.trans_right ?_, g⟩
  unfold Frame.base
  exact mul_le_mul (by norm_num) ((p.floor_bounds (valid p) _).2.trans p.span_le)
    (p.floor_pos (valid p) _).le (by norm_num)

theorem work_bar (h : p.workX x) : x < bar p := by
  have w := p.width_pos
  have s := (p.workX_iff.mp h).2.two_mul w.le
  unfold bar
  linarith only [s, w]

theorem endpt_low (p : Frame) [Live p] (u : K4) (hr : p.f*10 ≤ r) :
    Low r (max |u 2| (p.neg (u 3))) :=
  (Fuzzy.of_le (le_max_right ..)).low (p.neg_pos (valid p) _).le
    ((p.neg_low (valid p) _).mono hr)

/-- Zone stability at the local-endpoint width. -/
theorem zone_near (h : u ∈ zone p)
    (edge : p.wfee ≤ r) (endpt : Low r (max |u 2| (p.neg (u 3))))
    (dx : High r (v 2 - u 2)) (dy : High p.dfee (v 3 - u 3)) :
    v ∈ zone p := by
  refine ⟨?_, h.2.perturb (bar_exact p).low (dx.mono edge)⟩
  rcases le_total |u 2| (p.neg (u 3)) with s|s
  · rw [max_eq_right s] at endpt
    refine p.wake_perturb (valid p) h.1 dx ?_ dy
    have le : p.neg (u 3) ≤ p.base (u 3) :=
      mul_le_mul_of_nonneg_right (by norm_num) (p.floor_pos (valid p) _).le
    exact (Fuzzy.of_le le).low (p.neg_pos (valid p) _).le endpt
  rw [max_eq_left s] at endpt
  rcases le_total (u 2) 0 with g|g
  · rw [abs_of_nonpos g] at endpt
    exact p.wake_perturb (valid p) h.1 dx
      ((zone_iff.mp h).1.low (neg_nonneg.mpr g) endpt) dy
  · rw [abs_of_nonneg g] at endpt
    have m := dx.abs_lt endpt
    rw [abs_of_nonneg g, abs_lt] at m
    exact (p.wake_iff (valid p)).mpr
      (.of_le (by linarith only [m.1, p.base_pos (valid p) (v 3)]))

theorem tile_iff :
    v ∈ tile p r u ↔ High r (v 2 - u 2) ∧
      ∀ i, i ≠ 2 → High p.tang (v i - u i) := by
  constructor
  · intro h
    exact ⟨by simpa using h 2, fun i e => by simpa only [ite_eq_right e] using h i⟩
  · rintro ⟨a, b⟩ i
    dsimp only
    split
    next e => rwa [e]
    next e => exact b i e

theorem zone_tile (h : u ∈ zone p) (hr : p.f*10 ≤ r) : tile p r u ⊆ zone p := by
  intro v hv
  obtain ⟨x, y⟩ := tile_iff.mp hv
  exact zone_near h ((wfee_coarse p).trans hr) (endpt_low p u hr) x
    ((y 3 (by decide)).mono (dfee_tang p))

theorem tile_zone (h : u ∈ zone p) : tile p (cap p) u ⊆ zone p :=
  zone_tile h (coarse_cap p)

theorem disc_tile (p : Frame) [Live p] :
    disc (cap p) u ⊆ tile p (cap p) u :=
  disc_subset_box fun _ => by split; exact le_rfl; exact tang_cap p

theorem zone_disc (h : u ∈ zone p) : disc (cap p) u ⊆ zone p :=
  (disc_tile p).trans (tile_zone h)

theorem zone_put (h : u ∈ zone p)
    (hx : x ∈ uIcc (bar p) (u 2)) : put u x ∈ zone p := by
  rw [zone_iff, put, Function.update_self, Function.update_of_ne (by decide : (3:Fin 4) ≠ 2)]
  rcases mem_uIcc.mp hx with ⟨l, r⟩|⟨l, r⟩
  · refine ⟨.of_le ?_, h.2.trans_left r⟩
    exact (neg_nonpos.mpr ((bar_pos p).le.trans l)).trans (p.base_pos (valid p) _).le
  · exact ⟨(zone_iff.mp h).1.trans_left (neg_le_neg l), .of_le r⟩

theorem zone_tail (p : Frame) [Live p] : Tail p (zone p) where
  sub := subset_rfl
  up := zone_put
  thick h e d := tile_zone h
    (tile_iff.mpr ⟨by rw [e, sub_self]; exact .zero, fun i _ => d.apply i⟩)

theorem Move.zone {d} (m : Move p d) (h : u ∈ zone p) : u+d ∈ zone p := by
  obtain ⟨r, t, k, b⟩ := m
  rwa [zone_iff, Pi.add_apply, r, add_zero, Pi.add_apply, b, p.base_turn (valid p) _ k, ← zone_iff]

/-- Above work. -/
def perch (p : Frame) : Set K4 := {u | u ∈ zone p ∧ ¬ p.workX (u 2)}

theorem perch_bar (h : u ∈ zone p) : put u (bar p) ∈ perch p :=
  ⟨zone_put h left_mem_uIcc, by
    rw [put, Function.update_self]
    exact fun g => lt_irrefl _ (work_bar g)⟩

theorem perch_pos (h : u ∈ perch p) : 0 < u 2 :=
  p.width_pos.trans (lt_of_not_ge (fun g => h.2 (zone_work h.1 (.of_le g))))

theorem perch_tail (p : Frame) [Live p] : Tail p (perch p) where
  sub _ h := h.1
  up h hx := by
    refine ⟨zone_put h.1 hx, ?_⟩
    rw [put, Function.update_self]
    intro k
    rcases mem_uIcc.mp hx with ⟨l, _⟩|⟨l, _⟩
    · exact (work_bar k).not_ge l
    · exact h.2 (zone_work h.1 ((p.workX_iff.mp k).2.trans_left l))
  thick h e d := ⟨(zone_tail p).thick h.1 e d, e.symm ▸ h.2⟩

variable {U : Set K4}

theorem Top.zone (g : Top p U) : U ⊆ zone p :=
  fun _ h => zone_of_work (g.work h) ((p.wake_iff (valid p)).mpr
    (.of_le ((neg_nonpos.mpr (g.pos h)).trans (p.base_pos (valid p) _).le)))

theorem Top.tail (g : Top p U) : Tail p (U ∪ perch p) where
  sub := union_subset g.zone (perch_tail p).sub
  up {u x} h hx := by
    rcases h with h|h
    · by_cases w : p.workX x
      · rw [uIcc_of_ge (work_bar (g.work h)).le] at hx
        exact Or.inl (g.up h hx.1 w)
      · exact Or.inr ⟨zone_put (g.zone h) hx, by rwa [put, Function.update_self]⟩
    · exact Or.inr ((perch_tail p).up h hx)
  thick h e d := h.imp (fun m => g.thick m e d) (fun m => (perch_tail p).thick m e d)

/-! ## The probe test -/

section

variable {f g : K → K4} {t : K}

theorem Probe.trip (h : Probe p f r) : Trip p f r :=
  ⟨zone_of_work h.work h.wake,
   fun t ht => (h.high t ht).mono (by linarith only [p.dfee_pos]),
   p.width_exact.low_iff.mp h.edge, h.endpt⟩

theorem Probe.track (h : Probe p f r) : Track p f r f :=
  ⟨h.arc, fun _ _ _ _ => by rw [sub_self]; exact .zero, .inr h.radial⟩

theorem trip_const (h : u ∈ zone p) (hr : p.f*10 ≤ r) :
    Trip p (fun _ => u) r :=
  ⟨h, fun _ _ => by rw [sub_self]; exact .zero,
    (wfee_coarse p).trans hr, endpt_low p u hr⟩

theorem track_tile (a : Arc g) (m : MapsTo g delta (tile p r u)) :
    Track p (fun _ => u) r g :=
  ⟨a, fun _ ht => (tile_iff.mp (m ht)).2,
    .inr fun _ ht => (tile_iff.mp (m ht)).1⟩

namespace Track

variable (h : Track p f r g) (a : Trip p f r)
include h a

theorem near₀ (ht : t ∈ delta) {i} (hi : i ≠ 2) :
    High p.dfee (g t i - f 0 i) :=
  ((h.near t ht i hi).mono (dfee_tang p)).sub_trans ((a.high t ht).apply i)

theorem zone (ht : t ∈ delta) : g t ∈ Soft.zone p := by
  have y := h.near₀ a ht (show (3:Fin 4) ≠ 2 by decide)
  rcases h.radial with ⟨x, hx, e⟩|e
  · let u := put (f 0) x
    refine zone_near (zone_put a.start hx) (wfee_coarse p) (endpt_low p u le_rfl) ?_ ?_
    · rw [e _ ht, put, Function.update_self, sub_self]
      exact .zero
    · rwa [put, Function.update_of_ne (by decide : (3:Fin 4) ≠ 2)]
  · exact zone_near a.start a.edge a.endpt (e _ ht) y

theorem high₀ (ht : t ∈ delta) : High p.dfee (g t - f 0) := by
  refine high_pi_iff.mpr fun i => ?_
  by_cases hi : i = 2
  · rw [hi, Pi.sub_apply]
    exact ((zone_price (h.zone a ht)).sub (zone_price a.start)).high
      ((dfee_tang p).trans_lt p.sizes.2.2.1)
  exact h.near₀ a ht hi

theorem ramp : Arc (fun t => p.ramp (g t 2) (g t 3)) := by
  have dy k hk := h.near₀ a (t := k) hk (show (3:Fin 4) ≠ 2 by decide)
  rcases h.radial with ⟨x, hx, e⟩|e
  · have q := endpt_low p (put (f 0) x) le_rfl
    rw [put, Function.update_self, Function.update_of_ne (by decide : (3:Fin 4) ≠ 2)] at q
    exact p.ramp_arc (valid p) (h.arc 2) (h.arc 3) q
      (fun k hk => by rw [e _ hk, sub_self]; exact .zero) dy
  · exact p.ramp_arc (valid p) (h.arc 2) (h.arc 3) a.endpt e dy

omit a in
theorem side {z : K4} (hz : High p.tang z) (e : z 2 = 0) :
    Track p f r (fun t => g t + z) where
  arc := h.arc.add (.const _)
  near t ht i hi := by
    rw [Pi.add_apply, add_sub_right_comm]
    exact (h.near t ht i hi).add (hz.apply i)
  radial := by
    simp only [Pi.add_apply, e, add_zero]
    exact h.radial

end Track

theorem Track.tile (h : Track p (fun _ => u) r g) : MapsTo g delta (tile p r (g 0)) := by
  intro t ht
  refine tile_iff.mpr ⟨?_, fun i hi =>
    (h.near t ht i hi).sub_trans (h.near 0 zero_mem_delta i hi).sub_symm⟩
  rcases h.radial with ⟨x, _, e⟩|e
  · rw [e t ht, e 0 zero_mem_delta, sub_self]; exact .zero
  exact (e t ht).sub_trans (e 0 zero_mem_delta).sub_symm

end

/-! ## Regularity -/

section

variable {A B : Type} [Reps A B] [Arcs A] [Prices A]
variable {f : K4 → A}

theorem Thin.hol (h : Thin p f) (hu : u ∈ zone p) : HolAt f u :=
  ⟨_, (h.wide u hu).mono (disc_tile p)⟩

omit [Reps A B] [Prices A] in
theorem flow_width {f : K → K4 → A} (hr : p.f*10 ≤ r)
    (h : ∀ v ∈ zone p, ∀ g : K → K4, Arc g → MapsTo g delta (tile p r v) →
      Arc (fun t => f t (g t)))
    (hu : u ∈ zone p) : Flows p (fun _ => u) r f :=
  fun g k => h _ (k.zone (trip_const hu hr) zero_mem_delta) g k.arc k.tile

omit [Reps A B] [Prices A] in
theorem of_flow (h : Flows p (fun _ => u) r (fun _ => f)) :
    Hol f (tile p r u) :=
  fun _ a m => h _ (track_tile a m)

theorem Thin.flow (h : Thin p f) (hu : u ∈ zone p) :
    Flows p (fun _ => u) (cap p) (fun _ => f) :=
  flow_width (coarse_cap p) (fun v hv _ a m => h.wide v hv a m) hu

theorem Thin.uniform {α : Type} {U : Set α} (h : Thin p f) :
    Uniform p U (fun _ => f) where
  thin _ _ := h
  bound := h.bound.imp fun _ h _ _ => h

end

theorem Thin.sub {f g : MF} (hf : Thin p f) (hg : Thin p g) : Thin p (f - g) where
  lifts := hf.lifts.sub hg.lifts
  wide u hu := (hf.wide u hu).sub (hg.wide u hu)
  bound := by
    obtain ⟨q, hq⟩ := hf.bound
    obtain ⟨r, hr⟩ := hg.bound
    exact ⟨min q r, (hq.mono (min_le_left ..)).sub (hr.mono (min_le_right ..))⟩

theorem Thin.entry {f : MF} (h : Thin p f) (i j) :
    Thin p (fun u => f u i j) where
  lifts := h.lifts.entry i j
  wide u hu _ a m := h.wide u hu a m i j
  bound := h.bound.imp fun _ k u hu => k u hu i j

variable {α : Type}

theorem Score.thin {a C} (h : Score p a C) {f} (hf : Thin p f) :
    Thin p (C f) where
  lifts := by
    have k : LiftsOn (Function.uncurry (fun _ : K => f)) (univ ×ˢ zone p) :=
      hf.lifts.comp LiftsOn.id.snd fun _ m => m.2
    exact (h.joint hf.uniform k).comp ((LiftsOn.const 0).pair LiftsOn.id)
      (fun _ hu => ⟨trivial, hu⟩)
  wide u hu := of_flow (h.flow (trip_const hu (coarse_cap p)) hf.uniform (hf.flow hu))
  bound := let ⟨_, k⟩ := hf.bound; ⟨_, h.price hf (zone_tail p) k⟩

theorem Score.uniform {a C} (h : Score p a C) {U : Set α} {f}
    (hf : Uniform p U f) : Uniform p U (C ∘ f) where
  thin t ht := h.thin (hf.thin t ht)
  bound :=
    let ⟨_, k⟩ := hf.bound
    ⟨_, fun t ht => h.price (hf.thin t ht) (zone_tail p) (k t ht)⟩

/-! ## Grade rules -/

namespace Grade

variable {a b q : ℝ} {C : MF → MF} {f g h : MF} (G : Grade p a C)
include G

theorem lin (hf : Thin p f) (hg : Thin p g) (hh : Thin p h) (x y : KC)
    (e : EqOn f (x • g + y • h) (zone p)) :
    EqOn (C f) (x • C g + y • C h) (zone p) :=
  fun _ m => Matrix.ext fun i j => (G i j).lin hf hg hh x y e m

theorem sub_eq (hf : Thin p f) (hg : Thin p g) :
    EqOn (C (f - g)) (C f - C g) (zone p) := by
  simpa only [neg_one_smul, one_smul, ← sub_eq_add_neg] using
    G.lin (hf.sub hg) hf hg 1 (-1) (by
      rw [neg_one_smul, one_smul, ← sub_eq_add_neg]
      exact fun _ _ => rfl)

theorem pair (hf : Thin p f) (hg : Thin p g)
    (e : ∀ u ∈ zone p, ∀ i j, conj (f u i j) = g u i j) :
    ∀ u ∈ zone p, ∀ i j, conj (C f u i j) = C g u i j :=
  fun _ m i j => (G i j).pair hf hg e _ m

theorem move (hf : Thin p f) (hg : Thin p g) {d} (m : Move p d)
    (e : ∀ u ∈ zone p, f u = g (u+d)) :
    ∀ u ∈ zone p, C f u = C g (u+d) :=
  fun _ k => Matrix.ext fun i j => (G i j).move hf hg m e _ k

theorem price (hf : Thin p f) (t : Tail p U) (h : PriceOn U q f) :
    PriceOn U (q+a) (C f) :=
  fun _ m i j => (G i j).price hf t h _ m

theorem price_sub (hf : Thin p f) (hg : Thin p g) (t : Tail p U)
    (h : PriceOn U q (f - g)) :
    PriceOn U (q+a) (C f - C g) :=
  (G.price (hf.sub hg) t h).congr ((G.sub_eq hf hg).mono t.sub)

theorem flow {u r f} (k : Trip p u r) (s : Uniform p delta f) (b : Flows p u r f) :
    Flows p u r (C ∘ f) :=
  fun v m i j => (G i j).flow k s b v m

theorem joint {A} [Reps α A] {f : α → MF} (s : Uniform p univ f)
    (k : LiftsOn (Function.uncurry f) (univ ×ˢ zone p)) :
    LiftsOn (Function.uncurry (C ∘ f)) (univ ×ˢ zone p) :=
  LiftsOn.matrix fun i j => (G i j).joint s k

theorem thin (hf : Thin p f) : Thin p (C f) where
  lifts := LiftsOn.matrix fun i j => ((G i j).thin hf).lifts
  wide u hu _ x m i j := ((G i j).thin hf).wide u hu x m
  bound := let ⟨_, k⟩ := hf.bound; ⟨_, G.price hf (zone_tail p) k⟩

theorem uniform {U : Set α} {f} (hf : Uniform p U f) :
    Uniform p U (C ∘ f) where
  thin t ht := G.thin (hf.thin t ht)
  bound :=
    let ⟨_, k⟩ := hf.bound
    ⟨_, fun t ht => G.price (hf.thin t ht) (zone_tail p) (k t ht)⟩

end Grade

theorem Score.comp {a A} {b B} (h : Score p b B) (g : Grade p a A) :
    Score p (a+b) (B ∘ A) where
  lin v w z x y e := h.lin (g.thin v) (g.thin w) (g.thin z) x y (g.lin v w z x y e)
  pair v w e := h.pair (g.thin v) (g.thin w) (g.pair v w e)
  move v w m e := h.move (g.thin v) (g.thin w) m (g.move v w m e)
  price v t k := (h.price (g.thin v) t (g.price v t k)).mono (add_assoc ..).ge
  flow t s k := h.flow t (g.uniform s) (g.flow t s k)
  joint s k := h.joint (g.uniform s) (g.joint s k)

theorem Grade.comp {a A} {b B} (h : Grade p b B) (g : Grade p a A) :
    Grade p (a+b) (B ∘ A) :=
  fun i j => (h i j).comp g

theorem Grade.id (p : Frame) [Live p] : Grade p 0 (fun f => f) := by
  intro i j
  exact {
    lin := fun _ _ _ _ _ e _ m => congrArg (fun z => z i j) (e m)
    pair := fun _ _ e _ m => e _ m i j
    move := fun _ _ _ e _ m => congrArg (fun z => z i j) (e _ m)
    price := fun _ _ k u m => (k u m i j).mono (add_zero _).le
    flow := fun _ _ k u m => k u m i j
    joint := fun _ k => k.entry i j }

/-! ## Score arithmetic -/

variable {a b : ℝ}

namespace Tone

variable {c d : K4 → KC}

theorem const {x : K} (hx : Price a x) : Tone p a (fun _ => (x : KC)) :=
  ⟨fun _ _ => KC.conj_ofK _, fun _ _ _ => rfl, fun _ _ => hx.ofK,
   fun _ _ _ => .const _, .const _⟩

theorem zero : Tone p a (fun _ => 0) := by
  simpa only [KC.ofK_zero] using (const (p := p) (Price.zero (p := a)))

theorem one : Tone p 0 (fun _ => 1) := by
  simpa only [KC.ofK_one] using (const (p := p) Price.one)

theorem mono (h : Tone p a c) (le : b ≤ a) : Tone p b c :=
  { h with price := h.price.mono le }

theorem add (h : Tone p a c) (k : Tone p a d) : Tone p a (fun u => c u + d u) where
  real u m := by rw [map_add, h.real u m, k.real u m]
  move m u n := by rw [h.move m u n, k.move m u n]
  price := h.price.add k.price
  flow t v m := (h.flow t v m).add (k.flow t v m)
  lifts := h.lifts.add k.lifts

theorem neg (h : Tone p a c) : Tone p a (fun u => -c u) where
  real u m := by rw [map_neg, h.real u m]
  move m u n := by rw [h.move m u n]
  price := h.price.neg
  flow t v m := (h.flow t v m).neg
  lifts := h.lifts.neg

theorem mul (h : Tone p a c) (k : Tone p b d) : Tone p (a+b) (fun u => c u * d u) where
  real u m := by rw [map_mul, h.real u m, k.real u m]
  move m u n := by rw [h.move m u n, k.move m u n]
  price u m := (h.price u m).mul (k.price u m)
  flow t v m := (h.flow t v m).mul (k.flow t v m)
  lifts := h.lifts.mul k.lifts

theorem ramp (p : Frame) [Live p] : Tone p 0 (fun u => (p.ramp (u 2) (u 3) : KC)) where
  real _ _ := KC.conj_ofK _
  move := by
    rintro d ⟨d₂, t, k, d₃⟩ u -
    rw [Pi.add_apply, d₂, add_zero, Pi.add_apply, d₃, p.ramp_turn (valid p) _ _ k]
  price u _ := (p.ramp_price _ _).ofK
  flow t v m := (m.ramp t).ofK
  lifts :=
    let l := LiftsOn.id (U := zone p)
    (((l.apply 2).pair (l.apply 3)).post (p.ramp_lifts (valid p))).ofK

end Tone

namespace Score

variable {C D : MF → K4 → KC}

theorem mono (h : Score p a C) (le : b ≤ a) : Score p b C :=
  { h with price := fun hf t k => (h.price hf t k).mono (by gcongr) }

theorem zero : Score p a (fun _ _ => 0) where
  lin _ _ _ _ _ _ _ _ := by rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]; simp
  pair _ _ _ _ _ := map_zero _
  move _ _ _ _ _ _ := rfl
  price _ _ _ _ _ := Price.zero
  flow _ _ _ _ _ := Arc.const _
  joint _ _ := LiftsOn.const _

theorem add (h : Score p a C) (k : Score p a D) :
    Score p a (fun f u => C f u + D f u) where
  lin u v w x y e _ m := by
    dsimp only
    rw [h.lin u v w x y e m, k.lin u v w x y e m]
    simp only [Pi.add_apply, Pi.smul_apply, smul_add]
    exact add_add_add_comm ..
  pair v w e u m := by rw [map_add, h.pair v w e u m, k.pair v w e u m]
  move v w n e u m := by rw [h.move v w n e u m, k.move v w n e u m]
  price v t q := (h.price v t q).add (k.price v t q)
  flow t s e u m := (h.flow t s e u m).add (k.flow t s e u m)
  joint s e := (h.joint s e).add (k.joint s e)

theorem neg (h : Score p a C) : Score p a (fun f u => -C f u) where
  lin u v w x y e _ m := by
    dsimp only
    rw [h.lin u v w x y e m]
    simp only [Pi.add_apply, Pi.smul_apply, smul_neg, neg_add]
  pair v w e u m := by rw [map_neg, h.pair v w e u m]
  move v w n e u m := by rw [h.move v w n e u m]
  price v t q := (h.price v t q).neg
  flow t s e u m := (h.flow t s e u m).neg
  joint s e := (h.joint s e).neg

theorem mul (h : Score p a C) {c} (k : Tone p b c) :
    Score p (a+b) (fun f u => C f u * c u) where
  lin u v w x y e _ m := by
    dsimp only
    rw [h.lin u v w x y e m]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
  pair v w e u m := by rw [map_mul, h.pair v w e u m, k.real u m]
  move v w n e u m := by rw [h.move v w n e u m, k.move n u m]
  price v t q u m := by
    rw [← add_assoc]
    exact (h.price v t q u m).mul (k.price u (t.sub m))
  flow t s e u m := (h.flow t s e u m).mul (k.flow t u m)
  joint s e := (h.joint s e).mul (k.lifts.comp LiftsOn.id.snd fun _ m => m.2)

theorem mul_left (h : Score p a C) {c} (k : Tone p b c) :
    Score p (a+b) (fun f u => c u * C f u) := by
  simp_rw [mul_comm (c _)]
  exact h.mul k

theorem sum {ι : Type*} {s : Finset ι} {F : ι → MF → K4 → KC}
    (h : ∀ i ∈ s, Score p a (F i)) :
    Score p a (fun f u => ∑ i ∈ s, F i f u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert i s n ih =>
    simp only [Finset.sum_insert n]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j m => h j (Finset.mem_insert_of_mem m))

end Score

theorem Grade.mono {C} (h : Grade p a C) (le : b ≤ a) : Grade p b C :=
  fun i j => (h i j).mono le

theorem Grade.zero : Grade p a (fun _ => 0) :=
  fun _ _ => Score.zero

theorem Grade.add {C D} (h : Grade p a C) (k : Grade p a D) :
    Grade p a (fun f => C f + D f) :=
  fun i j => (h i j).add (k i j)

theorem Grade.ramp {C} (h : Grade p a C) :
    Grade p a (fun f u => (p.ramp (u 2) (u 3) : KC) • C f u) :=
  fun i j => ((h i j).mul_left (Tone.ramp p)).mono (add_zero a).ge

/-! ## Limits and inversion -/

open Filter

/-- Pass to the limit of operators. We use convergence uniform on each
price class, sufficient also for the family lifts. -/
theorem Score.limit {S : ℕ → MF → K4 → KC} {C}
    (g : ∀ n, Score p a (S n))
    (cv : ∀ q r, ∀ᶠ n in atTop,
      ∀ f, Thin p f → PriceOn (zone p) q f →
        PriceOn (zone p) r (S n f - C f)) :
    Score p a C := by
  have pt {f} (hf : Thin p f) {u} (hu : u ∈ zone p) :
      LimZ atTop (fun n => S n f u) (C f u) :=
    let ⟨q, h⟩ := hf.bound; fun r => (cv q r).mono fun _ c => c f hf h u hu
  constructor
  · intro f i j hf hi hj x y e u m
    exact ((pt hf m).congr (Eventually.of_forall fun n => (g n).lin hf hi hj x y e m)).uniq
      (((pt hi m).const_smul x).add ((pt hj m).const_smul y))
  · intro f i hf hi e u m
    apply LimZ.uniq _ (pt hi m)
    intro r
    exact (pt hf m r).mono fun n k => by
      dsimp only
      rw [← (g n).pair hf hi e u m, ← map_sub]
      exact k.conj
  · intro f i d hf hi hd e u m
    exact ((pt hf m).congr (Eventually.of_forall fun n => (g n).move hf hi hd e u m)).uniq
      (pt hi (hd.zone m))
  · intro f V q hf t h u m
    exact (pt hf (t.sub m)).price (Eventually.of_forall fun n => (g n).price hf t h _ m)
  · intro u r f t s h v k
    exact arc_of_convs (fun n => (g n).flow t s h v k) fun x hx =>
      pt (s.thin x hx) (k.zone t hx)
  · intro α A _ f s e
    obtain ⟨q, k⟩ := s.bound
    apply LiftsOn.limit
    intro r
    obtain ⟨n, h⟩ := (cv q r).exists
    exact ⟨_, (g n).joint s e, fun _ m => h _ (s.thin _ m.1) (k _ m.1) _ m.2⟩

theorem Grade.limit {S : ℕ → MF → MF} {C} (g : ∀ n, Grade p a (S n))
    (cv : ∀ q r, ∀ᶠ n in atTop,
      ∀ f, Thin p f → PriceOn (zone p) q f →
        PriceOn (zone p) r (S n f - C f)) :
    Grade p a C :=
  fun i j => Score.limit (fun n => g n i j) fun q r =>
    (cv q r).mono fun _ h f hf k u m => h f hf k u m i j

/-- Neumann series. We formulate this as solving an operator
equation; no closed-set conditions or regularity hypotheses on the
inputs beyond thinness. -/
theorem Grade.neumann {A T} (g : Grade p a A) (t : Grade p b T) (hb : 0 < b) :
    ∃ Y, Grade p a Y ∧
      ∀ ⦃f⦄, Thin p f → EqOn (Y f) (A f + T (Y f)) (zone p) := by
  let S : ℕ → MF → MF := Nat.rec (fun _ => 0) (fun _ s f => A f + T (s f))
  have s (n) : Grade p a (S n) := by
    induction n with
    | zero => exact .zero
    | succ n ih => exact g.add ((t.comp ih).mono (le_add_of_nonneg_right hb.le))
  have dif {f q} (hf : Thin p f) (k : PriceOn (zone p) q f)
      (n j : ℕ) (le : n ≤ j) :
      PriceOn (zone p) (q+a+n*b) (S n f - S j f) := by
    induction n generalizing j with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact ((s 0).price hf (zone_tail p) k).sub ((s j).price hf (zone_tail p) k)
    | succ n ih =>
      obtain _|j := j
      · exact absurd le (Nat.not_succ_le_zero _)
      change PriceOn _ _ ((A f + _) - (A f + _))
      rw [add_sub_add_left_eq_sub, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact t.price_sub ((s n).thin hf) ((s j).thin hf) (zone_tail p)
        (ih j (Nat.le_of_succ_le_succ le))
  have late (q r : ℝ) : ∀ᶠ n : ℕ in atTop, r ≤ q+a+n*b := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((r-(q+a))/b)
    exact (eventually_ge_atTop n).mono fun i le => by
      have h := (div_lt_iff₀ hb).mp (hn.trans_le (Nat.cast_le.mpr le))
      linarith only [h]
  have complete (f : MF) (u : K4) :
      ∃ y, Thin p f → u ∈ zone p → Convs (fun n => S n f u) y := by
    classical
    by_cases h : Thin p f ∧ u ∈ zone p
    · obtain ⟨q, k⟩ := h.1.bound
      have c : PriceCauchy (fun n => S n f u) := by
        intro r
        obtain ⟨n, hn⟩ := (late q r).exists
        exact ⟨n, fun i hi j hj =>
          ((dif h.1 k n i hi u h.2).sub_symm.sub_trans (dif h.1 k n j hj u h.2)).mono hn⟩
      exact c.complete.imp fun _ d _ _ => d
    · exact ⟨0, fun x y => (h ⟨x, y⟩).elim⟩
  choose Y H using complete
  have cv {f q} (hf : Thin p f) (k : PriceOn (zone p) q f) (n : ℕ) :
      PriceOn (zone p) (q+a+n*b) (S n f - Y f) := by
    intro u hu
    exact ((H f u hf hu).sub_price ((eventually_ge_atTop n).mono
      fun j le => (dif hf k n j le u hu).sub_symm)).sub_symm
  have gY : Grade p a Y :=
    .limit s fun q r => (late q r).mono fun n le _ hf k => (cv hf k n).mono le
  refine ⟨Y, gY, fun f hf u hu => eq_of_price fun r => ?_⟩
  obtain ⟨q, k⟩ := hf.bound
  obtain ⟨n, le⟩ := (late q r).exists
  have w : r ≤ q+a+n*b+b := le.trans (le_add_of_nonneg_right hb.le)
  have d := t.price_sub ((s n).thin hf) (gY.thin hf) (zone_tail p) (cv hf k n)
  have e := cv hf k (n+1)
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc] at e
  have d' : PriceOn (zone p) r (S (n+1) f - (A f + T (Y f))) := by
    change PriceOn _ _ ((A f + _) - _)
    rw [add_sub_add_left_eq_sub]
    exact d.mono w
  exact ((e.mono w).sub_symm.sub_trans d') u hu

end

/-!
# Derivatives and primitives for soft evolution

ADS demit. Two operations with good scores:

* Tangential differentiation, losing only at the tangential width.
* Radial integration from the bar, gaining the shortness of the zone.
  For arc estimates along the path, we integrate back over a fixed
  interval and but for a small tail need no radial width in this step.

Integrals here are oriented.
-/

open ZoomCalc T.Glide

open Ultra Set Filter
open Raw (PriceOn)
open scoped ComplexConjugate

-- We keep common section assumptions rather than pruning in each lemma.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Forecast] [Zoom]

/-- Unit direction. -/
abbrev dir (i : Fin 4) : K4 := Pi.single i 1

def step (i : Fin 4) (f : K4 → KC) (u : K4) : KC :=
  difZ f u (dir i)

variable (p : Frame)

/-- Radial primitive. -/
def play (f : K4 → KC) (u : K4) : KC :=
  integralZ (boxZ (bar p) (u 2)) (fun x => f (put u x))

/-- Derivative. -/
def beat (i : Fin 4) (f : MF) (u : K4) : KM :=
  EE.Spot.dm f u i

def note (f : MF) (u : K4) : KM :=
  Matrix.of fun i j => play p (fun v => f v i j) u

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory]

variable {p} [Live p]
variable {a q : ℝ} {u : K4} {V : Set K4} {i : Fin 4} {f : K4 → KC}

private abbrev mirror : KC →ₗ[K] KC := (starLinearEquiv K).toLinearMap
private abbrev times : KC →ₗ[K] KC →ₗ[K] KC := LinearMap.mul K KC

/-! ## Tangential derivatives -/

theorem zone_nearby (hu : u ∈ zone p) : ∀ᶠ v in nhdsZ u, v ∈ zone p :=
  mem_of_superset (disc_mem_nhdsZ _) (zone_disc hu)

theorem cost_dir : Price 0 (dir i) := by
  intro j
  rw [dir, Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

theorem Thin.price_step (hf : Thin p f) (hi : i ≠ 2)
    (t : Tail p V) (k : PriceOn V q f) :
    PriceOn V (q - p.tang) (step i f) := by
  intro u hu
  have h (s : K) (hs : s ∈ delta) :
      u + s • mon (- -p.tang) • dir i ∈ V ∩ tile p (cap p) u := by
    have d : High p.tang (u + s • mon (- -p.tang) • dir i - u) := by
      rw [add_sub_cancel_left, neg_neg]
      simpa only [add_zero, zero_add] using
        (show High 0 s from hs).smul_price ((Price.mon p.tang).smul cost_dir)
    have e : (u + s • mon (- -p.tang) • dir i) 2 = u 2 := by simp [dir, hi.symm]
    exact ⟨t.thick hu e d, tile_iff.mpr
      ⟨by rw [e, sub_self]; exact .zero, fun j _ => d.apply j⟩⟩
  exact price_difZ_of_arc_scaled
    (hf.wide u (t.sub hu) (.line _ _) (fun _ hs => (h _ hs).2))
    (fun s hs => k _ (h s hs).1)

theorem Score.step {C} (g : Score p a C) (hi : i ≠ 2) :
    Score p (a - p.tang) (step i ∘ C) where
  lin v w z x y e u m :=
    let k := (((g.thin w).hol m).hasDifZ (dir i)).linear (times x)
    let l := (((g.thin z).hol m).hasDifZ (dir i)).linear (times y)
    ((k.add l).congr ((zone_nearby m).mono fun _ n => (g.lin v w z x y e n).symm)).difZ
  pair v w e u m :=
    let k := (((g.thin v).hol m).hasDifZ (dir i)).linear mirror
    (k.congr ((zone_nearby m).mono fun _ => g.pair v w e _)).difZ.symm
  move {f h d} v w j e u m :=
    difZ_congr_line (((limZ_line u (dir i)).tendsto.eventually (zone_nearby m)).mono
      fun s n => (g.move v w j e _ n).trans (congrArg _ (add_right_comm u _ d)))
  price {f V q} v t k := by
    rw [← add_sub_assoc]
    exact (g.thin v).price_step hi t (g.price v t k)
  flow b s k u m := by
    refine arc_of_hasDifZ (fun t ht =>
      (((g.thin (s.thin t ht)).hol (m.zone b ht)).hasDifZ (dir i))) ?_
    filter_upwards [disc_mem_nhdsZ p.tang] with t h
    have h' : High p.tang t := by simpa using mem_disc.mp h
    exact g.flow b s k _ (m.side (by simpa only [add_zero] using h'.smul_price cost_dir)
      (by simp [dir, hi.symm]))
  joint s k := by
    refine LiftsOn.difZ_family (r := cap p) ?_ ?_ LiftsOn.id.snd (.const (dir i))
    · exact (g.joint s k).comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
        (fun _ h => ⟨h.1.1, zone_disc h.1.2 h.2⟩)
    · exact fun _ h => ((g.thin (s.thin _ h.1)).wide _ h.2).mono (disc_tile p)

theorem Grade.beat {C} (g : Grade p a C) (hi : i ≠ 2) :
    Grade p (a - p.tang) (beat i ∘ C) :=
  fun j k => (g j k).step hi

/-! ## Primitives -/

@[simp] theorem put_same : put u (u 2) = u := Function.update_eq_self ..

theorem put_plus (u : K4) (t : K) :
    put u (u 2 + t) = u + t • dir 2 := by
  ext i
  by_cases h : i = 2
  · simp [put, h, dir]
  · simp [put, h, dir]

private theorem lifts_put {A R : Type} [Reps A R] {S : Set A}
    {g : A → K4} {x : A → K} (hg : LiftsOn g S) (hx : LiftsOn x S) :
    LiftsOn (fun t => put (g t) (x t)) S := by
  refine .pi fun i => ?_
  by_cases h : i = 2
  · exact hx.congr fun _ _ => by simp [put, h]
  · exact (hg.apply i).congr fun _ _ => by simp [put, h]

theorem lifts_step (hf : Thin p f) (i) : LiftsOn (step i f) (zone p) :=
  LiftsOn.difZ_family (hf.lifts.comp LiftsOn.id.snd (fun _ hz => zone_disc hz.1 hz.2))
    (fun _ hu => (hf.wide _ hu).mono (disc_tile p)) .id (.const _)

theorem along {S : Set K} (l : LiftsOn f (zone p)) (m : ∀ x ∈ S, put u x ∈ zone p) :
    LiftsOn (fun x => f (put u x)) S :=
  l.comp (lifts_put (.const u) .id) m

private theorem segment (hu : u ∈ zone p) {x} (hx : x ∈ (boxZ (bar p) (u 2)).set) :
    put u x ∈ zone p :=
  zone_put hu (by rwa [boxZ_set_k] at hx)

theorem price_play (l : LiftsOn f (zone p)) (t : Tail p V) (k : PriceOn V q f) :
    PriceOn V (q + p.len) (play p f) := by
  intro u hu
  rw [add_comm]
  refine price_integralZ_finite ?_ (along l (fun _ => segment (t.sub hu))) ?_
  · rw [boxZ_mass_k]
    exact (zone_price (t.sub hu)).sub (bar_price p)
  · rw [boxZ_set_k]
    exact fun _ hx => k _ (t.up hu hx)

theorem step_play (l : LiftsOn f (zone p)) (hu : u ∈ zone p) :
    step 2 (play p f) u = f u := by
  have near : NearZ (u 2) {x | put u x ∈ zone p} := by
    refine ⟨cap p, fun x hx => tile_zone hu (tile_iff.mpr ⟨?_, fun i hi => ?_⟩)⟩
    · rw [put, Function.update_self]; exact hx
    · rw [put, Function.update_of_ne hi, sub_self]; exact .zero
  have k := hasDifZ_primitive (along (u := u) l (fun _ h => h)) (fun _ => zone_put hu) near
  rw [put_same] at k
  refine (k.congr_line (Eventually.of_forall fun t => ?_)).difZ
  rw [smul_eq_mul, mul_one, ← put_plus, play]
  simp [put]

theorem play_step (h : Thin p f) (hu : u ∈ zone p) :
    play p (step 2 f) u = f u - f (put u (bar p)) := by
  conv_rhs => lhs; rw [← put_same (u := u)]
  refine integralZ_eq_sub (along h.lifts (fun _ => zone_put hu))
    (along (lifts_step h _) (fun _ => zone_put hu)) (fun x hx => ?_)
  refine ((h.hol (zone_put hu (uIoo_subset_uIcc_self hx))).hasDifZ
    (dir 2)).congr_line (Eventually.of_forall fun t => ?_)
  rw [← put_plus, smul_eq_mul, mul_one]
  simp [put]

theorem Flows.play {u : K → K4} {r} {f : K → K4 → KC}
    (h : Flows p u r f) (b : Trip p u r) (s : Uniform p delta f) :
    Flows p u r (play p ∘ f) := by
  intro v m
  let z := u 0 2
  let g (t x) := f t (put (v t) x)
  have reroute {x : K → K} (hx : Arc x)
      (e : (∃ c ∈ uIcc (bar p) z, x = fun _ => c) ∨ ∀ t ∈ delta, High r (x t - z)) :
      Track p u r (fun t => put (v t) (x t)) := by
    constructor
    · intro i
      by_cases j : i = 2
      · exact hx.congr fun _ _ => by simp [put, j]
      · exact (m.arc i).congr fun _ _ => by simp [put, j]
    · intro t ht i j
      simpa [put, j] using m.near t ht i j
    · simp only [put, Function.update_self]
      rcases e with ⟨c, hc, rfl⟩|e
      · exact .inl ⟨_, hc, fun _ _ => rfl⟩
      · exact .inr e
  have anchor {x} (hx : x ∈ uIcc (bar p) z) : Track p u r (fun t => put (v t) x) :=
    reroute (.const x) (.inl ⟨_, hx, rfl⟩)
  have lifts t (ht : t ∈ delta) :
      LiftsOn (g t) (uIcc (bar p) z ∪ uIcc z (v t 2)) := by
    refine along (s.thin t ht).lifts ?_
    rintro x (l|e)
    · exact (anchor l).zone b ht
    · rcases uIcc_subset_uIcc_union_uIcc (b := bar p) e with l|l
      · rw [uIcc_comm] at l
        exact (anchor l).zone b ht
      · exact zone_put (m.zone b ht) l
  have fixed {x} (hx : x ∈ uIcc (bar p) z) :
      Arc (fun t => integralZ (boxZ (bar p) x) (g t)) := by
    refine arc_integralZ_finite ?_ ?_
    · rw [boxZ_set_k]
      exact fun _ n => h _ (anchor (uIcc_subset_uIcc_left hx n))
    · rw [boxZ_set_k]
      exact fun t ht => (lifts t ht).mono ((uIcc_subset_uIcc_left hx).trans subset_union_left)
  rcases m.radial with ⟨x, hx, e⟩|e
  · refine (fixed hx).congr fun t ht => ?_
    change _ = integralZ (boxZ _ (v t 2)) _
    rw [e t ht]
  · have tail : Arc (fun t => integralZ (boxZ z (v t 2)) (g t)) := by
      refine arc_boxZ (.const z) (m.arc 2) ?_ ?_
      · intro t ht
        rw [boxZ_set_k]
        exact (lifts t ht).mono subset_union_right
      · intro x hx
        have px : Price 0 x := by
          rw [unitZ_set_k] at hx
          exact Price.one.of_abs_le (by rw [abs_of_nonneg hx.1, abs_one]; exact hx.2)
        refine h _ (reroute (x := fun t => z + (v t 2 - z)*x)
          ((Arc.const _).add (((m.arc 2).sub (.const _)).mul (.const _))) (.inr ?_))
        intro t ht
        rw [add_sub_cancel_left]
        simpa only [add_zero] using (e t ht).mul_price px
    exact ((fixed right_mem_uIcc).add tail).congr fun t ht => boxZ_add_k (lifts t ht)

theorem Score.play {C} (g : Score p a C) :
    Score p (a + p.len) (play p ∘ C) where
  lin {f j k} v w z x y e u m := by
    let μ := boxZ (bar p) (u 2)
    have X := map_integralZ μ (fun t => C j (put u t)) (times x)
    have Y := map_integralZ μ (fun t => C k (put u t)) (times y)
    refine Eq.trans ?_ (congrArg₂ (· + ·) X Y).symm
    rw [← integralZ_add]
    exact integralZ_congr fun _ h => g.lin v w z x y e (segment m h)
  pair {f j} v w e u m :=
    (map_integralZ _ _ mirror).trans
      (integralZ_congr fun _ h => g.pair v w e _ (segment m h))
  move {f j d} v w k e u m := by
    unfold Function.comp Soft.play
    rw [Pi.add_apply, k.1, add_zero]
    refine integralZ_congr fun x h => (g.move v w k e _ (segment m h)).trans (congrArg _ ?_)
    ext i
    by_cases n : i = 2
    · simp [put, n, k.1]
    · simp [put, n]
  price v t k := by
    rw [← add_assoc]
    exact price_play (g.thin v).lifts t (g.price v t k)
  flow b s k := (g.flow b s k).play b (g.uniform s)
  joint s k := by
    refine liftsOn_boxZ (.const (bar p)) (LiftsOn.id.snd.apply 2) ?_
    exact (g.joint s k).comp (LiftsOn.id.fst.fst.pair (lifts_put LiftsOn.id.fst.snd LiftsOn.id.snd))
      (fun _ h => ⟨trivial, segment h.1.2 h.2⟩)

theorem Grade.note {C} (g : Grade p a C) :
    Grade p (a + p.len) (note p ∘ C) :=
  fun i j => (g i j).play

theorem beat_apply (i) (f : MF) (u) (j k) :
    beat i f u j k = step i (fun v => f v j k) u := rfl

theorem note_entry (p : Frame) (f : MF) (j k) :
    (fun u => note p f u j k) = play p (fun u => f u j k) := rfl

theorem beat_note {f : MF} (h : Thin p f) (hu : u ∈ zone p) :
    beat 2 (note p f) u = f u := by
  refine Matrix.ext fun i j => ?_
  rw [beat_apply, note_entry]
  exact step_play (h.lifts.entry i j) hu

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Soft
