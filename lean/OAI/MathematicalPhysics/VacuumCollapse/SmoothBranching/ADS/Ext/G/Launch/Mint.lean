module

import Mathlib.Analysis.Real.Pi.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Nest.GeoNestOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Spoke
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDirection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Metro.Tie
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Cabinet.CabinetWork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.LaunchMinted
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Case.Linen

/-!
# Minting the fixed model

Reflecting proof (ADS G end). To the nest supplied by the
geometry and optics we add the slow wall gauge and TT data, and
check that this gives good model data. This model instance is used
downstream for launch, iteration starting from launch, and
transfer. We also provide tools to handle changes to the slow
fields in launching; the new gauge and TT data will approximate
these fixed data.

* `Bed`: wall stock tools
* `Store`: decks, floors and core/body chart calculus;
  transformation through launch; minting the model (`makeFoundry` etc)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
## Storage and slow wall dressing

Storage conveniences and reconstruction
for the slow metric.
-/

section

/-!
## Storing launch fields

Cutoffs for extending the cached fields periodically in artificial
directions and globally smooth, including families.
-/

section
open ZoomCalc AxK
open scoped Matrix

variable [Zoom]

/-- Cutoff on a band of radii. -/
structure Curtain where
  a : K
  b : K
  d : K
  apos : 0 < a
  bmax : b ≤ 10000
  width : 0 < d
  fee : ℝ
  fee_pos : 0 ≤ fee
  low_a : Low fee a
  low_d : Low fee d

namespace Curtain

variable (c : Curtain)

def band : Set (KV 4) := {x | c.a < srad x ∧ srad x < c.b}

def center : Set (KV 4) := {x | c.a + 2*c.d ≤ srad x ∧ srad x ≤ c.b - 2*c.d}

def cut (x : KV 4) : K :=
  K.smoothTransition ((srad x - c.a)/c.d - 1) *
    K.smoothTransition ((c.b - srad x)/c.d - 1)

theorem price (x) : Price 0 (c.cut x) := by
  simpa only [cut, add_zero] using
    (Price.smoothTransition ((srad x - c.a)/c.d - 1)).mul
      (Price.smoothTransition ((c.b - srad x)/c.d - 1))

variable {x : KV 4}

theorem hit (h : c.cut x ≠ 0) : c.a+c.d < srad x ∧ srad x < c.b-c.d := by
  constructor
  · by_contra! e
    apply h
    rw [cut, K.smoothTransition.zero_of_nonpos, zero_mul]
    rw [sub_nonpos, div_le_iff₀ c.width]
    linarith only [e]
  · by_contra! e
    apply h
    rw [cut]
    apply mul_eq_zero_of_right
    apply K.smoothTransition.zero_of_nonpos
    rw [sub_nonpos, div_le_iff₀ c.width]
    linarith only [e]

theorem mem (h : c.cut x ≠ 0) : x ∈ c.band :=
  ⟨(lt_add_of_pos_right c.a c.width).trans (c.hit h).1,
    (c.hit h).2.trans (sub_lt_self _ c.width)⟩

theorem one (h : x ∈ c.center) : c.cut x = 1 := by
  rw [cut, K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le, one_mul]
  all_goals rw [le_sub_iff_add_le, le_div_iff₀ c.width]; linarith only [h.1, h.2]

theorem sub : c.center ⊆ c.band := fun _ h => c.mem (by rw [c.one h]; exact one_ne_zero)

variable [AxK.Theory]

theorem high_srad {x y : KV 4} {r : ℝ} (h : y ∈ disc r x) :
    High r (srad y - srad x) := by

  obtain ⟨p, hp, a⟩ := h
  exact ⟨p, hp, price_srad_sub a⟩

theorem disc_band (h : c.cut x ≠ 0) : disc c.fee x ⊆ c.band := by
  intro y hy
  have a := (high_srad hy).abs_lt c.low_d
  rw [abs_of_pos c.width, abs_lt] at a
  exact ⟨by linarith only [a.1, (c.hit h).1], by linarith only [a.2, (c.hit h).2]⟩

theorem hol [ElemTheory] (h : x ∈ c.band) : Hol c.cut (disc c.fee x) := by
  have b := hol_srad (show Low c.fee (srad x) from fun e =>
    (e.abs_lt c.low_a).not_ge ((abs_of_pos c.apos).le.trans (h.1.le.trans (le_abs_self _))))
  apply Hol.mul
  · refine (hol_smoothTransition ((srad x - c.a)/c.d - 1)).comp ?_ ?_
    · simp only [div_eq_mul_inv]
      exact ((b.sub (.const _)).mul (.const _)).sub (.const _)
    intro y hy
    rw [mem_disc, sub_sub_sub_cancel_right, ← sub_div, sub_sub_sub_cancel_right]
    simpa only [sub_self] using (high_srad hy).div c.low_d
  · refine (hol_smoothTransition ((c.b - srad x)/c.d - 1)).comp ?_ ?_
    · simp only [div_eq_mul_inv]
      exact (((Hol.const _).sub b).mul (.const _)).sub (.const _)
    intro y hy
    rw [mem_disc, sub_sub_sub_cancel_right, ← sub_div, sub_sub_sub_cancel_left]
    simpa only [sub_self] using (high_srad hy).sub_symm.div c.low_d

theorem lift : LiftsOn c.cut Set.univ := by
  have b : LiftsOn srad Set.univ := ⟨_, model_srad⟩
  unfold cut
  simp only [div_eq_mul_inv]

  exact (((b.sub (.const _)).mul (.const _)).sub (.const _)).smoothTransition.mul
    ((((LiftsOn.const _).sub b).mul (.const _)).sub (.const _)).smoothTransition

theorem fold_eq (h : x ∈ c.center) : foldSpace x = x := by
  apply foldSpace_small
  have b := (c.sub h).2.le.trans c.bmax
  intro i hi
  refine le_trans ?_ b
  rw [← sq_le_sq₀ (abs_nonneg _) (srad_nonneg x), sq_abs, srad_sq]
  fin_cases i
  · exact (hi rfl).elim
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
  · exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem srad_true (b : Ticks K) {v} (hv : Slides b.trueSpace v) (x) :
    srad (x+v) = srad x := by
  rcases b.slides_trueSpace.mp hv with ⟨i, _, rfl⟩
  rw [show vec4 (i*b.period) 0 0 0 = (i*b.period) • dt by
        funext j; fin_cases j <;> simp [vec4, dt], ← shiftT_eq_add_smul, srad_shiftT]

theorem tile (b) : Tiles (Ticks.trueSpace b) c.cut := by
  intro v hv x
  rw [cut, srad_true b hv]
  rfl

variable {A : Type} [AddCommGroup A] [Module K A]

/-- Make artificial periods and cut off to the band. -/
def store (f : KV 4 → A) (x : KV 4) : A :=
  c.cut (foldSpace x) • f (foldSpace x)

theorem store_eq (f : KV 4 → A) (h : x ∈ c.center) : c.store f x = f x := by
  rw [store, c.fold_eq h, c.one h, one_smul]

omit [AxK.Theory] in
theorem store_price [Prices A] [PriceSMul K A] [PriceGroup A] {p : ℝ} {f : KV 4 → A}
    (h : ∀ x ∈ c.band, Price p (f x)) (x) : Price p (c.store f x) := by
  by_cases a : c.cut (foldSpace x) = 0
  · rw [store, a, zero_smul]
    exact .zero
  · simpa only [zero_add, store] using (c.price _).smul (h _ (c.mem a))

variable [ElemTheory] [ArcTheory]

theorem store_tile {b : Ticks K} {f : KV 4 → A}
    (h : TilesOn b.trueSpace c.band f) : Tiles b.spacePer (c.store f) := by
  refine Tiles.wrap (f := fun y => c.cut y • f y) ?_ b.wrap_space
  intro v hv x
  dsimp only
  rw [c.tile b hv]
  by_cases a : c.cut x = 0
  · rw [a, zero_smul, zero_smul]
  · rw [h hv (c.mem a)]

local instance : Nonempty (Ticks K) := by
  exact ⟨by constructor <;> exact 0⟩

theorem store_hol [Prices A] [Arcs A] [Cart A] {r : ℝ} {f : KV 4 → A}
    (w : c.fee ≤ r) (h : ∀ x ∈ c.band, Hol f (disc r x)) (x) :
    Hol (c.store f) (disc r x) := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (Ticks K))
  have r0 := c.fee_pos.trans w
  refine Hol.comp (g := fun y => c.cut y • f y) ?_ (b.wrap_space.hol' r0 _) (b.wrap_space.mapsTo r0 x)
  by_cases a : ∃ y ∈ disc r (foldSpace x), c.cut y ≠ 0
  · rcases a with ⟨y, hy, a⟩
    rw [← disc_eq hy]
    exact ((c.hol (c.mem a)).mono fun _ d => High.mono d w).smul (h _ (c.mem a))
  · push Not at a
    exact (Hol.const 0).congr fun y hy => by rw [a y hy, zero_smul]

variable {I J R : Type} [Reps I J] [Reps A R] [SMul ℝ R] [RepsSMul K ℝ A R]

theorem store_lift {U : Set I} {y : I → KV 4} {f : I → KV 4 → A}
    (g : LiftsOn y U)
    (h : ∀ z : I → KV 4, LiftsOn z U →
      LiftsOn (fun i => f i (z i)) {i ∈ U | z i ∈ c.band}) :
    LiftsOn (fun i => c.store (f i) (y i)) U := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (Ticks K))
  let z i := foldSpace (y i)
  have hz : LiftsOn z U := b.wrap_space.lift.comp g (Set.mapsTo_univ ..)
  have l : LiftsOn (fun i => srad (z i)) U :=
    LiftsOn.comp ⟨_, model_srad⟩ hz (Set.mapsTo_univ ..)
  refine LiftsOn.glue₂ (P := fun i => z i ∈ c.band)
    ((DetectOn.lt (.const _) l).and (.lt l (.const _)))
    ((DetectOn.lt l (.const (c.a+c.d))).or (.lt (.const (c.b-c.d)) l)) ?_ ?_ ?_
  · intro i _
    by_cases a : srad (z i) < c.a+c.d
    · exact .inr (.inl a)
    by_cases w : c.b-c.d < srad (z i)
    · exact .inr (.inr w)
    exact .inl ⟨(lt_add_of_pos_right c.a c.width).trans_le (not_lt.mp a),
      (not_lt.mp w).trans_lt (sub_lt_self _ c.width)⟩
  · exact ((c.lift.comp hz (Set.mapsTo_univ ..)).mono fun _ t => t.1).smul (h z hz)
  · refine (LiftsOn.const 0).congr fun i hi => ?_
    have e : c.cut (z i) = 0 := by
      by_contra a
      exact hi.2.elim (c.hit a).1.asymm (c.hit a).2.asymm
    rw [store, e, zero_smul]

variable [Prices A] [Arcs A] [Cart A]

theorem stored {p r : ℝ} {b : Ticks K} {f : KV 4 → A}
    (w : c.fee ≤ r)
    (a : ∀ x ∈ c.band, Price p (f x))
    (g : ∀ x ∈ c.band, Hol f (disc r x))
    (t : TilesOn b.trueSpace c.band f)
    (l : LiftsOn f c.band) : Stored p r b.spacePer (c.store f) :=
  ⟨c.store_price a, c.store_hol w g, c.store_tile t,
    c.store_lift (f:=fun _ => f) .id fun _ hz =>
      l.comp (hz.mono fun _ h => h.1) (fun _ h => h.2)⟩

theorem storedOn {p r : ℝ} {b : Ticks K} {D : Set I} {f : I → KV 4 → A}
    (w : c.fee ≤ r)
    (a : ∀ i ∈ D, ∀ x ∈ c.band, Price p (f i x))
    (g : ∀ i ∈ D, ∀ x ∈ c.band, Hol (f i) (disc r x))
    (t : ∀ i ∈ D, TilesOn b.trueSpace c.band (f i))
    (l : LiftsOn (Function.uncurry f) (D ×ˢ c.band)) :
    StoredOn D p r b.spacePer (fun i => c.store (f i)) :=
  ⟨fun i h => c.store_price (a i h), fun i h => c.store_hol w (g i h),
    fun i h => c.store_tile (t i h),
    c.store_lift (U:=D ×ˢ Set.univ) (f:=fun x => f x.1) LiftsOn.id.snd fun _ hz =>
      l.comp (LiftsOn.id.fst.pair (hz.mono fun _ h => h.1)) (fun _ h => ⟨h.1.1, h.2⟩)⟩

end Curtain
end

/-!
## Dress the effective mean

For the slow metric we prescribe mean gauge and base Cauchy
data on the wall. We first shave off low-order errors,
then apply the wall rotor to recover connection data and the
wall TT projection to match stress.
Prices are quantified for an arbitrarily good approximate
vacuum. We make these choices before adding any wave corrections.

-/

section
namespace Bed

open ZoomCalc AxK Drums
open scoped Matrix

variable [Zoom]

/-- The strip on which we use radial reconstruction. -/
def strip (r : ℝ) : Set (KV 4) := {x | High r (z x)}

variable {r : ℝ} {x : KV 4}

theorem wall (h : z x = 0) : x ∈ strip r := show High r (z x) by rw [h]; exact .zero

theorem disc_strip [FrameTheory] [ArcTheory] (hr : 0 < r) (h : x ∈ strip r) :
    disc r x ⊆ strip r := fun _ => high_depth hr.le h

theorem tiny (hr : 0 < r) : mon (2*r) < 1/10 := by
  have a := (Price.mon (2*r)).high (show 0 < 2*r by positivity)
  have q := (ExactPrice.one (A:=K)).low.div (Price.ofNat 10) (by norm_num)
  rw [sub_zero] at q
  have b := a.abs_lt q
  simpa only [abs_of_pos (mon_pos _), abs_of_pos (show (0:K)<1/10 by norm_num)] using b

theorem pi_bounds : 3 < K.pi ∧ K.pi < 4 := by
  have h : 3 < Real.pi ∧ Real.pi < 4 := by constructor <;> linarith only [Real.pi_gt_d2, Real.pi_lt_d2]
  simpa only [K.pi, map_ofNat] using And.intro (K.real_strictMono h.1) (K.real_strictMono h.2)

theorem apos (hr : 0 < r) : 1 < K.pi/2 - 3 * mon (2*r) := by
  linarith only [pi_bounds.1, tiny hr]

def neck (hr : 0 < r) : Curtain where
  a := K.pi/2 - 3 * mon (2*r)
  b := K.pi/2 + 3 * mon (2*r)
  d := mon (2*r)
  apos := zero_lt_one.trans (apos hr)
  bmax := by linarith only [pi_bounds.2, tiny hr]
  width := mon_pos _
  fee := 2*r
  fee_pos := by positivity
  low_a := fun h => ((h.mono (by positivity : 0 ≤ 2*r)).abs_lt_mon).not_ge
    (by rw [mon_zero]; exact (apos hr).le.trans (le_abs_self _))
  low_d := (ExactPrice.mon _).low

theorem band (hr : 0 < r) : (neck hr).band ⊆ strip r := by
  rintro x ⟨a, b⟩
  simp only [neck] at a b
  have e : |z x| ≤ |3 * mon (2*r)| := by
    apply le_trans _ (le_abs_self _)
    rw [z, abs_le]
    constructor <;> linarith only [a, b]
  exact (((Price.ofNat _).mul (Price.mon _)).of_abs_le e).high (by linarith only [hr])

theorem center (hr : 0 < r) : strip (2*r) ⊆ (neck hr).center := by
  intro x h
  have b := High.abs_lt_mon h
  rw [z, abs_lt] at b
  constructor <;> simp only [neck] <;> linarith only [b.1, b.2]

/-- Gauge data induced by a cleaned cloth. -/
structure Stock where
  rr : ℝ
  pos : 0 < rr
  ticks : Ticks K
  g : Cloth

instance : Nonempty Silk.Shuttle := ⟨⟨0, 0⟩⟩

def shuttle (b : Ticks K) : Silk.Shuttle := Classical.epsilon (·.Good b.drum)

namespace Stock

variable (s : Stock)

abbrev d := s.ticks.drum
abbrev duo := rotor s.d s.g
abbrev tau := cubic s.d s.g
abbrev needle := shuttle s.ticks
abbrev thread := s.needle.pot s.tau

def ink := (neck s.pos).store s.duo.ink
def pot := (neck s.pos).store s.thread
def charge := s.needle.charge s.tau

/-- Conditions on the cleaned Base. -/
structure Good : Prop where
  frame : s.d.Framed
  canvas : ∀ {x}, x ∈ strip s.rr → Canvas s.d s.g s.rr x
  fg : ∀ {x}, x ∈ strip s.rr → FG5 s.d s.g s.rr x
  lift : LiftsOn s.g (strip s.rr)
  period : ∀ {x}, x ∈ strip s.rr → ∀ i, IntK i →
    s.g (shiftT (i*s.ticks.period) x) = s.g x

/-- For the TT projection on the loop we use antipodal symmetry (only
needed on the cubic itself). -/
structure Paid (p : ℝ) : Prop extends s.Good where
  ein : ∀ {x}, x ∈ strip s.rr → Price p (WAction.B omega s.g x)

  parity : ∀ {x}, z x = 0 → Rigid.parity.cloth (s.tau (Rigid.parity.φ x)) = s.tau x
  duration : 0 < s.ticks.period
  beat : Silk.Beat s.d s.ticks.period
  length : Price (-s.rr) s.ticks.period

theorem double : s.rr ≤ 2*s.rr := by linarith only [s.pos]

theorem ink_eq [AxK.Theory] (h : x ∈ strip (2*s.rr)) : s.ink x = s.duo.ink x :=
  (neck s.pos).store_eq _ (center s.pos h)

theorem pot_eq [AxK.Theory] (h : x ∈ strip (2*s.rr)) : s.pot x = s.thread x :=
  (neck s.pos).store_eq _ (center s.pos h)

/-- Tiles from true periods. -/
theorem tile [AxK.Theory] {A} {f : KV 4 → A} {b : Ticks K} {U : Set (KV 4)}
    (h : ∀ {x}, x ∈ U → ∀ i, IntK i → f (shiftT (i*b.period) x) = f x) :
    TilesOn b.trueSpace U f := by
  intro t ht x hx
  rcases b.slides_trueSpace.mp ht with ⟨i, hi, rfl⟩
  rw [show vec4 (i*b.period) 0 0 0 = (i*b.period) • dt by
        funext j; fin_cases j <;> simp [vec4, dt], ← shiftT_eq_add_smul]
  exact h hx i hi

end Stock

variable [FrameTheory] [ArcTheory]

theorem cubic_close {d : Drum K} {g g' : Cloth} {q : ℝ}
    (h : Canvas d g r x) (h' : Canvas d g' r x)
    (e : ∀ y ∈ disc r x, Price q (g y - g' y)) :
    Price (q-3*r) (cubic d g x - cubic d g' x) := by

  have b := Canvas.blank h.framed h.width h.depth
  rw [cubic, cubic, ← smul_sub, inward, inward,
    show g - d.blank = (fun y => g y - d.blank y) from rfl,
    show g' - d.blank = (fun y => g' y - d.blank y) from rfl,
    (h.hol.at_disc mem_disc_self).iterZ_sub (b.hol.at_disc mem_disc_self),
    (h'.hol.at_disc mem_disc_self).iterZ_sub (b.hol.at_disc mem_disc_self),
    sub_sub_sub_cancel_right,
    ← (h.hol.at_disc mem_disc_self).iterZ_sub (h'.hol.at_disc mem_disc_self)]
  have v : Price 0 (fun _ : Fin 3 => -dr x) :=
    fun _ => (FrameTheory.velvet.dr.price h.around).neg
  have six : Price 0 (6:K)⁻¹ := by
    simpa only [map_inv₀, map_ofNat] using Price.real ((6:ℝ)⁻¹)
  exact (six.smul ((h.hol.sub h'.hol).price_iterZ_disc' e mem_disc_self 3 v)).mono
    (by push_cast; linarith only)

namespace Stock.Good

variable {s : Stock} (h : s.Good)
include h

theorem cubic_price (a : x ∈ strip s.rr) : Price (0-3*s.rr) (s.tau x) := by
  have b := Canvas.blank h.frame s.pos.le a
  simpa only [cubic_blank, sub_zero] using cubic_close (h.canvas a) b
    (fun y hy => ((h.canvas a).price hy).sub (b.price hy))

omit [FrameTheory] [ArcTheory] in
theorem proj [Silk.Weave] : s.needle.Good s.d :=
  Classical.epsilon_spec (Silk.Weave.project h.frame)

theorem inward_lift [TransferTheory] [FilterTheory] (j) : LiftsOn (inward s.d s.g j) (strip s.rr) := by
  have ha : strip s.rr ⊆ Around := fun _ a => (h.canvas a).around
  have hd : LiftsOn (s.g - s.d.blank) (strip s.rr) :=
    h.lift.sub (h.frame.velvet.blank.lift.mono ha)
  have hl : LiftsOn (fun y _ => -dr y : KV 4 → Fin j → KV 4) (strip s.rr) :=
    .pi fun _ => (FrameTheory.velvet.dr.lift.mono ha).neg
  exact
    (hd.iterZ_local (fun y a =>
      ⟨disc_strip s.pos a, (h.canvas a).hol.sub (Canvas.blank h.frame s.pos.le a).hol⟩) j).comp
      (LiftsOn.id.pair hl) (fun _ hy => ⟨hy, trivial⟩)

theorem tau_lift [TransferTheory] [FilterTheory] : LiftsOn s.tau (strip s.rr) :=
  (LiftsOn.const ((6:K)⁻¹)).smul (h.inward_lift 3)

variable [RotorTheory]

theorem basis [TransferTheory] [FilterTheory] : Silk.Ready s.rr Set.univ s.tau where
  width := s.pos.le
  thick _ _ := Set.subset_univ _
  lifts := h.tau_lift.mono fun _ e => wall e.1
  hol _ e := (h.canvas (wall e.1)).made.cubic_hol
  bounded := ⟨_, fun _ e => h.cubic_price (wall e.1)⟩

omit [ArcTheory] in
theorem duo_price (a : x ∈ strip s.rr) :
    Price (0-2*s.rr) (s.duo.A x) ∧ Price (0-6*s.rr) (s.duo.ink x) :=
  (h.canvas a).price_of_blank (fun _ b => ((h.canvas a).price b).sub
    ((Canvas.blank h.frame s.pos.le a).price b))

theorem shifts [Cabinet.Theory] (a : x ∈ strip s.rr) (i : K) (hi : IntK i) :
    s.tau (shiftT (i*s.ticks.period) x) = s.tau x ∧
    s.duo.A (shiftT (i*s.ticks.period) x) = s.duo.A x ∧
    s.duo.ink (shiftT (i*s.ticks.period) x) = s.duo.ink x := by
  let R := Rigid.delay (i*s.ticks.period)
  have ha := h.canvas a
  have a' : R.φ x ∈ strip s.rr := by simpa [strip] using a
  have hb := h.canvas a'
  have e : ∀ y ∈ disc s.rr x, s.g y = R.cloth (s.g (R.φ y)) := by
    intro y b
    simp [R, Rigid.cloth_apply, Rigid.φ_delay, h.period (disc_strip s.pos a b) i hi]
  have t := (Cabinet.Theory.rigid R h.frame s.pos.le a ha.hol hb.hol e).1
  have ⟨u, v⟩ := rotor_spec.rigid R ha hb e
  refine ⟨?_, funext fun j => ?_, ?_⟩

  · simpa [R, Rigid.cloth_apply, Rigid.φ_delay] using t.symm
  · simpa [R, Rigid.paint_apply, Rigid.ink_apply, Rigid.φ_delay, Matrix.one_apply] using congrFun u.symm j
  · simpa [R, Rigid.ink_apply, Rigid.φ_delay] using v.symm

variable [Cabinet.Theory] [ElemTheory] [AxK.Theory]

theorem ink_stored :
    Stored (0-6*s.rr) (2*s.rr) s.ticks.spacePer s.ink :=
  (neck s.pos).stored (le_refl (2*s.rr))
    (fun _ a => (h.duo_price (band s.pos a)).2)
    (fun _ a => (h.canvas (band s.pos a)).made.ink.mono (disc_anti s.double))
    (tile (fun a i hi => (h.shifts (band s.pos a) i hi).2.2))
    ((liftsOn_rotor (fun _ => h.canvas) (fun _ => disc_strip s.pos) h.lift).2.mono (band s.pos))

theorem pot_stored [Silk.Weave] [TransferTheory] [FilterTheory] :
    Stored (0-6*s.rr) (2*s.rr) s.ticks.spacePer s.pot :=
  (neck s.pos).stored (le_refl (2*s.rr))
    (fun _ _ => (h.proj.price h.basis _ trivial (fun _ a => h.cubic_price (wall a.1))).mono
      (by linarith only [s.pos]))
    (fun _ _ => (h.proj.hol h.basis _ trivial).mono (disc_anti s.double))
    (tile fun _ i hi => (h.proj.shift ..).trans (h.proj.sameTime _ fun _ a =>
      (h.shifts (wall a.1) i hi).1))
    ((h.proj.lifts h.basis).mono fun _ _ => trivial)

omit [Cabinet.Theory] [ElemTheory] [AxK.Theory] in
theorem charge [TransferTheory] [FilterTheory] [Silk.Weave] : Price (0-6*s.rr) s.charge :=
  (h.proj.charge_price h.basis trivial (fun _ a => h.cubic_price (wall a.1))).mono
    (by linarith only [s.pos])

end Stock.Good

omit [FrameTheory] [ArcTheory] in
theorem cut_compare {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceSMul K A]
    [PriceGroup A] {q : ℝ} (c : Curtain) {f g : KV 4 → A}
    (e : ∀ x ∈ c.band, Price q (f x - g x)) (x) :
    Price q (c.store f x - c.store g x) := by
  simpa only [Curtain.store, smul_sub] using c.store_price (f := fun y => f y - g y) e x

namespace Stock

variable [RotorTheory] [TransferTheory] [FilterTheory] [Silk.Weave] {s t : Stock}

theorem compare (hr : s.rr = t.rr) (ht : s.ticks = t.ticks) {q : ℝ}
    (h : s.Good) (h' : t.Good) (e : ∀ x ∈ strip s.rr, Price q (s.g x - t.g x)) :
    Price (q-6*s.rr) (s.charge - t.charge) ∧
      (∀ x, Price (q-6*s.rr) (s.ink x - t.ink x)) ∧
      ∀ x, Price (q-6*s.rr) (s.pot x - t.pot x) := by

  obtain ⟨r', hpos', b', g'⟩ := t
  dsimp only at hr ht
  subst r' b'
  let t : Stock := ⟨s.rr, hpos', s.ticks, g'⟩
  change t.Good at h'
  have near {x} (a : x ∈ strip s.rr) : ∀ y ∈ disc s.rr x, Price q (s.g y - t.g y) :=
    fun _ b => e _ (disc_strip s.pos a b)
  have cubic (x) (a : z x = 0) : Price (q-3*s.rr) ((s.tau - t.tau) x) :=
    cubic_close (h.canvas (wall a)) (h'.canvas (wall a)) (near (wall a))
  have ready := h.basis.sub h'.basis
  have cost : q-6*s.rr ≤ q-3*s.rr-s.rr := by linarith only [s.pos]
  refine ⟨?_, cut_compare (neck s.pos) ?_, cut_compare (neck s.pos) ?_⟩
  · have v := h.proj.charge_price ready trivial (fun x a => cubic x a.1)
    rw [map_sub] at v
    exact v.mono cost
  · intro x a
    have b := band s.pos a
    exact (rotor_spec.price_sub (h.canvas b) (h'.canvas b) (near b)).2
  · intro x _
    have v := h.proj.price ready x trivial (fun y a => cubic y a.1)
    rw [map_sub] at v
    exact v.mono cost

end Stock

omit [ArcTheory] in
theorem price_slope {d : Drum K} (hd : d.Framed) (a : x ∈ Around) {τ : Sq 4 K} {p : ℝ}
    (h : Price p τ) : Price p (d.slope x τ) := by
  have hR : Price 0 (3/2 : K) := by
    simpa only [map_div₀, map_ofNat] using Price.real (3/2)
  have f : Price 0 (Drum.form : Sq 5 K) := by
    intro i j
    rw [Drum.form, Matrix.diagonal_apply]
    split
    · split
      · exact Price.one.neg
      · exact .one
    · exact .zero
  have hu : Price 0 (Drum.X x) := hd.velvet.X.price a
  have cut (v : KV 5) (hv : Price p v) : Price p ((3/2:K) • Drum.wedge (Drum.X x) v) := by
    have hx : Price p (Matrix.vecMulVec (Drum.X x) v) :=
      fun i j => ((hu i).mul (hv j)).mono (by rw [zero_add])
    have hy : Price p (Matrix.vecMulVec v (Drum.X x)) :=
      fun i j => ((hv i).mul (hu j)).mono (by rw [add_zero])
    exact (hR.smul ((hx.sub hy).mul f)).mono (by rw [add_zero, zero_add])
  intro i
  exact cut _ (.sum (fun j _ =>
    ((((hd.velvet.blank_inv.price a).mul h) j i).smul (hd.velvet.coframe.price a j)).mono
      (by rw [add_zero, zero_add])))

namespace Stock.Paid

variable [RotorTheory] {s : Stock} {p : ℝ} (h : s.Paid p)
include h

theorem rotor (a : x ∈ strip s.rr) : s.duo.Paid s.d s.g s.rr x p :=
  (h.canvas a).paid fun _ e => h.ein (disc_strip s.pos a e)

theorem wave (a : x ∈ strip s.rr) :
    Price (p-5*s.rr) (s.d.wave s.duo.ink s.duo.A x) :=
  (h.rotor a).wave (h.fg a)

theorem nearly : Silk.Nearly s.d (p-4*s.rr) Set.univ s.tau where
  symm _ e := (h.canvas (wall e.1)).made.cubic_symm
  tangent _ e := (h.canvas (wall e.1)).tangent mem_disc_self e.1
  trace _ e := (h.rotor (wall e.1)).trace e.1
  div _ e := (h.rotor (wall e.1)).div e.1

theorem slope [Cabinet.Theory] [Silk.Weave] [Silk.Ward] [ElemTheory] [AxK.Theory]
    [TransferTheory] [FilterTheory] (a : z x = 0) :
    Price (p-15*s.rr) (difZ s.duo.A x (-dr x) - s.d.initial s.charge s.pot x) := by
  have stress := h.toGood.proj.loop h.toGood.basis h.nearly s.pos.le h.duration h.beat h.length
    (fun i hi _ e => (h.toGood.shifts (wall e) i hi).1) (fun _ => h.parity) _ a
  have ht := h.toGood.proj.hol h.toGood.basis x trivial
  have ar := Silk.around_of_wall a
  obtain ⟨_, S, _⟩ := Silk.Ward.stress h.frame
  rw [(h.canvas (wall a)).made.slope a, Drum.initial,
    S.congr ar ((h.toGood.pot_stored.hol x).at_disc mem_disc_self)
      (ht.at_disc mem_disc_self)
      (.of_forall (fun _ e => pot_eq s (wall (e.trans a)))),
    ← Drum.slopeLinear_apply, ← Drum.slopeLinear_apply, ← map_sub,
    Drum.slopeLinear_apply]
  exact price_slope h.frame ar (stress.sub_symm.mono (by linarith only))

end Stock.Paid

end Bed
end

end

/-!
## Launch in body coordinates

Strip and disc geometry, norms and domains used for storage.
-/

section
namespace Store

open ZoomCalc AxK Wave Wave.Pr Screen Drums
open scoped Matrix

variable [Request] [Design] [Block]

abbrev R : ℝ := s 896
abbrev cost : ℝ := s 885

theorem base : 0 < cost := by unfold cost; price []

theorem big : cost + cost < R := by unfold cost R; price []

theorem gap : cost < R := (lt_add_of_pos_right _ base).trans big

theorem pos : 0 < R := base.trans gap

variable [Aria]

abbrev ticks := Aria.booth.toTicks

abbrev story := Bed.strip R

def Floor : Set (KV 4) :=
  {y | ∃ x ∈ ticks.Dom (-0.75), y ∈ disc R x}

def Heart : Set (KV 4) :=
  {y | ∃ x ∈ ticks.Dom (-0.5), y ∈ disc R x}

variable {x y : KV 4}

theorem Floor.disc_subset (a : x ∈ Floor) : disc R x ⊆ Floor :=
  let ⟨_, h, b⟩ := a; fun _ c => ⟨_, h, ZoomCalc.disc_subset b c⟩

theorem Heart.disc_subset (a : x ∈ Heart) : disc R x ⊆ Heart :=
  let ⟨_, h, b⟩ := a; fun _ c => ⟨_, h, ZoomCalc.disc_subset b c⟩

variable [Aurora] [Aria.Sound]

theorem good : ticks.Good := Aria.Sound.ticks

theorem low_m : Low cost ticks.m := by
  simpa only [inv_inv, neg_neg] using Aria.Sound.frugal.m.inv (inv_pos.mpr good.m_pos).ne'

theorem low_gap : Low cost ticks.gap := by
  simpa only [inv_inv, neg_neg] using Aria.Sound.frugal.gap.inv (inv_pos.mpr good.gap_pos).ne'

theorem low_halo : Low cost ticks.halo := by
  simpa only [inv_inv, neg_neg] using Aria.Sound.frugal.halo.inv (inv_pos.mpr good.halo_pos).ne'

theorem period_pos : 0 < ticks.period := by
  rw [good.period_eq]
  exact mul_pos ((by norm_num : (0:K)<0.999).trans_le good.lam_mem.1)
    (mul_pos (zero_lt_two.trans_le good.beats_ge)
      ((by norm_num : (0:K)<3).trans Bed.pi_bounds.1))

theorem period_price : Price (-R) ticks.period :=
  (Aria.Sound.frugal.data 2).mono (neg_le_neg gap.le)

theorem spin_price : Price 0 ticks.spin := by
  have a := Aria.Sound.tiny.spin
  refine (Price.one (A:=K)).of_abs_le ?_
  exact a.trans ((pow_le_one₀ good.slack_pos.le
    (good.slack_le.trans (by norm_num))).trans (le_abs_self _))

theorem framed : ticks.drum.Framed := by
  have e := good.rate_mem
  have l : 1/2 ≤ ticks.rate := (show (1:K)/2 ≤ 0.999 by norm_num).trans e.1
  have h : 0 < ticks.rate := (one_half_pos).trans_le l
  have a := Price.ofNat (A:=K) 2
  refine ⟨h.ne', a.of_abs_le ((abs_of_pos h).le.trans
    ((e.2.trans (by norm_num : (1.001:K) ≤ 2)).trans (le_abs_self _))),
    a.of_abs_le ?_, spin_price⟩
  exact (abs_of_pos (inv_pos.mpr h)).le.trans (((inv_le_comm₀ h zero_lt_two).mpr
    ((one_div 2).symm.le.trans l)).trans (le_abs_self _))

def lo (e : K) : K := ticks.m * (3 + (8 + e / 2) * ticks.gap)
def hi (e : K) : K := K.pi / 2 + (2 - e) * ticks.halo

variable {e e' : K}

theorem m_lo (h : -1 ≤ e) : ticks.m ≤ lo e := by
  have a : 0 ≤ 8 + e / 2 := by linarith only [h]
  exact le_mul_of_one_le_right good.m_pos.le ((by norm_num : (1:K) ≤ 3).trans
    (le_add_of_nonneg_right (mul_nonneg a good.gap_pos.le)))

theorem lo_small (h : e ≤ 0) : lo e ≤ 1 := by
  have a : (8 + e/2) * ticks.gap ≤ 8 * 0.001 :=
    mul_le_mul (add_le_of_nonpos_right (by linarith only [h]))
      good.gap_le good.gap_pos.le (by norm_num)
  have b : 3 + (8 + e/2) * ticks.gap ≤ 4 := by linarith only [a]
  exact (mul_le_mul_of_nonneg_left b good.m_pos.le).trans
    ((mul_le_mul_of_nonneg_right good.m_le (by norm_num : (0:K) ≤ 4)).trans (by norm_num))

theorem gap_lo (h : e' = e + 1/4) : lo e + 4 * mon R ≤ lo e' := by
  have l : Low (cost + cost) (ticks.m * ticks.gap / 32) := by
    simpa only [sub_zero] using (low_m.mul low_gap).div (Price.ofNat 32) (by norm_num)
  have a := l.mon_lt_abs big
  rw [abs_of_pos (div_pos (mul_pos good.m_pos good.gap_pos) (by norm_num))] at a
  rw [h, lo, lo]
  linarith only [a]

theorem gap_hi (h : e' = e + 1/4) : hi e' + 4 * mon R ≤ hi e := by
  have l : Low cost (ticks.halo / 16) := by
    simpa only [sub_zero] using low_halo.div (Price.ofNat 16) (by norm_num)
  have a := l.mon_lt_abs gap
  rw [abs_of_pos (div_pos good.halo_pos (by norm_num))] at a
  rw [h, hi, hi]
  linarith only [a]

def curtain : Curtain where
  a := lo (-0.75)
  b := hi (-0.75)
  d := mon R
  apos := good.m_pos.trans_le (m_lo (by norm_num))
  bmax := by unfold hi; linarith only [good.halo_le, Bed.pi_bounds.2]
  width := mon_pos _
  fee := R
  fee_pos := pos.le
  low_a := (low_m.mono gap.le).of_abs_le
    ((abs_of_pos good.m_pos).le.trans ((m_lo (by norm_num)).trans (le_abs_self _)))
  low_d := (ExactPrice.mon _).low

theorem band : curtain.band ⊆ Floor :=
  fun _ a => ⟨_, ⟨a.1.le, a.2.le⟩, mem_disc_self⟩

theorem buffered [AxK.Theory] (h : e' = e + 1/4) (a : x ∈ ticks.Dom e')
    (b : y ∈ disc R x) :
    lo e + 2 * mon R ≤ srad y ∧ srad y ≤ hi e - 2 * mon R := by
  change lo e' ≤ srad x ∧ srad x ≤ hi e' at a
  have c := abs_lt.mp (Curtain.high_srad b).abs_lt_mon
  exact ⟨by linarith only [mon_pos R, c.1, a.1, gap_lo h],
    by linarith only [mon_pos R, c.2, a.2, gap_hi h]⟩

theorem realm [AxK.Theory] : Floor ⊆ Aria.realm := by
  rintro y ⟨x, a, b⟩
  have ⟨l, u⟩ := buffered (e := -1) (by norm_num) a b
  have p := mul_pos zero_lt_two (mon_pos R)
  exact ⟨(le_add_of_nonneg_right p.le).trans l, u.trans (sub_le_self _ p.le)⟩

theorem center [AxK.Theory] : Heart ⊆ curtain.center :=
  fun _ ⟨_, a, b⟩ => buffered (by norm_num) a b

theorem heart [AxK.Theory] : Heart ⊆ Floor := center.trans (curtain.sub.trans band)

theorem dom (h : -0.5 ≤ e) : ticks.Dom e ⊆ Heart := by
  have l : lo (-0.5) ≤ lo e :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (div_le_div_of_nonneg_right h zero_lt_two.le)) good.gap_pos.le)) good.m_pos.le
  have u : hi e ≤ hi (-0.5) := add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (sub_le_sub_left h _) good.halo_pos.le)
  exact fun _ a => ⟨_, ⟨l.trans a.1, a.2.trans u⟩, mem_disc_self⟩

theorem lane (h : -0.5 ≤ e) : ticks.Lane e ⊆ Heart := by
  intro x a
  have l : lo (-0.5) ≤ srad x := le_trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by linarith only [h]) good.gap_pos.le)) good.m_pos.le) a.1
  exact ⟨_, ⟨l, a.2.trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) good.halo_pos.le))⟩, mem_disc_self⟩

theorem story_heart : story ⊆ Heart := by
  intro x a
  have c := abs_lt.mp (High.abs_lt a (low_halo.mono gap.le))
  rw [abs_of_pos good.halo_pos, z] at c
  have l : lo (-0.5) ≤ srad x := (lo_small (by norm_num)).trans
    (by linarith only [Bed.pi_bounds.1, good.halo_le, c.2])
  exact ⟨_, ⟨l, by linarith only [good.halo_pos, c.1]⟩, mem_disc_self⟩

theorem low_radius [AxK.Theory] (a : x ∈ Floor) : Low cost (srad x) :=
  low_m.of_abs_le ((abs_of_pos good.m_pos).le.trans
    (((m_lo le_rfl).trans (realm a).1).trans (le_abs_self _)))

theorem omegaHol [AxK.Theory] [ElemTheory] (a : x ∈ Floor) : Hol omega (disc R x) :=
  (hol_cos (srad x)).comp (hol_srad ((low_radius a).mono gap.le))
    (fun _ e => (Curtain.high_srad e).mono pos.le)

omit [Aurora] [Aria.Sound] in
theorem Floor.rigid (a : x ∈ Floor) (T : Rigid) : T.φ x ∈ Floor := by
  rcases a with ⟨y, h, b⟩
  have ht : T.φ y ∈ ticks.Dom (-0.75) := by simpa [Ticks.Dom] using h
  exact ⟨_, ht, T.mapsTo_φ R y b⟩

omit [Aurora] [Aria.Sound] in
theorem floor_shift (a : x ∈ Floor) (t : K) : shiftT t x ∈ Floor :=
  Rigid.φ_delay t x ▸ Floor.rigid a _

end Store
end

/-!
## Core continuation

Extending the identities and bounds for prepaid fields via discs at the wall.
-/

section
namespace Store

open ZoomCalc AxK Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block]

abbrev tide : ℝ := s 840
theorem tide_pos : 0 < tide := by unfold tide; price []

variable [Beacon]

/-- Core reach of the launch domain, with an outer halo. -/
def shore : Set (KV 4) :=
  {x | edge 6 ≤ krad (ksp x) ∧ (krad (ksp x) ≤ 1 ∨ High tide (krad (ksp x) - 1))}

variable {x : KV 4}

theorem shell_shore : shell6 ⊆ shore := fun _ a => ⟨a.1, .inl a.2⟩

theorem shell7_shore : Lab.shell (edge 7) (1 + mon (s 866)) ⊆ shore := by
  intro x a
  have h : edge 6 ≤ edge 7 := by
    unfold edge
    gcongr
    · exact (mon_pos _).le
    · exact (mon_pos _).le
    · norm_num
  refine ⟨h.trans a.1, ?_⟩
  by_cases e : krad (ksp x) ≤ 1
  · exact .inl e
  · right
    exact ((Price.mon (s 866)).of_abs_le ((abs_of_nonneg (sub_nonneg.mpr
      (not_le.mp e).le)).le.trans ((sub_le_iff_le_add'.mpr a.2).trans
        (le_abs_self _)))).high (by unfold tide; price [])

theorem lane_core (hx : x ∈ shore) : chi x ∈ Pulse.lane Beacon.pilot.width := by
  constructor
  · left
    apply Pulse.angle_strictMono.monotone
    change mon (s 800) * (3 + 5 * mon _) ≤ 2 * krad _
    apply le_trans _ ((div_le_iff₀' zero_lt_two).mp hx.1)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by norm_num) (mon_pos _).le)) (mon_pos _).le
  · rcases hx.2 with a|a
    · left
      rw [← Pulse.angle_two]
      exact Pulse.angle_strictMono.monotone (by linarith only [a])
    · right
      apply (Pulse.angle_ball (by price []) Pulse.sector_wall).mpr
      rw [Pulse.rho_wall]
      change High _ (2 * _ - 2)
      have e := a.add a
      rw [← two_mul, mul_sub, mul_one] at e
      exact e.mono (by unfold tide; price [])

variable [Loom] [Dress] [Lens] [Shade] [Spoke]

theorem edgeTiny : High 0 (edge 6) := by
  have w := (Price.mon _).mono ((show (0:ℝ) ≤ c 130 by positivity).trans Spoke.worthy.width_lo)
  have p : Price 0 (3 + 6 * mon Beacon.pilot.width) :=
    (Price.ofNat 3).add (by simpa only [add_zero] using (Price.ofNat 6).mul w)
  have d : Price 0 (2:K)⁻¹ := by
    simpa only [map_inv₀, map_ofNat] using Price.real ((2:ℝ)⁻¹)
  rw [edge, div_eq_mul_inv]
  exact (((Price.mon (s 800)).mul p).mul d).high (by price [])

/-- Arc joining a shore point to shell6, with the positive half in
shell6. This is useful for propagating even prices through the
small outer halo. -/
theorem spume (a : x ∈ shore) :
    ∃ y ∈ shell6, ∃ f : K → KV 4, Arc f ∧ Set.MapsTo f delta (disc tide y) ∧
      (∀ t ∈ delta, 0 < t → f t ∈ shell6) ∧ x ∈ f '' delta := by
  rcases a.2 with b | b
  · have c : x ∈ shell6 := ⟨a.1, b⟩
    exact ⟨x, c, fun _ => x, .const _, fun _ _ => mem_disc_self, fun _ _ _ => c,
      0, High.zero, rfl⟩
  let n := KSph.toSph (ksp x)
  have hn : krad n.val = 1 := KSph.krad_val _
  have e : Price 0 n.val := price_krad_iff.mp (by rw [hn]; exact .one)
  have small {u : K} (h : High 0 u) : u ≤ 1 :=
    (le_abs_self _).trans (by simpa only [mon_zero] using h.abs_lt_mon.le)
  have g {t : K} (ht : t ∈ delta) : High tide (t * mon tide) := by
    simpa only [zero_add] using High.mul_price ht (Price.mon tide)
  refine ⟨ktx (x 0) n.val, ?_, fun t => ktx (x 0) ((1 - t * mon tide) • n.val),
    (Arc.const _).ktx (((Arc.const _).sub (Arc.id.mul (.const _))).smul (.const _)), ?_, ?_, ?_⟩
  · change krad (ksp _) ∈ Set.Icc _ _
    rw [ksp_ktx, hn]
    exact ⟨small edgeTiny, le_rfl⟩
  · intro t ht
    change High tide (ktx (x 0) _ - _)
    rw [← ktx_sub, sub_self, sub_smul, one_smul, sub_sub_cancel_left]
    exact High.zero.ktx (by simpa only [add_zero] using ((g ht).smul_price e).neg)
  · intro t ht h
    change krad (ksp _) ∈ Set.Icc _ _
    have d := (g ht).mono tide_pos.le
    rw [ksp_ktx, krad_smul, hn, mul_one, abs_of_nonneg (sub_nonneg.mpr (small d))]
    exact ⟨le_sub_iff_add_le.mpr (small (edgeTiny.add d)),
      sub_le_self _ (mul_nonneg h.le (mon_pos _).le)⟩
  · refine ⟨(1 - krad (ksp x)) / mon tide, ?_, ?_⟩
    · change High 0 _
      simpa only [sub_self] using b.sub_symm.div (ExactPrice.mon tide).low
    · dsimp only
      rw [div_mul_cancel₀ _ (mon_pos _).ne', sub_sub_cancel]
      rw [show krad (ksp x) • n.val = _ from KSph.krad_smul_toSph (ksp x)]
      simp

theorem shore_thick : shore ⊆ kThick tide shell6 := by
  intro x a
  obtain ⟨y, b, _, _, d, _, _, t, rfl⟩ := spume a
  exact ⟨y, b, d t⟩

variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {f g : KV 4 → A}

theorem price_shore (h : ∀ y ∈ shell6, Hol f (disc tide y)) {p : ℝ}
    (e : ∀ y ∈ shell6, Price p (f y)) (a : x ∈ shore) : Price p (f x) := by
  obtain ⟨y, b, _, c, d, m, _, t, rfl⟩ := spume a
  exact ((h y b).arc c d).price_of_pos (fun _ v w => e _ (m _ v w)) t

theorem eq_shore (h : ∀ y ∈ shell6, Hol f (disc tide y)) (k : ∀ y ∈ shell6, Hol g (disc tide y))
    (e : ∀ y ∈ shell6, f y = g y) (a : x ∈ shore) : f x = g x := by
  obtain ⟨y, b, _, c, d, m, _, t, rfl⟩ := spume a
  exact ((h y b).arc c d).eq_of_pos ((k y b).arc c d) (fun _ v w => e _ (m _ v w)) t

variable {u : KV 4 → KMat 4 4}

theorem sym_shore (h : Sure u) (a : x ∈ shore) : (u x).IsSymm :=
  eq_shore (fun y b => (h.regular.hol y b).transposeZ) h.regular.hol h.symm a

omit [Beacon] [Lens] [Shade] [Spoke] [ArcTheory] in
theorem shift_eq {B : Type} {g : KV 4 → B} {U}
    (h : RepeatsOn g U) (a : x ∈ U) (i) (hi : IntK i) :
    g (shiftT (i*loop) x) = g x := by
  rw [shiftT, mul_comm i, h _ _ (by simpa using a) i hi]
  simp

theorem shift_shore (h : Sure u) (a : x ∈ shore) (i) (hi : IntK i) :
    u (shiftT (i*loop) x) = u x := by
  refine eq_shore (f := fun y => u (shiftT (i*loop) y)) ?_ h.regular.hol
    (fun _ b => shift_eq h.repeats b i hi) a
  intro y b
  have t : (Rigid.delay (i*loop)).φ y ∈ shell6 := by
    rw [Rigid.φ_delay, shiftT]
    change krad (ksp (ktx _ _)) ∈ Set.Icc _ _
    rwa [ksp_ktx]
  simp only [← Rigid.φ_delay]
  exact (h.regular.hol _ t).comp (Rigid.hol_φ _) (Rigid.mapsTo_φ ..)

omit [Beacon] [Loom] [Dress] [Lens] [Shade] [Spoke] [ArcTheory] in
theorem parity_matrix : parityM = Lab.mirDisk := by
  ext i j
  simp only [parityM, keta, Lab.mirDisk, Matrix.neg_apply, Matrix.diagonal_apply]
  split
  · cases i using Fin.cases <;> simp
  · exact neg_zero

theorem parity_shore (h : Sure u) (a : x ∈ shore) :
    u (parity x) = parityM * u x * parityM := by
  refine eq_shore (f := fun y => u (parity y)) ?_
    (fun y b => ((Hol.const _).mul (h.regular.hol y b)).mul (.const _)) ?_ a
  · intro y b
    have t : Rigid.parity.φ y ∈ shell6 := by
      rw [Rigid.φ_parity, parity]
      change krad (ksp (ktx _ _)) ∈ Set.Icc _ _
      rwa [ksp_ktx, krad_neg]
    simp only [← Rigid.φ_parity]
    exact (h.regular.hol _ t).comp (Rigid.hol_φ _) (Rigid.mapsTo_φ ..)
  · intro y b
    rw [parity, h.invt _ _ (by simpa using b), parity_matrix]
    simp

end Store
end

/-!
## The core and body charts

Body-coordinate change on the launch floor.
-/

section
namespace Store

open ZoomCalc AxK Wave Wave.Pr Screen Drums
open scoped Matrix

variable [Request] [Design] [Block]

open Metro Filter

theorem kZ_rigid (T : Rigid) (x) : kZ (T.φ x) = kZ x := by
  change 2 / (1 + ksp (T.φ x) ⬝ᵥ ksp (T.φ x)) - 1 = _
  rw [T.ksp_φ, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, T.transpose_mul, Matrix.one_mulVec]
  rfl

theorem width : s 880 ≤ R := by unfold R; price []

theorem tide_le : tide ≤ R := by unfold R tide; price []

variable [Aria] {x : KV 4}

theorem often (h : x ∈ Floor) : ∀ᶠ y in nhdsZ x, y ∈ Floor :=
  mem_nhdsZ.mpr ⟨_, Floor.disc_subset h⟩

abbrev pull := Aria.chart.pull
abbrev ratio := Aria.chart.ratio
abbrev factor := Aria.chart.factor
abbrev J := Cal.Jac pull
abbrev Jback (y) := Cal.Jac Aria.chart.push (pull y)

section
variable [AxK.Theory] [Aurora] [Aria.Sound] [Loom] [Dress] [Beacon] [Lens] [Aria.OK]

theorem pull_shore (h : x ∈ Floor) : pull x ∈ shore :=
  shell7_shore (Aria.OK.maps (realm h))

theorem pull_shell (h : x ∈ Floor) (a : srad x ≤ K.pi/2) : pull x ∈ shell6 :=
  ⟨(pull_shore h).1, (Aria.OK.through x (realm h) a).2⟩

theorem pull_reg : RegularZ R pull Floor := (Aria.OK.pull_reg.weaken width).mono realm

theorem ratio_reg : RegularZ R ratio Floor := (Aria.OK.ratio_reg.weaken width).mono realm

theorem pull_hol (h : x ∈ Floor) : Hol pull (disc R x) := pull_reg.hol x h

theorem ratio_hol (h : x ∈ Floor) : Hol ratio (disc R x) := ratio_reg.hol x h

theorem factor_hol (h : x ∈ Floor) : Hol factor (disc R x) := (ratio_hol h).pow 2

theorem jprice (h : x ∈ Floor) : Price 0 (J x) := Aria.OK.pull_jac x (realm h)

theorem factor_lift : LiftsOn factor Floor := ratio_reg.liftsOn.pow 2

theorem jlift [TransferTheory] [FilterTheory] : LiftsOn J Floor :=
  jac_lift pull_reg.liftsOn fun _ h => ⟨Floor.disc_subset h, pull_hol h⟩

theorem fee_factor (h : x ∈ Floor) : ExactPrice 0 (factor x) := by
  have t := Aria.OK.unit x (realm h)
  have l : 1 ≤ 2 * ratio x := by unfold ratio; linarith only [t.1]
  have u : |ratio x| ≤ 2 := abs_le.mpr ⟨(by norm_num : (-2:K) ≤ 0.99).trans t.1,
    t.2.trans (by norm_num)⟩
  have p : Price 0 (2:K) := .ofNat _
  have d : Low 0 (ratio x) := by
    intro e
    have g := e.mul_price p
    rw [add_zero, mul_comm] at g
    exact (not_lt.mpr (l.trans (le_abs_self _))) (by simpa only [mon_zero] using g.abs_lt_mon)
  change ExactPrice 0 (ratio x ^ 2)
  simpa using (show ExactPrice 0 (ratio x) from
    ⟨p.of_abs_le (u.trans (le_abs_self _)), d⟩).pow 2

variable [ArcTheory]

theorem jhol (h : x ∈ Floor) : Hol J (disc R x) := jac_hol (pull_hol h)

theorem pull_disc (h : x ∈ Floor) : Set.MapsTo pull (disc R x) (disc tide (pull x)) :=
  (jac_maps (pull_hol h) (fun _ a => jprice (Floor.disc_subset h a))).mono_right
    (disc_anti tide_le)

theorem jinv (h : x ∈ Floor) : Jback x * J x = 1 :=
  (Metro.jac_comp (x:=x) (f:=Aria.chart.push) (g:=pull) ⟨s 880, Aria.OK.push_reg.hol _ ⟨x, realm h, rfl⟩⟩
    ⟨_, pull_hol h⟩).symm.trans ((Metro.jac_congr (g:=fun y => y) (mem_nhdsZ.mpr
      ⟨_, fun _ => Aria.OK.inverse x (realm h) _⟩)).trans Metro.jac_id)

theorem jlow (h : x ∈ Floor) : Low 0 (J x).det :=
  Capsule.Case.low_det (jinv h) (Aria.OK.push_jac x (realm h))

theorem tram [ElemTheory] (h : x ∈ Floor) : Tram pull ratio kZ omega x :=
  ⟨Cal.niceV_zoom.mpr ⟨_, pull_hol h⟩, (jlow h).ne_zero,
   Cal.nice_zoom.mpr ⟨_, ratio_hol h⟩,
   (((by norm_num : (0:K)<0.99).trans_le (Aria.OK.unit x (realm h)).1)).ne',
   Cal.nice_zoom.mpr (Capsule.Case.hol_kZ _), (often h).mono (fun _ a => Aria.OK.conformal _ (realm a)),
   Capsule.Case.omega_freq (low_radius h)⟩

end

def warp (x : KV 4) : Sq 4 K →ₗ[K] Sq 4 K where
  toFun m := factor x • ((J x)ᵀ * m * J x)
  map_add' _ _ := by rw [mul_add, add_mul, smul_add]
  map_smul' a _ := by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]; rfl

abbrev weft := Aria.chart.weft

theorem warp_def (m) : warp x m = factor x • ((J x)ᵀ * m * J x) := rfl

theorem weft_eq (g) : weft g x = warp x (g (pull x)) := rfl

variable {m : Sq 4 K}

theorem sym_warp (h : m.IsSymm) : (warp x m).IsSymm := by
  rw [warp_def]
  unfold Matrix.IsSymm
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, h.eq,
    Matrix.transpose_transpose, mul_assoc]

/-- Rigid motion in body and disk coordinates, commuting with pull. -/
def Pair (S T : Rigid) : Prop :=
  ∀ x ∈ Floor, pull (S.φ x) = T.φ (pull x)

variable {S T : Rigid}

theorem Pair.factor_eq (a : Pair S T) (h : x ∈ Floor) : factor (S.φ x) = factor x := by
  unfold factor Weave.factor Weave.ratio
  have b : Aria.chart.pull (S.φ x) = T.φ (Aria.chart.pull x) := a x h
  simp only [Rigid.srad_φ, b, kZ_rigid]

variable [AxK.Theory] [Aurora] [Aria.Sound] [Loom] [Dress] [Beacon] [Lens] [Aria.OK]

theorem pair_delay {i} (a : IntK i) :
    Pair (Rigid.delay (i*ticks.period)) (Rigid.delay (i*loop)) := by
  intro y h
  rw [Rigid.φ_delay, Rigid.φ_delay]
  exact Aria.OK.deck y (realm h) i a

theorem pair_parity : Pair Rigid.parity Rigid.parity := by
  intro y h
  rw [Rigid.φ_parity, Rigid.φ_parity]
  exact Aria.OK.antipode y (realm h)

theorem price_warp (h : x ∈ Floor) {p} (a : Price p m) : Price p (warp x m) := by
  rw [warp_def]
  simpa only [zero_add, add_zero] using (fee_factor h).price.smul
    (((jprice h).transposeZ.mul a).mul (jprice h))

variable [ArcTheory]

theorem low_warp (h : x ∈ Floor) (a : Low 0 m.det) : Low 0 (warp x m).det := by
  rw [warp_def, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  simpa only [mul_zero, add_zero] using
    ((fee_factor h).pow (Fintype.card (Fin 4))).low.mul (((jlow h).mul a).mul (jlow h))

theorem Pair.jac_eq (a : Pair S T) (h : x ∈ Floor) :
    J (S.φ x) * S.mat4 = T.mat4 * J x :=
  jac_square S T ⟨_, pull_hol (Floor.rigid h _)⟩ ⟨_, pull_hol h⟩
    ((often h).mono (fun _ e => a _ e))

theorem Pair.warp_eq (a : Pair S T) (h : x ∈ Floor) :
    S.cloth (warp (S.φ x) m) = warp x (T.cloth m) := by
  rw [Rigid.cloth_apply, warp_def, warp_def, a.factor_eq h, Matrix.mul_smul, Matrix.smul_mul,
    Rigid.cloth_apply]
  congr 1
  simp only [mul_assoc]
  rw [← mul_assoc,
    ← Matrix.transpose_mul, a.jac_eq h]
  simp only [Matrix.transpose_mul, mul_assoc]

theorem warp_delay (h : x ∈ Floor) {i} (a : IntK i) :
    warp (shiftT (i*ticks.period) x) = warp x := by
  refine LinearMap.ext fun m => ?_
  simpa [Rigid.cloth_apply, Rigid.φ_delay] using (pair_delay a).warp_eq (m := m) h

end Store
end

/-!
## Regular fields on the launch floor

Price, width (including slow widths for optics) and extension to storage.
-/

section
namespace Store

open ZoomCalc AxK Wave Wave.Pr Screen Drums
open scoped Matrix

variable [Request] [Design] [Block]

variable [Aria] {x : KV 4}

/-- Ring needed for launch optical preparation. -/
def circle : Set (KV 4) :=
  {x ∈ ticks.Lane (-0.5) | srad x ≤ 3.8 * ticks.m}

/-- Slow holomorphy there. -/
def Soft {A} [Arcs A] (f : KV 4 → A) : Prop :=
  ∀ x ∈ circle, Hol (fun a => f (Voice.path x a)) Aria.motion

section
variable [AxK.Theory] [Aurora] [Aria.Sound]

theorem circle_pocket : circle ⊆ Aria.pocket := by
  intro x h
  refine ⟨realm (heart (lane le_rfl h.1)), ?_⟩
  rw [Weave.r, ← Aria.Sound.m_eq]
  exact ((div_le_iff₀ good.m_pos).mpr h.2).trans (by norm_num)

theorem path_bound (h : x ∈ circle) {a} (b : a ∈ Aria.motion) :
    |srad (Voice.path x a) - srad x| ≤ ticks.m * ticks.gap := by
  let y := ktx (x 0) (ksp x + srad x • a.2.2)
  have d : Price (s 800) (srad x) := by
    have m : Price (s 800) ticks.m := by
      change Price _ Aria.booth.m
      rw [Aria.Sound.m_eq]; exact .mon _
    have p := (Price.ofNat 4).mul m
    rw [zero_add] at p
    exact p.of_abs_le ((abs_of_nonneg (srad_nonneg x)).le.trans
      ((h.2.trans (mul_le_mul_of_nonneg_right (by norm_num) good.m_pos.le)).trans
        (le_abs_self _)))
  have e : High ((s 800 : ℝ) + Aurora.width) (y-x) := by
    have g := High.zero.ktx (d.smul_high b.2.2)
    rwa [show y-x = ktx 0 (srad x • a.2.2) from
      sub_eq_iff_eq_add.mpr (by simpa [y, add_comm] using
                                        ktx_add (x 0) 0 (ksp x) (srad x • a.2.2))]
  rw [Voice.path, srad_rot, show srad (ktx (x 0 + a.1) (ksp x + srad x • a.2.2)) = srad y by simp [y, srad]]
  change _ ≤ Aria.booth.m * Aria.booth.gap
  rw [Aria.Sound.m_eq, Aria.Sound.gap_eq, Weave.size, Aurora.gap, ← mon_add]
  exact (Curtain.high_srad e).abs_lt_mon.le

theorem path_heart (h : x ∈ circle) {a} (b : a ∈ Aria.motion) :
    Voice.path x a ∈ Heart := by
  have e := abs_le.mp (path_bound h b)
  refine dom le_rfl ⟨by linarith only [e.1, h.1.1, mul_pos good.m_pos good.gap_pos], ?_⟩
  have d := mul_le_mul good.m_le good.gap_le good.gap_pos.le (by norm_num)
  linarith only [e.2, d, h.2, good.m_le, Bed.pi_bounds.1, good.halo_pos]

theorem Soft.congr {A} [Arcs A] {f g : KV 4 → A} (h : Soft f)
    (e : Set.EqOn f g Heart) : Soft g :=
  fun _ a => (h _ a).congr fun _ b => e (path_heart a b)

end

section
variable {A B : Type} [Prices A] [Arcs A] [Reps A B]
variable {f g : KV 4 → A} {p q : ℝ}

structure Piece (p : ℝ) (f : KV 4 → A) : Prop where
  price {x : KV 4} : x ∈ Floor → Price p (f x)
  hol {x : KV 4} : x ∈ Floor → Hol f (disc R x)
  soft : Soft f
  deck {x : KV 4} : x ∈ Floor → ∀ i, IntK i → f (shiftT (i*ticks.period) x) = f x
  lift : LiftsOn f Floor

variable {I I' : Type} [Reps I I']

structure Pack (D : Set I) (p : ℝ) (u : I → KV 4 → A) : Prop where
  each {i} : i ∈ D → Piece p (u i)
  lift : LiftsOn (Function.uncurry u) (D ×ˢ Floor)

theorem Piece.mono (a : Piece p f) (h : q ≤ p) : Piece q f :=
  { a with price := fun e => (a.price e).mono h }

theorem Piece.token (a : Piece p f) (h : x ∈ Floor) : Metro.Token R p f x :=
  ⟨a.hol h, fun _ e => a.price (Floor.disc_subset h e)⟩

variable {u : I → KV 4 → A} {D : Set I}

theorem Pack.slice (a : Pack D p u) (h : x ∈ Floor) : LiftsOn (fun i => u i x) D :=
  a.lift.comp (f := fun i => (i, x)) (LiftsOn.id.pair (.const _)) (fun _ e => ⟨e, h⟩)

variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup B]

theorem Piece.add [RepsGroup A B] (a : Piece p f) (b : Piece p g) :
    Piece p (fun x => f x + g x) :=
  ⟨fun h => (a.price h).add (b.price h), fun h => (a.hol h).add (b.hol h),
    fun _ h => (a.soft _ h).add (b.soft _ h),
    fun h i hi => congrArg₂ _ (a.deck h i hi) (b.deck h i hi),
    a.lift.add b.lift⟩

theorem Piece.sub [RepsGroup A B] (a : Piece p f) (b : Piece p g) :
    Piece p (fun x => f x - g x) :=
  ⟨fun h => (a.price h).sub (b.price h), fun h => (a.hol h).sub (b.hol h),
    fun _ h => (a.soft _ h).sub (b.soft _ h),
    fun h i hi => congrArg₂ _ (a.deck h i hi) (b.deck h i hi),
    a.lift.sub b.lift⟩

variable [AxK.Theory] [Aurora] [Aria.Sound]
variable [Module ℝ B]

theorem Pack.collect [RepsCart A B] [GenericTheory] [IntegrationTheory] {μ : MeasureZ I}
    [μ.Finite] (a : Pack μ.set p u) (fee : Price q μ.mass) :
    Piece (q+p) (fun x => ∫ᶻ i, u i x ∂μ) :=
  ⟨fun h => price_integralZ_finite fee (a.slice h) fun _ e => (a.each e).price h,
    fun h => hol_integralZ (fun _ e => (a.each e).hol h)
      (fun _ b => (a.slice (Floor.disc_subset h b)).integrableZ),
    fun _ h => hol_integralZ (fun _ e => (a.each e).soft _ h)
      (fun _ b => (a.slice (heart (path_heart h b))).integrableZ),
    fun h i hi => integralZ_congr fun _ e => (a.each e).deck h i hi,
    LiftsOn.integralZ_finite (μ:=μ) (f:=fun x i => u i x) (s:=Floor)
      (a.lift.comp (f:=fun y : KV 4 × I => (y.2, y.1))
      (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ e => ⟨e.2, e.1⟩))⟩

variable [RepsSMul K ℝ A B] [ElemTheory] [ArcTheory]

theorem Piece.stored (a : Piece p f) :
    Stored p R ticks.spacePer (curtain.store f) :=
  curtain.stored le_rfl (fun _ h => a.price (band h)) (fun _ h => a.hol (band h))
    (Bed.Stock.tile fun h => a.deck (band h)) (a.lift.mono band)

theorem Pack.stored (a : Pack D p u) :
    StoredOn D p R ticks.spacePer (fun i => curtain.store (u i)) :=
  curtain.storedOn le_rfl (fun _ e _ h => (a.each e).price (band h))
    (fun _ e _ h => (a.each e).hol (band h))
    (fun _ e => Bed.Stock.tile (fun h => (a.each e).deck (band h)))
    (a.lift.mono fun _ t => ⟨t.1, band t.2⟩)

end

variable [AxK.Theory] [Aurora] [Aria.Sound] [Loom] [Dress] [Beacon] [Lens] [Aria.OK]

theorem soft_pull {A} [Arcs A] {u : KV 4 → A} (h : CompactHol u) :
    Soft (fun y => u (pull y)) := by
  intro x e
  obtain ⟨a, b, c, d⟩ := Aria.OK.motion_lift _ (circle_pocket e)
  exact ((h _ (Aria.OK.to_bowl (circle_pocket e))).comp c b).congr
    fun _ v => congrArg u (d _ v).symm

variable [ArcTheory]

theorem pull_piece {A B} [Prices A] [Arcs A] [Reps A B] {u : KV 4 → A} {p : ℝ}
    (l : LiftsOn u shore)
    (a : ∀ y ∈ shore, Price p (u y))
    (b : ∀ y ∈ shore, Hol u (disc tide y))
    (c : CompactHol u)
    (d : ∀ y ∈ shore, ∀ i, IntK i → u (shiftT (i*loop) y) = u y) :
    Piece p (fun y => u (pull y)) := by
  refine ⟨fun h => a _ (pull_shore h),
    fun h => (b _ (pull_shore h)).comp (pull_hol h) (pull_disc h),
    soft_pull c, fun {y} h i hi => ?_,
    l.comp pull_reg.liftsOn (fun _ => pull_shore)⟩
  exact (congrArg u (Aria.OK.deck y (realm h) i hi)).trans (d _ (pull_shore h) i hi)

variable [TransferTheory] [FilterTheory]

omit [ArcTheory] in
theorem lift_warp {X X'} [Reps X X'] {U : Set X} {y : X → KV 4}
    {m : X → Sq 4 K} (a : LiftsOn y U) (b : Set.MapsTo y U Floor)
    (c : LiftsOn m U) : LiftsOn (fun t => warp (y t) (m t)) U :=
  let j := jlift.comp a b
  have jt : LiftsOn (fun t => (J (y t))ᵀ) U := .matrix fun _ _ => j.entry _ _
  (factor_lift.comp a b).smul ((jt.mul c).mul j)

theorem Piece.woven {u : Cloth} {p} (a : Piece p u) :
    Piece p (fun y => warp y (u y)) := by
  refine ⟨fun h => price_warp h (a.price h),
    fun h => (factor_hol h).smul (((jhol h).transposeZ.mul (a.hol h)).mul (jhol h)), ?_,
    fun h i hi => by rw [warp_delay h hi, a.deck h i hi],
    lift_warp .id (fun _ => id) a.lift⟩
  intro x e
  have j := Aria.OK.jac_slow x (circle_pocket e)
  exact ((Aria.OK.ratio_slow x (circle_pocket e)).pow 2).smul
    ((j.transposeZ.mul (a.soft x e)).mul j)

theorem Pack.woven {I I'} [Reps I I'] {u : I → Cloth} {p D} (a : Pack D p u) :
    Pack D p (fun i y => warp y (u i y)) :=
  ⟨fun h => (a.each h).woven, lift_warp LiftsOn.id.snd (fun _ h => h.2) a.lift⟩

end Store
end

/-!
## Nominal and pre-paid stock

The soft stock at station, and input to prepayment in body coordinates.
-/

section
namespace Store

open ZoomCalc AxK Wave Wave.Pr Screen Drums
open scoped Matrix

variable [Request] [Design] [Block]

open Metro Filter

variable [Aria] [AxK.Theory] [Aurora] [Aria.Sound] [Loom] [Dress] [Beacon] [Lens] [Aria.OK]

variable {x : KV 4}

theorem moat_pull (h : x ∈ Floor) : pull x ∈ moat := .inl (lane_core (pull_shore h))

/-- Symmetry and gauge etc on the core shore supply actual germs. -/
theorem near_shore (h : x ∈ Floor) : ∀ᶠ y in nhdsZ (pull x), y ∈ shore := by
  have e : edge 6 < edge 7 := by
    unfold edge
    gcongr
    · exact mon_pos _
    · exact mon_pos _
    · norm_num
  have l : edge 7 ≤ krad (ksp (pull x)) := (Aria.OK.maps (realm h)).1
  have u : krad (ksp (pull x)) ≤ 1 + mon (s 866) := (Aria.OK.maps (realm h)).2
  obtain ⟨p, q⟩ := exists_low (sub_pos.mpr e).ne'
  refine mem_nhdsZ.mpr ⟨max p tide, fun y b => ?_⟩
  have d := Curtain.high_srad b
  have f (z : KV 4) : srad z = krad (ksp z) := by
    rw [srad, ← krad_sq, K.sqrt_sq (krad_nonneg _)]
  rw [f, f] at d
  have a := abs_lt.mp ((d.mono (le_max_left ..)).abs_lt q)
  rw [abs_of_pos (sub_pos.mpr e)] at a
  have m : edge 6 ≤ krad (ksp y) := by linarith only [l, a.1]
  refine ⟨m, ?_⟩
  by_cases c : krad (ksp y) ≤ 1
  · exact .inl c
  right
  apply ((d.mono (le_max_right ..)).add
    ((Price.mon (s 866)).high (by unfold tide; price []))).of_abs_le
  rw [abs_of_pos (sub_pos.mpr (not_le.mp c))]
  exact le_trans (by linarith only [u]) (le_abs_self (krad (ksp y) - krad (ksp (pull x)) + mon (s 866)))

variable [Shade] [Spoke] [ArcTheory] {u : Cloth}

theorem woven_sure [TransferTheory] [FilterTheory] (a : Sure u)
    {p : ℝ} (b : ∀ y ∈ shell6, Price p (u y)) : Piece p (weft u) :=
  (pull_piece (a.regular.lifts.mono shore_thick)
    (fun _ h => price_shore a.regular.hol b h)
    (fun _ h => a.regular.thick.hol _ (shore_thick h)) a.bowl
    (fun _ h => shift_shore a h)).woven

theorem parity_sure (a : Sure u) (h : x ∈ Floor) :
    Rigid.parity.cloth (weft u (Rigid.parity.φ x)) = weft u x := by
  rw [weft_eq, weft_eq, pair_parity.warp_eq h, pair_parity x h, Rigid.cloth_apply,
    Rigid.φ_parity, parity_shore a (pull_shore h),
    Rigid.mat4_parity, transpose_parityM]
  simp only [mul_assoc, parityM_mul_self, mul_one]
  rw [← mul_assoc, parityM_mul_self, one_mul]

theorem sym_sure (a : Sure u) (h : x ∈ Floor) : (weft u x).IsSymm :=
  sym_warp (sym_shore a (pull_shore h))

theorem sym_at_sure (a : Sure u) (h : x ∈ Floor) : WAction.SymAt u (pull x) :=
  ⟨Cal.niceM_zoom.mpr ⟨tide, a.regular.thick.hol _ (shore_thick (pull_shore h))⟩,
    (near_shore h).mono fun _ b => sym_shore a b⟩

variable {ξ : Dial} (v : Vol ξ)

abbrev ground (ξ : Dial) := weft (central ξ)

section
include v

theorem center_metric (h : x ∈ Floor) : EE.Spot.IsMetricAt (central ξ) (pull x) :=
  let a := Spoke.tablet v
  let b := sym_at_sure a.sure h
  ⟨b.nice, b.symm, (a.det 0 (moat_pull h)).ne⟩

theorem low_ground (h : x ∈ Floor) : Low 0 (ground ξ x).det :=
  low_warp h (Capsule.Case.low_det
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (center_metric v h).det_ne))
    ((Spoke.tablet v).inverse 0 (moat_pull h)))

theorem sym_ground (h : x ∈ Floor) : (ground ξ x).IsSymm :=
  sym_sure (Spoke.tablet v).sure h

theorem piece_ground [TransferTheory] [FilterTheory] : Piece 0 (ground ξ) :=
  woven_sure (Spoke.tablet v).sure (fun _ a =>
    (Spoke.tablet v).price 0 (.inl (lane_core (shell_shore a))))

theorem vacuum [Cal.ZoomTheory] [WAction.Theory] [ElemTheory] (h : x ∈ Floor) :
    WAction.B omega (ground ξ) x = 0 := by
  refine ((tram h).B_pull (center_metric v h)).trans ?_
  have a : WAction.B kZ (central ξ) (pull x) = 0 :=
    (Spoke.tablet v).ein 0 (moat_pull h)
  change warp x (WAction.B kZ (central ξ) (pull x)) = 0
  rw [a, map_zero]

end

end Store
end

/-! ## The wall strip -/

section
namespace Store

open ZoomCalc AxK Wave Wave.Pr Screen Drums
open scoped Matrix

variable [Request] [Design] [Block]

open Cabinet
variable {x : KV 4}

/-- The inside side of the story. -/
def leaf : Set (KV 4) := {x ∈ story | srad x ≤ K.pi/2}

theorem rim : story ⊆ Capsule.rim :=
  fun _ h => High.mono h pos.le

theorem big_radius (h : x ∈ story) : 0.2 < srad x := by
  have a : High 0 (K.pi/2 - srad x) := rim h
  have b := abs_lt.mp a.abs_lt_mon
  rw [mon_zero] at b
  linarith only [Bed.pi_bounds.1, b.2]

variable [FrameTheory] [ArcTheory]

theorem story_disc (h : x ∈ story) : disc R x ⊆ story :=
  Bed.disc_strip pos h

variable [Aria] [Aurora] [Aria.Sound]

omit [FrameTheory] [ArcTheory] in
theorem breach (h : x ∈ story) : Breach ticks.drum R x :=
  ⟨framed, pos.le, h⟩

/-- Cross the strip along a fixed spatial ray. -/
theorem crossing (h : x ∈ story) :
    ∃ f : K → KV 4, Arc f ∧ Set.MapsTo f delta (disc R x) ∧
      (∀ t ∈ delta, 0 < t → f t ∈ leaf) ∧ x ∈ f '' delta := by
  let f := fun t => x + (z x - mon R * t) • dr x
  have c := breach h
  have n {t : K} (a : t ∈ delta) : High R (mon R * t) := by
    rw [mul_comm]
    simpa only [zero_add] using High.mul_price a (Price.mon R)
  have g : Set.MapsTo f delta (disc R x) :=
    fun _ a => add_mem_disc
      (by simpa using (c.depth.sub (n a)).smul_price c.dr_price)
  refine ⟨f, (Arc.const _).add (((Arc.const _).sub
    ((Arc.const _).mul .id)).smul (.const _)), g, fun t a p => ⟨story_disc h (g a), ?_⟩,
    z x / mon R, ?_, ?_⟩
  · have e : f t = Silk.retract (K.pi/2 - mon R * t) x := by
      simp only [f, z, Silk.retract, sub_right_comm _ (srad x)]
    have b := abs_lt.mp ((n a).mono pos.le).abs_lt_mon
    rw [mon_zero] at b
    rw [e, Silk.radius_retract c.around (by linarith only [b.2, Bed.pi_bounds.1])]
    exact sub_le_self _ (mul_pos (mon_pos _) p).le
  · change High 0 _
    simpa only [sub_self] using c.depth.div (ExactPrice.mon R).low
  · simp [f, mul_div_cancel₀ _ (mon_pos _).ne']

theorem price_cross {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : KV 4 → A} {p}
    (a : Hol f (disc R x)) (b : ∀ y ∈ disc R x, y ∈ leaf → Price p (f y))
    (h : x ∈ story) : Price p (f x) := by
  obtain ⟨_, c, d, e, t, m, w⟩ := crossing h
  exact w ▸ ((a.arc c d).price_of_pos (fun _ v z => b _ (d v) (e _ v z)) m)

theorem zero_cross {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : KV 4 → A}
    (a : Hol f (disc R x)) (b : ∀ y ∈ disc R x, y ∈ leaf → f y = 0)
    (h : x ∈ story) : f x = 0 := by
  obtain ⟨_, c, d, e, t, m, w⟩ := crossing h
  exact w ▸ ((a.arc c d).eq_of_pos (Arc.const 0) (fun _ v z => b _ (d v) (e _ v z)) m)

variable [AxK.Theory]

omit [FrameTheory] [ArcTheory] in
theorem story_floor : story ⊆ Floor := story_heart.trans heart

omit [FrameTheory] [ArcTheory] [AxK.Theory] [Aurora] [Aria.Sound] in
theorem ratio_story (h : x ∈ story) : ratio x = 1 :=
  ite_eq_right (not_le.mpr (big_radius h))

variable [Loom] [Dress] [Beacon] [Lens] [Aria.OK]

omit [FrameTheory] [ArcTheory] in
theorem kZ_story (h : x ∈ story) : kZ (pull x) = omega x :=
  let e : omega x = ratio x * kZ (pull x) := Aria.OK.conformal x (realm (story_floor h))
  by rwa [ratio_story h, one_mul, eq_comm] at e

omit [FrameTheory] [ArcTheory] in
theorem high_story (h : x ∈ story) : High R (kZ (pull x)) := by
  rw [kZ_story h, omega]
  have d := (show High R (K.pi/2 - srad x) from h).sub_symm.of_abs_le
    (K.abs_cos_sub_cos_le _ _)
  simpa using d

omit [FrameTheory] [ArcTheory] in
theorem kZ_wall (h : z x = 0) : kZ (pull x) = 0 := by
  rw [kZ_story (Bed.wall h), omega, (sub_eq_zero.mp h).symm]
  simp

variable [Capsule] [Capsule.Chart]

omit [FrameTheory] [ArcTheory] [Beacon] [Lens] [Aria.OK] in
theorem disk (h : x ∈ story) : pull x = Capsule.disk true x :=
  Capsule.Chart.pull x (rim h) (realm (story_floor h))

omit [Beacon] [Lens] [Aria.OK] in
theorem j_disk (h : x ∈ story) : J x = Cal.Jac (Capsule.disk true) x :=
  Metro.jac_congr (mem_nhdsZ.mpr ⟨_, fun _ e => disk (story_disc h e)⟩)

omit [Beacon] [Lens] [Aria.OK] in
theorem radial_disk (h : x ∈ story) {m : Sq 4 K}
    (a : m *ᵥ ktx 0 (ksp (pull x)) = 0) : warp x m *ᵥ dr x = 0 := by
  obtain ⟨_, e⟩ := (Capsule.Chart.shape true x (rim h)).radial
  rw [warp_def, j_disk h, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, e, ← disk h, Matrix.mulVec_smul, a]
  simp

omit [Beacon] [Lens] [Aria.OK] in
theorem backdrop_disk (h : x ∈ story) : warp x (backdrop (pull x)) = ticks.drum.blank x := by
  have f : factor x = 1 := (congrArg (· ^ 2) (ratio_story h)).trans (one_pow _)
  rw [warp_def, j_disk h, disk h, f, one_smul]
  change Capsule.wrap true backdrop x = _
  rw [(Capsule.Chart.shape true x (rim h)).backdrop, Capsule.Chart.display]

variable [Shade] [Spoke]

theorem radial_ground {ξ} (v : Vol ξ) (h : x ∈ story) :
    (ground ξ x - ticks.drum.blank x) *ᵥ dr x = 0 := by
  rw [← backdrop_disk h, ground, weft_eq, ← map_sub]
  exact radial_disk h ((Spoke.tablet v).radial 0 ((high_story h).mono (by unfold R; price [])))

theorem station_ground (h : z x = 0) : ground Dress.z₀ x = ticks.drum.blank x := by
  rw [← backdrop_disk (Bed.wall h), ground, weft_eq]
  exact congrArg (warp x) (Spoke.station 0 (kZ_wall h))

variable [Cabinet.Theory] [ElemTheory] [WAction.Theory] [Cal.ZoomTheory]
  [DressBasic] [TransferTheory] [FilterTheory]

theorem station_canvas (h : x ∈ story) :
    Canvas ticks.drum Aria.g R x ∧ FG5 ticks.drum Aria.g R x := by
  have m := DressBasic.vol
  have d := piece_ground m
  apply Cabinet.Theory.vacuum _ (fun _ _ => station_ground)
    (fun _ e => vacuum m (story_floor (story_disc h e)))
  refine ⟨framed, pos.le, h, d.hol (story_floor h),
    fun a => sym_ground m (story_floor (story_disc h a)),
    fun a => d.price (story_floor (story_disc h a)),
    fun a _ i _ => ?_⟩
  have b := story_disc h a
  exact Cabinet.Theory.radial framed pos.le b (d.hol (story_floor b))
    (fun _ e => radial_ground m (story_disc b e)) i

/-- The fixed wall gauge data. -/
def nominal : Bed.Stock := ⟨R, pos, ticks, Aria.g⟩

theorem nominal_good : nominal.Good :=
  ⟨framed, fun h => (station_canvas h).1, fun h => (station_canvas h).2,
    (piece_ground DressBasic.vol).lift.mono story_floor,
    fun h => (piece_ground DressBasic.vol).deck (story_floor h)⟩

end Store
end

/-!
## Strike the fixed model

The launch model: geometry nest plus wall data in the reconstruction gauge.
It is important these data can be fixed before choosing any launch parameters.
-/

section
namespace Store

open ZoomCalc AxK Wave Wave.Pr Screen Drums
open scoped Matrix

variable [Request] [Design] [Block]

/-- Store at weaker price / width. -/
theorem relax {A B X Y : Type} [Deck A] [Add A] [Sub A] [Prices A] [Prices B]
    [Arcs A] [Arcs B] [Reps A X] [Reps B Y] {f : A → B} {p q r r' : ℝ} {period}
    (a : q ≤ p) (b : r ≤ r') (h : Stored p r period f) : Stored q r' period f :=
  ⟨fun x => (h.price x).mono a, fun x => (h.hol x).mono (disc_anti b), h.tile, h.lift⟩

variable [Nest]

/-- Stoke the nest, optionally with different metric. -/
def cargo (M : Bed.Stock) (g : Cloth) : Seed K :=
  { (Nest.stoke M.charge M.ink M.pot).seed with cloth := g }

variable [Aria] [Loom] [Dress]

@[instance_reducible]
def makeFoundry : Foundry :=
  ⟨Nest.stoke nominal.charge nominal.ink nominal.pot⟩

attribute [local instance] makeFoundry in
theorem makeMinted : Foundry.Minted :=
  ⟨rfl⟩

variable [Wire] [Tor.Actual] [Nest.OK]

theorem ticks_eq : Nest.seed.toTicks = ticks := by rw [Nest.OK.booth]

variable [FrameTheory] [RotorTheory] [ArcTheory] [ElemTheory] [AxK.Theory]
  [Silk.Weave] [Cabinet.Theory] [TransferTheory] [FilterTheory]

abbrev deposit : ℝ := s 895

theorem cargo_ready {M : Bed.Stock} (t : M.ticks = ticks) (h : M.Good)
    {g : Cloth} {p r : ℝ} (cloth : Stored p r ticks.spacePer g)
    (a : p ≤ -deposit) (b : deposit ≤ r) (c : p ≤ 0-6*M.rr) (d : 2*M.rr ≤ r) :
    (cargo M g).Ready p r := by
  have i := relax c d h.ink_stored
  have j := relax c d h.pot_stored
  rw [t, ← ticks_eq] at i j
  rw [← ticks_eq] at cloth
  have n := Nest.OK.ready
  exact ⟨h.charge.mono c, relax a b n.wall, relax a b n.T, relax a b n.boost,
    relax a b n.freq, i, cloth, relax a b n.send, relax a b n.recv, j,
    relax a b n.face, relax a b n.loft⟩

variable [Aurora] [Aria.Sound] [Beacon] [Lens] [Aria.OK] [DressBasic] [Shade] [Spoke]
  [Capsule] [Capsule.Chart] [WAction.Theory] [Cal.ZoomTheory]

attribute [local instance] makeFoundry

theorem makeOK : Foundry.OK := by
  have n := Nest.OK.good
  refine ⟨n.ticks, n.reads, n.raw, 0-6*R, 2*R, ?_⟩
  have a : 0-6*R ≤ -deposit := by unfold R deposit; price []
  have b : deposit ≤ 2*R := by unfold R deposit; price []
  exact cargo_ready (M:=nominal) (g:=Nest.seed.cloth) rfl nominal_good
    (ticks_eq ▸ relax a b Nest.OK.ready.cloth) a b le_rfl le_rfl

end Store
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.G.Launch.Store.makeFoundry
  SmoothBranching.ADS.Ext.G.Launch.Store.makeMinted
  SmoothBranching.ADS.Ext.G.Launch.Store.makeOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
