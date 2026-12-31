module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Track
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Voicing
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Fringe
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Octave.Tiles

/-!
# Late track helpers and duration marks
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Real (exp)
open Studio Set Filter Function
open scoped _root_.Topology NNReal Classical
open scoped ContDiff
open _root_.MeasureTheory
open Fringe Fringe.Side

/-- Visible time of a late track. -/
def tick {K : Type} (n : ℕ) (z : TimeGroup K) := z.1.toAdd - (τ n + τ n)

namespace Track

variable {K : Type} [Group K] [TopologicalSpace K] {w p : Track K}

theorem Tight.mono (h : p.Tight) (e : w ≤ p) : w.Tight := by
  obtain ⟨L,t,H,l,f⟩ := h
  exact ⟨L,t,H,l,f.mono fun n ⟨u,r,g⟩ => ⟨u,r,fun z y => by
    obtain ⟨a,b⟩ := g z (y.trans_le (e n z))
    exact ⟨a,(e n z).trans b⟩⟩⟩

theorem tight_of {a b : ℝ} (l : a ≤ b) {H : ℝ}
    (h : ∀ n z, 0 < w n z → tick n z ∈ Icc a b ∧ w n z ≤ H) : w.Tight := by
  refine ⟨b-a,sub_nonneg.mpr l,H,a,Eventually.of_forall fun n =>
    ⟨a + (τ n + τ n), by linarith [τ_pos n],fun z p => ?_⟩⟩
  obtain ⟨⟨y,x⟩,e⟩ := h n z p
  unfold tick at *
  exact ⟨⟨by linarith,by linarith⟩,e⟩

end Track

namespace Octave

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {v : Place ℚ} (O : Octave K v)

/-- Visible color. -/
def tint := O.color.comp (TimeGroup.gal K).toMonoidHom

theorem echo (n) (x : PlacePt K) (hx : x.rational = v)
    {a b : TimeGroup K} (e : a • x = b • x) :
    ∃ k : ℤ, tick n b = tick n a + k * v.period ∧ O.tint b = O.tint a * O.φ ^ k := by
  obtain ⟨k,l,r⟩ := O.beat x hx a b e
  exact ⟨k,by unfold tick; rw [l]; ring, r⟩

end Octave

/-- Height profile. -/
structure Rise where
  f : ℝ → ℝ
  nn : ∀ x, 0 ≤ f x
  shape : ContDiff ℝ ∞ f

namespace Rise

instance : CoeFun Rise (fun _ => ℝ → ℝ) := ⟨f⟩

def const (a : ℝ) (nn : 0 ≤ a) : Rise := ⟨fun _ => a,fun _ => nn,contDiff_const⟩

def wave (a b : ℝ) (nn : 0 ≤ a) : Rise :=
  ⟨fun x => a * exp (-(x+b)), fun _ => by positivity, by fun_prop⟩

variable (g : Rise) (a b : ℝ)

def win (s : Side) (n : ℕ) := (rim a b n s).times g g.nn g.shape

theorem bound (s n x) : g.win a b s n x ≤ g x :=
  mul_le_of_le_one_left (g.nn _) rim_le

theorem in_sub (n) : footprint (g.win a b inward n) ⊆ Ioo a b :=
  (footprint_sub (compact_footprint _).isClosed fun x y =>
    foot (pos_of_mul_pos_left y (g.nn x))).trans rim_in

theorem out_eq {x} (e : x ∈ Icc a b) (n) : g.win a b outward n x = g x := by
  simp [win,rim_out e]

theorem expense (s) : Tendsto (fun n => (g.win a b s n).mass) atTop (𝓝 (∫ x in Icc a b, g x)) :=
  rim_conv a b s g.nn g.shape

end Rise
namespace Octave.Tile

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {v : Place ℚ} {O : Octave K v} (T : O.Tile)

def Carries (w : Track K) : Prop :=
  ∀ n z, 0 < w n z → tick n z ∈ T.core ∧ O.tint z = T.hue

variable (D : ShadeSet) (g : Rise)

def dew (n : ℕ) : ℝ≥0 := ⟨1 - mist n, sub_nonneg.mpr (mist_lt n).le⟩

def dewy : Track K :=
  fun n => dew n •
    Rail.voice K D (slide (τ n + τ n) (g.win T.lo T.hi inward n))

theorem dew_pos {n z} (h : 0 < T.dewy D g n z) :
    tick n z ∈ T.core ∧ TimeGroup.gal K z ∈ D := by
  obtain ⟨x,y⟩ := Rail.voice_pos.mp (pos_of_mul_pos_right h (NNReal.coe_nonneg _))
  exact ⟨g.in_sub _ _ n (foot (show 0 < g.win _ _ _ _ (tick n z) from x)),y⟩

theorem dew_val {n z} (hz : TimeGroup.gal K z ∈ D) :
    T.dewy D g n z = (1 - mist n) * (rim T.lo T.hi n inward (tick n z) * g (tick n z)) := by
  rw [dewy,Rail.smul_apply,Rail.voice_apply,ite_eq_left hz]
  rfl

theorem dew_carries (h : ∀ z ∈ D, O.color z = T.hue) : T.Carries (T.dewy D g) := by
  intro n z p
  obtain ⟨e,d⟩ := T.dew_pos D g p
  exact ⟨e,h _ d⟩

theorem dew_bound (n z) : T.dewy D g n z ≤ (1 - mist n) * g (tick n z) := by
  rcases (Rail.nonneg _ z).eq_or_lt (a := (0:ℝ)) (b := T.dewy D g n z) with y|y
  · rw [← y]; exact mul_nonneg (by linarith [mist_lt n]) (g.nn _)
  rw [T.dew_val D g (T.dew_pos D g y).2]
  exact mul_le_mul_of_nonneg_left (g.bound ..) (by linarith [mist_lt n])

theorem dew_le (n z) : T.dewy D g n z ≤ g (tick n z) :=
  (T.dew_bound D g n z).trans (mul_le_of_le_one_left (g.nn _) (by linarith [mist_pos n]))

theorem dew_tight : (T.dewy D g).Tight := by
  obtain ⟨x,hx⟩ := (isCompact_Icc.image g.shape.continuous (s := T.zone)).bddAbove
  refine Track.tight_of T.lt.le (H := x) ?_
  intro n z p
  have h := Ioo_subset_Icc_self (T.dew_pos D g p).1
  exact ⟨h,(T.dew_le D g n z).trans (hx (mem_image_of_mem _ h))⟩

variable [MeasurableSpace K] [BorelSpace K]

set_option backward.isDefEq.respectTransparency.types false in
theorem dew_cost (a : ℝ) (h : ∀ w, (Rail.voice K D w).mass = w.mass / a) :
    (T.dewy D g).Cost ((∫ x in T.zone, g x) / a) := by
  simpa [Track.Cost,dewy,h,dew] using!
    (mist_limit.const_sub 1).mul ((g.expense T.lo T.hi inward).div_const a)

end Octave.Tile

namespace Octave.Tile

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] {F : Oven K} {O : Octave K F.v}
  {T U : O.Tile} {w p : Track K}

theorem Carries.skew (h : T.Carries w) (f : U.Carries p) (g : T.base.Apart U.base) :
    F.Skew w p := by
  apply Eventually.of_forall
  intro n x hx a b e y z
  obtain ⟨k,r,s⟩ := O.echo n x hx e
  apply miss g (k := k) (h n a y).1
  · rw [← r]
    exact Ioo_subset_Icc_self (f n b z).1
  · rwa [← (f n b z).2,← (h n a y).2]

variable (o : F.Oil) {a b : ℝ}

include o in
theorem Carries.pay (h : T.Carries w) (ha : 0 ≤ a) (hb : 0 < b)
    {r : ℝ}
    (high : ∀ n z, 0 < w n z → r * w n z ≤ (1 - mist n) * b)
    (ex : ∀ n, F.Exact (w n) r) :
    ∀ᶠ n in atTop, F.Pays (w n) a b := by
  have lim : Tendsto (fun n => exp (T.lo + τ n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ _ τ_limit)
  filter_upwards [lim.eventually (eventually_ge_atTop (a / b))] with n e
  apply o.exact_cost ha hb.le (ex n) (mist_pos n) (mist_lt n)
  intro z y
  refine ⟨high n z y,?_⟩
  have := (h n z y).1.1
  rw [TimeGroup.scale,mist,← mul_assoc,← Real.exp_add, ← div_le_iff₀ hb]
  exact (show _ ≤ _ from e).trans (Real.exp_le_exp.mpr (by unfold tick at *; linarith))

theorem Carries.exact (h : T.Carries w) (n) : F.Exact (w n) F.v.period := by
  apply Oven.Exact.short (l := T.lo + (τ n + τ n)) (sub_nonneg.mpr T.lt.le) T.short
  intro z y
  obtain ⟨x,x'⟩ := (h n z y).1
  unfold tick at *
  constructor <;> linarith

end Octave.Tile

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
