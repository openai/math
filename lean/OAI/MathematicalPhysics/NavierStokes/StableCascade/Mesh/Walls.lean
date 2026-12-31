module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Envelope
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Line
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Mesh

open Analysis.AsymptoticField Calendar Budget RegularStages ControllerOperation CascadeTransport
open scoped FastCol Fast Arrow.RawVS

section

variable [Scale] [Params] [Width]

abbrev LaterValue (i : ℕ) :=
  (WaterValue .late i × WaterValue .early i) × WaterValue .late i × WallValue i
abbrev RawLater (i : ℕ) :=
  (RawWater .late i × RawWater .early i) × RawWater .late i × AmbientField.Raw.Wall i

abbrev TideValue (i : ℕ) := WaterValue .late i × LaterValue i
abbrev RawTide (i : ℕ) := RawWater .late i × RawLater i
abbrev Later := Tide1 ×ₚ Tide2

def laterAt {i} (x : RawLater i) (t : ℝ) : LaterValue i :=
  ((waterAt x.1.1 t, waterAt x.1.2 t), waterAt x.2.1 t, wallAt x.2.2 t)

def tideAt {i} (x : RawTide i) (t : ℝ) : TideValue i :=
  (waterAt x.1 t, laterAt x.2 t)

/-- Desk prices from a base allowance. -/
def prices (e : ℝ) : Desk → ℝ
  | .arrive => e
  | .minus => e * fee 930
  | .sail => e * fee 945
  | .main => e * fee 945 * fee 930
  | .issue => e * fee 945 * fee 930 * fee 930

/-- Weighted distance. -/
def gap (x y : Tides.X) : ℝ :=
  max ‖x.1 - y.1‖ (‖x.2 - y.2‖ / fee 945)

/-- Starting allowance (weighted error with floor). -/
def errorBill (x y : Tides.X) : ℝ :=
  max (fee 954)⁻¹ (gap x y)

abbrev earlierBudget := -vp 951.8
abbrev laterBudget := earlierBudget + vp 945

structure Fits {i} (x y : TideValue i) : Prop where
  earlier : ‖x.1 - y.1‖ ≤ scalePower earlierBudget i
  later : ‖x.2 - y.2‖ ≤ scalePower laterBudget i

def Room {i} (x y : RawTide i) : Prop := ∀ t, Fits (tideAt x t) (tideAt y t)

variable [Calendar]

abbrev Tape (i : ℕ) := Knot i → TideValue i

variable [SlotSession]

def sendTide [Arrival] [Midpoint] [Post] {i} (s : Session i) : RawTide i :=
  (Arrival.water0 s, (Midpoint.water1 s, Midpoint.waterM s), Post.water2 s, Post.wall s)

end

/-!
## Water wall histories

Pack and sample the tuple of water walls. The coordinates demand
various levels of spatial regularity of their histories but we can
always pack a tape (held values). Then at the end we reserve the fine
calendar and center these wall tapes.
-/

section

variable {X Y E F : Type}
variable [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

theorem MapsCad.map {E F : Type} {u : ℝ → E} (h : MapsCad u) (f : E → F) :
    MapsCad (fun t => f (u t)) :=
  fun g => h (g ∘ f)

/-- A presentation of histories as trajectories with sup norm.
It covers at least arbitrary staircases. -/
structure Timeline (f : X → ℝ → E) : Prop where
  cad (x) : IsCad (f x)
  compare {r} (x y) : ‖x - y‖ ≤ r ↔ ∀ t, ‖f x t - f y t‖ ≤ r
  cover {u} : MapsCad u → ∃ x, f x = u

namespace Timeline

variable {f : X → ℝ → E} {g : Y → ℝ → F}

theorem prod (h : Timeline f) (k : Timeline g) :
    Timeline (fun x : X × Y => fun t => (f x.1 t, g x.2 t)) where
  cad x := (h.cad _).prod (k.cad _)
  compare x y := by
    simp [Prod.norm_def, h.compare, k.compare, forall_and]
  cover hu := by
    obtain ⟨x, hx⟩ := h.cover (hu.map Prod.fst)
    obtain ⟨y, hy⟩ := k.cover (hu.map Prod.snd)
    exact ⟨(x, y), funext fun t => Prod.ext (congrFun hx t) (congrFun hy t)⟩

theorem array {α : Type} [Fintype α] (h : Timeline f) :
    Timeline (fun x : α → X => fun t i => f (x i) t) where
  cad _ := IsCad.pi fun _ => h.cad _
  compare := by
    intro r x y
    by_cases hr : 0 ≤ r
    · simp only [pi_norm_le_iff_of_nonneg hr, Pi.sub_apply, h.compare]
      exact forall_comm
    · exact iff_of_false (fun k => hr ((norm_nonneg _).trans k))
        (fun k => hr ((norm_nonneg _).trans (k 0)))
  cover hu := by
    choose x hx using fun i => h.cover (hu.map fun v => v i)
    exact ⟨x, funext fun t => funext fun i => congrFun (hx i) t⟩

end Timeline
end

namespace Timeline

theorem history {E : Type} [NormedAddCommGroup E] :
    Timeline (fun x : Cad E => (x : ℝ → E)) where
  cad := Cad.isCad
  compare _ _ := Cad.norm_le_iff
  cover hu := ⟨Cad.mk _ (hu id), rfl⟩

theorem breeze (m : ℕ) :
    Timeline (fun x : Breeze m => (x : ℝ → Sm m)) where
  cad := Breeze.isCad
  compare _ _ := Breeze.norm_le_iff _
  cover hu := ⟨Breeze.mk _ (fun k => hu (fun v => v.atOrder k)), rfl⟩

theorem field (m : ℕ) (L : ℝ) :
    Timeline (fun x : SmTime m L => (x : ℝ → Sol m L)) where
  cad := SmTime.isCad
  compare _ _ := SmTime.norm_le_iff
  cover hu := ⟨SmTime.mk _ (fun k => hu (fun v => v.toSol k)), rfl⟩

end Timeline

section Walls

variable [Scale] [Params] [Width]
variable {i : ℕ}

/-! ### The joint timeline -/

namespace Timeline

theorem water {c} : Timeline (waterAt (i := i) (c := c)) :=
  (breeze _).array.prod (field _ _)

omit [Width] in
theorem wall : Timeline (wallAt (i := i)) :=
  history.prod history

theorem later : Timeline (laterAt (i := i)) :=
  (water.prod water).prod (water.prod wall)

theorem tide : Timeline (tideAt (i := i)) :=
  water.prod later

end Timeline

/-- Tape as wall history. -/
def ocean [Calendar] (u : Tape i) : RawTide i :=
  (Timeline.tide.cover (hold_map u)).choose

theorem tideAt_ocean [Calendar] (u : Tape i) :
    tideAt (ocean u) = hold u :=
  (Timeline.tide.cover (hold_map u)).choose_spec

theorem Fits.refl (x : TideValue i) : Fits x x :=
  ⟨by rw [sub_self, norm_zero]; exact (scalePower_pos ..).le,
   by rw [sub_self, norm_zero]; exact (scalePower_pos ..).le⟩

namespace FastTide

fast_instances (Tide0.raw i) [SeminormedAddCommGroup, NormedSpace ℝ]
fast_instances (Later.raw i) [SeminormedAddCommGroup, NormedSpace ℝ]

scoped instance (priority := high) : ModelNorm Tide0.X Tide0.raw := inferInstance
scoped instance (priority := high) : ModelNorm Later.X Later.raw := inferInstance

end FastTide

open scoped FastTide

theorem transferYears {x y : ∀ i, RawTide i} {w : Tides.X} (h : Represents x w)
    {a : ℝ} (ha : 0 < a)
    (hq : Ev i, ∀ t, ‖tideAt (y i) t - tideAt (x i) t‖ ≤ PhysicalCascade.chilly a i) :
    Represents y w :=
  h.congr_rapid (PhysicalCascade.rapid_of_chilly ha (hq.mono fun _ => (Timeline.tide.compare ..).mpr))

/-! ### Centering both the port and the open-wall play -/

theorem year_tide {x : RawTide i} (h : YearTides x) :
    FirstYear (tideAt x) :=
  fun t ht => Prod.ext (h.1 t ht)
    (Prod.ext (Prod.ext (h.2.1 t ht) (h.2.2.1 t ht))
      (Prod.ext (h.2.2.2.1 t ht) (h.2.2.2.2 t ht)))

theorem fine_tide {x : ∀ i, RawTide i} {w : Tides.X}
    (hx : Represents x w) (hy : Ev i, YearTides (x i)) :
    ∀ᶠ _c : Calendar in fine, ∃ u : ∀ i, Tape i, Represents (fun i => ocean (u i)) w := by
  have pos i : 0 < PhysicalCascade.chilly 1 i := Real.exp_pos _
  filter_upwards [fine_osc (fun i => Timeline.tide.cad (x i)) pos] with c hc
  refine ⟨fun i j => tideAt (x i) (time i 0 j), transferYears hx one_pos ?_⟩
  filter_upwards [hy] with i hy t
  rw [tideAt_ocean]
  rcases year_cases i t with ⟨j, hj⟩ | ht
  · rw [hold_eq _ hj, norm_sub_rev, ← dist_eq_norm]
    exact (hc i 0 (Nat.zero_le _) j t hj).le
  · rw [hold_zero _ ht, year_tide hy t ht, sub_self, norm_zero]
    exact (pos i).le

section
variable [Calendar]

/-- Centering arrays. -/
class Anchor where
  port : ∀ i, Port i
  tape : ∀ i, Tape i

variable [Anchor]

class Center [Activation.Screens] [Saddle] : Prop where
  port : Packs Anchor.port Saddle.z₀
  tide : Represents (fun i => ocean (Anchor.tape i)) (Saddle.cargo 0).film.tides.val

end

wvariable StationTides Rider

theorem reserve_center :
    ∀ᶠ _c : Calendar in fine, ∃ _ : Anchor, Center := by
  have v := Rider.response (x := 0) (by rw [norm_zero]; exact (Real.exp_pos _).le)
  obtain ⟨x, hx, hy⟩ := StationTides.first v.valid
  filter_upwards [fine_tide hx hy, fine_pack (Saddle.cargo 0).supply] with c hu hp
  obtain ⟨u, hu⟩ := hu
  obtain ⟨p, hp⟩ := hp
  let a : Anchor := ⟨p, u⟩
  refine ⟨a, ?_, hu⟩
  rw [← Rider.fixed]
  exact hp

end Walls

theorem reserve :
    WStep (StationTides Rider FrameRegistration.Windows.Request)
      (Calendar FrameRegistration.Windows.Ready Anchor : Center) := by
  filter_upwards with p
  intros
  obtain ⟨c, ready, a, ha⟩ := (FrameRegistration.Windows.Request.fine.and reserve_center).exists
  exact ⟨c, ready, a, ha⟩

/-!
## Error economy of a mesh session

All workspaces use a *common* open play: messages and hardware may
differ from the model during that play, and must be charged for in
comparison to a *particular* authorized calculation. See `Fare`.
This file manages the prices to make that work. In particular, the
emitted water walls improve strictly over the seed allowance on
input walls; the latter will be used both before (unconditionally
on a session) and after closing the feedback.
-/

section Economy

open scoped FastTide
open Real (exp)

variable [p : Params]

/-! ### Desk management -/

namespace prices

variable {e : ℝ} (lo : (fee 954)⁻¹ ≤ e)
include lo

variable [Separated p]

theorem sail : prices e .minus * fee 944 ≤ prices e .sail := by
  unfold prices
  trop [lo]

theorem range (d : Desk) :
    (fee 954)⁻¹ ≤ prices e d ∧ prices e d ≤ prices e .issue := by
  cases d <;> unfold prices <;> constructor <;> trop [lo]

theorem cap (d : Desk) (he : e ≤ exp earlierBudget) :
    prices e d ≤ (fee 951.6)⁻¹ := by
  apply (range lo d).2.trans
  unfold prices
  trop [he]

theorem floor (d : Desk) (he : e ≤ (fee 954)⁻¹) :
    prices e d ≤ (fee 953)⁻¹ := by
  apply (range lo d).2.trans
  unfold prices
  trop [he]

theorem saving₁ : prices e .arrive / fee 935 < e := by
  unfold prices
  trop [lo]

theorem saving₂ : prices e .issue / fee 935 < e * fee 945 := by
  unfold prices
  trop [lo]

end prices

variable [Scale] [Width]

/-! ### The two wall tiers -/

namespace gap

variable {x y : Tides.X} {r : ℝ}

theorem le_iff :
    gap x y ≤ r ↔ ‖x.1 - y.1‖ ≤ r ∧ ‖x.2 - y.2‖ ≤ r * fee 945 := by
  rw [gap, max_le_iff, div_le_iff₀ (Real.exp_pos _)]

theorem lt_iff :
    gap x y < r ↔ ‖x.1 - y.1‖ < r ∧ ‖x.2 - y.2‖ < r * fee 945 := by
  rw [gap, max_lt_iff, div_lt_iff₀ (Real.exp_pos _)]

theorem symm (x y) : gap x y = gap y x := by
  rw [gap, gap, norm_sub_rev x.1, norm_sub_rev x.2]

theorem le_norm (x y) : gap x y ≤ ‖x - y‖ :=
  le_iff.mpr ⟨le_max_left .., (le_max_right ..).trans (le_mul_of_one_le_right
    (norm_nonneg (x - y)) (one_le_fee _))⟩

theorem triangle (x y z) : gap x z ≤ max (gap x y) (gap y z) := by
  obtain ⟨a, b⟩ := le_iff.mp (le_max_left (gap x y) (gap y z))
  obtain ⟨c, d⟩ := le_iff.mp (le_max_right (gap x y) (gap y z))
  exact le_iff.mpr ⟨um_trans a c, um_trans b d⟩

variable {s t : ∀ i, RawTide i}

theorem of_room (ht : Represents t y) (h : ∀ i, Room (s i) (t i)) :
    ∃ x, Represents s x ∧ gap x y ≤ exp earlierBudget := by
  have h₁ : Approximates Tide0 (exp earlierBudget) (fun i => (s i).1) y.1 :=
    (Approximates.iff_growth ht.fst).mpr
      (Growth.of_le_scalePower (holds_of_all fun i =>
        (Timeline.water.compare _ _).mpr fun t => (h i t).earlier))
  have h₂ : Approximates Later (exp laterBudget) (fun i => (s i).2) y.2 :=
    (Approximates.iff_growth ht.snd).mpr
      (Growth.of_le_scalePower (holds_of_all fun i =>
        (Timeline.later.compare _ _).mpr fun t => (h i t).later))
  obtain ⟨x₁, hx₁, b₁⟩ := h₁
  obtain ⟨x₂, hx₂, b₂⟩ := h₂
  rw [laterBudget, Real.exp_add] at b₂
  exact ⟨(x₁, x₂), hx₁.prod hx₂, le_iff.mpr ⟨b₁, b₂⟩⟩

theorem room (hs : Represents s x) (ht : Represents t y) (h : gap x y < exp earlierBudget) :
    Ev i, Room (s i) (t i) := by
  obtain ⟨h₁, h₂⟩ := lt_iff.mp h
  have h₂ : ‖x.2 - y.2‖ < exp laterBudget := (Real.exp_add _ _).symm ▸ h₂
  filter_upwards [(hs.fst.sub ht.fst).eventually_lt h₁,
    (hs.snd.sub ht.snd).eventually_lt h₂] with i h₁ h₂ t
  exact ⟨(Timeline.water.compare _ _).mp h₁.le t,
    (Timeline.later.compare _ _).mp h₂.le t⟩

end gap

theorem seed (x y) : (fee 954)⁻¹ ≤ errorBill x y := le_max_left ..

theorem gap_seed (x y) : gap x y ≤ errorBill x y := le_max_right ..

theorem collapse {x y} (h : gap x y < errorBill x y) :
    errorBill x y ≤ (fee 954)⁻¹ :=
  (le_max_iff.mp (show errorBill x y ≤ max (fee 954)⁻¹ (gap x y) from le_rfl)).resolve_right h.not_ge

variable [Activation.Screens] [Saddle]

-- Explicit `noncomputable` to skip compiling this (costly).
noncomputable abbrev target (z : Freight) : Tides.X := (Saddle.cargo z).film.tides.val

section

wvariable Rider Running
variable [Separated p] {z : Freight}

theorem gap_station (h : ‖z‖ ≤ exp (-radiusLog)) :
    gap (target z) (target 0) < exp earlierBudget :=
  (gap.le_norm ..).trans_lt (((Rider.response h).near (Running.tides _)).trans_lt (by trop []))

theorem seed_cap (h : ‖z‖ ≤ exp (-radiusLog)) {x}
    (hx : gap x (target 0) ≤ exp earlierBudget) :
    errorBill x (target z) ≤ exp earlierBudget := by
  have ht := (gap_station h).le
  rw [gap.symm] at ht
  have b : (fee 954)⁻¹ ≤ exp earlierBudget := by trop []
  exact max_le b ((gap.triangle ..).trans (max_le hx ht))

end

variable [SlotSession] [Bench]

/-! ### Margin on all emitted walls -/

variable [Separated p]
wvariable Arrival.Fare Midpoint.Fare Post.Fare Rider Vouched

/-- Emission error (weighted distance against model) is strictly
less than the seed allowance. -/
theorem margin (s : Test) {e : ℝ} (lo : (fee 954)⁻¹ ≤ e)
    (hp : ∀ d, pay d s = prices e d) :
    ∃ y, Represents (fun i => sendTide (s i)) y ∧ gap y (target (spot s)) < e := by
  have big : pay .sail s / fee 935 ≤ pay .issue s / fee 935 := by
    rw [hp, hp]
    exact div_le_div_of_nonneg_right (prices.range lo _).2 (Real.exp_pos _).le
  obtain ⟨y₁, h₁, a⟩ := Arrival.Fare.water0 s
  obtain ⟨y₂, h₂, b⟩ :=
    (((Midpoint.Fare.water1 s).prod (Midpoint.Fare.waterM s)).mono big).prod
      ((Post.Fare.water2 s).prod (Post.Fare.wall s))
  refine ⟨_, h₁.prod h₂, ?_⟩
  unfold target
  rw [← (Vouched.response s).valid.feedback]
  rw [hp] at a b
  exact gap.lt_iff.mpr ⟨a.trans_lt (prices.saving₁ lo), b.trans_lt (prices.saving₂ lo)⟩

end Economy

section

variable [Scale] [Params] [Calendar] {i : ℕ}

/-! ## Wall warranties -/

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

theorem Fed.fst {f g : ℝ → X × Y} (h : Fed i f g) :
    Fed i (fun t => (f t).1) (fun t => (g t).1) where
  read _ _ ht := congrArg Prod.fst (h.read _ _ ht)
  close t := (le_max_left ..).trans (h.close t)

theorem Fed.snd {f g : ℝ → X × Y} (h : Fed i f g) :
    Fed i (fun t => (f t).2) (fun t => (g t).2) where
  read _ _ ht := congrArg Prod.snd (h.read _ _ ht)
  close t := (le_max_right ..).trans (h.close t)

variable [SlotSession] {f : Session i → ℝ → X}

theorem fed {g : Session i → ℝ → X} (h : Stored i f) (k : Fresh i g) {s}
    (eq : ∀ j : Knot i, Positive i j → f s (time i 0 j) = g s (time i 0 j)) :
    Fed i (f s) (g s) := by
  have read j t (ht : t ∈ slice i 0 j) : f s t = g s (time i 0 j) :=
    (h.held _ _ _ ht).trans (eq (knot (slice_positive ht)) (slice_positive ht))
  refine ⟨read, fun t => ?_⟩
  rcases year_cases i t with ⟨j, hj⟩ | ht
  · rw [read _ _ hj]
    exact k.quiet _ _ _ hj
  · rw [h.support _ _ ht, k.support _ _ ht, sub_self, norm_zero]
    exact (Real.exp_pos _).le

end

section

variable [Scale] [p : Params] [Width] [Calendar] [SlotSession] {i : ℕ}

variable [Arrival] [Midpoint] [Post]

def Reports (i) :=
  Fresh i (fun s => tideAt (sendTide s))

theorem reports [Arrival.Charged] [Midpoint.Charged] [Post.Charged] :
    Ev i, Reports i := by
  filter_upwards [Arrival.Charged.good, Midpoint.Charged.good, Post.Charged.good] with i a m s
  exact a.water0.prod ((m.water1.prod m.waterM).prod (s.water2.prod s.wall))

end

end StableCascade.Mesh

end

end OAI.MathematicalPhysics.NavierStokes
