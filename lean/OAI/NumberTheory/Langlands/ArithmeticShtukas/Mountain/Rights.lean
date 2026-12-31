module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cart
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Crew
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Tuning
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Salon
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Release goals

A `Right` at an aperture task ensures access to all the ticket swings
with meters, on an entire class of workspace configurations.
The degree and tariff card, and the meter itself, are common over an
itinerary. `Grant` holds the data at the individual stop (a
rate and recipe). Whether that grant is legitimate is separate.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
open LatticeModifications Supply PIT Emission Cache Stereo Sweep Cuisine DG Probe

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I}
variable {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
variable {Z : Type}

section
variable [Serre.Available.{0}]

/-- Station-dependent part of the release data. Width recipe and
scalar for converting meter costs. -/
structure Grant (Z : Type) (x : Years K S) (U : UFrame I) (m : S.Records) where
  recipe : Recipe U (x.lamp m) Z
  rate : ℝ

namespace Thermo

def strait (o : Thermo t) (a : ℚ) : Tide.Strait t :=
  ⟨o.X.hub.1.2, o.Y.hub.1.2, (o.card.g : ℝ) * a⟩

omit [Serre.Available] in
lemma strait_bound (o : Thermo t) (a : ℚ) : (o.strait a).bound = (o.threshold a : ℝ) :=
  (Rat.cast_mul o.card.g a).symm

variable (o : Thermo t) (h : Perch x U t.fx t.fy m) (g : Grant Z x U m)
variable (τ : Task Z)

abbrev dialX := o.X.dial h.vX
abbrev dialY := o.Y.dial h.vY

abbrev trolley : Aglet I → Trolley h Z :=
  h.cart (o.strait τ.a) g.recipe τ.mask

/-- All valid satellites at the requested width. -/
def Satellite (l : Aglet I) : Prop :=
  h.Moon l ∧ l.width = o.moon τ

variable [GeneralizedBooleanAlgebra Z]

/-- The M4 component of release: ready trolleys at the requested width. -/
def Unlocked : Prop :=
  h.Ready (o.strait τ.a) g.recipe τ.mask (o.moon τ)

variable [MintLaw]

/-- Release uses the master mint, and the `rack` choice at the given perch. -/
def kite (l : Aglet I) : Kite Z (o.dialX h) (o.dialY h) where
  ι := t.fx
  κ := t.fy
  u := h.tX
  v := h.tY
  C := h.billX.studio.heart.mint.metal.C
  drum := drum h.billX.studio.heart
  x := o.X.tuner h.billX.studio
  y := o.Y.tuner h.billY.studio
  rack := (o.trolley h g τ l).rack

def carousel : Carousel Z (o.dialX h) (o.dialY h) where
  rate := g.rate
  ι := Aglet I
  Valid := o.Satellite h τ
  High := o.High τ
  kite := o.kite h g τ

/-- Static moves: all tuning choices and satellites. S based at any
raw x; T at raw y with y-label high enough. The offsets control the
fee statements (see, e.g., `Released.motion` in Showing). -/
def gift : Gift Z (o.dialX h) (o.dialY h) :=
  (o.carousel h g τ).gift

lemma gift_rate : (o.gift h g τ).rate = g.rate := rfl

lemma mem_T_iff {y c} : c ∈ (o.gift h g τ).T y ↔
    o.High τ y ∧ ∃ l, o.Satellite h τ l ∧ ∃ q,
      (o.kite h g τ l).y.Tuned q y ∧ c = (o.kite h g τ l).rack.T q := Iff.rfl

lemma mem_S_iff {z c} : c ∈ (o.gift h g τ).S z ↔
    ∃ l, o.Satellite h τ l ∧ ∃ q,
      (o.kite h g τ l).x.Tuned q z ∧ c = (o.kite h g τ l).rack.SAt q := Iff.rfl

variable [RoofLaw] [PricingAPI]

/-- Single packing: unlocked for all satellites and flown at every swing.
Typically asserting positive sharp pricing motion with cost normalized
by the grant's rate; see `Kite.Flies`. Not a station validity assertion. -/
structure Released (r : Meter) : Prop where
  unlocked : o.Unlocked h g τ
  flies {l} : o.Satellite h τ l →
    (o.kite h g τ l).Flies o.d r τ.label τ.a g.rate

/-- Issued release for every sound knapsack packing, so also
at configurations with the same Y and enlarged X. -/
def Right (o : Thermo t) (c : Crew K S) (U : UFrame I) (m : S.Records)
    (g : Grant Z c.years U m) (τ : Task Z) (r : Meter) : Prop :=
  ∀ k : Knapsack, k.Sound → o.Released (k.perch c U t m) g τ r

end Thermo

end

private lemma hub_eq {F : Face} (c : F) {x} (e : F.slots = {x}) :
    (x, c.1.2) = c.val := by
  have g : c.1.1 ∈ F.slots := Finset.mem_image_of_mem _ c.property
  rw [e, Finset.mem_singleton] at g
  rw [← g]

namespace Thermo.Ready
variable {o : Thermo t} {s : ℕ → ℕ} (v : o.Ready s)
include v

lemma hub_left (a : ℚ) : (o.strait a).left.hub = o.X.hub.val :=
  hub_eq _ v.twin.left

lemma hub_right (a : ℚ) : (o.strait a).right.hub = o.Y.hub.val :=
  hub_eq _ v.twin.right

lemma sound {a : ℚ} (p : 0 < a) : (o.strait a).Sound where
  good := v.twin
  left := show (o.strait a).left.hub ∈ t.fx from v.hub_left a ▸ o.X.hub.property
  right := show (o.strait a).right.hub ∈ t.fy from v.hub_right a ▸ o.Y.hub.property
  nonneg := (o.strait_bound a).symm ▸ Rat.cast_nonneg.mpr (v.threshold_pos p).le

lemma open_right {τ : Task Z} {y : ℚ} (p : 0 < τ.a) (h : o.High τ y) :
    Cache.Open (o.strait τ.a).right (o.moon τ + o.Y.width y) := by
  obtain ⟨w, b⟩ := v.high p h
  rw [add_comm, width_add_moon]
  refine ⟨⟨w, ?_⟩, fun c hc => v.y.val ?_ ⟨c, hc⟩⟩
  · rw [v.hub_right]
    change (o.strait τ.a).bound < _
    rw [o.strait_bound]
    exact Rat.cast_lt.mpr b
  · exact (mul_pos v.bar p).trans_le (le_sub_iff_add_le'.mpr h)

variable {h : Perch x U t.fx t.fy m} {p : x.Buttons} [Serre.Available.{0}]
variable [GeneralizedBooleanAlgebra Z]

lemma ready [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw]
    (a : h.ValidAt p s) (g : Grant Z x U m) (τ : Task Z) (l : Aglet I) :
    (o.kite h g τ l).Ready o.d :=
  let ⟨_, ax⟩ := a.gx
  let ⟨_, ay⟩ := a.gy
  ⟨Beam.read v.x v.dx ax, Beam.read v.y v.dy ay⟩

end Thermo.Ready

variable [Serre.Available.{0}]

lemma Beam.packet {F : Face} (b : Beam F) (x : Years K S) (U : UFrame I)
    (m : S.Records) (q : ((x.stage U).bill F m).test.Packet) (y : ℚ) :
    (b.tuner ((x.stage U).bill F m).studio).Tuned q y ↔
      ((x.stage U).bill F m).test.rank q = 1 ∧
      q.val.tag.width = b.width y := by
  have w : F.supports q.val.tag.width := by
    have g : (((x.stage U).bill F m).edict.loom.OK q.val) := q.ok
    exact g.approaches.supports
  erw [Beam.tuned_iff]
  apply and_congr_right
  intro _
  change F.pack q.val.tag.width = _ ↔ _
  exact ⟨fun e => w.extend_pack.symm.trans ((congrArg F.extend e).trans
    (b.supports y).extend_pack), congrArg F.pack⟩

namespace Thermo
variable [GeneralizedBooleanAlgebra Z] [MintLaw]
variable (o : Thermo t) (h : Perch x U t.fx t.fy m)
    (g : Grant Z x U m) (τ : Task Z) (l : Aglet I)

lemma tunedX (q : h.tX.Packet) (z : ℚ) :
    (o.kite h g τ l).x.Tuned q z ↔
      h.tX.rank q = 1 ∧ q.val.tag.width = o.X.width z :=
  o.X.packet h.ex U m q z

lemma tunedY (q : h.tY.Packet) (z : ℚ) :
    (o.kite h g τ l).y.Tuned q z ↔
      h.tY.rank q = 1 ∧ q.val.tag.width = o.Y.width z :=
  o.Y.packet h.ey U m q z

variable {o h g τ l}

lemma Ready.hot {s : ℕ → ℕ} (v : o.Ready s)
    (p : 0 < τ.a) (e : o.Satellite h τ l)
    {y : ℚ} (u : o.High τ y) {q : h.tY.Packet}
    (t : (o.kite h g τ l).y.Tuned q y) : (o.trolley h g τ l).HotY q := by
  change Cache.Open _ (l.width + q.val.tag.width)
  rw [e.2, ((o.tunedY ..).mp t).2]
  exact v.open_right p u

omit [MintLaw] in
lemma Unlocked.safe (r : o.Unlocked h g τ) (e : o.Satellite h τ l) :
    (o.trolley h g τ l).Safe :=
  r l e.1 e.2

lemma mem_S (e : o.Satellite h τ l)
    {z : ℚ} {q : h.tX.Packet} (t : (o.kite h g τ l).x.Tuned q z) :
    (o.kite h g τ l).rack.SAt q ∈ (o.gift h g τ).S z :=
  ⟨l, e, q, t, rfl⟩

lemma mem_T {y : ℚ} (u : o.High τ y) (e : o.Satellite h τ l)
    {q : h.tY.Packet} (t : (o.kite h g τ l).y.Tuned q y) :
    (o.kite h g τ l).rack.T q ∈ (o.gift h g τ).T y :=
  ⟨u, l, e, q, t, rfl⟩

end Thermo

namespace Thermo
/-- Positive station geometry. Does *not* include M4 authority for
earning further releases, or assert any recipe eligibility. -/
structure License (o : Thermo t) (p : x.Buttons) (s : ℕ → ℕ)
    (g : Grant Z x U m) (τ : Task Z) : Prop where
  ready : o.Ready s
  pos : 0 < τ.a
  rate : 0 < g.rate
  fx : x.Grown U p s t.fx m
  fy : x.Grown U p s t.fy m

structure Permit (o : Thermo t) (p : x.Buttons) (s : ℕ → ℕ)
    (h : Perch x U t.fx t.fy m) (g : Grant Z x U m) (τ : Task Z) : Prop
    extends License o p s g τ where
  layout : h.Valid U

namespace Permit
variable {o : Thermo t} {p : x.Buttons} {s : ℕ → ℕ} {τ : Task Z}

lemma validAt {h} {g : Grant Z x U m} (b : o.Permit p s h g τ) :
    h.ValidAt p s :=
  ⟨b.layout, b.fx, b.fy⟩

lemma of_license {c : Crew K S} {g : Grant Z c.years U m} (a : o.License c.p s g τ)
    {k : Knapsack} (l : k.Fits) :
    o.Permit c.p s (k.perch c U t m) g τ :=
  ⟨a, l.cfg⟩

end Permit
end Thermo

open Filter

omit [Serre.Available] in
lemma hedge_choice {M : Machine I} (H : Hedge M)
    (s : WellStocked H.st.U H.st.K H.st.F)
    (r : HasRole H.st.U H.roles) {w} (p : H.st.F.supports w) :
    ∃ l : Aglet I, (H.Ready l ∧ l.width = w) ∧
      ∀ᶠ i in H.st.U.f, (l.w i).width = l.width := by
  obtain ⟨_, k⟩ := s.has_heading
  obtain ⟨X, u, e⟩ := k.leading.refill r Spare.empty.batchSpare
    (Eventually.of_forall fun _ => Finset.empty_subset _) (Wallet.const k.1 p)
  exact ⟨⟨X, w⟩, ⟨⟨u, (Approaches.const p).congr (e.mono fun _ h => h.2.2.symm)⟩, rfl⟩,
    e.mono fun _ h => h.2.2⟩

namespace Thermo

variable {p : x.Buttons} {s : ℕ → ℕ}

lemma exact_satellite (o : Thermo t) (h : Perch x U t.fx t.fy m) (v : h.ValidAt p s)
    (τ : Task Z) : ∃ l, o.Satellite h τ l ∧ ∀ᶠ i in U.f, (l.w i).width = l.width :=
  let ⟨_, a⟩ := v.gy
  hedge_choice h.hedgeY a.decks.wellStocked a.scenery.rolesSeed.has (o.Y.supports _)

lemma satellite (o : Thermo t) (h : Perch x U t.fx t.fy m) (v : h.ValidAt p s)
    (τ : Task Z) : ∃ l, o.Satellite h τ l :=
  let ⟨_, a, _⟩ := o.exact_satellite h v τ
  ⟨_, a⟩
variable {o : Thermo t} {τ : Task Z} {h : Perch x U t.fx t.fy m} {g : Grant Z x U m}

variable [GeneralizedBooleanAlgebra Z] [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw]

namespace Permit
variable (b : o.Permit p s h g τ)
include b

lemma kite (l) : (o.kite h g τ l).Ready o.d :=
  b.ready.ready b.validAt g τ l

lemma carousel : (o.carousel h g τ).Ready o.d :=
  ⟨b.rate, fun {l} _ => b.kite l⟩

lemma nonempty_S (z) : ((o.gift h g τ).S z).Nonempty :=
  let ⟨l, e⟩ := o.satellite h b.validAt τ
  let ⟨w⟩ := (b.kite l).x.rod
  ⟨_, mem_S e ((o.kite h g τ l).x.tuned w z)⟩

lemma nonempty_T {z} (hz : o.High τ z) : ((o.gift h g τ).T z).Nonempty :=
  let ⟨l, e⟩ := o.satellite h b.validAt τ
  let ⟨w⟩ := (b.kite l).y.rod
  ⟨_, mem_T hz e ((o.kite h g τ l).y.tuned w z)⟩

end Permit
end Thermo
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
