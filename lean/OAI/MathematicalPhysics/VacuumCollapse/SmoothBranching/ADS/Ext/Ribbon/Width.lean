module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Probing ribbon widths

Probe language for **sharp width** of functions in Stave's patch coordinates.
These are functions of the slow parameter, strip offset and core coordinates
(and possibly some other variables, such as phase shifts). We'd like to use
them as envelopes in wave programs. We need to budget not just sharp
*spacetime* derivatives, but also how much the functions can vary when
we integrate along a ruling in patch coordinates.

Formulate this in terms of **probes**: arcs of narrow width in *central*
spacetime coordinates; must be on a continuous sheet (so impose
a smallness control on coordinate motion). The probe width keeps track of
how sharp the envelope is in spacetime; standing still in central spacetime
while varying our parameters is one type of motion tested. This avoids paying the full cost of the map from coordinates to position
or back.

This file: definitions and basic API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon

set_option autoImplicit false

@[expose] public section

noncomputable section

open DSL ZoomCalc

variable [Zoom]

/-- Position in the parameter × offset × ruling coordinates. -/
abbrev Pos := K × K × Coord K

variable (f : K → Wing K)

/-- Central spacetime position of the probe. -/
def center (p : Pos) : K4 := (f p.1).chart.pos p.2.2

/-- Actual spacetime position of the probe. -/
def actual (p : Pos) : K4 := (f p.1).hit p.2.1 p.2.2

variable (R u : ℝ)

/-- A probe of width `(R,u)`. -/
structure Probe (γ : K → Pos) : Prop where
  arc : Arc γ
  v : ∀ ⦃t⦄, t ∈ delta → High R ((γ t).1 - (γ 0).1)
  lam : ∀ ⦃t⦄, t ∈ delta → High u ((γ t).2.1 - (γ 0).2.1)
  a : ∀ ⦃t⦄, t ∈ delta → High (R / 2) ((γ t).2.2 - (γ 0).2.2)
  x : ∀ ⦃t⦄, t ∈ delta → High R (center f (γ t) - center f (γ 0))

variable {X X' : Type} [Sub X] [Prices X] [Arcs X] [Reps X X'] (T : ℝ)

/-- Same with extra variables at width `T`. -/
structure ProbeX (γ : K → X × Pos) : Prop where
  arc : Arc γ
  shift : ∀ ⦃t⦄, t ∈ delta → High T ((γ t).1 - (γ 0).1)
  probe : Probe f R u (fun t => (γ t).2)

variable {A A' B B' : Type} [Reps A A'] [Arcs B] [Reps B B']

/-- Liftability with width tested on specified probes. -/
structure Threads (P : (K → A) → Prop) (F : A → B) : Prop where
  lifts : Lifts F
  arc : ∀ ⦃γ⦄, P γ → Arc (fun t => F (γ t))

/-- Width on all pose probes plus global lifting. Build by `⟨lifts, arc⟩` and
use e.g. `h.arc hg` for `hg : Probe ...`. Operations common to `Woven` and
`WovenX` like `h.add g` return the underlying `Threads`, so specify the
namespace for weakening: `Woven.mono (h.add g) ...`. -/
abbrev Woven (F : Pos → B) : Prop := Threads (Probe f R u) F

/-- Same, with extra variables (often tone clocks in demodulated coordinates). -/
abbrev WovenX (F : X × Pos → B) : Prop := Threads (ProbeX f R u T) F

variable {f R u T} {R₁ u₁ T₁ : ℝ}

theorem Threads.weaken {P Q : (K → A) → Prop} {F : A → B} (h : Threads P F)
    (hp : ∀ ⦃γ⦄, Q γ → P γ) : Threads Q F :=
  ⟨h.lifts, fun _ hγ => h.arc (hp hγ)⟩

theorem Probe.mono {γ} (h : Probe f R₁ u₁ γ) (hR : R ≤ R₁) (hu : u ≤ u₁) :
    Probe f R u γ where
  arc := h.arc
  v _ ht := (h.v ht).mono hR
  lam _ ht := (h.lam ht).mono hu
  a _ ht := (h.a ht).mono (by gcongr)
  x _ ht := (h.x ht).mono hR

omit [Reps X X'] in
theorem ProbeX.mono {γ : K → X × Pos} (h : ProbeX f R₁ u₁ T₁ γ)
    (hR : R ≤ R₁) (hu : u ≤ u₁) (hT : T ≤ T₁) : ProbeX f R u T γ :=
  ⟨h.arc, fun _ ht => (h.shift ht).mono hT, h.probe.mono hR hu⟩

theorem Woven.mono {F : Pos → B} (h : Woven f R u F) (hR : R ≤ R₁) (hu : u ≤ u₁) :
    Woven f R₁ u₁ F :=
  h.weaken fun _ hγ => hγ.mono hR hu

theorem WovenX.mono {F : X × Pos → B} (h : WovenX f R u T F)
    (hR : R ≤ R₁) (hu : u ≤ u₁) (hT : T ≤ T₁) : WovenX f R₁ u₁ T₁ F :=
  h.weaken fun _ hγ => hγ.mono hR hu hT

namespace Threads

variable {P : (K → A) → Prop} {C C' : Type} [Arcs C] [Reps C C']

theorem const (b : B) : Threads P (fun _ => b) :=
  ⟨.const _, fun _ _ => .const _⟩

theorem pair {F : A → B} {G : A → C} (h : Threads P F) (g : Threads P G) :
    Threads P (fun a => (F a, G a)) :=
  ⟨h.lifts.pair g.lifts, fun _ ht => (h.arc ht).pair (g.arc ht)⟩

theorem fst {F : A → B × C} (h : Threads P F) : Threads P (fun a => (F a).1) :=
  ⟨h.lifts.fst, fun _ ht => (h.arc ht).fst⟩

theorem snd {F : A → B × C} (h : Threads P F) : Threads P (fun a => (F a).2) :=
  ⟨h.lifts.snd, fun _ ht => (h.arc ht).snd⟩

theorem pi {ι : Type} {B B' : ι → Type} [∀ i, Arcs (B i)] [∀ i, Reps (B i) (B' i)]
    {F : A → ∀ i, B i} (h : ∀ i, Threads P (fun a => F a i)) : Threads P F :=
  ⟨.pi fun i => (h i).lifts, fun _ ht i => (h i).arc ht⟩

theorem apply {ι : Type} {B B' : ι → Type} [∀ i, Arcs (B i)] [∀ i, Reps (B i) (B' i)]
    {F : A → ∀ i, B i} (h : Threads P F) (i) : Threads P (fun a => F a i) :=
  ⟨h.lifts.apply i, fun _ ht => (h.arc ht).apply i⟩

theorem matrix {m n : Type} {F : A → Matrix m n B} (h : ∀ i j, Threads P (fun a => F a i j)) :
    Threads P F :=
  ⟨.matrix fun i j => (h i j).lifts, fun _ ht i j => (h i j).arc ht⟩

theorem entry {m n : Type} {F : A → Matrix m n B} (h : Threads P F) (i j) :
    Threads P (fun a => F a i j) :=
  ⟨h.lifts.entry i j, fun _ ht => (h.arc ht).entry i j⟩

theorem ofK {F : A → K} (h : Threads P F) : Threads P (fun a => (F a : KC)) :=
  ⟨h.lifts.ofK, fun _ ht => (h.arc ht).ofK⟩

theorem re {F : A → KC} (h : Threads P F) : Threads P (fun a => (F a).re) :=
  ⟨h.lifts.re, fun _ ht => (h.arc ht).re⟩

theorem im {F : A → KC} (h : Threads P F) : Threads P (fun a => (F a).im) :=
  ⟨h.lifts.im, fun _ ht => (h.arc ht).im⟩

section

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B] [AddCommGroup B'] [RepsGroup B B']
variable {F G : A → B}

theorem add (h : Threads P F) (g : Threads P G) : Threads P (fun a => F a + G a) :=
  ⟨h.lifts.add g.lifts, fun _ ht => (h.arc ht).add (g.arc ht)⟩

theorem sub (h : Threads P F) (g : Threads P G) : Threads P (fun a => F a - G a) :=
  ⟨h.lifts.sub g.lifts, fun _ ht => (h.arc ht).sub (g.arc ht)⟩

theorem neg (h : Threads P F) : Threads P (fun a => -F a) :=
  ⟨h.lifts.neg, fun _ ht => (h.arc ht).neg⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → A → B} (h : ∀ i ∈ s, Threads P (f i)) :
    Threads P (fun a => ∑ i ∈ s, f i a) :=
  ⟨.sum fun i hi => (h i hi).lifts, fun _ ht => .sum fun i hi => (h i hi).arc ht⟩

end

variable [Ring B] [Module K B] [Prices B] [Cart B]

theorem smul [AddCommGroup C] [Module K C] [Prices C] [Cart C] [Module B C]
    [IsScalarTower K B C] [SMulCommClass K B C] [SMul B' C'] [RepsSMul B B' C C']
    {F : A → B} {G : A → C} (h : Threads P F) (g : Threads P G) :
    Threads P (fun a => F a • G a) :=
  ⟨h.lifts.smul g.lifts, fun _ ht => (h.arc ht).smul' (g.arc ht)⟩

theorem mul [IsScalarTower K B B] [SMulCommClass K B B] [Mul B'] [RepsMul B B']
    {F G : A → B} (h : Threads P F) (g : Threads P G) :
    Threads P (fun a => F a * G a) :=
  ⟨h.lifts.mul g.lifts, fun _ ht => (h.arc ht).mul (g.arc ht)⟩

end Threads

theorem Woven.toX {F : Pos → B} (h : Woven f R u F) :
    WovenX f R u T (fun a : X × Pos => F a.2) :=
  ⟨h.lifts.comp (.snd .id) (Set.mapsTo_univ ..), fun _ ht => h.arc ht.probe⟩

/-! ### Packet description -/

open Set

/-- Coordinates in the same packet, including the sharp spacetime motion. -/
structure Near (f : K → Wing K) (R u : ℝ) (p q : Pos) : Prop where
  v : High R (q.1 - p.1)
  lam : High u (q.2.1 - p.2.1)
  a : High (R / 2) (q.2.2 - p.2.2)
  x : High R (center f q - center f p)

/-- The packet of a position. -/
def packet (f : K → Wing K) (R u : ℝ) (p : Pos) : Set Pos := {q | Near f R u p q}

namespace Near

variable {p q r : Pos}

theorem mono (h : Near f R₁ u₁ p q) (hR : R ≤ R₁) (hu : u ≤ u₁) : Near f R u p q :=
  ⟨h.v.mono hR, h.lam.mono hu, h.a.mono (by gcongr), h.x.mono hR⟩

theorem refl (p : Pos) : Near f R u p p := by
  constructor <;> rw [sub_self] <;> exact .zero

theorem symm (h : Near f R u p q) : Near f R u q p :=
  ⟨h.v.sub_symm, h.lam.sub_symm, h.a.sub_symm, h.x.sub_symm⟩

theorem trans (h : Near f R u p q) (g : Near f R u q r) : Near f R u p r :=
  ⟨g.v.sub_trans h.v, g.lam.sub_trans h.lam, g.a.sub_trans h.a, g.x.sub_trans h.x⟩

theorem eq_packet (h : Near f R u p q) : packet f R u p = packet f R u q :=
  Set.ext fun _ => ⟨fun g => h.symm.trans g, fun g => h.trans g⟩

end Near

theorem Probe.near {γ} (h : Probe f R u γ) {t} (ht : t ∈ delta) :
    Near f R u (γ 0) (γ t) :=
  ⟨h.v ht, h.lam ht, h.a ht, h.x ht⟩

theorem probe_of_packet {γ} (a : Arc γ) {p} (h : MapsTo γ delta (packet f R u p)) :
    Probe f R u γ :=
  have i : Near f R u p (γ 0) := h (show (0 : K) ∈ delta from High.zero)
  have n {t} (ht : t ∈ delta) := i.symm.trans (show Near f R u p (γ t) from h ht)
  ⟨a, fun _ ht => (n ht).v, fun _ ht => (n ht).lam, fun _ ht => (n ht).a, fun _ ht => (n ht).x⟩

theorem Woven.hol {F : Pos → B} (h : Woven f R u F) (p) : Hol F (packet f R u p) :=
  fun _ a g => h.arc (probe_of_packet a g)

variable {Y Y' : Type} [AddCommGroup Y] [Prices Y] [PriceGroup Y] [Arcs Y]

theorem probeX_of_packet {γ : K → Y × Pos} (a : Arc γ) {p x}
    (h : MapsTo γ delta (disc T x ×ˢ packet f R u p)) : ProbeX f R u T γ := by
  refine ⟨a, fun t ht => ?_, probe_of_packet a.snd (p := p) fun _ ht => (h ht).2⟩
  have i {s} (hs : s ∈ delta) : High T ((γ s).1 - x) := (h hs).1
  exact (i ht).sub_trans (i High.zero).sub_symm

variable [Reps Y Y']

theorem WovenX.hol {F : Y × Pos → B} (h : WovenX f R u T F) (x p) :
    Hol F (disc T x ×ˢ packet f R u p) :=
  fun _ a g => h.arc (probeX_of_packet a g)

theorem WovenX.slice {F : Y × Pos → B} (h : WovenX f R u T F) (x : Y) :
    Woven f R u (fun p => F (x, p)) := by
  refine ⟨h.lifts.comp (.pair (.const x) .id) (mapsTo_univ ..), fun γ g => h.arc ?_⟩
  refine ⟨Arc.pair (.const x) g.arc, fun _ _ => ?_, g⟩
  dsimp
  rw [sub_self]
  exact .zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon
