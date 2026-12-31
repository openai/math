module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Rule

/-!
# Ruling geometry and admission calculus

API (assembly contract `ChartTheory`). See `K.DSL.Chart` for the
charts, `K.DSL.Rule` for moves, `K.DSL.Core` for grammars;
compare ADS bchirp, breact.

Main uses:

* A width test for a terminal grammar. See `Broad.theory`.
* Analytical tools on charts and moves.
* Inserting fields in grammars by working **on a chart**.
  In particular we can differentiate with respect to the launch or
  ruling coordinates; we can work also in the slope frame; we
  have a Taylor theorem for little shifts. The latter is used for
  the Taylor expansions of breact (including translating between
  patch and core coordinates).
* Geometry probes (e.g., to apply cutoff functions).

Guide:

* `Chart.Vision`, `Warp.Vision`: tools available for charts and warps
  given `Quality`. In both cases we include results in snapshots at
  fixed spectator (e.g., regularity); other tools include width and deck.
* `Palette.Vision`: tools given `Palette.Quality`. Velocity calculation,
  edge normality and formula, etc.
* For admission we have `Allows P` (abbreviation of
  `Chart.Admits` for ground fields) and `Admits V` for sheets.
  Given a basis ring `P` and crew `V`, with the palette
  `Installed` in `P`, the `Palette.Access`, `Palette.Path` tools
  are available.
* It's the **affine** chart used for those predicates. But
  we also have change-of-coordinates functions
  `Palette.unbend`, `Palette.bend` acting on fields.
  See e.g. `Path.diff_slope`. For widths where many motions
  are iterated along a ruling it's important to be able to stay in
  one frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Hull

section
variable [Zoom]
variable {α β σ ρ : Type} {ι : α → Type}

local notation "Spec" => (ρ → K)

/-- Seen at some marker level. -/
def Visible (x : K) : Prop := ∃ n, flare n x ≠ 0

namespace Chart

/-- Snapshot estimates. -/
structure Rich (w η : ℝ) (c : Chart K) : Prop extends c.Legal where
  /- Avoid field name collisions with Legal. -/
  pos : UniformZ w c.pos
  back (j) : UniformZ w (c.back j)
  share_reg (j) : UniformZ w (c.share j)
  light_reg : UniformZ w c.light
  pad_reg : UniformZ w c.pad
  dif_pos {a} : 0 < c.light a → ∀ {h}, Price 0 h → Price (-η) (difZ c.pos a h)
  dif_back {x j} : 0 < c.pad x → 0 < c.share j x →
    ∀ {h}, Price 0 h → Price (-η) (difZ (c.back j) x h)
  inv_pos {a} : 0 < c.light a → ∀ h, c.inverse (c.pos a) (difZ c.pos a h) = h
  pos_inv {a} : 0 < c.light a → ∀ h, difZ c.pos a (c.inverse (c.pos a) h) = h

variable (c : (ρ → K) → Chart K)

/-- Lifting positions. -/
def embark (z : Spec × Coord K) : Spec × K4 := (z.1, (c z.1).pos z.2)

def land (j : Branch) (z : Spec × K4) : Spec × Coord K :=
  (z.1, (c z.1).back j z.2)

def ascend (n : ℕ) (f : Spec × K4 → KC) : Spec × Coord K → KC :=
  fun z => (c z.1).pull n (fun x => f (z.1, x)) z.2

def descend (n : ℕ) (Y : Spec × Coord K → KC) : Spec × K4 → KC :=
  fun z => (c z.1).push n (fun a => Y (z.1, a)) z.2

/-- Joint tools. -/
structure Vision (w η : ℝ) (c : Spec → Chart K) : Prop where
  rich (v) : Rich w η (c v)
  embark : UniformZ w (Chart.embark c)
  land (j) : UniformZ w (Chart.land c j)
  maps_embark {r} : w ≤ r → ∀ {v a}, Visible ((c v).light a) →
    Set.MapsTo (Chart.embark c) (disc (r + η) (v, a)) (disc r (Chart.embark c (v, a)))
  maps_land {r} : w ≤ r → ∀ {v x j}, Visible ((c v).pad x) → Visible ((c v).share j x) →
    Set.MapsTo (Chart.land c j) (disc (r + η) (v, x)) (disc r (Chart.land c j (v, x)))
  ascend {r f} : w ≤ r → UniformZ r f → ∀ n, UniformZ (r + η) (ascend c n f)
  descend {r Y} : w ≤ r →
    Lifts Y →
    (∀ ⦃v a⦄, Visible ((c v).light a) → Hol Y (disc r (v, a))) →
    (∀ ⦃v a b⦄, Visible ((c v).light a) → (c v).Same a b → Y (v, a) = Y (v, b)) →
    ∀ n, UniformZ (r + η) (descend c n Y)

end Chart

namespace Warp

theorem Legal.unbend_bend {c w} (h : Legal c w) (a) : w.unbend (w.bend a) = a := by
  rcases a with ⟨l, s⟩
  simp only [unbend, bend, h.aff_slope]

theorem Legal.bend_unbend {c w} (h : Legal c w) (a) : w.bend (w.unbend a) = a := by
  rcases a with ⟨l, s⟩
  simp only [unbend, bend, h.slope_aff]

structure Rich (w cost : ℝ) (c : Chart K) (p : Warp K) : Prop extends Legal c p where
  slope : UniformZ w p.slope
  aff : UniformZ w p.aff
  g : UniformZ w p.g
  limit (side) : UniformZ w (p.limit side)
  sec_slope (l s t) : Price (-w) ((p.slope (l, s) - p.slope (l, t)) / (s - t))
  sec_aff (l y z) : Price (-w) ((p.aff (l, y) - p.aff (l, z)) / (y - z))
  sec_g (l y z) : Price 0 ((p.g (l, y) - p.g (l, z)) / (y - z))
  sec_g_inv (l y z) : Price (-cost) ((y - z) / (p.g (l, y) - p.g (l, z)))
  strictMono_aff (l) : StrictMono (fun y => p.aff (l, y))
  stretch_pos (a) : 0 < p.stretch a
  low_stretch (a) : Low w (p.stretch a)
  price_stretch (a) : Price (-w) (p.stretch a)
  slope_dif (a) : difZ p.slope a (0, 1) = (p.stretch (p.bend a))⁻¹
  gSlope_pos (a) : 0 < p.gSlope a
  low_gSlope (a) : Low cost (p.gSlope a)
  price_gSlope (a) : Price 0 (p.gSlope a)

def bendAt (p : Spec → Warp K) (z : Spec × Coord K) : Spec × Coord K :=
  (z.1, (p z.1).bend z.2)

def unbendAt (p : Spec → Warp K) (z : Spec × Coord K) : Spec × Coord K :=
  (z.1, (p z.1).unbend z.2)

structure Vision (w cost : ℝ) (c : Spec → Chart K) (p : Spec → Warp K) : Prop where
  rich (v) : Rich w cost (c v) (p v)
  bend : UniformZ w (bendAt p)
  unbend : UniformZ w (unbendAt p)
  maps_bend {r} : 0 ≤ r → ∀ z, Set.MapsTo (bendAt p) (disc (r+w) z) (disc r (bendAt p z))
  maps_unbend {r} : 0 ≤ r → ∀ z,
    Set.MapsTo (unbendAt p) (disc (r+w) z) (disc r (unbendAt p z))
  stretch : UniformZ w (fun z : Spec × Coord K => (p z.1).stretch z.2)
  gSlope : UniformZ w (fun z : Spec × Coord K => (p z.1).gSlope z.2)

end Warp

abbrev Coat (β ρ : Type) := β → (ρ → K) × Coord K → KC
abbrev InkOn (β : Type) (ι : α → Type) (ρ : Type) :=
  β → Clocks ι × (ρ → K) × Coord K → KC

namespace Palette

variable (p : Palette β ρ)

def paint (n : ℕ) (f : Sheet β ι ρ) : InkOn β ι ρ :=
  fun b z => (p.chart b z.2.1).pull n (fun x => f b (z.1, z.2.1, x)) z.2.2

def push (n : ℕ) (Y : Coat β ρ) : Ground β ρ :=
  fun b z => (p.chart b z.1).push n (fun a => Y b (z.1, a)) z.2

def stamp (n : ℕ) (Y : InkOn β ι ρ) : Sheet β ι ρ :=
  fun b z => (p.chart b z.2.1).push n (fun a => Y b (z.1, z.2.1, a)) z.2.2

/-- Evaluate a field in slope coordinates on the affine chart. -/
def bend (Y : InkOn β ι ρ) : InkOn β ι ρ :=
  fun b z => Y b (z.1, z.2.1, (p.warp b z.2.1).bend z.2.2)

/-- Evaluate an affine-chart field in slope coordinates. -/
def unbend (Y : InkOn β ι ρ) : InkOn β ι ρ :=
  fun b z => Y b (z.1, z.2.1, (p.warp b z.2.1).unbend z.2.2)

structure Vision (w η cost : ℝ) (p : Palette β ρ) : Prop where
  chart (b) : Chart.Vision w η (p.chart b)
  warp (b) : Warp.Vision w cost (p.chart b) (p.warp b)
  deck_stretch {b v a a'} : (p.chart b v).Same a a' →
    (p.warp b v).stretch ((p.warp b v).bend a) =
      (p.warp b v).stretch ((p.warp b v).bend a')
  deck_gSlope {b v a a'} : (p.chart b v).Same a a' →
    (p.warp b v).gSlope ((p.warp b v).bend a) =
      (p.warp b v).gSlope ((p.warp b v).bend a')
  velocity_pos {b v a} : 0 < (p.chart b v).light a →
    p.velocity b v ((p.chart b v).pos a) = (p.rule b v).speed a
  velocity_dif {b v a} : 0 < (p.chart b v).light a →
    let c := p.chart b v; let r := p.warp b v
    difZ (fun y => c.pos (r.unbend (a.1, y))) (r.slope a) 1 =
      p.velocity b v (c.pos a)
  velocity_lifts (b) : Lifts (Function.uncurry (p.velocity b))
  velocity_price {b v x} : 0 < (p.chart b v).pad x →
    Price (-(η+w)) (p.velocity b v x)
  velocity_hol {b v x} : Visible ((p.chart b v).pad x) →
    Hol (Function.uncurry (p.velocity b)) (disc (η+4*w) (v, x))

  move_pos {b v a} : 0 < (p.chart b v).light a → ∀ m : Move, ∀ f,
    m.op (p.rule b v) f ((p.chart b v).pos a) =
      flare m.root ((p.chart b v).light a) * m.onChart (p.rule b v) f a

  normal_act {m} : Move.Legal p.band m → IsNormal (p.act m)
  normal_edge {δ : Type} {κ : δ → Type} [Finite δ] [∀ a, Finite (κ a)]
    {op} : op ∈ p.edges (ι := κ) → IsNormal op
  normal_pull (n) : IsNormal (p.pull n)
  normal_push (n) : IsNormal (p.push n)
  normal_paint {δ : Type} {κ : δ → Type} [Finite δ] [∀ a, Finite (κ a)]
    (n) : IsNormal (p.paint (ι := κ) n)
  normal_stamp {δ : Type} {κ : δ → Type} [Finite δ] [∀ a, Finite (κ a)]
    (n) : IsNormal (p.stamp (ι := κ) n)
  normal_bend {δ : Type} {κ : δ → Type} [Finite δ] [∀ a, Finite (κ a)] :
    IsNormal (p.bend (ι := κ))
  normal_unbend {δ : Type} {κ : δ → Type} [Finite δ] [∀ a, Finite (κ a)] :
    IsNormal (p.unbend (ι := κ))

  installed_uniform {W r : ℝ} : 0 ≤ W → W + η + 8*w ≤ r →
    p.Installed W (fun f => ∀ b, UniformZ r (f b))

/-! ## Admission -/

/-- Markers in the basis. -/
def Marked (P : Ground β ρ → Prop) : Prop :=
  ∀ n, P (fun b z => flare n ((p.chart b z.1).pad z.2))

/-- Basic witnesses for admission. -/
def Shows (P : Ground β ρ → Prop) (Y : Coat β ρ) : Prop :=
  (∀ n, P (p.push n Y)) ∧
    ∀ ⦃b v a a'⦄, Visible ((p.chart b v).light a) →
      (p.chart b v).Same a a' → Y b (v, a) = Y b (v, a')

def ShowsInk (V : Sheet β ι ρ → Prop) (Y : InkOn β ι ρ) : Prop :=
  (∀ n, V (p.stamp n Y)) ∧
    ∀ ⦃b v a a'⦄, Visible ((p.chart b v).light a) →
      (p.chart b v).Same a a' → ∀ θ, Y b (θ, v, a) = Y b (θ, v, a')

structure Nudge (P : Ground β ρ → Prop) (s : ℝ)
    (d : β → Spec × Coord K → Coord K) : Prop where
  price {b v a} : Visible ((p.chart b v).light a) → Price s (d b (v, a))
  fst (i) : p.Allows P (fun b z => ((d b z).1 i : KC))
  snd : p.Allows P (fun b z => ((d b z).2 : KC))

/-- Tools for admission to a basis ring. -/
structure Access (P : Ground β ρ → Prop) : Prop where
  marked : p.Marked P
  shows {Y} : p.Allows P Y ↔ p.Shows P Y
  stable : Stable (fun Y => Good Y ∧ p.Allows P Y)
  diff {Y} : p.Allows P Y → ∀ h, p.Allows P (fun b z =>
    difZ (fun a => Y b (z.1, a)) z.2 h)
  shape {W f} : 0 ≤ W → Band W (p.Allows P) f →
    ∀ {χ : K → KC}, UniformZ W χ → p.Allows P (fun b z => χ (f b z))
  velocity (n i) : P (fun b z =>
    flare n ((p.chart b z.1).pad z.2) * (p.velocity b z.1 z.2 i : KC))
  shift {r s d Y} : r < s → p.Nudge P s d → p.Allows P Y → Good Y →
    (∀ ⦃b v a⦄, Visible ((p.chart b v).light a) →
      Hol (fun a => Y b (v, a)) (disc r a)) →
    p.Allows P (fun b z => Y b (z.1, z.2 + d b z))

/-- Tools for admission to a crew. -/
structure Path (P : Ground β ρ → Prop) (V : Sheet β ι ρ → Prop) : Prop where
  shows {Y} : p.Admits V Y ↔ p.ShowsInk V Y
  stable : Stable (fun Y => Good Y ∧ p.Admits V Y)
  mul {c Y} : p.Allows P c → p.Admits V Y →
    p.Admits V (fun b z => c b z.2 * Y b z)
  diff {Y} : p.Admits V Y → ∀ h, p.Admits V (fun b z =>
    difZ (fun a => Y b (z.1, z.2.1, a)) z.2.2 h)
  diff_slope {Y} : p.Admits V (p.bend Y) → ∀ h, p.Admits V (p.bend (fun b z =>
    difZ (fun a => Y b (z.1, z.2.1, a)) z.2.2 h))
  shift {r s d Y} : r < s → p.Nudge P s d → p.Admits V Y → Good Y →
    (∀ ⦃b v a⦄, Visible ((p.chart b v).light a) →
      ∀ θ, Hol (fun a => Y b (θ, v, a)) (disc r a)) →
    p.Admits V (fun b z => Y b (z.1, z.2.1, z.2.2 + d b z.2))

end Palette

/-! ## Terminal width criterion -/

variable {C : Type}

/-- Conditions on the palettes for the `Broad` width test.
Putting all fees except `η` equal to `b` here for simplicity. -/
structure Broad.Ready (R b η : ℝ) (p : C → Palette β ρ) : Prop where
  nonneg : 0 ≤ η
  le : η ≤ b
  budget : 16*b ≤ R
  quality (i) : (p i).Quality b η b
  band (i) : (p i).band ≤ b

end

local macro "∀base " b:ident r:ident ", " t:term : term =>
  `(∀ {$b $r : Type} [Finite $r], $t)
local macro "∀site " b:ident i:ident r:ident ", " t:term : term =>
  `(∀ {$b α $r : Type} {$i : α → Type} [Finite α] [∀ a, Finite ($i a)] [Finite $r], $t)

class ChartTheory : Prop where
  visible_iff : ∀ [Zoom] {x}, Visible x ↔ ∃ c : ℝ, 0 < c ∧ K.real c ≤ x
  flare_one : ∀ [Zoom] {x n}, 1 ≤ 2^(n : ℕ) * x → flare n x = 1
  flare_nonzero : ∀ [Zoom] {x n}, flare n x ≠ 0 → 1 < 2^(n+1) * x
  flare_price : ∀ [Zoom] (n x), Price 0 (flare n x)
  flare_uniform : ∀ [Zoom] (n), UniformZ 0 (flare n)

  chartVision : ∀ [Zoom] {ρ : Type} [Finite ρ] {w η} {c : (ρ → K) → Chart K},
    Chart.Quality w η c → 0 ≤ w → 0 ≤ η → Chart.Vision w η c
  warpVision : ∀ [Zoom] {ρ : Type} [Finite ρ] {w cost} {c : (ρ → K) → Chart K} {p},
    Warp.Quality w cost c p → 0 ≤ w → 0 ≤ cost → Warp.Vision w cost c p
  vision : ∀ [Zoom], ∀base β ρ, ∀ {w η cost} {p : Palette β ρ},
    p.Quality w η cost → p.Vision w η cost

  apply_band : ∀ [Zoom] {β X R : Type}
    [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
    {W} {P : (β → X → KC) → Prop} {f} {χ : K → KC},
    Band W P f → Stable P → 0 ≤ W → UniformZ W χ →
      P (fun b z => χ (f b z))

  access : ∀ [Zoom], ∀base β ρ, ∀ {w η cost W} {p : Palette β ρ} {P},
    p.Quality w η cost → BasisSet P → p.Installed W P → p.Access P
  path : ∀ [Zoom], ∀site β ι ρ, ∀ {w η cost W} {p : Palette β ρ} {P}
    {V : Sheet β ι ρ → Prop},
    p.Quality w η cost → BasisSet P → p.Installed W P →
    Crew P V → p.Path P V

  /-- Agreement spreads into a disc if all fields there are analytic. -/
  spread : ∀ [Zoom], ∀site β ι ρ,
    ∀ {P : Sheet β ι ρ → Prop} {a b x} {r},
    Agree P a b x →
    (∀ ⦃f⦄, P f → ∀ i, P (Sheet.dx i f)) →
    (∀ ⦃f⦄, P f → ∀ θ,
      Hol (fun y => f a.1 (θ, a.2, y)) (disc r x) ∧
      Hol (fun y => f b.1 (θ, b.2, y)) (disc r x)) →
    ∀ ⦃y⦄, y ∈ disc r x → Agree P a b y

  theory : ∀ [Zoom], ∀base β ρ,
    ∀ {σ C : Type} [LinearOrder C] [Finite C] {R b η} {p : C → Palette β ρ}
      {D : Set (MI σ)},
    Broad.Ready R b η p → MI.Down D → ∀ N,
    GroundTheory D p (fun t : Ticket C N => fun _ => Broad R η p t)

export ChartTheory (visible_iff flare_one flare_nonzero flare_price flare_uniform)

namespace Chart.Quality
export ChartTheory (chartVision)
end Chart.Quality
namespace Warp.Quality
export ChartTheory (warpVision)
end Warp.Quality
namespace Palette.Quality
export ChartTheory (vision access path)
end Palette.Quality
namespace Band
export ChartTheory (apply_band)
end Band
namespace Agree
export ChartTheory (spread)
end Agree
namespace Broad
export ChartTheory (theory)
end Broad

variable [Zoom] [ChartTheory]

theorem Visible.pos {x} (h : Visible x) : 0 < x := by
  obtain ⟨n, hn⟩ := h
  by_contra! le
  exact ((flare_nonzero hn).trans_le
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) le)).not_ge zero_le_one

theorem flare_next {n x} (h : flare n x ≠ 0) : flare (n+1) x = 1 :=
  flare_one (flare_nonzero h).le

namespace Broad

variable {C : Type} [LinearOrder C] [Finite C] {β ρ : Type} [Finite ρ] {N : ℕ}

theorem Ready.mem {R b η} {p : C → Palette β ρ} (h : Ready R b η p) (t : Ticket C N)
    {f : Ground β ρ} (hf : ∀ j, UniformZ (R-η) (f j)) : Broad R η p t f := by
  have hr : b ≤ R-η := by linarith [h.budget, h.le, h.nonneg]
  have hw : (R-η)+η ≤ t.rate R η := by
    rw [sub_add_cancel, Ticket.rate]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) h.nonneg) (by positivity))
  constructor
  · intro j
    refine ⟨(hf j).lifts, fun z _ ha hm => (hf j).hol z ha (fun _ ht => ?_)⟩
    exact disc_anti (by linarith [h.nonneg]) (hm ht)
  · intro i _ n j
    have hg := ((h.quality i).vision.chart j).ascend hr (hf j) n
    exact ⟨hg.lifts, fun z _ ha hm => hg.hol z ha (fun _ ht => disc_anti hw (hm ht))⟩

end Broad

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL
