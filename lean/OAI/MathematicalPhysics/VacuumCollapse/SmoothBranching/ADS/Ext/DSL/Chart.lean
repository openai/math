module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore

/-!
# Ruling charts for effective kernels

The exterior uses weakly conormal effective kernels (cf. ADS bchirp,
"Integration along rulings"). Their motion will be described using
cylinders of rulings, with coordinates (launch, time on ruling).
In a warped chart we will also have a slope coordinate and a further
coordinate for the chirp signature.

Here is the vocabulary for the charts.

* We always work on whole spaces, e.g. launch ∈ `K³`, time ∈ `K`.
  The valid part of the chart needn't be that large. Think of the
  cylinder sitting inside these coordinates, with a function giving
  the **light** level. The positive part of the cylinder lies over
  a patch of spacetime (with corresponding light level called **pad**).
* There are deck conditions rather than strict uniqueness of
  coordinates (e.g., there could be ambiguity in longitude). They
  let us use branches of inverses for arguments about liftability
  but do intrinsic calculations without, say, bringing a cutoff in
  longitude into a symmetry argument.
* The cutoff `flare n` applied to light or pad provides markers.
  A function pushed into spacetime or pulled onto the cylinder will
  usually have such a marker factor on the output side. We can use
  arbitrarily wide markers; when `flare n` is nonzero, the next is 1.
* Quality requirements allow extra joint variables `v`, the
  **spectators**. Thus we really have charts on each spacetime slice.
  There is a budget `η` for changing coordinate frames. Roughly,
  the Jacobians and their inverses can have entries down to price `-η`.
* Always: **positive** orientation for slope relative to ruling time.
  Charts can of course be chosen in different orientations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

abbrev Launch (A : Type) := Fin 3 → A
abbrev Coord (A : Type) := Launch A × A

/-- A little fixed supply of inverse branches. -/
abbrev Branch := Fin 16

/-- Ruling chart. -/
structure Chart (A : Type) where
  /-- Spacetime position. -/
  pos : Coord A → (Fin 4 → A)
  /-- Branches of inverses. -/
  back : Branch → (Fin 4 → A) → Coord A
  /-- A partition of unity on the patch. -/
  share : Branch → (Fin 4 → A) → A
  /-- Light, on the cylinder. -/
  light : Coord A → A
  /-- Pad, in spacetime. -/
  pad : (Fin 4 → A) → A

/-- Additional fields for warp. Except for `slope` itself,
the arguments here are in **slope coordinates**. -/
structure Warp (A : Type) where
  /-- Slope coordinate at ruling ("affine") coordinate. -/
  slope : Coord A → A
  /-- Ruling ("affine") coordinate at slope coordinate. -/
  aff : Coord A → A
  /-- Further coordinate in the signature, as a function of slope. -/
  g : Coord A → A
  /-- Guard for movements to larger slopes. -/
  plus : Coord A → A
  /-- Guard for movements to smaller slopes. -/
  minus : Coord A → A

/-- Change from affine to slope coordinates. -/
def Warp.bend {A : Type} (p : Warp A) (a : Coord A) : Coord A := (a.1, p.slope a)

/-- Change from slope to affine coordinates. -/
def Warp.unbend {A : Type} (p : Warp A) (a : Coord A) : Coord A := (a.1, p.aff a)

variable [Zoom]

/-- Standard marker, applied to light or pad. -/
def flare (n : ℕ) (x : K) : KC :=
  (K.smoothTransition (2 ^ (n + 1) * x - 1) : K)

namespace Chart

/-- Two chart points over the same spacetime point. -/
structure Same (c : Chart K) (a b : Coord K) : Prop where
  left : 0 < c.light a
  right : 0 < c.light b
  pos : c.pos a = c.pos b

theorem Same.symm {c : Chart K} {a b : Coord K} (h : c.Same a b) : c.Same b a :=
  ⟨h.right, h.left, h.pos.symm⟩

/-- Structural chart conditions. Positive light marks valid lifts.
The branches over the pad with nonzero share give such lifts.
Along duplicate lifts the light pattern and the valid positions
continue to agree. Position derivatives computed in the two
frames agree as well. -/
structure Legal (c : Chart K) : Prop where
  light (a) : c.light a ∈ Set.Icc 0 1
  pad (x) : c.pad x ∈ Set.Icc 0 1
  share (j x) : c.share j x ∈ Set.Icc 0 1

  sum_share {x} : 0 < c.pad x → ∑ j, c.share j x = 1
  pad_at {a} : 0 < c.light a → c.pad (c.pos a) = c.light a
  pos_back {j x} : 0 < c.pad x → 0 < c.share j x → c.pos (c.back j x) = x
  light_back {j x} : 0 < c.pad x → 0 < c.share j x → c.light (c.back j x) = c.pad x

  deck_snd {a b} : c.Same a b → a.2 = b.2
  deck_light {a b} : c.Same a b → ∀ s, c.light (a.1, s) = c.light (b.1, s)
  deck_pos {a b} : c.Same a b →
    ∀ {s}, 0 < c.light (a.1, s) → c.pos (a.1, s) = c.pos (b.1, s)
  deck_dif {a b} : c.Same a b → difZ c.pos a = difZ c.pos b

/-- Quality of a family of charts (the parameter here is the Cartesian
spectator variable, not e.g. an arbitrary index of scenarios). -/
structure Quality {ρ : Type} (w η : ℝ) (c : (ρ → K) → Chart K) : Prop where
  legal (v) : (c v).Legal
  pos : UniformZ w (fun z : (ρ → K) × Coord K => (c z.1).pos z.2)
  back (j) : UniformZ w (fun z : (ρ → K) × K4 => (c z.1).back j z.2)
  share (j) : UniformZ w (fun z : (ρ → K) × K4 => (c z.1).share j z.2)
  light : UniformZ w (fun z : (ρ → K) × Coord K => (c z.1).light z.2)
  pad : UniformZ w (fun z : (ρ → K) × K4 => (c z.1).pad z.2)
  dif_pos {v a} : 0 < (c v).light a → ∀ {h}, Price 0 h →
    Price (-η) (difZ (fun z : (ρ → K) × Coord K => (c z.1).pos z.2) (v, a) h)
  dif_back {v j x} : 0 < (c v).pad x → 0 < (c v).share j x → ∀ {h}, Price 0 h →
    Price (-η) (difZ (fun z : (ρ → K) × K4 => (c z.1).back j z.2) (v, x) h)

/-- Averaged inverse differential at a spacetime position. -/
def inverse (c : Chart K) (x h : K4) : Coord K :=
  ∑ j, c.share j x • difZ (c.back j) x h

/-- Pull a field onto the chart. -/
def pull (c : Chart K) (n : ℕ) (F : K4 → KC) (a : Coord K) : KC :=
  flare n (c.light a) * F (c.pos a)

/-- Push a field to spacetime, using the inverse branches. -/
def push (c : Chart K) (n : ℕ) (Y : Coord K → KC) (x : K4) : KC :=
  flare n (c.pad x) * ∑ j, (c.share j x : KC) * Y (c.back j x)

end Chart

namespace Warp

/-- Structural warp conditions. Guard orientation: for example,
on moving into larger slopes we'll want a marker of `plus` on the
right endpoint. -/
structure Legal (c : Chart K) (p : Warp K) : Prop where
  slope_aff (l y) : p.slope (l, p.aff (l, y)) = y
  aff_slope (l s) : p.aff (l, p.slope (l, s)) = s
  strictMono_slope (l) : StrictMono (fun s => p.slope (l, s))
  strictMono_g (l) : StrictMono (fun y => p.g (l, y))
  plus (a) : p.plus a ∈ Set.Icc 0 1
  minus (a) : p.minus a ∈ Set.Icc 0 1
  antitone_plus (l) : Antitone (fun y => p.plus (l, y))
  monotone_minus (l) : Monotone (fun y => p.minus (l, y))
  deck_slope {a b} : c.Same a b → p.slope a = p.slope b
  deck_g {a b} : c.Same a b → p.g (p.bend a) = p.g (p.bend b)
  deck_plus {a b} : c.Same a b → p.plus (p.bend a) = p.plus (p.bend b)
  deck_minus {a b} : c.Same a b → p.minus (p.bend a) = p.minus (p.bend b)

/-- Quality of a family of warps. To be used together with
`Chart.Quality`. The slope and its inverse have derivative bounds
at the width budget; `cost` is the distortion fee allowed for `g`,
which enters differently e.g. in the chirp bandwidths. -/
structure Quality {ρ : Type} (w cost : ℝ) (c : (ρ → K) → Chart K) (p : (ρ → K) → Warp K) :
    Prop where
  legal (v) : (p v).Legal (c v)
  slope : UniformZ w (fun z : (ρ → K) × Coord K => (p z.1).slope z.2)
  aff : UniformZ w (fun z : (ρ → K) × Coord K => (p z.1).aff z.2)
  g : UniformZ w (fun z : (ρ → K) × Coord K => (p z.1).g z.2)
  plus : UniformZ w (fun z : (ρ → K) × Coord K => (p z.1).plus z.2)
  minus : UniformZ w (fun z : (ρ → K) × Coord K => (p z.1).minus z.2)
  dif_slope (a) : ∀ {h}, Price 0 h →
    Price (-w) (difZ (fun z : (ρ → K) × Coord K => (p z.1).slope z.2) a h)
  dif_aff (a) : ∀ {h}, Price 0 h →
    Price (-w) (difZ (fun z : (ρ → K) × Coord K => (p z.1).aff z.2) a h)
  sec_g (v l y z) : Price 0 (((p v).g (l, y) - (p v).g (l, z)) / (y - z))
  sec_g_inv (v l y z) : Price (-cost) ((y - z) / ((p v).g (l, y) - (p v).g (l, z)))

end Warp

/-! ## Geometry probes

A couple of predicates useful for specifying which geometry
coefficients should be present in a language of kernels.
-/

variable {β V X : Type}

/-- The chart admits `Y` in class `P`: at every marker level, it
agrees with a field in the class. No liftability condition outside.
Typically `V` holds spectators, and `β` an arbitrary index. -/
def Chart.Admits (c : β → V → Chart K) (P : (β → V × K4 → KC) → Prop)
    (Y : β → V × Coord K → KC) : Prop :=
  ∀ n, ∃ f, P f ∧ ∀ b v a, flare n ((c b v).light a) ≠ 0 →
    Y b (v, a) = f b (v, (c b v).pos a)

/-- The value and its phase probes (at a given bandwidth) belong
to a class. Suitable e.g. to get various cutoffs by Fourier methods. -/
structure Band (W : ℝ) (P : (β → X → KC) → Prop) (f : β → X → K) : Prop where
  val : P (fun b x => (f b x : KC))
  phase {ξ : K} : Price (-W) ξ → P (fun b x => KC.phase (ξ * f b x))

/-- Probe criterion with price zero. -/
structure Geo (W : ℝ) (P : (β → X → KC) → Prop) (f : β → X → K) : Prop
    extends Band W P f where
  price (b x) : Price 0 (f b x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL
