module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Core

/-!
# Optical grammars

This is for conormal WKB in the exterior solution (cf. ADS bchirp:
the optical equation, stabilization, rules for edges). Kernels for
averaged optical coefficients are built out of the same ingredients as
those for the averaged Einstein equation. We have the same oscillator
stack and cuts (`Clocks`), and for the weakly conormal operations we can
use a scalar spacetime grammar `G`, as for the Einstein calculation. In
the optical grammar it turns out that we can add angular factors
*only at the very root*.

Namely, angular factors can depend on the observation point (including
the momentum) but not on clocks. In particular they commute with taking
averages. The grammar is obtained simply by tensoring `G` with such
factors. More precisely we do the following.

1. Work globally first, tensoring and taking the closed linear hull.
2. Then zoom in on a region Ω of phase space, and take the uniform
   closure there (`Shade`), also requiring boundedness. This matters
   because outside Ω we may not have the estimates for actual
   convergence e.g. in a Picard iteration.

Thus we don't have to propagate any angular quantities through conormal
edges. We can rely on the *scalar* grammar, e.g. in passing from one
cut to another to resolve sharp rates. A key related point is to use
a simple optical homotopy and specially designed primitives to stay
in this grammar.

The tensoring here preserves dependence on parameters, which can
include continuous spectators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open DSL
open Avg
open OpticK (Phase)
open Raw (PriceOn Above)

variable [Zoom]
variable {β σ α : Type} {ι : α → Type} {ρ : Type}

/-! ## Uniform closure -/

section

variable {X : Type}

/-- Uniform closure with a bound. -/
structure Shade (U : β → Set X) (P : (β → X → KC) → Prop) (f : β → X → KC) : Prop where
  bound : ∃ p, ∀ b, PriceOn (U b) p (f b)
  approx (p : ℝ) : ∃ g, P g ∧ ∀ b, PriceOn (U b) p (f b - g b)

namespace Shade

variable {U : β → Set X} {P P' : (β → X → KC) → Prop} {f : β → X → KC}

theorem subset {V : β → Set X} (hf : Shade U P f) (h : ∀ b, V b ⊆ U b) : Shade V P f where
  bound := hf.bound.imp fun _ h₁ b => (h₁ b).subset (h b)
  approx p := (hf.approx p).imp fun _ hg => ⟨hg.1, fun b => (hg.2 b).subset (h b)⟩

theorem mono (hf : Shade U P f) (h : ∀ g, P g → P' g) : Shade U P' f where
  bound := hf.bound
  approx p := (hf.approx p).imp fun g hg => ⟨h g hg.1, hg.2⟩

theorem of_mem {p : ℝ} (hf : P f) (hb : ∀ b, PriceOn (U b) p (f b)) : Shade U P f where
  bound := ⟨_, hb⟩
  approx _ := ⟨_, hf, fun _ => by rw [sub_self]; exact .zero⟩

/-- Shade is uniformly closed. -/
theorem closed
    (h : ∀ p, ∃ g, Shade U P g ∧ ∀ b, PriceOn (U b) p (f b - g b)) : Shade U P f where
  bound := by
    obtain ⟨g, hg, hb⟩ := h 0
    obtain ⟨p, hp⟩ := hg.bound
    refine ⟨min 0 p, fun b => ?_⟩
    simpa only [sub_add_cancel] using
      ((hb b).mono (min_le_left _ p)).add ((hp b).mono (min_le_right _ _))
  approx p := by
    obtain ⟨g, hg, hb⟩ := h p
    obtain ⟨k, hk, hbk⟩ := hg.approx p
    exact ⟨_, hk, fun b => (hb b).sub_trans (hbk b)⟩

theorem congr {g : β → X → KC} (hf : Shade U P f)
    (he : ∀ b, Set.EqOn (f b) (g b) (U b)) : Shade U P g := by
  refine closed (fun _ => ⟨_, hf, fun b x hx => ?_⟩)
  rw [Pi.sub_apply, he b hx, sub_self]
  exact Price.zero

theorem add {g : β → X → KC} (hf : Shade U P f) (hg : Shade U P g)
    (h : ∀ f g, P f → P g → P (f + g)) : Shade U P (f + g) where
  bound := by
    obtain ⟨p, hp⟩ := hf.bound
    obtain ⟨q, hq⟩ := hg.bound
    exact ⟨min p q, fun b => ((hp b).mono (min_le_left ..)).add ((hq b).mono (min_le_right ..))⟩
  approx p := by
    obtain ⟨f', hf', hu⟩ := hf.approx p
    obtain ⟨g', hg', hv⟩ := hg.approx p
    refine ⟨_, h _ _ hf' hg', fun b => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact (hu b).add (hv b)

theorem mul {g : β → X → KC} {Q : (β → X → KC) → Prop}
    (hf : Shade U P f) (hg : Shade U P' g)
    (h : ∀ f g, P f → P' g → Q (f * g)) : Shade U Q (f * g) := by
  obtain ⟨p, hp⟩ := hf.bound
  obtain ⟨q, hq⟩ := hg.bound
  refine ⟨⟨p + q, fun b _ hx => (hp b _ hx).mul (hq b _ hx)⟩, fun r => ?_⟩
  obtain ⟨f', hf', hu⟩ := hf.approx (max p (r - q))
  obtain ⟨g', hg', hv⟩ := hg.approx (r - p)
  refine ⟨_, h _ _ hf' hg', fun b x hx => ?_⟩
  have hb : Price p (f' b x) := by
    simpa only [Pi.sub_apply, sub_sub_cancel] using
      (hp b _ hx).sub ((hu b _ hx).mono (le_max_left _ _))
  change Price r (f b x * g b x - f' b x * g' b x)
  rw [← sub_add_sub_cancel _ (f' b x * g b x), ← sub_mul, ← mul_sub]
  apply Price.add
  · exact (sub_add_cancel r q) ▸ ((hu b _ hx).mono (le_max_right ..)).mul (hq b _ hx)
  · exact (add_sub_cancel p r) ▸ hb.mul (hv b _ hx)

end Shade

end

/-! ## Coordinates -/

/-- Parameters, arbitrary and continuous. -/
abbrev Panel (β ρ : Type) := β × (ρ → K)

abbrev Screen (ρ : Type) := (ρ → K) × Phase 4

/-- Angular factor. -/
abbrev Backdrop (β ρ : Type) := β → Screen ρ → KC

/-- Optical counterpart of a scalar sheet. -/
abbrev Vista (β : Type) (ι : α → Type) (ρ : Type) := β → Clocks ι × Screen ρ → KC

/-- A predicate on angular factors. -/
abbrev Ether (β ρ : Type) := Backdrop β ρ → Prop

def Backdrop.slice (c : Backdrop β ρ) : Panel β ρ → OH :=
  fun b z => c b.1 (b.2, z)

def Vista.slice (f : Vista β ι ρ) : Panel β ρ → GO ι :=
  fun b p => f b.1 (p.1, b.2, p.2)

def Vista.gather (f : Panel β ρ → GO ι) : Vista β ι ρ :=
  fun b p => f (b, p.2.1) (p.1, p.2.2)

def chamber (Ω : Panel β ρ → Port) (b : β) : Set (Clocks ι × Screen ρ) :=
  {p | p.2.2 ∈ Ω (b, p.2.1)}

def Backdrop.dx (j : Fin 4) (c : Backdrop β ρ) : Backdrop β ρ :=
  fun b p => OpticK.dx (c.slice (b, p.1)) p.2 j

def Backdrop.dp (j : Fin 4) (c : Backdrop β ρ) : Backdrop β ρ :=
  fun b p => OpticK.dp (c.slice (b, p.1)) p.2 j

def Backdrop.momentum (j : Fin 4) : Backdrop β ρ :=
  fun _ p => (p.2.2 j : K)

def Backdrop.showOn (c : Backdrop β ρ) : Vista β ι ρ :=
  fun b p => c b p.2

def record (g : Sheet β ι ρ) : Vista β ι ρ :=
  fun b p => g b (p.1, p.2.1, p.2.2.1)

/-! ## Tensor with an angular algebra -/

section

/-- Simple tensors of an angular factor and a sheet. -/
def atom (A : Ether β ρ) (P : Sheet β ι ρ → Prop) (f : Vista β ι ρ) : Prop :=
  ∃ c g, A c ∧ P g ∧ f = c.showOn * record g

/-- The tensor space, a closed linear hull of vistas. Globally in the phase space. -/
def weave (A : Ether β ρ) (P : Sheet β ι ρ → Prop) : Vista β ι ρ → Prop :=
  Hull (atom A P)

/-- Tensor with closure on `Ω`. -/
def tint (A : Ether β ρ) (P : Sheet β ι ρ → Prop) (Ω : Panel β ρ → Port)
    (f : Panel β ρ → GO ι) : Prop :=
  Shade (chamber Ω) (weave A P) (Vista.gather f)

/-- The optical frame corresponding to a grammar and ether. -/
def frame (A : Ether β ρ) (D : Set (MI σ)) (G : Grammar σ β ι ρ)
    (Ω : Panel β ρ → Port) (w ε : ℝ) : Frame (Panel β ρ) σ (Clocks ι) where
  Ω := Ω
  G n := tint A (G n) Ω
  degrees := D
  w := w
  ε := ε

theorem frame_grade (A : Ether β ρ) (D : Set (MI σ)) (G : Grammar σ β ι ρ)
    (Ω : Panel β ρ → Port) (w ε : ℝ) (n : MI σ) :
    (frame A D G Ω w ε).G n = tint A (G n) Ω := rfl

variable {A : Ether β ρ} {P P' : Sheet β ι ρ → Prop} {Ω : Panel β ρ → Port}

theorem weave.of_atom {f : Vista β ι ρ} (h : atom A P f) (hg : Hull.Good f) :
    weave A P f :=
  Hull.mem h hg

theorem weave.mono {f : Vista β ι ρ} (hf : weave A P f)
    (h : ∀ g, P g → P' g) : weave A P' f :=
  Hull.mono hf fun _ ⟨c, g, hc, hg, e⟩ => ⟨c, g, hc, h _ hg, e⟩

namespace tint

variable {f : Panel β ρ → GO ι}

theorem of_weave {p : ℝ} (hf : weave A P (Vista.gather f)) (hb : ∀ b, Above (Ω b) p (f b)) :
    tint A P Ω f :=
  Shade.of_mem hf fun b x hx => hb (b, x.2.1) (x := (x.1, x.2.2)) hx

theorem mono (hf : tint A P Ω f) (h : ∀ g, P g → P' g) : tint A P' Ω f :=
  Shade.mono hf fun _ hk => hk.mono h

theorem congr {g : Panel β ρ → GO ι} (hf : tint A P Ω f)
    (e : ∀ b, Set.EqOn (f b) (g b) (over (Ω b))) : tint A P Ω g :=
  Shade.congr hf fun b x hx => @e (b, x.2.1) (x.1, x.2.2) hx

theorem subset {Ω' : Panel β ρ → Port} (hf : tint A P Ω f)
    (h : ∀ b, Ω' b ⊆ Ω b) : tint A P Ω' f :=
  Shade.subset hf fun _ _ hx => h _ hx

theorem bound (hf : tint A P Ω f) : ∃ p, ∀ b, Above (Ω b) p (f b) := by
  obtain ⟨p, hp⟩ := Shade.bound hf
  exact ⟨p, fun b x hx => @hp b.1 (x.1, b.2, x.2) hx⟩

theorem approx (hf : tint A P Ω f) (p : ℝ) :
    ∃ k, weave A P k ∧ ∀ b, Above (Ω b) p (f b - k.slice b) := by
  obtain ⟨k, hk, h⟩ := Shade.approx hf p
  exact ⟨k, hk, fun b x hx => @h b.1 (x.1, b.2, x.2) hx⟩

end tint

end

/-! ## Factors and widths

For each factor we have a global analytic width, and also a local width at
frozen parameter and in `Ω`. The latter will govern the width in the
optical averaging calculation.
-/

section

/-- Closure conditions on an ether, including some global width. -/
structure Ether.Fluid (A : Ether β ρ) : Prop where
  one : A 1
  momentum (j : Fin 4) : A (Backdrop.momentum j)
  mul {c d} : A c → A d → A (c * d)
  dx {c} : A c → ∀ j, A (c.dx j)
  dp {c} : A c → ∀ j, A (c.dp j)
  width : ∃ v, ∀ c, A c → ∀ b, UniformZ v (c b)

/-- The local width for angular factors. -/
def Ether.Covers (A : Ether β ρ) (Ω : Panel β ρ → Port) (w : ℝ) : Prop :=
  ∀ c, A c → ∀ b, ∀ z ∈ Ω b, Hol (c.slice b) (disc w z)

/-- Some global width for the grammar. -/
def Broad (D : Set (MI σ)) (G : Grammar σ β ι ρ) : Prop :=
  ∃ v, ∀ n ∈ D, ∀ f, G n f → ∀ b, UniformZ v (f b)

/-- The local width for the grammar. -/
def Roomy (D : Set (MI σ)) (G : Grammar σ β ι ρ) (Ω : Panel β ρ → Port) (w : ℝ) : Prop :=
  ∀ n ∈ D, ∀ f, G n f → ∀ b, ∀ z ∈ Ω b, ∀ θ, Hol (f.slice b) (disc w (θ, z.1))

end

section
variable [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]

def Vista.before (s : Set α) (f : Vista β ι ρ) : Vista β ι ρ :=
  fun b => Clocks.before s (f b)

end

/-! ## Transport between grammars -/

class LucidTheory : Prop where
  /-- Graded closure, regularity etc. on the frame. -/
  master :
    ∀ [Zoom] {σ β α : Type} [LinearOrder α] [Finite α] {ι : α → Type} [∀ a, Finite (ι a)]
      {ρ : Type} [Finite ρ] {A : Ether β ρ} {D : Set (MI σ)} {G : Grammar σ β ι ρ}
      {s : Set α} {Ω : Panel β ρ → Port} {w ε : ℝ},
      A.Fluid → Sound D s G → Broad D G →
      A.Covers Ω w → Roomy D G Ω w → (∀ b, Wide w (Ω b)) →
      0 < ε → ε ≤ w → (frame A D G Ω w ε).Master

  /-- Projection to a slower cut, globally on the phase space. -/
  before_weave :
    ∀ [Zoom] {β α : Type} [LinearOrder α] [Finite α] {ι : α → Type} [∀ a, Finite (ι a)]
      {ρ : Type} [Finite ρ] {A : Ether β ρ} {P P' : Sheet β ι ρ → Prop}
      {s : Set α} {f : Vista β ι ρ},
      weave A P f → (∀ g, P g → P' (Sheet.before s g)) → weave A P' (Vista.before s f)

  /-- Projection to a slower cut. -/
  before :
    ∀ [Zoom] {β α : Type} [LinearOrder α] [Finite α] {ι : α → Type} [∀ a, Finite (ι a)]
      {ρ : Type} [Finite ρ] {A : Ether β ρ} {P P' : Sheet β ι ρ → Prop}
      {Ω : Panel β ρ → Port} {s : Set α} {f : Panel β ρ → GO ι},
      tint A P Ω f → (∀ g, P g → P' (Sheet.before s g)) →
      tint A P' Ω (fun b => Clocks.before s (f b))

  /-- Deriving local width for angular factors from global width. -/
  covers_of :
    ∀ [Zoom] {β ρ : Type} [Finite ρ] {A : Ether β ρ} {Ω : Panel β ρ → Port} {w : ℝ},
      (∀ c, A c → ∀ b, UniformZ w (c b)) → A.Covers Ω w

  /-- Deriving local width for the grammar from global width. -/
  room_of :
    ∀ [Zoom] {σ β α : Type} [Finite α] {ι : α → Type} [∀ a, Finite (ι a)]
      {ρ : Type} [Finite ρ] {D : Set (MI σ)} {G : Grammar σ β ι ρ}
      {Ω : Panel β ρ → Port} {w : ℝ},
      (∀ n ∈ D, ∀ g, G n g → ∀ b, UniformZ w (g b)) → Roomy D G Ω w

  /-- Weaving from a simple tensor. -/
  simple :
    ∀ [Zoom] {β α : Type} [Finite α] {ι : α → Type} [∀ a, Finite (ι a)]
      {ρ : Type} [Finite ρ] {A : Ether β ρ} {P : Sheet β ι ρ → Prop}
      {c : Backdrop β ρ} {g : Sheet β ι ρ},
      A c → P g → Hull.Good c → Hull.Good g → weave A P (c.showOn * record g)

  /-- Joint liftability on the domain. -/
  lifts :
    ∀ [Zoom] {β α : Type} [Finite α] {ι : α → Type} [∀ a, Finite (ι a)]
      {ρ : Type} [Finite ρ] {A : Ether β ρ} {P : Sheet β ι ρ → Prop}
      {Ω : Panel β ρ → Port} {f : Panel β ρ → GO ι},
      tint A P Ω f → ∀ b, LiftsOn (Vista.gather f b) (chamber Ω b)

  /-- Transfer analyticity from the factors. -/
  arc :
    ∀ [Zoom] {β α : Type} [Finite α] {ι : α → Type} [∀ a, Finite (ι a)]
      {ρ : Type} [Finite ρ] {A : Ether β ρ} {P : Sheet β ι ρ → Prop}
      {Ω : Panel β ρ → Port} {f : Panel β ρ → GO ι}
      {b : β} {u : K → Clocks ι × Screen ρ},
      tint A P Ω f → Arc u → Set.MapsTo u delta (chamber Ω b) →
      (∀ c, A c → Arc (fun t => c.showOn b (u t))) →
      (∀ g, P g → Arc (fun t => record g b (u t))) →
      Arc (fun t => Vista.gather f b (u t))

  /-- Transfer vanishing from scalar profiles. -/
  zeroAt :
    ∀ [Zoom] {β α : Type} [Finite α] {ι : α → Type} [∀ a, Finite (ι a)]
      {ρ : Type} [Finite ρ] {A : Ether β ρ} {P : Sheet β ι ρ → Prop}
      {Ω : Panel β ρ → Port} {f : Panel β ρ → GO ι}
      {b : Panel β ρ} {z : Phase 4} {θ : Clocks ι},
      tint A P Ω f → z ∈ Ω b → (∀ g, P g → g.slice b (θ, z.1) = 0) → f b (θ, z) = 0

  /-- Transfer equality (including between two parameters). -/
  eqAt :
    ∀ [Zoom] {β α : Type} [Finite α] {ι : α → Type} [∀ a, Finite (ι a)]
      {ρ : Type} [Finite ρ] {A : Ether β ρ} {P : Sheet β ι ρ → Prop}
      {Ω : Panel β ρ → Port} {f : Panel β ρ → GO ι}
      {b b' : Panel β ρ} {z z' : Phase 4} {θ θ' : Clocks ι},
      tint A P Ω f → z ∈ Ω b → z' ∈ Ω b' →
      (∀ c, A c → c.slice b z = c.slice b' z') →
      (∀ g, P g → g.slice b (θ, z.1) = g.slice b' (θ', z'.1)) →
      f b (θ, z) = f b' (θ', z')

export LucidTheory (master before_weave before covers_of room_of simple)

namespace tint
export LucidTheory (lifts arc zeroAt eqAt)
end tint

section
variable [LinearOrder α] [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
variable [LucidTheory]
variable {D : Set (MI σ)} {s t : Set α}
variable {A : Ether β ρ} {G H : Grammar σ β ι ρ} {Ω : Panel β ρ → Port} {w ε : ℝ}

/-- Fields independent of the faster clocks pass into a slower grammar. -/
theorem toSlower (l : Link D s t G H) {n} (hn : n ∈ D) {f}
    (hf : tint A (G n) Ω f) (h : ∀ b, Clocks.Free t (f b)) :
    tint A (H n) Ω f := by
  have p := before hf (fun _ hg => l.lower hn hg)
  have e : (fun b => Clocks.before t (f b)) = f :=
    funext fun b => (h b).before_eq
  rwa [e] at p

/-- Transfer a certificate for an axis (`Avg.Frame.At`) back through
a link to a faster grammar, e.g. to the grammar at the start of the
stack. -/
theorem liftAxis (l : Link D s t G H) (down : MI.Down D) {a : α} (ha : t ⊆ Set.Iio a)
    {dev : Panel β ρ → Clocks ι → Device (ι a)}
    {B : Panel β ρ → Clocks ι → Guard (ι a)} {Q : Panel β ρ → OH}
    (ok : (frame A D H Ω w ε).At a dev B Q) :
    (frame A D G Ω w ε).At a dev B Q where
  stable := ok.stable
  secure := ok.secure
  good hn hf h :=
    ok.good hn (toSlower l hn hf (fun b => (h b).mono ha)) h
  χ := tint.mono ok.χ (fun _ => l.lift down.zero)
  M j k := tint.mono (ok.M j k) (fun _ => l.lift down.zero)
  J hn hf h :=
    tint.mono (ok.J hn (toSlower l hn hf (fun b => (h b).mono ha)) h) (fun _ => l.lift hn)
  mean hn hf h :=
    tint.mono (ok.mean hn (toSlower l hn hf (fun b => (h b).mono ha)) h) (fun _ => l.lift hn)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid
