module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ApertureAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowModel

/-!
# Aperture and cluster rules at an evaluation, for scalar slots

`EvalSlot` expresses that at a given evaluation (typically at a prime)
we can read off the aperture and cluster rules at a particular sector v.
It includes the raw lengths as well as the full rules upon descent to any
evaluation window lattice (a bounded lattice in which reductions at the
evaluation are read without length loss, and with the length strictly
monotone there).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

section ApertureAt

variable {K : GField} {L : Type*} [Lattice L]

/-- Aperture formula and upper bound, at a single window. -/
structure ApertureLengthsAt (r w a b : ℝ) (P : Profile K.G → L)
    (len : L → ℝ) (v : FinPlace K) : Prop where
  upper {f g h : Profile K.G} (dis : (g ⊓ h).mass = 0) (hw : (f + g + h).mass ≤ w) :
    len (P (f + g) ⊓ P (f + h)) ≤ (b - a) * (r * f.mass) + r * overlap v g h
  formula {f g h : Profile K.G} {D : ℝ}
    (dis : (g ⊓ h).mass = 0) (hw : (f + g + h).mass ≤ w)
    (hD : DepthBound v g h D) (hwid : D ≤ b - a) :
    len (P (f + g) ⊓ P (f + h)) = (b - a) * (r * f.mass) + r * overlap v g h

/-- Aperture rules, at a single window (therefore not the bottom-pin rule). -/
structure ApertureAt (r w a b : ℝ) (P : Profile K.G → L)
    (len : L → ℝ) (v : FinPlace K) : Prop extends ApertureLengthsAt r w a b P len v where
  through {f g h : Profile K.G}
    (hg : (f + g).mass ≤ w) (hh : (f + h).mass ≤ w)
    (ht : ThinOrbits v g) (hm : MatchedThrough v g h (b - a)) :
    P (f + g) ≤ P (f + h)

/-- Cluster rules at a single window. -/
structure ClusterAt [BoundedOrder L] (w a b : ℝ) (P : Profile K.G → L)
    (v : FinPlace K) : Prop where
  split (f g : Profile K.G) (hw : (f + g).mass ≤ w)
    (hs : ∀ x y, Orbit v x y → f x * g y = 0) :
    Disjoint (P f) (P g) ∧ P f ⊔ P g = P (f + g)
  spans {c : ℝ} (B : Box c) (s : Set K.G)
    (hs : ∀ g ∈ s, ∀ i ∈ v.inertia ℚ, g * i ∈ s)
    (hL : B.band.len ≤ logPrime v.p) (hw : B.mass ≤ w) :
    P (B.colored s) ⊔ P (B.colored sᶜ) = P B.profile
  period {c : ℝ} {t : Finset (FBand c)} {x y h : ℝ} (hh : 0 < h)
    (hp : FBand.Partition t x y) (he : y - x = logPrime v.p) (hw : w = h * logPrime v.p) :
    t.sup (fun I => P (Box.profile ⟨I, h, hh⟩)) = ⊤
  cross {c : ℝ} {j : ℤ} {B C : Box c}
    (hc : Cross v.p j B C a b) (hL : C.band.len ≤ logPrime v.p)
    (hw : B.mass ≤ w) :
    P C.profile ≤ P B.profile
  cross_unram (hu : v.ramIdx ℚ = 1) {c : ℝ} {j : ℤ} {B C : Box c}
    (hc : Cross v.p j B C a b) (hL : C.band.len ≤ logPrime v.p)
    (hw : B.mass ≤ w) (s : Set K.G) :
    P (C.colored s) ≤ P (B.colored ((· * v.arFrob ℚ ^ j) ⁻¹' s))
  cluster {c : ℝ} {j : ℤ} {B C : Box c} {s t : Set K.G}
    (hc : ClusterCross v j B C s t (b - a)) (hL : B.band.len ≤ logPrime v.p)
    (hB : (B.colored s).mass ≤ w) (hC : (C.colored t).mass ≤ w) :
    P (B.colored s) ≤ P (C.colored t)

end ApertureAt

variable {R : Arith} {u : R.Place} {K : GField}

structure EvalSlot (s : Arith.Specialization u) (e : u.Eval)
    (X : R.Bundle) (r w : ℝ) (slot : Profile K.G → X.Cut) (v : FinPlace K) : Prop where
  lengths {a b} (hab : a ≤ b) :
    ApertureLengthsAt r w a b (fun g => s.sp a b X (slot g)) (fun x => e.len x.obj) v
  aperture {a b} (hab : a ≤ b) {L : Type} [Lattice L] [BoundedOrder L] {len : L → ℝ}
    {sp} (h : s.WindowModel e.len X a b len sp) :
    ApertureAt r w a b (fun g => sp (slot g)) len v
  cluster {a b} {L : Type} [Lattice L] [BoundedOrder L] {len : L → ℝ}
    {sp} (h : s.WindowModel e.len X a b len sp) :
    ClusterAt w a b (fun g => sp (slot g)) v

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
