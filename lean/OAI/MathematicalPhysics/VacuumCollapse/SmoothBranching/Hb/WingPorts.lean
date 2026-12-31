module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Intrinsic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Caustic

/-!
# Further slot APIs

* Variation with period repetition and coordinate change
* Wing iteration along smooth plots
* Caustics and wings

See Hb3.3, also e.g. Cf2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter Topology
open Bichar hiding Phase
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Smooth convergence in wing tail -/

namespace Address

/-- Re-address on the seam n periods further into the tail. -/
def onWing (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) (n : ℕ) : Wing :=
  (a.shift c p g s (s.reach a.i n)).x.2

lemma onWing_fst_eq [TailAPI] {c p g} {a b : Address} {s}
    (hc : Cell.Pinned c p g) (ha : a.Valid c p g s) (hb : b.Valid c p g s)
    (hi : a.i = b.i) (hv : a.value c p s 0 = b.value c p s 0) (n) :
    (a.onWing c p g s n).1 = (b.onWing c p g s n).1 := by
  have sa := (hc.tail.peeled ha).shift (s.later_reach a.i n)
  have sb := (hc.tail.peeled hb).shift (s.later_reach b.i n)
  exact (sa.valid.value_eq_iff sb.valid hc.valid (by rw [shift_i, shift_i, hi])
    ⟨le_rfl, hc.valid.chart.bound.le⟩).mp (by rw [sa.value, sb.value, hv])

end Address

/-- The tail estimates for `x n` the re-addressed wing points and `b n`
their clock speeds. For example one can compare the loaded rays at
two such families on the same leaf:
the speeds are then *exactly equal* while the two wing points approach
each other exponentially, all with smooth dependence. -/
structure WingDecay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (e : E) (r : ℝ) (x : ℕ → E → Wing) (b : ℕ → E → ℝ) : Prop where
  cd (n) : ContDiffAt ℝ m (x n) e ∧ ContDiffAt ℝ m (b n) e
  zero : TendsCAt m atTop x 0 e
  decay : TendsCAt m atTop (fun (n : ℕ) y => Real.exp (r * n) • (x n y).2) 0 e
  speed {ε : ℝ} : 0 < ε →
    TendsCAt m atTop (fun (n : ℕ) y => Real.exp (-ε * n) * b n y) 0 e

class ShrinkAPI : Prop where
  wingDecay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {ι : Type} {l : Filter ι} {F : ι → E → Cell}
      {C : E → Cell} {G : E → Met} {p} {A : E → Address} {s} {e} {m : ℕ}
      (hc : TendsCellAt (m+2) l F C e)
      (ha : ∀ᶠ y in 𝓝 e, (C y).Pinned p (G y) ∧ (A y).Valid (C y) p (G y) s)
      (hx : ContDiffAt ℝ m (fun y => (A y).x.2) e)
      {r : ℝ} (hr : 0 < r)
      (hs : ∀ v, v ≠ 0 → ‖(C e).chart.blocks.1 v‖ < Real.exp (-r) * ‖v‖)
      (hu : ∀ v, v ≠ 0 → Real.exp r * ‖v‖ < ‖(C e).chart.blocks.2 v‖) :
    let x := fun n y => (A y).onWing (C y) p (G y) s n
    WingDecay m e r x (fun n y => p * deriv ((C y).chart.clock s 0) (x n y).1)

namespace TendsCellAt
export ShrinkAPI (wingDecay)
end TendsCellAt

/-! ## Repetition and gauge with parameter -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Facts for two families of cells for periods p and q = k p, around x
where both are pinned on the same bridge. -/
structure RepeatAt (k : ℕ) (p q : ℝ) (C D : E → Cell) (G : E → Met)
    (U : Set (V 4)) (x : E) : Prop where
  detuning : fderiv ℝ (fun y => (D y).chart.d) x =
    (k : ℝ)^2 • fderiv ℝ (fun y => (C y).chart.d) x
  pinned : ∀ᶠ y in 𝓝 x, (C y).chart.d = 0 →
    (D y).chart.d = 0 ∧ (C y).dir 0 = (D y).dir 0 ∧
      (D y).chart.exponent = k * (C y).chart.exponent
  phases :
    ∃ offset : E → ℝ,
      ∀ {s} {b b' : Reader} {z}, b.Pass (C x) p (G x) s z → b'.Pass (D x) q (G x) s z →
        b.within (C x) p (G x) s U → b'.within (D x) q (G x) s U →
        (b.address (C x) p (G x) s z).direction (C x) p (G x) s =
          (b'.address (D x) q (G x) s z).direction (D x) q (G x) s →
        ∀ᶠ ys in 𝓝 (x, z), (C ys.1).chart.d = 0 →
          b'.phase (D ys.1) q (G ys.1) s 0 ys.2 =
            b.phase (C ys.1) p (G ys.1) s 0 ys.2 + offset ys.1

end

/-- Facts for pushing phases through a family of gauge changes near
the identity. -/
structure GaugePush (p : ℝ) (C : ℝ → Cell) (G : ℝ → Met) (H : ℝ → Change)
    (U : Set (V 4)) : Prop where
  pinned : ∀ᶠ t in 𝓝 0, (C t).Pinned p (G t) ∧
    (C t).chart.exponent = (C 0).chart.exponent
  phases :
    ∃ offset : ℝ → ℝ,
      ∀ {s} {b : Reader} {z}, b.Pass (C 0) p (G 0) s z → b.within (C 0) p (G 0) s U →
        ∀ᶠ y in 𝓝 (0, z),
          b.phase (C y.1) p (G y.1) s 0 ((H y.1).f y.2) =
            b.phase (C 0) p (G 0) s 0 y.2 + offset y.1

class GaugeAPI : Prop where
  repeatAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {k : ℕ} {p q : ℝ} {C D : E → Cell} {G : E → Met} {U} {x : E}
      (hk : q = (k : ℝ) * p) (ho : IsOpen U)
      (hp : ∀ z ∈ U, PlotAt 3 (⊥ : Filter Unit) (fun _ => G) G (x,z))
      (hc : TendsCellAt 1 (⊥ : Filter Unit) (fun _ => C) C x)
      (hd : TendsCellAt 1 (⊥ : Filter Unit) (fun _ => D) D x)
      (hv : ∀ᶠ y in 𝓝 x, (C y).Valid p (G y) ∧ (D y).Valid q (G y) ∧
        Function.Periodic (G y) (tx p 0))
      (hc0 : (C x).chart.d = 0) (hd0 : (D x).chart.d = 0)
      (he : (C x).dir 0 = (D x).dir 0)
      (hu : Through (G x) U 0 ((C x).dir 0) p) :
    RepeatAt k p q C D G U x
  gaugePush {p} {C : ℝ → Cell} {G : ℝ → Met} {H : ℝ → Change} {U}
      (ho : IsOpen U)
      (hp : ∀ z ∈ U, PlotAt 4 (⊥ : Filter Unit) (fun _ => G) G (0,z))
      (hc : TendsCellAt 1 (⊥ : Filter Unit) (fun _ => C) C 0)
      (hv : ∀ᶠ t in 𝓝 0, (C t).Valid p (G t) ∧ Function.Periodic (G t) (tx p 0))
      (hz : (C 0).chart.d = 0)
      (hu : ∀ u, ‖u‖ ≤ (C 0).win.r → Through (G 0) U 0 ((C 0).dir u) p)
      (hid : (H 0).f = id)
      (he : ∀ᶠ t in 𝓝 0, (H t).σ = 1 ∧ ∀ z, (H t).f (z + tx p 0) = (H t).f z + tx p 0)
      (hr : ∀ z ∈ U, ContDiffAt ℝ 4 (fun y => (H y.1).f y.2) (0,z))
      (ha : ∀ z ∈ U, ∀ᶠ y in 𝓝 (0,z), (H y.1).At (G 0) (G y.1) y.2) :
    GaugePush p C G H U

/-! ## Caustics and wings -/

namespace Address

/-- Regular over the spatial footprint. Also used on a central leaf,
where not necessarily reading an optical phase. -/
def regularOver (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) : Prop :=
  Function.Bijective (fderiv ℝ (fun x =>
    ((mk a.i (a.x.1,x)).direction c p g s).1) a.x.2)

lemma visible_iff_regularOver [CellAPI] {c p g} {a : Address} {s}
    (ha : a.Valid c p g s) (hc : c.Valid p g) :
    a.Visible c p g s ↔ a.regularOver c p g s :=
  hc.facts.visible_iff ha

end Address

class WingAPI : Prop where
  transport_plane {c p g} {a : Address} {s}
      (hc : Cell.Valid c p g) (ha : a.Good c p g s) :
    ∃ X : Side →L[ℝ] Bichar.Phase, Plane (a.direction c p g s) X ∧
      ∀ t, Lives g a.x.1 (a.direction c p g s) t →
        Function.Injective (footJac g a.x.1 (a.direction c p g s) X t) →
        (a.atTime t).regularOver c p g s
  regular_near {c p g} {a : Address} {s}
      (hc : Cell.Valid c p g) (ha : a.Good c p g s) :
    ∀ᶠ t in 𝓝[≠] a.x.1, (a.atTime t).Good c p g s ∧
      (a.atTime t).regularOver c p g s
  visible_time_iff {c p g} {a : Address} {s D U t}
      (hc : Cell.Valid c p g) (ha : a.Reads c p g s D U) (hD : D ∈ Icc 0 c.win.bound)
      (hl : Lives g a.x.1 (a.direction c p g s) t) :
    (a.atTime t).Visible c p g s ↔
      Function.Bijective (fderiv ℝ
        (fun y => (ray g a.x.1 (y, sp (grad U (tx a.x.1 y))) t).1)
        (a.direction c p g s).1)
  /-- Nonzero Poisson bracket between a stable and an unstable coordinate. -/
  bracket {c p g} (hc : Cell.Valid c p g) (i : Fin 2) (X : Bichar.Phase)
      (h : ∀ v, dtaut X v = fderiv ℝ (fun y => (c.coords y).1.2 i) (c.dir 0) v) :
    ∃ j : Fin 2, fderiv ℝ (fun y => (c.coords y).2 j) (c.dir 0) X ≠ 0

namespace Cell.Valid
export WingAPI (transport_plane regular_near visible_time_iff bracket)
end Cell.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
