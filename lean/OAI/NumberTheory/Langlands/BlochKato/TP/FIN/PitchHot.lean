module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.PitchStep
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.PairAcute

/-! Passage to transferred kernels. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open scoped ENNReal Topology Tower
open Function Filter

/-- Local spelling of the RC hot injection input. -/
def HotStep (E : Point) (p : ℕ) : Prop :=
  ∀ {ι : Type} {u : Ultrafilter ι} {s : ι → ℝ≥0∞} {κ : ι → Cardinal.{0}}
    (P : Point.Transfer (fun _ => E) u s κ) (k : ι → ℕ),
    Tendsto k u atTop →
    Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1) →
    ∀ {X Y : Tower E.R}, X.Thin p → Y.Thin p → ∀ f : X ⟶t Y,
      Injective (f.L p) → Injective (P.lin fun i => f.f (k i))

lemma pair_thin {E : Point} {p : ℕ} {X Y : Tower E.R}
    (x : X.Thin p) (y : Y.Thin p) : (X.prod Y).Thin p where
  budget := x.budget.prod y.budget
  stone := x.stone.prod y.stone
  finite := by
    change E.length (X.X 1 × Y.X 1) ≠ ⊤
    rw [Point.length_prod]
    exact ENNReal.add_ne_top.mpr ⟨x.finite,y.finite⟩

section
variable {E : Point} {ι : Type} {u : Ultrafilter ι} {s : ι → ℝ≥0∞} {κ : ι → Cardinal.{0}}
  (P : Point.Transfer (fun _ => E) u s κ)
  {X Y Z : ι → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, Module E.R (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (Y i)]
  [∀ i, AddCommGroup (Z i)] [∀ i, Module E.R (Z i)]


lemma lin_zero (f : ∀ i, X i →ₗ[E.R] Y i) (x : P.Obj X) :
    P.lin f x = 0 ↔ ∀ᶠ w in P.env, f (P.idx w) (P.rep x w) = 0 := by
  have z : ∀ᶠ w in P.env, P.rep (0 : P.Obj Y) w = 0 := P.rep_zero
  constructor
  · intro h
    filter_upwards [P.rep_lin f x,z] with w a b
    rwa [← a,h]
  · intro h; apply P.ext
    filter_upwards [P.rep_lin f x,z,h] with w a b c
    rwa [a,b]

lemma twice_zero (f : ∀ i, X i →ₗ[E.R] Y i) (g : ∀ i, Y i →ₗ[E.R] Z i) (x : P.Obj X) :
    P.lin g (P.lin f x) = 0 ↔ ∀ᶠ w in P.env, g (P.idx w) (f (P.idx w) (P.rep x w)) = 0 := by
  rw [lin_zero]
  apply eventually_congr
  filter_upwards [P.rep_lin f x] with w a
  rw [a]

lemma descend (f : ∀ i, X i →ₗ[E.R] Y i) (g : ∀ i, Y i →ₗ[E.R] Z i) (x : P.Obj X)
    (ig : Injective (P.lin g))
    (h : ∀ᶠ w in P.env, g (P.idx w) (f (P.idx w) (P.rep x w)) = 0) :
    ∀ᶠ w in P.env, f (P.idx w) (P.rep x w) = 0 := by
  rw [← lin_zero]
  apply ig
  rwa [map_zero,twice_zero]

end


open Function Studio Local CMP Octave
open scoped LiftChain

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {Q : Bench A p I} {ok : Holes → Holes → Prop}

open scoped NNReal

namespace Bench


theorem IntervalPitch.pairAcute {h : ℝ≥0} (c : Q.IntervalPitch ok h) (hot : HotStep A.E p) : Q.PairAcute := by
  intro ι u s κ P k hk hs x hx e _ lx ly
  rw [P.mem_submodule] at hx
  change P.lin _ (P.lin _ (P.lin _ x)) = 0 at lx ly
  rw [twice_zero] at lx ly
  rw [twice_zero]
  have vx := (c.g.toRig.held.vx e.x)
  have vx' := c.g.toRig.bright.vx e.x
  have inj := hot P k hk hs
    (vx.thin_H vx' (c.two.day.vx e.x))
    (pair_thin (vx.thin_H vx' (c.g.day.vx e.x))
      ((c.g.toRig.held.y e).thin_H (c.g.toRig.bright.y e) (c.high.y e)))
    (c.pair e) (c.pair_inj e)
  apply descend P (fun i => LinearMap.proj e.x ∘ₗ Q.twice.shave (k i))
    (fun i => (c.pair e).f (k i)) x inj
  filter_upwards [hx,lx,ly,P.rep_lin (fun i => Q.release (k i)) x] with w hw ax ay eq
  rw [eq] at ax ay
  exact c.pair_split e _ _ hw ax ay

theorem IntervalPitch.acute {h : ℝ≥0} (c : Q.IntervalPitch ok h) (hot : HotStep A.E p) : Q.Acute :=
  PairAcute.acute (c.pairAcute hot) c.g.card

end Bench


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
