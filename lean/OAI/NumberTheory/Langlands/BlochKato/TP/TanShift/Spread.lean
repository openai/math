module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Zoom
public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLatticeCloud

/-! # The batched lattice map -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Scale
open scoped TargetRingTC

namespace TanShift

variable {E : Point} (T : TanShift E) (U : Zoom T.target)
variable (I : ℕ → Type) [∀ n, Finite (I n)]
variable {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
variable (A : ∀ n, ProLattice E (X n))

section

variable (I₀ : Type) {X₀ : Type} [AddCommGroup X₀] [Module E.R X₀] (A₀ : ProLattice E X₀)

def latPi : (I₀ → T.copy X₀) →ₗ[T.target.R] I₀ → A₀.Fiber T :=
  LinearMap.pi fun i => A₀.lat T ∘ₗ LinearMap.proj i

lemma latPi_injective : Function.Injective (T.latPi I₀ A₀) :=
  fun _ _ h => funext fun i => A₀.lat_injective T (congrFun h i)

end

/-- Map from batched lattice into zoom of batched tangent. -/
def spread : (T.zoom U).Obj (fun n => I n → X n) →ₗ[U.target.R]
    U.Obj (fun n => I n → (A n).Fiber T) :=
  U.lin (fun n => T.latPi (I n) (A n)) ∘ₗ (T.assocPi U I X).toLinearMap

theorem spread_apply (x) : T.spread U I A x =
    U.lin (fun n => T.latPi (I n) (A n)) (T.assocPi U I X x) := rfl

theorem spread_injective : Function.Injective (T.spread U I A) :=
  fun _ _ e => (T.assocPi U I X).injective <|
    (U.injective_map (Point.Transfer.linearStable (fun n => T.latPi (I n) (A n)))
      (Eventually.of_forall fun _ => T.latPi_injective _ _)) e

theorem spread_hz (z : HZ) (x) :
    T.spread U I A ((T.zoom U).hz (fun n => I n → X n) z x) =
      U.hz (fun n => I n → (A n).Fiber T) z (T.spread U I A x) := by
  rw [spread_apply,assocPi_hz,U.lin_hz, ← spread_apply]

theorem rep_spread (x) :
    ∀ᶠ ω in U.env, ∀ i, U.rep (T.spread U I A x) ω i =
      (A (U.idx ω)).lat T (U.rep (T.assocPi U I X x) ω i) :=
  (U.rep_lin (fun n => T.latPi (I n) (A n)) _).mono fun _ h i => congrFun h i

variable {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Module E.R (Y n)]
variable (B : ∀ n, ProLattice E (Y n))

theorem rep_assocPi_map (f : ∀ n, I n → X n →ₗ[E.R] Y n)
    (x : (T.zoom U).Obj (fun n => I n → X n)) :
    ∀ᶠ ω in U.env, ∀ i, U.rep (T.assocPi U I Y
      ((T.zoom U).lin (fun n => LinearMap.piMap (f n)) x)) ω i =
      T.extend (f (U.idx ω) i) (U.rep (T.assocPi U I X x) ω i) := by
  let y := (T.zoom U).lin (fun n => LinearMap.piMap (f n)) x
  filter_upwards [T.rep_assocPi U x,T.rep_assocPi U y,
    (T.eventually_zoom U).mp ((T.zoom U).rep_lin (fun n => LinearMap.piMap (f n)) x)]
    with ω hx hy h i
  change U.rep (T.assocPi U I Y y) ω i = _
  rw [eq_comm,T.extend_eq_iff]
  filter_upwards [hx, hy, h] with σ a b c
  rw [← b, ← a]
  exact (congrFun c i).symm

theorem spread_map (f : ∀ n, I n → X n →ₗ[E.R] Y n)
    (g : ∀ n, I n → (A n).Fiber T →ₗ[T.target.R] (B n).Fiber T)
    (compat : ∀ᶠ n in uf.f, ∀ i x, g n i ((A n).lat T x) =
      (B n).lat T (T.extend (f n i) x))
    (x : (T.zoom U).Obj (fun n => I n → X n)) :
    T.spread U I B ((T.zoom U).lin (fun n => LinearMap.piMap (f n)) x) =
      U.lin (fun n => LinearMap.piMap (g n)) (T.spread U I A x) := by
  apply U.ext
  filter_upwards [U.eventually compat,T.rep_assocPi_map U I f x,
    T.rep_spread U I A x,
    T.rep_spread U I B ((T.zoom U).lin (fun n => LinearMap.piMap (f n)) x),
    U.rep_lin (fun n => LinearMap.piMap (g n)) (T.spread U I A x)]
    with ω hc a b c d
  funext i
  rw [c,d,a,← hc,← b]
  rfl

end TanShift
end OAI.NumberTheory.Langlands.BlochKato.TP
