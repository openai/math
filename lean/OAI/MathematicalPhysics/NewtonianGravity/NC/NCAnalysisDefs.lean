module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonDefs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# Numerical evaluation

This file sets up the predicates used especially in the parallel construction in Papers
I–III (e.g., "Precision and cost" in III, the flight algorithm of I, §30 in II).

* `RunsR m C x` means that `x` can be evaluated to any polynomial bit precision on the
  supplied operand (`Ctx.inp`), in mode `m` (usually `.nc`). Think of a sequence of numbers,
  or more generally a family of problems/inputs as in `Ctx`. Also `RunsV`, same definition
  for target spaces of varying dimension, for use under `GoodDim`.
* `NCOn f s` says `RunsR` (`.nc`) is closed under `f` on `s`. `NCAt f x` packages analyticity
  with `NCOn` on a neighborhood.
* In particular one may supply exact rational arguments (of polynomial bit size). This
  is intended for use with *stability* on the physical data and extending to the needed
  values via ordinary continuity/Lipschitz estimates. For instance with `NCAt`, on a
  sufficiently small ball there are uniform NC algorithms approximating the output on
  rational inputs there; since `f` is Lipschitz there we only need supply approximations of
  precision `b + O(1)` to get `b` bits. Note `NCOn` alone doesn't explicitly ask for
  computable continuity or for evaluation given approximate inputs.
* The spaces used are coordinatized real finite-dimensional normed spaces, and the
  coordinates matter for computational properties (especially when supplying real
  parameters such as possibly noncomputable masses). See `Coord`.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

/-- Real coordinates used to supply numbers. -/
class Coord (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  dim : ℕ
  repr : E ≃L[ℝ] (Fin dim → ℝ)


namespace Coord

variable (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fully inferable dimension. -/
abbrev d [Coord E] := dim E

/-- Coordinates as a single linear equivalence. -/
abbrev e [Coord E] : E ≃L[ℝ] (Fin (d E) → ℝ) := repr

/-- Available for `letI` (not an instance, to avoid global slowdown). -/
theorem finiteDimensional [Coord E] : FiniteDimensional ℝ E :=
  FiniteDimensional.of_injective (e E).toLinearMap (e E).injective

variable {E F}

/-- Pull back coordinates along a specified linear identification. -/
@[implicit_reducible]
def ofEquiv [Coord F] (f : E ≃L[ℝ] F) : Coord E :=
  ⟨d F, f.trans (e F)⟩

instance : Coord ℝ :=
  ⟨1, (ContinuousLinearEquiv.funUnique _ _ _).symm⟩

def reorder {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι ≃ κ) :
    (ι → ℝ) ≃L[ℝ] (κ → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ u.symm).toContinuousLinearEquiv

instance [Coord E] [Coord F] : Coord (E × F) :=
  ⟨d E + d F,
    (((e E).prodCongr (e F)).trans
      (ContinuousLinearEquiv.sumPiEquivProdPi _ _ _ (fun _ => ℝ)).symm).trans
        (reorder finSumFinEquiv)⟩

open Classical in
/-- Flatten arrays indexed by `Fin n` in their natural order. Used in the variable-size
case (avoid any arbitrary change of enumeration). -/
def order (ι : Type) [Fintype ι] : ι ≃ Fin (Fintype.card ι) :=
  if h : ι = Fin (Fintype.card ι) then Equiv.cast h else Fintype.equivFin ι

private theorem cast_fin {n m : ℕ} (h : n = m) :
    Equiv.cast (congrArg Fin h) = finCongr h := by cases h; rfl

theorem order_fin (n : ℕ) : order (Fin n) = finCongr (Fintype.card_fin n).symm := by
  rw [order, dite_eq_left (congrArg Fin (Fintype.card_fin n).symm)]
  exact cast_fin _

/-- Row-major scalar-coordinate numbering for vectors with `d'` components per entry. -/
def rowIndex (ι : Type) [Fintype ι] (d' : ℕ) :
    ι × Fin d' ≃ Fin (Fintype.card ι * d') :=
  (Equiv.prodCongr (order ι) (Equiv.refl _)).trans finProdFinEquiv

instance {ι : Type} [Fintype ι] [Coord E] : Coord (ι → E) :=
  ⟨Fintype.card ι * d E,
    ((ContinuousLinearEquiv.piCongrRight (fun _ : ι => e E)).trans
      (LinearEquiv.curry ℝ ℝ _ _).symm.toContinuousLinearEquiv).trans
        (reorder (rowIndex ι _))⟩

instance : Coord ℂ := ofEquiv Complex.equivRealProdCLM

instance {p : ENNReal} [Fact (1 ≤ p)] [Coord E] [Coord F] :
    Coord (WithLp p (E × F)) :=
  ofEquiv (WithLp.prodContinuousLinearEquiv ..)

instance {p : ENNReal} [Fact (1 ≤ p)] {ι : Type} [Fintype ι] [Coord E] :
    Coord (PiLp p fun _ : ι => E) :=
  ofEquiv (PiLp.continuousLinearEquiv ..)

/-- Columns of a linear map. -/
def columns (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E →L[ℝ] F) ≃L[ℝ] (Fin (d E) → F) :=
  ((e E).arrowCongr (.refl ℝ F)).trans (.piRing _)

instance [Coord E] [Coord F] : Coord (E →L[ℝ] F) :=
  ofEquiv (columns E F)

end Coord

variable {α : Type*}

namespace Ctx

variable (C : Ctx α)

/-- Reference magnitude/window. -/
def mag (k : ℕ) (a : α) : ℝ := 2 ^ ((C.n a + 2) ^ k)

def eps (k : ℕ) (a : α) : ℝ := (C.mag k a)⁻¹

end Ctx

/-- An upper bound of polynomial bit-length. Typically applied to norms or Lipschitz
constants. (No bound is required on the negative part.) -/
def Moderate (C : Ctx α) (b : α → ℝ) : Prop :=
  ∃ k, ∀ᶠ a in C.l, b a ≤ C.mag k a

/-- Polynomial dimension and moderate change of norm of coordinates.
Required implicitly by the arguments with growing arrays; automatic for fixed spaces. -/
structure GoodDim (m : Mode) (C : Ctx α) (E : α → Type)
    [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)] [∀ a, Coord (E a)] :
    Prop where
  runs : Runs m C (fun a => Coord.d (E a))
  poly : C.Poly (fun a => Coord.d (E a))
  forward : Moderate C (fun a => ‖(Coord.e (E a)).toContinuousLinearMap‖)
  backward : Moderate C (fun a => ‖(Coord.e (E a)).symm.toContinuousLinearMap‖)

/-- Array of rational coordinates. No normalization needed (denominator 0 reads as 0).
We can also use a common dyadic denominator; see rounding lemmas. -/
abbrev RWord := List (ℤ × ℕ)

def unword (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    (w : RWord) : E :=
  (Coord.e E).symm fun i =>
    let q := w[i.val]?.getD (0, 0)
    q.1 / (q.2 : ℝ)

/-- Numerical evaluation to any polynomial bit precision (varying target). -/
def RunsV (m : Mode) (C : Ctx α) {E : α → Type}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)] [∀ a, Coord (E a)]
    (x : ∀ a, E a) : Prop :=
  ∀ k, ∃ w : α → RWord, Runs m C w ∧
    ∀ᶠ a in C.l, dist (x a) (unword (E a) (w a)) ≤ C.eps k a

variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G] [Coord G]

/-- Numerical evaluation to any polynomial bit precision. -/
def RunsR (m : Mode) (C : Ctx α) (x : α → E) : Prop :=
  RunsV m C (E := fun _ => E) x

/-- Closure under application of `f` on `s`.
Used typically with open domains (possibly restricted to compact subsets) and smooth
functions so we can evaluate with the supplied finite data and extend with error bounds;
see the module doc. -/
def NCOn (f : E → F) (s : Set E) : Prop :=
  ∀ ⦃β : Type⦄ ⦃C : Ctx β⦄ ⦃x : β → E⦄, RunsR .nc C x → (∀ᶠ a in C.l, x a ∈ s) →
    RunsR .nc C (fun a => f (x a))

/-- Analytic NC germ. -/
structure NCAt (f : E → F) (x : E) : Prop where
  analyticAt : AnalyticAt ℝ f x
  nc : ∃ s ∈ 𝓝 x, NCOn f s

/-- Uniform NC approximation of a fixed vector. -/
def NCConst (x : E) : Prop :=
  ∀ ⦃β : Type⦄ (C : Ctx β), RunsR .nc C (fun _ => x)

variable {x : E} {s t : Set E} {f f' : E → F} {g : F → G}

theorem RunsV.congr {D : α → Type}
    [∀ a, NormedAddCommGroup (D a)] [∀ a, NormedSpace ℝ (D a)] [∀ a, Coord (D a)]
    {m : Mode} {C : Ctx α} {u v : ∀ a, D a} (hu : RunsV m C u)
    (h : ∀ᶠ a in C.l, u a = v a) :
    RunsV m C v := by
  intro k
  obtain ⟨w, hw, he⟩ := hu k
  exact ⟨w, hw, (h.and he).mono fun a ha => ha.1 ▸ ha.2⟩

theorem RunsR.congr {m : Mode} {C : Ctx α} {u v : α → E} (hu : RunsR m C u)
    (h : u =ᶠ[C.l] v) :
    RunsR m C v :=
  RunsV.congr hu h

theorem NCOn.mono (hf : NCOn f s) (ht : t ⊆ s) : NCOn f t := by
  intro _ _ _ hx he
  exact hf hx (he.mono fun _ h => ht h)

theorem NCOn.comp {u : Set F} (hg : NCOn g u) (hf : NCOn f s)
    (hm : Set.MapsTo f s u) : NCOn (g ∘ f) s := by
  intro _ _ _ hx he
  exact hg (hf hx he) (he.mono fun _ h => hm h)

theorem NCOn.congr (hf : NCOn f s) (h : Set.EqOn f f' s) : NCOn f' s := by
  intro _ _ _ hx he
  exact (hf hx he).congr (he.mono fun _ ha => h ha)

theorem NCAt.comp (hg : NCAt g (f x)) (hf : NCAt f x) : NCAt (g ∘ f) x := by
  obtain ⟨s, hs, ns⟩ := hf.nc
  obtain ⟨u, hu, nu⟩ := hg.nc
  exact ⟨hg.analyticAt.comp hf.analyticAt, s ∩ f ⁻¹' u,
    inter_mem hs (hf.analyticAt.continuousAt hu),
    nu.comp (ns.mono Set.inter_subset_left) (fun _ h => h.2)⟩

theorem NCAt.fun_comp (hg : NCAt g (f x)) (hf : NCAt f x) :
    NCAt (fun a => g (f a)) x :=
  hg.comp hf

theorem NCAt.congr (hf : NCAt f x) (h : f =ᶠ[𝓝 x] f') : NCAt f' x := by
  obtain ⟨s, hs, ns⟩ := hf.nc
  exact ⟨hf.analyticAt.congr h, s ∩ {a | f a = f' a}, inter_mem hs h,
    (ns.mono Set.inter_subset_left).congr (fun _ ha => ha.2)⟩

theorem NCAt.eventually (hf : NCAt f x) : ∀ᶠ y in 𝓝 x, NCAt f y := by
  have := Coord.finiteDimensional F
  obtain ⟨s, hs, ns⟩ := hf.nc
  exact (hf.analyticAt.eventually_analyticAt.and (eventually_eventually_nhds.mpr hs)).mono
    fun _ h => ⟨h.1, s, h.2, ns⟩

end OAI.MathematicalPhysics.NewtonianGravity.NC
