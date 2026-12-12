module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ExtensionAction
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Primitives
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Equivariance

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Admissible primitives

Solutions of a linear problem. Uniqueness and propagation.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h
variable {b c : B.U.Mark}

open FiberVariation
local notation "Sp" => n ⊕ G.Index n → ℂ

def FiberPrimitive (a : Col n ℂ) (f : M.Fiber b → Sp) : Prop :=
  ∀ {y t}, Branch (h.lens b).z y t →
    HasDerivAt (f ∘ y) (riseV (L.note (h.lens b) (y t) a)) t

structure Hot (a : Col n ℂ) (f : M.Fiber b → Sp) : Prop where
  warm : h.FiberPrimitive a f
  law (u v : M.Fiber b) (e : G.U.loc u = G.U.loc v) :
    stepMat L.L e *ᵥ f u = f v

lemma make_warm (a) (u : M.Fiber b) (x) :
    ∃ f, h.FiberPrimitive a f ∧ f u = x := by
  have := h.choice.simple b
  refine existsPrimitive (h.lens b).lh (g := fun y => riseV (L.note (h.lens b) y a))
    (fun e => ?_) u x
  simp only [Function.comp_def]
  exact riseV.toContinuousLinearMap.differentiableAt.comp _
    (h.hol_note (h.lens b) e a)

lemma warm_base {a} {f : M.Fiber b → Sp} (p : h.FiberPrimitive a f) (u v) :
    baseV (f u) = baseV (f v) := by
  have := h.choice.simple b
  refine existsPrimitive_const (h.lens b).lh (f := baseV ∘ f) (fun e => ?_) u v
  exact baseV.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (p e)

lemma warm_diff {a} {f g : M.Fiber b → Sp} (p : h.FiberPrimitive a f) (q : h.FiberPrimitive a g) (u v) :
    f u - g u = f v - g v := by
  have := h.choice.simple b
  exact existsPrimitive_const (h.lens b).lh (f := f-g)
    (fun e => ((p e).sub (q e)).congr_deriv (sub_self _)) u v

lemma hot_unique {a} {f g : M.Fiber b → Sp} (p : h.Hot a f) (q : h.Hot a g) : f = g := by
  funext u; apply sub_eq_zero.mp; apply h.detects b
  suffices k : ∀ s t : M.Fiber b, ∀ e : G.U.loc s = G.U.loc t,
      stepMat L.L e *ᵥ (f u - g u) = f u - g u from fun _ hs _ ht => k ⟨_,hs⟩ ⟨_,ht⟩
  intro s t e
  rw [h.warm_diff p.warm q.warm u s,mulVec_sub,p.law _ _ e,q.law _ _ e]
  exact h.warm_diff p.warm q.warm t s

lemma fiber_lpc (b) : LocallyPathConnectedSpace (M.Fiber b) :=
  Curves.Covering.locallyPath_of_localHomeomorph (h.lens b).lh

lemma warm_pull {a} {f : M.Fiber b → Sp} (p : h.FiberPrimitive a f)
    (d : C(M.Fiber c, M.Fiber b)) (e : ∀ x, G.U.loc (d x) = G.U.loc x) :
    h.FiberPrimitive a (fun x => stepMat L.L (e x) *ᵥ f (d x)) := by
  have := h.choice.simple c
  intro y t k
  have a' : Branch (h.lens b).z (d ∘ y) t :=
    ⟨d.continuous.continuousAt.comp k.1,
      k.2.mono fun _ hz => (h.same_z (e _)).trans hz⟩
  have eq (s : M.Fiber c) : stepMat L.L (e s) = stepMat L.L (e (y t)) :=
    step_const L.L ⟨_, continuous_subtype_val.comp d.continuous⟩
      ⟨_,continuous_subtype_val⟩ e s (y t)
  rw [show (fun x => stepMat L.L (e x) *ᵥ f (d x)) =
    fun x => stepMat L.L (e (y t)) *ᵥ f (d x) by funext x; rw [eq x]]
  rw [← h.step_note (e (y t))]
  exact (stepMat L.L (e (y t))).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
    (p a')

lemma hot_cross {a} {f : M.Fiber b → Sp} {g : M.Fiber c → Sp}
    (p : h.Hot a f) (q : h.Hot a g) (u : M.Fiber b) (v : M.Fiber c) (e : G.U.loc u = G.U.loc v) :
    stepMat L.L e *ᵥ f u = g v := by
  have := h.choice.simple c
  have := h.fiber_lpc c
  have sub : plane G (place B c) ⊆ plane G (place B b) := by
    unfold place; rw [h.same_base e]
  let t : C(M.Fiber c, plane G (place B b)) :=
    ⟨_, (continuous_inclusion sub).comp (h.lens c).covering.continuous⟩
  obtain ⟨d,⟨dv,l⟩,-⟩ := (h.lens b).covering.existsUnique_continuousMap_lifts t v u
    (Subtype.ext (h.same_z e))
  have k (x) : G.U.loc (d x) = G.U.loc x :=
    h.same (h.same_base e) (congrArg Subtype.val (congrFun l x))
  have ht : h.Hot a (fun x => stepMat L.L (k x) *ᵥ f (d x)) := by
    refine ⟨h.warm_pull p.warm d k, ?_⟩
    intro x y r
    have m := ((k x).trans r).trans (k y).symm
    rw [← p.law _ _ m, mulVec_mulVec, mulVec_mulVec, ← step_trans, ← step_trans]
  have hy := congrFun (h.hot_unique ht q) v
  subst u; exact hy

lemma heat {k : Type} {a} {f : M.Fiber b → Sp} (p : h.FiberPrimitive a f)
    {x} {g : k → FundamentalGroup (plane G (place B b)) x}
    (gen : Subgroup.closure (Set.range g) = ⊤)
    (s : OAI.NumberTheory.Transcendence.Curves.Pfiber (h.lens b).proj x)
    (t : ∀ i, let u := ((h.lens b).covering.monodromy (g i) s).val
              ∀ e : G.U.loc s.val = G.U.loc u, stepMat L.L e *ᵥ f s = f u) :
    h.Hot a f := by
  have := h.choice.simple b
  have := h.fiber_lpc b
  let R (u v : M.Fiber b) := ∃ e : G.U.loc u = G.U.loc v, stepMat L.L e *ᵥ f u = f v
  have eqv : Equivalence R := by
    refine ⟨fun u => ⟨rfl,by rw [step_rfl,one_mulVec]⟩, ?_, ?_⟩
    · rintro u v ⟨e,r⟩
      exact ⟨e.symm,by rw [← r,mulVec_mulVec, ← step_trans,step_rfl,one_mulVec]⟩
    · rintro u v w ⟨e,r⟩ ⟨l,k⟩
      exact ⟨e.trans l,by rw [step_trans _ e l, ← mulVec_mulVec,r,k]⟩
  have m {u v} (z : (h.lens b).proj u = (h.lens b).proj v) :=
    h.same (u := u) (v := v) rfl (congrArg Subtype.val z)
  have deck (d : C(M.Fiber b,M.Fiber b)) (e : ∀ u, (h.lens b).proj (d u) = (h.lens b).proj u)
      (u) (r : R u (d u)) (v) : R v (d v) := by
    apply eqv.symm
    have q : h.FiberPrimitive a _ := h.warm_pull p d (fun u => m (e u))
    obtain ⟨_,ru⟩ := eqv.symm r
    exact ⟨m (e v), sub_eq_zero.mp ((h.warm_diff q p v u).trans (sub_eq_zero.mpr ru))⟩
  refine ⟨p,fun u v e => ?_⟩
  have key := propagate (h.lens b).covering eqv deck gen s (fun i =>
    ⟨m (s.prop.trans (Eq.symm ((h.lens b).covering.monodromy (g i) s).prop)), t i _⟩)
    u v (Subtype.ext (h.same_z e))
  exact key.choose_spec
