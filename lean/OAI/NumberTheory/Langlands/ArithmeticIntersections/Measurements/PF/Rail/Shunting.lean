module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Boost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips.Flex
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Blend

/-!
# Purely local blend with shifts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)
open scoped Ac NNReal
open Clips

variable {C : Ac.{0}} [Tensor C] {good : C → Prop}
variable {N L I S : Type} {A B : Bank}
variable {X : A.Cells C} {Y : B.Cells C} {P : Piles A X} {Q : Piles B Y}
variable [Finite L] [Finite I] (p : Scene C (RayStar N) good)
variable {f : L → I → Mor P.obj Q.obj} {F : Format S I}
variable (g : S → Apt N)

variable (P Q f F) in
abbrev loaded (z : Flex A B S I) :=
  p.token (P.ports z.core.tin) (Q.ports z.core.tout)
    ((A.pinsAt _ z.core.tin).prod
      ((z.core.format F g).prod (B.pinsAt _ z.core.tout)))
    (A.charge B z.inp z.out z.core.score)
    (fun l => stamp P.base Q.base (f l))

variable (good P Q F f) in
abbrev Ready (z : Flex A B S I) :=
  Legal good (P.ports z.core.tin) (Q.ports z.core.tout) F z.core.score f

theorem at_load {z} (h : Ready good P Q f F z)
    (hP : P.Fitting p.toPrice good 0) (hQ : Q.Fitting p.toPrice good 0)
    {R : Piles A X} {T : Piles B Y}
    (hR : R.Fitting p.toPrice good z.inp) (hT : T.Fitting p.toPrice good z.out) :
    Legal good (R.ports z.core.tin) (T.ports z.core.tout) (z.core.format F g)
      z.core.score (fun l => switch P Q R T (f l)) ∧
    loaded P Q p f F g z =
      p.token (R.ports z.core.tin) (T.ports z.core.tout) (z.core.format F g)
        z.core.score (fun l => switch P Q R T (f l)) :=
  boosted_token p P Q R T hP hQ hR hT
    { h with scores := h.scores.map _ }

theorem blend_loaded [Nontrivial N] {ι : Type} [Finite ι]
    (w : Weight ι) {z : ι → Flex A B S I} {u} (e : u = w.bary z)
    (h : ∀ i, Ready good P Q f F (z i)) (k : Ready good P Q f F u) :
    p.Blend w (loaded P Q p f F g u) (fun i => loaded P Q p f F g (z i)) := by
  obtain ⟨a, b, n⟩ := exists_pair_ne N
  let v : Apt N := ⟨a, b, n⟩
  let M : Moving C N L :=
    ⟨P.ports 0, Q.ports 0, _, _, Flex.arena A B F, Flex.home A B v g,
      fun l => stamp P.base Q.base (f l)⟩
  have e' t : loaded P Q p f F g t = M.eval p (Flex.expand t) := by
    rw [Moving.eval]
    erw [t.format F v g]
    rfl
  have valid {t} (r : Ready good P Q f F t) : M.Valid good (Flex.expand t) :=
    ⟨r.source, r.target, t.scores r.scores, fun l => t.runs _ _ (r.runs l)⟩
  simp_rw [e']
  refine p.blend_moving w M _ (fun i => valid (h i)) ?_ (valid k)
  rw [e]
  exact w.bary_map z Flex.expand

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
