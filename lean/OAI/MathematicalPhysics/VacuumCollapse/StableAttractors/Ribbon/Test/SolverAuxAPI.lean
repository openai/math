module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Tube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverApprox
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverSettlement -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.GraphAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid

-- internal

/-!
# Operator perturbation estimate (EAux)

On the graph of the inner solver the tension itself has improved size.
Consequently the `cFirst` change in the constraint propagation operator,
and the operator change on ribbon fields, also have that gain.
These estimates are used with the auxiliary linear repair.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test

set_option autoImplicit false

public noncomputable section

open ER

open scoped Dominance

section
variable {P E ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [fι : Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : Test ι} {p : ℋ P} {f : ℋ (P → X 4 × ℝ → E)} {A : ℋ (X 4 → ℝ)}

include fι

theorem H.osc (h : T.H p f A) :
    T.H p (fun v => Cyc.osc (f v)) A := /-impl-/
  Inner.h_osc h

theorem H.mean_edge (h : T.H p f A) (hT : T.Valid) :
    T.Edg p (fun v => Cyc.mean (f v)) A := /-impl-/
  Inner.h_mean hT h

end

variable {T : Test (Fin 0)} {g : ℋ Tube} {Q : ℋ Fields} {b : ℋ Incoming}

theorem Geo.linC (hg : T.Geo (0 : ℋ (X 0)) (fun _ => g)) {x : ℋ (X 4)} (hx : T.In x) :
    Ev (∀ (v : X 4 × ℝ → X 4) ψ, CAt 2 v (x, x 0 / T.s.lam + ψ) →
      (g.linC T.s).circle T.s v (x, x 0 / T.s.lam + ψ) =
        (T.s.d (x 3) * g.ν x) • g.base.Q g.base.G (g.putC T.s v ψ) (g.emb x)) := /-impl-/ by
  have S : Inner.Bare T (0 : ℋ (X 0)) (fun _ => g) x := ⟨hg, hx⟩
  evt [S.regular_base] with h
  have hr : Tube.Regular T.s g x := h.self_of_nhds
  intro v ψ hv
  exact hr.linC_phase (ψ := ψ) hv

open Ribbon.Inner -- internal

theorem Graph.tension (hQ : T.Graph (0 : ℋ (X 0)) (fun _ => g) (fun _ => b) (fun _ => Q))
    (hT : T.Valid) (hg : T.Geometry (0 : ℋ (X 0)) (fun _ => g))
    (hb : T.IncomingOK (0 : ℋ (X 0)) (fun _ => b)) :
    let f : ℋ (X 4 × ℝ → X 4) := g.tension T.s Q
    let A : ℋ (X 4 → ℝ) := fun x =>
      T.s.ℓ ^ (0.99 : ℝ) * T.s.dt (x 3) ^ (0.95 : ℝ)
    Ev (Cyc.Per f) ∧
      T.H (0 : ℋ (X 0)) (fun _ => Cyc.osc f) A ∧
      T.Edg (0 : ℋ (X 0)) (fun _ => Cyc.mean f) A := /-impl-/ by
  have k : Kit T (0 : ℋ (X 0)) (fun _ => g) (fun _ => b) := ⟨hT, hg, hb⟩
  obtain ⟨q, hq, he⟩ := GraphAPI.graph_FP k hQ
  have he' [Cur] (w) : (q w).toFields = Q := congrFun (congrFun he _) w
  intro f A
  refine split_aux (f := fun _ => f) hT ?_ ?_ (fun _ _ => .refl)
  · evt [hQ.per] with h
    exact fun w => Tube.per_tension _ _ (h w)
  · intro x hx j
    have h := ((k.settled hq).stem hx j).tension_sharp
    simp only [he'] at h
    apply h.mono
    unfold purse A
    dominance +defeq only [purse_aux hT hx, hT.sep]

theorem Graph.opDiff (hQ : T.Graph (0 : ℋ (X 0)) (fun _ => g) (fun _ => b) (fun _ => Q))
    (hT : T.Valid) (hg : T.Geometry (0 : ℋ (X 0)) (fun _ => g))
    (hb : T.IncomingOK (0 : ℋ (X 0)) (fun _ => b))
    {S : ℋ (X 4 → ℝ)} {v : ℋ (X 4 × ℝ → X 4)} (hp : Ev (Cyc.Per v))
    (ho : T.H (0 : ℋ (X 0)) (fun _ => Cyc.osc v) S)
    (hm : ∀ x : ℋ (X 4), T.In x →
      T.J (0 : ℋ (X 0)) (fun _ => Cyc.mean v) x (x 3) (T.s.edge T.R x) (S x)) :
    let f : ℋ (X 4 × ℝ → X 4) := g.opDiff T.s Q v
    let A : ℋ (X 4 → ℝ) := fun x =>
      S x * T.s.ℓ ^ (0.99 : ℝ) * T.s.dt (x 3) ^ (0.95 : ℝ)
    Ev (Cyc.Per f) ∧
      T.H (0 : ℋ (X 0)) (fun _ => Cyc.osc f) (fun x => A x / T.s.ℓ ^ 2) ∧
      T.Edg (0 : ℋ (X 0)) (fun _ => Cyc.mean f) (fun x => A x * T.s.W T.R x ^ 2) := /-impl-/ by
  have k : Kit T (0 : ℋ (X 0)) (fun _ => g) (fun _ => b) := ⟨hT, hg, hb⟩
  obtain ⟨q, hq, he⟩ := GraphAPI.graph_FP k hQ
  have he' [Cur] (w) : (q w).toFields = Q := congrFun (congrFun he _) w
  intro f A
  refine split_aux (f := fun _ => f) hT ?_ ?_ ?_
  · evt [hp, hQ.per] with hp h
    exact fun w => Tube.per_opDiff _ _ (h w) hp
  · intro x hx j
    have a := fuse_h hT hx ho 0
    simp only [pow_zero, mul_one] at a
    have hv : (Fuse T (0 : ℋ (X 0)) x).J (fun _ => v) (S x) :=
      (a.add (Phase.Base.lift (hm x hx))).equal (Ev.all fun _ _ => (sub_add_cancel ..).symm)
    have h := ((k.settled hq).stem hx j).op_diff hv
    simp only [he'] at h
    apply h.mono
    unfold purse A
    dominance +defeq only [purse_aux hT hx, hT.sep]
  · intro x hx
    dominance only [hT.sep, hT.W x]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test
