module

public import OAI.NumberTheory.Langlands.AG.Cup.API
public import OAI.NumberTheory.Langlands.AG.Cup.Slim

/-!
# Cup induction

To check identification of cup with another value, it suffices to
check closure of the identification under the constructors of `Tally`:
bases, cutting by proper sections into closed substages, pushing from
closed substages of same dimension, and linearity.

`Tally` is both sound (`Tally.cup_eq`) and complete (see
`AG.Cup.TallyBuild`, requiring standard ECy API).

-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Cup

open Space GD

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
variable {O X Y : Space k} {G : GD O} {H : GD X} {I : GD Y} {f : X ⟶ O}
variable {d m n : ℤ}

/-- In-range intersection problem. -/
structure Ticket (G : GD O) (d : ℤ) (n : ℤ) (H : GD X) (f : X ⟶ O)
    (ls : List H.lineR) : Prop extends Stage G H f where
  dim : DimLE X n
  len : n = d + ls.length
  port : ∀ x ∈ ls, x ∈ port H

/-- Computation of an intersection by recursive cuts.
Use induction on a proof of this, generalizing any auxiliary datum
(e.g. a closed embedding into a fixed larger stage). -/
inductive Tally (μ : Degree G d) :
    {X : Space k} → {n : ℤ} → (H : GD X) → (X ⟶ O) → List H.lineR →
    ECy X n → ℝ → Prop
  | base {X : Space k} {f : X ⟶ O} {H : GD X} (t : Ticket G d d H f []) (w : Whole X d)
      (z : ECy X d) : Tally μ H f [] z (μ.cup.app H f [] z)
  | zero {X : Space k} {n : ℤ} {H : GD X} {f : X ⟶ O} {ls : List H.lineR}
      (t : Ticket G d n H f ls) : Tally μ H f ls (0 : ECy X n) 0
  | add {X : Space k} {n : ℤ} {H : GD X} {f : X ⟶ O} {ls : List H.lineR}
      {z z' : ECy X n} {r s : ℝ}
      (a : Tally μ H f ls z r) (b : Tally μ H f ls z' s) :
      Tally μ H f ls (z+z') (r+s)
  | firstZero {X : Space k} {n : ℤ} {H : GD X} {f : X ⟶ O} {ls : List H.lineR}
      (t : Ticket G d n H f (0 :: ls)) (z : ECy X n) : Tally μ H f (0 :: ls) z 0
  | first {X : Space k} {n : ℤ} {H : GD X} {f : X ⟶ O} {ls : List H.lineR}
      {z : ECy X n} {x y : H.lineR} {r s : ℝ} (u : ℝ)
      (t : Ticket G d n H f ((x + u • y) :: ls))
      (a : Tally μ H f (x :: ls) z r) (b : Tally μ H f (y :: ls) z s) :
      Tally μ H f ((x + u • y) :: ls) z (r + u * s)
  | push {X Y : Space k} {n : ℤ} {H : GD X} {I : GD Y}
      {f : X ⟶ O} {j : Y ⟶ X} {ls : List H.lineR}
      (t : Ticket G d n H f ls) (w : Whole Y n)
      (hj : ClosedImm j) (F : Map I H j) (hF : Cart F)
      {z : ECy Y n} {r : ℝ}
      (a : Tally μ I (j ≫ f) (ls.map (linePull F)) z r) :
      Tally μ H f ls (ECy.push j z) r
  | cut {X Y : Space k} {m n : ℤ} {H : GD X} {I : GD Y}
      {f : X ⟶ O} {j : Y ⟶ X} {ls : List H.lineR}
      (D : Stroke H) (t : Ticket G d m H f (D.cl :: ls)) (w : Whole X m)
      (hm : m = n + 1)
      (hj : ClosedImm j) (hD : Set.range (ptMap j) = D.zeros)
      (F : Map I H j) (hF : Cart F)
      {z : ECy X m} {r : ℝ}
      (a : Tally μ I (j ≫ f) (ls.map (linePull F)) (ECy.cap (eulerAt D.s j) n z) r) :
      Tally μ H f (D.cl :: ls) z r

variable {μ : Degree G d} {ls : List H.lineR} {z : ECy X n} {r : ℝ}

lemma Tally.ticket (t : Tally μ H f ls z r) : Ticket G d n H f ls := by
  induction t <;> assumption

/-- Soundness of computation. -/
lemma Tally.cup_eq [ChartedAPI k] [API k]
    (t : Tally μ H f ls z r) (h : μ.Valid) :
    μ.cup.app H f ls z = r := by
  induction t with
  | base => rfl
  | zero => exact map_zero _
  | add _ _ ih ih' => rw [map_add, ih, ih']
  | firstZero => exact μ.cup.zero ..
  | first u _ _ _ ih ih' => rw [μ.cup.add, μ.cup.smul, ih, ih', smul_eq_mul]
  | push t _ hj F hF a ih =>
    rw [h.laws.push t.toStage t.dim a.ticket.charted a.ticket.dim
      (.of_closedImm a.ticket.charted t.charted hj) F hF t.port, ih]
  | cut D t _ hm hj hD F hF a ih =>
    rw [h.laws.cut t.toStage t.dim a.ticket.charted a.ticket.dim hm hj F hF D hD.ge
      (t.port _ List.mem_cons_self) (fun _ hs => t.port _ (List.mem_cons_of_mem _ hs)), ih]

end Cup
end OAI.NumberTheory.Langlands.AG
