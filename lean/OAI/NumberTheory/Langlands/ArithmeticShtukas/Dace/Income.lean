module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Rose
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cup
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Dock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Air
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Winch

/-!
# Income from a cup

Recipe layer: a single arbitrary Recipe; *no* lease or room ticket
asked. Assumption is already an earning witness. Thus supplies
the Rose for the chosen meter, including after enlargement.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace



set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply PIT Emission Cache Cuisine Tide Stereo
open Podium Galley DG _root_.CategoryTheory
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

open Probe
variable [Db.Law]

variable {F : Face} {σ : Type} [Fintype σ] {p : Lab.Stencil σ F} {d : σ → ℕ}
    {L : Layout S}

structure Income (c : Cup a.port a.recd F p d) (h : c.Good L)
    (ρ : Jacquard a M) (Ω : M) (ℓ : Qty)
    (q : Row M (a.dock F L).D.Obj)
    (v : a.bow.Cell F L) (i : q.src ⟶ (a.dock F L).cell v.y v.X)
    (t : Line ℚ d)
    {b : LotBatch a}
    (f : Tape a.bow.M (c.aperture.box v.y v.X t) b) : Prop where
  here :
    let s := c.aperture.snapshot (a.dock F L) 1 t
    Rose ρ Ω ℓ (q.map s) (c.aperture.pupil (a.dock F L) 1 v t)
      (s.map i) f
  there {N : Layout S} (k : Wind L N) :
    k.motion = none →
    (a.dock F N).Open → c.aperture.Opens (a.dock F N) →
    let w : Winch a.bow F L N := .boost k
    let m := (w.send (a.dock F L) (a.dock F N)).h
    let s := c.aperture.snapshot (a.dock F N) 1 t
    Rose ρ Ω ℓ ((q.map m).map s)
      (c.aperture.pupil (a.dock F N) 1 ⟨w.word v.y, v.X⟩ t)
      (s.map (m.map i ≫ w.line _ _ v.y v.X)) f

class IncomeLaw : Prop where
  income {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] [Db.Law]
    {S : Store} {r : S.Routes} [S.Pulls]
    {a : Room K r} [a.U.CI] {M : Type} [GeneralizedBooleanAlgebra M]
    {s : ℕ → ℕ} {F : Face} {σ : Type} [Fintype σ] {p : Lab.Stencil σ F} {d : σ → ℕ}
    {L : Layout S}
    (c : Cup a.port a.recd F p d) (h : c.Good L)
    {ρ : Jacquard a M} {Ω : M} {ℓ : Qty}
    {q : Row M (a.dock F L).D.Obj}
    (v : a.bow.Cell F L) (i : q.src ⟶ (a.dock F L).cell v.y v.X)
    (t : Line ℚ d) {b : LotBatch a}
    (f : Tape a.bow.M (c.aperture.box v.y v.X t) b) :
    (a.years L).Grown a.U a.btn s F a.recd →
    (a.dock F L).Open → c.aperture.Opens (a.dock F L) →
    Stand.Earns (a.years L) a.U a.recd F ρ Ω q
      (a.bow.name F L v) i (h.tick t) ℓ b f →
    Income c h ρ Ω ℓ q v i t f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
