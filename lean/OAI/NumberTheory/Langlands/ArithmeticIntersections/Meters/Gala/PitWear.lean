module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Pit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Overhead
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Exhibit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MarkSound
public import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-!
# Creditable marking criterion on any worn Tailor
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Reel Node _root_.Filter BLine
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

variable {E : Finset Nat.Primes} {g : Gala B E}
variable {p : E} {S : StudyOf p} {V : Region p}
variable {T : PlaceTower} {s : Story.Schedule} {a : Archive B}

namespace Gala

variable {U : UFrame ℕ}

/-- The same dial in a specified frame. -/
@[instance_reducible] def sky (g : Gala B E) (h : g.d.U = U) : Console U g.A :=
  g.dial.overhead h

lemma Valid.air (hg : g.Valid s T a) (h : g.d.U = U) :
    (g.sky h).Broadcasting E T s := by subst U; exact hg.broadcasts

namespace Pit

open Geometry.Langlands

variable (q : g.Pit s T a p S V) (e : (g.A.prime p).Eval)

open Selection Jensen

variable {K : LabelKit} {o : Loom K} {c : Crown U o.proto} {σ : Script K}

/-- Tap the raw sample points from this pit. -/
def tap (g : Gala B E) (f : Tailor o c σ) (t : PosReal) (j : g.d.Step p)
    {A} (x : σ.samples.Draw p A) :
    j.src ((g.d.L j.n).sensorRow (Rack.slot o c t A j.n)) :=
  x.eval (X := fun A => j.src ((g.d.L j.n).sensorRow (Rack.slot o c t A j.n)))
    (fun i => f.sample i t (g.d.lamp j))

def Credit (f : Tailor o c σ) (D : Stencil σ.samples) : Prop :=
  ∀ t A x, x ∈ D p S V A →
    Jensen.Funded (g.t.read p e).filter _ V q.gens (fun j z => tap g f t j (x z))

lemma host [TestAPI] {f : Tailor o c σ} {D : Stencil σ.samples}
    (h : g.d.U = U) (w : f.Ready T E s) (hd : D.Valid σ)
    (cred : q.Credit e f D) :
    q.Hosts e ((f.wear (g.sky h) E).mark D) := by

  subst U
  have hb := q.hg.broadcasts
  apply q.iUnion
  intro t
  have hv := w.valid hb
  have fire := hv.tape.toFired.run hv.stage t
  let P := (f.tape g.dial E).run t
  rintro _ _ (@⟨A,x,hx⟩)
  refine ⟨Run.tame_dab fire (hv.tape.correct t) p.2 e hd q.hv hx, ?_, ?_⟩
  · change HarmOn V (fun z => rk (P.dab e (x z)))
    have hz z := integral_displacement 0 (P.dab e (x z))
    have eq z := Run.law_dab fire p.2 e (x z)
    have eqn z : rk (P.dab e (x z)) = 0 := by
      have h := hz z
      erw [eq z] at h
      simpa using h.symm
    simp_rw [eqn]
    exact harmOn_const _
  · let R := g.t.read p e
    let s₀ := Rack.slot o c t A
    refine ⟨_, R.sensor s₀, _, cred t A x hx, fun z _ => ?_⟩
    suffices ∀ {A} (y : σ.samples.Draw p A), (g.t.read p e).flue.Rel
        (R.sensor (Rack.slot o c t A)) (fun j => tap g f t j y) (P.dab e y)
      from this (x z)
    rintro _ ⟨i⟩
    exact (w.toPaidUp.sampled hb p.2 i t).seen e p.2

end Pit
end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

