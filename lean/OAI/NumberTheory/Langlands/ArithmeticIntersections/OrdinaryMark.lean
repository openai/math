module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Ordinary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Valid
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rel.IntegratedLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.MarkSound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stencil.Valid.PrintsTame
import OAI.NumberTheory.Langlands.LMS.Disintegration.Geometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Tape.TapeRun

/-! # Registering stencil moves in the integrated marking -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith Meters ProbabilityTheory BLine

variable {B : Base}

namespace Marking
variable [HaveSys] {p : Nat.Primes}

/-- A motion registered for both evaluated and integrated Jensen.
Includes the bounded centered Gaussian law used in `realization:T:Jensen`.
The source `x` encodes all its evaluated versions by `sections`. -/
structure Registers (m : Marking B)
    (S : Study (Tilt p (Cp p))) (U : Set (BLine (Tilt p (Cp p))))
    {A : Row B.R.B} (x : Tilt p (Cp p) → (B.prime p).system A) : Prop where
  good z : (B.prime p).sections.Good (x z)
  mem ω : (fun z => (B.prime p).sections.rep (x z) ω) ∈ m p ω S U A
  ordinary : x ∈ m.ordinary p S U A
  bounded : ∃ M, ∀ z, pt z ∈ U → dist (x z) 0 ≤ M
  disp (z ω) :
    displacement 0 ((B.prime p).sections.rep (x z) ω) =
      gaussianReal 0 (dist (x z) 0 ^ 2).toNNReal

namespace Registers

open Geometry.Langlands

variable {m : Marking B} {S : Study (Tilt p (Cp p))} {U : Set (BLine (Tilt p (Cp p)))}
    {A : Row B.R.B} {x : Tilt p (Cp p) → (B.prime p).system A} (h : Registers m S U x)
include h

lemma mono {n : Marking B} (le : m p ≤ n p) : Registers n S U x where
  good := h.good
  mem ω := le _ _ _ _ (h.mem ω)
  ordinary := ordinary_mono_at le _ _ _ h.ordinary
  bounded := h.bounded
  disp := h.disp

lemma displacement_integrated (z) :
    displacement 0 (x z) = gaussianReal 0 (dist (x z) 0 ^ 2).toNNReal :=
  ((B.prime p).sections.rel_zero A).integrated_displacement
    ((B.prime p).sections.rel_rep _) (Filter.Eventually.of_forall (h.disp z))

lemma rank (z) : rk (x z) = 0 := by
  have a := integral_displacement 0 (x z)
  rw [h.displacement_integrated, integral_id_gaussianReal, LMS.rk_zero, sub_zero] at a
  exact a.symm

lemma rank_at (z ω) : rk ((B.prime p).sections.rep (x z) ω) = 0 := by
  have a := integral_displacement 0 ((B.prime p).sections.rep (x z) ω)
  rw [h.disp, integral_id_gaussianReal, LMS.rk_zero, sub_zero] at a
  exact a.symm

lemma norm_at (z ω) : dist ((B.prime p).sections.rep (x z) ω) 0 = dist (x z) 0 := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_comm _ 0, dist_comm (x z) 0, BTMetric.dist_eq_d₂, BTMetric.dist_eq_d₂,
    ← integral_sq_displacement, ← integral_sq_displacement, h.disp, h.displacement_integrated]

end Registers
end Marking

namespace Selection.Run
variable {K : LabelKit} [HaveSun] [Full B.R]
    {T : Script K} {F : Regs K.groupoid B.R} (P : Run B T F)
    {p : Nat.Primes}

def dabLoc {A : Lab K} (x : T.samples.Draw p A) :
    (B.prime p).system (F.row A) :=
  x.eval (X := fun A => (B.prime p).system (F.row A)) (P.sample)

variable {P} {E r k} (hf : P.Fired E r k) (hc : P.Correct E r k)
    (hp : p ∈ E) {d : Stencil T.samples}
    {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

private theorem rep_dabLoc (ω : (B.prime p).Eval) {A}
    (x : T.samples.Draw p A) :
    (B.prime p).sections.rep (P.dabLoc x) ω = P.dab ω x := by cases x; rfl

include hf hc hp

lemma register (hd : d.Valid T) (hV : S.Domain V)
    {A} {x : Tilt p (Cp p) → T.samples.Draw p A} (hx : x ∈ d p S V A) :
    Marking.Registers (P.mark d) S V (fun z => P.dabLoc (x z)) := by
  have ho z : dist (P.dabLoc (x z)) 0 ^ 2 = k.val * (x z).sq := by
    rw [← ((B.prime p).sections.avg_dist_zero_sq _).integral_eq]
    simp only [rep_dabLoc, (prints hf hc hp _ x).norm]
    simp
  have hm ω : (fun z => (B.prime p).sections.rep (P.dabLoc (x z)) ω) ∈
      P.mark d p ω S V _ := by
    simp only [rep_dabLoc]
    exact Stencil.Gen.mk x hx
  refine ⟨?_,hm, ⟨?_,fun ω => Or.inl (hm ω)⟩,?_,?_⟩
  · intro z
    have hs : ∀ {L} (y : T.samples.Draw p L), (B.prime p).sections.Good (P.dabLoc y) := by
      rintro _ ⟨i⟩
      exact hf.smooth hp i
    exact hs _
  · simp only [rep_dabLoc]
    exact hd.uniformTame_prints hV.isOpen hV.sub hx k
      (fun e => ⟨_,le_rfl,prints hf hc hp e x⟩) (fun e _ _ => law_dab hf hp e _)
  · obtain ⟨M,hM⟩ := (hd hV.isOpen hV.sub x hx).1
    refine ⟨√(k.val * M), fun z hz => ?_⟩
    apply Real.le_sqrt_of_sq_le
    rw [ho]
    exact mul_le_mul_of_nonneg_left (hM z hz) k.2.le
  · intro z ω
    rw [rep_dabLoc, law_dab hf hp, (prints hf hc hp ω x).norm, ho]

end Selection.Run

namespace Selection.Tape.Valid
variable {K : LabelKit} [HaveSun] [Full B.R]
    {T : Script K} {o : Loom K} {S : Stage B o} {P : Tape S T}
    {E} (h : P.Valid E)
include h

lemma register (hS : S.Valid) (t : PosReal)
    {d : Stencil T.samples} (hd : d.Valid T)
    {p} (hp : p ∈ E)
    {R : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))} (hV : R.Domain V)
    {A} {x : Tilt p (Cp p) → T.samples.Draw p A} (hx : x ∈ d p R V A) :
    Marking.Registers (P.mark d) R V (fun z => (P.run t).dabLoc (x z)) :=
  (Run.register (h.toFired.run hS t) (h.correct t) hp hd hV hx).mono
    (le_iSup (fun t => (P.run t).mark d) t p)

end Selection.Tape.Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections
