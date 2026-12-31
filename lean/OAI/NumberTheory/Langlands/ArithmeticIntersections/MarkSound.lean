module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Prints
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stencil.Valid.PrintsTame
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder

/-! # Tameness and antitonicity of run markings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run
open Arith Meters ProbabilityTheory
variable {K : LabelKit} {B : Base} [HaveSys] [LengthComplete B.R.G]
    {T : Script K} {F : Regs K.groupoid B.R} (P : Run B T F)
    {p : Nat.Primes} (ω : (B.prime p).Eval) {A : Lab K}

def dab (x : T.samples.Draw p A) : ω.system (F.row A) :=
  x.eval (X := fun A => ω.system (F.row A)) (P.eval ω)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run
open Arith Meters ProbabilityTheory
variable {K : LabelKit} {B : Base} [HaveSun] [Full B.R]
    {T : Script K} {F : Regs K.groupoid B.R} {P : Run B T F}
    {E r k} (hf : P.Fired E r k) (hc : P.Correct E r k)
    {p : Nat.Primes} (hp : p ∈ E) (ω : (B.prime p).Eval) {A : Lab K}

include hf hp in
lemma law_dab (x : T.samples.Draw p A) :
    displacement 0 (P.dab ω x) = gaussianReal 0 (dist (P.dab ω x) 0 ^ 2).toNNReal := by
  cases x with
  | mk i => exact hf.sampleGaussian hp ω i

include hf in
lemma zero_castEval (A) : (P.castEval ω).anchor A 0 = 0 := by
  change (B.prime p).sections.rep ((B.prime p).canSun (P.line A 0)) ω = 0
  rw [hf.lines.rail.zero, LMS.Solar.map_zero, LMS.Sections.rep_zero_exact]

include hf hc hp

lemma prints (x : Tilt p (Cp p) → T.samples.Draw p A) :
    Prints T x (fun z => P.dab ω (x z)) k := by
  have hh : (P.castEval ω).GoodAt r k .always :=
    fun _ _ _ _ h => hc hp ω h trivial
  exact Play.GoodAt.prints hh k.2.le (zero_castEval hf ω) x

variable {d : Stencil T.samples} (hd : d.Valid T) {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

include hd in
lemma tame_dab (hV : S.Domain V) {x : Tilt p (Cp p) → T.samples.Draw p A}
    (hx : x ∈ d p S V A) :
    Jensen.TameOn V (fun z => P.dab ω (x z)) :=
  hd.tame_prints hV.isOpen hV.sub hx (prints hf hc hp ω x)
    (fun _ _ => law_dab hf hp ω _)

include hd in
lemma soundAt (ha : ∀ p S, Antitone (d p S)) : Marking.SoundAt (P.mark d) p where
  tame e _ _ hV := by
    rintro _ _ ⟨x,hx⟩
    exact tame_dab hf hc hp e hd hV hx
  anti e _ _ _ _ _ h := by
    rintro _ _ ⟨x,hx⟩
    exact Meters.Stencil.Gen.mk x (ha _ _ h _ hx)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
variable [LMS.RevalueAPI.{0}] {B : Base} {p : Nat.Primes} {I : Sort*}
    {m : I → Marking B}

lemma soundAt_join_family (h : ∀ i, SoundAt (m i) p) : SoundAt (⨆ i, m i) p where
  tame e _ _ hU _ _ hx := by
    simp only [iSup_apply] at hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact (h i).tame e hU hi
  anti e _ _ _ hU hV hsub := by
    simp only [iSup_apply]
    exact iSup_mono (fun i => (h i).anti e hU hV hsub)

lemma sound_join_family (h : ∀ i, Sound (m i)) : Sound (⨆ i, m i) :=
  fun p => soundAt_join_family (fun i => h i p)
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
