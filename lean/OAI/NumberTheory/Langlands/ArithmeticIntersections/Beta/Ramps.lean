module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Belt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.ArithmeticGeometry.Langlands.TeichCp

/-!
# Chamber ramps

We use an explicit embedding parameter `ι` instead of requiring base
regularity throughout. For a regular base we take the one matching `e`
(`Base.matches_choice`) when the sector is right.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open ArithmeticGeometry.Langlands
open Arith Mixed

variable {p : Nat.Primes} {B : Base} {s : Spindle B.R} {T : PlaceTower}

namespace Belt

variable (L : Belt p s)

/-- Input conditions for the chamber ramp laws and marking. -/
structure Allows (T : PlaceTower) (a : Params p) (e : (B.prime p).Eval)
    (ι : L.b.F →+* Cp p) : Prop where
  fits : L.Fits a
  picks : e.Picks (B.place L.b.F (.finite L.b.v))
  matches' : B.Matches T e ι

/-- Stream on a belt: quotient then restriction. -/
def stream (d : Flow B s) (ι : L.b.F →+* Cp p) : Stream p (B.prime p) L.X where
  win y t := (((B.prime p).reduce 0 t).map L.inc).pull
    (((d.stream L.b.width p ι L.b.r).push (L.b.Q s) (L.b.proj s)).win y t)

variable [LMS.RevalueAPI.{0}]

/-- The moving ramp as a function of parameter and height. -/
def ramp (d : Flow B s) (e : (B.prime p).Eval)
    (ι : L.b.F →+* Cp p) (hx : 0 < L.X.rank) (z : C p) (t : ℝ) :
    e.system (L.X.row hx) :=
  (L.stream d ι).act e hx (cpTeich z) t

end Belt

variable [LMS.RevalueAPI.{0}]

inductive IsRamp (d : Flow B s) (T : PlaceTower) (p : Nat.Primes)
    (e : (B.prime p).Eval) (S : Study (C p)) (U : Set (BLine (C p))) :
    (A : Row B.R.B) → (C p → e.system A) → Prop where
  | play {a} {L : Belt p s} {ι} (h : L.Allows T a e ι) (D : Chamber a)
      (hx) {δ} (hδ : δ ∈ Set.Icc 0 a.margin) (sub : U ⊆ D.pad δ)
      (reg : S.WRegOn U cpTeich) :
      IsRamp d T p e S U _ (fun z ↦ L.ramp d e ι hx z (D.lift δ z))

def ramps (d : Flow B s) (T : PlaceTower) : Marking B :=
  fun p e S U A ↦ {x | IsRamp d T p e S U A x}

/-- Ramp marking admissibility: may adjoin the ramps alongside any
generators jointly meeting the motion laws. -/
def HasRamps (d : Flow B s) (T : PlaceTower) (p : Nat.Primes) : Prop :=
  ∀ m : Marking B, Marking.JointAt (d.marking T ⊔ m) p →
    Marking.JointAt (ramps d T ⊔ m) p

section

variable {L : Belt p s} {d : Flow B s} {e : (B.prime p).Eval} {S : Study (C p)} {U : Set (BLine (C p))}
  {a : Params p} {ι : L.b.F →+* Cp p}

lemma Belt.Allows.ramp_mem (h : L.Allows T a e ι) (d : Flow B s) (D : Chamber a)
    (hx) {δ} (hδ : δ ∈ Set.Icc 0 a.margin) (sub : U ⊆ D.pad δ)
    (reg : S.WRegOn U cpTeich) :
    (fun z ↦ L.ramp d e ι hx z (D.lift δ z)) ∈ ramps d T p e S U (L.X.row hx) :=
  IsRamp.play h D hx hδ sub reg

lemma ramps_antitone : Antitone (ramps d T p e S) := by
  rintro U V sub A f ⟨h,D,hx,hδ,hV,reg⟩
  exact IsRamp.play h D hx hδ (sub.trans hV) (fun n x hx ↦ reg n x (sub hx))

lemma Belt.ramp_bounds {z : C p} {t} (ht : 0 ≤ t) (hx) :
    L.ramp d e ι hx z t ∈ Set.Icc 0 (shift 0 t) := by
  constructor
  · rw [← e.pt_zero]
    exact e.pt_mono (Stream.nonneg _ _ ht)
  · rw [← e.pt_scalarLat]
    exact e.pt_mono (Stream.upper _ _ _)

lemma bounded_of_ramps [IsAlgClosed (C p)]
    {A} {x} (h : x ∈ ramps d T p e S U A) :
    ∃ M, ∀ z, BLine.pt z ∈ U → x z ∈ Set.Icc 0 (shift 0 M) := by
  cases h with
  | @play a L ι _ D hx δ _ sub _ =>
    refine ⟨a.peak + 2 * a.margin, fun z hz ↦ ?_⟩
    have h := D.pad_bounds (sub hz)
    rw [(D.harm_pad δ _ (sub hz)).extend_pt] at h
    have k := Belt.ramp_bounds (L := L) (d := d) (e := e) (ι := ι) (z := z) h.2.1.le hx
    exact ⟨k.1,k.2.trans (shift_mono le_rfl h.2.2.le)⟩

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
