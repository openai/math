module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Price
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Rules
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Transmitter

/-!
# Building a first system

Above an entropy geometry with C02's Transmitter, using a chosen coefficient field K.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First

open Tape OAI.NumberTheory.HeckeWeil AR Ent OAI.NumberTheory.RankCircuits

/-- A standard modulus of prescribed width. -/
def standard (w : ℝ) := radix ⟨2,Nat.prime_two⟩ w

variable [IntegralAPI] [RecognitionAPI.{1}]
variable {F : NF} {M : WeightPlan}

abbrev reg (K : NF) (d : Dim M) (w : ℝ) := label K d (standard w)

variable (S : Sys M.scale (weight F)) (K : NF)

abbrev obj (d : Dim M) (w : ℝ) := S.arith (reg K d w)

/-- Data extending the prescribed tapes. -/
structure Kit where
  le : K ≤ F
  gal : IsGalois ℚ K
  mat {d e} : IMat d e → (w u : ℝ) → Arrow (obj S K d w) (obj S K e u)
  slot (d : Dim M) (w : ℝ) (B : Box) (g : Gal(K/ℚ)) : (obj S K d w).L
  beta (d : Dim M) (w : ℝ) (B : Box) (g : Gal(K/ℚ)) (v : FinPlace F) (t : ℝ) :
    Win ((obj S K d w).Y v) t
  radial {d e : Dim M} (A : IMat d e) (w : ℝ) (v : FinPlace F) (t : ℝ) :
    Pull (Win ((obj S K d w).Y v) t) (Win ((obj S K e w).Y v) t)

variable {S K}

/-- First system above the prescribed geometry. -/
abbrev Kit.born (k : Kit S K) : First where
  big := F
  K := K
  le := k.le
  galois := k.gal
  M := M
  arith := obj S K
  mat := k.mat
  slot := k.slot
  beta := k.beta
  radial := k.radial

/-- First system theorem. -/
class Factory [IntegralAPI] [RecognitionAPI.{1}] : Prop where
  get {F : NF} {M : WeightPlan} {C : ℝ} {S : Sys M.scale (weight F)}
    (hc : 0 < C) (hF : FieldOK F) (hs : S.FullEA)
    (t : Transmitter F M C S)
    {K : NF} (hK : FieldOK K) (h : K ≤ F) :
    ∃ k : Kit S K, k.born.Valid ∧ k.born.Price C

end OAI.NumberTheory.BSD.RADCOM.First
