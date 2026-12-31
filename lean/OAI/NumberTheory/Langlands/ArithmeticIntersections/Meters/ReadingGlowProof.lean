module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ReadingGlow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Beam.BeamGlow

/-!
# Glow from pricing
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Measurements Story

variable {p : ℕ} [Fact p.Prime]

def Reading.beam [ProfileAPI] (x : Reading) (c : Crest) (ι : ℕ → x.F →+* Cp p) :
    Beam p x.lab Unit where
  t := ⟨x.a,x.b,2,c,x.a_pos,x.lt,x.le⟩
  read s := x.radio (ι s)
  side _ := ()
  weight := 1
  wt _ := rfl
  ok _ := x.radio_valid _
  valid _ := x.valid_game _

def Story.Cube.beam [ProfileAPI] (x : Cube) (ι : ℕ → x.F →+* Cp p)
    {E} (hx : x.Valid E) (hp : (⟨p,Fact.out⟩ : Nat.Primes) ∈ E) :
    Beam p x.letters Unit where
  t := ⟨x.a,x.b,p,.sharp,hx.a_pos,hx.lt,hx.b_small.le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Fact.out : p.Prime).two_le) hx.a_pos.le)⟩
  read s := x.radio (ι s)
  side _ := ()
  weight := x.q
  wt _ := rfl
  ok _ := x.radio_valid _
  valid _ := x.valid_game _ hx.a_pos (hx.dvd _ hp)

theorem readingGlow [VerticalSystem] [TestAPI] [Pricing] : ReadingGlow where
  reading l x c := by
    have g := (x.beam c (fun s => (l.e s).ang _)).glow l.r
    cases c <;> simp only [Reading.beam,one_mul,Timber.moment,pow_one] at g <;> exact g
  cube l x _ hx hp := (x.beam (fun s => (l.e s).ang _) hx hp).glow l.r

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
