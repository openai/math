module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weld
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Pool

/-!
The seeds. Entries of any shining matrix (projection or Witt-valued signal),
recorded in compatible towers.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open P2 Refinement Log

variable (R : Realization) [R.World] {z : ℝ} {c p : Nat.Primes}
  {d : Plain (Axis z)} {l : Lamp c p (Axis z)}

abbrev strip (hd : Firm R.ref d) := (R.frame.raw (hd.home R)).shape

abbrev cell (h : Ready R.ref d l) (n : ℕ) :
    Matrix (strip R h.firm) (strip R h.firm) (End (R.Wmod (c.val ^ n))) :=
  (shine R n h).coeHom.matrix

theorem cell_red (h : Ready R.ref d l) {m n : ℕ} (le : m ≤ n) :
    (cell R h n).map (R.red (pow_dvd_pow c.val le)) = cell R h m :=
  Entrywise.eq (shine_red R h le).matrix

def seedsMatrix (h : Ready R.ref d l) :
    Matrix (strip R h.firm) (strip R h.firm) (R.Fi c) :=
  Matrix.of fun i j => R.mkFi c (fun n => cell R h n i j)
    (fun _ _ le => congrArg (fun a => a i j) (cell_red R h le))

theorem seeds_red (h : Ready R.ref d l) (i j) (n : ℕ) :
    R.redF c n (seedsMatrix R h i j) = cell R h n i j :=
  by simp [seedsMatrix]

def harvest (z : ℝ) (c p : Nat.Primes) : Pool R z c :=
  ⟨{w | ∃ (d : Plain (Axis z)) (l : Lamp c p (Axis z)) (h : Ready R.ref d l)
      (i j : strip R h.firm),
      w = (needs R.ref d l, seedsMatrix R h i j)}, by
    constructor
    · rintro _ ⟨d,l,h,i,j,rfl⟩
      apply (R.mem_paletteFi ..).mpr
      intro n
      dsimp only
      rw [seeds_red]
      exact shine_over R n h i j
    · rintro _ _ ⟨d,l,h,i,j,rfl⟩ ⟨e,m,h',k,a,rfl⟩ hd
      apply R.redF_ext
      intro n
      dsimp only
      rw [map_mul,map_mul,seeds_red,seeds_red]
      exact shine_entries R n h h' hd i j k a⟩

theorem harvest_has (h : Ready R.ref d l) (i j) :
    (harvest R z c p).Has (needs R.ref d l) (seedsMatrix R h i j) :=
  ⟨_,_,h,i,j,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
