module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Wax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Cargo

/-!
# Through-duration shortening error

Integral arithmetic slot ranks. Bit estimate ⇒ general bounded
integer offsets ⇒ spill rank by factoring the patch contrast.
These are low ranks **before** taking any real costs, through
the duration used in the path argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail

open _root_.CategoryTheory CategoryTheory P2 Log Hol P5.Lie
open scoped ENNReal

open Swatch PathBand

variable {C : Context} {B : Bead C} {τ : ℕ} (r : B.Rail τ) (p : Nat.Primes)

/-- Slot rank bound on a mixture. Graded; as usual we allow all heights
paying for the grade. -/
structure Spill (n d : ℕ) (s : ℝ) (f : B.Blend) : Prop where
  paid : r.Allowed p d f
  bound (k l : ℕ) (le : k+d ≤ l) : C.R.rankA.raw (r.slip k l (Hol.N n) f) ≤ s

namespace Spill

variable {r p} {n d e : ℕ} {s t : ℝ} {f g : B.Blend}

lemma zero : r.Spill p n d 0 0 where
  paid := .zero
  bound _ _ _ := by simp [slip, skim_zero]

lemma add (a : r.Spill p n d s f) (b : r.Spill p n d t g) :
    r.Spill p n d (s+t) (f+g) where
  paid := a.paid.add b.paid
  bound k l le := by
    rw [slip, map_add, B.skim_add (a.paid.skims le) (b.paid.skims le)]
    exact (C.R.rankA.raw_add_le ..).trans (add_le_add (a.bound k l le) (b.bound k l le))

lemma mul (a : r.Spill p n d s f) (b : r.Allowed p e g) :
    r.Spill p n (d+e) s (f*g) where
  paid := a.paid.mul b
  bound k l le := by
    have h : (k+e)+d ≤ l := by omega
    rw [slip, map_mul, B.skim_mul (a.paid.skims h) (b.skims (k := k) le_rfl)]
    exact (C.R.rankA.raw_comp_le_right ..).trans (a.bound _ _ h)

lemma left (a : r.Allowed p d f) (b : r.Spill p n e s g) :
    r.Spill p n (d+e) s (f*g) where
  paid := a.mul b.paid
  bound k l le := by
    have h : (k+e)+d ≤ l := by omega
    rw [slip, map_mul, B.skim_mul (a.skims h) (b.paid.skims (k := k) le_rfl)]
    exact (C.R.rankA.raw_comp_le_left ..).trans (b.bound k _ le_rfl)

lemma double (a : r.Spill p n d s f) : r.Spill p n d s (f+f) where
  paid := a.paid.add a.paid
  bound k l le := by
    rw [slip, map_add, B.skim_add (a.paid.skims le) (a.paid.skims le)]
    let x := r.slip k l (Hol.N n) f
    change C.R.rankA.raw (x + x) ≤ s
    rw [show x+x = (𝟙 _ + 𝟙 _) ≫ x by simp]
    exact (C.R.rankA.raw_comp_le_right ..).trans (a.bound k l le)


lemma of_bit {α : Type} {ink : Cards α ℤ →+ B.Blend}
    (h : ∀ x, Bit x → r.Spill p n d s (ink x))
    (j : ℕ) (x : Cards α ℤ) (b : ∀ i γ, 0 ≤ x i γ ∧ x i γ < 2^j) :
    r.Spill p n d (j*s) (ink x) := by
  induction j generalizing x with
  | zero =>
    have z : x = (0 : Cards α ℤ) := by
      ext i γ : 2
      specialize b i γ
      rw [pow_zero] at b
      change _ = 0
      omega
    rw [z, map_zero, Nat.cast_zero, zero_mul]
    exact zero
  | succ j ih =>
    let tail i := (x i).map (· / 2)
    let low i := (x i).map (· % 2)
    rw [show x = (tail + tail) + low from ?_, map_add, map_add,
      Nat.cast_succ, add_mul, one_mul]
    · apply add (double (ih tail ?_)) (h low ?_)
      · intro i γ
        specialize b i γ
        rw [pow_succ] at b
        change 0 ≤ x i γ / 2 ∧ x i γ / 2 < _
        omega
      · intro i γ
        change x i γ % 2 = 0 ∨ x i γ % 2 = 1
        omega
    · ext i γ : 2
      change _ = x i γ / 2 + x i γ / 2 + x i γ % 2
      omega

end Spill

def bitFee (C : Context) (n : ℕ) : ℝ := (3 / C.R.b) / (Hol.D n)^2

variable {F : Finset (Place ℚ)} {σ : Bool} {n : ℕ}


lemma bit_spill {L : Bridge} (w : B.WickPlay F L) (v : L.Cloud n σ)
    {x} (b : Bit x) :
    r.Spill p n 1 (bitFee C n) (((w.pair σ).contrast (r.spine p) v).ink x) where
  paid := (r.chill p (fun _ : Unit => w) (fun _ => v)).bleak.bit.mem ⟨(), x, b⟩
  bound k l le := contrast_rank B w v
    (r.contrast_bit p w v ⟨x, b⟩)
    (g := r.height k) (h := r.height l) (by simpa using r.diff le)

def depth (p : Nat.Primes) (n : ℕ) := p.val * n^2 * 2

lemma two_depth : (mord p n : ℤ)^2 ≤ 2^depth p n := by
  rw [depth, pow_mul, pow_mul, mord, Nat.cast_pow]
  have : (p.val : ℤ) ≤ 2^p.val := by exact_mod_cast (Nat.lt_two_pow_self).le
  gcongr

variable {V : Shape} {rules : LabelRules V} {k : ℕ} {x : V → ℤ}
  {v : Voyage V n}

lemma lot_spill (g : v.Good rules p x k F) (w : B.WickPlay F v.B) (σ l) :
    r.Spill p n 3 (depth p n * bitFee C n)
      ((v.trim σ).lot (w.pair σ) l - (v.full σ).lot (w.pair σ) l) := by
  rw [v.parcel _ (r.spine p)]
  have h := r.chill p (fun _ : Unit => w) (fun _ => v.c σ)
  refine Spill.mul (Spill.left (d := 1) (e := 1) (h.eligible.mem () 1) ?_) (h.c.mem ())
  refine Spill.of_bit (fun _ b => r.bit_spill p w _ b) _ _ (fun i γ => ?_)
  have z := g.offset σ i l
  exact ⟨z.1, z.2.trans_le (two_depth p)⟩

def bill (C : Context) (p : Nat.Primes) (n : ℕ) :=
  2 * (depth p n * bitFee C n)

lemma trim_spill (g : v.Good rules p x k F) (w : B.WickPlay F v.B) (l) :
    r.Spill p n 3 (bill C p n)
      (Voyage.cargo w.pair v.trim l - Voyage.cargo w.pair v.full l) := by
  unfold Voyage.cargo bill
  rw [← Finset.sum_sub_distrib, Fintype.sum_bool, two_mul]
  exact (lot_spill r p g w true l).add (lot_spill r p g w false l)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail
