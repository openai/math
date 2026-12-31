module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Wheel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.EtchHeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.RubbingOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel

/-!
# Portrait at redshift: a raw positive digit model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Digit Measurements PosModel

lemma stony_iff {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] {U : DShell p D} :
    Stony U ↔ Positive U := by
  constructor
  · intro h
    obtain ⟨_,_,hb⟩ := h.bounded
    exact ⟨h.shell, fun u hu => by simpa [Digit.shift_zero] using (hb hu).2⟩
  · rintro ⟨h,h'⟩
    obtain ⟨_,b,hb⟩ := h.bounded
    exact ⟨h, max b 0, le_max_right _ _, fun u hu =>
      ⟨(Digit.shift_anti (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)).trans
        (hb hu).1, by simpa [Digit.shift_zero] using h' u hu⟩⟩

lemma Stony.std [PeriodAPI] (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D]
    [Finite D] [PPower p D] : Stony (physical p D).std :=
  stony_iff.mpr ⟨isShellOn_std, fun _ _ => le_rfl⟩

open Epoch
variable {p : Nat.Primes} {N I : Type} [Finite I] {r : Epoch p N}
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C (Shelf I)} [L.Law]
variable [VerticalSystem] [Nontrivial N]

def Belt.watts (B : Belt I) (t : I → ℝ) :=
  ∑ᶠ i, (B.spool i).rate * Real.exp (t i) ^ 2

namespace Stand

variable (w : Stand L r) (k : w.film.price.Recovery)
variable (B : Belt I) (f : Wheel) (t : I → ℝ)

@[instance_reducible] def fresco : PosModel p k.S where
  row D := (B.wire L).row (f.page D.lab)
  read D U := w.printWheel k B f D.lab (fun i => r.rub (t i) U)

namespace Scans

variable {w k} (s : w.Scans k)
include s
variable [PacketAPI] [PeriodAPI] [Digit.RowAPI]
variable (D E : ALab finiteKit) [PPower p D] [PPower p E]

lemma fresco_show {U : DShell p D} (hU : Stony U)
    {x : I → r.Clip (fun _ => D)}
    (hx : ∀ i, r.Etch (x i) (rescale (t i) U)) :
    (w.fresco k B f t).read D U = w.printWheel k B f D.lab x := by
  have h i := (r.rub_rubbed (t i) hU).etch
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  refine (s.dist_wheel B f D.lab (fun i => (h i).tame) (fun i => (hx i).tame)
    (fun i => (h i).curve (hx i))).trans ?_
  simp_rw [fun i => (physical p D).dSq_self (hx i).valid]
  simp

lemma fresco_direct {U : DShell p D} {V : DShell p E} (hU : Stony U) (hV : Stony V) :
    let M := w.fresco k B f t
    M.read (D.prod E) (Digit.direct U V) = k.S.act (B.serial f L D.lab E.lab)
      (k.S.mul (M.read D U) (M.read E V)) := by
  have h i := r.rub_rubbed (t i) hU
  have j i := r.rub_rubbed (t i) hV
  let : PPower p (D.prod E) := inferInstanceAs (PPower p (D × E))
  exact (s.fresco_show B f t (D.prod E) (hU.direct hV)
    (fun i => ((h i).direct (j i)).etch)).trans
    (s.mul_wheel B f D.lab E.lab (fun i => (h i).tame) (fun i => (j i).tame)).symm

theorem fresco_valid : (w.fresco k B f t).Valid (f.size * B.watts t) where
  nonneg := mul_nonneg f.size_nonneg
    (finsum_nonneg fun i => mul_nonneg (B.spool i).nonneg (sq_nonneg _))
  dist_sq D _ U V hU hV := by
    have h i := r.rub_rubbed (t i) (stony_iff.mpr hU)
    have j i := r.rub_rubbed (t i) (stony_iff.mpr hV)
    refine (s.dist_wheel B f D.lab (fun i => (h i).tame) (fun i => (j i).tame)
      (fun i => (h i).curve (j i))).trans ?_
    let := Fintype.ofFinite I
    simp only [Belt.watts, finsum_eq_sum_of_fintype, Finset.sum_mul, mul_assoc]
  zero D _ :=
    (s.fresco_show B f t D (Stony.std _ _) (x := fun _ => r.blank)
      (fun i => by rw [rescale_std]; exact r.blank_etch)).trans (s.blank_wheel B f D.lab)
  rank D _ U hU :=
    s.rank_wheel B f D.lab (fun i => (r.rub_rubbed (t i) (stony_iff.mpr hU)).tame)
  direct D E _ _ :=
    ⟨_, fun _ _ hu hv => s.fresco_direct B f t D E (stony_iff.mpr hu) (stony_iff.mpr hv)⟩

end Scans
end Stand
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
