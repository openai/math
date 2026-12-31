module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Bastion.Plot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Cloth.Linear

/-!
Full requests with polynomial tax.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

namespace Bastion

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {t b : ℝ}
variable {G : Plot M w a t} {Y : Raw p Ls} {x y : M.A v t} {τ : ℝ}
variable {J : Type} [Fintype J]
open Oscillator MvPolynomial

private def Small (P : Pad J) (Y : Poly p Var) (k : ℕ) : Prop :=
  ∀ d ∈ Y.support, P.deg d ≤ k

section

variable {P : Pad J} {U V : Poly p Var} {i j : ℕ}

private lemma plus (h : Small P U i) (k : Small P V i) :
    Small P (U+V) i :=
  fun d hd => (Finset.mem_union.mp (support_add hd)).elim (h d) (k d)

private lemma times (h : Small P U i) (k : Small P V j) :
    Small P (U*V) (i+j) := by
  intro d hd
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [show P.deg (x+y) = P.deg x + P.deg y by simp [Pad.deg, Finset.sum_add_distrib]]
  exact add_le_add (h x hx) (k y hy)

private lemma raised (h : Small P U i) (m : ℕ) :
    Small P (U^m) (m*i) := by
  induction m with
  | zero => simp [Small,support_one,Pad.deg]
  | succ m ih =>
    rw [pow_succ,Nat.succ_mul]
    exact times ih h

private lemma many {ι : Type} {s : Finset ι} {f : ι → Poly p Var}
    (h : ∀ k ∈ s, Small P (f k) i) : Small P (∑ k ∈ s, f k) i :=
  Finset.sum_induction f (fun x => Small P x i) (fun _ _ => plus) (by simp [Small]) h

end

variable {f : Loom J} (C : Cloth w f)

def bundle := ∑ j, C.x j

lemma taxes_full (G : Plot M w a t) (ht : τ ≤ 0) :
    C.Taxes τ (D.full (0,t) (G.raw (bundle C)) b)
      (D.full (0,t) (G.raw (bundle C)) (b+G.n*τ)) := by
  filter_upwards [eventually_all.mpr C.mild_x,
    (eventually_all_finset (Finset.range G.n)).mpr fun i hi =>
      C.mild_of_open (G.val i (Finset.mem_range.mp hi)).1.isOpen] with n x z
  rintro _ ⟨q,rfl⟩
  refine ⟨q*b,⟨q,rfl⟩,?_⟩
  filter_upwards [(D.c n).frame.cast_len q] with k hk l d hd
  have s : Small (C.pad n) (bundle C n l) 1 := by
    simp only [bundle,Finset.sum_apply]
    exact many fun i _ => x i l
  have g : Small (C.pad n) (G.raw (bundle C) n l) G.n := by
    simp only [Plot.raw,Pi.add_apply,Pi.pow_apply,Finset.sum_apply,Pi.mul_apply]
    refine plus (by simpa using raised s G.n) (many fun i hi => ?_)
    exact fun e he => le_trans (times (z i hi l) (raised s i) e he)
      (by simpa [add_comm] using Finset.mem_range.mp hi)
  change ((q:ℝ)*(b+G.n*τ)-q*b)*_ ≤ _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonpos_left
    (Nat.cast_le.mpr (raised g _ d hd)) ht)
  rw [Nat.cast_mul,hk]
  ring

end Bastion

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
