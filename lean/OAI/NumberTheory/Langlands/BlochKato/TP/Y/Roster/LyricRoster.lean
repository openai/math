module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Carol
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Pitch

/-!
# Three kinds of replies (mixed, root, leaves) and coefficients

The extra multiplier can be arbitrary; only the *final*
coefficients need controlling by the roster size bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

structure Roster (ι : Type) {V : Type} (wt : V → ℝ) where
  p : V
  q : ι → V
  hp : wt p = 1
  hq (i) : wt (q i) = 1
  a : ℕ
  b : ℤ
  c : ι → ℤ
  f : ℤ
  r : ℝ
  hr : 1 ≤ r
  fb : |((f*b : ℤ) : ℝ)| ≤ r
  fc (i) : |((f*c i : ℤ) : ℝ)| ≤ r
  ff : |(f : ℝ)| ≤ r

namespace Roster
variable {ι V X : Type} {wt : V → ℝ}
variable (r : Roster ι wt)

def table (g x : X) (y : ι → X) : Option (Option ι) → X
  | none => g
  | some none => x
  | some (some i) => y i

def coef := table (-r.f) (r.f*r.b) (fun i => -(r.f*r.c i))

theorem bound (j) : |(r.coef j : ℝ)| ≤ r.r := by
  rcases j with _|(_|i)
  · simpa only [coef,table,Int.cast_neg,abs_neg] using r.ff
  · exact r.fb
  · simpa only [coef,table,Int.cast_neg,abs_neg] using r.fc i

variable [Fintype ι] [AddCommGroup X]

def row (x : X) (y : ι → X) :=
  (r.f*r.b) • x - ∑ i, (r.f*r.c i) • y i

theorem expand (v : Option (Option ι) → X) :
    ∑ j, r.coef j • v j =
      r.row (v (some none)) (fun i => v (some (some i))) - r.f • v none := by
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [coef,table,neg_smul,Finset.sum_neg_distrib,row]
  abel

theorem row_sub (x x' : X) (y y' : ι → X) :
    r.row (x-x') (fun i => y i-y' i) = r.row x y - r.row x' y' := by
  simp_rw [row,smul_sub,Finset.sum_sub_distrib]
  abel

theorem row_maps {Y : Type} [AddCommGroup Y] (f : X →+ Y) (x : X) (y : ι → X) :
    f (r.row x y) = r.row (f x) (fun i => f (y i)) := by
  simp only [row,map_sub,map_zsmul,map_sum]

variable [AddCommGroup V] [Module ℚ V]

def mixed (M : ℕ) :=
  (r.b • tone M r.p r.a, -(∑ i, r.c i • tone M (r.q i) r.a))

def shifts (M : ℕ) :=
  table (r.mixed M) (tone M r.p r.a, 0) (fun i => (0,tone M (r.q i) r.a))

theorem cancel (M) : ∑ j, r.coef j • r.shifts M j = 0 := by
  rw [r.expand,sub_eq_zero]
  simp only [shifts,table,row,mixed]
  apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,mul_smul,Finset.smul_sum]

variable {M : ℕ} [NeZero M]

omit [Fintype ι] in
private theorem scale (x : V) : M • tone M x r.a = r.a • x := by
  rw [tone,smul_comm M,whisper_cancel (NeZero.pos M)]

theorem scale_x : M • (r.mixed M).1 = r.a • r.b • r.p := by
  simp only [mixed]
  rw [smul_comm M,r.scale,smul_comm]

theorem scale_y : M • (r.mixed M).2 = -(r.a • ∑ i, r.c i • r.q i) := by
  simp only [mixed]
  rw [smul_neg,Finset.smul_sum,Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm M,r.scale,smul_comm]

end Roster

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
