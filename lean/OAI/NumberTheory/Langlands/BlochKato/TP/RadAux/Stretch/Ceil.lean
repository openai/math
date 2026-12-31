module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Integer
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Room with an integer ceiling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter Topology

namespace RadAux.Stretch

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable {A : Shape B ℕ} {D : Band → U → ℝ → ℝ} (h : A.Integral E D)
variable {I J : Band} {p q : U} {s t : ℝ} {x y : R}

def room (A : Shape B ℕ) (I : Band) (p : U) (t : ℝ) := A.level I p ⌈t⌉₊

omit [Module ℝ U] in
@[simp] theorem room_nat (A : Shape B ℕ) (I : Band) (p : U) (k : ℕ) :
    room A I p k = A.level I p k := by simp [room]

include h

theorem room_le (hi : I.Pos) (p : U) (t : ℝ) :
    room A I p t ≤ B.wire I p :=
  (h.mono hi le_rfl le_rfl (Nat.zero_le _)).trans (h.zero hi p).le

theorem room_wire (hi : I.Pos) (p : U) (ht : t ≤ 0) :
    room A I p t = B.wire I p := by rw [room, Nat.ceil_eq_zero.mpr ht, h.zero hi]

theorem room_mono (hj : J.Pos) (hi : I ≤ J) (hp : p ≤ q) (st : t ≤ s) :
    room A I p s ≤ room A J q t := h.mono hj hi hp (Nat.ceil_mono st)

theorem room_mul (hi : I.Pos) (hj : J.Pos)
    (hx : x ∈ room A I p s) (hy : y ∈ room A J q t) :
    x*y ∈ room A (I+J) (p+q) (s+t) :=
  h.mono (show (I+J).Pos from add_pos hi hj) le_rfl le_rfl (Nat.ceil_add_le s t)
    (h.mul hi hj hx hy)

theorem lim (hi : I.Pos) (p : U) (ht : 0 ≤ t) (i : ℕ) :
    Tendsto (fun n : ℕ => D I p ((⌈n • t - i⌉₊ : ℝ) / n)) atTop (𝓝 (D I p t)) := by
  refine (h.continuous hi p t ht).tendsto.comp ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
    Set.mem_Ici.mpr (by positivity)⟩
  have b (c : ℝ) : Tendsto (fun n : ℕ => t + c / n) atTop (𝓝 t) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat c).const_add t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (b (-i)) (b 1) ?_ ?_
    <;> filter_upwards [eventually_gt_atTop 0] with n hn
    <;> have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    <;> rw [nsmul_eq_mul, show ∀ c : ℝ, t + c / n = (n*t + c)/n from fun c => by
          rw [add_div, mul_div_cancel_left₀ _ hn'.ne'], div_le_div_iff_of_pos_right hn']
  · exact Nat.le_ceil _
  · exact (Nat.cast_le.mpr (Nat.ceil_mono (sub_le_self ((n:ℝ)*t)
      (Nat.cast_nonneg i)))).trans (Nat.ceil_lt_add_one (mul_nonneg hn'.le ht)).le

omit h in
theorem ceil_minus {a : ℝ} (ha : 0 ≤ a) : (⌈a-1⌉₊ : ℝ) ≤ a := by
  rcases le_total (a-1) 0 with b|b
  · simpa only [Nat.ceil_eq_zero.mpr b, Nat.cast_zero]
  · linarith [Nat.ceil_lt_add_one b]

end RadAux.Stretch
end OAI.NumberTheory.Langlands.BlochKato.TP
