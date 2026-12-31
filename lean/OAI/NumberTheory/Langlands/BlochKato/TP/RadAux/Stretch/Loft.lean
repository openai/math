module

public import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.Stretch.Ceil
public import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.DelaySize
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.PowerPair

/-!
# Inflating via bounded lag: subgroup operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace RadAux.Stretch

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable {A : Shape B ℕ} {D : Band → U → ℝ → ℝ} (h : A.Integral E D)
variable {I J : Band} {p q : U} {s t : ℝ} {x y : R}

def rack (hi : I.Pos) (p : U) (t : ℝ) : Delay R where
  entry n hn i := room A (I.stretch n hn) (n • p) (n • t - i)
  mono {_ _ _ _} e := room_mono h (hi.stretch ..) le_rfl le_rfl
    (sub_le_sub_left (Nat.cast_le.mpr e) _)
  mul {m n hm hn i j _ _} hx hy := by
    rw [Band.stretch_add _ _ _ hm hn, add_smul, add_smul, Nat.cast_add, add_sub_add_comm]
    exact room_mul h (hi.stretch ..) (hi.stretch ..) hx hy

def loft (hi : I.Pos) (p : U) (t : ℝ) := (rack h hi p t).lag

theorem mem (hi : I.Pos) :
    x ∈ loft h hi p t ↔ ∃ i : ℕ, ∀ n hn,
      x^n ∈ room A (I.stretch n hn) (n • p) (n • t - i) := Iff.rfl

theorem first (hi : I.Pos) (p : U) (t : ℝ) :
    (rack h hi p t).entry 1 one_pos 0 = room A I p t := by simp [rack, Band.stretch_one]

theorem le_wire (hi : I.Pos) (p : U) (t : ℝ) :
    loft h hi p t ≤ B.wire I p := by
  intro x hx
  obtain ⟨i,f⟩ := (mem h hi).mp hx
  simpa [Band.stretch_one] using room_le h (hi.stretch ..) _ _ (f 1 one_pos)

theorem nonpos (hi : I.Pos) (p : U) (ht : t ≤ 0) :
    loft h hi p t = B.wire I p := by
  refine le_antisymm (le_wire h hi p t) ?_
  rw [← room_wire h hi p ht, ← first h hi]
  exact (rack h hi p t).le_lag

theorem lower (hi : I.Pos) (st : t ≤ s) : loft h hi p s ≤ loft h hi p t := by
  intro x hx
  obtain ⟨i,f⟩ := (mem h hi).mp hx
  exact (mem h hi).mpr ⟨i,fun n hn => room_mono h (hi.stretch ..) le_rfl le_rfl
    (sub_le_sub_right (nsmul_le_nsmul_right st _) _) (f n hn)⟩

theorem stretch_add (I J : Band) (n : ℕ) (hn : 0 < n) :
    (I+J).stretch n hn = I.stretch n hn + J.stretch n hn := by
  ext <;> simp [mul_add]

theorem add_pos' (hi : I.Pos) (J : Band) : (I + J).Pos :=
  add_pos_of_pos_of_nonneg hi J.lo_nonneg

theorem mul (hi : I.Pos) (hj : J.Pos)
    (hx : x ∈ loft h hi p s) (hy : y ∈ loft h hj q t) :
    x*y ∈ loft h (add_pos' hi J) (p+q) (s+t) := by
  obtain ⟨i,f⟩ := (mem h hi).mp hx
  obtain ⟨j,g⟩ := (mem h hj).mp hy
  refine (mem h _).mpr ⟨i+j,fun n hn => ?_⟩
  rw [mul_pow, stretch_add, smul_add, smul_add, Nat.cast_add, add_sub_add_comm]
  exact room_mul h (hi.stretch ..) (hj.stretch ..) (f n hn) (g n hn)

theorem mul_wire (hi : I.Pos)
    (hx : x ∈ loft h hi p t) (hy : y ∈ B.wire J q) :
    x*y ∈ loft h (add_pos' hi J) (p+q) t := by
  obtain ⟨i,f⟩ := (mem h hi).mp hx
  refine (mem h _).mpr ⟨i,fun n hn => ?_⟩
  rw [mul_pow, stretch_add, smul_add]
  exact h.mul_wire (hi.stretch ..) (f n hn) (B.power_in_wire hy ..)

theorem pow (hi : I.Pos) (hx : x ∈ loft h hi p t)
    (m : ℕ) (hm : 0 < m) :
    x ^ m ∈ loft h (hi.stretch m hm) (m • p) (m • t) := by
  obtain ⟨i,f⟩ := (mem h hi).mp hx
  refine (mem h _).mpr ⟨i,fun n hn => ?_⟩
  rw [← pow_mul', Band.stretch_stretch, ← mul_smul, ← mul_smul]
  exact f _ _

theorem of_pow (hi : I.Pos) (hx : x ∈ B.wire I p) {n : ℕ} (hn : 0 < n)
    (hp : x ^ n ∈ room A (I.stretch n hn) (n • p) (n • t)) :
    x ∈ loft h hi p t := by
  refine (rack h hi p t).bounded_of_pow (hk := hn) (i := ⌈t⌉₊) ?_ ?_
  · simpa [rack, Band.stretch_one, room_wire h hi p (sub_nonpos.mpr (Nat.le_ceil t))]
  · simpa [rack] using hp

end RadAux.Stretch
end OAI.NumberTheory.Langlands.BlochKato.TP
