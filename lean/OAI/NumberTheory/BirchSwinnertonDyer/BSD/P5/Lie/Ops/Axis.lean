module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Sheet


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops

open Filter

variable {p : Nat.Primes} (O : Ops p)
variable {x y : Type} [Fintype x] [Fintype y] [DecidableEq y]
variable (E : Matrix x x O.A) (cp : Matrix y x O.F) (cr : Matrix y x O.R)
variable (s w : Subalgebra ℚ O.A) (u : Subalgebra ℚ O.F)

/-- Axis input (leading left generation). -/
def LeftAxis : Prop :=
  ∃ t : Type, ∃ _ : Fintype t, ∃ (v : Matrix x t O.F) (L : Matrix y t O.F),
    (∃ X Y, O.Sheet E cp cr s w v X Y) ∧
    Entries u L ∧ L * (cp * v).transpose = 1

/-- Integral generating pairs on this axis. -/
structure Squad where
  t : Type
  [fintype : Fintype t]
  k : ℕ
  X : ℕ → Matrix x t O.A
  Y : ℕ → Matrix y t O.A
  aiX (n) : O.AI (X n)
  aiY (n) : O.AI (Y n)
  game : O.Game E cr s w X Y
  badge : O.Badge id (fun n => cp * O.Fm (X n) - O.Fm (Y n))
  left : ∀ᶠ n in atTop, ∃ L : Matrix y t O.F,
    O.FI L ∧ Entries u L ∧ L * (O.Fm (Y n)).transpose = (p.val ^ k : ℕ) • 1

attribute [instance] Squad.fintype

variable {O E cp cr s w u} [O.Background]

theorem LeftAxis.squad (axis : O.LeftAxis E cp cr s w u)
    (incl : ∀ r ∈ w, O.af r ∈ u) (stable : O.Stable u) :
    Nonempty (O.Squad E cp cr s w u) := by
  obtain ⟨t,_,v,L,⟨X,Y,g⟩,hL,h⟩ := axis
  have coarse := g.pitch_Y.transpose.left L
  simp only [Matrix.transpose_sub, Matrix.mul_sub, h] at coarse
  obtain ⟨k,hk⟩ := (coarse.eventually 1).exists
  have G := g.game k
  obtain ⟨d₁,pos₁,ai,ai'⟩ := G.clearing
  obtain ⟨d₂,pos₂,badge⟩ := g.brief k
  let d := d₁*d₂
  have hd : 0 < d := Nat.mul_pos pos₁ pos₂
  obtain ⟨l,M,m,m',scale⟩ := scale_tower hL hd
  refine ⟨{
    t := t
    k := l
    X := _
    Y := _
    aiX n := (ai n).of_dvd (dvd_mul_right ..)
    aiY n := (ai' n).of_dvd (dvd_mul_right ..)
    game := G.nsmul d
    badge := by
      simp only [map_nsmul,Matrix.mul_smul,← smul_sub]
      exact badge.of_dvd (dvd_mul_left ..)
    left := ?_
  }⟩
  filter_upwards [hk] with n hn
  have hy : Entries u (O.Fm (Y k n)).transpose :=
    fun i j => incl _ (G.fairY.support n j i)
  obtain ⟨Z,z,z',hz,-⟩ := stable.near_one (hL.mul hy) hn
  refine ⟨_,z.mul m,z'.mul m',?_⟩
  rw [Matrix.mul_assoc, map_nsmul, Matrix.transpose_smul, Matrix.mul_smul,
    ← Matrix.smul_mul, scale, Matrix.smul_mul, Matrix.mul_smul, hz]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops
