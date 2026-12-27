module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.DownData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Plays


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Drop
open Marker

variable {K S : Type*} [Field K] [Ring S]
variable (d : Drop) (O : Ops K S) (N : ℕ) (D : ℝ)

def point (K : Type*) [Field K] (d : Drop) (N : ℕ) (D : ℝ) (i : Fin (d.k-1)) : K :=
  (N : K) / ((2 ^ d.power i D : ℕ) : K)

def piece (i : Fin (d.k-1)) : S :=
  (2 ^ d.power i D : ℕ) • d.r.dial O (d.target i) (d.point K N D i)

def hueOp (c : Bool) : S :=
  ∑ i ∈ Finset.univ.filter (d.hue · = c), d.piece O N D i

def delayed : S :=
  let f := d.hueOp O N D false
  let g := d.hueOp O N D true
  N • f + N • g - g * f

def lower : S := ↑(N^2 : ℕ) - d.delayed O N D

lemma lower_eq :
    d.lower O N D =
    (N - d.hueOp O N D true) * (N - d.hueOp O N D false) := by
  unfold lower delayed
  dsimp only
  rw [sub_mul,mul_sub,mul_sub,← (Nat.cast_commute N (d.hueOp O N D true)).eq,
    Nat.cast_pow,pow_two,nsmul_eq_mul,nsmul_eq_mul]
  abel

variable {O} (H : O.Laws (· ≠ 0))
include H

variable [CharZero K] (h : O.Full) (pos : 0 < N) {good : K → Prop}
variable (hg : ∀ i, good (d.point K N D i))
include h pos hg

lemma plays_piece (i : Fin (d.k-1)) :
    O.Plays good (d.piece O N D i) (d.target i) N := by
  have den : ((2 ^ d.power i D : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have num : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  have hz : d.point K N D i ≠ 0 := div_ne_zero num den
  have eq : (2 ^ d.power i D : ℕ) • d.point K N D i = (N : K) := by
    rw [nsmul_eq_mul,point,mul_div_cancel₀ _ den]
  rw [← eq]
  exact (d.r.plays H h _ (d.target_le i) _ hz (hg i)).nsmul _

lemma plays_piece_at (i j : Fin (d.k-1)) (he : d.hue i = d.hue j) :
    O.Plays good (d.piece O N D i) (d.target j) (if i=j then N else 0) := by
  split
  · subst j; exact d.plays_piece N D H h pos hg i
  · next ne =>
    have p := (d.r.plays_away (good := good) H h _ (d.target_le j)
      (d.away he ne) (d.point K N D i)).nsmul (2 ^ d.power i D)
    rwa [smul_zero] at p

lemma plays_cancel (j : Fin (d.k-1)) :
    O.Plays good (N - d.hueOp O N D (d.hue j)) (d.target j) 0 := by
  let s := Finset.univ.filter (d.hue · = d.hue j)
  have p := Ops.Plays.sum (s := s)
    (fun i hi => d.plays_piece_at N D H h pos hg i j (Finset.mem_filter.mp hi).2)
  have mem : j ∈ s := by simp [s]
  rw [Finset.sum_ite_eq' s j (fun _ => (N : K)), _root_.ite_eq_left mem] at p
  simpa [hueOp,s] using (Ops.Plays.natCast N).sub p

lemma plays_lower :
    O.Plays good (d.lower O N D) d.interval 0 := by
  rw [d.lower_eq]
  refine Ops.Plays.cover d.target d.r.e_pos (fun _ => d.cover) ?_
  intro i
  have p := d.plays_cancel N D H h pos hg i
  cases he : d.hue i <;> rw [he] at p
  · exact .mul_zero p
  · exact .zero_mul p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Drop
