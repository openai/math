module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Contact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Probe.Bad


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

open P2 Real

open Set MeasureTheory Filter
open scoped Pointwise ENNReal
/-! ## Duality -/

section

variable {ι : Type} [Fintype ι]

/-- Split signs in the linear test. -/
private lemma signed_test {A B : ℝ} {m : ι → ℝ}
    (hm : ∀ i, 0 ≤ m i)
    {f : (ι → ℝ) → ℝ} (hf : ∀ u v, f (u-v) = f u - f v)
    (h : ∀ u, (∀ i, 0 ≤ u i) → (∑ i, u i ^ 2 * m i) ≤ A → |f u| ≤ B)
    {u} (hu : (∑ i, u i ^ 2 * m i) ≤ A) :
    |f u| ≤ 2*B := by
  let p (i) := max (u i) 0
  let q (i) := max (-u i) 0
  have hp := h p (fun _ => le_max_right ..) (le_trans (Finset.sum_le_sum
    (fun i _ => mul_le_mul_of_nonneg_right (by
      unfold p; cases max_choice (u i) 0 <;> simp [*,sq_nonneg]) (hm i))) hu)
  have hq := h q (fun _ => le_max_right ..) (le_trans (Finset.sum_le_sum
    (fun i _ => mul_le_mul_of_nonneg_right (by
      unfold q; cases max_choice (-u i) 0 <;> simp [*,sq_nonneg]) (hm i))) hu)
  have : u = p-q := by
    funext i
    change u i = (u i)⁺ - (u i)⁻
    rw [posPart_sub_negPart]
  rw [this,hf,abs_le]
  rw [abs_le] at hp hq
  constructor <;> linarith only [hp,hq]

private lemma rms_test {m e : ι → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ u : ι → ℝ, (∑ i, u i ^ 2 * m i) ≤ 1 → |∑ i, u i * m i * e i| ≤ B) :
    √(∑ i, e i ^ 2 * m i) ≤ B := by
  let r := √(∑ i, e i ^ 2 * m i)
  rcases le_or_gt r 0 with hr|hr
  · exact hr.trans hb
  have he : ∑ i, e i ^ 2 * m i = r^2 := (sq_sqrt (sqrt_pos.mp hr).le).symm
  have hu : ∑ i, (e i / r)^2 * m i ≤ 1 := by
    simp_rw [div_pow,div_mul_eq_mul_div, ← Finset.sum_div]
    rw [he,div_self (by positivity)]
  have hh : ∑ i, e i / r * m i * e i = r := by
    calc
      _ = ∑ i, e i ^ 2 * m i / r := Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [← Finset.sum_div,he,sq,mul_div_cancel_right₀ _ hr.ne']
  exact hh.symm.trans_le (le_abs_self _ |>.trans (h _ hu))

end

variable {F : Level} {I J Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Sides F I Y} {T : Sides F J Z}
variable {bad : Finset Nat.Primes} {R L X C W H δ : ℝ}

namespace Scene
variable (s : Scene S T bad R L X C W H δ)
include s

private def pairing (i : I) (j : J) (u : Y → ℝ) (v : Z → ℝ) :=
  ∑ y, u y * S.mass (i,y) *
    ((∑ z, s.g.step bad (i,y) (j,z) * v z) - ∑ z, v z * (T.cell (j,z)).vol)

private lemma test_probe (d : Probe S T C) :
    |s.pairing d.i d.j d.u d.v| ≤ 17*s.b.gap := by
  rw [pairing]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← d.Q_nu, ← d.P_mu]
  refine (abs_sub_le _ (d.P.contact d.Q) _).trans ?_
  rw [abs_sub_comm _ (d.P.contact d.Q)]
  linarith only [d.displacement s, d.contact s]

private lemma test (i j) {u : Y → ℝ} {v : Z → ℝ}
    (hu : (∑ y, u y ^ 2 * S.mass (i,y)) ≤ 1)
    (hv : (∑ z, v z ^ 2 * (T.cell (j,z)).vol) ≤ C) :
    |s.pairing i j u v| ≤ 68*s.b.gap := by
  rw [show (68:ℝ) = 2 * (2 * 17) by norm_num, mul_assoc, mul_assoc]
  refine signed_test (fun _ => (S.mass_pos _).le) (f := fun u => s.pairing i j u v) ?_
    (fun u hu₀ hu' => ?_) hu
  · simp only [pairing,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,implies_true]
  refine signed_test (fun _ => (Cell.vol_pos _).le) ?_ (fun v hv₀ hv' => ?_) hv
  · intro v v'
    rw [pairing,pairing,pairing,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← mul_sub]
    congr 1
    simp only [Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]
    ring
  · exact s.test_probe ⟨i,j,u,v,hu₀,hv₀,hu',hv'⟩

lemma mix (i j) {v : Z → ℝ} (hv : (∑ z, v z ^ 2 * (T.cell (j,z)).vol) ≤ C) :
    √(∑ y, (((∑ z, s.g.step bad (i,y) (j,z) * v z) -
      ∑ z, v z * (T.cell (j,z)).vol) ^ 2 * S.mass (i,y))) ≤ 68*s.b.gap :=
  rms_test (by have := s.b.gap_pos; positivity)
    (fun _ hu => s.test i j hu hv)

private lemma flow_step (i j y) :
    (∑ z, s.g.step bad (i,y) (j,z) * T.ρ (j,z)) =
      ∑ z, s.g.flow bad (i,y) (j,z) :=
  Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma outgoing_sq (i j) :
    √(∑ y, ((∑ z, s.g.flow bad (i,y) (j,z)) - 1) ^ 2 * S.mass (i,y)) ≤ 68*s.b.gap := by
  simpa only [s.flow_step, T.total] using
    s.mix i j (v := fun z => T.ρ (j,z)) (s.g.rho_sq j)

omit s in
private lemma le_rms (i : I) (e : Y → ℝ) :
    ∑ y, S.mass (i,y) * |e y| ≤ √(∑ y, e y ^ 2 * S.mass (i,y)) := by
  refine le_sqrt_of_sq_le ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun y => √(S.mass (i,y))) (fun y => |e y| * √(S.mass (i,y)))
  simp only [mul_pow, sq_abs,sq_sqrt (S.mass_pos _).le,S.mass_sum,one_mul] at h
  simpa only [mul_comm (|e _|) (√_), ← mul_assoc, mul_self_sqrt (S.mass_pos _).le] using h

lemma outgoing (i j) :
    ∑ y, S.mass (i,y) * |(∑ z, s.g.flow bad (i,y) (j,z)) - 1| ≤ δ :=
  (le_rms ..).trans ((s.outgoing_sq i j).trans (by linarith only [s.b.gap_le,s.b.dpos]))

/-- Each edge also satisfies the sharper individual estimate. -/
lemma flow_le (y z) : s.g.flow bad y z ≤ √R*s.b.T := by
  rcases (s.g.flow_nonneg bad y z).eq_or_lt with h | h
  · exact h.symm.trans_le (mul_nonneg (sqrt_nonneg _) s.b.t0.le)
  obtain ⟨q,hq⟩ := s.g.edge_of_pos h
  rw [hq.flow_eq]
  exact (mul_le_of_le_one_right (mul_pos (T.pos z) (weight_pos q)).le
    (s.g.k_le ..)).trans (s.g.edge_size s.b hq.hit)

lemma flow_small (y z) : s.g.flow bad y z ≤ δ := by
  have h : √R*s.b.T ≤ s.b.gap := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (sqrt_nonneg _) (one_le_sqrt.mpr s.b.l1)) s.b.t0.le
  linarith only [s.flow_le y z,h,s.b.gap_le,s.b.dpos]

def bip : Bip I J Y Z δ where
  μ := S.mass
  f := s.g.flow bad
  μ_pos := S.mass_pos
  μ_sum := S.mass_sum
  f_nonneg := s.g.flow_nonneg bad
  f_le := s.flow_small
  outgoing := s.outgoing

def data {A : ℝ} (ha : A ≤ W) : ProfileData A s.bip where
  F := F
  H := H
  H_pos := s.b.h0
  P := S.P
  regular_P := S.regP
  apart_P i _ _ h := (S.apartP i h).inf_eq (S.regP _).nonneg (S.regP _).nonneg
  mu_P := S.muP
  mu_P_lt y := (s.smallP y).trans_lt (by norm_num)
  cost_P y := ⟨S.ρ y, (S.pos _).le, s.P_support y, s.costP ha y⟩
  Q := T.sink H
  regular_Q := s.regQ
  apart_Q j _ _ h :=
    (((T.apartQ j h).smul_left _).smul_right _).inf_eq (s.regQ _).nonneg (s.regQ _).nonneg
  mu_Q_lt z := (s.smallQ z).trans_lt (by norm_num)
  sum_nu_Q j := (sink_nu_sum j).ge
  cost_Q := s.costQ
  apart_edge y z _ := ((s.apart y z).smul_right _).inf_eq (S.regP _).nonneg (s.regQ _).nonneg
  mu_edge y z _ := (add_le_add (s.smallP y) (s.smallQ z)).trans_lt (by norm_num)
  guarded := s.guarded s.bip rfl

end Scene

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph
