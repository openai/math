module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Charts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Angular

/-!
# Ridge chart to sweep costs

Angular calculations around any ridge chart.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Horiz

open Filter NumberField Thin
open scoped Topology

set_option autoImplicit false

open Set MeasureTheory
open Real (log)

namespace Sweep.Valid
variable {F : Forecast} {w : Sweep} (hw : w.Valid F)
variable (G : Ridge.Chart w.J) (j : Fin w.J)
include hw

lemma qp : 0 < (w.q : ℝ) := Nat.cast_pos.mpr hw.q_pos

lemma speed : 0 < w.CI * w.q := mul_pos (one_pos.trans_le hw.ci) hw.qp

lemma mp (s) : 0 < w.M s := one_pos.trans_le (hw.wedge_lb s)

lemma wedge_start (s) : 0 < w.α j * w.M s := mul_pos (alpha_pos ..) (hw.mp s)

lemma z_mono (s) : StrictMono (G.z (w.M s)) := fun _ _ h =>
  mul_lt_mul_of_pos_left (alpha_strictMono G.pos h)
    (mul_pos (one_pos.trans_le G.one_le) (hw.mp _))

lemma z_one (s i) : 1 ≤ G.z (w.M s) i :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le G.one_le (hw.wedge_lb _)) (one_le_alpha ..)

lemma low (s) : w.α j * w.M s ≤ G.z (w.M s) (G.g j) :=
  (mul_le_mul_of_nonneg_right (G.starts j.isLt) (hw.mp s).le).trans_eq (mul_right_comm ..)

omit hw in
lemma first : G.g j < G.H^2 := (G.first j.isLt).trans_le (Nat.le_self_pow (by decide) _)

def bins : Bins where
  idx := Pole × (G.bins j)
  finite := inferInstance
  exists_idx := ⟨.plus, _, Finset.mem_Ico.mpr ⟨le_rfl,first G j⟩⟩
  bin
    | (s,i) =>
      let z := G.z (w.M s)
      { s := s
        c := ⟨z i, z (i+1), hw.z_mono G s (Nat.lt_succ_self _)⟩
        A := w.CI * w.q * z (i+1) }

def request := w.req (hw.bins G) j

lemma ratio : log ((hw.request G j).b / (hw.request G j).a) = w.width :=
  congrArg _ (mul_div_mul_left _ _ (alpha_pos ..).ne')

lemma K : (hw.request G j).K = w.P.d * log w.N - w.q * w.width := by
  rw [Request.K,ratio]; rfl

lemma good : w.Good (hw.bins G) := by
  intro j
  change (hw.request G j).Valid _
  have sub (s) (i : G.bins j) :
      Ioo (G.z (w.M s) i) (G.z (w.M s) (i+1)) ⊆ w.wedge j s :=
    fun _ h => (hw.low G j s).trans
      (((hw.z_mono G s).monotone (Finset.mem_Ico.mp i.2).1).trans h.1.le)
  constructor
  · exact mul_pos (alpha_pos ..) hw.a_pos
  · exact mul_lt_mul_of_pos_left hw.lt (alpha_pos ..)
  · rw [ratio]; exact hw.width_lt.le
  · exact hw.q_pos
  · exact hw.n_pos
  · exact hw.dvd
  · exact fun _ => measurableSet_Ici
  · exact fun s _ h => (hw.wedge_start j s).trans_le h
  · rintro ⟨s,i⟩
    refine ⟨hw.z_one .., mul_pos hw.speed (one_pos.trans_le (hw.z_one ..)), ?_⟩
    exact fun x h => (hw.marks j s x (sub s i h)).trans
      (mul_le_mul_of_nonneg_left h.2.le hw.speed.le)
  · exact fun ⟨s,i⟩ => sub s i
  · rintro ⟨s,i⟩ ⟨t,k⟩ h hst
    change s = t at hst
    subst t
    have ne : i.val ≠ k.val := fun e => h (Prod.ext rfl (Subtype.ext e))
    have dis {a b c d : ℝ} (h : b ≤ c) : Disjoint (Ioo a b) (Ioo c d) :=
      disjoint_left.mpr fun _ i k => (i.2.trans_le h).not_gt k.1
    rcases ne.lt_or_gt with l|l
    · exact dis ((hw.z_mono G s).monotone l)
    · exact (dis ((hw.z_mono G s).monotone l)).symm

lemma rest_bound (s) :
    omega s ((hw.request G j).rest s) (w.v j) ≤ w.CI * w.q * G.missed (w.M s) j := by
  let z := G.z (w.M s)
  rw [Ridge.Chart.missed, mul_assoc 2]
  refine omega_rest_le _ _ _ _ _ _ _ (hw.wedge_start j s) (hw.low G j s)
    ((hw.z_mono G s).monotone (first G j).le) hw.speed.le ?_
    (fun x h => hw.marks j s x h.1)
  have ae : ∀ᵐ x ∂slopeMeasure, ∀ i, x ≠ z i := ae_all_iff.mpr fun _ =>
    ae_iff.mpr (by simp)
  filter_upwards [ae] with x hx hr
  by_cases lo : x ≤ z (G.g j)
  · exact Or.inl ⟨hr.1,lo⟩
  right
  suffices ∀ n, G.g j ≤ n → n ≤ G.H^2 → z n ≤ x from this _ (first G j).le le_rfl
  intro n h
  induction n,h using Nat.le_induction with
  | base => exact fun _ => le_of_not_ge lo
  | succ n hn ih =>
    intro h
    by_contra! a
    exact hr.2 (s,⟨n,Finset.mem_Ico.mpr ⟨hn,h⟩⟩) rfl
      ⟨(ih (Nat.le_of_succ_le h)).lt_of_ne (hx _).symm,a⟩

lemma side_bound (s) :
    let R := hw.request G j
    R.P.d * log (1 + Nat.card R.idx) * omega s (R.wedge s) R.v
      + R.K * omega s (R.rest s) R.v ≤
    w.CI * w.q *
      (w.P.d * log (1 + 2 * (G.H:ℝ)^2) / (2 * w.α j * w.M s) + R.K * G.missed (w.M s) j) := by
  intro R
  have hc : Nat.card R.idx ≤ 2 * G.H^2 := by
    change Nat.card (Pole × _) ≤ _
    rw [Nat.card_prod, Nat.card_eq_fintype_card, show Fintype.card Pole = 2 by decide]
    apply Nat.mul_le_mul_left
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Ico]
    exact Nat.sub_le ..
  have hk := (hw.good G j).K_nonneg hw.two_mem
  rw [mul_add,mul_left_comm _ R.K]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hw.rest_bound G j s) hk)
  let d := w.P.d
  calc
    _ ≤ d * log (1 + 2 * (G.H:ℝ)^2) * (w.CI * w.q / (2 * (w.α j * w.M s))) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (by positivity) (by gcongr; exact_mod_cast hc))
          (Nat.cast_nonneg _)
      · exact omega_le _ _ _ _ _ (hw.wedge_start j s) hw.speed.le EventuallyLE.rfl (hw.marks j s)
      · exact (clears_omega ..).nonneg
      · exact mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    _ = _ := by rw [← mul_assoc 2 (w.α j)]; simp only [div_eq_mul_inv,d]; ring

variable (Y : Pole → ℕ → ℕ → Ridge.Report)

def load : (hw.request G j).idx → Ridge.Report :=
  fun (s,i) => Y s j i

lemma charge_bound :
    (hw.request G j).charge w.E.card (hw.load G j Y) ≤ ∑ s,
      G.cost w.P.d w.E.card w.CI w.width (w.M s) w.q w.N (Y s) j := by
  simp only [Request.charge,Ridge.Chart.cost,← hw.K G j,Finset.sum_add_distrib]
  refine add_le_add (le_of_eq ?_) ?_
  · change (∑ᶠ i : Pole × G.bins j, _) = _
    rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_attach (G.bins j)]
    rfl
  · rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [mul_assoc (w.E.card:ℝ) w.CI, mul_assoc (w.E.card:ℝ)]
    exact mul_le_mul_of_nonneg_left (hw.side_bound G j s) (by positivity)

lemma total_lt (c : ℝ) (hc : c < F.C w.P.toGrid)
    (h : ∀ s,
      (∑ j ∈ Finset.range w.J, alpha w.J j ^ 2 *
        G.cost w.P.d w.E.card w.CI w.width (w.M s) w.q w.N (Y s) j) ≤
        w.J / (2 * w.M s) * w.q * w.nu * (w.W + c * w.q / w.width^2)) :
    w.total (hw.bins G) (fun j => hw.load G j Y) < w.J * w.target F := by
  calc
    _ ≤ ∑ j : Fin w.J, (w.α j)^2 * ∑ s,
        G.cost w.P.d w.E.card w.CI w.width (w.M s) w.q w.N (Y s) j :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hw.charge_bound G j Y) (sq_nonneg _)
    _ ≤ ∑ s, w.J / (2 * w.M s) * w.q * w.nu * (w.W + c * w.q / w.width^2) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun s _ => ?_
      simpa [α, ← Fin.sum_univ_eq_sum_range] using h s
    _ = w.J * (w.arc / 2 * (w.q * w.nu * (w.W + c * w.q / w.width^2))) := by
      rw [arc, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by
        simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ < _ := by
      have nw : 0 < w.nu := sub_pos.mpr (one_div_lt_one_div_of_lt hw.a_pos hw.lt)
      have wa : 0 < w.arc := Finset.sum_pos
        (fun s _ => one_div_pos.mpr (hw.mp s)) Finset.univ_nonempty
      have ww : 0 < w.width := Real.log_pos ((one_lt_div hw.a_pos).mpr hw.lt)
      have q := hw.qp
      have j := hw.j_pos
      unfold target
      gcongr

end Sweep.Valid

theorem forecast_exists (charts : Ridge.Charts) (C : Prices) (hc : ∀ g, 1 ≤ C g) :
    ∃ F, ChartLaw F C := by
  choose c h spec using fun g => charts g.d (C g) (by exact_mod_cast g.F.d_pos) (hc g)
  choose! T ht using fun (E : Finset Nat.Primes) g CI a b he hi ha lt width =>
    spec g E.card CI a b _ he hi ha lt rfl width
  let F : Forecast := {
    C := fun g => c g + 1
    ge := fun g => (h g).trans (le_add_of_nonneg_right one_pos.le)
    floor := T }
  refine ⟨F, fun w hw => ?_⟩
  obtain ⟨G,k⟩ := ht w.E w.P.toGrid w.CI w.a w.b
    (by exact_mod_cast (Finset.card_pos.mpr ⟨_,hw.two_mem⟩))
    hw.ci hw.a_pos hw.lt hw.width_lt
    w.J w.q w.N hw.j_pos hw.q_pos hw.n_pos
    (hw.large.trans (min_le_left ..)) (hw.large.trans (min_le_right ..))
    hw.size (hw.dvd _ hw.two_mem)
  refine ⟨hw.bins G, hw.good G, fun S => ?_⟩
  choose Y good bd using fun s => k (w.M s) (hw.wedge_lb s) (S s)
  exact ⟨fun j => hw.load G j Y,
    fun j ⟨s,i⟩ => good s j j.isLt _ i.2,
    hw.total_lt G Y _ (lt_add_of_pos_right _ one_pos) bd⟩

end Horiz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
