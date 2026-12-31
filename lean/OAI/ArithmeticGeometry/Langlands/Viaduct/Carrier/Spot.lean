module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Voyage

/-!
# Normalized overlap along trips
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


variable {P : PrimePlaces R} (hp : P.Valid)

lemma rk_nn (x : V.Cut) : 0 ≤ rk x := R.rank_nonneg _

namespace Window
variable (w : Window)

lemma read_comm (P : PrimePlaces R) (x y : V.Cut) : w.read P x y = w.read P y x := by
  simp [read, meetLen, inf_comm]

lemma read_nn (P : PrimePlaces R) (x y : V.Cut) : 0 ≤ w.read P x y := by
  apply Finset.sum_nonneg
  intro p _
  rw [meetLen, rk_sb]
  exact R.deg_nonneg _

include hp

lemma read_le (x y : V.Cut) : w.read P x y ≤ w.mass * rk x := by
  rw [mass, Finset.sum_mul]
  exact Finset.sum_le_sum (fun p _ =>
    (rk_mono inf_le_left).trans_eq (down_rank hp p (w.pos p).le x))

omit hp in
private lemma met {α : Type} [Lattice α] [Ranked α] [MetricSpace α] [RankMetric α]
    (x y z : α) : rk (x ⊓ z) ≤ rk (y ⊓ z) + dist x y := by
  rw [← sub_le_iff_le_add', dist_eq_rdist]
  refine (le_abs_self _).trans ((abs_rk_sub_le_rdist ..).trans ?_)
  simpa using (le_add_of_nonneg_left (rdist_nonneg ..)).trans
    (rdist_sup_add_rdist_inf x z y z)

lemma read_close (x y z : V.Cut) :
    w.read P x z ≤ w.read P y z + w.mass * dist x y := by
  rw [read, read, mass, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ =>
    (met ..).trans (add_le_add le_rfl (split_le hp p (w.pos p).le x y))

end Window

lemma put_limit {ι : Type} {u : UFrame ι} {f a b : ι → ℝ} {x y : ℝ}
    (hx : Tendsto a u.f (𝓝 x)) (hy : Tendsto b u.f (𝓝 y))
    (hf : a ≤ᶠ[u.f] f) (hg : f ≤ᶠ[u.f] b) :
    Tendsto f u.f (𝓝 (limUnder u.f f)) := by
  obtain ⟨l, hl⟩ := exists_lt x
  obtain ⟨r, hr⟩ := exists_gt y
  have h : ∀ᶠ i in u.f, f i ∈ Set.Icc l r := by
    filter_upwards [hx.eventually (le_mem_nhds hl), hy.eventually (ge_mem_nhds hr), hf, hg]
      with _ a b c d using ⟨a.trans c, d.trans b⟩
  obtain ⟨z, -, hz⟩ := (isCompact_Icc (a := l) (b := r)).ultrafilter_le_nhds
    (u.ultra.map f) (le_principal_iff.mpr h)
  exact (limUnder_eq_iff ⟨z,hz⟩).mp rfl

namespace Trip
variable (tr : Trip)

def spot (P : PrimePlaces R) (x y : ℕ → V.Cut) : ℝ :=
  (limUnder tr.u.f (fun i => (tr.w i).read P (x i) (y i))) / tr.m

include hp

lemma tendsto_read (x y : ℕ → V.Cut) :
    Tendsto (fun i => (tr.w i).read P (x i) (y i)) tr.u.f (𝓝 (tr.m * tr.spot P x y)) := by
  rw [spot, mul_div_cancel₀ _ tr.pos.ne']
  apply put_limit tendsto_const_nhds (tr.mass.mul_const V.rank)
    (.of_forall (fun i => Window.read_nn ..))
  exact .of_forall fun i => ((tr.w i).read_le hp ..).trans
    (mul_le_mul_of_nonneg_left (rk_le _) (tr.w i).mass_nn)

lemma spot_bot (y : ℕ → V.Cut) : tr.spot P (fun _ => ⊥) y = 0 := by
  apply mul_left_cancel₀ tr.pos.ne'
  rw [mul_zero]
  apply tendsto_nhds_unique (tr.tendsto_read hp ..)
  simp_rw [Window.read_comm _ _ ⊥]
  simp [Window.read, meet_bot hp]

lemma spot_close (x y : V.Cut) (z : ℕ → V.Cut) :
    tr.spot P (fun _ => x) z ≤ tr.spot P (fun _ => y) z + dist x y := by
  apply le_of_mul_le_mul_left _ tr.pos
  rw [mul_add]
  exact le_of_tendsto_of_tendsto' (tr.tendsto_read hp ..)
    ((tr.tendsto_read hp ..).add (tr.mass.mul_const _)) (fun i => Window.read_close hp ..)

lemma spot_east (x y : ℕ → V.Cut) (T : R.Bundle) :
    tr.spot P (fun i => east T (x i)) (fun i => east T (y i)) =
      T.rank * tr.spot P x y := by
  apply mul_left_cancel₀ tr.pos.ne'
  rw [mul_left_comm]
  apply tendsto_nhds_unique (tr.tendsto_read hp ..)
  simp_rw [read_east hp]
  exact (tr.tendsto_read hp ..).const_mul _

end Trip

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
