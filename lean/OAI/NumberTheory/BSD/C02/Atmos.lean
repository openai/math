module

public import OAI.NumberTheory.HeckeWeil.T.Basic.Norm

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02
open Filter HeckeWeil.T

universe u

structure Atmos (I : Type u) (K : Type) [Field K] where
  U : Ultrafilter I
  tariff : I → Tariff K
  na : ∀ i, ¬(tariff i).arch

namespace Atmos

variable {I : Type u} {K : Type} [Field K] (a : Atmos I K)

def Weigh (x : I → K) (c : ℝ) : Prop :=
  ∀ d : ℝ, c < d → ∀ᶠ i in a.U, (a.tariff i).scalar (x i) ≤ ↑d

/-- Two-sided bounds for unit scalars. -/
def Rate (x : I → Kˣ) (s : ℝ) : Prop :=
  a.Weigh (fun i => x i) s ∧ a.Weigh (fun i => ((x i)⁻¹ : Kˣ)) (-s)

class Air [CharZero K] : Prop where
  rat (q : ℚ) : a.Weigh (fun _ => (q : K)) 0
  rich (s : ℝ) : ∃ x : I → Kˣ, a.Rate x s

variable {c d : ℝ} {x y : I → K} {u v : I → Kˣ}

theorem scalar_neg (i : I) (z : K) :
    (a.tariff i).scalar (-z) = (a.tariff i).scalar z := by
  simp [Tariff.scalar]

theorem scalar_add_le (i : I) (z w : K) :
    (a.tariff i).scalar (z + w) ≤
      max ((a.tariff i).scalar z) ((a.tariff i).scalar w) := by
  have h := (a.tariff i).ultra (a.na i) z w
  rcases le_max_iff.mp h with h|h
  · exact le_max_of_le_left ((a.tariff i).charge_mono ((a.tariff i).abv.nonneg _) h)
  · exact le_max_of_le_right ((a.tariff i).charge_mono ((a.tariff i).abv.nonneg _) h)

theorem scalar_sum_le {J : Type*} (i : I) (s : Finset J) (f : J → K) (c : WithBot ℝ)
    (h : ∀ j ∈ s, (a.tariff i).scalar (f j) ≤ c) :
    (a.tariff i).scalar (∑ j ∈ s, f j) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    refine (a.scalar_add_le _ _ _).trans (max_le (h _ (Finset.mem_insert_self ..)) ?_)
    exact ih (fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem weigh_zero (c : ℝ) : a.Weigh (fun _ => 0) c := by
  intro _ _
  simp

theorem weigh_one : a.Weigh (fun _ => 1) 0 := by
  intro d hd
  exact Eventually.of_forall fun i => by simpa using hd.le

theorem rate_one : a.Rate 1 0 := by
  refine ⟨a.weigh_one, ?_⟩
  simpa using a.weigh_one

variable {a}

theorem Weigh.mono (h : a.Weigh x c) (hcd : c ≤ d) : a.Weigh x d :=
  fun b hb => h b (hcd.trans_lt hb)

theorem Weigh.congr (h : a.Weigh x c) (hxy : x =ᶠ[a.U] y) : a.Weigh y c := by
  intro b hb
  filter_upwards [h b hb, hxy] with i hi hxy
  rwa [← hxy]

theorem Weigh.neg (h : a.Weigh x c) : a.Weigh (fun i => -x i) c := by
  intro b hb
  filter_upwards [h b hb] with i hi
  rwa [scalar_neg]

theorem Weigh.add (hx : a.Weigh x c) (hy : a.Weigh y c) : a.Weigh (fun i => x i + y i) c := by
  intro b hb
  filter_upwards [hx b hb, hy b hb] with i hi hj
  exact (a.scalar_add_le ..).trans (max_le hi hj)

theorem Weigh.mul (hx : a.Weigh x c) (hy : a.Weigh y d) : a.Weigh (fun i => x i * y i) (c+d) := by
  intro b hb
  obtain ⟨c', hc', hb'⟩ := exists_between (show c < b-d by linarith)
  filter_upwards [hx c' hc', hy (b-c') (by linarith)] with i hi hj
  rw [Tariff.scalar_mul]
  refine (add_le_add hi hj).trans ?_
  rw [← WithBot.coe_add, add_sub_cancel]

theorem Rate.inv (h : a.Rate u c) : a.Rate (u⁻¹) (-c) := by
  exact ⟨h.2, by simpa using h.1⟩

theorem Rate.mul (hu : a.Rate u c) (hv : a.Rate v d) : a.Rate (u * v) (c+d) := by
  exact ⟨hu.1.mul hv.1, by simpa using hv.2.mul hu.2⟩

variable (a) [CharZero K] [a.Air]

def token (s : ℝ) : I → Kˣ := Classical.choose (Air.rich (a:=a) s)
theorem rate_token (s : ℝ) : a.Rate (a.token s) s := Classical.choose_spec (Air.rich (a:=a) s)

end Atmos
end OAI.NumberTheory.BSD.C02
