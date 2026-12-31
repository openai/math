module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Scene

/-!
# Two calibration grants

The radius allowance is linear in k; the standard error allowance
is tiny even at the final accuracy (some losses from previous steps
are allowed to have already eaten up stronger error budgets).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open _root_.Filter

variable {I : Type} {p : Run I} {x : I → ℝ}

namespace Grant

def linear (p : Run I) : Grant p where
  test x := ∃ C : ℝ, ∀ᶠ i in p.f, x i ≤ C * p.k i
  null := ⟨0, .of_forall fun _ => by simp⟩
  lower := by
    rintro x y ⟨C,hx⟩ h
    exact ⟨C,(h.and hx).mono fun _ t => t.1.trans t.2⟩
  plus := by
    rintro x y ⟨C,hx⟩ ⟨D,hy⟩
    refine ⟨C+D,?_⟩
    filter_upwards [hx,hy] with i h g
    rw [add_mul]
    exact add_le_add h g

lemma linear_width : (linear p).Pays (fun i => p.k i) := ⟨1,.of_forall fun _ => by simp⟩

lemma linear_const (b : ℝ) : (linear p).Pays (fun _ => b) :=
  linear_width.pay (p.grow.eventually (eventually_ge_atTop b))

lemma Pays.linear_square (hx : (linear p).Pays x) :
    ∀ᶠ i in p.f, x i ≤ (p.k i + 1 : ℝ)^2 := by
  obtain ⟨C,h⟩ := hx
  filter_upwards [h,p.grow.eventually (eventually_ge_atTop C)] with i h g
  nlinarith [show (0 : ℝ) ≤ p.k i by positivity]

lemma Pays.linear_m (hx : (linear p).Pays x) (h : ∀ᶠ i in p.f, 0 ≤ x i)
    {a} (ha : 0 < a) : p.M a x :=
  let ⟨C,hx⟩ := hx
  ((Run.M.const C).mul (p.m_width ha)).lower (h.and hx)

abbrev tiny (p : Run I) := small p 0.39

lemma tiny_linear : tiny p ≤ linear p :=
  fun _ ⟨_,h,e⟩ => ((linear_const 1).pay (h.limit.eventually (ge_mem_nhds zero_lt_one))).pay e

lemma tiny_dapple : (tiny p).Pays (fun i => dapple (p.k i)) :=
  pays_small (.inv (by norm_num) (by norm_num))

lemma Pays.pull {a} {y : ℕ → ℝ} (h : (small home a).Pays y) :
    (small p a).Pays (fun i => y (p.k i)) :=
  let ⟨_,h,e⟩ := h
  ⟨_,Run.n_pull.mpr h,p.tendsto.eventually e⟩

end Grant


end OAI.NumberTheory.Langlands.BlochKato.Cal
