module

public import OAI.NumberTheory.Langlands.Bose.ApproxPath
public import OAI.NumberTheory.Langlands.Bose.Hidden
import OAI.NumberTheory.Langlands.Bose.Convolution
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-! # Multiplicative rules for reads -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
  {σ : Stage Space K} {s : Back Space K A} {x : Sheet Space A} {y : A}

variable {ι : Type}

theorem Taps.prod {u : Finset ι} {y : ι → A} {a : Space} {c : ι → ℝ}
    (h : ∀ i ∈ u, Taps σ s x (y i) (a, c i)) :
    Taps σ s x (∏ i ∈ u, y i) (a, ∑ i ∈ u, c i) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← map_one (algebraMap K A)]
    exact scalar (by simp)
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

variable {g : Space → ℝ} (hd : σ.Euclidean)
include hd

theorem Read.sum_const (hg : IsPL g) {u : Finset ι} {y : ι → A}
    (h : ∀ i ∈ u, Read σ s x (y i) g) :
    Read σ s x (∑ i ∈ u, y i) g := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero hd hg
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    simpa using (h i (by simp)).add hd (ih fun j hj => h j (by simp [hj]))


variable [Fintype ι]

theorem Covers.prod [Nonempty ι] (hg : IsPL g)
    {y : ι → A} {F : ι → Fan Space}
    (h : ∀ i, Covers σ s x (y i) (F i))
    (le : ∀ v : ι → Space, g (∑ i, v i) ≤ ∑ i, (F i).prof (v i)) :
    Read σ s x (∏ i, y i) g := by
  obtain ⟨t, ht, lt, kt⟩ := convolution_minorant (fun i => (F i).nes) le
  have : Nonempty (↥t) := ht.to_subtype
  let G : Fan Space := ⟨↥t, Subtype.val⟩
  have cv : Covers σ s x (∏ i, y i) G := by
    rintro _ ⟨⟨⟨a, b⟩, he⟩, rfl⟩
    obtain ⟨c, hb, hc⟩ := kt (a, b) he
    change b = _ at hb
    subst b
    exact Taps.prod (fun i _ => (h i).hull (hc i))
  exact (cv.read hd).mono hg fun z =>
    (lt z).trans (Finset.sup'_le _ _ fun e he => Fan.le_prof (G.mem ⟨e, he⟩) z)

theorem Route.Has.prod [Nonempty ι] (hg : IsPL g)
    {y : ι → A} {C : ι → Route}
    (h : ∀ i, (C i).Has σ s x (y i))
    (le : ∀ v : ι → Space, g (∑ i, v i) ≤ ∑ i, (C i).prof (v i)) :
    Read σ s x (∏ i, y i) g := by
  classical
  choose u e k using h
  simp_rw [← e]
  rw [Fintype.prod_sum]
  exact Read.sum_const hd hg fun j _ => Covers.prod hd hg (fun i => k i (j i))
    (fun v => (le v).trans (Finset.sum_le_sum fun i _ => (C i).prof_le _ _))

theorem Read.prod {y : ι → A} {f : ι → Space → ℝ}
    (h : ∀ i, Read σ s x (y i) (f i)) (hg : IsPL g)
    (le : ∀ v : ι → Space, g (∑ i, v i) ≤ ∑ i, f i (v i)) :
    Read σ s x (∏ i, y i) g := by
  cases isEmpty_or_nonempty ι
  · have g0 : g 0 ≤ 0 := by simpa using le 0
    rw [Finset.univ_eq_empty, Finset.prod_empty, ← map_one (algebraMap K A)]
    apply scalar hd hg
    rw [Tariff.charge_one, ← WithBot.coe_zero, WithBot.coe_le_coe]
    exact div_nonneg (neg_nonneg.mpr g0) σ.pos.le
  apply limit hg
  intro ε he
  have pn : 0 < (Fintype.card ι : ℝ) := by positivity
  obtain ⟨_, _, _, _, _, _, p, k⟩ := expand_many hd h (div_pos he pn) Finset.univ
  choose C h k using (fun i => k i (Finset.mem_univ _))
  apply p.pull.read
  rw [map_prod]
  refine Route.Has.prod hd (hg.sub (.const ε)) h (fun v => ?_)
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => k i (v i))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ pn.ne']
  exact sub_le_sub (le v) le_rfl

theorem Read.frob (h : Read σ s x y g) (n : ℕ) (hn : 0 < n) (hok : CutOK K n) :
    Read σ s x (y ^ n) (fun z => n * g ((n : ℝ)⁻¹ • z)) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have pl : IsPL (fun z => n * g ((n : ℝ)⁻¹ • z)) :=
    (h.pl.comp_linear ((n : ℝ)⁻¹ • LinearMap.id)).const_mul _
  apply limit pl
  intro ε he
  obtain ⟨B, _, _, t, w, φ, p, C, ⟨u, eq, k⟩, le⟩ := h.expand hd (div_pos he hn')
  apply p.pull.read
  rw [map_pow, ← eq, hok.sum_pow hn.ne']
  refine sum_const hd (pl.sub (.const ε)) (fun i _ => ?_)
  let F := C.f i
  let G : Fan Space := ⟨F.I, fun j => ((F.e j).1, n*(F.e j).2)⟩
  have cv : Covers σ t w (u i ^ n) G := by
    rintro _ ⟨j, rfl⟩
    exact (k i _ (F.mem j)).pow n
  refine (cv.read hd).mono (pl.sub (.const ε)) (fun z => ?_)
  obtain ⟨j, e⟩ := F.exists_index ((n : ℝ)⁻¹ • z)
  have l := mul_le_mul_of_nonneg_left (((le _).trans (C.prof_le i _)).trans_eq e) hn'.le
  refine le_trans ?_ (Fan.le_prof (G.mem j) z)
  rwa [aff, real_inner_smul_right, mul_add, mul_inv_cancel_left₀ hn'.ne', mul_sub, mul_div_cancel₀ _ hn'.ne'] at l

end OAI.NumberTheory.Langlands.Bose
