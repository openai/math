module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Split.Resonate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Defs

/-!
# Reciprocity balance

In the marker situation, on middle coordinates off the dummy,
find one column and dual rows at reciprocal costs (up to
a bounded factor). Then echo and probe, using dyadic powers
to balance both costs despite the different scaling in the
dummy coordinate.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
open Matrix Filter
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Split

lemma digits {m : ℕ} {r : ℝ} (hr : 0 < r)
    (ha : r ≤ 2^m) (hb : 1 ≤ r * 2^m) :
    ∃ i j : ℕ, i+j = m+m ∧ 2^i * r ≤ 2^m ∧ 2^j / r ≤ 2 * 2^m := by
  obtain ⟨i,h₁,h₂⟩ := exists_nat_pow_near ((one_le_div hr).mpr ha)
    (by norm_num : (1:ℝ) < 2)
  have hi : i ≤ m+m := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp <| h₁.trans <| by
    rw [pow_add,div_le_iff₀ hr]
    linarith [mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^m)]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
  refine ⟨i,j,hj.symm,(le_div_iff₀ hr).mp h₁, ?_⟩
  rw [pow_succ, div_lt_iff₀ hr] at h₂
  rw [div_le_iff₀ hr]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^i)
  have : (2:ℝ)^m * 2^m = 2^i * 2^j := by rw [← pow_add,hj,pow_add]
  linarith [mul_le_mul_of_nonneg_left h₂.le (by positivity : (0:ℝ) ≤ 2^m)]

abbrev overhead (ι : Type) [Fintype ι] :=
  let d : ℝ := 5 ^ (Module.finrank ℝ (ι → ℂ))
  2*d + Fintype.card ι * (d*2)

open Rank

lemma pair_cost {t : Split ι} {i v : t.V} {g : Matrix ι ι ℂ}
    (hg : IsUnit g.det) (hne : i ≠ v)
    (l : Isolated v.val g) (mir : Mirror g)
    {m : ℕ} (ha : ‖g‖ ≤ 2^m) (hb : ‖g⁻¹‖ ≤ 2^m) :
    ∃ F : Fan t.V, F.Fits v (m+m) ∧
      (∀ j, t.Cost .upper g (F.echo v j) (overhead ι * 2^m)) ∧
      t.Cost .lower g (F.probe v) (3 * 2^m) := by
  obtain ⟨r,pos,a,b,⟨x,x0,px,cx⟩,rows⟩ := resonate_all hg hne l mir (by positivity) ha hb
  choose y y0 py cy using rows
  obtain ⟨p,q,sum,cp,cq⟩ := digits pos a b
  let F : Fan t.V := ⟨x,y,p,q,m⟩
  refine ⟨F, ⟨x0,px,y0,py,(add_comm q p).trans sum,rfl⟩, fun j ↦ ?_, ?_⟩
  · refine (((cy j).smul _).add ((light_cost l hg _).smul _)).mono ?_
    simp only [F, overhead, mul_one]
    push_cast
    rw [abs_of_pos (by positivity),abs_mul,abs_neg,abs_of_pos (by positivity : (0:ℝ)<2^m), add_mul]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (by positivity))
    · rw [div_eq_mul_inv] at cq ⊢
      linarith only [mul_le_mul_of_nonneg_right cq
        (by positivity : (0:ℝ) ≤ 5 ^ (Module.finrank ℝ (ι → ℂ)))]
    · exact ((cy j).dot cx hg).trans_eq (by field_simp)
  · refine ((cx.smul _).add ((light_cost l hg _).smul _)).mono ?_
    simp only [F]
    push_cast
    rw [abs_of_pos (by positivity),abs_of_pos (by positivity)]
    linarith only [cp]

end Split

namespace Schedule

public lemma Grade.tight {E : Type*} [SeminormedAddCommGroup E]
    {s : Schedule} {x : ℕ → E} {p q : ℝ}
    (hx : s.Grade p x) (h : p < q) :
    ∀ᶠ n in s.u, ‖x n‖ ≤ s.p q n := by
  obtain ⟨C,_,hC⟩ := hx.bound
  filter_upwards [hC,(s.p_top (sub_pos.mpr h)).eventually (eventually_ge_atTop C)]
    with n hx hn
  exact hx.trans <| (mul_le_mul_of_nonneg_right hn (s.p_pos ..).le).trans_eq <| by
    rw [← p_add,sub_add_cancel]

variable {s : Schedule} {t : Split ι} {σ : Side} {g : ℕ → Matrix ι ι ℂ}
  {x : ℕ → t.V → ℤ} {p q : ℝ}

lemma cost_meter {C : ℝ}
    (hc : ∀ᶠ n in s.u, t.Cost σ (g n) (x n) (C * s.p p n)) :
    s.Meter g σ (σ.free t) (t.target ∘ x) p := by
  obtain ⟨y,hy⟩ := hc.choice
  exact ⟨y,hy.mono (fun _ h => h.1),.of_le C (hy.mono fun _ h => h.2)⟩

public lemma Bifit.inv (hg : s.Bifit g p)
    (hu : ∀ᶠ n in s.u, IsUnit (g n)) :
    s.Bifit (fun n => (g n)⁻¹) p :=
  ⟨hg.2,hg.1.congr (hu.mono fun _ hn =>
    (nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hn)).symm)⟩

public lemma Meter.grade_target (hx : s.Meter g σ (σ.free t) (t.target ∘ x) q)
    (hg : s.Bifit g p) (hu : ∀ᶠ n in s.u, IsUnit (g n)) :
    s.Grade (p+q) (t.target ∘ x) := by
  obtain ⟨y,hf,hm⟩ := hx
  have hy : s.Grade (p+q) y :=
    (((hg.inv hu).reader σ).mulVec hm).congr (hu.mono fun _ hn => by
      beta_reduce
      rw [mulVec_mulVec,← Side.reader_mul,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hn),Side.reader_one,one_mulVec])
  refine hy.pull (Asymptotics.IsBigO.of_bound' ?_)
  filter_upwards [hf] with n hn
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  by_cases hi : i ∈ σ.free t
  · have : (t.target ∘ x) n i = 0 := by
      cases σ
      · exact t.off_K_embed _ hi
      · exact t.on_L_embed _ (Finset.mem_compl.mp hi)
    rw [this,norm_zero]; exact norm_nonneg _
  · rw [← hn hi]
    exact norm_le_pi_norm _ _


/-- Short column, dual rows and balance. -/
public theorem balance {i v : t.V}
    (hne : i ≠ v)
    (hg : s.Bifit g p)
    (hu : ∀ᶠ n in s.u, IsUnit (g n))
    (hv : ∀ᶠ n in s.u, Isolated v.val (g n))
    (hm : ∀ᶠ n in s.u, Mirror (g n))
    {B : ℕ} (hB : p < B) :
    ∃ F : ℕ → Rank.Fan t.V,
      (∀ᶠ n in s.u, (F n).Fits v (B*s.m n + B*s.m n)) ∧
      (∀ j, s.Meter g .upper t.Lᶜ (t.target ∘ fun n => (F n).echo v j) B) ∧
      s.Meter g .lower t.K (t.target ∘ fun n => (F n).probe v) B := by
  have ha := hg.1.tight hB
  have hb := hg.2.tight hB
  simp only [p_nat] at ha hb
  obtain ⟨F,hF⟩ := (((hu.and hv).and hm).and (ha.and hb)).mono (fun n h =>
    Split.pair_cost ((isUnit_iff_isUnit_det _).mp h.1.1.1) hne h.1.1.2 h.1.2 h.2.1 h.2.2) |>.choice
  simp only [← p_nat] at hF
  exact ⟨F, hF.mono (fun _ h => h.1),
    fun j => cost_meter (hF.mono fun _ h => h.2.1 j),
    cost_meter (hF.mono fun _ h => h.2.2)⟩

end Schedule

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
