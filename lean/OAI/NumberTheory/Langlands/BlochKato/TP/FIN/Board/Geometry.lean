module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
Window and slot geometry. `Ready` generic-scale package on Board parameters.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open CMP Filter Topology Real
namespace Board
variable {J : Finset ℕ} {b : Board}

/-- Maximum possible lag bound. -/
def maxLag (b : Board) := 3*b.L+1
/-- Generic geometry constraints, prior to w/p-dependent horizontal/chamber needs. -/
structure Ready (b : Board) : Prop where
  small : b.τ ≤ 1/16
  pos : 0 < b.τ
  far : 10 < b.lag
  thin : (8/b.τ)*exp b.maxLag < b.a
  high : 100/b.τ < b.H
  big : b.maxRoot < b.C
  rows : b.a*exp (2*b.L) < b.C
  lift : b.C * exp b.maxLag < b.B

lemma ready : ∀ᶠ b in boards, b.Ready := by
  have t : ∀ᶠ b in boards, 0 < b.τ ∧ b.τ ≤ 1/16 := by
    simp only [boards_eventually, eventually_const]
    exact Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/16)
  filter_upwards [t, boards_L 11, boards_a (fun t m => 8/t * exp (3*(m*t)+1)),
    boards_H (fun t _ _ => 100/t),
    boards_C (fun t m _ h => exp (3*(m*t)+1)*(3*h)),
    boards_C (fun t m a _ => a*exp (2*(m*t))),
    boards_B (fun t m _ _ c => c*exp (3*(m*t)+1))]
    with b ht l a h x c d
  exact ⟨ht.2,ht.1, by unfold lag; linarith,a,h,x,c,d⟩

namespace Ready
variable (r : b.Ready)
include r
lemma lBig : 10 < b.L := by have := r.far; unfold lag at this; linarith


lemma mLarge : 2 ≤ b.m := by
  have := r.lBig
  by_contra! h
  have k : (b.m:ℝ) ≤ 1 := by exact_mod_cast show b.m ≤ 1 by omega
  have k' := mul_le_mul_of_nonneg_right k r.pos.le
  unfold L at this
  linarith [r.small]

lemma aPos : 0 < b.a := lt_trans (by have := r.pos; positivity) r.thin
lemma a_lt_C : b.a < b.C :=
  lt_trans (lt_mul_of_one_lt_right r.aPos
    (Real.one_lt_exp_iff.mpr (by linarith [r.lBig] : 0 < 2*b.L))) r.rows

lemma cPos : 0 < b.C := r.aPos.trans r.a_lt_C

lemma exp_lag : 8 < exp b.lag :=
  lt_of_lt_of_le (by linarith [r.far]) (add_one_le_exp _)

lemma max_big : 10 < b.maxLag := by unfold maxLag; linarith [r.lBig]
lemma one_lt_exp_max : 1 < exp b.maxLag := Real.one_lt_exp_iff.mpr (by linarith [r.max_big])

lemma c_lt_B : b.C < b.B :=
  lt_trans (lt_mul_of_one_lt_right r.cPos r.one_lt_exp_max) r.lift

lemma hPos : 0 < b.H := lt_trans (by have := r.pos; positivity) r.high

lemma triple_lt_C : 3*b.H < b.C :=
  lt_trans (lt_mul_of_one_lt_left (by linarith [r.hPos]) r.one_lt_exp_max) r.big

variable (j : J.card=4) (e : Edge J)
include j

lemma lo : b.H ≤ b.height e := by
  have s : (e.step:ℝ) ≤ 3 := by exact_mod_cast (e.step_mem j).2
  exact le_mul_of_one_le_left r.hPos.le (by linarith : (1:ℝ) ≤ 4-e.step)


lemma hi : b.height e ≤ 3*b.H := by
  have s : (1:ℝ) ≤ e.step := by exact_mod_cast (e.step_mem j).1
  exact mul_le_mul_of_nonneg_right (by linarith : 4-(e.step:ℝ) ≤ 3) r.hPos.le

private lemma spec :
    (∀ t, b.win e t ≤ b.height e) ∧
    (∀ t, |t-b.center e| ≤ 7*b.τ → b.win e t=b.height e) ∧
    (∀ t, 0 < b.win e t → |t-b.center e| ≤ 8*b.τ) :=
  peak_spec _ (by linarith [r.pos] : 0 < 7*b.τ) (by linarith [r.pos])
    (r.hPos.le.trans (r.lo j e))

lemma upper (t) : b.win e t ≤ b.height e := (r.spec j e).1 _
lemma plateau {t} (ht : |t-b.center e| ≤ 7*b.τ) : b.win e t=b.height e :=
  (r.spec j e).2.1 _ ht
lemma radius {t} (ht : 0 < b.win e t) : |t-b.center e| ≤ 8*b.τ :=
  (r.spec j e).2.2 _ ht

lemma center_lower : b.L ≤ b.center e :=
  le_mul_of_one_le_left (by linarith [r.lBig] : 0 ≤ b.L)
    (by exact_mod_cast (e.step_mem j).1 : 1 ≤ (e.step:ℝ))

lemma center_upper : b.center e ≤ 3*b.L :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast (e.step_mem j).2)
    (by linarith [r.lBig])

lemma lower_bound {t} (ht : 0 < b.win e t) : b.lag ≤ t := by
  unfold lag
  linarith [(abs_le.mp (r.radius j e ht)).1,r.small,r.center_lower j e]


lemma upper_bound {t} (ht : 0 < b.win e t) : t ≤ b.maxLag := by
  unfold maxLag
  linarith [(abs_le.mp (r.radius j e ht)).2,r.small,r.center_upper j e]

lemma short {h} (hh : 16*b.τ < h) : (b.win e).Short h := by
  refine ⟨b.center e-8*b.τ,b.center e+8*b.τ,by linarith,?_⟩
  intro t ht; constructor <;> linarith [(abs_le.mp (r.radius j e ht)).1,
    (abs_le.mp (r.radius j e ht)).2]

lemma in_root (t) : exp t * b.win e t ≤ b.maxRoot := by
  rcases (b.win e).nonneg t |>.eq_or_lt with he|he
  · rw [←he,mul_zero]
    exact mul_nonneg (exp_pos _).le (by linarith [r.hPos])
  · exact mul_le_mul (Real.exp_le_exp.mpr (r.upper_bound j e he))
      ((r.upper j e t).trans (r.hi j e)) he.le (exp_pos _).le

end Ready

/-- Thin subwindows of mass 1 centered at shift `s` (dimensionless). -/
def dot (b : Board) (e : Edge J) (s : ℝ) : Win :=
  let w := peak (b.center e + s*b.τ) (b.τ/16) (b.τ/8) 1
  w.times (fun _ => w.mass⁻¹) (fun _ => inv_nonneg.mpr w.mass_nonneg) contDiff_const

open MeasureTheory

/-- Coarse lower bound on mass by plateau width and height. -/
lemma plateau_mass {w : Win} {a b v : ℝ} (h : a ≤ b)
    (k : ∀ t ∈ Set.Icc a b, v ≤ w t) : (b-a)*v ≤ w.mass := by
  calc

    _ = ∫ _ : ℝ in Set.Icc a b, v := by
      simp [measureReal_def, Real.volume_Icc, sub_nonneg.mpr h]
    _ ≤ ∫ t in Set.Icc a b, w t :=
      setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top.ne))
        w.integrable.integrableOn measurableSet_Icc k
    _ ≤ w.mass :=
      setIntegral_le_integral w.integrable (.of_forall w.nonneg)

namespace Ready
variable (r : b.Ready) (e : Edge J)
include r

lemma dot_spec (s : ℝ) :
    (b.dot e s).mass = 1 ∧ (∀ t, b.dot e s t ≤ 8/b.τ) ∧
    (∀ t, 0 < b.dot e s t → |t-(b.center e+s*b.τ)| ≤ b.τ/8) := by
  let c := b.center e+s*b.τ
  let w := peak c (b.τ/16) (b.τ/8) 1
  obtain ⟨hi, top, rad⟩ := peak_spec c (by linarith [r.pos] : 0 < b.τ/16)
    (by linarith [r.pos] : b.τ/16 < b.τ/8) (by norm_num : (0:ℝ) ≤ 1)
  have mass : b.τ/8 ≤ w.mass := by
    have h : ∀ t ∈ Set.Icc (c-b.τ/16) (c+b.τ/16), 1 ≤ w t := by
      intro t ht
      exact (top t (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)).ge
    linarith [plateau_mass (by linarith [r.pos] : c-b.τ/16 ≤ c+b.τ/16) h]
  have pos : 0 < w.mass := by linarith [r.pos]

  refine ⟨?_,?_,?_⟩
  · change (∫ t, w t * w.mass⁻¹)=1
    rw [integral_mul_const]
    exact mul_inv_cancel₀ pos.ne'
  · intro t
    change w t * w.mass⁻¹ ≤ _
    have k : w.mass⁻¹ ≤ 8/b.τ := by
      rw [← inv_div]
      simpa only [one_div] using one_div_le_one_div_of_le (by linarith [r.pos]) mass
    exact (mul_le_of_le_one_left (inv_nonneg.mpr pos.le) (hi t)).trans k
  · intro t h
    apply rad
    change 0 < w t * w.mass⁻¹ at h
    exact pos_of_mul_pos_left h (inv_nonneg.mpr pos.le)

lemma dot_le (j : J.card=4) {s} (hs : |s| ≤ 4) : b.dot e s ≤ b.win e := by
  intro t
  rcases (b.dot e s).nonneg t |>.eq_or_lt with h|h
  · rw [←h]
    exact (b.win e).nonneg t
  · have hdist := (r.dot_spec e s).2.2 _ h
    have hbound : |s*b.τ| ≤ 4*b.τ := by
      rw [abs_mul, abs_of_pos r.pos]
      exact mul_le_mul_of_nonneg_right hs r.pos.le
    rw [abs_le] at hdist hbound
    rw [r.plateau j e (abs_le.mpr (by constructor <;> linarith [r.pos]))]
    calc
      _ ≤ 8/b.τ := (r.dot_spec e s).2.1 _
      _ ≤ 100/b.τ := div_le_div_of_nonneg_right (by norm_num) r.pos.le
      _ ≤ _ := r.high.le.trans (r.lo j e)

lemma dot_height (j : J.card=4) (t) : exp t * b.dot e 0 t < b.a := by
  rcases (b.dot e 0).nonneg t |>.eq_or_lt with h|h
  · rw [←h,mul_zero]; exact r.aPos
  have k := r.upper_bound j e (h.trans_le (r.dot_le e j (by norm_num) t))
  rw [mul_comm]
  refine lt_of_le_of_lt ?_ r.thin
  exact mul_le_mul ((r.dot_spec e 0).2.1 t) (Real.exp_le_exp.mpr k)
    (exp_pos _).le (by have := r.pos; positivity)

lemma mass_high (j : J.card=4) : 1 < (b.win e).mass := by
  have k : 100 < b.H*b.τ := (div_lt_iff₀ r.pos).mp r.high


  have a := plateau_mass (w := b.win e) (v:=b.H) (a:=b.center e)
    (b:=b.center e+b.τ) (by linarith [r.pos]) (by
      intro t ht
      rw [r.plateau j e (abs_le.mpr (by constructor <;> linarith [r.pos,ht.1,ht.2]))]
      exact r.lo j e)
  linarith

end Ready
end Board

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
