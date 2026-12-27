module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Span

@[expose] public section
noncomputable section

/-!
# Barycentric separation

Numerical geometry part of patching. For each of the three slots,
we'll have a pair of axes and an affine certificate separating its
pair of nominal slopes from the others. Hence fuzzy slope output
constraints pin down the barycentric fractions to precision h.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

/-- Fractions of the output frequency. -/
structure Frac where
  val : Triple ℝ
  nn (i) : 0 ≤ val i
  sum : ∑ i, val i = 1

instance : CoeFun Frac (fun _ => Slot → ℝ) := ⟨Frac.val⟩

namespace Frac

instance : Inhabited Frac :=
  ⟨⟨fun _ => 1/3, fun _ => by norm_num, by norm_num [Slot]⟩⟩

lemma le_one (f : Frac) (i) : f i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => f.nn j) (Finset.mem_univ i)).trans f.sum.le

lemma sum3 (f : Frac) : f 0 + f 1 + f 2 = 1 := by
  simpa [Slot,Fin.sum_univ_succ,add_assoc] using f.sum

def mean (f : Frac) (x : Triple ℝ) := ∑ i, x i * f i

lemma mean_mono (f : Frac) {x y} (h : ∀ i, x i ≤ y i) :
    f.mean x ≤ f.mean y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (f.nn i)

lemma mean_const (f : Frac) (a) : f.mean (fun _ => a) = a := by
  rw [mean, ← Finset.mul_sum, f.sum,mul_one]

lemma mean_sub (f : Frac) (x y : Triple ℝ) :
    f.mean (fun i => x i - y i) = f.mean x - f.mean y := by
  simp only [mean,sub_mul,Finset.sum_sub_distrib]

lemma mean_mul (f : Frac) (x : Triple ℝ) (l) :
    f.mean (fun i => l*x i) = l*f.mean x := by
  simp only [mean,mul_assoc,← Finset.mul_sum]

/-- Separator at z detects a difference vector with one positive entry. -/
lemma detect {f g : Frac} {z : Slot} {x : Triple ℝ} {r : ℝ}
    (hs : ∀ i, i ≠ z → f i ≤ g i) (hx : ∀ i, i ≠ z → x z + r ≤ x i) :
    r * (f z - g z) ≤ g.mean x - f.mean x := by
  let p := fun _ : Slot => x z + r
  have e : g.mean x - f.mean x = g.mean (fun i => x i - p i) - f.mean (fun i => x i - p i) := by
    unfold p
    rw [mean_sub,mean_sub,mean_const,mean_const]
    abel
  rw [e,mean,mean,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  have ez : (x z - p z) * (g z - f z) = r*(f z - g z) := by unfold p; ring
  rw [ez]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i hi => ?_)
  have h := (Finset.mem_erase.mp hi).1
  exact mul_nonneg (sub_nonneg.mpr (hx i h)) (sub_nonneg.mpr (hs i h))

end Frac

/-- Candidate output slope c for the given slot slope intervals. -/
def Fuzzy (T : ℝ) (A : Triple Span) (c : ℝ) (f : Frac) :=
  f.mean (fun i => (A i).a) - 2/T ≤ c ∧ c ≤ f.mean (fun i => (A i).b) + 2/T

variable {T U V c h : ℝ} {A B : Triple Span} {f g : Frac} {z : Slot}

lemma Fuzzy.mono (h : Fuzzy U A c f) (p : 0 < T) (e : T ≤ U) : Fuzzy T A c f :=
  ⟨le_trans (by gcongr) h.1,h.2.trans (by gcongr)⟩

lemma Fuzzy.close (hx : Fuzzy T A c f) (hy : Fuzzy T A c g)
    (hw : ∀ i, (A i).width ≤ 1/T) :
    |f.mean (fun i => (A i).a) - g.mean (fun i => (A i).a)| ≤ 5/T := by
  have gap (r : Frac) : r.mean (fun i => (A i).b) - r.mean (fun i => (A i).a) ≤ 1/T := by
    rw [← r.mean_sub]
    exact (r.mean_mono (fun i => hw i)).trans (r.mean_const (1/T)).le
  rw [abs_le]
  obtain ⟨p,q⟩ := hx
  obtain ⟨v,w⟩ := hy
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith [gap f,gap g]

/-- Recovering a singleton-sign coordinate. -/
def Separates (h T : ℝ) (z : Slot) (A B : Triple Span) :=
  ∀ (c d : ℝ) (f g : Frac),
    Fuzzy T A c f → Fuzzy T A c g → Fuzzy T B d f → Fuzzy T B d g →
    (∀ i, i ≠ z → f i ≤ g i) → f z - g z ≤ h

lemma Separates.mono (s : Separates h T z A B) (p : 0 < T) (e : T ≤ U) :
    Separates h U z A B :=
  fun _ _ _ _ q r v w =>
    s _ _ _ _ (q.mono p e) (r.mono p e) (v.mono p e) (w.mono p e)

lemma separates_of_gap {r L : ℝ} (hr : 0 < r)
    (err : (1+|L|)*(5/T) ≤ r*h)
    (wa : ∀ i, (A i).width ≤ 1/T)
    (wb : ∀ i, (B i).width ≤ 1/T)
    (gap : ∀ i, i ≠ z →
      (B z).a - L*(A z).a + r ≤ (B i).a - L*(A i).a) :
    Separates h T z A B := by
  intro c d f g q v w p hs
  have detect := Frac.detect (x := fun i => (B i).a - L*(A i).a) hs gap
  rw [Frac.mean_sub,Frac.mean_sub,Frac.mean_mul,Frac.mean_mul] at detect
  have a := mul_le_mul_of_nonneg_left (q.close v wa) (abs_nonneg L)
  rw [← abs_mul] at a
  apply le_of_mul_le_mul_right _ hr
  linarith only [detect, (abs_le.mp a).2,(abs_le.mp (p.close w wb)).2,err]

private def OneBig (f g : Frac) (z : Slot) := ∀ i, i ≠ z → f i ≤ g i

private lemma one_big_symm (f g : Frac) :
    (∃ z, OneBig f g z) ∨ (∃ z, OneBig g f z) := by
  simp [OneBig,Slot,Fin.forall_fin_succ,Fin.exists_fin_succ]
  grind

private lemma one_big_close (hs : OneBig f g z) (hf : f z - g z ≤ h) (i : Slot) :
    |f i - g i| ≤ h := by
  have eq : f z - g z = ∑ j ∈ Finset.univ.erase z, (g j - f j) := by
    have : ∑ j, (g j - f j) = 0 := by
      rw [Finset.sum_sub_distrib,g.sum,f.sum,sub_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at this
    linarith
  have nn (j) (hj : j ∈ Finset.univ.erase z) : 0 ≤ g j - f j :=
    sub_nonneg.mpr (hs j (Finset.mem_erase.mp hj).1)
  by_cases e : i = z
  · rwa [e,abs_of_nonneg (eq.symm ▸ Finset.sum_nonneg nn)]
  rw [abs_sub_comm, abs_of_nonneg (nn i (by simp [e]))]
  rw [eq] at hf
  exact (Finset.single_le_sum nn (show i ∈ _ by simp [e])).trans hf

/-- Recovery via singleton signs (arity at most three). -/
lemma frac_close (OK : Frac → Prop)
    (hsep : ∀ z, ∀ f g : Frac, OK f → OK g →
      (∀ i, i ≠ z → f i ≤ g i) → f z - g z ≤ h)
    (p : OK f) (q : OK g) (i : Slot) : |f i - g i| ≤ h := by
  rcases one_big_symm f g with ⟨z,s⟩|⟨z,s⟩
  · exact one_big_close s (hsep z f g p q s) i
  · rw [abs_sub_comm]
    exact one_big_close s (hsep z g f q p s) i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
