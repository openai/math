module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prominence.Furnace.Furnace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Petal

open P2 P3.Stars P4 Prominence Furnace Real

noncomputable section
lemma replace_arch {P Q : Rx} {t} (h : Guards P Q
      (Pole.uniform (Finsupp.single (.infinite ()) t)))
    {u : ℝ} (hu : 0 ≤ u)
    (f : ∀ (F : Level) (v : IPlace F), cost F (.infinite v) P Q ≤ ENNReal.ofReal u) :
    Guards P Q (Pole.uniform (Finsupp.single (.infinite ()) u)) := by
  obtain ⟨F,r⟩ := h
  refine ⟨F,?_, Pole.isPin_uniform _, r.left,r.right,Pole.atLevel_uniform ..,?_⟩
  · rw [← Pole.uniform_zero]
    exact Pole.uniform_le.mpr (Finsupp.single_nonneg.mpr hu)
  intro w
  rw [Pole.down_uniform]
  cases w with
  | infinite v =>
    change _ ≤ ENNReal.ofReal (Finsupp.single (.infinite () : Place ℚ) u (.infinite ()))
    rw [Finsupp.single_eq_same]; exact f F v
  | finite v =>
    have b := r.bound (.finite v)
    rw [Pole.down_uniform] at b
    simpa [Place.below,Finsupp.single_apply] using b

variable {i : ℝ} {A B : Aster ℝ Unit}

abbrev diff (i : ℝ) (A B : Aster ℝ Unit) :=
  (A.uniform.spoke i).profile - (B.uniform.spoke i).profile

lemma eval (z : TimeAxis) :
    diff i A B z = A.wind i () z.t - B.wind i () z.t := by
  have v (X : Aster ℝ Unit) : (X.uniform.spoke i).Valid := Spoke.Valid.const _
  rw [diff,Profile.sub_apply,(v A).apply,(v B).apply]
  rfl

lemma diff_lip {M} (ha : Window.Recipe M (A.wind i ())) (hb : Window.Recipe M (B.wind i ()))
    (g : GQ) (x y) :
    |diff i A B ⟨x,g⟩ - diff i A B ⟨y,g⟩| ≤ 2*pitch M * |x-y| := by
  rw [eval,eval,sub_sub_sub_comm, two_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add (lip ha x y) (lip hb x y))

variable {s : Finset ℝ} (a : Petal s)

public lemma headroom (e : Epoch) (q : ℝ) {M}
    (ha : Window.Recipe M (a.parent.wind a.i ()))
    (hl : Window.Recipe M (a.left.wind a.i ()))
    (hr : Window.Recipe M (a.right.wind a.i ())) {C} (hc : fence M ≤ C) :
    a.Safe e none q C := by
  obtain ⟨t,-,paid⟩ := a.exists_clears
  have h := a.fenced e none q paid
  rw [Safe,Docking.scale_none,mul_one] at h ⊢
  have : 0 ≤ fence M := mul_nonneg (exp_pos _).le
    (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (steep M)))
  refine ⟨h.toForking,replace_arch h.fence (this.trans hc) (fun F v => ?_)⟩
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hc)
  refine cost_arch_lip (p := diff a.i a.parent a.left) (q := diff a.i a.parent a.right)
    ?_ (exp_pos M).le (mul_nonneg (by norm_num) (steep M)) ?_
    (diff_lip ha hl) (diff_lip ha hr)
  · ext z
    rw [Profile.inf_apply, eval,eval,Profile.zero_apply]
    rw [a.hi,BinaryCut.left,BinaryCut.right,Aster.setWind_wind_self,Aster.setWind_wind_self]
    rw [min_sub_sub_left, sub_self]
  · intro z pos
    rw [Profile.add_apply,eval,eval] at pos
    exact exp_le_exp.mpr ((le_abs_self z.t).trans (ha.supp _ (by
      linarith [(a.left.wind a.i ()).nonneg z.t,(a.right.wind a.i ()).nonneg z.t])))

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Petal
