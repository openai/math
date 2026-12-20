module
public import OAI.NumberTheory.BSD.C04.G.B.Cube
public import OAI.NumberTheory.BSD.C04.G.A.Reverse
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

namespace OAI.NumberTheory.BSD.C04.G

open MeasureTheory Set Real Filter Topology

namespace Force

/-! ## Operator B -/

def B (f : ℝ → ℝ) (z : ℝ) : ℝ := ∫ r in Ioi z, f r

structure Envelope (f : ℝ → ℝ) : Prop where
  anti : Antitone f
  nonneg z : 0 ≤ f z
  bound : ∃ c : ℝ, ∀ z, f z ≤ exp (-z) * c

variable {f g : ℝ → ℝ}

namespace Envelope

lemma int (hf : Envelope f) (z) : IntegrableOn f (Ioi z) := by
  obtain ⟨c, h⟩ := hf.bound
  exact ((integrableOn_exp_neg_Ioi z).integrable.mul_const c).mono'
    hf.anti.measurable.aestronglyMeasurable (.of_forall fun x =>
      (Real.norm_of_nonneg (hf.nonneg x)).le.trans (h x))

lemma mono (hf : Envelope f) (hg : Envelope g) (h : f ≤ g) : B f ≤ B g :=
  fun z => integral_mono (hf.int z) (hg.int z) h

lemma bound_B (hf : Envelope f) {c : ℝ} (h : ∀ z, f z ≤ exp (-z) * c) (z) :
    B f z ≤ exp (-z) * c := by
  rw [← integral_exp_neg_Ioi, ← integral_mul_const]
  exact integral_mono (hf.int z)
    ((integrableOn_exp_neg_Ioi z).integrable.mul_const c) h

lemma close (hf : Envelope f) : Envelope (B f) where
  nonneg _ := integral_nonneg hf.nonneg
  anti := fun {z _} h => setIntegral_mono_set (hf.int z)
    (.of_forall hf.nonneg) (.of_forall fun _ hx => Ioi_subset_Ioi h hx)
  bound := hf.bound.imp fun _ h => hf.bound_B h

lemma iter (hf : Envelope f) (n) : Envelope (B^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.close

lemma add_le_iter {k : ℝ → ℝ}
    (hf : Envelope f) (hg : Envelope g) (hk : Envelope k) (h : f + g ≤ k) (n) :
    B^[n] f + B^[n] g ≤ B^[n] k := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    intro z
    have i := ((hf.iter n).int z).integrable
    have j := ((hg.iter n).int z).integrable
    rw [Pi.add_apply, B, B, ← integral_add i j]
    exact integral_mono (i.add j) ((hk.iter n).int z) ih

lemma strict (hf : Envelope f) {c : ℝ} (h : ∀ z, f z ≤ exp (-z) * c)
    {z} (hz : f z < exp (-z) * c) : B f z < exp (-z) * c := by
  rw [← integral_exp_neg_Ioi, ← integral_mul_const, B, ← sub_pos,
    ← integral_sub ((integrableOn_exp_neg_Ioi z).integrable.mul_const c) (hf.int z),
    integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.mpr (h x))
      (((integrableOn_exp_neg_Ioi z).integrable.mul_const c).sub (hf.int z))]
  have hc : Continuous (fun x => exp (-x) * c) := by fun_prop
  obtain ⟨b, hb, e⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (lt_mem_nhds hz)))
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo z b) ?_)
  · rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.mpr hb
  exact fun x hx => (sub_pos.mpr ((hf.anti hx.1.le).trans_lt (e hx))).ne'

lemma strict_iter (hf : Envelope f) {c : ℝ} (h : ∀ z, f z ≤ exp (-z) * c)
    {z} (hz : f z < exp (-z) * c) (n) : B^[n] f z < exp (-z) * c := by
  induction n generalizing f with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih hf.close (hf.bound_B h) (hf.strict h hz)

end Envelope

/-! ## Joint delays -/

variable {D : ℕ} {w : Fin D → ℝ} {t₀ : ℝ → ℝ → ℝ}
variable (R : Reverse D w t₀)

lemma meas (i) : Measurable (Function.uncurry (R.t i)) := by
  have hc (u) : Continuous fun z => R.t i z u := by
    have h {x y} (e : x ≤ y) :
        dist (R.t i x u) (R.t i y u) ≤ dist (exp (-x)) (exp (-y)) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (R.anti_z i u e)), Real.dist_eq]
      exact (show _ ≤ exp (-x) - exp (-y) by linarith only [R.anti_gap i u e]).trans
        (le_abs_self _)
    have g : Continuous (fun z => exp (-z)) := by fun_prop
    rw [continuous_iff_continuousAt]
    intro z
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) ?_
      (tendsto_iff_dist_tendsto_zero.mp (g.tendsto z))
    intro x
    rcases le_total x z with e|e
    · exact h e
    · rw [dist_comm, dist_comm (exp _)]
      exact h e
  exact measurable_uncurry_of_continuous_of_measurable hc
    (fun z => (R.anti_u i z).measurable)

abbrev Space (D : ℕ) := ℝ × (Fin D → ℝ)

abbrev law (D : ℕ) (a : ℝ) : Measure (Space D) :=
  (volume.restrict (Ioo a 1)).prod (cube (Fin D))

def delay (w : Fin D → ℝ) (i : Fin (D + 1)) (x : Space D) : ℝ :=
  x.1 + ∑ j ∈ Finset.univ.filter (fun j : Fin D => j.val < i.val), w j * x.2 j

lemma delay_meas (w : Fin D → ℝ) (i) : Measurable (delay w i) := by
  unfold delay; fun_prop

def fresh (i : Fin D) (p : Space D × ℝ) : Space D :=
  (p.1.1, Function.update p.1.2 i p.2)

lemma delay_fresh (w : Fin D → ℝ) (i : Fin D) (x : Space D) (s) :
    delay w i.succ (fresh i (x, s)) = delay w i.castSucc x + s * w i := by
  have e : Finset.univ.filter (fun j : Fin D => j.val < i.succ.val) =
      insert i (Finset.univ.filter (fun j : Fin D => j.val < i.castSucc.val)) := by
    ext; simp; omega
  simp only [delay, fresh, e]
  rw [Finset.sum_insert (by simp), Function.update_self, add_assoc, mul_comm s,
    add_comm (w i * s)]
  congr 2
  exact Finset.sum_congr rfl (fun j hj => by
    have : j.val < i.val := (Finset.mem_filter.mp hj).2
    rw [Function.update_of_ne (by omega : j ≠ i)])

variable (a : ℝ)

lemma fresh_law (i : Fin D) :
    MeasurePreserving (fresh i) ((law D a).prod unitIntervalLaw) (law D a) :=
  ((MeasurePreserving.id _).prod (cube_update i)).comp (measurePreserving_prodAssoc ..)

def A (R : Reverse D w t₀) (a : ℝ) (i : Fin (D + 1)) (z : ℝ) : ℝ := ∫ x, R.t i z (delay w i x) ∂law D a

lemma integrable (i z) :
    Integrable (fun x => R.t i z (delay w i x)) (law D a) := by
  apply (integrable_const (exp (-z))).mono'
    ((R.anti_u i z).measurable.comp (delay_meas ..)).aestronglyMeasurable
  exact .of_forall fun _ => (Real.norm_of_nonneg (R.nonneg ..)).le.trans (R.bound ..)

lemma envelope (i) : Envelope (A R a i) where
  nonneg _ := integral_nonneg fun _ => R.nonneg ..
  anti _ _ h := integral_mono (integrable ..) (integrable ..) fun _ => R.anti_z _ _ h
  bound := ⟨(law D a).real univ, fun z => by
    calc
      _ ≤ ∫ _, exp (-z) ∂law D a := integral_mono (integrable ..)
        (integrable_const _) fun _ => R.bound ..
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]⟩

lemma step (i : Fin D) : A R a i.succ ≤ B (A R a i.castSucc) := by
  intro z
  let f := fun x => R.t i.succ z (delay w i.succ x)
  let g := fun x r => R.t i.castSucc r (delay w i.castSucc x)
  have ef := fresh_law a i
  have fi : Integrable f (law D a) := integrable ..
  have fp := (ef.integrable_comp fi.aestronglyMeasurable).mpr fi
  have gp : Integrable (Function.uncurry g) ((law D a).prod (volume.restrict (Ioi z))) := by
    apply ((integrableOn_exp_neg_Ioi z).integrable.comp_snd _).mono'
      ((meas R i.castSucc).comp (measurable_snd.prodMk
        ((delay_meas w i.castSucc).comp measurable_fst))).aestronglyMeasurable
    exact .of_forall fun _ => (Real.norm_of_nonneg (R.nonneg ..)).le.trans (R.bound ..)
  change (∫ x, f x ∂law D a) ≤ _
  calc
    _ = ∫ p, (f ∘ fresh i) p ∂((law D a).prod unitIntervalLaw) := by
      conv_lhs => rw [← ef.map_eq, integral_map ef.measurable.aemeasurable
        (by rw [ef.map_eq]; exact fi.aestronglyMeasurable)]
      rfl
    _ ≤ ∫ x, (∫ r in Ioi z, g x r) ∂law D a := by
      rw [integral_prod _ fp]
      refine integral_mono fp.integral_prod_left gp.integral_prod_left fun x => ?_
      simp only [Function.comp_apply, f, delay_fresh, integral_unitIntervalLaw]
      exact R.step ..
    _ = _ := integral_integral_swap gp

lemma iter_step (i) : A R a i ≤ B^[i.val] (A R a 0) := by
  induction i using Fin.induction with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Fin.val_succ, Function.iterate_succ_apply']
    exact (step R a i).trans ((envelope ..).mono ((envelope ..).iter _) ih)

lemma zero :
    A R a 0 = fun z => ∫ u in Ioo a 1, t₀ z u := by
  funext z
  rw [A, integral_prod _ (integrable ..)]
  simp [delay, R.first]

lemma last (hw : ∀ i, 0 ≤ w i) (z) : exp (-z) * weightedCall w a ≤ A R a (Fin.last D) z := by
  have hi := integrable R a (Fin.last D) z
  rw [A, integral_prod_symm _ hi, weightedCall, ← integral_const_mul]
  refine integral_mono_ae (cube_integrable (by fun_prop)) hi.integral_prod_right ?_
  filter_upwards [ae_cube, hi.prod_left_ae] with x hx ix
  let v := ∑ i, w i * x i
  have hv : 0 ≤ v := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hx i).1.le
  have he (u) : delay w (Fin.last D) (u, x) = u + v := by simp [delay, v]
  have h := setIntegral_mono_set (s := Ioo a (1 - v)) ix (.of_forall fun _ => R.nonneg ..)
    (Eventually.of_forall (show Ioo a (1 - v) ≤ Ioo a 1 from
      Ioo_subset_Ioo le_rfl (sub_le_self _ hv)))
  apply le_trans _ h
  have e : (∫ u in Ioo a (1 - v), R.t (Fin.last D) z (delay w (Fin.last D) (u, x))) =
      ∫ _ in Ioo a (1 - v), exp (-z) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    dsimp only
    rw [he]
    exact R.last z (lt_sub_iff_add_lt.mp hu.2)
  rw [e, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal', sub_right_comm 1 v a, mul_comm]

include R in
lemma lower (hw : ∀ i, 0 ≤ w i) {f : ℝ → ℝ}
    (hf : ∀ z, (∫ u in Ioo a 1, t₀ z u) = f z) :
    Envelope f ∧ ∀ z, exp (-z) * weightedCall w a ≤ B^[D] f z := by
  rw [← funext hf, ← zero R]
  exact ⟨envelope .., fun z => (last R a hw z).trans (iter_step R a (Fin.last D) z)⟩

end Force

open Force

public theorem force {D : ℕ} {γ : Type*}
    (w : γ → Fin D → ℝ) (loss : γ → ℝ) (t₀ : γ → ℝ → ℝ → ℝ)
    (R : ∀ x, Nonempty (Reverse D (w x) (t₀ x)))
    (hw : ∀ x i, 0 ≤ w x i)
    (a : ℝ) (price : γ → ℝ) (call : γ → ℝ → ℝ)
    (cost : ∀ x, (1 - loss x) * price x ≤ weightedCall (w x) a)
    (eqn : ∀ x z, (∫ u in Ioo a 1, t₀ x z u) = exp (-z) * call x z)
    (upper : ∀ x z, call x z ≤ price x)
    (finer : ∀ x, 0 < loss x → ∃ y u,
      loss y ≤ loss x / 2 ∧ loss u ≤ loss x / 2 ∧
      price x = price y + price u ∧
      ∀ z, call y z + call u z ≤ call x z)
    (x z) : call x z = price x := by
  let f x z := exp (-z) * call x z
  have data x := lower (R x).some a (hw x) (f := f x) (eqn x)
  have pos := exp_pos (-z)
  have cost' x : exp (-z) * ((1 - loss x) * price x) ≤ B^[D] (f x) z :=
    (mul_le_mul_of_nonneg_left (cost x) pos.le).trans ((data x).2 z)
  have up x z : f x z ≤ exp (-z) * price x :=
    mul_le_mul_of_nonneg_left (upper x z) (exp_pos _).le
  have price_nonneg x := nonneg_of_mul_nonneg_right
    (((data x).1.nonneg z).trans (up x z)) pos
  have lo ε (he : 0 < ε) : exp (-z) * ((1 - ε) * price x) ≤ B^[D] (f x) z := by
    have base x (h : loss x ≤ ε) := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) (price_nonneg x)) pos.le).trans (cost' x)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (loss x / ε) (show (1:ℝ) < 2 by norm_num)
    rw [div_lt_iff₀ he] at hn
    induction n generalizing x with
    | zero => apply base; simpa using hn.le
    | succ n ih =>
      rcases le_or_gt (loss x) ε with h | h
      · exact base x h
      obtain ⟨y,u,hy,hu,e,c⟩ := finer x (he.trans h)
      have l : loss x / 2 < 2 ^ n * ε := by rw [pow_succ] at hn; linarith only [hn]
      have fs : f y + f u ≤ f x := fun r => by
        rw [Pi.add_apply]
        unfold f
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (c r) (exp_pos _).le
      rw [e, mul_add, mul_add]
      exact (add_le_add (ih y (hy.trans_lt l)) (ih u (hu.trans_lt l))).trans
        ((data y).1.add_le_iter (data u).1 (data x).1 fs D z)
  have g : Continuous fun ε => exp (-z) * ((1 - ε) * price x) := by fun_prop
  have h := le_of_tendsto ((g.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin (a := 0) (s := Ioi 0) |>.mono lo)
  rw [sub_zero, one_mul] at h
  exact (upper x z).eq_or_lt.resolve_right (fun e =>
    h.not_gt ((data x).1.strict_iter (up x) (mul_lt_mul_of_pos_left e pos) D))

end OAI.NumberTheory.BSD.C04.G
