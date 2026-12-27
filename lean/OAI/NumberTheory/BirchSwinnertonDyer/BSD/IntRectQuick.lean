module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Fast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep.Action

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Efficiency from binary costs

Log-radius budget for the projections along a short route.
Every intermediate projection *target*, not necessarily every
intermediate object, has scaled-moderate volume given an upper bound
on box widths and left widths.
We use this to verify quickness, and compare matrix and native
efficiency directly.
-/

namespace BSD.P2.Realization
open Box Log P3 Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real

variable (R : Realization) {D E : R.Rect} {u : Route ℝ Pole}

private def ratioCap (f : ℝ) : ℝ := max (f / mass R.ref) 1

private lemma vol_le {f : ℝ} {N : ℕ}
    (hw : ∀ i, mass (D i) ≤ f) (hc : D.live.ncard ≤ N) :
    D.volume ≤ R.ratioCap f ^ N := by
  refine le_trans ?_ (pow_le_pow_right₀ (le_max_right ..) hc)
  rw [volume_eq D D.finite_live.toFinset (by simp),
    Set.ncard_eq_toFinset_card _ D.finite_live, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => ratio_nonneg ..) fun i _ => ?_
  unfold ratio ratioCap
  rcases le_total 0 (mass (D i) : ℝ) with e|e
  · rw [max_eq_left e]
    exact (div_le_div_of_nonneg_right (hw i) (Box.ref_pos R.ref).le).trans le_sup_left
  · rw [max_eq_right e,zero_div]
    exact zero_le_one.trans le_sup_right

private lemma cost_walk {f : ℝ} {N : ℕ} (h : u.Valid D E)
    (hw : ∀ i, mass (D i) ≤ f)
    (hs : ∀ i s, s ∈ u i → mass s.left ≤ f)
    (hc : D.live.ncard + u.length ≤ N)
    (t : ℝ) :
    ocost (h.eval R.VDiagram).arch (u.length * t) ≤
      ENNReal.ofReal ((u.length * R.ratioCap f ^ N) * exp (-t)) := by
  induction u using route_induction generalizing D with
  | empty =>
    rw [Valid.eval_base,length_base,Nat.cast_zero,zero_mul,R.VDiagram_ocost]; exact zero_le
  | cons i s u ih =>
    let F := D.update i s.left
    have w : ∀ j, mass (F j) ≤ f := by
      intro j
      rcases eq_or_ne j i with rfl|e
      · rw [update_self]; exact hs j s (by simp)
      · rw [update_of_ne _ e]; exact hw _
    have l : F.live.ncard + u.length ≤ N := by
      rw [length_append,length_step, ← add_assoc] at hc
      refine le_trans (Nat.add_le_add_right ?_ _) hc
      refine le_trans ?_ (Set.ncard_insert_le i _)
      refine Set.ncard_le_ncard ?_ (D.finite_live.insert i)
      intro j hj
      by_cases e : j = i
      · exact Or.inl e
      · exact Or.inr fun eq => hj (by rw [update_of_ne _ e, eq])
    have ih' := ih (valid_cons.mp h).2 w
      (fun j s h => hs j s (by simp [h])) l
    rw [Valid.eval_cons, Lat.comp_arch, Lat.comp_arch, length_append, length_step,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← zero_add (t + _)]
    refine (ocost_comp ..).trans ?_
    rw [R.VDiagram_ocost, zero_add]
    have v := R.vol_le w (le_trans (Nat.le_add_right ..) l)
    have : 0 ≤ R.ratioCap f ^ N := F.volume_nonneg.trans v
    rw [add_mul,one_mul,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (ocost_comp ..).trans (add_le_add ((R.proj_cost _ _).trans ?_) ih')
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg v ?_ F.volume_nonneg (exp_pos _).le
    exact (log_le_sub_one_of_pos (by positivity)).trans (by simp)

end BSD.P2.Realization

namespace BSD.P3.Vol
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real

lemma ScaledWeight.of_exp_tail {ι : Type} {C : Type*}
    [Category C] [Preadditive C] [CostCat C]
    {X Y : ι → C} {f : ∀ i, X i ⟶ Y i}
    {v T w a n M : ι → ℝ}
    (ha : Poly v (fun i => a i / scale (T i))) (hn : Poly v n)
    (hM : ScaledModerate v T M)
    (h : ∀ i t, 1 ≤ t →
      ocost (f i) (w i + (a i + n i * t)) ≤ ENNReal.ofReal (M i * exp (-t))) :
    ScaledWeight v T w f := by
  apply ScaledWeight.of_test
  intro κ d r hd y hy hy'
  refine ⟨_, (hd.trans (ha.comp r)).add ((hd.trans (hn.comp r)).mul
    ((hd.trans (hM.comp r)).add hy)), fun j => ?_⟩
  let i := r j
  let s := scale (T i)
  change ocost (f i) (w i + s * (a i / s + n i * (ell (M i) / s + y j))) ≤ _
  rw [mul_add, mul_div_cancel₀ _ (scale_pos _).ne', mul_left_comm s, mul_add s,
    mul_div_cancel₀ _ (scale_pos _).ne']
  refine (h i _ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · refine le_trans ?_ (le_add_of_nonneg_left (ell_nonneg _))
    exact one_le_mul_of_one_le_of_one_le (one_le_scale _) (hy' j)
  · have mi : M i ≤ exp (ell (M i)) := by rw [exp_ell]; linarith [le_abs_self (M i)]
    refine (mul_le_mul_of_nonneg_right mi (exp_pos _).le).trans ?_
    rw [← exp_add,neg_add,add_neg_cancel_left]

end BSD.P3.Vol

namespace BSD.P2.Realization
open Box Log P3 Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable (R : Realization) {ι : Type} {b : Budget ι}
variable {D E : ι → R.Rect} {u : ι → Route ℝ Pole}

lemma moderate_vol (hD : Fast b D) : ScaledModerate b.v b.T (fun i => R.vol (D i)) :=
  hD.card.of_le' fun i => by
    rw [R.vol_volume,abs_of_nonneg (Box.volume_nonneg _)]
    exact (D i).volume_le_card

lemma scaled_eval (hD : Fast b D) (hu : Short b u)
    (h : ∀ i, (u i).Valid (D i) (E i)) :
    Lat.ScaledTame b (fun i => (h i).eval R.VDiagram) := by
  refine .of_integral ?_ (fun i => R.integral_eval _)
  obtain ⟨f,hf,wf⟩ := hD.width
  obtain ⟨g,hg,wg⟩ := hu.width
  let N i := (D i).live.ncard + (u i).length
  let r i := R.ratioCap (max (f i) (g i))
  have hr : ScaledModerate b.v b.T r :=
    ((hf.max hg).div_const _).max (.const ..)
  have hv : ScaledModerate b.v b.T (fun i => r i ^ N i) := by
    simpa using ScaledModerate.prod (fun i (_ : Fin (N i)) => r i)
      (by simpa [N] using hD.size.add hu.len) (hr.comp Sigma.fst)
  refine ScaledWeight.of_exp_tail (a := fun _ => 0) (by simpa using Poly.const b.v 0)
    hu.len ((hu.len.scaled _).mul hv) (fun i t _ => ?_)
  rw [zero_add,zero_add]
  exact R.cost_walk _ (fun j => (wf i j).trans le_sup_left)
    (fun j s hs => (wg i j s hs).trans le_sup_right) le_rfl _

lemma quick_impl : R.rep.Quick R.plot := by
  intro ι b u h hu
  exact (R.scaled_eval (.base b) hu h).congr (fun i => (R.actA_loop _).symm)

lemma scaled_c (hD : Fast b D) (j : ∀ i, (D i).Index) :
    Lat.ScaledTame b (fun i => c R.VDiagram (D i) (j i)) :=
  R.scaled_eval hD (.cpath hD j) _

lemma scaled_d (hD : Fast b D) (j : ∀ i, (D i).Index) :
    Lat.ScaledTame b (fun i => d R.VDiagram (D i) (j i)) :=
  R.scaled_eval (.base b) (.dpath hD j) _

end BSD.P2.Realization

namespace BSD.P2.Realization
open Box Log P3 Vol

variable (R : Realization)

abbrev readV {D E : R.Rect} (f : R.rectW.obj D ⟶ R.rectW.obj E) :
    R.V D ⟶ R.V E := R.rep.native.read f

lemma readV_eq {D E : R.Rect} (f : R.rectW.obj D ⟶ R.rectW.obj E) :
    R.readV f = ∑ i, c R.VDiagram D i ≫
      ∑ j, (R.W.actA (f.matrix j i)).coeHom ≫ d R.VDiagram E j := rfl

section
variable {D E : R.Rect} (f : R.rectW.obj D ⟶ R.rectW.obj E)

lemma tame_readV : (R.readV f).IsTame := by
  rw [R.readV_eq]
  exact Lat.Hom.IsTame.sum _ (fun i _ => (R.tame_eval _).comp
    (Lat.Hom.IsTame.sum _ fun j _ => (R.W.isTame_actA _).comp (R.tame_eval _)))

variable {R} in
private lemma disc_sum {X Y : Lat R.sat} {ι : Type} (s : Finset ι)
    {a : ι → (X.arch ⟶ Y.arch)} {b : ι → (X.disc ⟶ Y.disc)}
    (h : ∀ i, Lat.HasDisc X Y (a i) (b i)) :
    Lat.HasDisc X Y (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lat.hasDisc_zero (X := X) (Y := Y))
  | insert _ _ e ih =>
    rw [Finset.sum_insert e,Finset.sum_insert e]
    exact (h _).add ih

lemma disc_readV :
    Lat.HasDisc _ _ (R.readV f).arch ((R.readLabel f).app EW.Z) := by
  let W := R.labelDiagram EW.Z
  change Lat.HasDisc (R.V D) (R.V E) _ (∑ i, c W D i ≫
    ∑ j, (R.act EW.Z (f.matrix j i)).coeHom ≫ d W E j)
  simp only [readV_eq,Lat.sum_arch,Lat.comp_arch,R.act_Z]
  exact disc_sum _ (fun i => (R.disc_eval _).comp
    (disc_sum _ fun j => (Lat.Hom.hasDisc (R.W.integral_actA _)).comp (R.disc_eval _)))

lemma integral_readV : (R.readV f).Integral := ⟨_, R.disc_readV f⟩

lemma readV_disc :
    (R.readV f).disc (R.integral_readV f) = (R.readLabel f).app EW.Z :=
  Lat.Hom.disc_eq _ (R.disc_readV f)

lemma readV_lift {g : R.V D ⟶ R.V E} (hg : g.IsTame) (hi : g.Integral) :
    ∃ f, R.readV f = g := by
  simp_rw [readV,← R.rep.hits_native]
  refine Rep.Hits.exists_of_mem (fun j i => ?_)
  exact ⟨R.W.mkA _ ((R.tame_eval _).comp (hg.comp (R.tame_eval _)))
    ((R.integral_eval _).comp (hi.comp (R.integral_eval _))),rfl⟩

end

variable {ι : Type} {b : Budget ι} {D E : ι → R.Rect}
variable (f : ∀ i, R.rectW.obj (D i) ⟶ R.rectW.obj (E i))

lemma good_iff_readV (hD : Fast b D) (hE : Fast b E) :
    R.plot.Good b (fun i => (f i).matrix) ↔ Lat.ScaledTame b (fun i => R.readV (f i)) := by
  constructor
  · intro h
    simp only [readV_eq]
    let κ := Σ i, (D i).Index
    let J := Σ i : κ, (E i.1).Index
    apply Lat.ScaledTame.sum hD.card
    refine (R.scaled_c (hD.comp Sigma.fst) (fun i : κ => i.2)).comp ?_
    apply Lat.ScaledTame.sum (hE.card.comp Sigma.fst)
    exact Lat.ScaledTame.comp ((h.comp (fun j : J => j.1.1)).entry
      (fun j => j.2) (fun j => j.1.2))
      (R.scaled_d (hE.comp (fun j : J => j.1.1)) (fun j => j.2))
  · intro h
    refine Plot.Good.test hE.card hD.card ?_
    intro κ r j k
    exact ((R.scaled_d (hD.comp r) k).comp
      ((h.reindex r).comp (R.scaled_c (hE.comp r) j))).congr (fun _ => R.rep.native.read_entry ..)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
