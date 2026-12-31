module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Pay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular

/-! # Payments at infinity -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open Filter
open scoped Topology

private lemma tendsto_select (s : ℝ → Set ℝ) (hs : ∀ n, (s n).Nonempty)
    (hn : ∀ n, 0 ∈ lowerBounds (s n))
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ε ∈ s n) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n, e n ∈ s n := by
  choose e he he' using fun n => exists_lt_of_csInf_lt (hs n)
    (show _ < sInf (s n) + (max n 1)⁻¹ by exact lt_add_of_pos_right _ (by positivity))
  refine ⟨e, tendsto_order.2 ⟨fun a ha ↦ .of_forall fun n => ha.trans_le (hn n (he n)), ?_⟩, he⟩
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), eventually_ge_atTop 1,
      tendsto_inv_atTop_zero.eventually (gt_mem_nhds (half_pos hε))] with n hs hn1 hx
  apply (he' n).trans_le
  rw [max_eq_left hn1]
  have := csInf_le ⟨_, hn n⟩ hs
  linarith

variable {R : Arith} {A : R.Bundle} {X Y : ℝ → A.Cut} {p q : ℝ → ℝ}

namespace Pays

lemma exists_approx (h : A.Pays X p) :
    ∃ Z : ℝ → A.Cut, ∃ e : ℝ → ℝ, Tendsto (fun n => dist (X n) (Z n)) atTop (𝓝 0) ∧
      Tendsto e atTop (𝓝 0) ∧ ∀ n, (↑(p n - e n) : EReal) ≤ A.d (Z n) := by
  let s (n) := {ε | ∃ Z, dist (X n) Z ≤ ε ∧ (↑(p n - ε) : EReal) ≤ A.d Z}
  have hs (n) : (s n).Nonempty := by
    refine ⟨max _ (p n), ⊥, le_max_left _ _, ?_⟩
    rw [A.d_bot, EReal.coe_nonpos, sub_nonpos]
    exact le_max_right _ _
  have hn (n) : 0 ∈ lowerBounds (s n) := by
    rintro ε ⟨Z, hd, _⟩
    exact dist_nonneg.trans hd
  obtain ⟨e, he, he'⟩ := tendsto_select s hs hn h
  choose Z hd hz using he'
  exact ⟨Z, e, squeeze_zero (fun _ => dist_nonneg) hd he, he, hz⟩

lemma of_approx (hd : Tendsto (fun n => dist (X n) (Y n)) atTop (𝓝 0))
    (he : Tendsto q atTop (𝓝 0)) (hy : ∀ᶠ n in atTop, (↑(p n - q n) : EReal) ≤ A.d (Y n)) :
    A.Pays X p := by
  intro ε hε
  filter_upwards [hd.eventually (ge_mem_nhds hε), he.eventually (ge_mem_nhds hε), hy] with n hd he hy
  exact ⟨_, hd, le_trans (EReal.coe_le_coe_iff.2 (sub_le_sub_left he _)) hy⟩

lemma exact_of (h : ∀ᶠ n in atTop, (p n : EReal) ≤ A.d (X n)) : A.Pays X p := by
  intro ε hε
  filter_upwards [h] with n h
  exact ⟨X n, by simpa using hε.le, le_trans (EReal.coe_le_coe_iff.2 (sub_le_self _ hε.le)) h⟩

lemma closed
    (h : ∀ ε > (0 : ℝ), ∃ Y q, A.Pays Y q ∧
      ∀ᶠ n in atTop, dist (X n) (Y n) ≤ ε ∧ p n - ε ≤ q n) : A.Pays X p := by
  intro ε hε
  obtain ⟨Y, q, hq, h⟩ := h (ε/2) (half_pos hε)
  filter_upwards [h, hq _ (half_pos hε)] with n hn hh
  obtain ⟨Z, hd, hz⟩ := hh
  exact ⟨Z, (dist_triangle _ (Y n) _).trans ((add_le_add hn.1 hd).trans_eq (add_halves ε)),
    le_trans (EReal.coe_le_coe_iff.2 (by linarith [hn.2])) hz⟩

lemma mono (h : A.Pays X p) (hp : ∀ ε > 0, ∀ᶠ n in atTop, q n - ε ≤ p n) : A.Pays X q := by
  apply closed
  intro ε hε
  exact ⟨_, _, h, (hp ε hε).mono fun _ hh => ⟨by simpa using hε.le, hh⟩⟩

lemma congr (h : A.Pays X p) (hd : Tendsto (fun n => dist (Y n) (X n)) atTop (𝓝 0)) :
    A.Pays Y p :=
  closed fun _ hε => ⟨_, _, h, (hd.eventually (ge_mem_nhds hε)).mono fun _ hh =>
    ⟨hh, sub_le_self _ hε.le⟩⟩

lemma comp (h : A.Pays X p) {i : ℝ → ℝ} (hi : Tendsto i atTop atTop) :
    A.Pays (fun n => X (i n)) (fun n => p (i n)) :=
  fun ε hε => hi.eventually (h ε hε)

lemma limit [Coherent R] (h : A.Pays X p)
    {ι : Type*} {l : Filter ι} [l.NeBot] {i : ι → ℝ} (hi : Tendsto i l atTop)
    {x : A.Cut} (hx : Tendsto (fun j => X (i j)) l (𝓝 x)) {c : ℝ}
    (hp : Tendsto (fun j => p (i j)) l (𝓝 c)) : (c : EReal) ≤ A.d x := by
  obtain ⟨Z, e, hd, he, hz⟩ := h.exists_approx
  have hZ : Tendsto (fun j => Z (i j)) l (𝓝 x) := hx.congr_dist (hd.comp hi)
  by_contra! h'
  obtain ⟨a, ha, ha'⟩ := EReal.exists_between_coe_real h'
  have he' : Tendsto (fun j => p (i j) - e (i j)) l (𝓝 c) := by
    simpa only [sub_zero, Function.comp_apply] using hp.sub (he.comp hi)
  obtain ⟨j, hj, hj'⟩ := ((he'.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.1 ha'))).and
    (hZ.eventually (Coherent.usc A x _ ha))).exists
  exact hj'.not_ge ((EReal.coe_le_coe_iff.2 hj.le).trans (hz _))

end Pays

lemma Pays.sup_inf (hx : A.Pays X p) (hy : A.Pays Y q) (hA : A.Neutral) :
    A.Pays (fun n => X n ⊔ Y n) (fun n => p n + q n) ∧
      A.Pays (fun n => X n ⊓ Y n) (fun n => p n + q n) := by
  obtain ⟨U, e, hU, he, hu⟩ := hx.exists_approx
  obtain ⟨V, f, hV, hf, hv⟩ := hy.exists_approx
  have hd := hU.add hV
  have he := he.add hf
  rw [zero_add] at hd he
  have hdist (n) :
      dist (X n ⊔ Y n) (U n ⊔ V n) + dist (X n ⊓ Y n) (U n ⊓ V n) ≤
        dist (X n) (U n) + dist (Y n) (V n) := rdist_sup_add_rdist_inf ..
  have hdeg (n) :
      (↑(p n + q n - (e n + f n)) : EReal) ≤ A.d (U n ⊔ V n) + A.d (U n ⊓ V n) := by
    rw [add_sub_add_comm, EReal.coe_add]
    exact (add_le_add (hu n) (hv n)).trans (A.d_add_d_le ..)
  constructor
  · refine of_approx (Y := fun n => U n ⊔ V n) ?_ he (.of_forall fun n =>
      (hdeg n).trans (add_le_of_nonpos_right (hA.nonpos _)))
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => le_trans (le_add_of_nonneg_right dist_nonneg) (hdist n)) hd

  · refine of_approx (Y := fun n => U n ⊓ V n) ?_ he (.of_forall fun n =>
      (hdeg n).trans (add_le_of_nonpos_left (hA.nonpos _)))
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => le_trans (le_add_of_nonneg_left dist_nonneg) (hdist n)) hd

lemma Cheap.sup (hx : A.Cheap X) (hy : A.Cheap Y) (hA : A.Neutral) :
    A.Cheap (fun n => X n ⊔ Y n) := by simpa only [Cheap, zero_add] using (hx.sup_inf hy hA).1

lemma Cheap.inf (hx : A.Cheap X) (hy : A.Cheap Y) (hA : A.Neutral) :
    A.Cheap (fun n => X n ⊓ Y n) := by simpa only [Cheap, zero_add] using (hx.sup_inf hy hA).2

lemma Cheap.clear [Coherent R] (h : A.Cheap X) (hA : A.Neutral)
    {ι : Type*} {l : Filter ι} [l.NeBot] {i : ι → ℝ} (hi : Tendsto i l atTop)
    {x : A.Cut} (hx : Tendsto (fun j => X (i j)) l (𝓝 x)) : A.Clear x := by
  apply le_antisymm (hA.nonpos _)
  simpa only [EReal.coe_zero] using h.limit hi hx tendsto_const_nhds

lemma Clear.cheap {x : A.Cut} (h : A.Clear x) : A.Cheap (fun _ => x) :=
  Pays.exact_of (.of_forall fun _ => by rw [EReal.coe_zero]; exact h.ge)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
