module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shadows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinProof.ThinApprox

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinProof

open Set _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
/-- Adjacent time slots. -/
lemma slots (T : ℝ) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    ∃ t : Fin n → ℝ,
      (∀ i, Ico (t i) (t i + d) ⊆ Ico T (T + n*d)) ∧
      Pairwise (fun i j => Disjoint (Ico (t i) (t i + d)) (Ico (t j) (t j + d))) := by
  refine ⟨fun i => T + (i.val : ℝ)*d, ?_, ?_⟩
  · intro i
    have h : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact Ico_subset_Ico (le_add_of_nonneg_right (by positivity))
      (by linarith only [mul_le_mul_of_nonneg_right h hd])
  · suffices ∀ i j : Fin n, i < j →
        Disjoint (Ico (T+i.val*d) (T+i.val*d+d)) (Ico (T+j.val*d) (T+j.val*d+d)) from
      fun _ _ h => (lt_or_gt_of_ne h).elim (this _ _) (fun h => (this _ _ h).symm)
    intro i j hij
    have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val < j.val from hij)
    exact disjoint_left.mpr (fun x hx hy => hx.2.not_ge ((by
      linarith only [mul_le_mul_of_nonneg_right h hd] : T+i.val*d+d ≤ T+j.val*d).trans hy.1))

/-- A run of thin ticks, placed in time slots. -/
structure Placed (F : Level) (T δ m : ℝ) (r : TickRun) : Prop where
  width : r.pole.width = m
  level (i) : (r.tick i).cell.F = F
  thin (i) : (r.tick i).Thin δ
  card : (r.n : ℝ) ≤ m * F.degree / δ^2 + 1
  time (i) (z : TimeAxis) : z ∈ (r.tick i).cell.set → z.t ∈ Ico T (T + r.n*δ)

lemma run (F : Level) (T : ℝ) {δ m : ℝ} (hδ : 0 < δ) (hm : 0 ≤ m) :
    ∃ r : TickRun, Placed F T δ m r := by
  rcases hm.eq_or_lt with he|hm
  · subst m
    exact ⟨0, by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp, fun i => Fin.elim0 i⟩
  let D : ℝ := F.degree
  have hD : 0 < D := by unfold D; exact_mod_cast F.degree_pos
  let n := ⌈m*D / δ^2⌉₊
  have hn : m*D / δ^2 ≤ (n : ℝ) := Nat.le_ceil _
  have hn' := lt_of_lt_of_le (by positivity) hn
  let d : ℝ := (m*D)/(n*δ)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ δ :=
    (div_le_iff₀ (by positivity : 0 < (n : ℝ)*δ)).mpr
      (((div_le_iff₀ (by positivity : 0 < δ^2)).mp hn).trans_eq (by ring))
  obtain ⟨t, ht, hs⟩ := slots T n hδ.le
  let y (i : Fin n) : Tick :=
    ⟨⟨F,1,t i,t i + δ,lt_add_of_pos_right _ hδ⟩,d,hd⟩
  have hdisj : Pairwise fun i j => (y i).pole ⊓ (y j).pole = 0 := by
    intro i j hij
    rw [Tick.pole_inf, disjoint_left]
    exact fun _ hx hy => disjoint_left.mp (hs hij) hx.1 hy.1
  have dur (i) : (y i).cell.dur = δ := add_sub_cancel_left _ _
  let r : TickRun := ⟨n,y,hdisj⟩
  refine ⟨r, ?_, fun _ => rfl, fun i => ⟨(dur i).le,hd'⟩,
    (Nat.ceil_lt_add_one (by positivity)).le,fun i _ hz => ht i hz.1⟩
  have hw (i : Fin n) : (y i).pole.width = d * (δ/D) := by
    rw [Tick.width, TimeCell.mass, dur]
  rw [r.width]
  change ∑ i, (y i).pole.width = m
  simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold d
  field_simp

public theorem thin_after (F : Level) {δ : ℝ} (hδ : 0 < δ)
    (T : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    ∃ r : TickRun, r.pole.width = m ∧ r.pole.After T ∧
      ∀ i, (r.tick i).cell.F = F ∧ (r.tick i).Thin δ := by
  obtain ⟨r,hr⟩ := run F T hδ hm
  refine ⟨r,hr.width, ⟨r.isAnchor,?_⟩, fun i => ⟨hr.level i, hr.thin i⟩⟩
  intro z hz
  obtain ⟨i,hi⟩ := r.pole_inr_pos.mp ((r.nonneg _).lt_of_ne hz.symm)
  exact (hr.time i z hi).1

section zone

/-- A bounded depth and time estimate for a pole. -/
structure Zone (N : ℝ) (s : Set ℝ) (A : Pole) : Prop where
  anchor : A.IsAnchor
  holds (z : TimeAxis) : A (.inr z) ≠ 0 → z.t ∈ s ∧ |A (.inr z)| ≤ N

variable {N : ℝ} {s s' : Set ℝ} {A A' : Pole}

lemma Zone.apart_of_disjoint (h : Zone N s A) (h' : Zone N s' A') (hd : Disjoint s s') :
    apart A A' := by
  rintro (w|z)
  · exact .inl (h.anchor w)
  by_contra! hn
  exact disjoint_left.mp hd (h.holds _ hn.1).1 (h'.holds _ hn.2).1

lemma Zone.after (h : Zone N s A) {T : ℝ} (hs : s ⊆ Ici T) : A.After T :=
  ⟨h.anchor, fun z hz => hs (h.holds z hz).1⟩

lemma Zone.bounded (h : Zone N s A) {B : ℝ} (hb : 0 ≤ B) (hn : N ≤ B)
    (hs : ∀ t ∈ s, |t| ≤ B) : A.BoundedBy B where
  depth := by
    rintro (w|z)
    · simpa [h.anchor w]
    by_cases hz : A (.inr z) = 0
    · simpa [hz]
    · exact (h.holds z hz).2.trans hn
  size := by
    rintro (w|z) hz
    · exact (hz (h.anchor _)).elim
    exact hs _ (h.holds z hz).1

namespace Placed

variable {F : Level} {t C m : ℝ} {r : TickRun}
variable (h : Placed F (t+N) N⁻¹ m r) (hN : 1 ≤ N) (hc : (r.n : ℝ) ≤ C)
include h hN hc

lemma time_margin (i) (z : TimeAxis) (hz : z ∈ (r.tick i).cell.set)
    {u : ℝ} (hu : |u - z.t| ≤ N) :
    u ∈ Ico t (t + (C+2*N)) := by
  have hz' := h.time i z hz
  have hn : (r.n : ℝ)*N⁻¹ ≤ C :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (inv_le_one_of_one_le₀ hN)).trans hc
  exact ⟨by linarith only [hz'.1,(abs_le.mp hu).1],
    by linarith only [hz'.2,(abs_le.mp hu).2,hn]⟩

lemma zone : Zone N (Ico t (t + (C+2*N))) r.pole := by
  refine ⟨r.isAnchor,fun z hz => ?_⟩
  obtain ⟨i,hi⟩ := r.pole_inr_pos.mp ((r.nonneg _).lt_of_ne hz.symm)
  rw [abs_of_nonneg (r.nonneg _), r.pole_eq hi]
  exact ⟨h.time_margin hN hc i z hi (by simpa using zero_le_one.trans hN),
    (h.thin i).2.trans ((inv_le_one_of_one_le₀ hN).trans hN)⟩

lemma zone_shadow {p : Profile} {i}
    (hg : Good p F N N (r.tick i) A) :
    Zone N (Ico t (t + (C+2*N))) A := by
  refine ⟨hg.covers.left,fun z hz => ?_⟩
  rw [abs_of_nonneg (hg.nonneg _)]
  exact ⟨h.time_margin hN hc i _ (r.tick i).center_mem (hg.bound z hz).1, (hg.bound z hz).2⟩

end Placed
end zone

variable {J K : Type}

lemma shadow_one [Fintype J] {p : K → Seam} {F : Level} {ε T N C B : ℝ} {M : J → ℝ}
    (hN : 1 ≤ N) (hw : ∀ k, Window (p k).toProfile ε F N)
    (hC : 0 ≤ C) (hc : ∀ j, (M j)⁺ * F.degree / (N⁻¹)^2 + 1 ≤ C)
    (hb : max (max N C) (|T| + Fintype.card J * (C+2*N)) ≤ B) :
    ∃ s : ShadowRuns p ε T M, s.Bounds F B := by
  have hn := zero_lt_one.trans_le hN
  let e := Fintype.equivFin J
  obtain ⟨t,ht,hd⟩ := slots T (Fintype.card J) (by positivity : 0 ≤ C+2*N)
  choose r hr using fun j => run F (t (e j)+N) (inv_pos.mpr hn) (posPart_nonneg (M j))
  choose A ha hwa using fun j i k =>
    (hw k).has _ ((hr j).level i).ge ((hr j).thin i)
  have hcard j := (hr j).card.trans (hc j)
  have hz j := (hr j).zone hN (hcard j)
  have hz' j i k := (hr j).zone_shadow hN (hcard j) (ha j i k)
  let S j := Ico (t (e j)) (t (e j) + (C+2*N))
  have hs j : S j ⊆ Ici T := fun _ hx => (ht (e j) hx).1
  have disj {j j'} (h : j ≠ j') : Disjoint (S j) (S j') :=
    hd (e.injective.ne h)
  let s : ShadowRuns p ε T M := {
    run := r
    width j := (hr j).width
    after j := (hz j).after (hs j)
    apart_run h := (hz _).apart_of_disjoint (hz _) (disj h)
    shadow := A
    covers j i k := (ha j i k).covers
    nonneg j i k := (ha j i k).nonneg
    shadow_after j i k := (hz' j i k).after (hs j)
    shadow_width := hwa
    apart_shadow_run h i k := (hz' _ i k).apart_of_disjoint (hz _) (disj h)
    apart_shadow h i k i' k' := (hz' _ i k).apart_of_disjoint (hz' _ i' k') (disj h)
  }
  rw [max_le_iff,max_le_iff] at hb
  have hb₀ := hn.le.trans hb.1.1
  have hsb j : ∀ x ∈ S j, |x| ≤ B := by
    intro x hx
    apply le_trans _ hb.2
    obtain ⟨h₁,h₂⟩ := ht (e j) hx
    refine abs_le.mpr ⟨?_,h₂.le.trans (add_le_add (le_abs_self _) le_rfl)⟩
    exact (neg_le_neg (le_add_of_nonneg_right (by positivity))).trans
      ((neg_abs_le T).trans h₁)
  exact ⟨s, {
    card j := (hcard j).trans hb.1.2
    level j := (hr j).level
    pole j := (hz j).bounded hb₀ hb.1.1 (hsb j)
    shadow_level j i k := (ha j i k).level
    shadow j i k := (hz' j i k).bounded hb₀ hb.1.1 (hsb j)
  }⟩

variable {I : Type} [Finite J] [Finite K]

public theorem shadow_all {u : I → ℝ} {p : I → K → Seam}
    {ε T : I → ℝ} {M : I → J → ℝ}
    (_hn : ∀ i k, 0 ≤ p i k) (hp : ∀ k, Controlled u (fun i => p i k))
    (he : ∀ i, 0 < ε i) (hε : ExpLin u (fun i => (ε i)⁻¹))
    (hT : ExpLin u T) (hM : ∀ j, ExpLin u (fun i => M i j)) :
    ∃ s : ∀ i, ShadowRuns (p i) (ε i) (T i) (M i),
      ShadowRuns.WithControl u s := by
  let := Fintype.ofFinite J
  obtain ⟨F,N,hN,hw⟩ := windows hp he hε
  have hcard j : ExpLin u (fun i => (M i j)⁺ * F.degree / ((N i)⁻¹)^2 + 1) := by
    have hm : ExpLin u (fun i => (M i j)⁺) := (hM j).max (.const _ _)
    simp only [inv_pow, div_inv_eq_mul]
    exact ((hm.mul (.const _ _)).mul (hN.pow _)).add (.const _ _)
  obtain ⟨C,hC,hc⟩ := common_expLin hcard
  let B i := max (max (N i) (C i)) (|T i| + Fintype.card J * (C i + 2*N i))
  have hB : ExpLin u B :=
    (hN.max hC).max (hT.abs.add ((ExpLin.const _ _).mul
      (hC.add ((ExpLin.const _ _).mul hN))))
  choose s hs using fun i =>
    shadow_one (T := T i) (hw i).1 (hw i).2 (zero_le_one.trans (hc i).1) (hc i).2
      (le_refl (B i))
  exact ⟨s,F,B,hB,hs⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinProof
