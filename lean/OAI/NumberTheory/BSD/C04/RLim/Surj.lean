module

public import OAI.NumberTheory.BSD.C04.RLim.Strong

/-!
# Diagonal saturation and representation of all flags

Includes a flag layer induction lemma, for reuse in local charge arguments.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology

namespace OAI.NumberTheory.BSD

section Layers

private lemma march {M δ : ℝ} (hM : 0 ≤ M) (hd : 0 < δ) (P : ℝ → Prop) (h0 : P 0)
    (h : ∀ s t, 0 ≤ s → s < t → t ≤ M → t - δ ≤ s → P s → P t) :
    P M := by
  suffices aux : ∀ (n : ℕ) t, 0 ≤ t → t ≤ M → t ≤ n * δ → P t by
    obtain ⟨n, hn⟩ := exists_nat_gt (M / δ)
    exact aux n M hM le_rfl ((div_lt_iff₀ hd).mp hn).le
  intro n
  induction n with
  | zero =>
    intro t ht _ hn
    rw [show t = 0 from le_antisymm (by simpa using hn) ht]
    exact h0
  | succ n ih =>
    intro t ht hm hn
    rcases le_or_gt t (n * δ) with he | he
    · exact ih t ht hm he
    · have z : 0 ≤ n * δ := by positivity
      apply h (n * δ) t z he hm _ (ih _ z (he.le.trans hm) le_rfl)
      simpa only [Nat.cast_succ, add_mul, one_mul, sub_le_iff_le_add] using hn

variable {K : Type*} [RankLat K]

/-- Approximate a nonnegative capped flag from below by appending layers
over its strict levels. Thus if a property is preserved by such extensions
(under compatibility hypotheses), the flag is in the closure of lower
approximants with that property. -/
lemma closure_by_layers {M : ℝ} (hM : 0 ≤ M) {f : F K} (hf : 0 ≤ f) (hf' : f ≤ anchor M)
    {P : F K → Prop} (h0 : P 0)
    (hstep : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ M →
      ∀ g : F K, 0 ≤ g → g ≤ f → g ≤ anchor s → scut f s ≤ cut g s →
      P g → P (g ⊔ dil t (indic (scut f t)))) :
    f ∈ closure {g | 0 ≤ g ∧ g ≤ f ∧ P g} := by
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨δ, hd, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * len f < ε ^ 2 :=
    ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      (((tendsto_nhdsWithin_of_tendsto_nhds (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id)).mul_const (len f)).eventually
        (gt_mem_nhds (by simpa using sq_pos_of_pos he)))).exists
  let R (s) := ∃ g : F K, 0 ≤ g ∧ g ≤ f ∧ g ≤ anchor s ∧ scut f s ≤ cut g s ∧ P g ∧
    ∀ d ≤ s, cut f d ≤ cut g (d - δ)
  suffices hm : R M by
    obtain ⟨g,hg,hgf,-,-,hp,h⟩ := hm
    have hu : f ≤ shift g δ := by
      refine le_iff_cut.mpr fun d => ?_
      rw [cut_shift]
      rcases le_or_gt d M with h' | h'
      · exact h d h'
      · rw [le_anchor_iff.mp hf' d h']
        exact bot_le
    have hn : 0 ≤ len g := by simpa using len_mono hg
    refine ⟨g, ⟨hg,hgf,hp⟩, ?_⟩
    rw [dist_comm]
    exact lt_of_pow_lt_pow_left₀ 2 he.le ((dist_sq_le_of_le hgf hu).trans_lt
      ((mul_le_mul_of_nonneg_left (sub_le_self _ hn) hd.le).trans_lt hδ))
  refine march hM hd R ?_ ?_
  · refine ⟨0, le_rfl, hf, by simp, by simp [cut_zero], h0, fun d hd' => ?_⟩
    rw [cut_zero, ite_eq_left (sub_nonpos.mpr (hd'.trans hd.le))]
    exact le_top
  · rintro s t hs hst ht hts ⟨g,hg,hgf,hgs,hs',hp,h⟩
    have ht' := hs.trans_lt hst
    refine ⟨_, le_sup_of_le_left hg, sup_le hgf ((dil_ind_le ht' hf).mpr (scut_le_cut ..)),
      sup_le (hgs.trans (anchor_mono hst.le)) ?_, ?_,
      hstep s t hs hst ht _ hg hgf hgs hs' hp, fun d hd => ?_⟩
    · rw [dil_ind_le ht' (anchor_nonneg ht'.le), cut_anchor, ite_eq_left le_rfl]
      exact le_top
    · rw [cut_sup, cut_dil_ind, ite_eq_right ht'.not_ge, ite_eq_left le_rfl]
      exact le_sup_right
    · refine le_trans ?_ (cut_mono le_sup_left _)
      rcases le_or_gt d s with hd' | hd'
      · exact h d hd'
      · exact (cut_le_scut f hd').trans (hs'.trans
          (antitone_cut g ((sub_le_sub_right hd δ).trans hts)))

/-- Generation as a closed set under shifts and appending scaled indicators. -/
lemma induction_flags {P : F K → Prop} (hc : IsClosed {x | P x}) (h0 : P 0)
    (hs : ∀ x, P x → ∀ t, P (shift x t))
    (hi : ∀ x, P x → ∀ t z, P (x ⊔ dil t (indic z))) (f) : P f := by
  refine hc.mem_of_tendsto (bt_tight f).tendsto_clip ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h := (inCap_clip f ((neg_nonpos.mpr ht).trans ht)).shift t
  rw [neg_add_cancel, InCap, anchor_zero] at h
  have e := closure_by_layers (add_nonneg ht ht) h.1 h.2 h0
    (fun _ _ _ _ _ x _ _ _ _ hx => hi x hx ..)
  have p := hs _ (closure_minimal (fun _ h => h.2.2) hc e) (-t)
  simpa using p

end Layers

namespace RLim

variable {ι : Type*} {U : Ultrafilter ι} [UFree U] {k : ι → ℝ}
variable {L : ι → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]
variable {r : RLim U k L K}

/-- A diagonal strongly representing the limit of a convergent sequence of
flags, simultaneously passing countably many tests. -/
lemma diag_FLim2 {x : ℕ → ∀ i, F (L i)} {a : ℕ → F K} {b}
    (hx : ∀ n, r.FLim2 (x n) (a n)) (ha : Tendsto a atTop (𝓝 b))
    {P : ℕ → ℕ → ι → Prop} (h : ∀ j, ∀ᶠ n in atTop, ∀ᶠ i in (U : Filter ι), P j n i) :
    ∃ d : ι → ℕ, Tendsto d U atTop ∧ r.FLim2 (fun i => x (d i) i) b ∧
      ∀ j, ∀ᶠ i in (U : Filter ι), P j (d i) i := by
  obtain ⟨u,-,up,ut⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have g (j) : ∀ᶠ n in atTop, ∀ᶠ i in (U : Filter ι),
      √(k i) * dist (x n i) (x j i) < dist b (a j) + u j ∧ P j n i := by
    filter_upwards [h j, (ha.dist (tendsto_const_nhds (x := a j))).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ (up j)))] with n hn he
    exact (((hx n).tendsto_dist (hx j)).eventually (gt_mem_nhds he)).and hn
  obtain ⟨d,dt,hd⟩ := UFree.diag g
  refine ⟨d, dt, FLim2.of_approx fun ε he => ?_, fun j => (hd j).mono fun _ => And.right⟩
  obtain ⟨j,hj,hj'⟩ := ((Metric.tendsto_nhds.mp ha _ (half_pos he)).and
    (ut.eventually (gt_mem_nhds (half_pos he)))).exists
  refine ⟨_, _, hx j, (hj.trans (half_lt_self he)).le, (hd j).mono fun i hi => hi.1.le.trans ?_⟩
  rw [dist_comm]
  exact (add_lt_add hj hj').le.trans_eq (add_halves ε)

variable (r)

lemma isClosed_FLim2 (p : ∀ i, F (L i) → Prop) :
    IsClosed {a | ∃ x, r.FLim2 x a ∧ ∀ᶠ i in (U : Filter ι), p i (x i)} := by
  apply isClosed_of_closure_subset
  intro b hb
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp hb
  choose x hx hp using ha
  obtain ⟨_, -, hd, h⟩ := diag_FLim2 hx ht (P := fun _ n i => p i (x n i)) (fun _ => .of_forall hp)
  exact ⟨_, hd, h 0⟩

lemma surj_FLim2 (a : F K) : ∃ x, r.FLim2 x a := by
  refine induction_flags (P := fun a => ∃ x, r.FLim2 x a) ?_ ⟨_, r.FLim2_zero⟩ ?_ ?_ a
  · simpa using r.isClosed_FLim2 (fun _ _ => True)
  · rintro _ ⟨_, hx⟩ t; exact ⟨_, hx.shift t⟩
  · rintro _ ⟨_, hx⟩ t z
    obtain ⟨w,rfl⟩ := r.surj z
    exact ⟨_, hx.sup ((r.FLim2_indic w).dil t)⟩

/-- A strong representative. -/
def frep (a : F K) : ∀ i, F (L i) := (r.surj_FLim2 a).choose

lemma FLim2_frep (a) : r.FLim2 (r.frep a) a := (r.surj_FLim2 a).choose_spec

lemma surj_FLim2_cap {s t} (hst : s ≤ t) {a : F K} (ha : InCap s t a) :
    ∃ x, r.FLim2 x a ∧ ∀ i, InCap s t (x i) := by
  exact ⟨_, ha.clip_eq ▸ (r.FLim2_frep a).clip s t, fun _ => inCap_clip _ hst⟩

lemma FLim2_iff_dist {x : ∀ i, F (L i)} {a} :
    r.FLim2 x a ↔ Tendsto (fun i => √(k i) * dist (x i) (r.frep a i)) U (𝓝 0) := by
  constructor
  · intro h; simpa using h.tendsto_dist (r.FLim2_frep a)
  · exact fun h => (r.FLim2_frep a).congr_dist
      (h.congr' (.of_forall fun _ => by rw [dist_comm]))

end RLim
end OAI.NumberTheory.BSD
