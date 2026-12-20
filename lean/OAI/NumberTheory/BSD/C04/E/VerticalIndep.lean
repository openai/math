module
public import OAI.NumberTheory.BSD.C04.E.Vertical
public import OAI.NumberTheory.BSD.C04.B.Complete.JetLocal
import OAI.NumberTheory.BSD.C04.E.VerticalContact
import OAI.NumberTheory.BSD.C04.B.Complete.JetAll
import OAI.NumberTheory.BSD.C04.B.Complete.JetRows
import OAI.NumberTheory.BSD.C02.Tape.HubOps
import OAI.NumberTheory.BSD.C02.Entropy.PageOps
import OAI.NumberTheory.BSD.C04.Down.Flag
import OAI.NumberTheory.BSD.C04.Indep
import OAI.NumberTheory.ShaFiniteness.Green.Height

noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.BSD OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Filter

namespace OAI.NumberTheory.BSD.C04.Layout
open C02 Finset

variable {s : Scale} {X : Coord s} {ι κ : Type} [Fintype κ] {a : ι → ℝ}
  (l : Layout X a) {K : NF} {E : Geo}

private lemma prefixes (j : ι) (t : κ → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i < a j) :
    ∀ᶠ n in divF, ∃ d : κ → ℕ, (∑ i, d i) < l.d n j ∧
      ∀ i k, l.y n k j < t i → ((l.idx n k).2 j).val < d i := by
  have hpos : 0 < 1 - (∑ i, t i) / a j := sub_pos.mpr ((div_lt_one (l.pos j)).mpr hs)
  have hl := (tendsto_natCast_atTop_atTop.comp (l.tendsto_d_atTop j)).const_mul_atTop hpos
  filter_upwards [hl.eventually (eventually_gt_atTop (Fintype.card κ : ℝ))] with n hn
  refine ⟨fun i ↦ ⌈t i / a j * l.d n j⌉₊, ?_, ?_⟩
  · rw [← Nat.cast_lt (α := ℝ), Nat.cast_sum]
    refine lt_of_le_of_lt (sum_le_sum fun i _ ↦
      (Nat.ceil_lt_add_one (mul_nonneg (div_nonneg (ht i) (l.pos j).le) (Nat.cast_nonneg _))).le) ?_
    rw [sum_add_distrib, ← sum_mul, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_one,
      ← lt_sub_iff_add_lt', ← one_sub_mul]
    exact hn
  · intro i k hk
    rw [Nat.lt_ceil, div_mul_eq_mul_div, lt_div_iff₀' (l.pos j)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (show (0:ℝ) ≤ 1/2 by norm_num)) (l.pos j).le)
      ((div_lt_iff₀ (Nat.cast_pos.mpr (l.pos_d n k j))).mp hk)

variable [AG.JetMatAPI] [AG.JetLocalAPI] {v : K.Pl} {c : Tint}
  (hc : c.F ≤ K) (hg : E.Good v.1) [DecidableEq κ]

include hg in
private lemma projector_unary (Q : κ → Pt)
    (hQ : ∀ i, Q i ∈ Defined E K.field) (hi : Function.Injective Q)
    (hsep : ∀ g ∈ c.colors hc, ∀ i i',
      contact E (.fin (v.twist g).lift) (Q i) (Q i') = 0)
    {m : ℕ} {d : κ → ℕ} (hs : ∑ i, d i < m) (i : κ) :
    ∃ M : Matrix (Fin m) (Fin m) ℂ, (∀ r k, M r k ∈ K.field) ∧
      (∀ g ∈ c.colors hc, ∀ r k, ‖(v.twist g).lift (M r k)‖ ≤ 1) ∧
      ∀ i' (r : Fin m), r.val < d i' → ∀ k,
        (AG.jetMat E m K.field (Q i') v.1 * M) r k =
          if i' = i then AG.jetMat E m K.field (Q i') v.1 r k else 0 := by
  have hd (i) : d i ≤ m :=
    (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hs.le
  have hn : (c.colors hc).Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ), Tint.card_colors]
    exact div_pos (Nat.cast_pos.mpr K.deg_pos) (Nat.cast_pos.mpr c.F.deg_pos)
  have sep g (h : g ∈ c.colors hc) :
      Pairwise (fun i i' ↦ E.rho (.fin (v.twist g).lift) (Q i - Q i') = 1) := by
    intro i i' ne
    rw [rho_eq_exp _ hg (hi.ne ne), hsep _ h, neg_zero, Real.exp_zero]
  obtain ⟨g,h⟩ := hn
  obtain ⟨B,hB⟩ := AG.JetLocalAPI.split_all hg _ Q hQ (sep g h) m d hd hs
  let A i := AG.jetRows E m K.field (Q i) v.1 (hd i)
  refine ⟨B i * A i, ?_, ?_, ?_⟩
  · intro r k
    rw [Matrix.mul_apply]
    exact K.field.sum_mem fun _ _ ↦ K.field.mul_mem
      ((hB i).2.2.1 ..) (AG.jetMat_mem (hQ i) ..)
  · intro g h r k
    rw [Matrix.mul_apply, map_sum]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro j _
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((hB i).2.2.2 _ (sep g h) _ _)).trans (AG.jetMat_fin (hQ i) ..)
  · intro i' r hr k
    change (A i' * (B i * A i)) ⟨r,hr⟩ k = _
    rw [← Matrix.mul_assoc]
    unfold A
    split
    · subst i'; rw [(hB i).1, Matrix.one_mul]; rfl
    · rw [(hB i').2.1 i ‹_›, Matrix.zero_mul]; rfl

include hg in
private lemma projector [Fintype ι] (P : κ → ι → Pt) (t : κ → ℝ) (j : ι)
    (hP : ∀ i k, P i k ∈ Defined E K.field)
    (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i < a j)
    (hi : Function.Injective (fun i ↦ P i j))
    (hsep : ∀ g ∈ c.colors hc, ∀ i i',
      contact E (.fin (v.twist g).lift) (P i j) (P i' j) = 0)
    (i : κ) :
    ∃ M : Tbl X X ℂ, M.DefinedAt v (c.colors hc) ∧
      ∀ᶠ n in divF, ∀ i' r, l.y n r j < t i' → ∀ k,
        (l.jet E K (P i') v.1 n * M n) r k =
          if i' = i then l.jet E K (P i') v.1 n r k else 0 := by
  classical
  suffices ∀ᶠ n in divF, ∃ M : Matrix (X n) (X n) ℂ, (∀ r k, M r k ∈ K.field) ∧
      (∀ g ∈ c.colors hc, ∀ r k, ‖(v.twist g).lift (M r k)‖ ≤ 1) ∧
      ∀ i' r, l.y n r j < t i' → ∀ k,
        (l.jet E K (P i') v.1 n * M) r k =
          if i' = i then l.jet E K (P i') v.1 n r k else 0 by
    obtain ⟨S,hS,h⟩ := eventually_iff_exists_mem.mp this
    choose! M hM using h
    exact ⟨M, fun g hg ↦ ⟨mem_of_superset hS fun _ hn ↦ (hM _ hn).1,
      mem_of_superset hS fun _ hn ↦ (hM _ hn).2.1 _ hg⟩,
      mem_of_superset hS fun _ hn ↦ (hM _ hn).2.2⟩
  filter_upwards [l.prefixes j t ht hs] with n hn
  obtain ⟨d,hs',hd⟩ := hn
  obtain ⟨M,hm,hb,he⟩ := projector_unary hc hg _ (fun i ↦ hP i j) hi hsep hs' i
  refine ⟨l.prod n (Function.update (fun _ ↦ 1) j M), ?_, ?_, ?_⟩
  · refine l.prod_mem n _ K.field.toSubsemiring ?_
    intro k
    by_cases h : k = j
    · subst k; rw [Function.update_self]; exact hm
    · rw [Function.update_of_ne h]
      intro _ _; rw [Matrix.one_apply]; split <;> simp
  · refine fun g hg ↦ l.prod_norm_le_one n _ _ ?_
    intro k
    by_cases h : k = j
    · subst k; rw [Function.update_self]; exact hb g hg
    · rw [Function.update_of_ne h]
      intro _ _; rw [Matrix.one_apply]; split <;> simp
  · intro i' r hr k
    rw [jet, prod_mul_prod]
    split
    · rename_i h
      rw [prod_apply,prod_apply]
      refine if_congr Iff.rfl (prod_congr rfl fun j' _ ↦ ?_) rfl
      by_cases hj : j' = j
      · subst j'
        rw [Function.update_self, he _ _ (hd i' r hr), ite_eq_left h]
      rw [Function.update_of_ne hj, mul_one]
    · by_contra h
      apply l.factor_ne n _ h j
      rw [Function.update_self, he _ _ (hd i' r hr), ite_eq_right ‹_›]

end OAI.NumberTheory.BSD.C04.Layout

namespace OAI.NumberTheory.BSD.C02.Hub
open C04 Stage.Obj

variable {κ : Type} [Fintype κ]

private lemma indep_map {C : Stage} [C.Full] {X Y : C.Obj} (f : X ⟶ₒ Y) (U : X.Cut)
    (hk : U ⊓ f.ker = ⊥) {V : κ → X.Cut} (hv : ∀ i, V i ≤ U)
    (hi : iSupIndep V) : iSupIndep (fun i ↦ f.map (V i)) := by
  have hl (W) (hw : W ≤ U) : len (f.map W) = len W := by
    have hw' : W ⊓ f.ker = ⊥ :=
      le_bot_iff.mp ((inf_le_inf_right _ hw).trans hk.le)
    rw [f.len_map, gap_eq, hw', len_bot, sub_zero]
  rw [iSupIndep_iff_len_iSup, ← f.gc.l_iSup, hl _ (iSup_le hv), hi.len_iSup]
  exact Finset.sum_congr rfl fun i _ ↦ (hl _ (hv i)).symm

variable {C : ℝ} {s : Scale} {K : NF} (H : Hub C s K)
  {X : Coord s} {B : Box} {v : K.Pl}

omit [Fintype κ] in
private lemma rowSlot_indep [DecidableEq κ] {A : Finset K.Gal} {d : ℝ} {k : ℕ}
    (he : Enough v.1 k B d) (J : κ → Tbl X X ℂ) (p : κ → ∀ n, X n → Prop)
    (hj : ∀ i, (J i).DefinedAt v A)
    (h : ∀ i, ∃ M : Tbl X X ℂ, M.DefinedAt v A ∧
      ∀ᶠ n in divF, ∀ i' r, p i' n r → ∀ k,
        (J i' n * M n) r k = if i' = i then J i' n r k else 0) :
    iSupIndep (fun i ↦ H.rowSlot v d k B A (J i) (fun _ ↦ p i)) := by
  classical
  let U i := H.rowSlot v d k B A (J i) (fun _ ↦ p i)
  change iSupIndep U
  intro i
  obtain ⟨M,hm,hM⟩ := h i
  have proj i' x (hx : x ∈ U i') : H.onD v d k M x = if i' = i then x else 0 := by
    dsimp only [U,rowSlot] at hx
    rw [← (H.onD ..).gc.l_iSup] at hx
    obtain ⟨y,hy,rfl⟩ := Hom.mem_map.mp hx
    have hy' : y ∈ H.slot v d k X B A :=
      (iSup_le (fun t ↦ H.slot_mono X he (B.subHeight_le t) le_rfl)) hy
    let R := (Tbl.diag X ℂ (p i')).mul (J i')
    have hr : R.DefinedAt v A := ((Tbl.price_diag K _).intg.definedAt v A).mul (hj i')
    have hR : ∀ᶠ n in divF, R.mul M n = (if i' = i then R else 0) n := by
      filter_upwards [hM] with n hn
      ext r k
      rw [show R.mul M = (Tbl.diag X ℂ (p i')).mul ((J i').mul M) from
        funext fun _ ↦ Matrix.mul_assoc .., Tbl.diag_mul_apply]
      by_cases h : i' = i
      · rw [ite_eq_left h]
        dsimp only [R]
        rw [Tbl.diag_mul_apply]
        exact if_ctx_congr Iff.rfl (fun hp ↦ (hn i' r hp k).trans (ite_eq_left h)) (fun _ ↦ rfl)
      · rw [ite_eq_right h]
        split
        · exact (hn i' r ‹_› k).trans (ite_eq_right h)
        · rfl
    rw [← H.onD_mul_slot he hr hm hy', H.onD_congr v d k hR]
    split
    · rfl
    · rw [H.onD_zero]; rfl
  have hker : (⨆ i', ⨆ _ : i' ≠ i, U i') ≤ (H.onD v d k M).ker :=
    iSup₂_le fun i' ne x hx ↦ Hom.mem_ker.mpr ((proj i' x hx).trans (ite_eq_right ne))
  rw [disjoint_iff, ← le_bot_iff]
  rintro x ⟨hx,hx'⟩
  exact ((proj i x hx).trans (ite_eq_left rfl)).symm.trans (Hom.mem_ker.mp (hker hx'))

open Topology

/-- A general endpoint closure by contracting all depths. -/
private lemma indep_endpoint {L : Type*} [RankLat L]
    {a : ℝ} (ha : 0 < a) (U : κ → ℝ → L) (hm : ∀ i, Monotone (U i))
    (hc : ∀ i, Continuous (fun x ↦ len (U i x)))
    (t : κ → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i ≤ a)
    (h : ∀ d : κ → ℝ, (∀ i, 0 ≤ d i) → ∑ i, d i < a → iSupIndep (fun i ↦ U i (d i))) :
    iSupIndep (fun i ↦ U i (t i)) := by
  have hl : Tendsto (fun x : ℝ ↦ ∑ i, len (U i (x * t i))) (𝓝[<] 1)
      (𝓝 (∑ i, len (U i (t i)))) := by
    refine tendsto_finsetSum _ fun i _ ↦ ((hc i).tendsto _).comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa only [id_eq,one_mul] using
      (tendsto_id (x := 𝓝 (1 : ℝ))).mul_const (t i)
  refine iSupIndep_of_sum_le_len_iSup (le_of_tendsto hl ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  rw [← (h _ (fun i ↦ mul_nonneg hx.1.le (ht i)) ?_).len_iSup]
  · exact len_mono (iSup_mono fun i ↦ hm i (mul_le_of_le_one_left (ht i) hx.2.le))
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hs hx.1.le).trans_lt
      (mul_lt_of_lt_one_left ha hx.2)

variable [AG.JetMatAPI] [AG.JetLocalAPI] [CellAPI] [RepAPI] [DownAPI]
  {E : Geo} {ι : Type} [Fintype ι] {a : ι → ℝ} (l : Layout X a)
  {w : ℝ} {c : Tint}

private lemma vdown_spec_indep_proof
    (hc : c.F ≤ K) (ha : B.h * logp v.1 ≤ w) (hg : E.Good v.1)
    (P : κ → ι → Pt) (t : κ → ℝ) (j : ι)
    (hP : ∀ i k, P i k ∈ Defined E K.field)
    (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i ≤ a j)
    (hi : Function.Injective (fun i ↦ P i j))
    (hsep : ∀ g ∈ c.colors hc, ∀ i i',
      contact E (.fin (v.twist g).lift) (P i j) (P i' j) = 0)
    (d : ℝ) :
    iSupIndep (fun i ↦ H.spec v d ((H.vdown E l w B c (P i)).cut (Age.yPrefix j (t i)))) := by
  classical
  refine indep_endpoint (l.pos j)
    (fun i x ↦ H.spec v d ((H.vdown E l w B c (P i)).cut (Age.yPrefix j x))) ?_ ?_ t ht hs ?_
  · exact fun i _ _ h ↦ H.spec_mono _ _ ((H.vdown ..).cut_mono
      (fun _ hx ↦ lt_of_lt_of_le hx h))
  · intro i
    have hl x := (H.vdown E l w B c (P i)).len_cut (Age.yPrefix j x)
    simp_rw [H.len_spec, hl, Age.real_yPrefix B.pos l.pos]
    fun_prop
  intro t ht hs
  obtain ⟨k,he⟩ := (eventually_enough v.1 B d).exists
  simp_rw [fun i ↦ H.spec_vdown l hc ha he (hP i)]
  refine indep_map _ _ (H.send_slot_inj X (c.colors hc) he ha)
    (fun i ↦ H.rowSlot_le_slot he ..) ?_
  exact H.rowSlot_indep he _ (fun i n r ↦ l.y n r j < t i)
    (fun i _ _ ↦ l.jet_local (hP i) _ _) (l.projector hc hg P t j hP ht hs hi hsep)

private lemma vdown_indep_proof
    (hw : B.m ≤ w) (hc : c.F ≤ K)
    (P : κ → ι → Pt) (t : κ → ℝ) (j : ι)
    (hP : ∀ i k, P i k ∈ Defined E K.field)
    (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i ≤ a j)
    (hi : Function.Injective (fun i ↦ P i j)) :
    iSupIndep (fun i ↦ (H.vdown E l w B c (P i)).cut (Age.yPrefix j (t i))) := by
  have hp := eventually_all.mpr fun i ↦ eventually_all.mpr fun i' ↦
    cofinite_green (Defined.algebraic _ ((Defined E K.field).sub_mem (hP i j) (hP i' j)))
  obtain ⟨p,hg,hp'⟩ := ((cofinite_good E).and hp).exists
  let v : K.Pl := ⟨p, Classical.choice inferInstance⟩
  have hsep : ∀ g ∈ c.colors hc, ∀ i i',
      contact E (.fin (v.twist g).lift) (P i j) (P i' j) = 0 := by
    intro g _ i i'
    rw [contact, hp' i i' (v.twist g).lift, Real.log_one, neg_zero]
  let W := max w (B.h * logp p)
  have hle : w ≤ W := le_max_left ..
  have hW := hw.trans hle
  have ha : B.h * logp v.1 ≤ W := le_max_right ..
  let U i := (H.vdown E l W B c (P i)).cut (Age.yPrefix j (t i))
  have hr i := H.vdown_rep_proof l hW hc (hP i) (Age.yPrefix j (t i))
  have eq i : (H.vdown E l w B c (P i)).cut (Age.yPrefix j (t i)) =
      (H.rad X W w p).map (U i) :=
    (H.vdown_rep_proof l hw hc (hP i) _).eq ((hr i).rad p hw hle)
  simp_rw [eq]
  refine indep_map _ _ ?_ (fun i ↦ (hr i).le_cell) ?_
  · have hl := (H.rad X W w p).len_map (H.cell X W B c)
    rw [H.rad_cell X p B hc hle, gap_eq, H.len_cell X hc hw, H.len_cell X hc hW] at hl
    exact len_eq_zero.mp (sub_eq_self.mp hl.symm)
  · exact iSupIndep.of_image (H.vdown_spec_indep_proof l hc ha hg P t j hP ht hs hi hsep 1)
      (H.spec_mono v 1) (lt_max_of_lt_left zero_lt_one) (H.len_spec v 1)

end OAI.NumberTheory.BSD.C02.Hub

namespace OAI.NumberTheory.BSD.C02.Hub

public theorem verticalAPI
    [AG.JetMatAPI] [AG.JetLocalAPI] [CellAPI] [RepAPI] [DownAPI] : VDownAPI where
  vdown_repr' := fun H ↦ fun l ↦ fun hw hc hP ↦ fun hF ↦ H.vdown_repr'_proof l hw hc hP hF
  vdown_top := fun H ↦ fun l ↦ fun hw hc hP ↦ H.vdown_top_proof l hw hc hP
  vdown_select := fun H ↦ fun l ↦ fun hw hc hP ↦ fun e ↦ H.vdown_select_proof l hw hc hP e
  vdown_cost := fun H ↦ fun l ↦ fun hw hc hP ↦ H.vdown_cost_proof l hw hc hP
  vdown_indep := fun H ↦ fun l ↦ fun hw hc ↦ fun P ↦ H.vdown_indep_proof l hw hc P
  vdown_spec_indep := fun H ↦ fun l ↦ fun hc ↦ fun ha hg ↦ fun P ↦
    H.vdown_spec_indep_proof l hc ha hg P
  vdown_cross := fun H ↦ fun l ↦ fun hc ↦ fun ha ha' hu i hb ↦ fun hP β ↦ fun hq hq' ↦ fun hd ↦
    H.vdown_cross_proof l hc ha ha' hu i hb hP β hq hq' hd
  vdown_contact := vdown_contact_proof

end OAI.NumberTheory.BSD.C02.Hub
