module
public import OAI.NumberTheory.BSD.AG.Metric.SupAPI
public import OAI.NumberTheory.BSD.AG.Metric.Gauss
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
import OAI.NumberTheory.BSD.AG.Stage.SubComp
import OAI.NumberTheory.BSD.AG.Metric.Extras
import OAI.NumberTheory.BSD.AG.Marks.Dictionary

/-!
# Proofs: marker sup norm bridge and API

The metric theory on all stages gives the rules for ordinary marker
sections. Encoding a section computes the same sup on every supporting
scope and in every theta-like presentation of a width, since the
corresponding identifications preserve fees.
-/

namespace OAI.NumberTheory.BSD
open RankCircuits RankCircuits.EC AG AG.stage
set_option autoImplicit false

-- Kalg-action synthesis (as in Marks.Encode).
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

variable {E : Geo} {W V : Width} {I J : Scope}
variable {L : Line (stage E Kalg false J)}

local notation "lw" => line E Kalg.I false
local notation "inc" => algebraMap Kalg ℂ

private lemma divisible [Curve.PtAPI] {n : ℤ} (hn : n ≠ 0)
    (x : power E false J (.of ℂ)) :
    ∃ y : power E false J (.of ℂ), n • y = x := by
  let f (G : Geo) (x : Curve G (.of ℂ)) : Curve G (.of ℂ) :=
    Curve.ofPt G (DivisibleBy.div (Curve.toPt G x) n)
  have h (G : Geo) (x : Curve G (.of ℂ)) : n • f G x = x := by
    unfold f
    rw [← map_zsmul, DivisibleBy.div_cancel _ hn, Curve.ofPt_toPt]
  refine ⟨fun i => f (i.val.color.geo E) (x i), ?_⟩
  funext i
  exact h _ _

private lemma surj [Curve.PtAPI] [Curve.TurnAPI] (E : Geo) {A B : Width} {I J : Scope}
    (ha : AGSubst false false A) (hb : AGSubst false false B)
    (hi : A.Cols I)
    {n : ℕ} (hn : 0 < n) (he : A * B = n • projW J) :
    Function.Surjective (subAt E Kalg.I false I false J A (R := .of ℂ) inc) := by
  intro x
  obtain ⟨y,hy⟩ := divisible (n := n) (by exact_mod_cast hn.ne') x
  have e : (stage.sub E Kalg.I false I false J A).comp (stage.sub E Kalg.I false J false I B) =
      stage.mul E Kalg false J n := by
    rw [sub_comp_sub ha hb (.inl hi) (.inl Kalg.I_sq), he, sub_nsmul_projW]
  refine ⟨subAt E Kalg.I false J false I B (R := .of ℂ) inc y, Eq.trans ?_ hy⟩
  exact congrArg (fun f => (f (R := .of ℂ) (inc,y)).2) e

section Bridge

variable [GradeAPI] [EncodeAPI] [MetricAPI]

private lemma decode_le (hw : RawWidth false W) (hi : W.In I) (hj : W.In J)
    (w : World) (s : MarkVal) :
    sNorm (lw I W) inc w (decode (lw I W) s) ≤
      sNorm (lw J W) inc w (decode (lw J W) s) := by
  rw [← pull_line_resize E Kalg.I false I hj,
    (HasWidth.line E hw hj).decode_resize hi]
  exact sNorm_resize_le (thetalike_line ..) (decode_section _ _) I inc w

private lemma bridge (hw : RawWidth false W) (hj : W.In J)
    (hL : Thetalike L) (hr : Rel L (lw J W)) (w : World) (s : MarkVal) :
    supOrd E W w s = sNorm L inc w (decode L s) := by
  rw [← sNorm_ratio hL (thetalike_line ..) hr, ← decode_ratio hr, supOrd_impl]
  exact le_antisymm
    (decode_le hw W.exists_in.choose_spec hj w s)
    (decode_le hw hj W.exists_in.choose_spec w s)

public lemma supOrdBridge : SupOrdBridge where
  supOrd_encode hw hj _ hL hr _ hs w := by rw [bridge hw hj hL hr, decode_encode hs]
  supOrd_eq_decode hw hj _ hL hr := bridge hw hj hL hr

end Bridge

/-! ## Sup norm API -/

variable {s t : MarkVal}

private lemma ord_zero (E W w) : supOrd E W w 0 = 0 := by
  simp only [supOrd_impl, map_zero, sNorm_zero]

private lemma AG.HasWidth.ord [SupOrdBridge]
    (h : HasWidth L W) (hL : Thetalike L) (w : World) (s : MarkVal) :
    supOrd E W w s = sNorm L inc w (decode L s) :=
  supOrd_eq_decode h.raw h.scope hL h.rel w s

variable [SupOrdBridge] [GradeAPI] [EncodeAPI] [MetricAPI]

private lemma ord_one (E : Geo) (w : World) : supOrd E 0 w 1 = 1 := by
  rw [(HasWidth.zero (J := ∅)).ord .zero, decode_one, sNorm_one]

private lemma ord_eq_zero (hs : s ∈ sections E false W) (w : World) :
    supOrd E W w s = 0 ↔ s = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact ord_zero ..⟩
  by_contra hne
  apply hne
  obtain ⟨J,hj⟩ := W.exists_in
  have tag := HasWidth.line E (raw_of_mem_sections hs hne) hj
  have met := thetalike_line E Kalg.I false J W
  rw [tag.ord met] at h
  rw [← encode_decode (tag.mem_realized hs)]
  funext p
  rw [encode_apply, eval_zero_of_sNorm met (decode_section _ _) h _ inc,
    mul_zero, Pi.zero_apply]
  rw [MarkPoint.eval_base, RingHom.comp_id]

private lemma ord_eval (hs : s ∈ sections E false W) (w : World) :
    w.v (s 0 : ℂ) ≤ supOrd E W w s := by
  rcases eq_or_ne s 0 with rfl|hne
  · simp [ord_zero]
  obtain ⟨J,hj⟩ := W.exists_in
  have tag := HasWidth.line E (raw_of_mem_sections hs hne) hj
  have met := thetalike_line E Kalg.I false J W
  rw [tag.ord met, ← decode_apply_zero (tag.mem_realized hs)]
  apply le_trans _ (fee_le_sNorm met (decode_section _ _) inc w 0)
  have hx := met.eval_map (decode_section _ s) (kOrigin E false J) (R := .of ℂ) inc
  have ht : test (kOrigin E false J) = origin E Kalg false J :=
    test_ext _ _ (test_id _)
  rw [fee, metric_origin, mul_one]
  change w.v (inc _) ≤ _
  rw [← hx]
  exact le_of_eq (congrArg (fun f => w.v (decode (line E Kalg.I false J W) s
    (f (R := .of ℂ) inc))) ht)

private lemma ord_pow (hs : s ∈ sections E false W) (n : ℕ) (w : World) :
    supOrd E (n • W) w (s^n) = supOrd E W w s ^ n := by
  rcases eq_or_ne s 0 with rfl|hne
  · cases n
    · simp [ord_one]
    · simp [ord_zero]
  obtain ⟨J,hj⟩ := W.exists_in
  have tag := HasWidth.line E (raw_of_mem_sections hs hne) hj
  have met := thetalike_line E Kalg.I false J W
  rw [(tag.nsmul n).ord (met.nsmul n), decode_pow (tag.mem_realized hs),
    sNorm_pow met, tag.ord met]

omit [MetricAPI] in
private lemma ord_mul_aux
    (hs : s ∈ sections E false W) (ht : t ∈ sections E false V)
    (w : World) (P : ℝ → ℝ → Prop) (z : P 0 0)
    (h : ∀ (J : Scope), RawWidth false W → RawWidth false V → W.In J → V.In J →
      ∀ f g, (lw J W).Section f → (lw J V).Section g →
        P (sNorm (lw J W + lw J V) inc w (f*g))
          (sNorm (lw J W) inc w f * sNorm (lw J V) inc w g)) :
    P (supOrd E (W+V) w (s*t)) (supOrd E W w s * supOrd E V w t) := by
  rcases eq_or_ne s 0 with rfl|sne
  · simpa [ord_zero]
  rcases eq_or_ne t 0 with rfl|tne
  · simpa [ord_zero]
  obtain ⟨I,hI⟩ := W.exists_in
  obtain ⟨K,hK⟩ := V.exists_in
  let J := I ∪ K
  have tag := HasWidth.line E (raw_of_mem_sections hs sne)
    (J := J) (hI.mono Finset.subset_union_left)
  have tag' := HasWidth.line E (raw_of_mem_sections ht tne)
    (J := J) (hK.mono Finset.subset_union_right)
  have met := thetalike_line E Kalg.I false J W
  have met' := thetalike_line E Kalg.I false J V
  rw [(tag.add tag').ord (met.add met'), tag.ord met, tag'.ord met',
    decode_mul (tag.mem_realized hs) (tag'.mem_realized ht)]
  exact h J tag.raw tag'.raw tag.scope tag'.scope _ _ (decode_section _ _) (decode_section _ _)

private lemma ord_disjoint
    (hs : s ∈ sections E false W) (ht : t ∈ sections E false V)
    (hi : W.In I) (hj : V.In J) (hd : Disjoint I J) (w : World) :
    supOrd E (W+V) w (s*t) = supOrd E W w s * supOrd E V w t := by
  rcases eq_or_ne s 0 with rfl|sne
  · simp [ord_zero]
  rcases eq_or_ne t 0 with rfl|tne
  · simp [ord_zero]
  let K := I ∪ J
  have hI : I ⊆ K := Finset.subset_union_left
  have hJ : J ⊆ K := Finset.subset_union_right
  have tag := HasWidth.line E (raw_of_mem_sections hs sne) hi
  have tag' := HasWidth.line E (raw_of_mem_sections ht tne) hj
  have r := tag.resize (hi.mono hI)
  have r' := tag'.resize (hj.mono hJ)
  have met := thetalike_line E Kalg.I false I W
  have met' := thetalike_line E Kalg.I false J V
  rw [(r.add r').ord ((met.pull_resize K).add (met'.pull_resize K)),
    decode_mul (r.mem_realized hs) (r'.mem_realized ht),
    tag.decode_resize r.scope, tag'.decode_resize r'.scope,
    tag.ord met, tag'.ord met']
  exact sNorm_mul_disjoint met met' (decode_section _ _) (decode_section _ _) hI hJ hd inc w

omit [MetricAPI] in
private lemma ord_pull {A : Width} (hs : s ∈ sections E false W)
    (ha : AGSubst false false A) (hok : PullOK false false A W)
    (hi : A.Cols I) (hj : W.In J)
    (w : World) (P : ℝ → ℝ → Prop) (z : P 0 0)
    (h : ∀ f, (lw J W).Section f →
      P (sNorm ((lw J W).pull (stage.sub E Kalg.I false I false J A)) inc w
          ((stage.sub E Kalg.I false I false J A).val f))
        (sNorm (lw J W) inc w f)) :
    P (supOrd E (pullW A W) w (pullM A s)) (supOrd E W w s) := by
  rcases eq_or_ne s 0 with rfl|hne
  · simpa [ord_zero]
  have tag := HasWidth.line E (raw_of_mem_sections hs hne) hj
  have met := thetalike_line E Kalg.I false J W
  rw [(tag.pull ha hi hok).ord (met.pull_sub ..), tag.ord met,
    (EncodePull.sub E J ha hi).decode_pull (tag.mem_realized hs)]
  exact h _ (decode_section _ _)

variable [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.PtAPI] [Curve.ToSFAPI]
variable [Curve.TurnAPI]

public lemma supOrdAPI : SupOrdAPI where
  supOrd_nonneg E W w s := by rw [supOrd_impl]; exact sNorm_nonneg ..
  supOrd_zero := ord_zero
  supOrd_smul E W w a s := by
    simp only [supOrd_impl, map_smul, sNorm_smul]
    rfl
  supOrd_add_le E W w s t := by
    simp only [supOrd_impl, map_add]
    exact sNorm_add_le (thetalike_line ..) (decode_section _ _) (decode_section _ _) _ _
  supOrd_add_le_max E W w _ s t := by
    simp only [supOrd_impl, map_add]
    exact sNorm_add_le_max (thetalike_line ..) (decode_section _ _) (decode_section _ _) _ _
  supOrd_eq_zero := ord_eq_zero
  supOrd_one := ord_one
  supOrd_mul_le hs ht w :=
    ord_mul_aux hs ht w _ le_rfl fun _ _ _ _ _ _ _ hf hg =>
      sNorm_mul_le (thetalike_line ..) (thetalike_line ..) hf hg _ _
  supOrd_mul hs ht _ hp e :=
    ord_mul_aux hs ht (.fin e) _ rfl fun _ hw hv hi hj _ _ hf hg =>
      sNorm_mul_line_good Kalg.I_sq hw hv hi hj hf hg _ hp e
  supOrd_mul_disjoint := ord_disjoint
  supOrd_pow := ord_pow
  supOrd_pullM_le {E W s A} hs ha hok w := by
    obtain ⟨I,hi⟩ := A.exists_cols
    obtain ⟨J,hj⟩ := W.exists_in
    exact ord_pull hs ha hok hi hj w _ le_rfl fun _ hf =>
      sNorm_pull_sub_le (thetalike_line ..) hf ..
  supOrd_pullM {E W s A} hs ha hok _ hj _ hb _ hn he w := by
    obtain ⟨I,hi⟩ := A.exists_cols
    exact ord_pull hs ha hok hi hj w _ rfl fun _ _ =>
      sNorm_pull_sub (thetalike_line ..) (surj E ha hb hi hn he) w _
  supOrd_markZ E i w := by
    have hi := Finset.mem_singleton_self i
    rw [(HasWidth.coord E false hi).ord (.theta_coord i), decode_markZ E false hi]
    exact sNorm_Z_le (coord_comp_mul _) ..
  supOrd_markX E i w := by
    have hi := Finset.mem_singleton_self i
    rw [((HasWidth.coord E false hi).nsmul 2).ord ((Thetalike.theta_coord i).nsmul 2),
      decode_markX E false hi]
    exact sNorm_X_le (coord_comp_mul _) ..
  supOrd_markY E i w := by
    have hi := Finset.mem_singleton_self i
    rw [((HasWidth.coord E false hi).nsmul 3).ord ((Thetalike.theta_coord i).nsmul 3),
      decode_markY E false hi]
    exact sNorm_Y_le (coord_comp_mul _) ..
  v_apply_zero_le_supOrd := ord_eval
  supOrd_bound_d E W s := by
    simp only [supOrd_impl]
    exact MetricAPI.adelic (thetalike_line ..) (decode_section _ _)

end OAI.NumberTheory.BSD
