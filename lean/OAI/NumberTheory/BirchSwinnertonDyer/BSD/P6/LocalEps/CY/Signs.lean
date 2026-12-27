module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Wave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP.Criterion

/-!
# Splitting at fixed finite level
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}


open Filter Topology

section

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]

/-- Detect compactness via any realization with the same norm. -/
lemma compact_transfer [CompleteSpace Y] {f : X → Y} {g : X → Z}
    (h : ∀ x y, dist (f x) (f y) ≤ dist (g x) (g y)) (hg : IsCompactOperator g) :
    IsCompactOperator f := by
  obtain ⟨K,c,m⟩ := hg
  let r (z : Set.range g) := f z.property.choose
  have lip : LipschitzWith 1 r := LipschitzWith.of_dist_le_mul (fun z w =>
    (h ..).trans_eq (by rw [z.property.choose_spec,w.property.choose_spec,
      NNReal.coe_one,one_mul]; rfl))
  have iso : Isometry (Subtype.val : Set.range g → Z) := fun _ _ => rfl
  have tb := ((totallyBounded_preimage iso.isUniformInducing c.totallyBounded).image
    lip.uniformContinuous).closure
  refine ⟨_, tb.isCompact_of_isClosed isClosed_closure, mem_of_superset m (fun x hx =>
    subset_closure ⟨⟨_,Set.mem_range_self x⟩,hx,?_⟩)⟩
  exact dist_le_zero.mp ((h _ x).trans_eq (dist_eq_zero.mpr (Set.mem_range_self x).choose_spec))

lemma compact_prod {f : X → Y} {g : X → Z}
    (hf : IsCompactOperator f) (hg : IsCompactOperator g) :
    IsCompactOperator (fun x => (f x,g x)) := by
  obtain ⟨_,a,b⟩ := hf
  obtain ⟨_,c,d⟩ := hg
  exact ⟨_,a.prod c,inter_mem b d⟩

lemma compact_pi {ι : Type} [Finite ι] {f : X → ι → Y}
    (hf : ∀ i, IsCompactOperator (fun x => f x i)) : IsCompactOperator f := by
  unfold IsCompactOperator at hf
  choose K c m using hf
  exact ⟨_,isCompact_pi_infinite c, by
    exact mem_of_superset (iInter_mem.2 m) fun _ h => Set.mem_iInter.mp h⟩


lemma compact_frame [NormedSpace ℚ_[p] X] [NormedSpace ℚ_[p] Y]
    [IsUltrametricDist Y] [CompleteSpace Y] {ι : Type}
    {e : ι → X} (fr : Frame p 1 e) (f : X →L[ℚ_[p]] Y)
    (h : ∀ r, 0 < r → ∀ᶠ i in cofinite, ‖f (e i)‖ ≤ r * ‖e i‖) :
    IsCompactOperator f := by
  classical
  let g (s : Finset ι) := ∑ i ∈ s, (fr.coord i).smulRight (f (e i))
  refine isCompactOperator_of_tendsto (F:=g) (l:=atTop) ?_ (Eventually.of_forall ?_)
  · rw [Metric.tendsto_nhds]
    intro r hr
    have hz := eventually_cofinite.mp (h (r/2) (by positivity))
    filter_upwards [eventually_ge_atTop hz.toFinset] with s hs
    rw [dist_comm,dist_eq_norm]
    refine (fr.op_le _ (d:=r/2) (by positivity) (fun i => ?_)).trans_lt (by linarith)
    simp only [g,_root_.sub_apply,sum_apply,ContinuousLinearMap.smulRight_apply,fr.coord_e,
      ite_smul,one_smul,zero_smul,Finset.sum_ite_eq]
    split
    · rw [sub_self,norm_zero]; positivity
    · rename_i hi
      rw [sub_zero]
      by_contra he
      exact hi (hs (hz.mem_toFinset.mpr he))
  · intro s
    unfold g
    induction s using Finset.induction with
    | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
    | @insert i s h ih =>
      rw [Finset.sum_insert h]
      exact ((isCompactOperator_of_locallyCompactSpace_rng
        ((ContinuousLinearMap.id ℚ_[p] ℚ_[p]).smulRight (f (e i)))).comp_clm (fr.coord i)).add ih

end

open S IsUltrametricDist Band
open scoped Fast

namespace Wave

variable {s : Step p} {a : ℕ} (w : Wave s J a)

def cut : S p J →L[ℚ_[p]] s.L J (a+1) where
  toFun x := ⟨w.G 0 x,w.low x⟩
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  cont := (w.G 0).continuous.subtype_mk _

theorem cut_self (x : s.L J (a+1)) : w.cut x=x :=
  Subtype.ext ((w.G0 x.val).trans (by rw [w.eq_zero x.property,sub_zero]))

def black : s.L J (a+1) →L[ℚ_[p]] S p J :=
  (level_frame w.ready).extend (fun j => if j < 0 then mon p J (s.k (a+1)) j else 0)

def white : s.L J (a+1) →L[ℚ_[p]] S p J :=
  ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩,fun _ _ => rfl⟩,continuous_subtype_val⟩ - w.black

lemma black_lm (j) : w.black (lm p J _ j)=
    if j < 0 then mon p J (s.k (a+1)) j else 0 :=
  (level_frame w.ready).extend_e _ (d:=1) (fun i => by
    rw [one_mul]
    split
    · exact le_rfl
    · simp) _

lemma white_lm (j) : w.white (lm p J _ j)=
    if j < 0 then 0 else mon p J (s.k (a+1)) j := by
  change mon _ _ _ _ - w.black _=_
  rw [black_lm]
  split <;> simp

def ob : S p J →L[ℚ_[p]] S p J := w.black.comp w.cut

def ow : S p J →L[ℚ_[p]] S p J := w.white.comp w.cut

lemma ow_eq (x) : w.ow x = x-w.P x-w.ob x := rfl

lemma ob_pow (i : ℕ) : w.ob (X p J (s.k (a+1)) ^ i)=0 := by
  rw [← mon_nat w.ready]
  change w.black (w.cut (lm p J _ i))=0
  rw [cut_self,black_lm,_root_.ite_eq_right (by omega)]

lemma ob_av_pow (i : ℕ) : w.ob (av (X p J (s.k (a+1)) ^ i))=0 := by
  rw [av_apply,tr,map_smul,map_sum]
  refine (congrArg (_ • ·) (Finset.sum_eq_zero (fun t _ => ?_))).trans (smul_zero _)
  let x := X p J (s.k (a+1))
  refine closure_minimal ?_ (isClosed_eq (w.ob.continuous.comp
    (continuous_gal.comp (continuous_id.prodMk (continuous_const (y:=x^i))))) continuous_const)
    (chiNat_dense p (lift t))
  rintro g ⟨k,e⟩
  change w.ob (gal g (X _ _ _ ^ _))=0
  rw [map_pow, gal_X_eq g k e]
  have h (j : ℕ) : w.ob ((1+x)^j)=0 := by
    rw [add_pow,map_sum]
    refine Finset.sum_eq_zero fun _ _ => ?_
    rw [one_pow,one_mul,mul_comm,← nsmul_eq_mul,map_nsmul,ob_pow,smul_zero]
  have h' (j l : ℕ) : w.ob (((1+x)^k-1)^l * (1+x)^j)=0 := by
    induction l generalizing j with
    | zero => simpa using h j
    | succ _ ih =>
      rw [pow_succ ((1+x)^k-1),mul_assoc,sub_mul,one_mul,← pow_add,mul_sub,map_sub,ih,ih,sub_self]
  simpa using h' 0 i

lemma ob_av_white (x) : w.ob (av (w.white x))=0 := by
  have e : w.ob.comp (av.comp w.white)=0 := by
    refine (level_frame w.ready).ext (fun j => ?_)
    change w.ob (av (w.white _))=0
    rw [white_lm]
    split
    · simp
    · rw [← Int.toNat_of_nonneg (show 0 ≤ j by omega),mon_nat w.ready, ob_av_pow]
  exact DFunLike.congr_fun e x

lemma ob_idem {x} (hx : Fixed x) : w.ob (av (w.ob x))=w.ob x := by
  have e : w.ob (av (w.ow x))=0 := w.ob_av_white _
  have m : Fixed (x-w.P x) := fun g hg => by rw [map_sub,← w.P_gal,hx g hg]
  rw [ow_eq,map_sub,av_eq m,map_sub,sub_eq_zero] at e
  rw [← e]
  change w.black (w.cut (w.cut x).val)=w.black (w.cut x)
  rw [cut_self]

lemma decay {d e : ℝ} (hd : 0 < d) (lt : d < e) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i : ℤ in cofinite, (0 ≤ i → d^i ≤ r*e^i) ∧ (i ≤ 0 → e^i ≤ r*d^i) := by
  have he := hd.trans lt
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hd.le he.le) ((div_lt_one he).mpr lt)).eventually (ge_mem_nhds hr))
  have g (i : ℤ) (hi : n ≤ i) : (d/e)^i ≤ r := by
    rw [← Int.toNat_of_nonneg (show 0 ≤ i by omega),zpow_natCast]
    exact hn _ (by omega)
  rw [eventually_cofinite]
  refine (Set.finite_Icc (-(n:ℤ)) n).subset ?_
  intro i h
  by_contra hi
  simp only [Set.mem_Icc] at hi
  apply h
  constructor
  · intro e
    rw [← div_le_iff₀ (by positivity),← div_zpow]
    exact g i (by omega)
  · intro e
    rw [← div_le_iff₀ (by positivity),← div_zpow,← inv_div,inv_zpow,← zpow_neg]
    exact g (-i) (by omega)

include w in
lemma levelFrame : Frame p 1 (lm p J (s.k (a+1))) := level_frame w.ready

lemma compact_ob (h : J.lo < J.hi) :
    IsCompactOperator (fun x => res J.pt_lo (w.ob x)) := by
  let f := (ContinuousLinearMap.mk (res J.pt_lo).toLinearMap (continuous_res _)).comp w.black
  have : IsCompactOperator f := by
    refine (compact_frame (p:=p) (X:=↥(s.L J (a+1))) w.levelFrame f (fun r hr => ?_) :)
    filter_upwards [decay (Ready.rad_pos ..) (rad_anti p (s.k (a+1)) h) hr] with i hi
    change ‖res _ (w.black _)‖ ≤ _
    rw [black_lm]
    split
    · rw [res_mon w.ready,norm_mon_pt (w.ready.sub J.pt_lo)]
      refine (hi.2 (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hr.le)
      change _ ≤ ‖mon _ _ _ _‖
      rw [norm_mon w.ready]
      exact le_max_right ..
    · rw [map_zero,norm_zero]; positivity
  exact this.comp_clm w.cut

lemma compact_ow (h : J.lo < J.hi) :
    IsCompactOperator (fun x => res J.pt_hi (w.ow x)) := by
  let f := (ContinuousLinearMap.mk (res J.pt_hi).toLinearMap (continuous_res _)).comp w.white
  have : IsCompactOperator f := by
    refine (compact_frame (p:=p) (X:=↥(s.L J (a+1))) w.levelFrame f (fun r hr => ?_) :)
    filter_upwards [decay (Ready.rad_pos ..) (rad_anti p (s.k (a+1)) h) hr] with i hi
    change ‖res _ (w.white _)‖ ≤ _
    rw [white_lm]
    split
    · rw [map_zero,norm_zero]; positivity
    · rw [res_mon w.ready,norm_mon_pt (w.ready.sub J.pt_hi)]
      refine (hi.1 (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hr.le)
      change _ ≤ ‖mon _ _ _ _‖
      rw [norm_mon w.ready]
      exact le_max_left ..
  exact this.comp_clm w.cut

end Wave
end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
