module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Unram
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dense

/-!
# A variant of total boundedness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common Metric Bornology Set

variable {q : Nat.Primes}

lemma dense_atRat (q : Nat.Primes) : DenseRange (atRat q) :=
  Hodge.Cp.denseRange_qbar _

/-- The finite extensions used to approximate relatively TB sets. -/
def approximant (q : Nat.Primes) (s : Set (AlgebraicClosure ℚ)) : IntermediateField (UK q) (Cp q) :=
  IntermediateField.adjoin _ (atRat q '' s)

/-- A weakening of total boundedness: bounded and approximable, to
each precision uniformly, by a finite extension of the complete
unramified field. -/
structure RelTB (S : Set (Cp q)) : Prop where
  isBounded : IsBounded S
  approx {ε : ℝ} : 0 < ε → ∃ s, s.Finite ∧ ∀ x ∈ S, ∃ a ∈ approximant q s, ‖x-a‖ < ε

namespace RelTB

variable {S T : Set (Cp q)}

lemma subset (h : RelTB S) (g : T ⊆ S) : RelTB T where
  isBounded := h.isBounded.subset g
  approx hε := let ⟨s,fs,H⟩ := h.approx hε; ⟨s,fs,fun x hx => H x (g hx)⟩

lemma of_totallyBounded (h : TotallyBounded S) : RelTB S := by
  refine ⟨h.isBounded, ?_⟩
  intro ε hε
  obtain ⟨t, ft, ht⟩ := Metric.totallyBounded_iff.mp h ε hε
  choose a ha using fun y => (dense_atRat q).exists_dist_lt y hε
  refine ⟨a '' t, ft.image _, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
  refine ⟨_, IntermediateField.subset_adjoin _ _ ⟨a y, ⟨y,hy,rfl⟩,rfl⟩, NA.trans_lt (y := y) ?_ ?_⟩
  · simpa only [mem_ball, dist_eq_norm] using hxy
  · simpa only [dist_eq_norm] using ha y

lemma finite (h : S.Finite) : RelTB S :=
  of_totallyBounded h.totallyBounded

lemma union (h : RelTB S) (g : RelTB T) : RelTB (S ∪ T) := by
  refine ⟨h.isBounded.union g.isBounded, ?_⟩
  intro ε hε
  obtain ⟨s,fs,hs⟩ := h.approx hε
  obtain ⟨t,ft,ht⟩ := g.approx hε
  have mono : Monotone (approximant q) := fun _ _ p =>
    IntermediateField.adjoin.mono _ _ _ (image_mono p)
  refine ⟨s ∪ t, fs.union ft, ?_⟩
  rintro x (hx|hx)
  · obtain ⟨a,ha,hxa⟩ := hs x hx
    exact ⟨a, mono subset_union_left ha, hxa⟩
  · obtain ⟨a,ha,hxa⟩ := ht x hx
    exact ⟨a, mono subset_union_right ha, hxa⟩

lemma insert (h : RelTB S) (a : Cp q) : RelTB (insert a S) :=
  (finite (finite_singleton a)).union h

lemma biUnion {ι : Type*} {s : Set ι} {f : ι → Set (Cp q)}
    (hs : s.Finite) (h : ∀ i ∈ s, RelTB (f i)) : RelTB (⋃ i ∈ s, f i) := by
  induction s,hs using Set.Finite.induction_on with
  | empty => simpa only [biUnion_empty] using finite (q := q) finite_empty
  | insert _ _ ih =>
    rw [biUnion_insert]
    exact (h _ (mem_insert _ _)).union (ih fun i hi => h i (mem_insert_of_mem _ hi))

lemma of_approx
    (h : ∀ ε > 0, ∃ T, RelTB T ∧ ∀ x ∈ S, ∃ y ∈ T, ‖x-y‖ < ε) : RelTB S := by
  constructor
  · obtain ⟨t,ht,H⟩ := h 1 one_pos
    obtain ⟨C,hC⟩ := ht.isBounded.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨max 1 C, fun x hx => ?_⟩
    obtain ⟨y,hy,hxy⟩ := H x hx
    exact NA.le (hxy.le.trans (le_max_left _ _)) ((hC y hy).trans (le_max_right _ _))
  · intro ε hε
    obtain ⟨t,ht,H⟩ := h ε hε
    obtain ⟨s,fs,hs⟩ := ht.approx hε
    refine ⟨s,fs,fun x hx => ?_⟩
    obtain ⟨y,hy,hxy⟩ := H x hx
    obtain ⟨a,ha,hya⟩ := hs y hy
    exact ⟨a,ha,NA.trans_lt hxy hya⟩

lemma closure (h : RelTB S) : RelTB (closure S) :=
  of_approx fun _ hε => ⟨S,h,fun _ hx => by simpa only [dist_eq_norm] using Metric.mem_closure_iff.mp hx _ hε⟩

lemma UK_ball (q : Nat.Primes) :
    RelTB (range (algebraMap (UO q) (Cp q))) := by
  constructor
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨x,rfl⟩
    rw [UO.toCp_norm]
    exact x.property
  · intro ε hε
    refine ⟨_, finite_empty, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact ⟨_, (approximant q _).algebraMap_mem (x : UK q), by
      change ‖algebraMap (UK q) _ x - _‖ < _
      simpa⟩

lemma gq (h : RelTB S) (σ : Gq q) : RelTB ((σ • ·) '' S) := by
  constructor
  · obtain ⟨C,hC⟩ := h.isBounded.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [norm_gq]
    exact hC x hx
  · intro ε hε
    obtain ⟨s,fs,hs⟩ := h.approx hε
    refine ⟨(loc q σ) '' s, fs.image _, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,ha,hxa⟩ := hs x hx
    refine ⟨σ • a, ?_, by rw [← smul_sub, norm_gq]; exact hxa⟩
    clear hxa
    unfold approximant at ha
    induction ha using IntermediateField.adjoin_induction with
    | mem _ hz =>
      obtain ⟨z,hz,rfl⟩ := hz
      exact IntermediateField.subset_adjoin _ _ ⟨_,⟨z,hz,rfl⟩,atRat_loc _ _ _⟩
    | algebraMap _ => rw [← UK.algebraMap_gq]; apply IntermediateField.algebraMap_mem
    | add _ _ _ _ h g => rw [smul_add]; exact add_mem h g
    | mul _ _ _ _ h g => rw [smul_mul']; exact mul_mem h g
    | inv _ _ h => rw [smul_inv'']; exact inv_mem h

private def pool (s : Set (AlgebraicClosure ℚ)) {ε : ℝ} (hε : 0 < ε) : AddSubgroup (Cp q) where
  carrier := {x | ∃ a ∈ approximant q s, ‖x-a‖ < ε}
  zero_mem' := ⟨0,zero_mem _, by simpa⟩
  neg_mem' := by
    rintro x ⟨a,ha,hx⟩
    exact ⟨-a, neg_mem ha, by rwa [neg_sub_neg, norm_sub_rev]⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    exact ⟨a+b, add_mem ha hb, by rw [add_sub_add_comm]; exact NA.add_lt hx hy⟩

private lemma pool_mul (s : Set (AlgebraicClosure ℚ)) {R ε : ℝ} (hε : 0 < ε) (hl : ε ≤ R)
    {x y : Cp q} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (xp : x ∈ pool s hε) (yp : y ∈ pool s hε) :
    ∃ a ∈ approximant q s, ‖x*y-a‖ < ε * R := by
  obtain ⟨a,ha,e⟩ := xp
  obtain ⟨b,hb,f⟩ := yp
  refine ⟨a*b,mul_mem ha hb, NA.trans_lt (y := a*y) ?_ ?_⟩
  · rw [← sub_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right e (hε.trans_le hl))
  · have ha' : ‖a‖ ≤ R := NA.le (by rw [norm_sub_rev]; exact e.le.trans hl) hx
    rw [← mul_sub, norm_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left ha' (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right f (hε.trans_le hl))

lemma exists_bound (h : RelTB S) : ∃ R > 0, ∀ x ∈ S, ‖x‖ ≤ R :=
  let ⟨C,hC⟩ := h.isBounded.exists_norm_le
  ⟨max 1 C, by positivity, fun x hx => le_max_of_le_right (hC x hx)⟩

lemma addClosure (h : RelTB S) : RelTB (AddSubgroup.closure S : Set (Cp q)) := by
  constructor
  · obtain ⟨R,hR,H⟩ := h.exists_bound
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx => ?_⟩
    change x ∈ AddSubgroup.closure S at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact H x hx
    | zero => simpa using hR.le
    | add _ _ _ _ h g => exact NA.add h g
    | neg _ _ h => simpa using h
  · intro ε hε
    obtain ⟨s,fs,hs⟩ := h.approx hε
    exact ⟨s,fs,fun _ hx => (AddSubgroup.closure_le (pool s hε)).mpr hs hx⟩

open scoped Pointwise

lemma mul (h : RelTB S) (g : RelTB T) : RelTB (S * T) := by
  obtain ⟨R,hR,H⟩ := (h.union g).exists_bound
  constructor
  · refine isBounded_iff_forall_norm_le.mpr ⟨R*R, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [norm_mul]
    exact mul_le_mul (H x (.inl hx)) (H y (.inr hy)) (norm_nonneg _) hR.le
  · intro ε hε
    have hδ : 0 < min R (ε/R) := by positivity
    obtain ⟨s,fs,hs⟩ := (h.union g).approx hδ
    refine ⟨s,fs,?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨a,ha,he⟩ := pool_mul s hδ (min_le_left _ _)
      (H x (.inl hx)) (H y (.inr hy)) (hs x (.inl hx)) (hs y (.inr hy))
    exact ⟨a,ha,he.trans_le ((le_div_iff₀ hR).mp (min_le_right _ _))⟩

lemma mul_left (h : RelTB S) (b : Cp q) : RelTB ((b * ·) '' S) :=
  ((finite (finite_singleton b)).mul h).subset (by
    rintro _ ⟨x,hx,rfl⟩
    exact mul_mem_mul rfl hx)

lemma ringClosure (h : RelTB S) (hb : ∀ x ∈ S, ‖x‖ ≤ 1) :
    RelTB (Subring.closure S : Set (Cp q)) := by
  have hbd : Subring.closure S ≤ (localSubring _).toSubring := Subring.closure_le.mpr hb
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨1,fun _ hx => hbd hx⟩, ?_⟩
  intro ε hε
  have hδ : 0 < min 1 ε := by positivity
  obtain ⟨s,fs,hs⟩ := h.approx hδ
  refine ⟨s,fs,fun x hx => ?_⟩
  suffices x ∈ pool s hδ by
    obtain ⟨a,ha,hxa⟩ := this
    exact ⟨a,ha,hxa.trans_le (min_le_right _ _)⟩
  change x ∈ Subring.closure S at hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => exact zero_mem _
  | one => exact ⟨1,one_mem _,by simpa⟩
  | neg _ _ h => exact neg_mem h
  | add _ _ _ _ h g => exact add_mem h g
  | mul _ _ hx hy x y =>
    obtain ⟨a,ha,he⟩ := pool_mul s hδ (min_le_left _ _) (hbd hx) (hbd hy) x y
    exact ⟨a,ha,by rwa [mul_one] at he⟩

end RelTB

/-- The maximum in a nontrivial vanishing sum occurs more than once. -/
lemma NA.tie {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G]
    {ι : Type*} {s : Finset ι} {u : ι → G} (h : ∑ i ∈ s, u i = 0)
    {k : ι} (hk : k ∈ s) (hpos : 0 < ‖u k‖) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ‖u i‖ = ‖u j‖ ∧ ∀ l ∈ s, ‖u l‖ ≤ ‖u i‖ := by
  classical
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image s (‖u ·‖) ⟨k,hk⟩
  have eq : ‖∑ j ∈ s.erase i, u j‖ = ‖u i‖ := by
    rw [eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ u hi).trans h), norm_neg]
  rcases (s.erase i).eq_empty_or_nonempty with e|ne
  · rw [e, Finset.sum_empty, norm_zero] at eq
    exact (hpos.trans_le (hmax k hk)).ne eq |>.elim
  obtain ⟨j,hj,hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty ne u
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  exact ⟨i,hi,j,hj,hne.symm, le_antisymm (eq ▸ hle) (hmax j hj), hmax⟩

/-- Finite levels above any positive threshold in a relative-TB set. -/
lemma RelTB.finite_levels {S : Set (Cp q)} (h : RelTB S) {δ : ℝ} (hδ : 0 < δ) :
    ((norm '' S) ∩ Ici δ).Finite := by
  let r : ℝ := (q.val : ℝ)⁻¹
  have hr1 : r < 1 := (norm_char q).symm.trans_lt (norm_char_lt q)
  have hr : 0 < r := inv_pos.mpr (by exact_mod_cast q.2.pos)
  suffices band : ∀ t : ℝ, 0 < t → ((norm '' S) ∩ Ioc (t*r) t).Finite by
    obtain ⟨R,hR,H⟩ := h.exists_bound
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hR) hr1
    have all (k : ℕ) : ((norm '' S) ∩ Ioc (R*r^k) R).Finite := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc]
        refine (ih.union (band (R*r^k) (by positivity))).subset ?_
        rintro x ⟨hx,h1,h2⟩
        exact (lt_or_ge (R*r^k) x).imp (fun h => ⟨hx,h,h2⟩) (fun h => ⟨hx,h1,h⟩)
    refine (all n).subset ?_
    rintro _ ⟨⟨x,hx,rfl⟩,hl⟩
    exact ⟨⟨x,hx,rfl⟩, ((lt_div_iff₀' hR).mp hn).trans_le hl, H x hx⟩
  intro t ht
  let I := (norm '' S) ∩ Ioc (t*r) t
  obtain ⟨s,fs,hs⟩ := h.approx (mul_pos ht hr)
  let K := approximant q s
  have : FiniteDimensional (UK q) K := by
    have := (fs.image (atRat q)).to_subtype
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨x,_,rfl⟩
    let f : AlgebraicClosure ℚ →ₐ[ℚ] Cp q := { atRat q with commutes' := by simp }
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
    exact ((Algebra.IsAlgebraic.isAlgebraic x).algHom f).tower_top _ |>.isIntegral
  have ex (i : I) : ∃ a : K, ‖a‖ = i.val := by
    obtain ⟨_,⟨x,hx,rfl⟩,hl,-⟩ := i
    obtain ⟨a,ha,hxa⟩ := hs x hx
    exact ⟨⟨a,ha⟩, NA.eq (x := a) (by rw [norm_sub_rev]; exact hxa.trans hl)⟩
  choose f hf using ex
  suffices LinearIndependent (UK q) f from this.finite
  apply linearIndependent_iff'.mpr
  intro s c h k hk
  by_contra hc
  have cp : 0 < ‖c k • f k‖ := by
    rw [norm_smul,hf]
    exact mul_pos (norm_pos_iff.mpr hc) (lt_trans (by positivity) k.2.2.1)
  obtain ⟨i,_,j,_,hne,e,hmax⟩ := NA.tie h hk cp
  have ip := cp.trans_le (hmax k hk)
  simp only [norm_smul, hf] at ip e
  have mono (i j : I) (lt : ‖c i‖ < ‖c j‖) : ‖c i‖ * i.val < ‖c j‖ * j.val := by
    have jp := (norm_nonneg (c i)).trans_lt lt
    have d := UK.discrete (c i / c j) (by rwa [norm_div, div_lt_one jp])
    rw [norm_div, div_le_iff₀' jp] at d
    calc
      _ ≤ ‖c i‖ * t := by gcongr; exact i.2.2.2
      _ ≤ (‖c j‖ * r) * t := by gcongr
      _ < _ := by rw [mul_right_comm, mul_assoc]; exact mul_lt_mul_of_pos_left j.2.2.1 jp
  have eq : ‖c j‖ = ‖c i‖ :=
    le_antisymm (le_of_not_gt (fun g => (mono _ _ g).ne e))
      (le_of_not_gt (fun g => (mono _ _ g).ne e.symm))
  rw [eq] at e
  exact hne (Subtype.ext (mul_left_cancel₀ (left_ne_zero_of_mul ip.ne') e))

lemma RelTB.max_exists {ι : Type*} [Nonempty ι] {f : ι → Cp q} (h : RelTB (range f)) :
    ∃ i, ∀ j, ‖f j‖ ≤ ‖f i‖ := by
  by_cases e : ∃ k, 0 < ‖f k‖
  · obtain ⟨k,hk⟩ := e
    obtain ⟨_,⟨⟨_,⟨i,rfl⟩,rfl⟩,hl⟩,hmax⟩ := Set.exists_max_image _ id (h.finite_levels hk)
      ⟨_, ⟨_,⟨k,rfl⟩,rfl⟩,le_refl ‖f k‖⟩
    refine ⟨i,fun j => ?_⟩
    rcases le_total ‖f j‖ ‖f k‖ with l|l
    · exact l.trans hl
    exact hmax _ ⟨⟨_,⟨j,rfl⟩,rfl⟩,l⟩
  · push Not at e
    exact ⟨Classical.ofNonempty, fun j => (e j).trans (norm_nonneg _)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
