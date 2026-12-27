module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Scaling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sec.Taylor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Position


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Homogeneous

open Grid Filter Real
open scoped NNReal Classical

variable {ι : Type} [Fintype ι] [LinearOrder ι] {P : ι → Pencil}
  {F : Level} {S : Spot F}

/-! ## Leading positions -/

structure First (S : Spot F) (x : ∀ i, (P i).Point) (s : Sec P)
    (α : ι → ℕ) (v : ℝ) : Prop where
  leads : Sec.Leads x α s
  abs : S.abs (Sec.tay x α s) = exp (-v)

namespace First

variable {x : ∀ i, (P i).Point} {s t : Sec P} {α β : ι → ℕ} {v w : ℝ}

lemma of_leads (h : Sec.Leads x α s) (S : Spot F) : ∃ v, First S x s α v :=
  ⟨_,h,S.abs_eq h.nonzero⟩

lemma mul (h : First S x s α v) (g : First S x t β w) : First S x (s*t) (α+β) (v+w) :=
  ⟨h.leads.mul g.leads, by rw [h.leads.coeff_mul g.leads,map_mul,h.abs,g.abs,
    neg_add,exp_add]⟩

lemma pow (h : First S x s α v) (n : ℕ) : First S x (s^n) (n • α) (n*v) := by
  induction n with
  | zero =>
    simp only [pow_zero,zero_smul,Nat.cast_zero,zero_mul]
    refine ⟨⟨by simp [Sec.tay_one],fun _ ↦ Pi.toLex_monotone (fun _ ↦ Nat.zero_le _)⟩,?_⟩
    simp [Sec.tay_one]
  | succ n ih =>
    rw [pow_succ,succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

lemma smul (h : First S x s α v) {a : Qbar} (ha : S.abs a = exp (-w)) :
    First S x (a • s) α (v+w) :=
  ⟨h.leads.smul (fun eq ↦ by simp [eq,ne_of_lt (exp_pos _)] at ha),
    by rw [map_smul,smul_eq_mul,map_mul,ha,h.abs,mul_comm,neg_add,exp_add]⟩

theorem combinations {I : Type} [Fintype I] {y : I → Sec P}
    {A : I → ι → ℕ} {d : I → ℝ} (h : ∀ i, First S x (y i) (A i) (d i))
    (inj : ∀ i j, A i = A j → d i = d j → i = j)
    {K : Type} {c : K → Qbar} (sep : ∀ a b, a ≠ b → S.abs (c a - c b) = 1) :
    Function.Injective (fun digits : I → K ↦ ∑ i, c (digits i) • y i) := by
  classical
  intro f g eq
  funext k
  by_contra ne
  let key i := toLex (toLex (A i),d i)
  obtain ⟨i,hi,min⟩ := Finset.exists_min_image (Finset.univ.filter (fun i ↦ f i ≠ g i))
    key ⟨k,by simp [ne]⟩
  let diff j := (c (f j)-c (g j))*Sec.tay x (A i) (y j)
  have zero : ∑ j, diff j = 0 := by
    simpa [diff,sub_mul,Finset.sum_sub_distrib,sub_eq_zero] using congrArg (Sec.tay x (A i)) eq
  let T := Finset.univ.erase i
  have small : S.abs (∑ j ∈ T, diff j) < exp (-d i) := by
    refine Finset.sum_induction _ _ (fun a b h g ↦
      (S.ultra a b).trans_lt (max_lt h g)) (by simp [exp_pos]) (fun j hj ↦ ?_)
    unfold diff
    by_cases e : f j = g j
    · simpa [e] using exp_pos (-d i)
    rw [map_mul,sep _ _ e, one_mul]
    by_cases nz : Sec.tay x (A i) (y j) = 0
    · rw [nz,map_zero]; exact exp_pos _
    rcases Prod.Lex.toLex_le_toLex.mp (min j (by simp [e])) with lt | ⟨eq,le⟩
    · exact (lt.not_ge ((h j).leads.least nz)).elim
    have same : A i = A j := toLex.injective eq
    rw [same,(h j).abs,exp_lt_exp,neg_lt_neg_iff]
    exact lt_of_le_of_ne le (fun eq ↦ (Finset.mem_erase.mp hj).1 (inj _ _ same eq).symm)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),add_comm,add_eq_zero_iff_eq_neg] at zero
  rw [zero,AbsoluteValue.map_neg] at small
  unfold diff at small
  rw [map_mul,sep _ _ (Finset.mem_filter.mp hi).2,(h i).abs,one_mul] at small
  exact small.false

end First

/-! ## Integer packing -/

structure Cheap (F : Level) (b : ℝ) (a : Qbar) : Prop where
  high : a ∈ F.toIntermediateField
  fits : (b • Pole.H).Fits a

lemma Cheap.exists {κ : Type} [Finite κ] {a : κ → Qbar} (ha : ∀ i, IntAt F (a i)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ i, Cheap F b (a i) := by
  obtain ⟨b,h⟩ := ((Set.finite_iUnion fun i ↦ (Pole.growth (a i)).finite_range).insert 0).bddAbove
  refine ⟨b,h (Set.mem_insert ..),fun i ↦ ⟨(ha i).1,fun v ↦ ?_⟩⟩
  by_cases hv : v.IsArch
  · refine (Pole.Fits.self _ v).trans (exp_le_exp.mpr ?_)
    simp [Pole.H_inl,hv]
    exact h (.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_range_self _⟩))
  · simpa [Pole.H_inl,hv] using AbsPlace.abs_le_one hv (ha i).2

lemma Cheap.pow {b a} (h : Cheap F b a) (n : ℕ) : Cheap F (n*b) (a^n) :=
  ⟨pow_mem h.high _,by rw [mul_smul,Nat.cast_smul_eq_nsmul]; exact h.fits.pow n⟩

omit [LinearOrder ι] in
lemma Bill.cheap {e d b z} {s : Sec P} (h : Bill (mark F) e d b z s)
    {a c} (ha : Cheap F c a) : Bill (mark F) e d (c+b) z (a • s) := by
  have b₀ : Bill (mark F) e 0 c 0 (algebraMap Qbar (Sec P) a) :=
    (Fine.scalar ha.high ha.fits).free_zero
  rw [Algebra.smul_def]
  simpa using b₀.mul h

lemma uniform (D : Digits S) :
    ∃ b : ℝ, 0 ≤ b ∧ ∃ a, Cheap F b a ∧ S.abs a = exp (-S.step) := by
  obtain ⟨a,ha,e⟩ := D.uniformizer
  obtain ⟨u,-,hu,h⟩ := D.clear_family (fun _ : Unit ↦ show S.OK a from
    ⟨ha, by rw [e,exp_le_one_iff]; exact neg_nonpos.mpr D.pos.le⟩)
  obtain ⟨b,bp,cheap⟩ := Cheap.exists h
  exact ⟨b,bp,_,cheap (), by rw [map_mul,hu,e,one_mul]⟩

lemma colors (D : Digits S) :
    ∃ b : ℝ, 0 ≤ b ∧ ∃ c : D.k → Qbar, (∀ i, Cheap F b (c i)) ∧
      (∀ i j, i ≠ j → S.abs (c i-c j) = 1) := by
  choose c hc red using D.onto
  obtain ⟨u,-,hu,h⟩ := D.clear_family hc
  obtain ⟨b,bp,cheap⟩ := Cheap.exists h
  refine ⟨b,bp,_,cheap,fun i j ne ↦ ?_⟩
  rw [← mul_sub,map_mul,hu,one_mul,← D.unit_iff ((hc i).sub (hc j)),
    D.sub (hc i) (hc j),red,red]
  exact sub_ne_zero.mpr ne

omit [Fintype ι] [LinearOrder ι] in
/-- Decodability of the leading position: j-adic residue recovers the
monomial, then division recovers the seed, then the uniformizer digit. -/
lemma decode {j : ℕ} (hj : 0 < j) {e : ι → ℕ} (cop : ∀ i, j.Coprime (e i))
    {T : Finset (Position ι)} {step : ℝ} (hs : 0 < step)
    (apart : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Position.Apart step p q)
    (v : (ι → Fin j) → ℝ)
    (a b : T × (ι → Fin j) × Fin j)
    (ix : j • a.1.val.index + (fun i ↦ e i * (a.2.1 i).val) =
          j • b.1.val.index + (fun i ↦ e i * (b.2.1 i).val))
    (dep : j*a.1.val.depth + v a.2.1 + a.2.2.val*step =
           j*b.1.val.depth + v b.2.1 + b.2.2.val*step) : a = b := by
  have mon : a.2.1 = b.2.1 := by
    funext i
    have eq : e i * (a.2.1 i).val ≡ e i * (b.2.1 i).val [MOD j] := by
      simpa [Nat.ModEq,Nat.add_mod] using congrArg (· % j) (congrFun ix i)
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime (cop i) eq).eq_of_lt_of_lt
      (Fin.isLt _) (Fin.isLt _))
  rw [mon] at ix dep
  have ind : a.1.val.index = b.1.val.index := by
    funext i
    exact Nat.eq_of_mul_eq_mul_left hj (congrFun (add_right_cancel ix) i)
  have lab : a.1 = b.1 := by
    apply Subtype.ext
    by_contra ne
    have bd (r : Fin j) : 0 ≤ r.val*step ∧ r.val*step < j*step :=
      ⟨by positivity,mul_lt_mul_of_pos_right (by exact_mod_cast r.isLt) hs⟩
    rcases apart _ a.1.prop _ b.1.prop ne with h | h | h
    · exact h.1 ind
    all_goals
      have jp : (0:ℝ) ≤ j := by positivity
      linarith only [dep,bd a.2.2,bd b.2.2,mul_le_mul_of_nonneg_left h jp]
  rw [lab] at dep
  exact Prod.ext lab (Prod.ext mon (Fin.ext (Nat.cast_injective
    (mul_right_cancel₀ hs.ne' (add_left_cancel dep)))))

lemma fee {T j : ℕ} (hj : 0 < j) (hT : T ≤ j) (p : ℕ) :
    log ((T*j^p : ℕ) : ℝ) ≤ j * (p+1 : ℝ) := by
  rcases T.eq_zero_or_pos with rfl|pos
  · simp; positivity
  calc
    _ ≤ log ((j^(p+1) : ℕ) : ℝ) := by rw [pow_succ']; gcongr
    _ ≤ _ := by
      rw [Nat.cast_pow,log_pow,Nat.cast_succ,mul_comm]
      exact mul_le_mul_of_nonneg_right ((log_le_sub_one_of_pos
        (by positivity)).trans (sub_le_self _ zero_le_one)) (by positivity)

lemma filler (S : Spot F) {x : ∀ i, (P i).Point} {e : ι → ℕ}
    (hX : ∀ i, ((P i).tX (x i)).order = e i)
    (hY : ∀ i, (P i).tY (x i) = 1)
    {j : ℕ} (m : ι → Fin j) {d : ι → ℕ} (hd : ∀ i, j ≤ d i) :
    ∃ s : Sec P, ∃ v, Fine F d 0 0 s ∧ First S x s (fun i ↦ e i * (m i).val) v := by
  let a i := (m i).val
  have l : Sec.Leads x (fun i ↦ e i * (m i).val) (Sec.XY P a (d-a)) := by
    refine Sec.leads_mon _ (fun i ↦ ?_)
    change (Sec.XY P a (d-a)).order i (x i) = _
    simp [Sec.order_XY,hX,hY,a,nsmul_eq_mul,mul_comm]
  obtain ⟨v,h⟩ := First.of_leads l S
  refine ⟨_,v,?_,h⟩
  have eq : a + (d-a) = d := funext fun i ↦ Nat.add_sub_of_le ((m i).isLt.le.trans (hd i))
  simpa [eq] using Fine.XY (P:=P) (F:=F) a (d-a)

lemma packing (D : Digits S) {x : ∀ i, (P i).Point} {e : ι → ℕ}
    (hp : ∀ i, 0 < e i)
    (hX : ∀ i, ((P i).tX (x i)).order = e i)
    (hY : ∀ i, (P i).tY (x i) = 1)
    (hx : ∀ i, (P i).GoodPoint (x i) F)
    (hP : ∀ i, (P i).AtLevel F) : Boost P F := by
  obtain ⟨u,hu,pii,cheap,hpii⟩ := uniform D
  obtain ⟨g,hg,c,hc,sep⟩ := colors D
  refine ⟨∏ i, e i,Finset.prod_pos (fun i _ ↦ hp i),
    g + u + log 2 + (power ι + 1), ?_⟩
  intro test d b z Y pos bill
  obtain ⟨T,realize,apart,card⟩ := Position.harvest D Function.injective_id
    (fun (a : Y) i ↦ Sec.tay x i a)
    (fun a i ↦ ((bill _ a.prop).fine.high hP).tay x hx i)
    (fun i j p ↦ First S x (i.val-j.val) p.index p.depth) (by
      intro i j ne
      obtain ⟨α,h⟩ := ((bill _ i.prop).fine.clean.sub (bill _ j.prop).fine.clean).leads x
        (sub_ne_zero.mpr (fun e ↦ ne (Subtype.ext e)))
      refine ⟨α,?_⟩
      rw [← map_sub]
      exact ⟨h.nonzero,h,S.abs_eq h.nonzero⟩)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at card
  have seed (p : T) :
      ∃ s : Sec P, Bill (mark F) test d (b+log 2) z s ∧ First S x s p.val.index p.val.depth := by
    obtain ⟨i,j,h⟩ := realize _ p.prop
    refine ⟨_,?_,h⟩
    rw [← Ops.lse_self,sub_eq_add_neg]
    exact (bill _ i.prop).add (bill _ j.prop).neg
  choose s bs fs using seed
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop T.card] with j hj hT cop d' r pad
  choose f v bf ff using fun m ↦ filler S hX hY m pad
  let I := T × (ι → Fin j) × Fin j
  let y (i : I) := (pii^i.2.2.val) • (s i.1 ^ j * f i.2.1)
  let comb (w : I → D.k) := ∑ i : I, c (w i) • y i
  have inj : Function.Injective comb := First.combinations (y := y)
    (fun i ↦ (((fs i.1).pow j).mul (ff i.2.1)).smul (w:=i.2.2.val*S.step) (by
      rw [map_pow,hpii,← exp_nat_mul]
      congr 1; ring))
    (decode hj (fun i ↦ cop.of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
      D.pos apart v) sep
  let := Fintype.ofFinite D.k
  have ci : Fintype.card I = T.card * j ^ power ι := by
    simp [I,power,Nat.card_eq_fintype_card,pow_succ]
  refine ⟨Finset.univ.image comb,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fun,
      ← Nat.card_eq_fintype_card (α:=D.k),D.card,ci,pow_mul,Nat.cast_pow,log_pow,Nat.cast_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply log_le_log _ (Nat.cast_le.mpr card)
    exact (log_pos_iff (by positivity) |>.mp pos).trans' zero_lt_one
  · intro _ h
    obtain ⟨w,-,rfl⟩ := Finset.mem_image.mp h
    have row (i : I) :
        Bill (mark F) test (j • d + (d',r,0)) (g+(j*u+(j*(b+log 2)+0)))
          (j*z+r*low test) (c (w i) • y i) := by
      refine Bill.cheap ?_ (hc _)
      refine (Bill.cheap (((bs i.1).pow j).mul ((bf i.2.1).free r test))
        (cheap.pow _)).mono ?_ le_rfl
      gcongr
      exact i.2.2.isLt.le
    refine (Bill.sum Finset.univ _ (fun i _ ↦ row i)).mono ?_ le_rfl
    rw [Finset.card_univ,ci]
    have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    linarith only [fee hj hT (power ι),mul_le_mul_of_nonneg_right j1 hg]

lemma root (Q : Pencil) :
    ∃ (x : Q.Point) (e : ℕ), 0 < e ∧ (Q.tX x).order = e ∧ Q.tY x = 1 := by
  obtain ⟨x,h⟩ : ∃ x, Q.divX x ≠ 0 := by
    by_contra! no
    have eq : Q.divX = 0 := Finsupp.ext no
    exact Q.deg_pos.ne' (by rw [← Q.sum_divX,eq]; simp)
  refine ⟨x,_,Nat.pos_of_ne_zero h,Q.order_tX x,?_⟩
  rcases Q.good.frame x with y|⟨f,-⟩
  · exact y
  · have := (Q.order_tX x).symm; simp [f,h] at this

end BSD.P2.Homogeneous

namespace BSD.P2.Homogeneous

open Filter

public theorem boost {ι : Type} [Finite ι] {P : ι → Pencil} [∀ i, (P i).IsArith] :
    ∀ᶠ F in atTop, Boost P F := by
  let := Fintype.ofFinite ι
  let := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  choose x e hp hX hY using fun i ↦ root (P i)
  filter_upwards [eventually_all.mpr (fun i ↦ (P i).eventually_goodPoint (x i)),
    eventually_all.mpr (fun i ↦ (P i).eventually_atLevel)] with F hx hP
  obtain ⟨S⟩ := (Grid.Spot.large F).nonempty_of_neBot
  exact packing S.digits hp hX hY hx hP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous
