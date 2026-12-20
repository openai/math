module
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Jet
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLocal
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.PeakAPI
import OAI.NumberTheory.BSD.RADCOM.C14.Sector.Jet
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Height

set_option maxHeartbeats 80000

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.JetProof

open OAI.NumberTheory.RankCircuits.EC Filter Sheet Mold Budget Real

variable {E : Curve} {F : NF} {s : Sector F none}
  {w R c : ℝ} {ι : Type} {σ : Emb KB none}

/-- Matrix blocks on an archimedean sector. -/
private structure Frame (E : Curve) (R w : ℝ) (s : Sector F none)
    (σ : Emb KB none) [Fintype ι] (x : ι → Pt)
    (H : ι → (Mold.unary w).Mat (.unary w)) : Prop where
  loc (i) : (H i).Local s.zone 0
  idem (i) : (H i).comp (H i) = H i
  orth {i j} : i ≠ j → (H i).comp (H j) = 0
  sum : ∑ i, H i = (Mold.unary w).id
  low {b : ℝ} {P : E.Point KB} (hp : P ∈ E.rational F)
    (hb : 0 < b) (hb' : b ≤ w) (i)
    (hdist : 2 * (R / √w) ≤ dist (E.arch σ P) (x i)) :
    ∀ v ∈ s.zone, Low v (E.jetCost w P b - 2)
      (entries ((E.jetMat F ∅ w P b).comp (H i)))

local notation "M" => Mold.unary w
local notation "Square" => Mold.Mat (Mold.unary w) (Mold.unary w)

section Mask
variable [DecidableEq ι] (f : ∀ D, (Mold.unary w).ix D → ι)

private def mask (i : ι) : Square := fun D => Matrix.diagonal fun k => if f D k = i then 1 else 0

private lemma mask_local (i : ι) :
    Based F (entries (mask f i)) ∧ (mask f i).Local s.zone 0 := by
  apply local_of_one
  filter_upwards with D j k
  rw [mask, Matrix.diagonal_apply]
  split_ifs <;> simp

private lemma mask_prod (i j : ι) (D : ℕ) :
    mask f i D * mask f j D = if i = j then mask f i D else 0 := by
  simp only [mask, Matrix.diagonal_mul_diagonal]
  split
  · next h => congr 1; ext; subst j; split <;> simp
  · ext; simp only [Matrix.diagonal_apply, Matrix.zero_apply]; split_ifs <;> simp_all

private lemma mask_sum [Fintype ι] (D : ℕ) : ∑ i, mask f i D = 1 := by
  ext j k
  simp only [Matrix.sum_apply, mask, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : j = k <;> simp [h]
end Mask

private def peaked (E : Curve) (σ : Emb KB none) (c : ℝ) (A : Square)
    (a : ∀ D, (M).ix D → Pt) : Prop :=
  ∀ D j (Q : E.Point KB),
    (usize w D • E.theta KB).size σ.av
      (E.bandSec KB (usize w D) (fun k => A D k j)) Q.toProj ≤
      10 * exp (-c * usize w D * dist (E.arch σ Q) (a D j) ^ 2)

/-- Local budget after column masking. Beyond the cutoff, Gaussian improvement
subtracts at least `c * usize w D * r²` from the log bound. -/
private lemma low_mask [JetRowThm] [DecidableEq ι]
    {A : Square} {a : ∀ D, (M).ix D → Pt}
    (hc : 0 < c) (hc' : c ≤ 1) (ha : peaked E σ c A a)
    {P : E.Point KB} (hp : P ∈ E.rational F) {b : ℝ} (hb : 0 < b) (hb' : b ≤ w)
    (f : ∀ D, (M).ix D → ι) (i : ι) {r : ℝ} (hr : 0 < r) (he : c * w * r^2 = 2)
    (hd : ∀ D j, f D j = i → r ≤ dist (E.arch σ P) (a D j)) :
    Low σ.av (E.jetCost w P b - 2)
      (entries (((E.jetMat F ∅ w P b).comp A).comp (mask f i))) := by
  have hw := hb.le.trans hb'
  have ht := (tendsto_const_nhds (x := E.jetCost w P b)).sub
    (((size_limit hw).const_mul c).mul_const (r^2))
  rw [he] at ht
  refine low_of_limit (g := fun D => dsq D * E.jetCost w P b - c * usize w D * r^2) ?_ ?_
  · refine ht.congr' ?_
    filter_upwards [eventually_dsq_pos] with D hD
    field_simp
  filter_upwards [eventually_cost F ∅ P hb hb' (log 10)] with D hD
  rw [forall_mem_entries]
  intro k j
  rw [Mat.comp_apply, mask, Matrix.mul_diagonal]
  split
  swap
  · rw [mul_zero, map_zero]; exact exp_nonneg _
  rw [mul_one, Mat.comp_apply]
  change σ.av.abs ((cutRows _ _).mulVec (fun l => A D l j) k) ≤ _
  change Fin (usize b D) at k
  rw [cutRows_mulVec, dite_eq_left (k.isLt.trans_le (size_le hb' D))]
  refine ((E.jetRows_arch ∅ _ hp).peak hc.le hc' (ha D j) _).trans ?_
  rw [← exp_log (by norm_num : (0:ℝ) < 10), ← exp_add]
  apply exp_le_exp.mpr
  have hy := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr.le (hd D j ‹_›) 2) (by positivity : 0 ≤ c * (usize w D : ℝ))
  linarith only [hy, hD _ k.isLt]

private lemma peak_local (A : Square) (hσ : σ.av = s.lift)
    (hF : ∀ D i j, A D i j ∈ F) {C : ℝ}
    (h : ∀ D i j, σ.av.abs (A D i j) ≤ exp (C * √(usize w D))) :
    Based F (entries A) ∧ A.Local s.zone 0 := by
  have hb : Based F (entries A) :=
    based_nf.mpr (Eventually.of_forall fun D => entries_subset.mpr (hF D))
  refine ⟨hb, local_of_low hb ?_⟩
  rw [← hσ]
  have ht := (size_root_limit w).const_mul C
  rw [mul_zero] at ht
  refine low_of_limit (ht.congr (fun _ => (mul_div_assoc ..).symm)) ?_
  exact Eventually.of_forall fun D => forall_mem_entries.mpr (h D)

private lemma frames [PeakAPI] [JetRowThm] (E : Curve) :
    ∃ R : ℝ, 0 < R ∧ ∀ (w : ℝ), 0 < w →
      ∀ (F : NF) (s : Sector F none) (σ : Emb KB none),
        kbRootI.val ∈ F → σ.av = s.lift →
        ∀ {ι : Type} [Fintype ι] (x : ι → Pt),
          (∀ u, ∃ i, dist u (x i) ≤ R / √w) →
          ∃ H, Frame E R w s σ x H := by
  classical
  obtain ⟨c,C,hc,hc',_,h⟩ := PeakAPI.exists_peak E
  refine ⟨√(2/c), by positivity, ?_⟩
  intro w hw F s σ hi hσ ι _ x hx
  let r := √(2/c) / √w
  have hr : 0 < r := by unfold r; positivity
  have he : c * w * r^2 = 2 := by
    unfold r
    rw [div_pow, sq_sqrt (by positivity), sq_sqrt hw.le]
    field_simp
  choose A B a hab hba hFA hFB hA hB hp using fun D =>
    h (usize w D) (by simp [usize]) σ F hi
  let Y := Mold.unary w
  change Y.Mat Y at A B
  have hpeak : peaked E σ c A a := hp
  obtain ⟨hA₀, hA₁⟩ := peak_local A hσ hFA hA
  obtain ⟨-, hB₁⟩ := peak_local B hσ hFB hB
  choose f hf using fun D j => hx (a D j)
  change ∀ D, Y.ix D → ι at f
  let H i := (A.comp (mask f i)).comp B
  have mul (i j) : (H i).comp (H j) = if i = j then H i else 0 := by
    funext D
    simp only [H, Mat.comp_apply]
    rw [Matrix.mul_assoc, Matrix.mul_assoc (A D) (mask f j D),
      ← Matrix.mul_assoc (B D), hba, Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (mask f i D), mask_prod]
    split
    · rw [Mat.comp_apply, Mat.comp_apply, Matrix.mul_assoc]
    · rw [Matrix.zero_mul, Matrix.mul_zero]; rfl
  refine ⟨H, ?_, fun i => by simpa using mul i i, fun hj => by rw [mul, ite_eq_right hj], ?_, ?_⟩
  · exact fun _ => (hA₁.comp0 (mask_local _ _).2).comp0 hB₁
  · funext D
    simp only [H, Finset.sum_apply, Mat.comp_apply]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, mask_sum, Matrix.mul_one, hab, id_unary]
  · intro b P hP hb hb' i hd v hv
    have hmask := low_mask hc hc' hpeak hP hb hb' f i hr he (by
      rintro D j rfl
      change 2*r ≤ _ at hd
      have hf' : dist (a D j) (x (f D j)) ≤ r := hf D j
      linarith only [dist_triangle (E.arch σ P) (a D j) (x (f D j)), hd, hf'])
    rw [hσ] at hmask
    unfold H
    rw [← Mat.comp_assoc, ← Mat.comp_assoc]
    exact (ent_comp
      (low_zone ((based_mat.mmul hA₀).mmul (mask_local (s := s) f i).1) hmask v hv)
      (hB₁.low v hv) hB₁.tgt).mono (add_zero _).le

/-! ### Transfer the resolution to the unary register -/

variable (W : Coh) [W.Coords] [Fintype ι]

open Coh Arr
attribute [local wt] Ob.src_sumAll Ob.tgt_sumAll

private lemma project_sum (F : NF) {r : RP} {X : W.C.Ob} (h : (W.place r).Local X) :
    X.sumAll X (fun s : Sector F r => W.project s.zone X) = X.id := by
  refine W.arr_ext_sector (B := X) F h (by wt) (by wt) (fun s => ?_)
  rwₒ [Ob.sumAll_comp _ (W.project_on ..), id_comp]
  exact (Ob.sumAll_eq_single s (by wt) (fun u hu =>
    W.project_annihilate h (AV.zone_disjoint hu))).trans (W.project_idem h _)

private lemma project_sum₂ {X : W.C.Ob} (h : (W.place none).Local X)
    {f : Sector F none × ι → W.C.Arr} (hf : ∀ i, f i :ₒ X ⟶ X)
    (he : ∀ s, X.sumAll X (fun i => f (s,i)) = W.project s.zone X) :
    X.sumAll X f = X.id := by
  rw [← project_sum W F h]
  refine Arr.ext (by wt) (by wt) fun u => ?_
  rw [Ob.sumAll_apply hf, Fintype.sum_prod_type, Ob.sumAll_apply (fun _ => W.project_on ..)]
  exact Finset.sum_congr rfl fun s _ => by rw [← he s, Ob.sumAll_apply (fun _ => hf _)]

variable {σs : Sector F none → Emb KB none} {x : ι → Pt}
  (t : ℝ) {b : ℝ} {P : E.Point KB}
local notation "v" => W.place none
local notation "A" => W.unary t w
local notation "X" => Place.red (W.place none) 2 (W.unary t w)
local notation "Y" => Place.red (W.place none) 2 (plane W w)
local notation "u" => Place.redArr (W.place none) 2 (untag W t w)

variable (E R w σs x) in
private structure Prism (f : Sector F none × ι → W.C.Arr) : Prop where
  on (j) : f j :ₒ X ⟶ X
  idem (j) : f j ⊚ f j = f j
  orth {j k} : j ≠ k → f j ⊚ f k = (X).zero X
  sum : (X).sumAll X f = (X).id
  support (j) : f j ⊚ W.project j.1.zone X = f j
  evaluation {P : E.Point KB} (hp : P ∈ E.rational F)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ w) :
    ∃ (T : W.C.Ob) (g : W.C.Arr), W.Semi T (E.jetCost w P b) ∧ (g :ₒ A ⟶ T) ∧
      (W.η.arr g).ker = W.jet E t w P b ∧
      ∀ j, 2 * (R / √w) ≤ dist (E.arch (σs j.1) P) (x j.2) →
        (v).redArr 2 g ⊚ f j = (X).zero ((v).red 2 T)

variable {H : Sector F none → ι → (Mold.unary w).Mat (.unary w)}
  (h : ∀ s, Frame E R w s (σs s) x (H s))

open Mold.Mat (local_zero)
include h

private lemma orth {s s' : Sector F none} {i i' : ι}
    (hne : (s, i) ≠ (s', i')) :
    W.patch s.zone 2 0 (H s i) ⊚ W.patch s'.zone 2 0 (H s' i') = (Y).zero Y := by
  by_cases hs : s = s'
  · subst s'
    rw [← W.patch_comp_zero zero_le_two ((h s).loc i) ((h s).loc i'),
      (h s).orth (by rintro rfl; contradiction),
      Rules.zero₀ W zero_le_two (local_zero (good_unary ..) (good_unary ..) rfl)]
  rwₒ [W.patch_shrink' zero_le_two ((h s).loc i) le_rfl,
    W.patch_shrink_zero zero_le_two ((h s').loc i') le_rfl,
    comp_assoc, ← comp_assoc (W.project ..),
    W.project_annihilate ((v).local_red zero_le_two _) (AV.zone_disjoint hs),
    zero_comp, comp_zero, patch_src, patch_tgt, Place.shift_zero]

variable [JetRowThm]

local notation "J" => E.jetMat F ∅ w P b
local notation "T" => Place.shift (W.place none) (E.jetCost w P b) (plane W b)

private lemma peak_eval (hp : P ∈ E.rational F)
    (hb : 0 < b) (hb' : b ≤ w) :
    ∃ g : W.C.Arr, (g :ₒ plane W w ⟶ T) ∧
      W.η.arr g = W.lit.map J ∧
      ∀ s i, 2 * (R / √w) ≤ dist (E.arch (σs s) P) (x i) →
        (v).redArr 2 g ⊚ W.patch s.zone 2 0 (H s i) = (Y).zero ((v).red 2 T) := by
  have hG := global_mat hp ∅ w b
  have hL : (J).Local (⊤ : Zone none) (E.jetCost w P b) :=
    ⟨hG.toGood, fun v' _ => by
      simpa using (pays_mat hp hb').low hG.based v'⟩
  obtain ⟨g,hg,eg⟩ := (integral_matrix W ∅ hp hb').lift
  refine ⟨g,hg,eg,fun s i hd => ?_⟩
  have sp := W.specializes_patch_top zero_le_two hG hL
  rw [← eg] at sp
  rw [((v).specializes_arr zero_le_two sp.left sp.right hg).unique sp,
    Rules.comp_le_right W zero_le_two hL ((h s).loc i) le_top]
  exact W.patch_eq_zero zero_le_two ⟨hL.toGood.comp ((h s).loc i).toGood, (h s).low hp hb hb' i hd⟩

private lemma prism : ∃ f, Prism E w R W σs x t f := by
  have hu : u :ₒ X ⟶ Y := by wt
  have iu : (u).Iso := by wt
  let f := fun j : Sector F none × ι =>
    (u).inv ⊚ (W.patch j.1.zone 2 0 (H j.1 j.2) ⊚ u)
  have hf (j) : f j :ₒ X ⟶ X := by unfold f; wt
  have e (j) : u ⊚ f j = W.patch j.1.zone 2 0 (H j.1 j.2) ⊚ u := by
    unfold f
    rwₒ [← comp_assoc, iu.comp_inv, id_comp]
  have ext {a b : W.C.Arr} (ha : a :ₒ X ⟶ X) (hb : b :ₒ X ⟶ X)
      (he : u ⊚ a = u ⊚ b) : a = b :=
    iu.mono.cancel (by wt) (by wt) he
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have := hf j
    apply ext (by wt) this
    rwₒ [← comp_assoc, e, comp_assoc, e, ← comp_assoc,
      ← W.patch_comp_zero zero_le_two ((h j.1).loc j.2) ((h j.1).loc j.2), (h j.1).idem]
  · intro j k hne
    have hj := hf j
    have hk := hf k
    apply ext (by wt) (by wt)
    have hn : (j.1,j.2) ≠ (k.1,k.2) := hne
    rwₒ [← comp_assoc, e, comp_assoc, e, ← comp_assoc,
      orth W h hn, zero_comp, comp_zero, hu.src, hu.tgt]
  · refine project_sum₂ W ((v).local_red zero_le_two _) hf ?_
    intro s
    apply ext (by wt) (by wt)
    rw [Ob.comp_sumAll _ hu, ← W.project_natural _ ((v).local_red zero_le_two _)
      ((v).local_red zero_le_two _) hu]
    have hs := (Rules.sum W zero_le_two Finset.univ
      (local_zero (good_unary ..) (good_unary ..) rfl) (h s).loc).2
    rw [(h s).sum, W.patch_id _ zero_le_two (good_unary ..), ← Ob.sumAll_eq] at hs
    rw [hs, Ob.sumAll_comp _ hu]
    exact Ob.sumAll_congr _ _ (fun i => e (s,i))
  · intro j
    have := hf j
    apply ext (by wt) this
    rwₒ [← comp_assoc, e, comp_assoc, ← W.project_natural _
      ((v).local_red zero_le_two _) ((v).local_red zero_le_two _) hu,
      ← comp_assoc, W.patch_project zero_le_two]
  · intro P hp b hb hb'
    obtain ⟨g,hg,eg,hk⟩ := peak_eval W h hp hb hb'
    refine ⟨_, g ⊚ untag W t w, semi_shift W none _ (plane_neutral W b), by wt, ?_, ?_⟩
    · rwₒ [W.η.arr_compT, eg, ← sprout, ker_sprout W t ∅ hp hb']
    · intro j hd
      have := hf j
      rwₒ [Place.redArr_comp, comp_assoc, e, ← comp_assoc, hk _ _ hd, zero_comp,
        hu.src]

omit h in
private theorem prisms [PeakAPI] (E : Curve) :
    ∃ R : ℝ, 0 < R ∧ ∀ (w : ℝ), 0 < w →
      ∀ (F : NF) (σs : Sector F none → Emb KB none),
        kbRootI.val ∈ F → (∀ s, (σs s).av = s.lift) →
        ∀ {ι : Type} [Fintype ι] (x : ι → Pt),
          (∀ a, ∃ i, dist a (x i) ≤ R / √w) →
          ∀ t, ∃ f, Prism E w R W σs x t f := by
  obtain ⟨R,hR,p⟩ := frames E
  refine ⟨R,hR,?_⟩
  intro w hw F σs hi hσ ι _ x hx t
  choose H h using fun s => p w hw F s (σs s) hi (hσ s) x hx
  exact prism W t h

end OAI.NumberTheory.BSD.RADCOM.JetProof

/-! ## Beacon synthesis input in dual orientation -/

namespace OAI.NumberTheory.BSD.RADCOM.JetProof

open OAI.NumberTheory.RankCircuits.EC C14.Beacon Sheet Arr Coh Real

variable (E : Curve)

private def pair : Pt →+ C14.Beacon.Tor where
  toFun x i := if i = 0 then (Pt.coord x).1 else (Pt.coord x).2
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp; split <;> rfl

private lemma pair_inj : Function.Injective pair := by
  intro x y h
  refine Pt.coord.injective (Prod.ext ?_ ?_)
  · simpa [pair] using congrFun h 0
  · simpa [pair] using congrFun h 1

private lemma pair_dist (x y : Pt) : dist (pair x) (pair y) ≤ dist x y := by
  refine (dist_pi_le_iff dist_nonneg).mpr (fun i => ?_)
  change dist (if _ then _ else _) (if _ then _ else _) ≤ max _ _
  split
  · exact le_max_left ..
  · exact le_max_right ..

private def chart (D : ℕ) [NeZero D] (σ : Emb KB none) : Chart (E.grid D) D :=
  chartOf ((pair.comp (E.arch σ)).comp (E.grid D).subtype)
    (pair_inj.comp ((E.arch_injective _).comp Subtype.val_injective))
    (fun g => Subtype.ext (E.mem_grid.mp g.property))
    (by rw [Nat.card_eq_fintype_card, E.card_grid])

private lemma net {r : ℝ} (hr : 0 < r) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Pt), ∀ a, ∃ i, dist a (x i) ≤ r := by
  obtain ⟨t,_,ht,he⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_univ (X := Pt)).totallyBounded r hr
  refine ⟨t, ht.fintype, Subtype.val, fun a => ?_⟩
  obtain ⟨i,hi⟩ : ∃ i : t, dist a i < r := by simpa using he (Set.mem_univ a)
  exact ⟨i,hi.le⟩

variable [BackAPI]

private lemma sum_back {C : Sheet} {ι : Type} [Fintype ι] {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, f i :ₒ X ⟶ X) :
    X.back.sumAll X.back (fun i => (f i).back) = (X.sumAll X f).back := by
  classical
  rw [Ob.sumAll_eq, Ob.sumAll_eq]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Ob.sum_insert hi (hf i).back, Ob.sum_insert hi (hf i), ih, Arr.back_add]

variable (W : Coh) [W.Coords] {F : NF} {w R t : ℝ}
  {σs : Sector F none → Emb KB none} {ι : Type} [Fintype ι] {x : ι → Pt}
  {f : Sector F none × ι → W.C.Arr}

variable {W E} in
private def Prism.blocks (p : Prism E w R W σs x t f) :
    Blocks W (AV.zone (F := F)) (W.unary t w) (Sector F none × ι) where
  parent := Prod.fst
  op j := (f j).back
  resolves := {
    typed j := (p.on j).back
    idem j := by rw [← back_comp, p.idem]
    orth h := by rw [← back_comp, p.orth (Ne.symm h), Ob.back_zero_arr]; rfl
    sum := (sum_back p.on).trans (by rw [p.sum, Ob.back_id]; rfl) }
  sub j := by rw [← back_comp, red, Place.bred, Ob.front_back, p.support]

variable [Affordable.API] [JetLaw]

private lemma shines (p : Prism E w R W σs x t f) (hw : 1 ≤ w)
    {J : ℝ} (hr : 4*R ≤ J) (hc : E.jetCostC ≤ J)
    {D : ℕ} [NeZero D] (hF : ∀ g : E.grid D, g.val ∈ E.rational F) :
    Shines J AV.zone (fun s => chart E D (σs s)) w (jetLamp W E D t w) where
  reg := C14.unaryRegister W t (zero_lt_one.trans_le hw)
  grid := by
    intro n hn U _ _ e hnd g
    let c := chart E D (σs (Classical.arbitrary _))
    have he := e.card c hnd
    rw [Nat.card_eq_fintype_card] at he
    have he' : (n:ℝ)^2 = Fintype.card U := by exact_mod_cast he.symm
    rw [he']
    exact C14.jetSector_even W E t (zero_lt_one.trans_le hw)
      (P := fun u => (e.val u + g).val)
      (fun _ _ h => e.inj (add_right_cancel (Subtype.val_injective h)))
  blocks := by
    refine ⟨_, inferInstance, p.blocks,
      (fun g j => dist (E.arch (σs j.1) g.val) (x j.2) < 2 * (R / √w)), ?_, ?_⟩
    · intro g h j hg hh
      refine (pair_dist _ _).trans ((dist_triangle_right _ _ (x j.2)).trans
        ((add_le_add hg.le hh.le).trans ?_))
      rw [← add_mul, ← mul_div_assoc, show (2:ℝ)+2 = 4 from by norm_num]
      exact div_le_div_of_nonneg_right hr (sqrt_nonneg w)
    · intro g b hb
      have hb' : b ≤ w := hb.2.trans ((by norm_num : (0.1:ℝ) ≤ 1).trans hw)
      obtain ⟨T,a,hs,ha,hk,hz⟩ := p.evaluation (hF g) hb.1 hb'
      refine ⟨T, a.back, (@Affordable.Rules.semi W inferInstance inferInstance _ _ hs).weaken ?_,
        ha.back, ?_, ?_⟩
      · rw [Curve.jetCost, E.height_tors (E.grid_le_tors (NeZero.pos D) g.2), mul_zero, zero_add]
        have hl : 0 ≤ log (2*w/b) :=
          log_nonneg ((one_le_div hb.1).mpr (by linarith))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hb.1.le) hl
      · rw [Harr, front_back, ← perp_ker, W.η.src_arr, ha.src, hk]
        rfl
      · intro j hj
        change (f j).back ⊚ _ = _
        rw [redArr, Place.bredArr, front_back, ← back_comp, hz j (not_lt.mp hj), Ob.back_zero_arr]
        rfl

public theorem provideBeacon [JetRowThm] [PeakAPI] :
    JetBeacon where
  lamps W _ E := by
    obtain ⟨R,hR,h⟩ := prisms W E
    refine ⟨max 1 (max (4*R) E.jetCostC), le_max_left .., ?_⟩
    intro D _ _
    let F := NF.adjoin (Set.finite_singleton kbRootI.val) ⊔
      Finset.univ.sup (fun g : E.grid D => E.pointField g.val)
    have hi : kbRootI.val ∈ F :=
      (NF.adjoin_le (F := F) _).mp le_sup_left rfl
    have hF (g : E.grid D) : g.val ∈ E.rational F :=
      E.rational_mono (le_sup_of_le_right (Finset.le_sup
        (f := fun g : E.grid D => E.pointField g.val) (Finset.mem_univ g)))
        (E.rational_pointField _)
    choose σs hσ using fun s : Sector F none => Emb.av_surjective s.lift
    refine ⟨Sector F none, inferInstance, inferInstance, AV.zone,
      fun s => chart E D (σs s), fun _ _ ne => AV.zone_disjoint ne, AV.sup_zone,
      fun t w hw => ?_⟩
    have hw' := zero_lt_one.trans_le hw
    obtain ⟨ι,_,x,hx⟩ := net (div_pos hR (Real.sqrt_pos.2 hw'))
    obtain ⟨f,p⟩ := h w hw' F σs hi hσ x hx t
    exact shines E W p hw ((le_max_left ..).trans (le_max_right ..))
      ((le_max_right ..).trans (le_max_right ..)) hF

end OAI.NumberTheory.BSD.RADCOM.JetProof
