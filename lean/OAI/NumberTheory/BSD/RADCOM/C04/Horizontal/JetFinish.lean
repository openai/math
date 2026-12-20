module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLocal
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Contact
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Height
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Frob
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Finite
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Depth

set_option maxHeartbeats 80000

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.JetProof

section Ranks
open Sheet Coh Mold Filter

variable {ι : Type}

/-! Finite meet inside an ambient. -/
section
variable {C : Sheet}

private def branch (U : C.Cut) (f : ι → C.Cut) (s : Finset ι) :=
  meets U (fun i : ↥s => f i)

private lemma le_branch {X U : C.Cut} {f : ι → C.Cut} {s : Finset ι} :
    X ≤ branch U f s ↔ X ≤ U ∧ ∀ i ∈ s, X ≤ f i := by
  simp [branch, le_meets_fin_iff]

private lemma branch_le (U : C.Cut) (f : ι → C.Cut) (s : Finset ι) : branch U f s ≤ U :=
  meets_fin_le_self ..

private lemma branch_all [Fintype ι] (U : C.Cut) (f : ι → C.Cut) :
    branch U f Finset.univ = meets U f :=
  eq_of_forall_le_iff fun _ => by simp [le_branch, le_meets_fin_iff]

private lemma branch_empty (U : C.Cut) (f : ι → C.Cut) :
    branch U f ∅ = U :=
  eq_of_forall_le_iff fun _ => by simp [le_branch]

private lemma branch_insert [DecidableEq ι] (U : C.Cut) (f : ι → C.Cut) (s : Finset ι) (i : ι) :
    branch U f (insert i s) = branch U f s ⊓ f i :=
  eq_of_forall_le_iff fun _ => by rw [le_branch, le_inf_iff, le_branch, Finset.forall_mem_insert]; tauto
end

variable (W : Coh) [W.Coords] {E : Curve} (t : ℝ) [Fintype ι]
  {P : ι → E.Point KB} {p : Nat.Primes} {F : NF}
  {b : ι → ℝ} {w h : ℝ}

local notation "v" => W.place p
local notation "A" => W.unary t w

private lemma size_stack (hb : ∑ i, max (b i) 0 < w) :
    ∀ᶠ D in divFilter, ∑ i, usize (b i) D < usize w D := by
  have ht := (tendsto_finsetSum Finset.univ fun i _ => tendsto_usize (b i)).eventually_lt
    (tendsto_usize w) (hb.trans_le (le_max_left ..))
  filter_upwards [ht, divFilter.eventually_pos] with D hD hd
  rw [← Finset.sum_div, div_lt_div_iff_of_pos_right (by positivity)] at hD
  exact_mod_cast hD

private lemma each (hb : ∑ i, max (b i) 0 < w) (i : ι) : b i ≤ w :=
  (le_max_left (b i) 0).trans
    ((Finset.single_le_sum (f := fun j => max (b j) 0) (fun _ _ => le_max_right ..)
      (Finset.mem_univ i)).trans hb.le)

local notation "U" => fun i => bud W t w p h (P i) (b i)

section Small
variable [RowLocal.{0}]
  (hp : E.Good p) (hP : ∀ i, P i ∈ E.rational F) (hi : Function.Injective P)
  (hc : ∀ x : Abs (some p), ∀ i j, i ≠ j → E.contact x (P i - P j) = 0)
  (hb : ∑ i, max (b i) 0 < w)
include hp hP hi hc hb

private lemma split_sector (s : Sector F p) (i : ι) :
    ∃ B : (Mold.unary (b i)).Mat (.unary w), B.Local s.zone 0 ∧
      (∀ᶠ D in divFilter, E.jetMat F {p} w (P i) (b i) D * B D = (Mold.unary (b i)).id D) ∧
      ∀ j ≠ i, ∀ᶠ D in divFilter, E.jetMat F {p} w (P j) (b j) D * B D = 0 := by
  classical
  choose! M hfield hunit he using
    fun D (hD : ∑ i, usize (b i) D < usize w D) =>
      RowLocal.stack E hP hp (Finset.mem_singleton_self p) s.lift hi (hc _) hD
  refine ⟨fun D => (M D).submatrix _root_.id (fun l => ⟨i,l⟩), ?_, ?_, ?_⟩
  · refine (local_of_one ?_).2
    filter_upwards [size_stack hb] with D hD k l
    exact ⟨hfield D hD _ _, hunit D hD _ _⟩
  · filter_upwards [size_stack hb] with D hD
    rw [id_unary]; ext k l
    refine (congrArg (fun N => N ⟨i,k⟩ ⟨i,l⟩) (he D hD)).trans ?_
    simp [Matrix.one_apply]
  · intro j hj
    filter_upwards [size_stack hb] with D hD
    ext k l
    refine (congrArg (fun N => N ⟨j,k⟩ ⟨i,l⟩) (he D hD)).trans ?_
    simp [hj]

variable [JetRowThm] (hh : 0 ≤ h)
include hh

private lemma onto_branch {s : Finset ι} {i : ι} (hs : i ∉ s) :
    (seedling W t w p h F (P i) (b i)).map (branch ((v).red h A).full U s) =
      ((v).red h (plane W (b i))).full := by
  apply le_antisymm (by wt)
  rw [← W.sup_part_sector F ((v).local_red hh _) le_rfl]
  refine Finset.sup_le fun x _ => ?_
  obtain ⟨B, hm, e, z⟩ := split_sector hp hP hi hc hb x i
  rwₒ [W.part_full, ← Rules.split W hh local_mat hm e, ← seedling_inv W t,
    Arr.comp_assoc, Arr.im_comp]
  refine Arr.map_mono _ (le_branch.mpr ⟨by wt, fun j hj => ?_⟩)
  rw [bud_ker W t hp hh (hP j) (each hb j)]
  rwₒ [Arr.ker, ← Arr.map_le_iff_le_comap, ← Arr.im_comp, ← Arr.comp_assoc, seedling_inv,
    Rules.annihilate W hh local_mat hm (z j (by rintro rfl; contradiction))]
  simp

private lemma charge_small (s : Finset ι) :
    W.charge (branch ((v).red h A).full U s) = h * (w - ∑ i ∈ s, max (b i) 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hw : 0 ≤ w := le_trans (Finset.sum_nonneg (fun _ _ => le_max_right ..)) hb.le
    rw [branch_empty, W.charge_full, (v).d_red hh (W.bundle_unary ..), W.place_weight,
      W.r_unary, max_eq_left hw, Finset.sum_empty, sub_zero, one_mul]
  | insert i s hs ih =>
    have e := congrArg W.charge (onto_branch W t hp hP hi hc hb hh hs)
    rw [W.charge.map_eq_gap (by rw [src_seedling]; exact branch_le ..), Sheet.Charge.gap, ih,
      ← bud_ker W t hp hh (hP i) (each hb i), W.charge_full, (v).d_red hh (plane_bundle ..),
      W.place_weight, one_mul, W.r_literal_unary] at e
    rw [branch_insert, Finset.sum_insert hs]
    linarith only [e]
end Small

/-- Exhaust all positive depths below total by decreasing the profile. -/
private lemma thin {z : ℝ} (hz : 0 < z) (hb : z ≤ ∑ i, max (b i) 0) :
    ∃ c : ι → ℝ, (∀ i, c i ≤ b i) ∧ ∑ i, max (c i) 0 = z := by
  let s := ∑ i, max (b i) 0
  have hs : 0 < s := hz.trans_le hb
  have ha := (div_pos hz hs).le
  refine ⟨fun i => min (b i) (z / s * max (b i) 0), fun i => min_le_left .., ?_⟩
  calc
    _ = ∑ i, z / s * max (b i) 0 := Finset.sum_congr rfl fun i _ => by
      rw [max_min_distrib_right, max_eq_left (mul_nonneg ha (le_max_right ..)),
        min_eq_right (mul_le_of_le_one_left (le_max_right ..) ((div_le_one hs).mpr hb))]
    _ = z := by rw [← Finset.mul_sum]; exact div_mul_cancel₀ _ hs.ne'

open Topology

private lemma limit_left (h w : ℝ) :
    Tendsto (fun z => h * (w-z)) (𝓝[<] w) (𝓝 0) := by
  have ht : Tendsto (fun z => z) (𝓝[<] w) (𝓝 w) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [sub_self, mul_zero] using (ht.const_sub w).const_mul h

variable [JetRowThm]

private lemma charge_meets [RowLocal.{0}]
    (hp : E.Good p) (hi : Function.Injective P) (hh : 0 ≤ h)
    (hc : ∀ x : Abs (some p), ∀ i j, i ≠ j → E.contact x (P i - P j) = 0) :
    W.charge (meets ((v).red h A).full U) =
      h * max (w - ∑ i, max (b i) 0) 0 := by
  let F := Finset.univ.sup (fun i => E.pointField (P i))
  have hP (i) : P i ∈ E.rational F :=
    E.rational_mono (Finset.le_sup (f := fun j => E.pointField (P j)) (Finset.mem_univ i))
      (E.rational_pointField _)
  rcases lt_or_ge (∑ i, max (b i) 0) w with hb|hb
  · rw [max_eq_left (sub_nonneg.mpr hb.le), ← branch_all]
    exact charge_small W t hp hP hi hc hb hh _
  rw [max_eq_right (sub_nonpos.mpr hb), mul_zero]
  have st := ((v).tor_red hh A).strict
  refine le_antisymm ?_ ?nonneg
  case nonneg =>
    rw [← show W.charge ⊥ = 0 from by simp]
    exact st.mono_le (meets_fin_le_self ..) bot_le
  rcases le_or_gt w 0 with hw|hw
  · apply (st.mono_le le_rfl (meets_fin_le_self ..)).trans
    rw [W.charge_full, (v).d_red hh (W.bundle_unary ..), W.r_unary, max_eq_right hw, mul_zero]
  apply ge_of_tendsto (limit_left h w)
  filter_upwards [Ioo_mem_nhdsLT hw] with z hz
  obtain ⟨c, dec, e⟩ := thin hz.1 (hz.2.le.trans hb)
  rw [← e, ← charge_small W t hp hP hi hc (e.trans_lt hz.2) hh, branch_all]
  exact st.mono_le (meets_fin_le_self ..)
    (meets_fin_mono le_rfl (fun i => bud_anti W t hh (dec i)))

private lemma charge_meets_dyadic [RowLocal.{0}]
    (hp : E.Good p) (hi : Function.Injective P) (hh : 0 ≤ h) (hP : ∀ i, P i ∈ E.dyadic) :
    W.charge (meets ((v).red h A).full U) =
      h * max (w - ∑ i, max (b i) 0) 0 :=
  charge_meets W t hp hi hh
    (fun x i j _ => E.contact_dyadic hp x (E.dyadic.sub_mem (hP i) (hP j)))

/-! ## Generic ranks -/

open OAI.NumberTheory.HeckeWeil.AR

local notation "J" => fun i => W.jet E t w (P i) (b i)

omit [Fintype ι] in
private lemma len_lower (s : Finset ι) :
    w - ∑ i ∈ s, max (b i) 0 ≤ len (branch (W.η.ob A).full J s) := by
  rcases le_total w 0 with hw|hw
  · exact le_trans (sub_nonpos.mpr (hw.trans
      (Finset.sum_nonneg (fun _ _ => le_max_right ..)))) (Cut.len_nonneg _)
  have hfull : len (W.η.ob A).full = w := by
    rw [Ob.len_full, W.rk_eta, W.r_unary, max_eq_left hw]
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, sub_zero, branch_empty, hfull]
  | insert i s hs ih =>
    have hv := len_val (branch (W.η.ob A).full J s) ((J) i)
    rw [length_jet] at hv
    have hm := (len_mono (sup_le (branch_le _ J s) (reg_jet W t w (P i) (b i)).le)).trans_eq hfull
    rw [Finset.sum_insert hs, branch_insert]
    linarith only [hv, hm, ih, le_max_left (w - max (b i) 0) 0]

omit [JetRowThm] in
private lemma separating (P : ι → E.Point KB) :
    ∃ p, E.Good p ∧ ∀ i j, ∀ x : Abs (some p), E.contact x (P i - P j) = 0 :=
  (E.eventually_good.and (eventually_all.mpr fun i =>
    eventually_all.mpr fun j => RP.cofinite_iff.mp (E.contact_cofinite (P i - P j)))).exists

private lemma len_meets [RowLocal.{0}] (hi : Function.Injective P) :
    len (meets (W.η.ob A).full J) = max (w - ∑ i, max (b i) 0) 0 := by
  apply le_antisymm
  · obtain ⟨q,hq,hc⟩ := separating P
    let l := W.place q
    have hx : l.Dom A (meets (W.η.ob A).full J) :=
      (W.extended _).dom ⟨W.bundle_unary .., meets_fin_le_self ..⟩
    have e := hx.charge_spec zero_le_one
    have wt1 : l.weight = 1 := W.place_weight _
    rw [wt1, mul_one, one_mul] at e
    rw [← e, ← one_mul (max _ _),
      ← charge_meets W t hq hi zero_le_one (fun x i j _ => hc i j x)]
    exact (l.tor_red zero_le_one A).strict.mono_le (meets_fin_le_self ..)
      (le_meets_fin (hx.spec_le zero_le_one)
        (fun i => hx.mono zero_le_one (dom_jet ..) (meets_fin_le _ _ i)))
  · rw [← branch_all]
    exact max_le (len_lower W t _) (Cut.len_nonneg _)

end Ranks

/-! ## Interpolation -/

open Sheet Arr Coh Mold Budget Filter Topology

variable (W : Coh) [W.Coords] {E : Curve} (t : ℝ)
  {k : ℕ} {P : Fin k → E.Point KB} {Q : E.Point KB} {F : NF}
  {p : Nat.Primes} {l z d w b e : ℝ}

private structure Fee (s : Sector F p) (c : ℝ) (y : ℕ → KB) : Prop where
  ne : ∀ D, y D ≠ 0
  based : Based F (scalar y)
  low : ∀ x ∈ s.zone, Low x (-c) (scalar y)
  inv : ∀ x ∈ s.zone, Low x c (scalar y⁻¹)

private lemma fee (s : Sector F p) (hz : 0 ≤ z)
    {a : KB} (ha : a ∈ F) (hv : s.lift.abs a = Real.exp (-l)) :
    Fee s (z*l) (fun D => a ^ usize z D) := by
  let y := fun D => a ^ usize z D
  have ha' : a ≠ 0 := by intro h; rw [h, map_zero] at hv; exact (Real.exp_pos _).ne hv
  have hb : Based F (scalar y) :=
    based_nf.mpr (Eventually.of_forall fun _ => Set.singleton_subset_iff.mpr (pow_mem ha _))
  have ht : Tendsto (fun D => (usize z D : ℝ) * -l / dsq D) divFilter (𝓝 (-(z*l))) := by
    rw [← mul_neg]
    exact ((size_limit hz).mul_const _).congr fun _ => div_mul_eq_mul_div ..
  refine ⟨fun _ => pow_ne_zero _ ha', hb, low_zone hb (low_of_limit ht ?_), ?_⟩
  · filter_upwards with D x hx
    rw [show x = a ^ usize z D from hx, map_pow, hv, Real.exp_nat_mul]
  · have ht' := ht.neg
    rw [neg_neg] at ht'
    refine low_zone hb.sc_inv (low_of_limit (ht'.congr (fun _ => (neg_div ..).symm)) ?_)
    filter_upwards with D x hx
    rw [show x = (a ^ usize z D)⁻¹ from hx, map_inv₀, map_pow, hv, ← Real.exp_nat_mul, ← Real.exp_neg]

variable [RowLocal.{0}] (s : Sector F p)
  (hp : E.Good p) (hP : ∀ i, P i ∈ E.rational F) (hQ : Q ∈ E.rational F)
  (hl : 0 < l)
  (hc : ∀ i j, i ≠ j → E.contact s.lift (P i - P j) = l)
  (hc' : ∀ i, E.contact s.lift (Q - P i) = l)
  (hz : 0 < z) (hzd : z < d) (hd : d < k * e)

local notation "v" => W.place p
local notation "T" => E.jetMat F (singleton p) w
local notation "B" => Mold.unary b

local notation "d₀" => d*l
local notation "z₀" => z*l
local notation "n₀" => d*l-z*l
local notation "A" => W.unary t w
local notation "X" => Place.red (W.place p) (d*l) (W.unary t w)
section
variable (i : Fin k) (he : 0 < e) (hew : e < w)
include hp hP hQ hl hc hc' hz hd i he hew

private lemma interpolate_mat (hb : b < w) (hbz : b ≤ z) :
    ∃ y, Fee s (z*l) y ∧
      ∃ M : Fin k → (Mold.unary e).Mat B,
        (∀ j, (M j).Local s.zone 0) ∧
        ∀ x ∈ s.zone, Low x (0 - d*l)
          (entries (((y • (B).id).comp (T Q b)) - ∑ j, (M j).comp (T (P j) e))) := by
  obtain ⟨a,ha,hv⟩ := E.exists_contact_value s.lift ((E.rational F).sub_mem hQ (hP i))
  rw [hc' i] at hv
  let y := fun D => a ^ usize z D
  have fy : Fee s (z*l) y := fee s hz.le ha hv
  have Dlarge := (size_lt hb (he.trans hew)).and (size_lt hew (he.trans hew))
  choose! N hfield hunit herr using
    fun D (hD : usize b D < usize w D ∧ usize e D < usize w D) =>
      RowLocal.interpolation E hP hQ hp (Finset.mem_singleton_self p) s.lift
        hl hc hc' ha hv hD.1 hD.2 ((size_le hbz D).trans (Nat.le_succ _))
  let M (j) : (Mold.unary e).Mat B := fun D => N D j
  have hm (j) := local_of_one (s := s) (M := M j)
    (Dlarge.mono fun D hD r t => ⟨hfield D hD j r t, hunit D hD j r t⟩)
  refine ⟨y, fy, M, fun j => (hm j).2, ?_⟩
  have key : (y • (B).id).comp (T Q b) = y • T Q b := by
    funext D
    change (y D • ((B).id D)) * T Q b D = y D • T Q b D
    rw [id_unary, Matrix.smul_mul, Matrix.one_mul]
  rw [key]
  refine low_zone (ent_sub (ent_smul fy.based based_mat)
    (ent_sum (fun j _ => (hm j).1.mmul based_mat))) ?_
  have ht : Tendsto (fun D => -l * k * usize e D / dsq D) divFilter (𝓝 (-l*k*e)) :=
    ((size_limit he.le).const_mul _).congr (fun _ => (mul_div_assoc ..).symm)
  have hk : -l*k*e ≤ 0-d*l := by
    linarith only [mul_le_mul_of_nonneg_right hd.le hl.le]
  refine (low_of_limit ht ?_).mono hk
  simp only [Fintype.card_fin] at herr
  filter_upwards [Dlarge] with D hD
  rw [forall_mem_entries, Pi.sub_apply, Finset.sum_apply]
  exact herr D hD

open Mold.Mat (local_zero local_id local_num)
variable [JetRowThm]
include hzd

private lemma interpolate_down (hb : b < w) (hbz : b ≤ z)
    {U : W.C.Cut} (hu : ∀ j, U ≤ bud W t w p (d₀) (P j) e) :
    ((v).down (d₀) (n₀) A).map (W.part s.zone X U) ≤ bud W t w p (n₀) Q b := by
  obtain ⟨y, fy, M, hm, hk⟩ := interpolate_mat s hp hP hQ hl hc hc' hz hd i he hew hb hbz
  have hz₀ : 0 ≤ z₀ := mul_nonneg hz.le hl.le
  have hzd₀ : z₀ ≤ d₀ := mul_le_mul_of_nonneg_right hzd.le hl.le
  have hd₀ := hz₀.trans hzd₀
  have hn₀ := sub_nonneg.mpr hzd₀
  have hnd : n₀ ≤ d₀ := sub_le_self _ hz₀
  let V := W.part s.zone X U
  have hv : V ≤ (X).full := W.part_le_full ..
  have hj (j) : V ≤ (seedling W t w p (d₀) F (P j) e).ker :=
    (W.part_le _ ((v).local_red hd₀ _) U).trans
      ((hu j).trans_eq (bud_ker W t hp hd₀ (hP j) hew.le))
  change Arr.map _ V ≤ _
  rwₒ [bud_ker W t hp hn₀ hQ hb.le,
    Arr.map_le_iff_le_comap, ← ker_comp, down_seedling W t hQ hn₀ hnd,
    ker_comp, ← Arr.map_le_iff_le_comap]
  refine (W.le_ker_patch_scalar hz₀ hzd₀ (good_unary ..) (fy.based.mono le_top)
    (Eventually.of_forall fy.ne) fy.low fy.inv ?_).mp ?_
  · unfold V
    rw [← W.part_map s.zone ((v).local_red hd₀ _) ((v).local_red hd₀ (plane W b)) (by wt)]
    exact Arr.map_le_im ..
  have hy : (y • (B).id).Local s.zone 0 :=
    ((local_id (good_unary ..)).smul (local_num.mpr ⟨fy.based.mono le_top, fy.low⟩)).mono
      (by simpa using hz₀)
  obtain ⟨_, es⟩ := Rules.sum W hd₀ Finset.univ («A» := fun j => (M j).comp (T (P j) e))
    (local_zero (good_unary ..) (good_unary ..) rfl)
    (fun j => (hm j).comp0 (local_mat.shrink le_top))
  rwₒ [Arr.ker, ← Arr.map_le_iff_le_comap, ← Arr.map_comp, post_seedling W t hd₀ hy,
    W.patch_congr hd₀ (hy.comp0 (local_mat.shrink le_top)) hk, es,
    Ob.sum_comp _ (show (v).redArr (d₀) (untag W t w) :ₒ X ⟶ _ from by wt)]
  apply Ob.sum_map_le
  intro j _
  rwₒ [← post_seedling W t hd₀ (hm j), Arr.map_le_iff_le_comap]
  exact (hj j).trans (ker_le_ker_comp ..)

end

include hp hP hQ hl hc hc' hz hzd hd in
private lemma interpolate [JetRowThm]
    {U : W.C.Cut} (hu : ∀ j, U ≤ bud W t w p (d₀) (P j) e) :
    W.part s.zone X U ≤
      (v).power ((d-z)*l) X ⊔ bud W t w p (d₀) Q z := by
  have hd₀ : 0 ≤ d₀ := mul_nonneg (hz.le.trans hzd.le) hl.le
  have hn₀ : 0 ≤ n₀ := sub_nonneg.mpr (mul_le_mul_of_nonneg_right hzd.le hl.le)
  have hnd : n₀ ≤ d₀ := sub_le_self _ (mul_nonneg hz.le hl.le)
  have he := pos_of_mul_pos_right ((hz.trans hzd).trans hd) (Nat.cast_nonneg k)
  let i : Fin k := ⟨0, by exact_mod_cast pos_of_mul_pos_left ((hz.trans hzd).trans hd) he.le⟩
  rcases le_or_gt w e with hw|hw
  · have t₁ := hu i
    rw [bud_bot _ _ hd₀ hw, le_bot_iff] at t₁
    rw [t₁, W.part_bot]
    exact bot_le
  suffices ((v).down (d₀) (n₀) A).map (W.part s.zone X U) ≤ bud W t w p (n₀) Q z by
    rwₒ [← bud_down _ _ hn₀ hnd, Arr.map_le_iff_le_comap, Arr.comap_map,
      (v).ker_down] at this
    rw [sub_mul]
    exact this.trans (sup_le_sup le_rfl inf_le_left)
  rcases lt_or_ge z w with h|h
  · exact interpolate_down W t s hp hP hQ hl hc hc' hz hzd hd i he hw h le_rfl hu
  refine le_trans (b := ⊥) ?_ bot_le
  apply ge_of_eq
  apply (v).eq_of_charge_red («A» := A) hn₀ (by wt) bot_le
  rw [show W.charge ⊥ = 0 from by simp]
  apply ge_of_tendsto (limit_left (n₀) w)
  filter_upwards [Ioo_mem_nhdsLT (he.trans hw)] with b hb
  have hs := interpolate_down W t s hp hP hQ hl hc hc' hz hzd hd i he hw
    hb.2 (hb.2.le.trans h) hu
  apply (((v).tor_red hn₀ _).strict.mono_le (bud_le W t hn₀) hs).trans_eq
  rw [charge_bud W t hn₀, max_eq_left hb.1.le, max_eq_left (sub_nonneg.mpr hb.2.le)]

end OAI.NumberTheory.BSD.RADCOM.JetProof

namespace OAI.NumberTheory.BSD.RADCOM.JetProof

public theorem provideJetLaw [JetRowThm] [RowContact] [RowLocal.{0}] :
    JetLaw where
  jetMat_global := fun _ _ _ _ _ _ hp => global_mat hp _ _ _
  jet_eq := fun W _ _ t _ _ hb _ S _ hp => jet_eq W t S hp hb
  reg_jet := fun W _ _ t => reg_jet W t
  jet_antitone := fun W _ _ t => jet_anti W t
  jet_bot := fun W _ _ t P _ _ h => jet_bot W t P h
  jet_full := fun W _ _ t w P _ h => jet_full W t w P h
  len_jet := fun W _ _ t => length_jet W t
  negative_deg_jet := fun W _ _ t P _ _ h => cost W t P h
  arrow_jet := fun W _ _ t P _ _ _ h => arrow W t _ P _ h
  map_jet := map_jet
  unaryTag_jet := fun W _ _ t => tag W t
  len_meets_jet := fun W _ _ t _ _ _ _ hi _ => len_meets W t hi
  charge_meets_spec_jet := fun W _ _ t _ _ hp _ hd _ _ _ hi hP _ =>
    charge_meets_dyadic W t hp hi hd hP
  contact_jet := fun W _ _ t _ _ hp _ s _ _ hP hQ _ _ hc => contact W t s hp hP hQ hc
  interpolation_jet := fun W _ _ t _ _ hp _ s _ _ _ hP hQ _ hl hc hc' _ _ _ hz hzd hd =>
    fun {_} _ hu => interpolate W t s hp hP hQ hl hc hc' hz hzd hd hu

end OAI.NumberTheory.BSD.RADCOM.JetProof
