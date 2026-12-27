module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Cofree.Extend

/-!
# Signed crossing of cusp paths

We use order indicators with the cusp at infinity last. Since paths of
interest have disjoint endpoints, we get the usual signed crossing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open OnePoint
open scoped MatrixGroups

namespace BSD.Modular.Auto.Cofree

def ltI (a b : Cusp) : ℤ :=
  OnePoint.rec (C := fun _ => Cusp → ℤ)
    (fun _ => 0) (fun x => OnePoint.rec 1 (fun y => if x < y then 1 else 0)) a b

@[simp] lemma ltI_inf (b) : ltI ∞ b = 0 := rfl
@[simp] lemma ltI_coe_inf (x : ℚ) : ltI x ∞ = 1 := rfl
@[simp] lemma ltI_coe (x y : ℚ) : ltI x y = if x < y then 1 else 0 := rfl

def cross (a b c d : Cusp) : ℤ :=
  ltI a c - ltI b c - ltI a d + ltI b d

lemma cross_add_left (a b e c d) :
    cross a b c d + cross b e c d = cross a e c d := by
  unfold cross; ring

lemma cross_add_right (a b c d e) :
    cross a b c d + cross a b d e = cross a b c e := by
  unfold cross; ring

@[simp] lemma cross_self_left (a c d) : cross a a c d = 0 := by unfold cross; ring
@[simp] lemma cross_self_right (a b c) : cross a b c c = 0 := by unfold cross; ring


/-! ## Invariance -/

private lemma ltI_affine {r : GQ} (hr : r • (∞ : Cusp) = ∞) (a b) :
    ltI (r • a) (r • b) = ltI a b := by
  have hc := (GQ.smul_infty_eq r).mp hr
  have hp : 0 < r 0 0 * r 1 1 := by simpa [GQ.det_eq,hc] using r.det_pos
  have hd := right_ne_zero_of_mul hp.ne'
  have ha : 0 < r 0 0 / r 1 1 := div_pos_iff.mpr (mul_pos_iff.mp hp)
  have affine (x : ℚ) : r • (x : Cusp) = ↑(r 0 0 / r 1 1 * x + r 0 1 / r 1 1) := by
    simp [GQ.smul_coe,GL2.cuspOf,hc,hd,add_div,div_mul_eq_mul_div]
  cases a using OnePoint.rec with
  | infty => rw [hr]; rfl
  | coe x =>
    cases b using OnePoint.rec with
    | infty => rw [hr,affine]; rfl
    | coe y => simp [affine,mul_lt_mul_iff_of_pos_left ha]

private lemma rot_coe {x : ℚ} (hx : x ≠ 0) :
    GQ.rot • (x : Cusp) = ↑(-x⁻¹) := by
  simp [GQ.smul_coe,GL2.cuspOf,hx, div_eq_mul_inv]


private lemma ltI_rot (a b) :
    ltI (GQ.rot • a) (GQ.rot • b) =
      ltI a b + ltI ↑(0 : ℚ) a - ltI ↑(0 : ℚ) b := by
  cases a using OnePoint.rec with
  | infty =>
    cases b using OnePoint.rec with
    | infty => simp
    | coe y =>
      by_cases hy : y = 0
      · subst y; simp
      simp [rot_coe hy]
      rcases lt_or_gt_of_ne hy with h | h <;> simp [h,h.not_gt]
  | coe x =>
    cases b using OnePoint.rec with
    | infty =>
      by_cases hx : x = 0
      · subst x; simp
      simp [rot_coe hx]
    | coe y =>
      by_cases hx : x = 0
      · subst x; simp
      by_cases hy : y = 0
      · subst y
        rcases lt_or_gt_of_ne hx with h | h <;> simp [rot_coe hx,h,h.not_gt]
      simp only [rot_coe hx,rot_coe hy,ltI_coe,neg_lt_neg_iff]
      rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with k | k
      · simp [inv_lt_inv_of_neg k h,h.not_gt,k.not_gt]
      · have e := (inv_neg''.mpr h).trans (inv_pos.mpr k)
        simp [h.trans k,e.not_gt,h.not_gt,k]
      · have e := (inv_neg''.mpr k).trans (inv_pos.mpr h)
        simp [(k.trans h).not_gt,e,h,k.not_gt]
      · simp [inv_lt_inv₀ k h,h,k]

private lemma cross_affine {r : GQ} (hr : r • (∞ : Cusp) = ∞) (a b c d) :
    cross (r • a) (r • b) (r • c) (r • d) = cross a b c d := by
  simp only [cross,ltI_affine hr]

private lemma cross_rot (a b c d) :
    cross (GQ.rot • a) (GQ.rot • b) (GQ.rot • c) (GQ.rot • d) = cross a b c d := by
  simp only [cross,ltI_rot]
  ring

lemma cross_rat (r : GQ) (a b c d) :
    cross (r • a) (r • b) (r • c) (r • d) = cross a b c d := by
  cases h : r • (∞ : OnePoint ℚ) with
  | infty => exact cross_affine h ..
  | coe x =>
    have hu : GQ.upper (-x) • (x : Cusp) = ↑(0 : ℚ) := by simp [GQ.smul_coe]
    have hu' : GQ.upper (-x) • (∞ : Cusp) = ∞ := by simp
    have hs : (GQ.rot * GQ.upper (-x) * r) • (∞ : Cusp) = ∞ := by
      rw [mul_smul,h,mul_smul,hu,GQ.rot_zero]
    simpa only [mul_smul,cross_rot,cross_affine hu'] using cross_affine hs a b c d


structure Disj (a b c d : Cusp) : Prop where
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d

structure Crossing (a b c d : Cusp) : Prop extends Disj a b c d where
  nonzero : cross a b c d ≠ 0

variable {a b c d : Cusp}

lemma Crossing.rat (h : Crossing a b c d) (r : GQ) :
    Crossing (r • a) (r • b) (r • c) (r • d) where
  ac := (MulAction.injective r).ne h.ac
  ad := (MulAction.injective r).ne h.ad
  bc := (MulAction.injective r).ne h.bc
  bd := (MulAction.injective r).ne h.bd
  nonzero := by rw [cross_rat]; exact h.nonzero

/-- Crossing in normalized position. -/
def Across (r : GQ) : Prop :=
  Crossing ∞ (pt 0) (r • (∞ : Cusp)) (r • pt 0)

private lemma opposite {x y : ℚ} (h : Crossing ∞ (pt 0) x y) : x*y < 0 := by
  have hx : x ≠ 0 := by simpa [pt] using h.bc.symm
  have hy : y ≠ 0 := by simpa [pt] using h.bd.symm
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · exact (h.nonzero (by simp [cross,pt,hx.not_gt,hy.not_gt])).elim
  · exact mul_neg_of_neg_of_pos hx hy
  · exact mul_neg_of_pos_of_neg hx hy
  · exact (h.nonzero (by simp [cross,pt,hx,hy])).elim


lemma Across.signs {r : GQ} (h : Across r) :
    0 < r 0 0 * r 1 1 ∧ r 0 1 * r 1 0 < 0 := by
  unfold Across at h
  have hc := mt (GQ.smul_infty_eq r).mpr h.ac.symm
  have hd : r 1 1 ≠ 0 := fun hz => h.ad (by rw [pt_zero,GQ.smul_zero,hz]; simp)
  have hop : (r 0 0 / r 1 0) * (r 0 1 / r 1 1) < 0 := by
    apply opposite
    simpa [pt_zero,GQ.smul_zero,GQ.smul_infty,GL2.cuspOf,hc,hd] using h
  rw [div_mul_div_comm,div_neg_iff,← mul_neg_iff] at hop
  have hn : (r 0 0 * r 1 1) * (r 0 1 * r 1 0) < 0 := by
    rwa [show (r 0 0 * r 1 1) * (r 0 1 * r 1 0) = r 0 0 * r 0 1 * (r 1 0 * r 1 1) by ring]
  have hp := r.det_pos
  rw [GQ.det_eq] at hp
  rcases mul_neg_iff.mp hn with h | ⟨h,h'⟩
  · exact h
  · linarith only [hp,h,h']

/-! ## Integral matrices -/

def Whole (r : GQ) : Prop := ∀ i j, ∃ z : ℤ, (z : ℚ) = r i j

lemma whole_int (γ : SL(2, ℤ)) : Whole (GQ.int γ) := fun i j => ⟨γ i j,rfl⟩


lemma Whole.mul {r s} (hr : Whole r) (hs : Whole s) : Whole (r*s) := by
  intro i j
  obtain ⟨x,hx⟩ := hr i 0
  obtain ⟨y,hy⟩ := hr i 1
  obtain ⟨z,hz⟩ := hs 0 j
  obtain ⟨t,ht⟩ := hs 1 j
  exact ⟨x*z+y*t, by simp [GQ.mul_apply,hx,hy,hz,ht]⟩

lemma whole_scale (r : GQ) : ∃ z, Whole (GQ.scalar z * r) := by
  let n := ∏ i, ∏ j, (r i j).den
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ =>
    Finset.prod_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _
  let z : ℚˣ := Units.mk0 n (by exact_mod_cast hn)
  refine ⟨z, fun i j => ?_⟩
  have he : (GQ.scalar z * r) i j = ↑n * r i j := by
    fin_cases i <;> simp [GQ.mul_apply,z]
  have hd : (r i j).den ∣ n :=
    (Finset.dvd_prod_of_mem (fun j => (r i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  obtain ⟨m,hm⟩ := hd
  exact ⟨m * (r i j).num, by
    rw [he,hm,mul_comm _ m,Nat.cast_mul,mul_assoc]
    simp⟩

lemma Across.bounds {r} (h : Across r) (hr : Whole r) (i j) :
    1 ≤ |r i j| ∧ |r i j| < r.det := by
  obtain ⟨hp,hn⟩ := h.signs
  have lower (i j) : 1 ≤ |r i j| := by
    have he : r i j ≠ 0 := by
      fin_cases i <;> fin_cases j
      · exact left_ne_zero_of_mul hp.ne'
      · exact left_ne_zero_of_mul hn.ne
      · exact right_ne_zero_of_mul hn.ne
      · exact right_ne_zero_of_mul hp.ne'
    obtain ⟨z,hz⟩ := hr i j
    rw [← hz] at he ⊢
    exact_mod_cast Int.one_le_abs (show z ≠ 0 by exact_mod_cast he)
  have hdiag : |r 0 0| * |r 1 1| < r.det := by
    rw [← abs_mul,abs_of_pos hp,GQ.det_eq]
    linarith only [hn]
  have hoff : |r 0 1| * |r 1 0| < r.det := by
    rw [← abs_mul,abs_of_neg hn,GQ.det_eq]
    linarith only [hp]
  refine ⟨lower i j, ?_⟩
  fin_cases i <;> fin_cases j
  · exact lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _) (lower ..)) hdiag
  · exact lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _) (lower ..)) hoff
  · exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) (lower ..)) hoff
  · exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) (lower ..)) hdiag


lemma finite_across (D : ℚ) : Set.Finite {r | Across r ∧ Whole r ∧ r.det = D} := by
  obtain ⟨n,hn⟩ := exists_int_gt D
  let S : Set ℚ := Int.cast '' Set.Icc (-n) n
  have hs : S.Finite := (Set.finite_Icc _ _).image _
  let f (r : GQ) (i j) := r i j
  have hf : Function.Injective f := fun _ _ h => GQ.ext (congrFun₂ h)
  refine Set.Finite.of_finite_image ?_ hf.injOn
  refine (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => hs).subset ?_
  rintro _ ⟨r, ⟨h,hw,rfl⟩,rfl⟩ i j
  obtain ⟨z,hz⟩ := hw i j
  refine ⟨z, abs_le.mp ?_,hz⟩
  exact_mod_cast (show |(z : ℚ)| ≤ (n : ℚ) from hz.symm ▸
    ((h.bounds hw i j).2.trans hn).le)

/-- Two Farey edges don't cross. -/
lemma cross_farey (e : Farey a b) (f : Farey c d) (h : Disj a b c d) :
    cross a b c d = 0 := by
  by_contra hn
  have hh : Crossing a b c d := ⟨h,hn⟩
  obtain ⟨γ,rfl,rfl⟩ := e
  obtain ⟨δ,rfl,rfl⟩ := f
  have hx : Across (GQ.int (γ⁻¹*δ)) := by
    simpa [Across,mul_smul,pt_zero] using hh.rat (GQ.int γ)⁻¹
  obtain ⟨hl,hu⟩ := hx.bounds (whole_int _) 0 0
  rw [GQ.det_int] at hu
  exact hu.not_ge hl

lemma finite_crossing (a b c d : Cusp) :
    Set.Finite {r : GQ | r ∈ GQ.int.range ∧ Crossing a b (r • c) (r • d)} := by
  by_cases hab : a = b
  · subst b
    exact Set.finite_empty.subset (fun r hr => (hr.2.nonzero (cross_self_left ..)).elim)
  by_cases hcd : c = d
  · subst d
    exact Set.finite_empty.subset (fun r hr => (hr.2.nonzero (cross_self_right ..)).elim)
  obtain ⟨u,rfl,rfl⟩ := GQ.exists_pair hab
  obtain ⟨v,rfl,rfl⟩ := GQ.exists_pair hcd
  obtain ⟨m,hm⟩ := whole_scale u⁻¹
  obtain ⟨n,hn⟩ := whole_scale v
  let x := GQ.scalar m * u⁻¹
  let y := GQ.scalar n * v
  have hf : Function.Injective (fun r => x*r*y) :=
    fun _ _ h => mul_left_cancel (mul_right_cancel h)
  refine Set.Finite.of_finite_image ?_ hf.injOn
  refine (finite_across (x.det*y.det)).subset ?_
  rintro _ ⟨_, ⟨⟨γ,rfl⟩,hh⟩,rfl⟩
  exact ⟨by simpa [Across,x,y,mul_smul,pt_zero] using hh.rat x,
    (hm.mul (whole_int γ)).mul hn, by simp⟩


/-! ## With adelic condition -/

variable {K : Level} {g h : G} {r : GQ}

/-- Finiteness with move condition. -/
lemma finite_crossing_moves (K : Level) (g h : G) (a b c d : Cusp) :
    Set.Finite {r | Moves K h r g ∧ Crossing a b (r • c) (r • d)} := by
  obtain ⟨u,k,hk,hg,_⟩ := normalize g ∞
  obtain ⟨v,l,hl,hh,_⟩ := normalize h ∞
  have hf : Function.Injective (fun r => u⁻¹*(r*v)) :=
    fun _ _ he => mul_right_cancel (mul_left_cancel he)
  refine Set.Finite.of_finite_image ?_ hf.injOn
  refine (finite_crossing (u⁻¹ • a) (u⁻¹ • b) (v⁻¹ • c) (v⁻¹ • d)).subset ?_
  rintro _ ⟨r,⟨hr,hx⟩,rfl⟩
  have hm := ((Moves.exact_move K hh).trans hr).trans (Moves.exact_move K hg).symm
  exact ⟨hm.integral hl hk, by simpa [mul_smul] using hx.rat u⁻¹⟩

lemma Moves.disj {Q R : Arc} (hr : Moves K R.g r Q.g) (hk : K ≤ neat)
    (hQ : Q.In .A) (hR : R.In .B) :
    Disj Q.a Q.b (r • R.a) (r • R.b) :=
  let ha := (hr.inside_iff hk _ _).mpr hR.1
  let hb := (hr.inside_iff hk _ _).mpr hR.2
  ⟨inside_ne hQ.1 ha, inside_ne hQ.1 hb, inside_ne hQ.2 ha, inside_ne hQ.2 hb⟩

/-! ## Separation by probes -/

private lemma cross_integer (m n t : ℤ) :
    cross (pt m) (pt n) ∞ (pt t) = (if n < t then 1 else 0) - (if m < t then 1 else 0) := by
  simp [cross,pt]
  ring

lemma Label.cross_probe (hl : Label g) (hg : g ∈ large) :
    cross (probe g).a (probe g).b ∞ (pt 0) = 1 := by
  obtain ⟨_,_,_,_,_,_⟩ := hl.ends_ok hg
  unfold probe
  dsimp
  rw [cross_integer,_root_.ite_eq_left (by omega),_root_.ite_eq_right (by omega),sub_zero]

private lemma hit_infty {m n : ℤ} (hx : Crossing (pt m) (pt n) c d)
    (f : Farey c d) :
    c = ∞ ∨ d = ∞ := by
  by_contra! h
  have hd : Disj (pt m) ∞ c d := ⟨hx.ac,hx.ad,h.1.symm,h.2.symm⟩
  have hd' : Disj ∞ (pt n) c d := ⟨h.1.symm,h.2.symm,hx.bc,hx.bd⟩
  exact hx.nonzero (by
    rw [← cross_add_left _ ∞, cross_farey (adj_inf m).symm f hd,
        cross_farey (adj_inf n) f hd',add_zero])

lemma probe_separates (hg : g ∈ large) (hl : Label g)
    (hr : r ∈ GQ.int.range) (hc : color g (r • pt 0) = star)
    (hx : Crossing (probe g).a (probe g).b (r • ∞) (r • pt 0)) :
    r = 1 ∨ r = minus := by
  have f : Farey (r • ∞) (r • pt 0) := by
    obtain ⟨γ,rfl⟩ := hr
    simpa [pt_zero] using Farey.basic γ
  have he : r • (∞ : Cusp) = ∞ := by
    rcases hit_infty hx f with he | he
    · exact he
    · rw [he] at hc
      exact (color_adj hg (adj_inf 0) (hc.trans hl.2.symm)).elim
  obtain ⟨t, ht, ht'⟩ := upper_pt hr he
  refine ht' ?_
  rw [he,ht] at hx
  rw [ht] at hc
  have hd := (color_pt_eq hg t 0).mp (hc.trans hl.2.symm)
  obtain ⟨_,_,hm,hm',hn,hn'⟩ := hl.ends_ok hg
  have hne : cross (pt (ends g).1) (pt (ends g).2) ∞ (pt t) ≠ 0 := hx.nonzero
  rw [cross_integer] at hne
  split_ifs at hne <;> omega

end BSD.Modular.Auto.Cofree

end OAI.NumberTheory.BirchSwinnertonDyer
