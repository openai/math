module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Grid.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Complete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Mass

/-!
# Criterion for strictness by testing short intervals, and inversion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM BSD.P3.Radial Filter
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  {X : C} {G : Grid (End X)}

open LinearMap

namespace Geometry
omit [Length.Complete C]
variable (D : Geometry Unit X) {s t b : ℝ} {M : LM Unit (End X)} {x : Series Unit X}

abbrev intervalCut (s t : ℝ) := D.cut (slab total s t)

/-- Representatives for interval subquotient. -/
def interval (s t : ℝ) := LinearMap.range (D.intervalCut s t).act

private lemma mem : x ∈ D.interval s t ↔ ∀ᶠ z in D.supp x, total z ∈ Set.Ico s t := by
  simp [interval, intervalCut, D.mem_cut_range]

private lemma slab_rect (s t : ℝ) :
    slab total s t = rect (fun _ : Unit => s) (fun _ => t) := by
  ext; simp [total_apply]
  exact ⟨fun h _ => h, fun h => h ()⟩

private lemma nice (hst : s ≤ t) :
    Nice C (D.interval s t) ∧ Comb.mass C (D.interval s t) = D.density * (t - s) := by
  have h : RankEq (D.intervalCut s t).act (D.density * (t - s)) := by
    simpa [intervalCut, slab_rect] using
      D.rank_rect_of_le (a := fun _ => s) (b := fun _ => t) (fun _ => hst)
  exact ⟨h.nice, h.eq⟩

private lemma cut_depth (s t x) : D.Depth ((D.intervalCut s t).act x) s :=
  (D.cut_slab _ _ _ _).mono (fun _ => And.left)

/-- Quotient identification. -/
private lemma vanishes (hx : D.Depth x s) :
    (D.intervalCut s t).act x = 0 ↔ D.Depth x t := by
  rw [intervalCut, ← D.outside]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (h.and hx).mono (fun _ he => not_lt.mp fun hz => he.1 (mem_slab.mpr ⟨he.2, hz⟩))
  · exact h.eventually.mono (fun _ ht he => (mem_slab.mp he).2.not_ge ht)

private lemma depth_diff (hx : D.Depth x s) (t) :
    D.Depth (x - (D.intervalCut s t).act x) t := by
  rw [← D.vanishes (hx.sub (D.cut_depth _ _ _)), map_sub, ← LM.act_mul, intervalCut, D.cut_idem,
    sub_self]

private theorem shift (h : D.Raises M total b) (hx : D.Depth x s) :
    D.Depth (M.act x) (s + b) := D.raises_iff.mp h s x hx

/-- For matrix shifting by b, this is its induced map on intervals. -/
def stepMap (M : LM Unit (End X)) (b s t : ℝ) :
    D.interval s t →ₗ[R C] D.interval (s + b) (t + b) :=
  (D.intervalCut _ _).act.rangeRestrict ∘ₗ M.act ∘ₗ (D.interval s t).subtype

lemma bijective_stepMap (h : D.Raises M total b) (hst : s ≤ t)
    (test : ∀ x, (∀ᶠ z in D.supp x, total z ∈ Set.Ico s t) →
      D.Depth (M.act x) (t + b) → ∀ ε, 0 < ε → D.Depth x (t - ε)) :
    Function.Bijective (D.stepMap M b s t) := by
  let f := D.stepMap M b s t
  obtain ⟨n₁, m₁⟩ := D.nice hst
  obtain ⟨n₂, m₂⟩ := D.nice (add_le_add_left hst b)
  suffices hf : Function.Injective f from
    ⟨hf, n₁.surjective n₂ f hf (by rw [m₁, m₂, add_sub_add_right_eq_sub])⟩
  have nk := n₁.ker n₂ f
  rw [← ker_eq_bot, ← nk.eq_bot]
  apply le_antisymm _ mass_nonneg

  -- Confine the kernel to the last ε.
  suffices small : ∀ ε, 0 < ε → Comb.mass C f.ker ≤ D.density * ε by
    have lim : Tendsto (fun ε => D.density * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have r : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := D.density)).mul r
    exact ge_of_tendsto lim (mem_of_superset self_mem_nhdsWithin small)
  intro ε he
  obtain ⟨n₃, m₃⟩ := D.nice (show t - ε ≤ t by linarith)
  rw [sub_sub_cancel] at m₃
  rw [← m₃]
  refine nk.le_injective n₃
    (((D.interval s t).subtype ∘ₗ f.ker.subtype).codRestrict _ ?_)
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun y : D.interval (t - ε) t => y.val) e)))
  rintro ⟨⟨x, hx⟩, hf⟩
  have xs := D.mem.mp hx
  have hd : D.Depth x s := xs.mono (fun _ => And.left)
  have hmx := (D.vanishes (D.shift h hd)).mp (congrArg Subtype.val (mem_ker.mp hf))
  exact D.mem.mpr ((xs.and (test x xs hmx ε he)).mono fun _ hz => ⟨hz.2, hz.1.2⟩)

private lemma stricter (h : D.Raises M total b) (hst : s ≤ t)
    (hi : Function.Injective (D.stepMap M b s t))
    (hx : D.Depth x s) (hm : D.Depth (M.act x) (t + b)) : D.Depth x t := by
  let x' : D.interval s t := (D.intervalCut s t).act.rangeRestrict x
  have e : D.Depth (M.act x') (t + b) := by
    have r := hm.sub (D.shift h (D.depth_diff hx t))
    rw [map_sub, sub_sub_cancel] at r
    exact r
  have zero : x' = 0 := by
    apply hi
    rw [map_zero]
    exact Subtype.ext ((D.vanishes (e.mono (by gcongr))).mpr e)
  exact (D.vanishes hx).mp (congrArg Subtype.val zero)

/-- Strictness by short intervals and triangularity. -/
theorem strict_of_injective (h : D.Raises M total b) {δ : ℝ} (hp : 0 < δ)
    (hi : ∀ s t, s < t → t ≤ s + δ → Function.Injective (D.stepMap M b s t)) :
    ∀ x t, D.Depth (M.act x) (t + b) ↔ D.Depth x t := by
  refine fun x t => ⟨fun hm => ?_, D.shift h⟩
  obtain ⟨s, hx⟩ := D.exists_depth x
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - s) / δ)
  rw [div_lt_iff₀ hp] at hn
  induction n generalizing t with
  | zero => exact hx.mono (by simp at hn; linarith)
  | succ n ih =>
    have ht : t - δ < t := by linarith
    refine D.stricter h ht.le (hi _ _ ht (by linarith)) (ih _ (hm.mono (by gcongr)) ?_) hm
    push_cast at hn
    linarith

/-! ## Inversion -/

/-- With strictness, solve on prefixes of any length. -/
private lemma approx
    (strict : ∀ x t, D.Depth (M.act x) (t + b) ↔ D.Depth x t) (y : Series Unit X) (t : ℝ) :
    ∃ x, D.Depth (y - M.act x) (t + b) := by
  have h : D.Raises M total b := D.raises_iff.mpr fun _ _ => (strict _ _).mpr
  obtain ⟨s, hst, hy⟩ : ∃ s ≤ t, D.Depth y (s + b) := by
    obtain ⟨r, hr⟩ := D.exists_depth y
    exact ⟨min (r - b) t, min_le_right _ _, hr.mono (by linarith [min_le_left (r - b) t])⟩
  have f := D.bijective_stepMap h hst (fun _ _ hm _ he => ((strict _ _).mp hm).mono (by linarith))
  obtain ⟨⟨x, hx⟩, e⟩ := f.2 ((D.intervalCut _ _).act.rangeRestrict y)
  have hd : D.Depth x s := (D.mem.mp hx).mono (fun _ => And.left)
  refine ⟨x, (D.vanishes (hy.sub (D.shift h hd))).mp ?_⟩
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val e.symm

private lemma bijective
    (strict : ∀ x t, D.Depth (M.act x) (t + b) ↔ D.Depth x t) : Function.Bijective M.act := by
  constructor
  · intro x y e
    exact sub_eq_zero.mp (D.zero_of_depth fun t => (strict _ _).mp (by simp [e]))
  intro y
  choose x hx using D.approx strict y
  obtain ⟨v, hv⟩ := D.complete_unary x (fun s t hst => (strict _ _).mp (by
    rw [map_sub]
    simpa using (hx s).sub ((hx t).mono (by gcongr))))
  refine ⟨v, sub_eq_zero.mp (D.zero_of_depth fun t => ?_)⟩
  have e := ((strict _ _).mpr (hv (t - b))).sub (hx (t - b))
  simpa using e

private lemma inverse
    (strict : ∀ x t, D.Depth (M.act x) (t + b) ↔ D.Depth x t) :
    ∃ N, M * N = 1 ∧ N * M = 1 ∧ D.Raises N total (-b) := by
  let f := LinearEquiv.ofBijective M.act (D.bijective strict)
  have left (x) : M.act (f.symm.toLinearMap x) = x := f.apply_symm_apply x
  obtain ⟨N, e, r⟩ := D.exists_lm_unary (f := f.symm.toLinearMap) (-b)
    (fun t x hx => (strict _ _).mp (by simpa only [left, neg_add_cancel_right]))
  refine ⟨N, LM.act_ext fun x => ?_, LM.act_ext fun x => ?_, r⟩
  · rw [LM.act_mul, LM.act_one, e, left]
  · rw [LM.act_mul, LM.act_one, e]
    exact f.symm_apply_apply x

/-! ## Inverse support -/

private lemma pair {N : LM Unit (End X)} {p q : ℝ} (h : D.Raises M total b)
    (k : D.Raises N total (-b)) (inv : M * N = 1) (sp : s + b = p) (tq : t + b = q)
    (st : s ≤ t) :
    D.intervalCut p q * M * D.intervalCut s t *
      (D.intervalCut s t * N * D.intervalCut p q) =
    D.intervalCut p q := by
  subst p q
  let P := D.intervalCut s t
  let Q := D.intervalCut (s + b) (t + b)
  change Q * M * P * (P * N * Q) = Q
  have pi : P * P = P := D.cut_idem _
  have qi : Q * Q = Q := D.cut_idem _
  rw [mul_assoc P N, mul_assoc (_ * M), ← mul_assoc P, pi]
  apply LM.act_ext
  intro x
  let y := N.act (Q.act x)
  have d : D.Depth y s := by
    simpa only [add_neg_cancel_right] using D.shift k (D.cut_depth (s + b) (t + b) x)
  have e := D.shift h (D.depth_diff d t)
  have e' : Q.act (M.act (y - P.act y)) = 0 :=
    (D.vanishes (e.mono (by gcongr))).mpr e
  unfold y at e'
  rw [map_sub, ← LM.act_mul M N, inv, LM.act_one, map_sub, ← LM.act_mul Q Q, qi, sub_eq_zero] at e'
  simpa only [LM.act_mul] using e'.symm

private lemma box_mul {A : Type*} [Ring A] {S : Finset (Cell Unit)}
    (m n : LM Unit A) (h : LM.crop S * n = n) :
    m.box S S * n.box S S = (m * n).box S S := by
  ext i j
  rw [Matrix.mul_apply, LM.box_apply, LM.entry_mul, finsum_eq_sum_of_support_subset _ (s := S)]
  · exact S.sum_attach (fun k => m.entry i k * n.entry k j)
  · intro k hk
    contrapose! hk
    rw [Function.mem_support, ← h, LM.entry_crop_mul, _root_.ite_eq_right hk, mul_zero]
    simp

private lemma box_sealed {A : Type*} [Ring A] {B : Subring A} (hB : Sealed B)
    {S : Finset (Cell Unit)} {x y} (hx : x ∈ S) (hy : y ∈ S)
    (m n : LM Unit A) (cm : LM.crop S * m = m) (cn : LM.crop S * n = n)
    (hm : m * n * m = m) (hn : n * m * n = n)
    (ms : ∀ x y, m.entry x y ∈ B)
    (mn : ∀ x y, (m * n).entry x y ∈ B)
    (nm : ∀ x y, (n * m).entry x y ∈ B) :
    n.entry x y ∈ B := by
  refine hB (m.box S S) (n.box S S) ?_ ?_ (fun _ _ => ms _ _) ?_ ?_ ⟨x, hx⟩ ⟨y, hy⟩
  · rw [box_mul _ _ cn, box_mul _ _ cm, hm]
  · rw [box_mul _ _ cm, box_mul _ _ cn, hn]
  · rw [box_mul _ _ cn]; exact fun _ _ => mn _ _
  · rw [box_mul _ _ cm]; exact fun _ _ => nm _ _

private lemma crop_support {N : LM Unit (End X)} {B : Subring (End X)}
    (hB : Sealed B) (hcut : ∀ s t, s ≤ t → ∀ x y, (D.intervalCut s t).entry x y ∈ B)
    (h : D.Raises M total b) (k : D.Raises N total (-b))
    (ms : ∀ x y, M.entry x y ∈ B)
    (mn : M * N = 1) (nm : N * M = 1) (hst : s ≤ t) (x y) :
    ((D.intervalCut s t) * N * D.intervalCut (s + b) (t + b)).entry x y ∈ B := by
  let P := D.intervalCut s t
  let Q := D.intervalCut (s + b) (t + b)
  have Pm := hcut s t hst
  have Qm := hcut _ _ (add_le_add_left hst b)
  have pi : P * P = P := D.cut_idem _
  have qi : Q * Q = Q := D.cut_idem _
  have xy : Q * M * P * (P * N * Q) = Q := D.pair h k mn rfl rfl hst
  have yx : P * N * Q * (Q * M * P) = P :=
    D.pair k (by simpa) nm (by simp) (by simp) (by gcongr)

  have bd (s t) : (slab (total : Form Unit) s t).Bdd := by rw [slab_rect]; exact bdd_rect _ _
  obtain ⟨T, hT⟩ := cells_finset D.pos (bd s t)
  obtain ⟨U, hU⟩ := cells_finset D.pos (bd (s + b) (t + b))
  let S := insert x <| insert y (T ∪ U)
  have cp : LM.crop S * P = P := D.crop_cut (hT.trans (by simp [S]; grind))
  have cq : LM.crop S * Q = Q := D.crop_cut (hU.trans (by simp [S]; grind))

  refine box_sealed (S := S) hB (by simp [S]) (by simp [S])
    (Q * M * P) (P * N * Q) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← mul_assoc, ← mul_assoc, cq]
  · rw [← mul_assoc, ← mul_assoc, cp]
  · rw [xy, ← mul_assoc, ← mul_assoc, qi]
  · rw [yx, ← mul_assoc, ← mul_assoc, pi]
  · have hp : P.Diagonal := D.cut_diagonal _
    have hq : Q.Diagonal := D.cut_diagonal _
    intro i j
    rw [hp.entry_mul, hq.mul_entry]
    exact B.mul_mem (B.mul_mem (Qm ..) (ms ..)) (Pm ..)
  · rw [xy]; exact Qm
  · rw [yx]; exact Pm

private lemma covers {x} (h : cell D.c x ≤ slab total s t) :
    (D.intervalCut s t).entry x x = 1 := by
  rw [intervalCut, D.entry_cut, _root_.ite_eq_left rfl, ← D.proj_local, inf_eq_right.mpr h, D.proj_cell,
    _root_.ite_eq_left rfl]

theorem inverse_sealed {B : Subring (End X)}
    (hB : Sealed B) (hcut : ∀ s t, s ≤ t → ∀ x y, (D.intervalCut s t).entry x y ∈ B)
    (ms : ∀ x y, M.entry x y ∈ B)
    (strict : ∀ x t, D.Depth (M.act x) (t + b) ↔ D.Depth x t) :
    ∃ N, M * N = 1 ∧ N * M = 1 ∧ (∀ x y, N.entry x y ∈ B) ∧ D.Raises N total (-b) := by
  obtain ⟨N, mn, nm, k⟩ := D.inverse strict
  have h : D.Raises M total b := D.raises_iff.mpr fun _ _ => (strict _ _).mpr
  refine ⟨N, mn, nm, fun x y => ?_, k⟩
  obtain ⟨sx, tx, hx⟩ := (bdd_cell D.c x).form total
  obtain ⟨sy, ty, hy⟩ := (bdd_cell D.c y).form total
  let s := min sx (sy - b)
  let t := max s (max tx (ty - b))
  have ht : max tx (ty - b) ≤ t := le_max_right ..
  have one : cell D.c x ≤ slab total s t := fun z hz =>
    mem_slab.mpr ⟨(min_le_left ..).trans (hx z hz).1,
      (hx z hz).2.trans_le ((le_max_left ..).trans ht)⟩
  have two : cell D.c y ≤ slab total (s + b) (t + b) := fun z hz =>
    mem_slab.mpr ⟨(le_sub_iff_add_le.mp (min_le_right ..)).trans (hy z hz).1,
      (hy z hz).2.trans_le (sub_le_iff_le_add.mp ((le_max_right ..).trans ht))⟩

  have r := D.crop_support hB hcut h k ms mn nm (show s ≤ t from le_max_left ..) x y
  have dg (s t) : (D.intervalCut s t).Diagonal := D.cut_diagonal _
  rwa [(dg _ _).entry_mul, (dg _ _).mul_entry, D.covers one, D.covers two, one_mul, mul_one] at r

end Geometry

namespace Grid

lemma strict_of_short {i : G.Chart} {M b} (h : G.Shift i M b) {δ : ℝ} (hp : 0 < δ)
    (test : ∀ s t, s < t → t ≤ s + δ → ∀ x,
      (∀ᶠ z in (G.line i).geo.supp x, z () ∈ Set.Ico s t) →
      (G.line i).geo.Depth (M.act x) (t + b) →
      ∀ ε, 0 < ε → (G.line i).geo.Depth x (t - ε)) :
    ∀ x t, (G.line i).geo.Depth (M.act x) (t + b) ↔ (G.line i).geo.Depth x t := by
  refine (G.line i).geo.strict_of_injective (shift_iff_raises.mp h) hp (fun s t hst ht =>
    ((G.line i).geo.bijective_stepMap (shift_iff_raises.mp h) hst.le ?_).1)
  rw [total_unit]
  exact test s t hst ht

/--
Suppose a unary matrix shifts step t into step t+b for all t, and this is strict:
the same description of preimages holds (the preimage of step t+b is step t).

Then the matrix is invertible, with inverse shifting by -b. If the original matrix
is supported on P (reservoir support, including the axis), so is its inverse.
-/
theorem exists_inverse {i : G.Chart} {M : LM Unit (End X)} {b : ℝ} {P : Finset G.Axis}
    (hi : i.1 ∈ P) (support : ∀ x y, M.entry x y ∈ G.bank P)
    (strict : ∀ x t, (G.line i).geo.Depth (M.act x) (t + b) ↔ (G.line i).geo.Depth x t) :
    ∃ N, M * N = 1 ∧ N * M = 1 ∧ (∀ x y, N.entry x y ∈ G.bank P) ∧ G.Shift i N (-b) := by
  have mh (t x y) : (G.highLine i t).entry x y ∈ G.bank P := by
    rw [highLine, LM.entry_diagonal]
    split
    · exact G.reg_le_bank _ (G.mono (Finset.singleton_subset_iff.mpr hi) (G.high_mem ..))
    · exact (G.bank P).zero_mem
  simp only [shift_iff_raises]
  refine (G.line i).geo.inverse_sealed (G.sealed_bank P) ?_ support strict
  intro s t hst x y
  rw [Geometry.intervalCut, Geometry.slab_sub _ _ hst, ← highLine_eq, ← highLine_eq,
    LM.entry_sub]
  exact (G.bank P).sub_mem (mh _ _ _) (mh _ _ _)

end Grid
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
