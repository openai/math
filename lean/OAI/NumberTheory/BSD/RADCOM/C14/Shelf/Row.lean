module

public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Site

/-! Sector test bounds on a subload. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
open Sheet Atlas Crash OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Addr

variable {W : Coh} [W.Metric] {R ι κ : Type} [AddCommGroup R] [Fintype R]
  [Fintype ι] [Fintype κ]
variable [W.Strict] [BackAPI]
variable {M : Type 1} [RankLat M] {p : Param} {L : Lodge W R}
  {v : W.Place} {t : Torch W R ι κ} {ρ err : ℝ}
  (b : Board M p L v t ρ err)


open OAI.NumberTheory.ShaFiniteness.Edge Arena

def root (c d : Load) (r : R) := cadd (b.tag c r) (b.gen d)
abbrev endpt (c d : Load) (r : R) (i : ι) := run (b.hit d.s i) (b.tag c r)
abbrev moved (c d : Load) (r : R) (i : ι) := run (b.hit d.s i) (b.root c d r)

structure Tests (c d : Load) (r : R) (a : ℝ) : Prop where
  motion (i) : dist (b.root c d r) (b.moved c d r i)^2 ≤ tol p ^ 2 * d.v
  body (i) : Bnd (dil a (b.root c d r)) (dil a (b.endpt c d r i))
    (bodyTemp p) (bodyRate p * (a^2 * d.v))
  drop (i k) : t.code r i = t.code r k →
    Bnd (dil a (b.endpt c d r i)) (dil a (b.endpt c d r k))
      (dropTemp p) (dropTemp p * (a^2 * d.v))

variable {c d : Load}

theorem root_mean (c d r) : len (b.root c d r) = 0 := by
  rw [root, len_cadd, tag_mean, gen_mean, add_zero]

theorem gen_zone (sub : d.Sub c) : b.blk.On (zone c.s) (b.gen d) :=
  (b.gen_on d).mono ((fresh_sub _).trans (zone_mono sub.subset))

theorem root_on (sub : d.Sub c) (r) : b.blk.On (zone c.s) (b.root c d r) :=
  (b.tag_on _ _).cadd (b.gen_zone sub)

theorem moved_on (sub : d.Sub c) (r i) : b.blk.On (zone c.s) (b.moved c d r i) :=
  (b.hit_on (zone_mono sub.subset)).mpr (b.root_on sub _)

theorem endpt_on (sub : d.Sub c) (r i) : b.blk.On (zone c.s) (b.endpt c d r i) :=
  (b.hit_on (zone_mono sub.subset)).mpr (b.tag_on _ _)

variable {b} in
theorem Tests.add {c' d'} {r a}
    (h : b.Tests c d r a) (h' : b.Tests c' d' r a)
    (sub : d.Sub c) (sub' : d'.Sub c') (dj : Disjoint c.s c'.s) :
    b.Tests (c+c') (d+d') r a := by
  have zones := zone_disj (Finset.disjoint_coe.mpr dj)
  have dd := dj.mono sub.subset sub'.subset
  have sum_hit (i) {x y} (hx : b.blk.On (zone c.s) x) (hy : b.blk.On (zone c'.s) y) :
      run (b.hit (d+d').s i) (cadd x y) = cadd (run (b.hit d.s i) x) (run (b.hit d'.s i) y) := by
    rw [Load.add_s, b.hit_union dd, run_mul, run_cadd, run_cadd,
      b.hit_fix (zones.symm.mono_left (zone_mono sub'.subset)) hx,
      b.hit_fix (zones.mono_left (zone_mono sub.subset))
        ((b.hit_on (zone_mono sub'.subset)).mpr hy)]
  have root_eq : b.root (c+c') (d+d') r = cadd (b.root c d r) (b.root c' d' r) := by
    rw [root, b.tag_add dj, gen, b.gen_local.meld_add dd]
    exact b.blk.interchange zones (b.tag_on _ _) (b.tag_on _ _) (b.gen_zone sub) (b.gen_zone sub')
  have mov_eq (i) : b.moved (c+c') (d+d') r i =
      cadd (b.moved c d r i) (b.moved c' d' r i) := by
    rw [moved, root_eq, sum_hit i (b.root_on sub _) (b.root_on sub' _)]
  have end_eq (i) : b.endpt (c+c') (d+d') r i =
      cadd (b.endpt c d r i) (b.endpt c' d' r i) := by
    rw [endpt, b.tag_add dj, sum_hit i (b.tag_on _ _) (b.tag_on _ _)]
  constructor
  · intro i
    rw [root_eq, mov_eq, Load.v_add dd, mul_add,
      b.blk.dist_sq_add zones (b.root_on sub _) (b.root_on sub' _)
        (b.moved_on sub _ _) (b.moved_on sub' _ _) (by rw [moved, len_run])]
    exact add_le_add (h.motion _) (h'.motion _)
  · intro i
    rw [root_eq, end_eq, dil_cadd, dil_cadd, Load.v_add dd, mul_add, mul_add]
    exact (h.body _).indep_add (h'.body _) zones
      ((b.root_on sub _).dil _) ((b.endpt_on sub _ _).dil _)
      ((b.root_on sub' _).dil _) ((b.endpt_on sub' _ _).dil _)
  · intro i k e
    rw [end_eq, end_eq, dil_cadd, dil_cadd, Load.v_add dd, mul_add, mul_add]
    exact (h.drop _ _ e).indep_add (h'.drop _ _ e) zones
      ((b.endpt_on sub _ _).dil _) ((b.endpt_on sub _ _).dil _)
      ((b.endpt_on sub' _ _).dil _) ((b.endpt_on sub' _ _).dil _)

theorem tests_zero (c r a) : b.Tests c 0 r a := by
  constructor
  · simp [moved, hit_empty]
  · intro i
    simp only [root, gen, meld_zero, cadd_zero, endpt, Load.zero_s, hit_empty, run_one,
      Load.v_zero, mul_zero]
    exact Bnd.self b.blk.normalized (by money) _
  · intro i k _
    simp only [endpt, Load.zero_s, hit_empty, run_one, Load.v_zero, mul_zero]
    exact Bnd.self b.blk.normalized (by money) _

theorem tests_single (r) {j a} (ha : 0 ≤ a) (eq : c.s = {j})
    (site : b.SiteTests j (a * c.w j)) : b.Tests c c r a := by
  have pos := c.nonneg j
  have re : b.root c c r = dil (c.w j) (b.wick j r) := by
    rw [root, gen, b.tag_single eq, meld_single _ eq, wick, dil_cadd]
  have ee i : b.endpt c c r i = dil (c.w j) (b.tip j r i) := by
    rw [endpt, eq, hit_singleton, b.tag_single eq, run_dil, tip]
  constructor
  · intro i
    rw [moved, re, eq, hit_singleton, run_dil, dist_dil pos, mul_pow,
      c.v_single eq, mul_comm (tol p ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (b.site_motion j r i) _) (sq_nonneg _)
  · intro i
    rw [re, ee, c.v_single eq, ← mul_pow, dil_dil ha pos, dil_dil ha pos]
    exact site.body r i
  · intro i k e
    rw [ee, ee, c.v_single eq, ← mul_pow, dil_dil ha pos, dil_dil ha pos]
    exact site.drop r i k e

variable {b}

theorem Small.tests {η a} (sm : b.Small η) (r)
    (sub : d.Sub c) (ha : 0 ≤ a) (hw : ∀ j ∈ d.s, a * d.w j ≤ η) :
    b.Tests c d r a := by
  have active : b.Tests d d r a := by
    clear sub
    induction d using Load.meld_ind with
    | zero => exact b.tests_zero _ _ _
    | single d j e =>
      exact b.tests_single r ha e (sm j _ (mul_nonneg ha (d.nonneg j))
        (hw j (Load.mem_single e)))
    | add d d' dj ih jh =>
      have less {u : Load} (h : u.Sub (d+d')) (j) (m : j ∈ u.s) :
          a * u.w j ≤ η := by
        rw [h.eq m]
        exact hw _ (h.subset m)
      exact (ih (less (.left dj))).add (jh (less (.right dj))) (.refl _) (.refl _) dj
  obtain ⟨e, dj, rfl⟩ := sub.split
  simpa only [add_zero] using
    active.add (b.tests_zero e r a) (.refl _) ⟨by simp, by simp⟩ dj

omit [BackAPI] in
theorem code_cost (p : Param) (v x y : ℝ) (hv : v ≤ p.P^2000)
    (hx : x ≤ p.P / 2) (hy : y ≤ p.P^105) :
    bodyRate p * v + bodyTemp p * x + (dropTemp p * v + dropTemp p * y)
      ≤ v/2 + p.P := by
  have a : bodyTemp p * x ≤ p.P / 2 :=
    (mul_le_mul_of_nonneg_left hx (by money)).trans
      (mul_le_of_le_one_left (by money) (by
        unfold bodyTemp temp
        have : 0 ≤ dropTemp p := by money
        change 1 - 2 * dropTemp p - dropTemp p ≤ 1
        linarith))
  have b : dropTemp p * v ≤ p.P / 20 :=
    (mul_le_mul_of_nonneg_left hv (by money)).trans (by money)
  have c : dropTemp p * y ≤ p.P / 4 :=
    (mul_le_mul_of_nonneg_left hy (by money)).trans (by money)
  unfold bodyRate
  linear_combination a + 5*b + c

open Finset

theorem Tests.bound [Nonempty ι] [Nonempty κ] {a r} (h : b.Tests c d r a)
    (hv : a^2 * d.v ≤ p.P^2000) :
    Bnd (dil a (b.root c d r))
      (dil a (univ.sup' univ_nonempty (b.endpt c d r)))
      (temp p) (a^2 * d.v / 2 + p.P) := by
  let rep := Function.invFun (t.code r)
  let mid := univ.sup' univ_nonempty fun k => dil a (b.endpt c d r (rep k))
  have drop (i) : Bnd mid (dil a (b.endpt c d r i))
      (dropTemp p) (dropTemp p * (a^2 * d.v)) :=
    (h.drop (rep (t.code r i)) i (Function.invFun_eq ⟨i, rfl⟩)).mono_left
      (le_sup' (fun k => dil a (b.endpt c d r (rep k))) (mem_univ (t.code r i)))
  rw [apply_sup'_eq_sup'_comp _ _ (dil_sup _),
    show temp p = bodyTemp p + dropTemp p from (sub_add_cancel ..).symm]
  refine ((Bnd.union (fun k => h.body (rep k))).trans (Bnd.union drop)).weaken ?_
  simp only [Nat.card_eq_fintype_card]
  exact code_cost p _ _ _ hv b.torch.codes b.torch.card.2

variable (b)

theorem tag_dist (r) (c : Load) :
    dist (b.tag c r) 0^2 ≤ p.X^20 * c.v := by
  induction c using Load.meld_ind with
  | zero => simp [tag_zero]
  | single c j eq =>
    have cap := b.singleTag_cap j r
    have le : dist (b.singleTag j r) 0 ≤ 3 * p.L^2 := by
      refine (dist_triangle ..).trans ((add_le_add
        (dist_mono_right cap.1 cap.2) le_rfl).trans ?_)
      rw [← anchor_zero, dist_anchor, dist_anchor, b.blk.normalized, Real.sqrt_one,
        one_mul, one_mul, sub_zero, abs_of_nonpos (by nlinarith), abs_of_nonneg (sq_nonneg _)]
      exact le_of_eq (by ring)
    rw [b.tag_single eq, ← dil_zero (c.w j), dist_dil (c.nonneg _), mul_pow,
      c.v_single eq, mul_comm (p.X^20)]
    refine mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ dist_nonneg le 2).trans (by money)) (sq_nonneg _)
  | add c d dj ih jh =>
    rw [b.tag_add dj, ← cadd_zero (0 : F M),
      b.blk.dist_sq_add (zone_disj (disjoint_coe.mpr dj)) (b.tag_on c r) (b.tag_on d r)
        (b.blk.on_zero _) (b.blk.on_zero _) (by rw [tag_mean, len_zero]),
      Load.v_add dj, mul_add]
    exact add_le_add ih jh

end OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
