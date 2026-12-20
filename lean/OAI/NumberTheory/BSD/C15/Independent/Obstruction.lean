module

public import OAI.NumberTheory.BSD.C15.Independent.Ladder
public import OAI.NumberTheory.BSD.C15.Independent.Focus
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI
import OAI.NumberTheory.BSD.C03.Lit.Budget
import OAI.NumberTheory.BSD.C13.CashRat

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C15.Independent

open Filter Mixed Horiz Lit AG FMat PK RankCircuits.EC ShaFiniteness Stage Obj HeckeWeil.AR
open scoped ComplexOrder HeckeWeil.AR.DualLen

/-- Threshold for R. -/
def threshold (X : Case) : ℝ :=
  1 + 40 * (2 * X.a + 25 * |(logSlack X.E).degree|)

theorem threshold_pos (X : Case) : 0 < threshold X := by
  unfold threshold; positivity

variable {X : Case} {A : AC} [A.Tensor] {currency : A.Coord ⊤}
variable (F : Kit X.E currency)
variable (R : ℝ) (c : Fin X.a → ℚ) (P : Fin X.a → ShaFiniteness.Algebraic X.E)

/-- Lower price bound via a centered shape with residual d. -/
def Priced : Prop :=
  ∀ ⦃s t : Shape⦄ ⦃a p d⦄, s.Center a p d → t.Good →
    s.Same t → s.w ≤ t.w →
    ∀ ⦃D⦄, (F.obj t).DGood D → energy X d * len D ≤ (F.obj t).fee D

structure Sample where
  N : ℕ
  pos : 0 < N
  m : Fin X.a → ℕ
  lo : ∀ i, N < m i
  B : (F.obj (base X c m)).DCut
  good : (F.obj (base X c m)).DGood B
  len_pos : 0 < len B
  fee : (F.obj (base X c m)).fee B ≤ (2 * X.a * N * R) * len B
  T : Test (S X)
  support (i) (k : Weier) :
    T.Kill (k.weight (z X i)) (k.testAt X.E (z X i) (P i)) 2
  kill {w d f r} (h : Shape.Step w (base X c m) (r • d))
    (hf : (S X).Sec d f) (hr : 0 < r) :
    T.Kill d f r ↔ B ≤ (F.mul w (base X c m) (Lit.power f r)).dker

variable {F R c P}
variable {x : MarkRow}

section Row
private structure Usable (X : Case) (x : MarkRow) : Prop where
  ag : AGRow false .E x
  good : GoodRowIn (markers X) .E x

variable {a : Width} {r : ℚ} {f : MarkVal}

private theorem width (hf : (S X).Sec a f) (r : ℚ) :
    GoodWidthIn (markers X) (r • a) := by
  have hd := (coords_frame X).unif_z.2
  exact GoodWidthIn.qsmul
    ⟨hd.goodWidth hf.raw.toRatBlock hf.raw.herm hf.scope.1, hf.scope⟩ hd r

private theorem payable [OKAPI] [SectionsAPI] (hf : (S X).Sec a f) (hr : 0 < r) :
    OKAt X.E none (r • a) (Lit.power f r) :=
  okAt_power hf.raw hf.mem hr.le (by simp)

variable [MarkAPI]

private theorem thetaSec (h : Usable X x) :
    (S X).Sec (2 • outer x) (rowZ X.E .E x ^ 2) :=
  (rowZ_sec h.ag h.good).pow 2

private theorem xSec (h : Usable X x) :
    (S X).Sec (2 • outer x) (rowX X.E .E x) :=
  secPK_none (thetaSec h).raw (thetaSec h).scope (thetaSec h).nonneg (rowX_mem X.E h.ag)

variable [OKAPI] [ToSAPI] [ToSSupAPI] [ToSDefinedAPI]

private theorem factor (h : Usable X x) (hr : 0 < r) :
    Factor X.E (r • (2:ℕ) • outer x) (Lit.power (rowZ X.E .E x ^ 2) r)
      (Lit.power (rowX X.E .E x) r) (charge X.E (2*r)) := by
  rw [show r • (2:ℕ) • outer x = (2*r) • outer x by module]
  exact factor_row X.E h.good.1 h.ag hr rfl

private theorem detect [SectionsAPI] (F : Kit X.E currency)
    {y z : Shape} (h : Usable X x) (hr : 0 < r)
    (hs : y.Step z (r • (2:ℕ) • outer x))
    (hw : (z.dec ((5:ℚ) • r • (2:ℕ) • outer x)).Good) :
    (F.mul y z (Lit.power (rowZ X.E .E x ^ 2) r)).dker ⊓
    (F.mul y z (Lit.power (rowX X.E .E x) r)).dker ≤ ⊥ := by
  have hg : F.Regular A.genPoint none := fun _ _ _ _ _ _ => AC.Point.gen_regular ..
  have := F.detect hg hs hw (payable (thetaSec h) hr) (payable (xSec h) hr)
    (by simp) (factor h hr)
  simpa only [Kit.mulAt, AC.Point.gen_rhom] using this

end Row

namespace Sample
variable (L : Sample F R c P) {a b : Width} {f g : MarkVal} {r : ℚ}

private abbrev shape := base X c L.m

private theorem step_dec (hd : GoodWidthIn (markers X) a) :
    (L.shape.dec a).Step L.shape a :=
  .dec (base_valid ..) (by rwa [shape, base_z])

section Cancellation

variable [SectionsAPI] [OKAPI]

private theorem forward {y z : Shape} (hf : (S X).Sec a f) (hg : (S X).Sec b g)
    (h : z.Step L.shape (r • a)) (h' : y.Step z (r • b))
    (hk : L.T.Kill (a+b) (f*g) r) :
    (F.mul z L.shape (Lit.power f r)).dmap L.B ≤ (F.mul y z (Lit.power g r)).dker := by
  have hs : y.Step L.shape (r • (a+b)) := by
    rw [smul_add, add_comm]
    exact h'.trans h
  rw [Hom.dmap_le_iff_le_dcomap, Hom.dker, ← Hom.comp_dcomap,
    F.comp h' h (payable hg hk.pos) (payable hf hk.pos), mul_comm, ← Lit.mul_power]
  exact (L.kill hs (hf.mul hg) hk.pos).mp hk

variable [MarkAPI] [ToSAPI] [ToSSupAPI] [ToSDefinedAPI]

private theorem cancel (hf : (S X).Sec a f) (hx : Usable X x)
    (hz : L.T.Kill (a + 2 • outer x) (f * rowZ X.E .E x ^ 2) r)
    (hy : L.T.Kill (a + 2 • outer x) (f * rowX X.E .E x) r)
    (hw : (L.shape.dec (r • a + (5:ℚ) • r • (2:ℕ) • outer x)).Good) :
    L.T.Kill a f r := by
  rw [← Shape.dec_dec] at hw
  have h := L.step_dec (width hf r)
  have h' := Shape.Step.dec h.left
    (by rw [Shape.dec_z, shape, base_z]; exact width (thetaSec hx) r)
  rw [L.kill h hf hz.pos, ← Hom.dmap_eq_bot]
  refine le_bot_iff.mp (le_trans ?_ (detect F hx hz.pos h' hw))
  exact le_inf (L.forward hf (thetaSec hx) h h' hz)
    (L.forward hf (xSec hx) h h' hy)

end Cancellation

variable {v : Fin X.a → ℤ}

private theorem delta_step :
    L.shape.Step (L.shape.inc (delta X v L.N)) (delta X v L.N) :=
  .inc (base_valid ..) (by rw [shape,base_z]; exact delta_good ..)

private theorem rel_usable : Usable X (relation X v) :=
  ⟨relation_ag .., relation_good ..⟩

private theorem climb [SectionsAPI] [OKAPI] [MarkAPI] [ToSAPI] [ToSSupAPI] [ToSDefinedAPI]
    (hv : v ≠ 0)
    (hk : L.T.Kill (outer (relation X v)) (rowZ X.E .E (relation X v)) (size v L.N)) :
    ∃ D, (F.obj (L.shape.inc (delta X v L.N))).DGood D ∧ len D = len L.B ∧
      (F.obj (L.shape.inc (delta X v L.N))).fee D ≤
        (charge X.E (size v L.N)).degree * len L.B + (F.obj L.shape).fee L.B := by
  let x := relation X v
  let r := size v L.N / 2
  have hr : 0 < r := half_pos hk.pos
  have e : 2*r = size v L.N := mul_div_cancel₀ _ (by decide)
  have eq : r • (2:ℕ) • outer x = delta X v L.N := by
    change _ = size v L.N • outer x
    rw [← e]
    module
  have hk' : L.T.Kill (2 • outer x) (rowZ X.E .E x ^ 2) r :=
    (show L.T.Kill _ _ (↑(2:ℕ) * r) by rw [Nat.cast_ofNat,e]; exact hk).pow
  have hx : Usable X x := rel_usable
  have h := L.step_dec (width (thetaSec hx) r)
  have hf := factor hx hr
  rw [e] at hf
  refine F.lift h ?_ ?_ ?_ (payable (thetaSec hx) hr) (payable (xSec hx) hr) hf
    L.good ((L.kill h (thetaSec hx) hr).mp hk')
  · rw [eq]; exact L.delta_step
  · rw [eq]; exact base_room _ _ _ _ _ hv L.pos L.lo
  · rw [eq]; exact delta_nonneg _ _ _ hv L.pos

private theorem too_big (hv : v ≠ 0) (hr : threshold X ≤ R) :
    (charge X.E (size v L.N)).degree + 2 * X.a * L.N * R < L.N * R^2 / 40 := by
  rw [charge, Budget.degree_smul]
  have hm : 1 ≤ mag v := mag_pos hv
  have hs : size v L.N ≤ L.N := by
    rw [size]
    cash only [hm, L.pos]
  let D := (logSlack X.E).degree
  have hq : 0 ≤ 2*(X.a:ℝ) + 25*|D| := by positivity
  change 1 + 40 * (2*(X.a:ℝ) + 25*|D|) ≤ R at hr
  have hr' : 1 ≤ R := by linarith only [hr,hq]
  have hs0 : 0 < (size v L.N : ℝ) := by exact_mod_cast size_pos hv L.pos
  calc
    _ ≤ 25 * (L.N*R) * |D| + 2 * X.a * L.N * R :=
      add_le_add ((mul_le_mul_of_nonneg_left (le_abs_self D) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((show (size v L.N : ℝ) ≤ L.N by exact_mod_cast hs).trans
            (le_mul_of_one_le_right (by positivity) hr')) (by norm_num)) (abs_nonneg D))) le_rfl
    _ = (2*X.a + 25*|D|) * (L.N*R) := by ring
    _ < R / 40 * (L.N*R) := mul_lt_mul_of_pos_right (by linarith only [hr])
      (mul_pos (by exact_mod_cast L.pos) (one_pos.trans_le hr'))
    _ = _ := by ring

variable [SectionsAPI] [OKAPI] [MarkAPI] [ToSAPI] [ToSSupAPI] [ToSDefinedAPI]

private theorem obstruct (hv : v ≠ 0) (hp : Priced F) (hr : threshold X ≤ R)
    (hc : ∀ i, R ≤ |(c i : ℝ)|)
    (hk : L.T.Kill (outer (relation X v)) (rowZ X.E .E (relation X v)) (size v L.N)) :
    False := by
  obtain ⟨D,hd,hld,hfd⟩ := L.climb hv hk
  have hm (i) : 0 < L.m i := L.pos.trans (L.lo i)
  obtain ⟨_,_,hl⟩ := low_center X c L.m v L.N hm
  have hy := (L.delta_step (v := v)).toDiff.good (base_good _ _ _ hm)
    (delta_nonneg _ _ _ hv L.pos)
  have he := hp hl hy (low_same ..) (compare_low _ _ _ _ _ hv L.pos L.lo) hd
  rw [hld] at he
  have hr0 := (threshold_pos X).le.trans hr
  exact ((he.trans hfd).trans (add_le_add le_rfl L.fee)).not_gt (by
    rw [← add_mul]
    exact mul_lt_mul_of_pos_right ((L.too_big hv hr).trans_le
      (energy_lower _ _ _ _ hv L.pos hr0 hc)) L.len_pos)

variable (l : Filter (Sample F R c P)) [l.NeBot]

private theorem cancels (ht : Tendsto N l atTop) : Cancels (Test.filtered l T) := by
  intro x ha hg a f hf h
  have hx : Usable X x := ⟨ha,hg⟩
  obtain ⟨r₁,hz⟩ := h _ (thetaSec hx)
  obtain ⟨r₂,hy⟩ := h _ (xSec hx)
  let r := max r₁ r₂
  refine ⟨r, ?_⟩
  have hw := ht.eventually (base_grows X c
    ((width hf r).add ((width (thetaSec hx) r).qsmul (coords_frame X).unif_z.2 5)))
  filter_upwards [hw, hz, hy] with L hw hz hy
  exact L.cancel hf hx (hz.mono (le_max_left ..)) (hy.mono (le_max_right ..)) (hw L.m L.lo)

variable [EncodeAPI] [Curve.CoordAPI] [Curve.PtAPI]

private theorem independence (hp : Priced F) (hr : threshold X ≤ R)
    (hc : ∀ i, R ≤ |(c i : ℝ)|)
    (ht : Tendsto N l atTop)
    (h : ∑ i, v i • P i = 0) : v = 0 := by
  by_contra hv
  have hs : Supported (Test.filtered l T) P :=
    fun i k => ⟨2, Eventually.of_forall fun L => L.support i k⟩
  obtain ⟨r,hk⟩ := relation_vanishes v (cancels l ht) hs h
  obtain ⟨L,hle,hk⟩ := (((tendsto_size hv).comp ht |>.eventually (eventually_ge_atTop r)).and hk).exists
  exact L.obstruct hv hp hr hc (hk.mono hle)

end Sample

variable [SectionsAPI] [OKAPI] [MarkAPI] [ToSAPI] [ToSSupAPI] [ToSDefinedAPI]
  [EncodeAPI] [Curve.CoordAPI] [Curve.PtAPI]

/-- Simultaneous samples obstruct any relation. -/
theorem independence (hp : Priced F) (hr : threshold X ≤ R)
    (hc : ∀ i, R ≤ |(c i : ℝ)|)
    (hs : ∃ᶠ N in atTop, ∃ L : Sample F R c P, L.N = N)
    {v : Fin X.a → ℤ} (h : ∑ i, v i • (P i : Pt) = 0) :
    v = 0 := by
  let l : Filter (Sample F R c P) := comap Sample.N atTop
  have : l.NeBot := by
    apply comap_neBot_iff.mpr
    intro t ht
    obtain ⟨N,⟨L,rfl⟩,hL⟩ := (hs.and_eventually ht).exists
    exact ⟨L,hL⟩
  apply Sample.independence l hp hr hc tendsto_comap
  exact Subtype.ext (by simpa)

end OAI.NumberTheory.BSD.C15.Independent
