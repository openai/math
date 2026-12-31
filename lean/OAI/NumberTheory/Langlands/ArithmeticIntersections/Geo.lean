module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.RealizationCore
public import OAI.NumberTheory.Langlands.Search.Geo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Pavement.Cell
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.RealizationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Corners
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Score

/-!
# Initial band marker placements

The root spikes provide the geometry input for the lower Gaussian search.
-/

@[expose] public section
noncomputable section

/-! Cell restriction to smaller blocks. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Pavement.Valid
open Set

variable {ι S L : Type} [Fintype ι] [CompleteLattice L] [Ranked L] [CutOK L]
  {P : Pavement ι S L} {w : ℝ} (R : P.Valid w) {b c : Block}

include R

lemma between_cell (hb : b.Weak w) (hc : c.Weak w) (h : b ≤ c)
    {s t : ι → S} (hne : ∀ i, s i ≠ t i)
    {u v : ι → ℝ} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    P.rect b ⊓ (⨅ i, (P.jet c i (s i) (v i) ⊓ P.jet c i (t i) (1 - u i))) =
      P.cell b s t u v := by
  let p i (x : ℝ) := P.jet c i (s i) x
  let q i (x : ℝ) := P.jet c i (t i) (1 - x)
  have hlow {a d : ι → ℝ} (ha : a ∈ Icc 0 1) (hd : d ∈ Icc 0 1) :
      P.cell b s t a d ≤ P.rect b ⊓ (⨅ i, (p i (d i) ⊓ q i (a i))) :=
    inf_le_inf le_rfl (iInf_mono fun i => inf_le_inf
      (R.jet_mono hb hc h i _ (hd.1 i) le_rfl (hd.2 i))
      (R.jet_mono hb hc h i _ (sub_nonneg.mpr (ha.2 i)) le_rfl (sub_le_self _ (ha.1 i))))
  refine (eq_of_le_of_rk_ge (hlow hu hv) ?_).symm
  rw [R.rk_cell hb hne hu hv]
  refine (rk_box_of_corners _ p q (fun i _ hx _ hy hxy =>
    R.jet_mono hc hc le_rfl i _ hx.1 hxy hy.2) (fun i x hx =>
    R.jet_disjoint hc i (hne i) hx.1 (sub_nonneg.mpr hx.2) (by simp)) ?_ hu hv).le
  intro a d ha hd _
  rw [← R.rk_cell hb hne ha hd]
  exact rk_mono (hlow ha hd)

lemma between_tile (hb : b.Weak w) (hc : c.Weak w) (h : b ≤ c)
    (s : ι → S) {v : ι → ℝ} (hv : v ∈ Icc 0 1) :
    P.rect b ⊓ (⨅ i, P.jet c i (s i) (v i)) = P.tile b s v := by
  obtain ⟨t, ht⟩ := R.other s
  rw [← R.cell_zero hb s t, ← R.between_cell hb hc h ht
    (left_mem_Icc.mpr zero_le_one) hv]
  have hi (i : ι) : P.jet c i (s i) (v i) ≤ P.jet c i (t i) 1 :=
    (R.jet_mono hc hc le_rfl i _ (hv.1 i) (hv.2 i) le_rfl).trans
      (by rw [Pi.one_apply, R.jet_one hc, R.jet_one hc])
  simp only [Pi.zero_apply, sub_zero, inf_eq_left.mpr (hi _)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Pavement.Valid

/-! Initial placements; the bands for distinct labels are disjoint. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench

open Pave Search Set
open Search.Geo

variable {g n : ℕ} {w c : ℝ} {a b : Search.Lab g n 0}

def foot (w : ℝ) (a : Search.Lab g n 0) (x x' h : ℝ) : Block :=
  ⟨base g n a + x, x' - x, w * h⟩

def pad (w c : ℝ) (a : Search.Lab g n 0) : Block :=
  foot w a (-xMax n) (xMax n) (yMax n c)

lemma foot_band (x x' h : ℝ) :
    (foot w a x x' h).band = Ioc (base g n a + x) (base g n a + x') := by
  simp only [foot, Block.band]
  rw [add_assoc, add_sub_cancel]

lemma foot_le {x x' h y y' k : ℝ} (hw : 0 < w)
    (hxy : y ≤ x) (hxy' : x' ≤ y') (hk : h ≤ k) :
    foot w a x x' h ≤ foot w a y y' k := by
  refine ⟨?_, mul_le_mul_of_nonneg_left hk hw.le⟩
  rw [foot_band, foot_band]
  exact Ioc_subset_Ioc (by gcongr) (by gcongr)

lemma foot_le_pad {x x' h : ℝ} (hw : 0 < w) (hx : Search.Geo.RectOK n c x x' h) :
    foot w a x x' h ≤ pad w c a :=
  foot_le hw hx.left hx.right hx.top

lemma base_le : base g n a ≤ - (T g n : ℝ)^4 :=
  sub_le_self _ (by positivity)

lemma base_apart (hne : a ≠ b) : base g n a + 4 ≤ base g n b ∨
    base g n b + 4 ≤ base g n a := by
  have h := (Fintype.equivFin _).injective.ne hne
  rcases lt_or_gt_of_ne (mt Fin.ext h) with h' | h'
  · have h'' : ((Fintype.equivFin _ a).val : ℝ) + 1 ≤ (Fintype.equivFin _ b).val := by
      exact_mod_cast h'
    right; unfold base; linarith
  · have h'' : ((Fintype.equivFin _ b).val : ℝ) + 1 ≤ (Fintype.equivFin _ a).val := by
      exact_mod_cast h'
    left; unfold base; linarith

lemma pad_apart (hne : a ≠ b) :
    Disjoint (pad w c a).band (pad w c b).band := by
  have hone : 1 ≤ (N n : ℝ) := by exact_mod_cast N_pos n
  have hm : xMax n ≤ 1 := by simpa [xMax] using one_div_le_one_div_of_le zero_lt_one hone
  rw [pad, pad, foot_band, foot_band]
  rw [disjoint_left]
  rintro x ⟨hx, hx'⟩ ⟨hx'', hx'''⟩
  rcases base_apart hne with h | h <;> linarith

structure Small (n : ℕ) (c : ℝ) : Prop where
  x : xMax n ≤ 1 / 4
  y : yMax n c ≤ 1
  cpos : 0 < c

lemma Small.pad (hc : Small n c) (hw : 0 < w) :
    (Bench.pad w c a).Weak w := by
  have : 0 < N n := N_pos n
  have := hc.cpos
  have hx : 0 ≤ xMax n := by unfold xMax; positivity
  have hy : 0 ≤ yMax n c := by unfold yMax; positivity
  constructor <;> dsimp [Bench.pad, foot]
  · linarith
  · positivity
  · linarith [hc.x]
  · calc
      _ ≤ 1 * (w * 1) := by
        gcongr
        · linarith [hc.x]
        · exact hc.y
      _ = w := by ring

lemma Small.foot (hc : Small n c) (hw : 0 < w) {x x' h : ℝ}
    (hx : Search.Geo.RectOK n c x x' h) :
    (Bench.foot w a x x' h).Weak w :=
  (hc.pad hw).sub (sub_nonneg.mpr hx.le)
    (mul_nonneg hw.le hx.nonneg) (foot_le_pad hw hx)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench

/-! The toric and scalar band markers provide the payload geometry. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench

open Pave Search Set Search.Geo

variable {g n : ℕ} {S L : Type}

def geo (b : Bench g n S L) (w c : ℝ) : Search.Geo g n L where
  rect a x y h := b.P.rect (foot w a x y h)
  jet a i j t := b.P.jet (pad w c a) i (b.site i j) t
  opp a i s := b.P.jet (pad w c a) i (b.opp i) (1 - s)

variable {b : Bench g n S L} {w c : ℝ}

private lemma sum_area {α : Type} [Fintype α]
    (x y h : α → ℝ) (j : α × Θ n → Search.Lab g n 0)
    (hw : 0 < w) (hh : ∀ i, 0 ≤ h i)
    (hsum : ∑ i, charge n (x i) (y i) (h i) ≤ 1) :
    let f iz := foot w (j iz) (x iz.1) (y iz.1) (h iz.1)
    ∑ iz, (f iz).ℓ * (f iz).h ≤ w := by
  dsimp [foot]
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, charge n (x i) (y i) (h i) * w := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Finset.sum_const, Finset.card_univ, Θ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, charge]
      linarith only [mul_nonneg (hh i) hw.le]
    _ ≤ w := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hw.le hsum

variable [CompleteLattice L] [Ranked L] [CutOK L]

lemma Valid.geo (hb : b.Valid w) (hc : Small n c) : (b.geo w c).Valid c where
  rect_mono _ _ _ _ _ _ _ h k h1 h2 h3 := hb.mono (hc.foot hb.pos h) (hc.foot hb.pos k)
    (foot_le hb.pos h1 h2 h3)
  rect_adjacent a {x y z h} hxy hyz := by
    have hxz : Search.Geo.RectOK n c x z h :=
      ⟨hxy.left, hxy.le.trans hyz.le, hyz.right, hxy.nonneg, hxy.top⟩
    refine (hb.disjoint (hc.foot (a := a) hb.pos hxy)
      (hc.foot (a := a) hb.pos hyz) ?_ ?_).eq_bot
    · rw [foot_band, foot_band]
      exact Ioc_disjoint_Ioc_of_le le_rfl
    · convert (hc.foot (a := a) hb.pos hxz).fits using 1
      dsimp [foot]; ring
  jet_mono a i j _ hx _ hy h := hb.jet_mono (hc.pad hb.pos) (hc.pad hb.pos) le_rfl i _
    hx.1 h hy.2
  jet_one _ i _ := hb.jet_one (hc.pad hb.pos) i _
  opp_anti _ i _ hx _ hy h := hb.jet_mono (hc.pad hb.pos) (hc.pad hb.pos) le_rfl i _
    (sub_nonneg.mpr hy.2) (sub_le_sub_left h _) (sub_le_self _ hx.1)
  opp_zero a i := by
    change b.P.jet (pad w c a) _ _ (1 - 0) = _
    rw [sub_zero, hb.jet_one (hc.pad hb.pos)]
    rfl
  box_rank a {x y h} j s t hx hs ht := by
    have hne : ∀ i, (fun i => b.site i (j i)) i ≠ b.opp i :=
      fun i e => hb.spare i ⟨_, e⟩
    have hf := hc.foot (a := a) hb.pos hx
    have hs' : s ∈ Icc 0 1 := ⟨fun i => (hs i).1, fun i => (hs i).2⟩
    have ht' : t ∈ Icc 0 1 := ⟨fun i => (ht i).1, fun i => (ht i).2⟩
    dsimp only [Search.Geo.box, Bench.geo]
    rw [hb.between_cell hf (hc.pad hb.pos) (foot_le_pad hb.pos hx) hne hs' ht',
      hb.rk_cell hf hne hs' ht', hb.rank hf]
    have hw := hb.pos
    unfold den
    dsimp [foot]
    field_simp
  jets_direct _ i _ _ j t hj ht ht' :=
    hb.jet_direct (hc.pad hb.pos) i ((hb.inj i).comp hj) t (fun z => (ht z).1) ht'
  rects_direct x y h j hx hsum hj _ := by
    refine hb.direct (fun z => foot w (j z) (x z.1) (y z.1) (h z.1))
      (fun z => hc.foot hb.pos (hx z.1)) ?_
      (sum_area _ _ _ _ hb.pos (fun i => (hx i).nonneg) hsum)
    exact fun z z' hz => (pad_apart (w := w) (c := c) (hj.ne hz)).mono
      (foot_le_pad hb.pos (hx z.1)).1 (foot_le_pad hb.pos (hx z'.1)).1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench

/-! The marker spike covers the required payload sublevels. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench

open Pave Search Set Search.Geo

variable {g n : ℕ} {w : ℝ} {p : Cfg g n}

lemma slope_nonneg (hc : 0 < p.c) : 0 ≤ slope p.v :=
  fun _ => inv_nonneg.mpr (p.v_pos hc _).le

lemma footprint_good (hw : 0 < w) (hc : 0 < p.c) (hδ : p.δ ≤ 0.54)
    (hv : p.v 0 ≤ 1) (x) : (footprint p w x).Good w :=
  ⟨p.δ_pos, mul_pos hw (p.y0_pos hc), hδ, by
    simp only [footprint]; simp only [Cfg.v, ↓reduceIte] at hv
    rw [mul_left_comm]
    exact mul_le_of_le_one_right hw.le hv⟩

variable {S L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {b : Bench g n S L}

lemma Valid.fits (hb : b.Valid w) (hc : Small n p.c)
    (hδ : p.δ ≤ 0.54) (hv : p.v 0 ≤ 1)
    (hm : ∀ l k, (b.root p w l k).pair (b.root p w l k) = den L * p.σ^2) :
    (b.geo w p.c).Fits p (b.root p w) where
  inRange _ _ := b.P.simplex_inRange ..
  moment := hm
  level l k {x y h} t hx h1 h2 ht := by
    rcases le_total p.y0 h with hh | hh
    · have hf : (b.root p w l k).InRange 0 1 := b.P.simplex_inRange ..
      refine le_trans ?_ (hf.1 _)
      have hn : 1 - h / p.y0 - ∑ i, t i / p.v i.succ ≤ 0 :=
        sub_nonpos.mpr ((sub_nonpos.mpr ((one_le_div (p.y0_pos hc.cpos)).mpr hh)).trans
          (Finset.sum_nonneg fun i _ => div_nonneg (ht i).1 (p.v_pos hc.cpos _).le))
      simp [hn]
    let f := window p w (base g n (l 0)) k
    have hf : f.Weak w := (footprint_good hb.pos hc.cpos hδ hv _).weak
    have hh' : w * h ∈ Icc 0 f.h :=
      ⟨mul_nonneg hb.pos.le hx.nonneg, mul_le_mul_of_nonneg_left hh hb.pos.le⟩
    have ht' : t ∈ Icc 0 1 := ⟨fun i => (ht i).1, fun i => (ht i).2⟩
    have hz := hc.foot (a := l 0) hb.pos hx
    refine ((hb.between_tile hz (hc.pad hb.pos) (foot_le_pad hb.pos hx) (b.sites l) ht').le.trans
      (hb.tile_mono hz (hf.age hh') ?_ _ ht'.1 le_rfl ht'.2)).trans ?_
    · refine ⟨?_, le_rfl⟩
      rw [foot_band]
      exact Ioc_subset_Ioc (by dsimp [f, window, left, footprint]; linarith)
        (by dsimp [f, window, left, footprint]; linarith)
    · refine (b.P.tile_le_simplex (slope_nonneg hc.cpos) _ hh' ht').trans
        (Score.ge_antitone _ (le_of_eq ?_))
      dsimp [affine, f, window, footprint]
      rw [mul_div_mul_left _ _ hb.pos.ne']
      simp [slope, div_eq_mul_inv, mul_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench
