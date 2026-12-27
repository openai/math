module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactCode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Program

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.Probe.Stone.Privacy.Program

open Real RAb P3.Zoom

variable {P : Probe.{0}} {B : P.Stone} {S T q : B.Privacy} (p : Program q S T)

def pulse : S.fp q ⟶ T.fp q :=
  starMap F _ fun i => p.op (fac i)

@[reassoc] lemma pulse_times :
    p.pulse ≫ T.fpTimes q = S.fpTimes q ≫ p.pulse := by
  unfold fpTimes pulse
  rw [← starMap_comp,← starMap_comp]
  simp

lemma pulse_back (m : ℕ) [NeZero m] :
    p.pulse ≫ T.fpBack q m = S.fpBack q m ≫ P.diagStar.map (p.op m) := by
  unfold pulse fpBack diagStar transferMap
  dsimp only
  rw [← starMap_comp,← starMap_comp]
  apply starMap_congr
  filter_upwards [dvd_fac m] with i hi
  rw [_root_.dite_eq_left hi,_root_.dite_eq_left hi,p.natural]

variable {p} {c d L t r : ℝ} (w : p.Price c d L)

include w

namespace Price

lemma pocket_cost (a : Scale) (ht : 1 ≤ t) (hr : 0 < r) :
    h (S.pocket q a r) ((T.pocket q a (exp (c+d*t)*r)).preimage p.pulse)
      ≤ ENNReal.ofReal (L * exp (-t)) := by
  unfold pocket pulse
  rw [← Part.star_preimage,h_star,Up.scale_one]
  have lim (f : ℕ → ℝ≥0∞) : Tendsto f F (𝓝 (Filter.limUnder F f)) := (F.map f).le_nhds_lim
  apply le_of_tendsto (lim _)
  filter_upwards [dvd_fac 2] with i hi
  rw [mul_assoc]
  exact w _ (Nat.le_of_dvd (NeZero.pos _) hi) _ ht _ (mul_pos hr (a.cast_pos i))

omit w in
private lemma tiny_price {l : ℝ} {u : ℝ≥0∞}
    (h : ∀ t : ℝ, 1 ≤ t → u ≤ ENNReal.ofReal (l * exp (-t))) : u = 0 := by
  have z := ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.const_mul l)
  rw [mul_zero, ENNReal.ofReal_zero] at z
  exact bot_unique (ge_of_tendsto z ((eventually_ge_atTop _).mono h))

variable {a : Scale} (ha : Fits a)
include ha

lemma exists_run :
    ∃ f, f ≫ T.code q a = S.code q a ≫ p.pulse := by
  have := T.mono_code q ha
  apply factors_on_image
  rw [← (S.lens q a).exhaust, Part.image_iSup]
  refine iSup_le fun r => ?_
  rcases le_or_gt r 0 with hr|hr
  · rw [Net.slice_nonpos _ hr,Part.image_bot]; exact bot_le
  rw [Part.image_comp,code_image,← h_eq_zero,h_image]
  exact tiny_price (fun t ht => le_trans (h_anti_right _ (Part.preimage_mono _ (by
    rw [← code_image]
    exact Part.image_mono _ le_top))) (w.pocket_cost a ht hr))

def run : (S.lens q a).D ⟶ (T.lens q a).D :=
  (w.exists_run ha).choose

@[reassoc] lemma run_code :
    w.run ha ≫ T.code q a = S.code q a ≫ p.pulse :=
  (w.exists_run ha).choose_spec

lemma run_cost (ht : 1 ≤ t) (hr : 0 < r) :
    h ((S.lens q a).slice r)
      (((T.lens q a).slice (exp (c+d*t)*r)).preimage (w.run ha)) ≤
        ENNReal.ofReal (L * exp (-t)) := by
  have := T.mono_code q ha
  have k := w.pocket_cost a ht hr
  rwa [← code_image,← code_image,h_image,← Part.preimage_comp,
    ← w.run_code ha,Part.preimage_comp,Part.preimage_image_of_mono] at k

lemma run_tiny :
    Subobject.MapsTo (w.run ha) (S.lens q a).tiny (T.lens q a).tiny := by
  rw [Subobject.MapsTo,Subobject.push_le_iff_le_pull,
    ← Subobject.part_le_iff,Subobject.part_pull, Net.tiny_part,
    Net.tiny_part]
  simp only [Part.preimage_iInf]
  refine le_iInf₂ fun s hs => h_eq_zero.mp (tiny_price (l := L) fun t ht => ?_)
  have k := w.run_cost ha ht (div_pos hs (exp_pos (c+d*t)))
  rw [mul_div_cancel₀ _ (exp_pos _).ne'] at k
  exact le_trans (h_mono_left (iInf₂_le _ (div_pos hs (exp_pos _))) _) k

omit ha

def render : (S.lens q τ).X ⟶ (T.lens q τ).X :=
  (w.run_tiny fits_τ).quot

lemma pi_render : (S.lens q τ).π ≫ w.render = w.run fits_τ ≫ (T.lens q τ).π :=
  (w.run_tiny fits_τ).proj_quot

lemma render_cost (ht : 1 ≤ t) :
    h ((S.lens q τ).balls.ball 1)
      (((T.lens q τ).balls.ball (exp (c+d*t))).preimage w.render) ≤
        ENNReal.ofReal (L * exp (-t)) := by
  have k := w.run_cost fits_τ ht one_pos
  rw [mul_one] at k
  rw [← lens_sharp _ _ large zero_le_one,h_image,← Part.preimage_comp,pi_render,
    Part.preimage_comp]
  exact le_trans (h_anti_right _ (Part.preimage_mono _ (Net.le_pre ..))) k

lemma run_inflate :
    w.run fits_one ≫ (T.cub q).inflate τ = (S.cub q).inflate τ ≫ w.run fits_τ := by
  have := T.mono_code q fits_τ
  rw [← cancel_mono (T.code q τ),Category.assoc,inflate_code,run_code_assoc, pulse_times,
    Category.assoc,run_code,inflate_code_assoc]

lemma render_iota :
    (S.cub q).iota τ ≫ w.render = w.run fits_one ≫ (T.cub q).iota τ := by
  rw [Net.iota,Category.assoc,pi_render,← Category.assoc,← run_inflate,Category.assoc]
  rfl

def discrete : S.Z q ⟶ T.Z q :=
  (S.discIso q).hom ≫ w.run fits_one ≫ (T.discIso q).inv

lemma render_root : S.root q τ ≫ w.render = w.discrete ≫ T.root q τ := by
  simp [root,discrete,render_iota]

lemma discrete_firm :
    w.discrete ≫ T.firm q = S.firm q ≫ p.pulse := by
  change _ ≫ (T.discIso q).hom ≫ T.code q 1 =
    ((S.discIso q).hom ≫ S.code q 1) ≫ _
  simp [discrete,run_code]

abbrev discreteMod : S.up.panel q.up 0 ⟶ T.up.panel q.up 0 := w.discrete

lemma discrete_cast (m : ℕ) [NeZero m] :
    w.discreteMod ≫
      T.up.pCast q.up (dvd_zero m) ≫ (T.pStar q m).hom =
        S.up.pCast q.up (dvd_zero m) ≫ (S.pStar q m).hom ≫ P.diagStar.map (p.op m) := by
  have h : w.discreteMod ≫ T.firm q = S.firm q ≫ p.pulse := w.discrete_firm
  rw [← firm_back,← Category.assoc,h,Category.assoc,pulse_back,firm_back_assoc]

variable (s : q ≤ S) (b : q ≤ T)

def realize : S.RR q ⟶ T.RR q :=
  (compare s large).inv ≫ w.render ≫ (compare b large).hom

lemma realize_discrete :
    w.discrete ≫ T.up.incl q.up = S.up.incl q.up ≫ w.realize s b := by
  rw [← root_compare s large,realize,Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc,render_root,Category.assoc,root_compare]

lemma realize_cost (ht : 1 ≤ t) :
    h (S.Rcut q 1) ((T.Rcut q (exp (c+d*t))).preimage (w.realize s b)) ≤
      ENNReal.ofReal (L * exp (-t)) := by
  rw [← compare_ball s large zero_le_one,h_image,← Part.preimage_comp,realize,
    Iso.hom_inv_id_assoc,Part.preimage_comp,compare_cut b large (exp_pos _).le]
  exact w.render_cost ht

end Price

end BSD.Probe.Stone.Privacy.Program

end OAI.NumberTheory.BirchSwinnertonDyer
