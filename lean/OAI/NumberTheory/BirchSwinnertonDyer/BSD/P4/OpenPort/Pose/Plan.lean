module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pose.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.SpaceDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DWt.Decaying
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightRank

/-!
# Rank recovery
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pose

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Slice P3.Vol P3.Stars

variable {P : Probe} [P.Saturated]

open scoped ENNReal
variable {I J : Type}

abbrev Slot.height (S : Slot P) := slopeHeight S.q.z
abbrev Slot.len (S : Slot P) := S.q.r - S.q.l
abbrev Slot.stress (S : Slot P) := ell S.q.z.re

abbrev Slot.shape (S : Slot P) := S.Y.seq.toShape
abbrev Slot.depth (S : Slot P) (x : S.shape.ι) : ℝ := S.shape.d x

def reach (dx dy v c : ℝ) := max (dx-dy) 0 / Real.exp (c*(1+|v|))

lemma reach_nonneg (dx dy v c : ℝ) : 0 ≤ reach dx dy v c :=
  div_nonneg (le_max_right ..) (Real.exp_pos _).le

structure Plan (S : I → Slot P) (u v : I → ℝ) : Prop where
  poly : Poly u v
  len : Moderate u (fun i => (S i).len)
  breeze {J : Type} (r : J → I) {w : J → ℝ}
      (hw : Poly w (u ∘ r)) (hv : Lin w (v ∘ r)) :
    Vent (S ∘ r) w
  slab {J : Type} (r : J → I) {w : J → ℝ}
      (hw : Poly w (u ∘ r))
      {d : J → ℕ} (hd : Moderate w (fun j => (d j : ℝ)))
      (k : J → ℤ × ℤ)
      {x y : ∀ j, (S (r j)).shape.ι}
      (hx : Moderate w (fun j => (S (r j)).depth (x j)))
      (hy : Moderate w (fun j => (S (r j)).depth (y j))) :
    ∃ c : ℝ, ∃ p : Growth, ∀ j,
      let s := S (r j)
      Ban.rk ((s.cap (s.q.cell (d j) (k j))).mat (y j) (x j)) ≤
        ENNReal.ofReal (Real.exp (p |w j| - s.stress/2 -
          reach (s.depth (x j)) (s.depth (y j)) (v (r j)) c))

variable {u v w : I → ℝ} {S : I → Slot P}

namespace Plan

lemma comp (h : Plan S u v) (r : J → I) : Plan (S ∘ r) (u ∘ r) (v ∘ r) where
  poly := h.poly.comp r
  len := h.len.comp r
  breeze f := h.breeze (r ∘ f)
  slab f := h.slab (r ∘ f)

lemma format (h : Plan S u v) : Format u (fun i => (S i).shape) := by
  let w i := |u i|+|v i|
  have := (h.breeze id (w := w) (by simp only [Function.comp_id]; unfold w; growth_bound)
    (by simp only [Function.comp_id]; unfold w; growth_bound)).cap id (fun _ => Set.ordConnected_univ)
  exact this.source.mono ((Poly.refl u).abs.add h.poly.abs)

def reserve (s : Slot P) (d : ℕ) (x y : s.shape.ι) (v c : ℝ) :=
  max (reach (s.depth x) (s.depth y) v c + s.stress/2 - 16*(s.height+d)) 0

private lemma rk_smul {X Y : Ban ℂ P} (f : X ⟶ Y) (c : ℂ) : Ban.rk (c • f) ≤ Ban.rk f := by
  simpa only [Linear.comp_smul,Category.comp_id] using Ban.rk_comp_le_left f (c • 𝟙 Y)

variable {d : I → ℕ}

/-- Large reserve forces low rank. -/
lemma thin (h : Plan S u v) (hw : Poly w u)
    (hd : Moderate w (fun i => (d i : ℝ)))
    {x y : ∀ i, (S i).shape.ι}
    (hx : Moderate w (fun i => (S i).depth (x i)))
    (hy : Moderate w (fun i => (S i).depth (y i))) :
    ∃ c : ℝ, ∃ p : Growth, ∀ i n, 1 ≤ n →
      p (|w i| + n) < |reserve (S i) (d i) (x i) (y i) (v i) c| →
      Ban.rk (((S i).image (d i)).mat (y i) (x i)) ≤ ENNReal.ofReal (Real.exp (-n)) := by
  obtain ⟨c,p,hp⟩ := h.slab Prod.fst (hw.comp _) (hd.comp _) Prod.snd
    (x := fun j => x j.1) (y := fun j => y j.1) (hx.comp _) (hy.comp _)
  obtain ⟨q,hq⟩ : Poly w (fun i => 16 * ell (S i).len) :=
    (Poly.const ..).mul (show Poly w _ from h.len.mono hw)
  refine ⟨c,p+q+Growth.id,fun i n hn hr => ?_⟩
  let a := reach ((S i).depth (x i)) ((S i).depth (y i)) (v i) c
  let b := p |w i| - (S i).stress/2 - a
  let m := 16*((S i).height+d i+ell (S i).len)
  have hm : m + b ≤ -n := by
    rw [reserve, abs_of_nonneg (le_max_right (a + (S i).stress/2 - _) 0), lt_max_iff] at hr
    have t := hr.resolve_right (not_lt.mpr (Growth.nonneg _ _))
    have hv : p |w i| + q |w i| + n ≤ (p+q+Growth.id) (|w i| + n) := by
      simp only [Growth.add_apply,Growth.id_apply]
      gcongr <;> linarith [abs_nonneg (w i), le_max_right 0 (|w i|+n)]
    dsimp [m,b,a]
    linarith [(le_abs_self _).trans (hq i)]

  simp only [Slot.image,Frame.take,MatSystem.mat_sum,MatSystem.mat_smul,Mat.sum_apply,
    Mat.smul_apply]
  refine (Ban.rk_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (Real.exp b))
    (fun k _ => (rk_smul ..).trans (hp (i,k)))).trans ?_)
  rw [nsmul_eq_mul]
  have hc : (((S i).q.frame (d i)).keys.card:ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp m) := by
    simpa using ENNReal.ofReal_le_ofReal (((S i).q.frame (d i)).card)
  refine le_trans (mul_le_mul' hc le_rfl) ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hm)

private lemma argument (s : Slot P) :
    ell s.q.b.slope ≤ s.height + s.stress := by
  let z := s.q.z
  change ell (z.im / (2*Real.pi)) ≤ slopeHeight z + ell z.re
  rw [← Real.exp_le_exp, Real.exp_add, slopeHeight, Real.exp_add, Real.exp_log (by positivity),
    exp_ell, exp_ell, abs_div]
  have hz : 1 + |z.im| ≤ (2 + |z.im|/(1+|z.re|)) * (1+|z.re|) := by
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]
    linarith [abs_nonneg z.re]
  refine le_trans (le_trans ?_ hz) ?_
  · exact add_le_add le_rfl (div_le_self (abs_nonneg _)
      (by linarith [Real.pi_gt_three, le_abs_self (2*Real.pi)]))
  · gcongr
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one)

private lemma early (h : Plan S u v) (hw : Poly w u) (hv : Lin w v)
    (hd : ExpLin w (fun i => (d i : ℝ)))
    (hh : ExpLin w (fun i => (S i).height))
    {x y : ∀ i, (S i).shape.ι} {c : ℝ}
    (hr : Lin w (fun i => reserve (S i) (d i) (x i) (y i) (v i) c)) :
    Temp w (Vent.fee ∘ d) (fun i => (S i).image (d i)) := by
  have ht : ExpLin w (fun i => (S i).stress) := by
    refine ((ExpLin.const _ 2).mul (hr.expLin.add ((ExpLin.const _ 16).mul (hh.add hd)))).of_le'
      fun i => ?_
    let a := reach ((S i).depth (x i)) ((S i).depth (y i)) (v i) c
    have : a + (S i).stress/2 - 16*((S i).height+d i) ≤
        reserve (S i) (d i) (x i) (y i) (v i) c := le_max_left ..
    rw [abs_of_nonneg (show 0 ≤ (S i).stress from ell_nonneg _)]
    linarith [show 0 ≤ a from reach_nonneg ..]
  have hw : Vent S w := h.breeze id hw hv
  exact hw.image ht ((hh.add ht).of_le' (fun i =>
    (abs_of_nonneg (ell_nonneg _)).le.trans (argument _))) hd

lemma late (h : Plan S u v) (hw : Poly w u)
    (hd : Moderate w (fun i => (d i : ℝ)))
    (hh : Moderate w (fun i => (S i).height))
    {x y : ∀ i, (S i).shape.ι}
    (hx : Moderate w (fun i => (S i).depth (x i)))
    (hy : Moderate w (fun i => (S i).depth (y i))) :
    ∃ c : ℝ, Weight w
      (fun i => Vent.fee (d i) - |reserve (S i) (d i) (x i) (y i) (v i) c|)
      (fun i => ((S i).image (d i)).mat (y i) (x i)) := by
  obtain ⟨c,p,hp⟩ := h.thin hw hd hx hy
  refine ⟨c, Weight.rank_gain ?_ (fun _ _ _ _ => Ban.ocost_shrink ..) p hp⟩
  let R i := reserve (S i) (d i) (x i) (y i) (v i) c
  let z i := |w i| + |v i| + ell (d i) + ell (S i).height + |R i|
  have hz : Poly z w := by unfold z; growth_bound
  have hr : Lin z R := by unfold z; growth_bound
  obtain ⟨l,-,hf⟩ := h.early (hw.mono hz) (by unfold z; growth_bound)
    (by unfold z; growth_bound) (by unfold z; growth_bound) hr
  refine ((hf.entry y x (hy.mono hz) (hx.mono hz)).weight.of_le
    (fun i => add_le_of_nonpos_right ((l i).phi_nonpos ..))).mono ?_
  change Poly (fun i => |w i| + |R i|) z
  have hv := h.poly.mono hw
  unfold z
  growth_bound

private lemma split_cost {a r h D g δ η : ℝ}
    (hr : 0 ≤ r) (hh : 0 ≤ h) (hD : 0 ≤ D) (hg : 1 ≤ g)
    (hδ : 0 < δ) (hl : δ ≤ 16) (hη : δ ≤ η)
    (ha : a ≤ r + 16*(h+D)) :
    δ/16*a/g ≤ r + η*h/g + δ*D := by
  calc
    _ ≤ δ/16 * (r + 16*(h+D))/g := by gcongr
    _ = δ/16*r/g + δ*h/g + δ*D/g := by ring
    _ ≤ _ := add_le_add (add_le_add
      ((div_le_self (by positivity) hg).trans (mul_le_of_le_one_left hr (by linarith)))
      (by gcongr)) (div_le_self (by positivity) hg)

private lemma reach_shift (dx dy v c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    reach dx dy v (c+16/δ) ≤ δ/16 * reach dx dy v c := by
  have : 16/δ ≤ Real.exp (16/δ*(1+|v|)) :=
    (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg v])).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  nth_rw 1 [reach]
  rw [add_mul, Real.exp_add, ← div_div]
  change reach dx dy v c / _ ≤ _
  refine (div_le_div_of_nonneg_left (reach_nonneg ..) (by positivity) this).trans ?_
  rw [div_div_eq_mul_div]; exact le_of_eq (by ring)

/-- At a rate c independent of d when tested simultaneously over all d. -/
lemma recover (h : Plan S u v) (hw : Poly w u)
    (hd : Moderate w (fun i => (d i : ℝ)))
    (hh : Moderate w (fun i => (S i).height))
    {g : I → ℝ} (hg : Moderate w g) (ho : ∀ i, 1 ≤ g i)
    {η μ : ℝ} (hη : 0 < η) (hμ : μ < Real.log 2) :
    ∃ c, PWt w (CruiseG.envelope v (a := 0) (fun _ => le_rfl) ho c)
      (fun i => η * (S i).height / g i - μ * d i)
      (fun i => ((S i).image (d i)).mat) := by
  let E := Depth.Entry (fun i => (S i).shape) (fun i => (S i).shape)
  obtain ⟨c,hc⟩ := (h.comp (Depth.Entry.i : E → I)).late
    ((hw.comp _).mono (Depth.Entry.poly w)) ((hd.comp _).mono (Depth.Entry.poly w))
    ((hh.comp _).mono (Depth.Entry.poly w))
    (x := Depth.Entry.x) (y := Depth.Entry.y) (Depth.Entry.moderate_x w)
    (Depth.Entry.moderate_y w)
  let δ := min (min η (Real.log 2 - μ)) 16
  have hδ : 0 < δ := lt_min (lt_min hη (sub_pos.mpr hμ)) (by norm_num)
  refine ⟨c+16/δ,h.format.mono hw,h.format.mono hw,
    CruiseG.envelope_regular (.const ..) (.const ..) (h.poly.mono hw) hg _ ho _,
    of_weight (hc.of_le ?_)⟩
  rintro ⟨i,x,y⟩
  let s := S i
  let R := |reserve s (d i) x y (v i) c|
  let a := reach (s.depth x) (s.depth y) (v i)
  simp only [CruiseG.envelope, Label.phi, Label.s, Pi.zero_apply, neg_zero, Real.exp_zero,
    one_mul,max_self]
  rw [mul_comm (g i), ← div_div]
  change -(Real.log 2 * d i) - R ≤ η*s.height / g i - μ * d i + -(a (c+16/δ) / g i)
  have ha : a c ≤ R + 16*(s.height+d i) := by
    have : a c + s.stress / 2 - 16*(s.height+d i) ≤ R :=
      le_trans (le_max_left ..) (le_abs_self (reserve ..))
    linarith [show 0 ≤ s.stress from ell_nonneg _]
  have hf : a (c+16/δ) / g i ≤ R + η*s.height/g i + δ * d i :=
    (div_le_div_of_nonneg_right (reach_shift _ _ _ _ hδ)
      (zero_le_one.trans (ho i))).trans
      (split_cost (abs_nonneg _) (zero_le_one.trans (one_le_slopeHeight _))
       (Nat.cast_nonneg _) (ho i) hδ (min_le_right ..)
       ((min_le_left ..).trans (min_le_left ..)) ha)
  linarith [mul_le_mul_of_nonneg_right
    (show δ ≤ Real.log 2 - μ from (min_le_left ..).trans (min_le_right ..))
    (Nat.cast_nonneg (d i))]

lemma series (h : Plan S u v) (i : I)
    {A D : PropCat (Ban ℂ P)} (f : A ⟶ (S i).Y) (g : (S i).Y ⟶ D) :
    HasSum (fun d => (f ≫ (S i).image d ≫ g).mat) (f ≫ (S i).target ≫ g).mat :=
  (h.breeze (fun _ => i) (.const _ (u i)) (.const _ (v i))).exact_series f g

lemma series_id (h : Plan S u v) (i : I) :
    HasSum (fun d => ((S i).image d).mat) (S i).target.mat := by
  simpa only [Category.comp_id, Category.id_comp] using h.series i (𝟙 _) (𝟙 _)

lemma payment (h : Plan S u v) (hw : Poly w u)
    (hh : Moderate w (fun i => (S i).height))
    {g : I → ℝ} (hg : Moderate w g) (ho : ∀ i, 1 ≤ g i)
    {η : ℝ} (hη : 0 < η) :
    ∃ l, CruiseG v 0 0 g l ∧
      PWt w l (fun i => wavePrice (S i).q.l (S i).q.r η (g i) (S i).q.z)
        (fun i => ((S i).spoke.wheel (S i).q.z).mat) := by
  obtain ⟨μ,hμ,hμ'⟩ := exists_between (Real.log_pos (by norm_num : (1:ℝ)<2))
  let w' (p : I × ℕ) := |w p.1| + ell p.2
  have hw' : Poly w' (fun p => w p.1) := by unfold w'; growth_bound
  obtain ⟨c,hc⟩ := (h.comp Prod.fst).recover ((hw.comp _).mono hw')
    (d := Prod.snd) (by unfold w'; growth_bound) ((hh.comp _).mono hw')
    ((hg.comp _).mono hw') (fun _ => ho _) hη hμ'
  have hp : PWt w (CruiseG.envelope v (a := 0) (fun _ => le_rfl) ho c)
      (fun i => η * (S i).height / g i) (fun i => (S i).target.mat) :=
    (DWt.series_nat (f := fun i d => ((S i).image d).mat) hμ hc).2.congr
      (fun i => (h.series_id i).tsum_eq)
  refine ⟨_, CruiseG.envelope_cruise v (fun _ => le_rfl) ho c,
    (hp.smul (e := fun i => (S i).q.shift)
      (a := fun i => Real.exp (S i).q.shift) (by simp)).congr fun i => ?_⟩
  rw [Slot.target, MatSystem.mat_smul, smul_smul, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_smul]

end Plan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pose
