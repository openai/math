module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.SiteMap.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exact

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Evaluation of aligned scrolls in the venue geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
open H2 MeasureTheory CategoryTheory MonoidalCategory
open Flat _root_.Filter Filter Topology
open scoped Classical

variable {I R J K : Type} [Nonempty I] [CommRing R] [CharZero R] [NormedField K]
  {M : Menu I}

namespace SiteMap

variable (s : SiteMap I R J K) (X Y : M.rig R)

@[instance_reducible] def venue (M : Menu I) : Venue s.Sample K M R where
  hub := s.hub
  axis := rev s.e
  index := s.view
  cast := s.ϕ
  good := s.good

def perform (x : s.RowType X) : (s.venue M).room.pt X :=
  if h : ∃ p, s.Reads x p then (s.venue M).point X h.choose else 0

variable {x y x' : s.RowType X} {z w : s.RowType Y}
  {p q p' : (s.venue M).Planes X}

theorem reads_pair (h : s.Pair y x) (hx : s.Reads x p) (hy : s.Reads y q) :
    (s.venue M).Pair p q :=
  hx.opp X.pos ((s.venue M).size_pos X) hy ((s.venue M).fits X) h

theorem pair_of (hx : s.Reads x p) (hy : s.Reads y q)
    (nx : s.Near x) (ny : s.Near y) (h : (s.venue M).Pair p q) :
    s.Pair y x := hx.pair X.pos ((s.venue M).size_pos X) hy nx ny h

theorem reads_fit (h : s.Aligned x) (hx : s.Reads x p) :
    (s.venue M).Fit p :=
  (hx.aligned X.pos ((s.venue M).size_pos X) ((s.venue M).fits X) h).frayed


theorem perform_eq (h : s.Aligned x) (hx : s.Reads x p) :
    s.perform X x = (s.venue M).point X p := by
  obtain ⟨y,h⟩ := h
  obtain ⟨_,hy⟩ := exists_reads h.near_left
  have he : ∃ p, s.Reads x p := ⟨_,hx⟩
  rw [perform,_root_.dite_eq_left he]
  exact (s.venue M).point_eq (s.reads_pair X h he.choose_spec hy) (s.reads_pair X h hx hy)

theorem perform_congr (h : s.Aligned x) (e : ∀ᶠ j in s.u, x j = x' j) :
    s.perform X x = s.perform X x' := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,hx⟩ := exists_reads h.near_right
  rw [s.perform_eq X h.aligned hx,
    s.perform_eq X (h.congr (.of_forall fun _ => rfl) e).aligned (hx.congr e)]

theorem pair_shift (h : s.Pair y x) (c : ℝ) :
    s.Pair (y.shift (fun j => s.L j * -c)) (x.shift (fun j => s.L j * c)) := by
  obtain ⟨_,hx⟩ := exists_reads h.near_right
  obtain ⟨_,hy⟩ := exists_reads h.near_left
  exact s.pair_of X (hx.shift c) (hy.shift (-c))
    (h.near_right.shift _) (h.near_left.shift _) ((s.reads_pair X h hx hy).shift c)


theorem perform_shift (h : s.Aligned x) (c : ℝ) :
    s.perform X (x.shift (fun j => s.L j * c)) = shift c (s.perform X x) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,hx⟩ := exists_reads h.near_right
  rw [s.perform_eq X (s.pair_shift X h c).aligned (hx.shift c),s.perform_eq X h.aligned hx]
  exact (s.venue M).point_shift (s.reads_fit X h.aligned hx) _

theorem pair_tensor (h : s.Pair y x) (k : s.Pair w z) :
    s.Pair (y.tensor w) (x.tensor z) := by
  obtain ⟨_,hx⟩ := exists_reads h.near_right
  obtain ⟨_,hy⟩ := exists_reads h.near_left
  obtain ⟨_,hz⟩ := exists_reads k.near_right
  obtain ⟨_,hw⟩ := exists_reads k.near_left
  exact s.pair_of (X ⊗ Y) (hx.tensor hz) (hy.tensor hw)
    (h.near_right.tensor k.near_right) (h.near_left.tensor k.near_left)
    ((s.reads_pair X h hx hy).ten (s.reads_pair Y k hz hw))

theorem perform_tensor (h : s.Aligned x) (k : s.Aligned z) :
    s.perform (X ⊗ Y) (x.tensor z) = s.perform X x ⊗ₛ s.perform Y z := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  obtain ⟨_,hx⟩ := exists_reads h.near_right
  obtain ⟨_,hz⟩ := exists_reads k.near_right
  rw [s.perform_eq (X ⊗ Y) (s.pair_tensor X Y h k).aligned (hx.tensor hz),
    s.perform_eq X h.aligned hx,s.perform_eq Y k.aligned hz]
  exact (s.venue M).point_ten (s.reads_fit X h.aligned hx) (s.reads_fit Y k.aligned hz)


variable {X Y}

theorem pair_act (e : X ≅ Y) (h : s.Pair y x) :
    s.Pair (y.act (s.map (Reg.mat e.inv).tr)) (x.act (s.map (Reg.mat e.hom))) := by
  obtain ⟨_,hx⟩ := exists_reads h.near_right
  obtain ⟨_,hy⟩ := exists_reads h.near_left
  refine s.pair_of Y (hx.act _) (hy.act _) (h.near_right.act _) (h.near_left.act _) ?_
  unfold Venue.Pair
  rw [← (s.venue M).lot_eq (gd_iso e)]
  exact (s.reads_pair X h hx hy).basis ((s.venue M).frame e).basis

theorem perform_act (e : X ≅ Y) (h : s.Aligned x) :
    s.perform Y (x.act (s.map (Reg.mat e.hom))) = e ◃ s.perform X x := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,hx⟩ := exists_reads h.near_right
  rw [s.perform_eq Y (s.pair_act e h).aligned (hx.act _),s.perform_eq X h.aligned hx]
  exact (s.venue M).point_act (s.reads_fit X h.aligned hx) e

variable (X Y) {B C : Shape I}

theorem pair_table (e : Coords X.shape B R) (f : Score B) :
    s.Pair (s.table e.dual (-f)) (s.table e f) :=
  s.pair_of X (s.reads_table _ _ X.pos) (s.reads_table _ _ X.pos)
    (s.near_table _ _) (s.near_table _ _) (s.chart_opp e f ((s.venue M).fits X) _)

theorem table_fit (e : Coords X.shape B R) (f : Score B) :
    (s.venue M).Fit (X:=X) (s.chart e f) :=
  s.reads_fit X (s.pair_table X e f).aligned (s.reads_table _ _ X.pos)


theorem perform_table (e : Coords X.shape B R) (f : Score B) :
    s.perform X (s.table e f) = (s.venue M).point X (s.chart e f) :=
  s.perform_eq X (s.pair_table X e f).aligned (s.reads_table _ _ X.pos)

theorem perform_table_zero (e : Coords X.shape B R) :
    s.perform X (s.table e 0) = 0 := by
  rw [perform_table, chart_zero]
  exact (s.venue M).point_base X

theorem perform_origin : s.perform X (.origin _) = 0 := by
  rw [← s.table_refl_zero,s.perform_table_zero]

theorem table_le {d : Coords X.shape B R} {f : Score B}
    {e : Coords X.shape C R} {g : Score C} (h : s.Carries d f e g) :
    s.perform X (s.table d f) ≤ s.perform X (s.table e g) := by
  rw [perform_table,perform_table]
  exact (s.venue M).point_le (s.table_fit X d f) (s.table_fit X e g) (s.chart_le h)

variable {X Y} in
theorem table_blk {Z : M.rig R} (t : SumFrame X Y Z)
    (d : Coords X.shape B R) (e : Coords Y.shape C R) (f : Score B) (g : Score C) :
    s.perform Z (s.table ((Coords.frame t).mul (d.bidi e)) (f.concat g)) =
      t⟬s.perform X (s.table d f), s.perform Y (s.table e g)⟭ := by
  have he : s.mapped (Coords.frame t).mat = (s.venue M).joinMat t :=
    (s.venue M).scalarMap_cols _ _
  rw [perform_table,perform_table,perform_table,chart_mul,chart_bidi,he]
  exact (s.venue M).point_blk (s.table_fit X d f) (s.table_fit Y e g) t


theorem performance (h : s.Pair y x) (k : s.Aligned x') (d : ℝ) (hd : 0 < d) :
    Integrable (fun z => Real.exp (z/d)) (disp (s.perform X x) (s.perform X x')) ∧
    0 < ∫ z, Real.exp (z/d) ∂disp (s.perform X x) (s.perform X x') ∧
    s.quote y x' d = (↑(d * Real.log
      (∫ z, Real.exp (z/d) ∂disp (s.perform X x) (s.perform X x'))) : EReal) := by
  obtain ⟨p,hx⟩ := exists_reads h.near_right
  obtain ⟨q,hy⟩ := exists_reads h.near_left
  obtain ⟨r,hz⟩ := exists_reads k.choose_spec.near_right
  have ho := s.reads_pair X h hx hy
  have hr := s.reads_fit X k hz
  rw [s.perform_eq X h.aligned hx,s.perform_eq X k hz]
  obtain ⟨hi,e⟩ := (s.venue M).mellin ho hr hd
  have hp := (s.venue M).positive ho hr hd
  rw [e]
  refine ⟨hi,hp,?_⟩
  have he : ENNReal.ofReal (Q (s.venue M).axis ((s.venue M).lot X) d r q / wt X) =
      rate (rev s.e) (s.shape X.shape).card d r q := by
    rw [Q_size hd ((s.venue M).fits X) ((s.venue M).size_pos X),(s.venue M).size_wt,
      mul_div_cancel_left₀ _ (wt_pos X).ne']
    exact ENNReal.ofReal_toReal
      ((hz.aligned X.pos ((s.venue M).size_pos X) ((s.venue M).fits X) k).good.finite_row ho.right hd
        ((s.venue M).size_pos X))
  rw [hz.quote hy hd, ← he,ENNReal.log_ofReal, _root_.ite_eq_right hp.not_ge,EReal.coe_mul]


variable (e : Coords X.shape B R) (f g : Score B)


-- instance used for the rig
private theorem bill_table {I R J K : Type} [Nonempty I] [CommRing R] [CharZero R]
    [NormedField K] {M : Menu I} (s : SiteMap I R J K) (X : M.rig R) {B : Shape I}
    (e : Coords X.shape B R) (f g : Score B) (d : ℝ) (hd : 0 < d) (j) :
    s.bill (s.table e.dual (-f)) (s.table e g) d j =
      wbIncl (lse (s.L j * d)
        (fun b => ↑(s.L j * (-f (s.σ j) b) + s.L j * g (s.σ j) b))) / s.L j -
      (↑(d * Real.log (B.card (s.σ j))) : EReal) := by
  have h : (s.map e.dual.mat).tr ◆ s.map e.mat = 1 := by
    rw [← map_tr,← map_mm,Coords.mat_dual,Mat.tr_tr,e.inv_mat,map_one]
  have ed : (s.p j).dist (s.offset d j 0) 0 = s.L j * d := by
    rw [s.realizes j]
    change dist (Space.ofBase _ (0 + _)) (Space.ofBase _ 0) = _
    rw [Space.isometry_ofBase.dist_eq,zero_add,dist_zero_right,norm_smul,s.e.property,
      mul_one,norm_neg,Real.norm_of_nonneg (mul_pos (s.L_pos j) hd).le]
  rw [Setup.bill,Setup.test,table_apply,table_apply,Factor.map_of,
    Layout.map_leg,Factor.of_mul,Factor.price_of,(s.p j).price_eq_eval,
    show (X.shape.pull s.σ).card j = B.card (s.σ j) from e.card _]
  simp only [finsum_eq_sum_of_fintype]
  have he := (s.p j).eval_wire (s.offset d j 0) 0 (fun b => s.L j * (-f) (s.σ j) b)
    (fun b => s.L j * g (s.σ j) b)

  rw [ed] at he
  simp only [Score.neg_apply] at he ⊢
  rw [← he]
  refine congrArg (fun a => wbIncl ((s.p j).eval _ a) / _ - _) ?_
  funext i
  change ((s.map e.dual.mat).tr ◆ s.map e.mat) j i.1 i.2 = _
  rw [h,Mat.one_apply,Matrix.one_apply]


private theorem exp_bill (d : ℝ) (hd : 0 < d) (j) :
    Real.exp ((s.bill (s.table e.dual (-f)) (s.table e g) d j).toReal / d) =
      (∑ b, Real.exp ((g (s.σ j) b - f (s.σ j) b) / d)) / B.card (s.σ j) := by
  have hb : 0 < B.card (s.σ j) := by rw [← e.card]; exact X.pos _
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp hb
  let w (b) := s.L j * (-f (s.σ j) b) + s.L j * g (s.σ j) b
  have hl : lse (s.L j * d) (fun b => ↑(w b)) ≠ ⊥ :=
    ((WithBot.bot_lt_coe (w b)).trans_le (le_lse _ (fun b => ↑(w b)) b)).ne'
  obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.mp hl
  rw [s.bill_table X e f g d hd, ← hc, wbIncl_coe, ← EReal.coe_div,← EReal.coe_sub,
    EReal.toReal_coe,sub_div,show c / s.L j / d = c / (s.L j * d) by ring,mul_div_cancel_left₀ _ hd.ne',
    Real.exp_sub,Real.exp_log (by positivity)]
  congr 1
  apply (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp
  rw [← fire_coe, hc, fire_lse (mul_pos (s.L_pos j) hd),
    ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [fire_coe]
  congr 2
  have := s.L_pos j
  unfold w
  field_simp
  ring


private theorem mgf_pos (t : ℝ) (ht : 0 < t) :
    Integrable (fun z => Real.exp (t*z)) (disp (s.perform X (s.table e f)) (s.perform X (s.table e g))) ∧
    Tendsto (fun j => (∑ b, Real.exp (t * (g (s.σ j) b - f (s.σ j) b))) / B.card (s.σ j))
      s.u (𝓝 (∫ z, Real.exp (t*z) ∂disp (s.perform X (s.table e f)) (s.perform X (s.table e g)))) := by
  obtain ⟨hi,hp,h⟩ := s.performance X (s.pair_table X e f) (s.pair_table X e g).aligned
    t⁻¹ (by positivity)
  have u := s.tendsto_quote (s.table e.dual (-f)) (s.table e g) t⁻¹
  rw [h] at u
  have k := (((EReal.tendsto_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).comp
    u).div_const t⁻¹).rexp
  rw [EReal.toReal_coe, mul_div_cancel_left₀ _ (by positivity), Real.exp_log hp] at k
  have w := k.congr (s.exp_bill X e f g _ (by positivity))
  simpa [div_eq_inv_mul] using And.intro hi w


private theorem mgf (t : ℝ) :
    Integrable (fun z => Real.exp (t*z)) (disp (s.perform X (s.table e f)) (s.perform X (s.table e g))) ∧
    Tendsto (fun j => (∑ b, Real.exp (t * (g (s.σ j) b - f (s.σ j) b))) / B.card (s.σ j))
      s.u (𝓝 (∫ z, Real.exp (t*z) ∂disp (s.perform X (s.table e f)) (s.perform X (s.table e g)))) := by
  rcases lt_trichotomy 0 t with ht|ht|ht
  · exact s.mgf_pos X e f g t ht
  · have := disp_prob ((s.venue M).room.mass_eq X) (s.perform X (s.table e f)) (s.perform X (s.table e g))
    subst t
    have h (i) : (B.card i : ℝ) ≠ 0 := by
      rw [← e.card]; exact_mod_cast (X.pos i).ne'
    simp
    exact tendsto_const_nhds.congr (fun j => (div_self (h (s.σ j))).symm)
  · have k := s.mgf_pos X e g f (-t) (neg_pos.mpr ht)
    rw [disp_swap (s.perform X (s.table e f)) (s.perform X (s.table e g)),
      integral_map (by fun_prop) (by fun_prop)] at k
    refine ⟨?_, ?_⟩
    · simpa [Function.comp_def] using k.1.comp_measurable (by fun_prop)
    · simpa only [show ∀ a b : ℝ, -t*(a-b) = t*(b-a) by intros; ring, neg_mul_neg] using k.2


private theorem moment_limit (u : Ultrafilter J) (A : Shape J) (ha : ∀ j, 0 < A.card j)
    (w : ∀ j, A j → ℝ) (C) (hw : ∀ j a, |w j a| ≤ C) (μ : Measure ℝ)
    (h : ∀ t : ℝ, Integrable (fun z => Real.exp (t*z)) μ ∧
      Tendsto (fun j => (∑ a, Real.exp (t * w j a)) / A.card j) u
        (𝓝 (∫ z, Real.exp (t*z) ∂μ))) (n : ℕ) :
    Tendsto (fun j => (∑ a, w j a ^ n) / A.card j) u (𝓝 (∫ z, z^n ∂μ)) := by
  let S := Set.Icc (-C) C
  let x (j) (a) : S := ⟨w j a, abs_le.mp (hw j a)⟩
  let m j := (A.card j : ENNReal)⁻¹ • (∑ a, Measure.dirac (x j a))
  have hm j : IsProbabilityMeasure (m j) := by
    constructor
    simp [m,Measure.finsetSum_apply]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (ha j).ne') (by simp)
  let M j : ProbabilityMeasure S := ⟨m j,hm j⟩
  let l : ProbabilityMeasure S := (u.map M).lim
  have hl : Tendsto M u (𝓝 l) := (u.map M).le_nhds_lim

  have limit (r : ℝ → ℝ) (hr : Continuous r) :
      Tendsto (fun j => (∑ a, r (w j a)) / A.card j) u (𝓝 (∫ z : S, r z ∂l)) := by
    have k := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl
      (.mkOfCompact ⟨_,hr.comp continuous_subtype_val⟩)
    refine k.congr fun j => ?_
    change (∫ z : S, r z ∂(m j)) = _
    rw [integral_smul_measure, integral_finsetSum_measure (by intros; exact integrable_dirac (by simp))]
    simp [x, div_eq_inv_mul]
  have e : ProbabilityTheory.mgf id μ =
      ProbabilityTheory.mgf (fun z : S => (z:ℝ)) l := by
    funext t
    exact tendsto_nhds_unique (h t).2 (limit (fun z => Real.exp (t * z)) (by fun_prop))
  have hu : ProbabilityTheory.integrableExpSet id μ = Set.univ :=
    Set.eq_univ_of_forall fun t => (h t).1
  have hv : ProbabilityTheory.integrableExpSet (fun z : S => (z:ℝ)) l = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have ei := congrArg (fun q => iteratedDeriv n q 0) e
  rw [ProbabilityTheory.iteratedDeriv_mgf_zero (by simp [hu]),
    ProbabilityTheory.iteratedDeriv_mgf_zero (by simp [hv])] at ei
  simp only [Pi.pow_apply,id_eq] at ei
  rw [ei]
  exact limit (fun z => z ^ n) (by fun_prop)


theorem moment_table (n : ℕ) :
    Tendsto (fun j => (∑ b, (g (s.σ j) b - f (s.σ j) b)^n) / B.card (s.σ j)) s.u
      (𝓝 (∫ z, z^n ∂disp (s.perform X (s.table e f)) (s.perform X (s.table e g)))) := by
  obtain ⟨C,hC⟩ := (g-f).bound
  exact moment_limit s.u (B.pull s.σ) (fun j =>
    show 0 < B.card (s.σ j) from e.card (s.σ j) ▸ X.pos _)
    (fun j b => g (s.σ j) b - f (s.σ j) b) C (fun _ _ => hC ..)
    _ (s.mgf X e f g) n

theorem vol_table :
    Tendsto (fun j => (∑ b, f (s.σ j) b) / B.card (s.σ j)) s.u
      (𝓝 (vol (s.perform X (s.table e f)))) := by
  simpa [disp_mean,perform_table_zero] using s.moment_table X e 0 f 1

theorem dist_table :
    Tendsto (fun j => (∑ b, (f (s.σ j) b - g (s.σ j) b)^2) / B.card (s.σ j)) s.u
      (𝓝 (dist (s.perform X (s.table e f)) (s.perform X (s.table e g)) ^ 2)) := by
  rw [dist_comm, ← (H2.near _ _).disp_sq]
  exact s.moment_table X e g f 2

end SiteMap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
