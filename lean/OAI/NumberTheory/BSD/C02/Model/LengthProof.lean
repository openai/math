module
public import OAI.NumberTheory.BSD.C02.Model.LatFacts
public import OAI.NumberTheory.BSD.C02.Model.BoxFacts
public import OAI.NumberTheory.BSD.C02.Model.SlotFacts
import OAI.NumberTheory.BSD.C02.Model.SumLim
import OAI.NumberTheory.BSD.C02.Model.Riemann
import OAI.NumberTheory.BSD.C02.Model.DLen
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.C02.Model.SlotAlgebra

/-!
# Length and displacement formulas for local lattices
-/

noncomputable section
set_option autoImplicit false

/-!
## Local lattice length and displacement formulas

The discrete prism result supplies a length for each cell; for
constant-duration lattices it depends only on normalized duration,
so the Riemann sums give its limit. This also bounds all other lengths,
and length formulas pass to the limit.

For displacement we prove continuity, using lattice operations to
bound changes in length by their cost against the whole free module.
We then calculate displacement under a shift, using cancellation of
two integrals up to an affine correction.
-/

namespace OAI.NumberTheory.BSD.C02

open MeasureTheory Filter Topology
open Tower

variable [BoxFacts]

namespace LatProof

variable {K : NF} {v : K.Pl} {s : Scale} (T : Tower v) (X : Coord s) (k : ℕ)

private lemma rect_dfin (h n c) : DFin ⊤ (T.rect X k h n c) :=
  ((T.P n).dLen_liftSub_top ..).1

private lemma sumLim_rect {h : ℝ} (hh : 0 ≤ h) :
    SumLim s v.1 (fun n c => (T.P n).dlen ⊤ (T.rect X k h n c)) (h * T.rate X k) := by
  have eq : h * T.rate X k = X.mult * k * (h * Real.log v.1.val) := by
    rw [rate, Coord.lab_rate, Modulus.digit_w]
    ac_rfl
  rw [eq]
  refine SumLim.of_factor (X.tendsto_mult.mul_const _) (T.tendsto_dval hh) ?_
  refine .of_forall fun n c => ?_
  rw [rect, ((T.P n).dLen_liftSub_top ..).2, Nat.card_eq_fintype_card,
      Nat.cast_mul, dval]
  field_simp

variable {T X k} (U V : T.Lat X k)

private lemma dfin : ∀ᶠ n in divF, ∀ c, DFin ⊤ (U.app n c) := by
  obtain ⟨h, _, e⟩ := U.bd
  exact e.mono fun n en c => (rect_dfin T X k h n c).mono le_rfl (en c)

omit [BoxFacts] in
private lemma cell_nonneg : ∀ᶠ n in divF, ∀ c, 0 ≤ U.dlenCell V n c :=
  .of_forall fun n _ => (T.P n).dlen_nonneg _ _

private lemma sumLim : SumLim s v.1 (U.dlenCell V) (U.dlen V) := by
  obtain ⟨h, hh, e⟩ := V.bd
  refine (SumLim.zero ..).lim_of_between (sumLim_rect T X k hh) (cell_nonneg U V) ?_
  filter_upwards [e] with n en c
  exact (T.P n).dlen_mono (rect_dfin T X k h n c) le_top (en c)

private lemma sumLim_col :
    SumLim s v.1 (fun n c => (T.P n).dlen ⊤ (U.app n c)) U.col :=
  U.sumLim_col_of (sumLim ⊤ U)

private lemma nonneg : 0 ≤ U.dlen V :=
  (SumLim.zero ..).le (sumLim U V) (cell_nonneg U V)

private lemma zero_of_le {U V : T.Lat X k} (h : U ≤ V) : U.dlen V = 0 :=
  (sumLim U V).eq (SumLim.zero ..) <|
    (Lat.le_def.mp h).mono fun n hn c => (T.P n).dlen_of_le (hn c)

private lemma eq_inf : U.dlen V = (U ⊓ V).col - U.col := by
  refine (sumLim U V).eq ((sumLim_col _).sub (sumLim_col _)) ?_
  filter_upwards [dfin U, dfin V, U.eventually_inf V] with n a b e c
  rw [e c]
  exact (T.P n).dlen_eq_inf (a c) (b c)

private lemma eq_sup : U.dlen V = V.col - (U ⊔ V).col := by
  refine (sumLim U V).eq ((sumLim_col _).sub (sumLim_col _)) ?_
  filter_upwards [dfin V, U.eventually_sup V] with n b e c
  rw [e c]
  exact (T.P n).dlen_eq_sup _ (b c)

private lemma comap_le {Y : Coord s} (f : Tbl X Y ℤ) :
    (U.comap f).dlen (V.comap f) ≤ U.dlen V := by
  refine (sumLim ..).le (sumLim U V) ?_
  filter_upwards [dfin V, U.eventually_comap f, V.eventually_comap f] with n h a b c
  rw [Lat.dlenCell, a c, b c]
  exact (T.P n).dlen_comap_le ((h c).mono le_top le_rfl) _

private lemma dlen_shift (t : ℝ) : (U.shift t).dlen (V.shift t) = U.dlen V := by
  refine (sumLim ..).eq (sumLim U V) ?_
  filter_upwards [V.eventually_pSub, U.eventually_shift t, V.eventually_shift t]
    with n h a b c
  rw [Lat.dlenCell, a c, b c]
  exact (T.P n).dlen_liftSub (h c) _

private lemma anchor_col {t : ℝ} (ht : 0 ≤ t) :
    (T.anchor X k t).col = t * T.rate X k := by
  refine (sumLim_col _).eq (sumLim_rect T X k ht) ?_
  filter_upwards [T.eventually_anchor X k t] with n e c
  rw [e c]

private lemma col_shift {t : ℝ} (ht : 0 ≤ t) :
    (U.shift t).col = U.col + t * T.rate X k := by
  rw [← sub_eq_iff_eq_add, ← anchor_col ht]
  have e := dlen_shift ⊤ U t
  rwa [shift_top, eq_inf, inf_eq_right.mpr (U.shift_le_anchor t)] at e

private lemma continuous_col :
    Continuous (fun t => (U.shift t).col) := by
  have h : Continuous (fun t => U.col + max t 0 * T.rate X k) :=
    continuous_const.add ((continuous_id.max continuous_const).mul continuous_const)
  exact h.congr fun t => by simpa only [U.shift_max_zero] using (col_shift U (le_max_right t 0)).symm

private lemma col_anti : Antitone (Lat.col : T.Lat X k → ℝ) := by
  intro U V h
  have a := nonneg V U
  rwa [eq_sup, sup_eq_left.mpr h, sub_nonneg] at a

private lemma dlen_dist {A B : T.Lat X k} (h : A ≤ B) :
    dist (A.dlen V) (B.dlen V) ≤ dist A.col B.col := by
  have h₁ : A.dlen V ≤ B.dlen V := by
    rw [eq_sup, eq_sup]
    exact sub_le_sub_left (col_anti (sup_le_sup_right h _)) _
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h₁),
    abs_of_nonneg (sub_nonneg.mpr (col_anti h)), eq_inf, eq_inf]
  cash only [col_anti (inf_le_inf_right V h)]

private lemma continuous :
    Continuous (fun t => (U.shift t).dlen V) := by
  refine continuous_iff_continuousAt.mpr fun t => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp ((continuous_col U).tendsto t) ε hε] with r hr
  refine lt_of_le_of_lt ?_ hr
  rcases le_total t r with h|h
  · exact dlen_dist V (U.shift_anti h)
  · rw [dist_comm, dist_comm _ (U.shift t).col]
    exact dlen_dist V (U.shift_anti h)

private def tail (s : ℝ) : ℝ := (U.shift s).dlen V

open Set

private lemma intOn : IntegrableOn (tail U V) (Ioi 0) := by
  obtain ⟨h, hh, e⟩ := V.exists_anchor
  rw [← Ioc_union_Ioi_eq_Ioi hh]
  refine (continuous U V).integrableOn_Ioc.union ?_
  refine integrableOn_zero.congr_fun ?_ measurableSet_Ioi
  intro t ht
  exact (zero_of_le ((U.shift_le_anchor t).trans ((T.anchor_anti X k ht.le).trans e))).symm

/-- Contribution of one direction to displacement. -/
private def cost : ℝ := ∫ t in Ioi 0, tail U V t

private lemma dsq : U.dsq V = 2 * (cost U V + cost V U) :=
  congrArg (2 * ·) (integral_add (intOn U V) (intOn V U))

variable {h : ℝ}

private lemma cut (A B : T.Lat X k) (hh : 0 ≤ h)
    (he : ∀ t, 0 ≤ t → tail U V (h + t) = tail A B t) :
    cost U V - cost A B = ∫ t in 0..h, tail U V t := by
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (intOn U V) hh]
  have e := (measurePreserving_add_left volume h).setIntegral_preimage_emb
    (Homeomorph.addLeft h).measurableEmbedding (tail U V) (Ioi h)
  rw [show (fun t => h + t) ⁻¹' Ioi h = Ioi 0 by ext; simp] at e
  have e' : cost A B = ∫ t in Ioi h, tail U V t := by
    rw [← e]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (he t ht.le).symm
  rw [e']
  rfl

private lemma cost_shift_l (hh : 0 ≤ h) :
    cost U V - cost (U.shift h) V = ∫ t in 0..h, tail U V t :=
  cut _ _ _ _ hh fun t ht => by rw [tail, tail, Lat.shift_shift _ hh ht]

private lemma cost_shift_r (hh : 0 ≤ h) :
    cost V (U.shift h) - cost V U = ∫ t in 0..h, tail V (U.shift h) (h-t) := by
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  refine cut _ _ _ _ hh fun t ht => ?_
  rw [tail, tail, add_comm, ← Lat.shift_shift _ ht hh, dlen_shift]

private lemma correction {t : ℝ} (ht : t ∈ Icc 0 h) :
    tail V (U.shift h) (h-t) - tail U V t =
      U.col - V.col + t * T.rate X k := by
  have e : (U.shift t).shift (h-t) = U.shift h := by
    rw [Lat.shift_shift _ ht.1 (sub_nonneg.mpr ht.2), add_sub_cancel]
  rw [tail, tail, ← e, dlen_shift, eq_inf, eq_inf, inf_comm, col_shift _ ht.1]
  cash only

omit [BoxFacts] in
private lemma affine (a b h : ℝ) :
    (∫ t in 0..h, a + t * b) = h * a + (h^2 / 2) * b := by
  have f : Continuous (fun t => t * b) := continuous_id'.mul continuous_const
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (f.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
  simp

private lemma cost_shift (hh : 0 ≤ h) :
    cost V (U.shift h) - cost V U - (cost U V - cost (U.shift h) V) =
      h * (U.col - V.col) + (h^2 / 2) * T.rate X k := by
  rw [cost_shift_l _ _ hh, cost_shift_r _ _ hh,
    ← intervalIntegral.integral_sub, ← affine]
  · exact intervalIntegral.integral_congr fun t ht =>
      correction U V (by rwa [uIcc_of_le hh] at ht)
  · exact ((continuous V (U.shift h)).comp
      (continuous_const.sub continuous_id)).intervalIntegrable _ _
  · exact (continuous U V).intervalIntegrable _ _

private lemma dsq_shift_left (hh : 0 ≤ h) :
    (U.shift h).dsq V = U.dsq V + 2 * h * (U.col - V.col) + h^2 * T.rate X k := by
  rw [dsq, dsq]
  cash only [cost_shift U V hh]

end LatProof

public theorem latFacts : LatFacts where
  tendsto_dlen U V := LatProof.sumLim U V
  dlen_nonneg := LatProof.nonneg
  dlen_zero_of_le := LatProof.zero_of_le
  dlen_eq_inf := LatProof.eq_inf
  dlen_eq_sup := LatProof.eq_sup
  dlen_shift := LatProof.dlen_shift
  dlen_comap_le U V f := LatProof.comap_le U V f
  col_shift := LatProof.col_shift
  continuous_dlen_shift := LatProof.continuous
  integrableOn_dlen_shift := LatProof.intOn
  dsq_shift_left := LatProof.dsq_shift_left

end OAI.NumberTheory.BSD.C02

/-!
## Slot lattice formulas

This proves `SlotFacts`. We calculate via the ideal presentations
(`Staged`), using the timing and rectangle theory for a single cell.
Lengths then follow from Riemann sums; only the active cells contribute.
-/

namespace OAI.NumberTheory.BSD.C02

open Filter Topology RankCircuits RankCircuits.WPrism Tower

namespace SlotProof

variable {K F : NF} {v : K.Pl} (T : Tower v)
  (leF : F ≤ K) {s : Scale} (X : Coord s)

/-! ### Containment and frequency subdivision -/

private lemma anti (k : ℕ)
    {B B' : Box} {A A' : Finset F.Gal} {D D' : ℝ}
    (hB : B ≤ B') (hA : A ⊆ A') (hD : D ≤ D') :
    T.slot leF X k B' A' D' ≤ T.slot leF X k B A D := by
  apply T.slot_le_of_box
  filter_upwards [T.d_mono hD] with n hn c
  by_cases h : T.Lit B.band c
  · obtain ⟨j, hj⟩ := h
    rw [T.slotBox_eq leF B A D hj,
      T.slotBox_eq leF B' A' D' (hj.mono hB.1)]
    refine box_mono ?_ (pow_dvd_pow _ (hn c))
    exact (pow_dvd_pow_of_dvd ((T.packet n leF).block_dvd j hA) _).trans
      (pow_dvd_pow _ (thick_mono hB.2 n))
  · rw [T.slotBox_top leF B A D h]
    exact le_top

private lemma empty (k : ℕ) (B : Box) (D : ℝ) :
    T.slot leF X k B ∅ D = ⊤ := by
  refine (T.staged_slot leF X k B ∅ D).eq .top (.of_forall fun n c => ?_)
  have h : T.slotBox leF B ∅ D n c = ⊤ := by
    by_cases h : T.Lit B.band c
    · obtain ⟨j, hj⟩ := h
      rw [T.slotBox_eq leF B ∅ D hj, BranchPacket.block, Finset.prod_empty, one_pow,
        Ideal.eq_top_iff_one]
      exact box_left _ _
    · exact T.slotBox_top leF B ∅ D h
  rw [h, top_sup_eq]

private lemma parts (k : ℕ) {B : Box} (A : Finset F.Gal) (D : ℝ)
    {s₀ : Finset Band} (h : Band.Parts s₀ B.band.lo B.band.hi) :
    T.slot leF X k B A D = s₀.inf (fun I => T.slot leF X k { B with band := I } A D) := by
  apply le_antisymm
  · exact Finset.le_inf fun I hI => anti T leF X k ⟨h.sub hI, le_rfl⟩ (by rfl) le_rfl
  refine (Staged.finset_inf (fun I => T.staged_slot leF X k _ A D) _).le
    (T.staged_slot ..) (.of_forall fun n c => ?_)
  by_cases g : T.Lit B.band c
  · obtain ⟨j, hj⟩ := g
    obtain ⟨I, hI, hj'⟩ := (active_parts h).mp hj
    refine le_trans (Finset.inf_le hI) ?_
    rw [T.slotBox_eq leF B A D hj, T.slotBox_eq leF { B with band := I } A D hj']
  · rw [T.slotBox_top leF B A D g, top_sup_eq]
    exact le_top

private lemma col_inf [LatFacts] (k : ℕ)
    {ι : Type} (s₀ : Finset ι) (B : ι → Box) (A : ι → Finset F.Gal) (D : ℝ)
    (hdis : ∀ i ∈ s₀, ∀ j ∈ s₀, i ≠ j → ∀ m : ℤ,
      (B i).band.Apart ((B j).band.shift (m * Real.log v.1.val))) :
    (s₀.inf (fun i => T.slot leF X k (B i) (A i) D)).col =
      ∑ i ∈ s₀, (T.slot leF X k (B i) (A i) D).col := by
  classical
  induction s₀ using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.sum_empty, Lat.col_top]
  | insert i s₀ hi ih =>
    have e : T.slot leF X k (B i) (A i) D ⊔
        s₀.inf (fun j => T.slot leF X k (B j) (A j) D) = ⊤ := by
      have H j := T.staged_slot leF X k (B j) (A j) D
      refine ((H i).sup (.finset_inf H s₀)).eq .top (.of_forall fun n c => ?_)
      by_cases h : T.Lit (B i).band c
      · obtain ⟨r, hr⟩ := h
        refine top_unique <| le_sup_of_le_right <| Finset.le_inf fun j hj => ?_
        have g : ¬ T.Lit (B j).band c := by
          rintro ⟨r', hr'⟩
          have t := hr'.shift (r'.val - r.val)
          rw [sub_sub_cancel] at t
          exact hr.not_apart t (hdis i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj)
            (ne_of_mem_of_not_mem hj hi).symm _)
        rw [T.slotBox_top leF (B j) _ D g, top_sup_eq]
      · rw [T.slotBox_top leF (B i) _ D h, top_sup_eq, top_sup_eq]
    rw [Finset.inf_insert, Finset.sum_insert hi, ← ih
        (fun j hj m hm => hdis j (Finset.mem_insert_of_mem hj) m (Finset.mem_insert_of_mem hm)),
        ← Lat.col_modular, e, Lat.col_top, add_zero]

/-! ### Sufficient precision -/

variable {k : ℕ} {B : Box} (A : Finset F.Gal) {D : ℝ}

private lemma short (hD : 0 ≤ D) {t : ℝ} (e : ℕ+ → ℕ)
    (ht : Tendsto (fun n => (e n : ℝ) * Real.log v.1.val / n) divF (𝓝 t))
    (hshort : D < (t - B.h * Real.log v.1.val) * B.band.lower) :
    ∀ᶠ n in divF, ∀ c, (v.1.val : (T.P n).C F)^e n ∈ T.slotBox leF B A D n c := by
  filter_upwards [T.radix_layers B.band hD (tendsto_thick B.pos.le) ht hshort]
    with n hn c
  by_cases h : T.Lit B.band c
  · obtain ⟨j, hj⟩ := h
    rw [T.slotBox_eq leF B A D hj]
    obtain ⟨a, b⟩ := hn c j hj
    exact (T.packet n leF).p_mem j A a b
  · rw [T.slotBox_top leF B A D h]
    trivial

private lemma p_le (hD : 0 ≤ D) (he : Enough v.1 k B D) :
    ∀ᶠ n in divF, ∀ c, T.pIdeal F k n ≤ T.slotBox leF B A D n c := by
  have ht : Tendsto (fun n : ℕ+ => (↑(n.val * k) : ℝ) * Real.log v.1.val / n)
      divF (𝓝 (k * Real.log v.1.val)) :=
    tendsto_const_nhds.congr fun n => by
      rw [Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
  have hs : D < (k * Real.log v.1.val - B.h * Real.log v.1.val) * B.band.lower := by
    have hp : 0 < Real.log v.1.val := Real.log_pos (by exact_mod_cast v.1.property.one_lt)
    cash only [he, hp, B.band.lower_pos] unfold [Enough]
  filter_upwards [short T leF A hD (fun n => n.val * k) ht hs]
    with n hn c using (Ideal.span_singleton_le_iff_mem _).mpr (hn c)

private lemma staged (hD : 0 ≤ D) (he : Enough v.1 k B D) :
    T.Staged (T.slot leF X k B A D) (T.slotBox leF B A D) :=
  (T.staged_slot ..).congr <| (p_le T leF A hD he).mono fun _ e c => sup_eq_left.mpr (e c)

private lemma eventually_ker (hD : 0 ≤ D) (he : Enough v.1 k B D) :
    ∀ᶠ n in divF, ∀ c, (T.slot leF X k B A D).app n c = T.slotKer leF X B A D n c :=
  staged T leF X A hD he

/-! ### Cutting by duration -/

variable {R : Type} [CommRing R]

private lemma box_sup {x y z : R} (h : z ∈ box x y) :
    box x z ⊔ Ideal.span {y} = box x y := by
  refine le_antisymm (sup_le (box_le (box_left _ _) h)
    ((Ideal.span_singleton_le_iff_mem _).mpr (box_right _ _))) ?_
  exact box_le (Submodule.mem_sup_left (box_left _ _))
    (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))

private lemma box_inf {x y z : R} (h : Bi x y) :
    box x (y*z) ⊓ Ideal.span {y} = Ideal.span {y} * box x z := by
  ext a
  rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨ha, b, rfl⟩
    exact ⟨b, h.box_cancel.mp ha, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨h.box_cancel.mpr hb, dvd_mul_right _ _⟩

set_option backward.isDefEq.respectTransparency false in
private lemma cut {D' : ℝ} (hD : 0 ≤ D) (hD' : 0 ≤ D') (he : Enough v.1 k B (D + D')) :
    T.slot leF X k B A (D + D') ⊔ T.anchor (X.base F) k D = T.slot leF X k B A D ∧
    T.slot leF X k B A (D + D') ⊓ T.anchor (X.base F) k D =
      (T.slot leF X k B A D').shift D := by
  have h := staged T leF X A (add_nonneg hD hD') he
  have a := T.staged_anchor F X k D
  constructor
  · refine (h.sup a).eq (T.staged_slot ..) ?_
    filter_upwards [T.d_add D D' hD hD'] with n hadd c
    rw [← sup_assoc, slotBox, slotBox, dIdeal, hadd, pow_add, box_sup]
    exact box_of_dvd_right _ (dvd_mul_right ..)
  · have g := staged T leF X A hD' (he.duration (le_add_of_nonneg_left hD))
    refine (h.inf a).eq (g.shift D) ?_
    filter_upwards [T.d_add D D' hD hD', p_le T leF A (add_nonneg hD hD') he]
      with n hadd hp c
    rw [← inf_sup_assoc_of_le _ (hp c), slotBox, slotBox, dIdeal, hadd, pow_add, box_inf]
    exact (T.bi_slotFactor leF B A c).powers _ _

/-! ### Slot colength -/

set_option backward.isDefEq.respectTransparency false in
private lemma col [LatFacts] (hD : 0 ≤ D) (he : Enough v.1 k B D) :
    (T.slot leF X k B A D).col = D * X.mult * A.card * B.m := by
  have e : D * X.mult * A.card * B.m =
      X.mult * A.card * B.h * (D * B.band.ell) := by rw [Box.m]; ac_rfl
  rw [e]
  refine tendsto_nhds_unique (staged T leF X A hD he).sumLim_col ?_
  refine SumLim.of_factor ((X.tendsto_mult.mul_const _).mul (tendsto_thick B.pos.le))
    (T.tendsto_active_dval B.band hD) ?_
  filter_upwards [T.eventually_lit B.band] with n lit c
  by_cases h : T.Lit B.band c
  · rw [ite_eq_left ((lit c).mp h)]
    obtain ⟨j, hj⟩ := h
    rw [T.slotBox_eq leF B A D hj, ((T.packet n leF).dLen_block_u ..).2, dval]
    simp only [div_eq_mul_inv, pow_two, mul_inv_rev]
    ac_rfl
  · rw [ite_eq_right (mt (lit c).mpr h), T.slotBox_top leF B A D h,
      RingPrism.dlen_of_le _ le_rfl, mul_zero, zero_div, mul_zero]

/-! ### Radix action -/

set_option backward.isDefEq.respectTransparency false in
private lemma killed (k : ℕ) (B : Box) (A : Finset F.Gal)
    {D t : ℝ} (e : ℕ+ → ℕ)
    (ht : Tendsto (fun n => (e n : ℝ) * Real.log v.1.val / n) divF (𝓝 t))
    (hshort : D < (t - B.h * Real.log v.1.val) * B.band.lower) :
    (T.slot leF X k B A D).comap (Tbl.scalar _ (fun n => (v.1.val : ℤ)^e n)) = ⊤ := by
  rcases le_total D 0 with hd|hd
  · rw [T.slot_top_of_nonpos (hd := hd), Tower.comap_top]
  refine ((T.staged_slot ..).comap_scalar _).eq .top ?_
  filter_upwards [short T leF A hd e ht hshort] with n hn c
  refine top_unique fun x _ => ?_
  rw [Submodule.mem_comap, Int.cast_pow, Int.cast_natCast]
  exact Submodule.mem_sup_left (Ideal.mul_mem_right x _ (hn c))

private lemma col_comap_cell {p : Nat.Primes} (P : RingPrism p) {x y z : R}
    (f : DFin ⊤ (box x z)) (h : z ∈ box x y) :
    P.dlen ⊤ (box x z) -
      P.dlen ⊤ (Submodule.comap (LinearMap.mulLeft R y) (box x z)) =
      P.dlen ⊤ (box x y) := by
  have range : (LinearMap.mulLeft R y).range = Ideal.span {y} := by
    ext t
    rw [LinearMap.mem_range, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  rw [RingPrism.dlen_comap, Submodule.map_top, range,
    P.dlen_eq_sup (Ideal.span {y}) f, sub_sub_cancel, sup_comm, box_sup h]

set_option backward.isDefEq.respectTransparency false in
private lemma col_comap [LatFacts] (hD : 0 ≤ D) (he : Enough v.1 k B D)
    {t : ℝ} (e : ℕ+ → ℕ)
    (ht : Tendsto (fun n => (e n : ℝ) * Real.log v.1.val / n) divF (𝓝 t))
    (hlong : (t + B.h * Real.log v.1.val) * B.band.upper < D) :
    ((T.slot leF X k B A D).comap (Tbl.scalar _ (fun n => (v.1.val : ℤ)^e n))).col =
      (T.slot leF X k B A D).col - t * X.mult * A.card * B.M := by
  have eq : t * X.mult * A.card * B.M =
      t * X.mult * A.card * B.h * (B.band.upper - B.band.lower) := by rw [Box.M, ← mul_assoc]
  have hs := staged T leF X A hD he
  rw [eq]
  symm
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]
  refine tendsto_nhds_unique (hs.sumLim_col.sub (hs.comap_scalar _).sumLim_col) ?_
  refine SumLim.of_factor
    (((ht.mul X.tendsto_mult).mul_const _).mul (tendsto_thick B.pos.le))
    (Cell.tendsto_scale v.1 B.band) ?_
  filter_upwards [T.eventually_lit B.band,
    T.long_layers B.band hD (tendsto_thick B.pos.le) ht hlong] with n lit long c
  rw [← mul_sub]
  by_cases h : T.Lit B.band c
  · obtain ⟨j, hj⟩ := h
    rw [Cell.scale_active _ _ hj, T.slotBox_eq leF B A D hj, Int.cast_pow, Int.cast_natCast,
      col_comap_cell _ ((T.packet n leF).dLen_block_u ..).1
        ((T.packet n leF).u_mem j A (long c j hj)),
      ((T.packet n leF).dLen_block_p ..).2]
    have perm (a b c d e : ℝ) : a*b*c*d*e = a*(b*e)*c*d := by ac_rfl
    rw [perm _ ((T.P n).e j : ℝ), (T.P n).e_mul]
    simp only [div_eq_mul_inv, pow_two, mul_inv_rev]
    ac_rfl
  · rw [Cell.scale, dite_eq_right (mt (lit c).mpr h), T.slotBox_top leF B A D h,
      Submodule.comap_top, sub_self, mul_zero, zero_div, mul_zero]

private lemma other {T : Tower v} {X : Coord s} (U : T.Lat X k)
    {q : Nat.Primes} (hne : q ≠ v.1) (e : ℕ+ → ℕ) :
    U.comap (Tbl.scalar _ (fun n => (q.val : ℤ)^e n)) = U := by
  apply Lat.ext
  filter_upwards [U.eventually_comap (Tbl.scalar _ (fun n => (q.val : ℤ)^e n))]
    with n h c
  ext x
  rw [h c, Submodule.mem_comap, act_scalar, Int.cast_pow, Int.cast_natCast]
  have hu : IsUnit (q.val : T.R n) :=
    (T.packet n le_rfl).bp.nat_unit q.val fun d => hne <| Subtype.ext <|
      ((Nat.prime_dvd_prime_iff_eq v.1.property q.property).mp d).symm
  exact Submodule.smul_mem_iff_of_isUnit _ (hu.pow _)

end SlotProof

public theorem slotFacts [LatFacts] : SlotFacts where
  eventually_slotKer T leF _ X _ _ _ A hD he := SlotProof.eventually_ker T leF X A hD he
  col_slot T leF _ X _ _ _ A hD he := SlotProof.col T leF X A hD he
  slot_anti T leF _ X k := SlotProof.anti T leF X k
  slot_empty T leF _ X := SlotProof.empty T leF X
  slot_cut T leF _ X _ _ A _ _ hD hD' he := SlotProof.cut T leF X A hD hD' he
  col_inf_slot T leF _ X k := SlotProof.col_inf T leF X k
  slot_parts T leF _ X k := SlotProof.parts T leF X k
  slot_killed T leF _ X := SlotProof.killed T leF X
  col_comap_slot T leF _ X _ _ _ A hD he := SlotProof.col_comap T leF X A hD he
  comap_other U := SlotProof.other U

end OAI.NumberTheory.BSD.C02
