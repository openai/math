module

public import OAI.NumberTheory.BSD.C04.G.B.Geometry
public import OAI.NumberTheory.BSD.C04.G.A.Width

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.G

open Set MeasureTheory Filter

namespace Scale

section

variable {ι : Type} [Fintype ι]

def moment (w : ι → ℝ) (f : ℝ → ℝ) :=
  ∫ x, f (max (1 - ∑ i, w i * x i) 0) ∂cube ι

lemma weighted (w : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    weightedCall w t = moment w (fun x => max (x - t) 0) := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← max_sub_sub_right, max_assoc, max_eq_right (sub_nonpos.mpr ht), sub_right_comm]

variable {f : ℝ → ℝ}

lemma axis (f : ℝ → ℝ) (hf : Continuous f) (z : f 0 = 0)
    {w r : ℝ} (h : 1 ≤ w) (hr : 0 ≤ r) :
    (∫ t in (0:ℝ)..1, f (max (1 - (w * t + r)) 0)) =
      w⁻¹ * ∫ t in (0:ℝ)..1, f (max (1 - (1 * t + r)) 0) := by
  let g t := f (max (1 - (t + r)) 0)
  have cg : Continuous g := by unfold g; fun_prop
  simp_rw [one_mul]
  change (∫ t in (0:ℝ)..1, g (w*t)) = _ * ∫ t in (0:ℝ)..1, g t
  rw [intervalIntegral.integral_comp_mul_left g (zero_lt_one.trans_le h).ne',
    mul_zero, mul_one, smul_eq_mul,
    ← intervalIntegral.integral_add_adjacent_intervals
      (cg.intervalIntegrable 0 1) (cg.intervalIntegrable 1 w)]
  have e : ∫ t in (1:ℝ)..w, g t = ∫ _ in (1:ℝ)..w, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    intro t ht
    exact (congrArg f (max_eq_right (sub_nonpos.mpr (ht.1.trans (le_add_of_nonneg_right hr))))).trans z
  rw [e, intervalIntegral.integral_zero, add_zero]

lemma change_axis (hf : Continuous f) (z : f 0 = 0)
    {w w' : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (i : ι) (hi : 1 ≤ w i)
    (h : ∀ j, j ≠ i → w' j = w j) (one : w' i = 1) :
    moment w f = (w i)⁻¹ * moment w' f := by
  classical
  unfold moment
  conv_lhs => rw [cube_integral_update i (cube_integrable (by fun_prop))]
  conv_rhs => rw [cube_integral_update i (cube_integrable (by fun_prop))]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_cube] with x hx
  let r := ∑ j ∈ Finset.univ.erase i, w j * x j
  have hr : 0 ≤ r := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hx j).1.le
  have e (v : ι → ℝ) (hv : ∀ j, j ≠ i → v j = w j) (t : ℝ) :
      ∑ j, v j * Function.update x i t j = v i * t + r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1, hv j (Finset.mem_erase.mp hj).1]
  simp_rw [e w (fun _ _ => rfl), e w' h, one]
  exact axis f hf z hi hr

lemma large (hf : Continuous f) (z : f 0 = 0)
    {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) :
    moment w f = (∏ i, (w i)⁻¹) * ∫ x, f (simplexScore x) ∂cube ι := by
  classical
  let v (s : Finset ι) (i : ι) := if i ∈ s then w i else 1
  have e (s : Finset ι) : moment (v s) f =
      (∏ i ∈ s, (w i)⁻¹) * ∫ x, f (simplexScore x) ∂cube ι := by
    induction s using Finset.induction_on with
    | empty => simp [moment, v, simplexScore]
    | @insert i s h ih =>
      have e : v (insert i s) i = w i := ite_eq_left (Finset.mem_insert_self ..)
      rw [change_axis hf z _ i (by rw [e]; exact hw i) (w' := v s),
        e, ih, Finset.prod_insert h, mul_assoc]
      · intro j h; simp [v, h]
      · exact ite_eq_right h
      · intro i
        dsimp [v]
        split
        · exact zero_le_one.trans (hw i)
        · exact zero_le_one
  have h := e Finset.univ
  rwa [show v Finset.univ = w from funext fun _ => ite_eq_left (Finset.mem_univ _)] at h

end

lemma unit_scale {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (fun t => a*t) unitIntervalLaw (axisMeasure a) := by
  have hm : Measurable (fun t => a*t) := by fun_prop
  refine ⟨hm, ?_⟩
  have e : (fun t => a*t) ⁻¹' Ioo 0 a = Ioo 0 1 := by
    ext t
    simpa [mem_preimage] using and_congr
      (mul_lt_mul_iff_right₀ (a := a) (b := (0:ℝ)) (c := t) ha)
      (mul_lt_mul_iff_right₀ (a := a) (b := t) (c := (1:ℝ)) ha)
  rw [unitIntervalLaw, ← e, ← Measure.restrict_map hm measurableSet_Ioo,
      Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha),
      Measure.restrict_smul, axisMeasure]

variable {n : ℕ}

lemma to_age {h R : ℝ} (hh : 0 < h) (hr : 0 < R) :
    MeasurePreserving
      (fun x : Fin (n+1) → ℝ => (h * x 0, fun i => R * x i.succ))
      (cube (Fin (n+1))) (ageMeasure h (fun _ : Fin n => R)) := by
  have hm := ((unit_scale hh).prod
    (measurePreserving_pi _ _ (fun _ : Fin n => unit_scale hr))).comp
      (measurePreserving_piFinSuccAbove (fun _ => unitIntervalLaw) 0)
  change MeasurePreserving
      (fun x : Fin (n+1) → ℝ => (h * x 0, fun i => R * x ((0 : Fin (n+1)).succAbove i)))
      (cube (Fin (n+1))) (ageMeasure h (fun _ : Fin n => R)) at hm
  simpa using hm

def ageWeight (R : ℝ) (s : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cases 1 (fun i => R * s i)

lemma shape_moment {h R : ℝ} (hh : 0 < h) (hr : 0 < R) (s : Fin n → ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f (shapeScore h s x) ∂ageMeasure h (fun _ => R)) =
      moment (ageWeight R s) f := by
  have hc : Continuous (fun x => f (shapeScore h s x)) := hf.comp (continuous_shapeScore (h := h) (s := s))
  rw [← (to_age hh hr).map_eq, integral_map (to_age hh hr).measurable.aemeasurable
      hc.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [Fin.sum_univ_succ, ageWeight, Fin.cases_zero, one_mul, sub_add_eq_sub_sub,
    shapeScore]
  rw [mul_div_cancel_left₀ _ hh.ne']
  congr 3
  exact Finset.sum_congr rfl fun i _ => by dsimp only; rw [ageWeight, Fin.cases_succ]; ring

variable {b : GRW}

open scoped Round in
lemma small (r : Round b) (j : r.J) (B : Box) (hh : B.h = r.ell j)
    {f : ℝ → ℝ} (hf : Continuous f) (z : f 0 = 0) :
    B.m / (b.W * (r.d:ℝ)) *
        (∫ x, f (shapeScore B.h (r.smallSlope j) x) ∂ageMeasure B.h (fun _ => b.R)) =
      (B.band.ell / r.ell j) *
        ((∫ x, f (simplexScore x) ∂cube (Fin b.D)) * r.vprod j) := by
  have hw : ∀ i, 1 ≤ ageWeight b.R (r.smallSlope j) i := by
    intro i
    cases i using Fin.cases with
    | zero => rw [ageWeight, Fin.cases_zero]
    | succ i =>
      rw [ageWeight, Fin.cases_succ]
      money
  have e (i : Fin b.g) :
      (ageWeight b.R (r.smallSlope j) i.succ)⁻¹ = r.v j i.succ := by
    rw [ageWeight, Fin.cases_succ, Round.smallSlope, ← div_eq_mul_inv, inv_div, r.v_succ]
  rw [shape_moment B.pos (by money) _ hf, large hf z hw, Round.vprod,
      Fin.prod_univ_succ, ageWeight, Fin.cases_zero, inv_one, one_mul,
      Fin.prod_univ_succ (r.v j), r.v_zero]
  simp_rw [e]
  have ratio : B.m = (B.band.ell / r.ell j) * (r.ell j)^2 := by
    rw [Box.m, hh, pow_two, ← mul_assoc, div_mul_cancel₀ _ (r.ell_pos j).ne', mul_comm]
  rw [ratio]
  ring

open RankCircuits.EC C02

variable {E : Geo}

/-- Generator costs for recovery. -/
def price (t : ℝ) : ProbeGen E b → ℝ
  | .digit .. => (1-t)^2 / 2
  | .shape B c _ s .. =>
    B.m / (b.W * (c.F.deg:ℝ)) *
      ∫ x, max (shapeScore B.h s x - t) 0 ∂ageMeasure B.h (fun _ => b.R)

/-- Band factor loss. -/
def loss : ProbeGen E b → ℝ
  | .digit .. => 0
  | .shape B .. => B.band.ell

open Real in
private lemma loss_le {x : ℝ} (h : 0 ≤ x) :
    (1-x)*x ≤ 1 - exp (-x) := by
  rw [exp_neg, le_sub_comm, ← one_div, div_le_iff₀ (exp_pos x)]
  have p : 0 ≤ 1 - (1-x)*x := by linarith only [sq_nonneg (x - 1/2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp x) p)
  linarith only [pow_nonneg h 3]

lemma cost {t : ℝ} (ht : t ∈ Icc 0 1) (g : ProbeGen E b) :
    (1 - loss g) * price t g ≤ weightedCall g.w t := by
  cases g with
  | digit p hp =>
    rw [loss, price, ProbeGen.w, weightedCall, sub_zero, one_mul]
    simp only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul, one_mul,
      Finset.sum_const_zero, add_zero]
    have h : MeasurePreserving (fun x => x 0) (cube (Fin b.D)) unitIntervalLaw :=
      measurePreserving_eval _ 0
    rw [← integral_triangle (1-t) (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1),
      ← integral_unitIntervalLaw, ← h.map_eq, integral_map h.measurable.aemeasurable
        (by fun_prop)]
  | shape B c P s hm hp hs =>
    let g : ProbeGen E b := .shape B c P s hm hp hs
    have we (j : Fin b.D) (hj : j ≠ 0) : ageWeight b.R s j = g.w j := by
      cases j using Fin.cases with
      | zero => contradiction
      | succ i => simp [ageWeight, g, ProbeGen.w]
    let f := fun x => max (x-t) 0
    have cf : Continuous f := by unfold f; fun_prop
    have z : f 0 = 0 := max_eq_right (sub_nonpos.mpr ht.1)
    have he : weightedCall g.w t =
        ((1 - Real.exp (-B.band.ell)) * B.h / (b.W * (c.F.deg:ℝ))) *
          moment (ageWeight b.R s) f := by
      rw [weighted _ ht.1, change_axis cf z g.w_nonneg 0 g.w_zero_one_le we (by simp [ageWeight])]
      simp only [g, ProbeGen.w, Fin.cases_zero, inv_inv]
    rw [loss, price, he, shape_moment B.pos (by exact_mod_cast b.R_pos) _ cf, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right
    · rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [Box.m, mul_comm B.h, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (loss_le B.band.ell_pos.le) B.pos.le
    · exact integral_nonneg fun _ => le_max_right _ _

end Scale

namespace Tiles

open ShaFiniteness HeckeWeil.AR

variable {L : Type 1} [RankLat L]

/-- Flag and box supporting it. -/
structure Tile (L : Type 1) [RankLat L] where
  box : L
  f : F L
  nonneg : 0 ≤ f
  cut_le {t : ℝ} (ht : 0 < t) : cut f t ≤ box

namespace Tile

lemma top {t : ℝ} (x : Tile L) (ht : t ≤ 0) : cut x.f t = ⊤ := by
  have h := le_iff_cut.mp x.nonneg t
  rw [cut_zero, ite_eq_left ht] at h
  exact top_unique h

variable {x y z : Tile L}

lemma inf_of_disjoint (d : Disjoint x.box y.box) : x.f ⊓ y.f = 0 := by
  refine le_antisymm (le_iff_cut.mpr fun t => ?_) (le_inf x.nonneg y.nonneg)
  rw [cut_zero]
  split
  · exact le_top
  · rename_i h
    replace h := not_le.mp h
    rw [cut_inf, (d.mono (x.cut_le h) (y.cut_le h)).eq_bot]

lemma pair_zero (d : Disjoint x.box y.box) : pair x.f y.f = 0 :=
  pair_of_disjoint (inf_of_disjoint d)

/-- One part of a bipartition. -/
structure Part (x z : Tile L) : Prop where
  le : x.box ≤ z.box
  cut_eq {t : ℝ} (ht : 0 < t) : cut x.f t = cut z.f t ⊓ x.box

structure Split (x y z : Tile L) : Prop where
  left : x.box ≤ z.box
  right : y.box ≤ z.box
  disjoint : Disjoint x.box y.box
  eq : x.f ⊔ y.f = z.f

lemma Split.of_len
    (lx : x.box ≤ z.box) (ly : y.box ≤ z.box) (d : Disjoint x.box y.box)
    (hx : x.f ≤ z.f) (hy : y.f ≤ z.f)
    (h : len z.f = len x.f + len y.f) :
    Split x y z := by
  refine ⟨lx, ly, d, eq_of_len_eq (sup_le hx hy) ?_⟩
  rw [h, ← len_val, inf_of_disjoint d, len_zero, zero_add]

lemma Split.symm (s : Split x y z) : Split y x z :=
  ⟨s.right, s.left, s.disjoint.symm, (sup_comm ..).trans s.eq⟩

lemma Split.sum (s : Split x y z) : cadd x.f y.f = z.f :=
  (cadd_of_disjoint (inf_of_disjoint s.disjoint)).trans s.eq

lemma Split.part (s : Split x y z) : Part x z := by
  refine ⟨s.left, fun ht => ?_⟩
  rw [← s.eq, cut_sup, sup_inf_assoc_of_le _ (x.cut_le ht),
    (s.disjoint.symm.mono_left (y.cut_le ht)).eq_bot, sup_bot_eq]

lemma pair_overlap {a b c : Tile L}
    (sx : Split a b x) (sy : Split b c y) (d : Disjoint a.box y.box) :
    pair x.f y.f = size b.f ^ 2 := by
  have h : Rotates b.f c.f a.f := by
    rw [Rotates, sy.sum, pair_zero d.symm, pair_zero sx.disjoint.symm,
      pair_zero (d.symm.mono_left sy.right), zero_add]
  have e := pair_shear h.cycle.swap 1 1
  rw [dil_one, sx.sum, sy.symm.sum, pair_zero (d.mono_right sy.right),
    pair_zero sy.disjoint, pair_zero sx.disjoint, pair_self, zero_add, zero_add, zero_add] at e
  exact e

/-- Fan of subtiles, supports forming a chain. -/
structure Fan (x : Tile L) (s : Set (Tile L)) : Prop where
  part {y : Tile L} : y ∈ s → Part y x
  chain {y z : Tile L} : y ∈ s → z ∈ s → y.box ≤ z.box ∨ z.box ≤ y.box

inductive OnChain (x : Tile L) (s : Set (Tile L)) : L → Prop where
  | level {t} (ht : 0 < t) : OnChain x s (cut x.f t)
  | box : OnChain x s x.box
  | neighbor {y : Tile L} (hy : y ∈ s) : OnChain x s (x.box ⊔ y.box)

lemma Fan.isChain {s} (h : Fan y s) (x : Tile L) :
    IsChain (· ≤ ·) {U | OnChain x s U} := by
  rintro _ (⟨ht⟩|⟨⟩|⟨hy⟩) _ (⟨hu⟩|⟨⟩|⟨hz⟩) -
  · exact (le_total _ _).imp (fun h => antitone_cut x.f h) (fun h => antitone_cut x.f h)
  · exact .inl (x.cut_le ht)
  · exact .inl ((x.cut_le ht).trans le_sup_left)
  · exact .inr (x.cut_le hu)
  · exact .inl le_rfl
  · exact .inl le_sup_left
  · exact .inr ((x.cut_le hu).trans le_sup_left)
  · exact .inr le_sup_left
  · exact (h.chain hy hz).imp (sup_le_sup le_rfl) (sup_le_sup le_rfl)

lemma Fan.recover {s t} (h : Fan x s) (d : Disjoint x.box y.box)
    {S : Set (F L)} (m : MaxFlat S)
    (h₁ : ∀ U, OnChain x t U → indic U ∈ S)
    (h₂ : ∀ U, OnChain y s U → indic U ∈ S) :
    x.f ∈ S ∧ ∀ z ∈ s, z.f ∈ S := by
  have hc (u) : indic (cut x.f u) ∈ S := by
    rcases le_or_gt u 0 with l|l
    · rw [x.top l]
      exact m.patch.top_mem
    exact h₁ _ (.level l)
  refine ⟨m.of_cuts hc, fun z hz => m.of_cuts fun u => ?_⟩
  have p := h.part hz
  rcases le_or_gt u 0 with l|l
  · rw [z.top l]
    exact m.patch.top_mem
  rw [p.cut_eq l]
  have e : x.box ⊓ (y.box ⊔ z.box) = z.box := by
    rw [← inf_sup_assoc_of_le _ p.le, d.eq_bot, bot_sup_eq]
  rw [← e]
  exact m.patch.inf_mem (hc u)
    (m.patch.inf_mem (h₁ _ .box) (h₂ _ (.neighbor hz)))

lemma fan_flat {s t} (hx : Fan x s) (hy : Fan y t) (d : Disjoint x.box y.box) :
    ∃ S, MaxFlat S ∧ (x.f ∈ S ∧ ∀ z ∈ s, z.f ∈ S) ∧
      (y.f ∈ S ∧ ∀ z ∈ t, z.f ∈ S) := by
  obtain ⟨_, m, a, b⟩ := chains_flat (X := F L) (hy.isChain x) (hx.isChain y)
  exact ⟨_, m, hx.recover d m a b, hy.recover d.symm m b a⟩

end Tile

def Valid (w a b : ℝ) : Prop := a < b ∧ b ≤ a+w

lemma Valid.full {w : ℝ} (h : 0 < w) (a) : Valid w a (a+w) :=
  ⟨lt_add_of_pos_right _ h, le_rfl⟩

lemma Valid.left {w a b c} (h : Valid w a c) (hab : a < b) (hbc : b < c) :
    Valid w a b := ⟨hab, hbc.le.trans h.2⟩

lemma Valid.right {w a b c} (h : Valid w a c) (hab : a < b) (hbc : b < c) :
    Valid w b c := ⟨hbc, h.2.trans (add_le_add hab.le le_rfl)⟩

structure Stripe (L : Type 1) [RankLat L] (w p : ℝ) where
  pos : 0 < w
  tile {a b} (h : Valid w a b) : Tile L
  size_sq {a b} (h : Valid w a b) : size (tile h).f ^ 2 = ((b-a) / w) * p
  split {a b c} (h : Valid w a c) (hab : a < b) (hbc : b < c) :
    Tile.Split (tile (h.left hab hbc)) (tile (h.right hab hbc)) (tile h)
  disjoint {a b c d} (h : Valid w a b) (k : Valid w c d) (l : b ≤ c) :
    Disjoint (tile h).box (tile k).box

namespace Stripe

variable {w p : ℝ} (s : Stripe L w p)

def wave (x : ℝ) : F L := (s.tile (Valid.full s.pos x)).f

lemma overlap {x y : ℝ} (h : x ≤ y) :
    pair (s.wave x) (s.wave y) = p * max (1 - (y-x)/w) 0 := by
  have e : 1 - (y-x)/w = (x+w-y)/w := by
    rw [one_sub_div s.pos.ne']
    congr 1
    ring
  unfold wave
  rcases le_or_gt (x+w) y with g|g
  · rw [Tile.pair_zero (s.disjoint _ _ g), e,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr g) s.pos.le), mul_zero]
  rw [e, max_eq_left (div_nonneg (sub_nonneg.mpr g.le) s.pos.le), mul_comm p]
  rcases h.eq_or_lt with rfl|lt
  · rw [pair_self, s.size_sq]
  rw [Tile.pair_overlap (s.split _ lt g)
    (s.split _ g (by simpa using lt)) (s.disjoint _ _ le_rfl), s.size_sq]

lemma pair_eq (x y : ℝ) :
    pair (s.wave x) (s.wave y) = p * max (1 - |x-y|/w) 0 := by
  rcases le_total x y with h|h
  · rw [s.overlap h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [HeckeWeil.AR.pair_comm, s.overlap h, abs_of_nonneg (sub_nonneg.mpr h)]

variable {a b c : ℝ}

lemma suffix_le (h : Valid w b c) (k : Valid w a c) (l : a ≤ b) :
    (s.tile h).box ≤ (s.tile k).box := by
  rcases l.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (s.split k lt h.1).right

lemma prefix_le (h : Valid w a b) (k : Valid w a c) (l : b ≤ c) :
    (s.tile h).box ≤ (s.tile k).box := by
  rcases l.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (s.split k h.1 lt).left

lemma flat (x : ℝ) :
    ∃ S, MaxFlat S ∧ ∀ y ∈ Icc x (x+w), s.wave y ∈ S := by
  have l := Valid.full s.pos x
  have r := Valid.full s.pos (x+w)
  let A (u : Ioo x (x+w)) := s.tile (l.right u.property.1 u.property.2)
  let B (u : Ioo (x+w) (x+w+w)) := s.tile (r.left u.property.1 u.property.2)
  have fa : Tile.Fan (s.tile l) (range A) := {
    part := by
      rintro _ ⟨u, rfl⟩
      exact (s.split l u.property.1 u.property.2).symm.part
    chain := by
      rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      exact (le_total v.val u.val).imp (s.suffix_le _ _) (s.suffix_le _ _)
  }
  have fb : Tile.Fan (s.tile r) (range B) := {
    part := by
      rintro _ ⟨u, rfl⟩
      exact (s.split r u.property.1 u.property.2).part
    chain := by
      rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      exact (le_total u.val v.val).imp (s.prefix_le _ _) (s.prefix_le _ _)
  }
  obtain ⟨S, m, ⟨xl, hl⟩, ⟨xr, hr⟩⟩ := Tile.fan_flat fa fb (s.disjoint _ _ le_rfl)
  refine ⟨S, m, fun y hy => ?_⟩
  rcases hy.1.eq_or_lt with rfl|u
  · exact xl
  rcases hy.2.eq_or_lt with rfl|v
  · exact xr
  have u' : x+w < y+w := by simpa using u
  have v' : y+w < x+w+w := by simpa using v
  rw [wave, ← (s.split _ v u').eq]
  exact m.sup_mem (hl _ ⟨⟨y, u, v⟩, rfl⟩)
    (hr _ ⟨⟨y+w, u', v'⟩, rfl⟩)

end Stripe
end Tiles
end OAI.NumberTheory.BSD.C04.G
