module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
public import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.Analysis.AsymptoticField.AnalyticDisc.Reproduce
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldIntegral


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Time Set Filter Topology
open scoped FastNormed FastCol FastPack

variable [Scale]

/-- Full-line time tile, same frequency cap. -/
@[expose] public def fullTime : Tile 𝓡 := Tile.full _ Time.cap_pos

@[simp] public theorem fullTime_dom : fullTime.dom = univ := rfl

namespace Seeley

variable {t s w : 𝓡}

abbrev W := uIcc (1 : 𝓡) 2

/-! ## Reproducing kernel on [1,2]

Used also for a one-sided splice in `HarmonicTransfer.JoinedLayer`. -/

theorem wint (hw : w ∈ W) : 1 ≤ w ∧ w ≤ 2 := by
  unfold W at hw
  rwa [uIcc_of_le (by norm_num)] at hw

theorem along (hw : w ∈ W) : w ∈ Icc (0 : 𝓡) 2 :=
  ⟨zero_le_one.trans (wint hw).1, (wint hw).2⟩

theorem wnorm₀ (hw : w ∈ Icc (0 : 𝓡) 2) : ‖w‖ ≤ 1 :=
  (norm_mono hw.1 hw.2).trans_eq (norm_ofNat_col 2)

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

namespace Kernel

theorem exists_test : ∃ k, Reproduces 1 1 2 k :=
  exists_reproduces 1 1 2 le_rfl zero_le_one le_rfl (by norm_num) (norm_ofNat_col 2).le

/-- A choice of reproducing kernel on [1,2]. -/
public def k := exists_test.choose

theorem ok : Reproduces 1 1 2 k := exists_test.choose_spec

public theorem ni : NearlyInternalOn k (uIcc 1 2) := ok.reg.ni.mono (subset_univ _)

public theorem bound (w) : ‖k w‖ ≤ 1 := (ok.jetNorm _).norm

variable [FiniteDimensional 𝓡 Y]

theorem integrate {g p : 𝓡 → Y} (hn : NearlyInternalOn g W) (hp : IsTate p)
    (he : EqOn p g (Icc 0 2)) :
    intervalIntegral 1 2 (fun w => k w • g w) = g 0 := by
  obtain ⟨L, _, _, test⟩ := ModelVectorSpace.dc_norming
    (intervalIntegral 1 2 (fun w => k w • g w) - g 0)
  rw [← sub_eq_zero, ← norm_eq_zero, ← test, norm_eq_zero, map_sub, sub_eq_zero]
  refine (intervalIntegral_clm (ni.smul hn) L).symm.trans ?_
  rw [← he (show 0 ∈ Icc (0 : 𝓡) 2 from ⟨le_rfl, by norm_num⟩)]
  refine (intervalIntegral_congr ?_).trans (ok.reproduces (hp.comp_left L))
  intro w hw
  dsimp only
  rw [map_smul, he (along hw), smul_eq_mul, mul_comm]

theorem const (v : Y) : intervalIntegral 1 2 (fun w => k w • v) = v :=
  integrate (NearlyInternalOn.const v) (IsTate.const v) (fun _ _ => rfl)

/-- If the segment is shorter than the inverse derivative rate, kernel
averaging along it gives exact reproduction at its base point. -/
public theorem reproduce {f : 𝓡 → Y} {S : Set 𝓡} (hs : IsOpen S) (hf : RegularOn f S)
    {x z : 𝓡} (hm : ∀ w ∈ Icc (0 : 𝓡) 2, x + w * z ∈ S)
    {A R : ℝ} (hb : ∀ y ∈ S, JetBound {v | ‖v‖ ≤ R} f y A) (hz : ‖z‖ < R) :
    intervalIntegral 1 2 (fun w => k w • f (x + w * z)) = f x := by
  obtain ⟨v, rfl⟩ := exists_norm_col_eq ((norm_nonneg _).trans_lt hz)
  have hv : v ∈ {u | ‖u‖ ≤ ‖v‖} := le_refl ‖v‖
  let a := z / v
  have vp := (norm_nonneg _).trans_lt hz
  have ha : ‖a‖ < 1 := by dsimp [a]; rwa [norm_div, div_lt_one vp]
  have hx : x ∈ S := by simpa using hm 0 ⟨le_rfl, by norm_num⟩
  have hn : NearlyInternalOn (fun w => f (x + w * z)) W :=
    hf.ni.comp (by fun_prop) (fun _ h => hm _ (along h))
  refine (integrate hn ((CJet.lineTaylor (hb _ hx) hv).tate ha) ?_).trans (by simp)
  intro w hw
  have eq (u) : (a * u) • v = u * z := by
    rw [smul_eq_mul, mul_comm a, mul_assoc,
      show a * v = z from div_mul_cancel₀ _ (norm_pos_iff.mp vp)]
  have path : ∀ s ∈ uIcc 0 (a * w), x + s • v ∈ S := by
    intro s h
    rw [← mul_zero a, ← image_const_mul_uIcc, uIcc_of_le hw.1] at h
    obtain ⟨u, hu, rfl⟩ := h
    rw [eq]
    exact hm u ⟨hu.1, hu.2.trans hw.2⟩
  dsimp only
  rw [← eq]
  exact RegOn.lineTaylor_eq hf hs ((um_mul_right le_rfl (wnorm₀ hw)).trans_lt ha) path
    (fun s hs => (hb _ (path s hs)).bound_replicate hv)

end Kernel

end

/-! ## Reflection geometry -/

theorem tpos : 0 < emissionTimescale := cpowN_pos _
theorem tnorm : 0 < ‖emissionTimescale‖ := norm_pos_iff.mpr tpos.ne'

abbrev D (r : ℝ) : Set 𝓡 := {v | ‖v‖ ≤ r}
abbrev d := ‖K‖⁻¹

/-! ### Outer window

Smoothly clamp from a larger interval. The clamp is identity on the
whole tile and **avoids** it elsewhere. Use the same collars for
a scalar cutoff. Both have scale T.
-/

abbrev lo := start - emissionTimescale / 2
abbrev hi := stop + emissionTimescale / 2
abbrev outerL := start - emissionTimescale
abbrev outerR := stop + emissionTimescale

def outer := Icc outerL outerR

def cut (t : 𝓡) := cramp outerL (lo - outerL) t - cramp hi (outerR - hi) t
def snap := cclip outerL lo hi outerR

theorem nhalf : ‖emissionTimescale / 2‖ =
    ‖emissionTimescale‖ := by rw [norm_div, norm_ofNat_col, div_one]

theorem window (h : t ∈ timeTile.dom) : t ∈ Icc lo hi := by
  obtain ⟨x, hx, tx⟩ := h
  have k : |t - x| ≤ emissionTimescale / 2 := (col_abs_lt (half_pos tpos).le
    ((tx.trans_lt radius_lt).trans_eq nhalf.symm)).le
  rw [abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add'] at k
  exact ⟨sub_le_iff_le_add.mpr (hx.1.trans k.1), k.2.trans (add_le_add hx.2 le_rfl)⟩

theorem ordered : lo ≤ hi := (window start_mem).1.trans (window start_mem).2

theorem left : outerL < lo := sub_lt_sub_left (half_lt_self tpos) _
theorem right : hi < outerR := add_lt_add_right (half_lt_self tpos) _

theorem lrate : ‖emissionTimescale‖ ≤ ‖lo - outerL‖ := by
  rw [show lo - outerL = emissionTimescale / 2 by unfold lo outerL; ring, nhalf]
theorem rrate : ‖emissionTimescale‖ ≤ ‖outerR - hi‖ := by
  rw [show outerR - hi = emissionTimescale / 2 by unfold outerR hi; ring, nhalf]

theorem regular_cut : Regular cut := (cramp.reg _ _).sub (cramp.reg _ _)

theorem jet_cut : JetBound (D ‖emissionTimescale‖) cut t 1 :=
  ((cramp.jetNorm lrate).sub (cramp.jetNorm rrate)).mono (max_le le_rfl le_rfl)

theorem cut_one (ht : t ∈ timeTile.dom) : cut t = 1 := by
  rw [cut, cramp.right (sub_pos.mpr left) ((add_sub_cancel ..).trans_le (window ht).1),
    cramp.left (sub_pos.mpr right) (window ht).2, sub_zero]

theorem cut_left (h : t ≤ outerL) : cut t = 0 := by
  rw [cut, cramp.left (sub_pos.mpr left) h,
    cramp.left (sub_pos.mpr right) ((h.trans left.le).trans ordered), sub_self]

theorem cut_right (h : outerR ≤ t) : cut t = 0 := by
  rw [cut, cramp.right (sub_pos.mpr left)
      ((add_sub_cancel ..).trans_le (ordered.trans (right.le.trans h))),
    cramp.right (sub_pos.mpr right) ((add_sub_cancel ..).trans_le h), sub_self]

theorem snap_range : snap t ∈ outer :=
  cclip.mem left right (left.le.trans (ordered.trans right.le)) _

theorem snap_tile (h : t ∈ timeTile.dom) : snap t = t :=
  cclip.fix left right (window h)

theorem snap_mem (h : snap t ∈ timeTile.dom) : t ∈ timeTile.dom := by
  rwa [← cclip.pull left right (window h)]

theorem snap_early (h : Early t) : Early (snap t) := by
  rcases le_total t start with k | k
  · exact early_start.mono ((cclip.monotone left right k).trans_eq (snap_tile start_mem))
  rwa [snap_tile (Time.sub ⟨k, h.neg.le.trans stop_pos.le⟩)]

/-! ### Mirrors

`bias` points from the current time towards the nearest endpoint
(off the core; zero on the core), attenuated right near the endpoint.
Thus `mirror w` (1 ≤ w ≤ 2) is:
* on the core, identity;
* on the tile, a move staying on the tile (step-size ≤ collar);
* off the tile, a reflected dilate based at the nearest endpoint.
Hence it sends `outer` into the tile.
-/

def bias (t : 𝓡) := ctoe 0 K⁻¹ (start - t) - ctoe 0 K⁻¹ (t - stop)
def mirror (w t : 𝓡) := t + w * bias t
def reflect (w t : 𝓡) := mirror w (snap t)

theorem regular_bias : Regular bias := by
  have hb : Regular (ctoe 0 K⁻¹) := ctoe.reg _ _
  exact (hb.after ((RegularOn.const _).sub RegularOn.id)).sub (hb.after (RegularOn.id.sub (.const _)))

theorem scale_pos : 0 < K⁻¹ := inv_pos.mpr (cpowN_pos _)

theorem bias_core (h : t ∈ Icc start stop) : bias t = 0 := by
  rw [bias, ctoe.left scale_pos (sub_nonpos.mpr h.1),
    ctoe.left scale_pos (sub_nonpos.mpr h.2), sub_self]

theorem bump_le (h : 0 ≤ t → ‖t‖ ≤ radius) : ‖ctoe 0 K⁻¹ t‖ ≤ radius := by
  rcases le_total t 0 with h' | h'
  · rw [ctoe.left scale_pos h', norm_zero]
    exact radius_pos.le
  exact (norm_mono (ctoe.lower scale_pos _)
    ((ctoe.upper scale_pos _).trans (max_le h' le_rfl))).trans (h h')

theorem bias_tile (h : t ∈ timeTile.dom) : ‖bias t‖ ≤ radius :=
  um_sub (bump_le fun k => (norm_sub_rev ..).trans_le (Time.left h (sub_nonneg.mp k)))
    (bump_le fun k => Time.right h (sub_nonneg.mp k))

theorem mirror_step (h : t ∈ timeTile.dom) (hw : w ∈ Icc (0 : 𝓡) 2) :
    ‖mirror w t - t‖ ≤ radius := by
  rw [mirror, add_sub_cancel_left]
  exact um_mul_left (wnorm₀ hw) (bias_tile h)

theorem gap (hs : s ∈ timeTile.dom) (ht : t ∉ timeTile.dom) : ‖K⁻¹‖ < ‖t - s‖ := by
  rw [norm_inv]
  exact cap_le.trans_lt (lt_of_not_ge fun h => ht (shift hs h))

theorem far (ht : t ∉ timeTile.dom) :
    (t ≤ start ∧ bias =ᶠ[𝓝 t] fun x => start - x) ∨
    (stop ≤ t ∧ bias =ᶠ[𝓝 t] fun x => stop - x) := by
  rcases le_total t start with l | l
  · have g := lt_sub_comm.mp
      (col_lt (sub_nonneg.mpr l) ((gap start_mem ht).trans_eq (norm_sub_rev ..)))
    refine .inl ⟨l, ?_⟩
    filter_upwards [gt_mem_nhds g, gt_mem_nhds (l.trans_lt start_lt_stop)] with u hu hu'
    rw [bias, ctoe.right scale_pos (lt_sub_comm.mp hu).le,
      ctoe.left scale_pos (sub_nonpos.mpr hu'.le), sub_zero]
  have r : stop ≤ t := le_of_not_gt fun k => ht (Time.sub ⟨l, k.le⟩)
  have g := lt_sub_iff_add_lt.mp (col_lt (sub_nonneg.mpr r) (gap stop_mem ht))
  refine .inr ⟨r, ?_⟩
  filter_upwards [lt_mem_nhds g, lt_mem_nhds (start_lt_stop.trans_le r)] with u hu hu'
  rw [bias, ctoe.left scale_pos (sub_nonpos.mpr hu'.le),
    ctoe.right scale_pos (lt_sub_iff_add_lt.mpr hu).le, zero_sub, neg_sub]

theorem wsmall {u : 𝓡} (hw : w ∈ W) (hu : 0 ≤ u) :
    (w - 1) * u ∈ Icc 0 u := by
  exact ⟨mul_nonneg (sub_nonneg.mpr (wint hw).1) hu,
    mul_le_of_le_one_left hu
      (sub_le_iff_le_add.mpr ((wint hw).2.trans_eq one_add_one_eq_two.symm))⟩

theorem mirror_mem (ht : t ∈ outer) (hw : w ∈ W) :
    mirror w t ∈ timeTile.dom ∧ (Early t → Early (mirror w t)) := by
  by_cases h : t ∈ timeTile.dom
  · have m := mirror_step h (along hw)
    exact ⟨shift h m, fun e => e.shift_small (m.trans_lt radius_lt)⟩
  rcases far h with ⟨l, b⟩ | ⟨r, b⟩
  · obtain ⟨p, q⟩ := wsmall hw (sub_nonneg.mpr l)
    have u := q.trans (sub_le_comm.mp ht.1)
    rw [show mirror w t = start + (w - 1) * (start - t) by rw [mirror, b.eq_of_nhds]; ring]
    refine ⟨Time.sub ⟨le_add_of_nonneg_right p,
      (add_le_of_nonpos_left start_neg.le).trans (u.trans emissionTimescale_le_stop)⟩, fun _ => ?_⟩
    exact early_start.shift_le ((add_sub_cancel_left ..).trans_le u)
  · obtain ⟨p, q⟩ := wsmall hw (sub_nonneg.mpr r)
    have u := q.trans (sub_le_iff_le_add'.mpr ht.2)
    rw [show mirror w t = stop - (w - 1) * (t - stop) by rw [mirror, b.eq_of_nhds]; ring]
    exact ⟨Time.sub ⟨start_neg.le.trans
      (sub_nonneg.mpr (u.trans emissionTimescale_le_stop)), sub_le_self _ p⟩,
      fun e => (e.neg.not_ge (stop_pos.le.trans r)).elim⟩

theorem reflect_mem (hw : w ∈ W) : reflect w t ∈ timeTile.dom :=
  (mirror_mem snap_range hw).1

/-! ### Map jets

Price the positive-order jets at cap width; away from the tile,
bias is locally affine, so can use wider directions as well.
-/

theorem bias_offset {r} (hr : 0 < r) (h : r = d ∨ t ∉ timeTile.dom) :
    CJetOffset (D r) bias t r := by
  have i := CJetOffset.id_box t hr.le
  rcases h with rfl | h
  · have j (u) : CJetOffset (D d) (ctoe 0 K⁻¹) u d :=
      ctoe.offset scale_pos cap_pos (by rw [sub_zero, norm_inv])
    exact ((i.const_sub _).feedOffset (j _)).sub_same ((i.sub_const _).feedOffset (j _))
  rcases far h with ⟨_, b⟩ | ⟨_, b⟩ <;> exact (i.const_sub _).congr b

theorem reflect_offset (hw : w ∈ W)
    {r} (hr : 0 < r) (hle : r ≤ ‖emissionTimescale‖) (h : r = d ∨ t ∉ timeTile.dom) :
    CJetOffset (D r) (reflect w) t r := by
  refine (cclip.offset left right hr (hle.trans lrate) (hle.trans rrate)).feedOffset ?_
  have j := bias_offset hr (h.imp_right (mt snap_mem))
  exact (CJetOffset.id_box _ hr.le).add_same
    ((j.const_smul w).mono (mul_le_of_le_one_left hr.le (wnorm₀ (along hw))))

theorem regular_reflect : Regular (fun p : 𝓡 × 𝓡 => reflect p.1 p.2) := by
  have q : Regular (fun p : 𝓡 × 𝓡 => snap p.2) :=
    (cclip.reg _ _ _ _).after RegularOn.id.snd
  exact q.add (RegularOn.id.fst.mul (regular_bias.after q))

/-! ## Mixing reflected fields -/

open TrigonometricField

def weight (w t : 𝓡) := ((Kernel.k w * cut t : 𝓡) : 𝓒)

theorem weight_jet (w) :
    JetBound (D ‖emissionTimescale‖) (weight w) t 1 :=
  ((JetBound.const _).mul jet_cut).ofReal.mono ((mul_one _).trans_le (Kernel.bound _))

variable
  {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X} {x : X}

def raw (f : TrigonometricField (timeTile.prod b)) (p : 𝓡 × X) (w : 𝓡) :=
  weight w p.1 * f (reflect w p.1, p.2)

variable (f : TrigonometricField (timeTile.prod b))

theorem raw_jet (hw : w ∈ W) (hx : x ∈ b.dom) :
    JetBound (fullTime.prod b).cap (fun p => raw f p w) (t, x) ‖f‖ := by
  let := b.model
  have hle := cap_le.trans radius_lt.le
  have i := PositiveOrderJetBound.id (x := (t, x)) (fullTime.prod b).zero_mem_cap subset_rfl
  have j := ((reflect_offset hw cap_pos hle (.inl rfl)).comp i.fst).toMap
  have k := (f.jet (x := (reflect w t, x)) ⟨reflect_mem hw, hx⟩).comp
    (f := fun p : 𝓡 × X => (reflect w p.1, p.2)) (x := (t, x)) (j.prod i.snd)
  have l := (weight_jet w).comp (i.fst.mono (fun _ h => (mem_cap.mp h).trans hle))
  exact (l.mul k).mono (one_mul _).le

theorem raw_fits (hw : w ∈ W) :
    (fullTime.prod b).Fits (fun p => raw f p w) := by
  let := b.model
  refine ⟨?_, _, fun p hp => raw_jet f hw hp.2⟩
  exact ((RegularOn.const _).mul (regular_cut.after RegularOn.id.fst)).ofReal.mul
    (f.reg.comp
      ((regular_reflect.after ((RegularOn.const w).prod RegularOn.id.fst)).prod RegularOn.id.snd)
      (fun _ h => ⟨reflect_mem hw, h.2⟩))

def sweep : Sweep (timeTile.prod b) (fullTime.prod b) 1 2 where
  pos p w := (reflect w p.1, p.2)
  weight p w := weight w p.1
  mem _ hp _ hw := ⟨reflect_mem hw, hp.2⟩
  le_one _ _ w _ := (weight_jet w).norm
  ni_pos := by
    let := b.model
    have m := NearlyInternalOn.id (S := (fullTime.prod b).dom ×ˢ W)
    exact (regular_reflect.ni.comp (m.snd.prod m.fst.fst) (mapsTo_univ ..)).prod m.fst.snd
  ni_weight := by
    let := b.model
    exact ((Kernel.ni.comp NearlyInternalOn.id.snd (fun _ h => h.2)).mul
      (regular_cut.ni.comp NearlyInternalOn.id.fst.fst (mapsTo_univ ..))).ofReal
  fits _ hw f := raw_fits f hw

theorem length (A : ℝ) : ‖(2 : 𝓡) - 1‖ * A = A := by norm_num

/-- Time extension operator. -/
public def op : TrigonometricField (timeTile.prod b) →L[𝓒] TrigonometricField (fullTime.prod b) :=
  sweep.run

theorem op_apply (hx : x ∈ b.dom) :
    op f (t, x) = intervalIntegral 1 2 (fun w => weight w t * f (reflect w t, x)) :=
  sweep.run_apply f ⟨trivial, hx⟩

public theorem norm_op_le : ‖op f‖ ≤ ‖f‖ :=
  (sweep.norm_run_le f).trans_eq (length _)

public theorem bound_op (hx : x ∈ b.dom) {A : ℝ}
    (h : ∀ s ∈ timeTile.dom, ‖f (s, x)‖ ≤ A) (t : 𝓡) :
    ‖op f (t, x)‖ ≤ A :=
  (sweep.bound f (y := (t, x)) ⟨trivial, hx⟩
    (fun _ hw => h _ (reflect_mem hw))).trans_eq (length _)

public theorem op_star : op (star f) = star (op f) :=
  sweep.run_star f (fun _ _ _ _ => star_ofReal _)

theorem op_zero (h : cut t = 0) (hx : x ∈ b.dom) :
    op f (t, x) = 0 := by
  simp only [op_apply f hx, weight, h, mul_zero, map_zero,
    zero_mul, intervalIntegral_const, smul_zero]

public theorem op_zero_left (ht : t ≤ start - emissionTimescale) (hx : x ∈ b.dom) : op f (t, x) = 0 :=
  op_zero f (cut_left ht) hx

public theorem op_zero_right (ht : 21 * emissionTimescale ≤ t) (hx : x ∈ b.dom) : op f (t, x) = 0 :=
  have h : stop + emissionTimescale ≤ t :=
    (show stop + emissionTimescale = 21 * emissionTimescale by unfold stop; ring).trans_le ht
  op_zero f (cut_right h) hx

public theorem op_early (hx : x ∈ b.dom)
    (h : ∀ s ∈ timeTile.dom, Early s → f (s, x) = 0)
    (ht : Early t) : op f (t, x) = 0 := by
  rw [op_apply f hx]
  refine (intervalIntegral_congr ?_).trans ((intervalIntegral_const _ _ 0).trans (smul_zero _))
  intro w hw
  dsimp only
  rw [h (reflect w t) (reflect_mem hw) ((mirror_mem snap_range hw).2 (snap_early ht)), mul_zero]

/-! ## Agreement -/

theorem op_tile (ht : t ∈ timeTile.dom) (hx : x ∈ b.dom) :
    op f (t, x) = intervalIntegral 1 2 (fun w => Kernel.k w • f (mirror w t, x)) := by
  simp only [op_apply f hx, weight, cut_one ht, mul_one, reflect, snap_tile ht,
    Algebra.smul_def]

public theorem op_core (ht : t ∈ Icc start stop) (hx : x ∈ b.dom) :
    op f (t, x) = f (t, x) := by
  rw [op_tile f (Time.sub ht) hx]
  simp only [mirror, bias_core ht, mul_zero, add_zero, Kernel.const]

theorem rate_pos {r : ℝ} (hr : ‖emissionTimescale‖⁻¹ ≤ r) : 0 < r :=
  (inv_pos.mpr tnorm).trans_le hr

variable {f} in
public theorem op_agree (r : ℝ) (hr : ‖emissionTimescale‖⁻¹ ≤ r) (hs : radius < r⁻¹)
    (hf : Rate (1, 0) (fun _ => r) f)
    (ht : t ∈ timeTile.dom) (hx : x ∈ b.dom) :
    op f (t, x) = f (t, x) := by
  let := b.model
  replace hr := rate_pos hr
  obtain ⟨A, hA⟩ := hf
  rw [op_tile f ht hx]
  have reg : RegularOn (fun u => f (u, x)) timeTile.dom :=
    f.reg.comp (RegularOn.id.prod (.const _)) (fun _ h => ⟨h, hx⟩)
  exact Kernel.reproduce timeTile.isOpen reg (fun _ h => shift ht (mirror_step ht h))
    (fun u hu =>
      (rateAt_left_iff_cjet (b := timeTile.prod b) (x := x) (s := u) hr ⟨hu, hx⟩).mp
        (hA _ ⟨hu, hx⟩))
    ((bias_tile ht).trans_lt hs)

/-! ## Derivatives and rates -/

theorem atom_apply (hw : w ∈ W) (hx : x ∈ b.dom) :
    sweep.atom f w (t, x) = weight w t * f (reflect w t, x) :=
  sweep.atom_apply f hw ⟨trivial, hx⟩

theorem atom_lslice (hw : w ∈ W) :
    lslice t (sweep.atom f w) = weight w t • lslice (reflect w t) f := by
  ext x hx
  rw [lslice_apply _ (show t ∈ fullTime.dom from trivial) hx, TrigonometricField.smul_apply,
    lslice_apply _ (reflect_mem hw) hx, atom_apply f hw hx]
  rfl

public theorem pd_op (v : X) :
    TrigonometricField.pd (0, v) (op f) = op (TrigonometricField.pd (0, v) f) := by
  refine sweep.pd_run_comm f _ _ (fun _ hw => ?_)
  ext ⟨t, x⟩ h
  rw [← lslice_apply _ h.1 h.2, ← lslice_apply (sweep.atom ..) h.1 h.2,
    ← pd_lslice, atom_lslice f hw, atom_lslice _ hw, map_smul, pd_lslice]

variable {f}

public theorem rate_op {v : X} {ρ : X → ℝ}
    (hf : Rate (0, v) (fun p => ρ p.2) f) :
    Rate (0, v) (fun p => ρ p.2) (op f) := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨A, fun p hp n => ?_⟩
  rw [pdn_map (L := fun g => op g) (fun g => pd_op g v)]
  exact bound_op _ hp.2 (fun s hs => hA (s, p.2) ⟨hs, hp.2⟩ n) _

theorem rateAt_op {v : 𝓡 × X} {r A : ℝ} {p : 𝓡 × X} (hp : p ∈ (fullTime.prod b).dom)
    (h : ∀ w ∈ W, RateAt v r (sweep.atom f w) p A) :
    RateAt v r (op f) p A := by
  intro n
  rw [← pds_replicate, ← length (A * _)]
  exact sweep.norm_pds_run_le f _ hp (fun w hw => by rw [pds_replicate]; exact h w hw n)

public theorem rate_time_op (r : ℝ) (hr : ‖emissionTimescale‖⁻¹ ≤ r) (hs : radius < r⁻¹)
    (hf : Rate (1, 0) (fun _ => r) f) :
    Rate (1, 0) (fun _ => r) (op f) := by
  have r0 := rate_pos hr
  obtain ⟨A, hA⟩ := hf
  refine ⟨A, ?_⟩
  rintro ⟨t, x⟩ h
  have hj {s} (hs : s ∈ timeTile.dom) :
      JetBound (D r⁻¹) (fun u => f (u, x)) s A :=
    (rateAt_left_iff_cjet (b := timeTile.prod b) (s := s) (x := x) r0 ⟨hs, h.2⟩).mp (hA _ ⟨hs, h.2⟩)
  -- On the tile don't look under the integral sign; use recovery
  by_cases ht : t ∈ timeTile.dom
  · refine (rateAt_left_iff_cjet r0 h).mpr ((hj ht).congr ?_)
    filter_upwards [timeTile.isOpen.mem_nhds ht] using fun _ hu =>
      op_agree r hr hs ⟨A, hA⟩ hu h.2
  -- Outside the tile (but possibly active), estimate each atom
  refine rateAt_op h fun w hw => ?_
  have hr' := (inv_le_comm₀ r0 tnorm).mpr hr
  have jm := (reflect_offset hw (inv_pos.mpr r0) hr' (.inr ht)).toMap
  have jf := (hj (reflect_mem hw)).comp jm
  have jw : JetBound (D r⁻¹) (weight w) t 1 :=
    (weight_jet w).mono_set (fun _ hv => le_trans hv hr')
  exact (rateAt_left_iff_cjet r0 h).mpr
    (((jw.mul jf).mono (one_mul _).le).congr
      (Eventually.of_forall fun _ => atom_apply f hw h.2))

end Seeley
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
