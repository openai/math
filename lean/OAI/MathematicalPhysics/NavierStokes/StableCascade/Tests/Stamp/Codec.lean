module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ports
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.Stamp
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Base
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Tests.Stamp
open Analysis.AsymptoticField Set
open scoped FastCol FastNormed

section
variable [Scale] [p : Params]

abbrev rate := p.S 204

/-- Grid specification: correct size, coverage with room. -/
class Spaced [Dial] [Grid] : Prop where
  price : ‖w.col‖ = Real.exp (-rate)
  poly : cells.Poly
  zone_I {n} : n < cells → zone n ⊆ I
  clear {n} : n + 1 = cells → ∀ t ∈ band n, φ t = 0
  partition {t} : t ∈ testCore → edge 0 t = 1 ∧ edge cells t = 0

/-- A nearly internal multiplier for charging through-weight. -/
class Tolls [Dial] [Grid] [Cuts] [Weight] where
  toll : Tag → 𝓡
  ni : NearlyInternal toll
  pay (d) : ∀ t ∈ band (cell d), G t ≤ ‖toll d‖
  bill (d) : ‖toll d‖ ≤ Real.exp 2 * G (roof (cell d))
  avoid (d : Tag) : tg ∉ band (cell d)

export Tolls (toll)

section
variable [Dial]
omit p

theorem pitch_pos : 0 < pitch := (by norm_num : (0 : Hyper ℝ) < 4).trans_le pitch_ge

theorem pitch_mod : pitch.Moderate := Hyper.moderate_std _

theorem pitch_norm : ‖pitch.col‖ = 1 := by
  rw [pitch, Hyper.col_std, norm_fixed (by linarith [Dial.ok])]

variable [Grid]

theorem span_mod : span.Moderate := pitch_mod.mul Grid.w_mod

theorem span_norm : ‖span.col‖ = ‖w.col‖ := by
  rw [span, pitch_mod.col_mul Grid.w_mod, norm_mul, pitch_norm, one_mul]

theorem roof_mem (n) : roof n ∈ band n :=
  ⟨(center_mem n).2, le_rfl⟩

end

section
variable [Dial] [Grid]

theorem zone_center [Spaced] {n} (hn : n < cells) : (center n).Moderate :=
  moderate_I (Spaced.zone_I hn (center_mem n))

theorem zone_dist [Spaced] {n} (hn : n < cells) {t} (ht : t ∈ zone n) :
    ‖t.col - (center n).col‖ ≤ Real.exp (-rate) := by
  have tm := moderate_I (Spaced.zone_I hn ht)
  have cm := zone_center hn
  have h : |t - center n| ≤ span := by
    rcases ht with ⟨lo, hi⟩
    unfold roof at hi
    rw [abs_le]
    constructor
    · rw [center_foot]; linarith
    · linarith [span_ge, Grid.w_pos]
  rw [← Spaced.price, ← span_norm, ← norm_abs_eq_norm,
    ← tm.col_sub cm, ← (tm.sub cm).col_abs]
  exact norm_mono ((tm.sub cm).abs.col_nonneg (abs_nonneg _))
    ((tm.sub cm).abs.col_le span_mod h)

theorem print_identity [Spaced]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (d) (a : Page E) :
    MCad.ii 0 1 (probe d •ₜ printPage a) = w.col • cget a d := by
  apply probe_print
  · rw [z, znum_eq, div_le_iff₀ Grid.w_pos, zero_mul, sub_nonpos]
    exact (I_epoch (Spaced.zone_I (cell_lt d) (center_mem _))).1
  · rw [z, znum_eq, le_div_iff₀ Grid.w_pos]
    have h := (I_epoch (Spaced.zone_I (cell_lt d) (band_subset _ (roof_mem _)))).2
    unfold roof at h
    linarith [Grid.w_pos]

end

section
variable [Cuts] [Weight] [Weight.OK]

/-- Pay through price across any band avoiding `bad`, by billing at the roof.
Here inducting up the log range, limited to bands with top log-price ≤ `1+k`. -/
private def Fare (k : ℕ) (f : Hyper ℝ → 𝓡) (bad : Finset (Hyper ℝ)) : Prop :=
  ∀ l ∈ I, ∀ r ∈ I, l ≤ r → (∀ t ∈ bad, t ∉ Icc l r) →
    G l ≤ Real.exp (1 + k) →
      G l ≤ ‖f r‖ ∧ ‖f r‖ ≤ Real.exp 2 * G r

private theorem fare (k : ℕ) : ∃ f bad, NearlyInternal f ∧ Fare k f bad := by
  induction k with
  | zero =>
    refine ⟨fun _ => cpowN 1, ∅, NearlyInternalOn.const _, ?_⟩
    intro _ _ r _ _ _ h
    rw [norm_cpowN]
    exact ⟨by simpa using h,
      (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)).trans
        (le_mul_of_one_le_right (Real.exp_pos _).le (Weight.OK.lo _))⟩
  | succ k ih =>
    obtain ⟨f, bad, hni, hf⟩ := ih
    obtain ⟨u, hhi, hlo⟩ := Weight.OK.ticket (Real.exp k)
      (Real.one_le_exp_iff.mpr (by positivity))
    refine ⟨fun r => if u ≤ r then f r else cpowN (1 + k.succ), insert u bad, ?_, ?_⟩
    · exact (NearlyInternalOn.cut_le
        (NearlyInternalOn.const _) NearlyInternalOn.id).ni_ite Model.Germ.mv
        (hni.mono (subset_univ _)) (NearlyInternalOn.const _)
    intro l hl r hr hlt avoid h
    dsimp only
    split_ifs with high
    · apply hf l hl r hr hlt (fun t ht => avoid t (Finset.mem_insert_of_mem ht))
      by_contra! h
      rw [Real.exp_add] at h
      exact avoid u (Finset.mem_insert_self ..) ⟨(hhi l hl h.le).le, high⟩
    · rw [norm_cpowN]
      refine ⟨h, ?_⟩
      rw [show (1 : ℝ) + k.succ = 2 + k by push_cast; ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (lt_of_not_ge (mt (hlo r hr) high)).le
        (Real.exp_pos _).le

private theorem avoidable :
    ∃ bad : Finset (Hyper ℝ), ∀ [Dial] [Grid] [Spaced],
      (∀ n, ∀ t ∈ bad, t ∉ band n) → Nonempty Tolls := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1.01 * Expo.visc)
  obtain ⟨f, bad, hni, hf⟩ := fare k
  refine ⟨insert tg bad, ?_⟩
  intro _ _ _ avoid
  have h (d : Tag) := hf (center (cell d)) (Spaced.zone_I (cell_lt d) (center_mem _))
    _ (Spaced.zone_I (cell_lt d) (band_subset _ (roof_mem _))) (center_mem _).2
    (fun t ht => avoid _ t (Finset.mem_insert_of_mem ht))
    ((Weight.OK.hi _).trans (Real.exp_le_exp.mpr
      (hk.le.trans (le_add_of_nonneg_left zero_le_one))))
  exact ⟨⟨fun d => f (roof (cell d)), hni.after (ni_roof.after ni_cell),
    fun d _ ht => (Weight.OK.anti ht.1).trans (h d).1,
    fun d => (h d).2, fun d => avoid _ _ (Finset.mem_insert_self ..)⟩⟩

end

/-! ## Global shift -/

section
variable [Dial]

omit p in
/-- Shift all the bands together, within slabs, to miss all `bad` times. -/
private theorem shift_gap (bad : Finset (Hyper ℝ))
    (hc : C = 4 * ((bad.card + 1 : ℕ) : ℝ)) {u : Hyper ℝ} (hu : 0 < u) :
    let δ := pitch * u
    let a (x) (n : Hyper ℕ) := left + x + n.up * δ
    ∃ x, 0 ≤ x ∧ x + 2 * u < δ ∧ ∀ n, ∀ t ∈ bad, t ∉ Icc (a x n) (a x n + 2 * u) := by
  intro δ a
  have hp : 0 < δ := mul_pos pitch_pos hu
  let D := Fin (bad.card + 1)
  let x (i : ℕ) := Hyper.std (4 * i : ℝ) * u
  have xlo (i : ℕ) : 0 ≤ x i := by
    apply mul_nonneg _ hu.le
    transfer j
    positivity
  have gap {i j : ℕ} (h : i < j) : x i + 2 * u < x j := by
    unfold x
    rw [← add_mul]
    refine mul_lt_mul_of_pos_right ?_ hu
    transfer k
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith only [h]
  have xhi (i : D) : x i + 2 * u < δ := by
    unfold δ pitch
    rw [hc]
    exact gap i.isLt

  -- If all shifts fail, each one hits a distinct bad time — impossible.
  by_contra! h
  choose n t ht using fun i : D => h (x i) (xlo i) (xhi i)
  let f (i) : bad := ⟨t i, (ht i).1⟩
  have inj : Function.Injective f := by
    refine Function.Injective.of_lt_imp_ne fun i j hij he => ?_
    have eq : t i = t j := congrArg Subtype.val he
    have hi := (ht i).2
    rw [eq] at hi
    obtain ⟨lo, hi⟩ := hi
    obtain ⟨lo', hi'⟩ := (ht j).2
    unfold a at lo hi lo' hi'
    rcases le_or_gt (n i) (n j) with l | l
    · linarith only [hi, lo', gap hij, mul_le_mul_of_nonneg_right (Hyper.up_le.mpr l) hp.le]
    · have hn : (n j).up + 1 ≤ (n i).up := by
        transfer k [l]
        exact_mod_cast Nat.succ_le_of_lt l
      linarith only [hi', lo, xhi j, xlo i, mul_le_mul_of_nonneg_right hn hp.le]
  simpa [D] using Fintype.card_le_of_injective f inj

omit [Dial] in
private theorem length : ‖(right - left).col‖ = 1 := by
  let ℓ := (0.30 - 0.144 : ℝ)
  have e : right - left = Hyper.std ℓ - margin := by
    rw [right, left, sub_right_comm, ← Hyper.std_ofScientific, ← Hyper.std_ofScientific]
    rfl
  have h : ‖fixed ℓ‖ = 1 := norm_fixed (by norm_num [ℓ])
  rw [e, ((Hyper.projectsTo_std ℓ).sub rep_margin).col, um_sub_eq_left, h]
  rw [norm_cpowN, h, Real.exp_lt_one_iff, neg_neg_iff_pos]
  exact p.S_pos _

private theorem unit_width {k : Hyper ℕ} (hk : k.Poly)
    (hc : ‖(k + 1).colNat‖ = Real.exp rate) :
    ∃ u : Hyper ℝ, 0 < u ∧ u.Moderate ∧ ‖u.col‖ = Real.exp (-rate) ∧
      left + (k + 1).up * (pitch * u) = right := by
  let d := (k + 1).up * pitch
  have km : (k + 1).up.Moderate := (hk.add Hyper.small_one.poly).moderate
  have hm : d.Moderate := km.mul pitch_mod
  have hn : ‖d.col‖ = Real.exp rate := by
    unfold d
    rw [km.col_mul pitch_mod, norm_mul, pitch_norm, mul_one]
    exact hc
  have dp : 0 < d := mul_pos
    (by rw [Hyper.up_add, Hyper.up_one]; exact add_pos_of_nonneg_of_pos (Hyper.up_nonneg k) one_pos)
    pitch_pos
  have nz : d.col ≠ 0 := norm_pos_iff.mp (hn.symm ▸ Real.exp_pos _)
  have lm := moderate_right.sub (show left.Moderate from Hyper.moderate_ofScientific ..)
  have r := lm.represents.mul (hm.represents.inv nz)
  refine ⟨(right - left) * d⁻¹, mul_pos (sub_pos.mpr left_lt_right) (inv_pos.mpr dp),
    r.moderate, ?_, ?_⟩
  · rw [r.col, norm_mul, length, one_mul, norm_inv, hn, Real.exp_neg]
  · rw [← mul_assoc, mul_comm d, mul_assoc, inv_mul_cancel₀ dp.ne', mul_one, add_sub_cancel]

variable [HarmonicTransfer.FarApart]

private theorem certify [Grid] (poly : cells.Poly)
    (price : ‖w.col‖ = Real.exp (-rate))
    (period : left + (cells + 1).up * span = right)
    {x} (lo : 0 ≤ x) (hi : x + 2 * w < span)
    (label : ∀ n, foot n = left + x + n.up * span) : Spaced := by
  have pos := Grid.w_pos
  have sp : 0 < span := by linarith
  have tiny : span < margin := by
    refine span_mod.represents.lt rep_margin <| col_lt (cpowN_pos _).le ?_
    rw [norm_cpowN, span_norm, price, Real.exp_lt_exp]
    separate
  rw [Hyper.up_add, Hyper.up_one] at period
  have endpt : right - margin < foot cells := by rw [label]; linarith
  refine ⟨price, poly, ?_, ?_, ?_⟩
  · intro n hn
    have le : (n + 1).up ≤ cells.up := Hyper.up_le.mpr (by transfer i [hn]; exact hn)
    rintro _ ⟨l, h⟩
    constructor
    · refine le_trans ?_ l
      rw [label]
      exact (le_add_of_nonneg_right lo).trans
        (le_add_of_nonneg_right (mul_nonneg (Hyper.up_nonneg _) sp.le))
    · refine lt_of_le_of_lt h ?_
      rw [roof, center, label]
      linarith only [period, hi, mul_le_mul_of_nonneg_right le sp.le]
  · intro n hn t ht
    by_contra h
    have lo' := ht.1
    rw [center, hn] at lo'
    exact endpt.not_ge (lo'.trans (core_φ h).2)
  · rintro t ⟨l, h⟩
    refine ⟨ramp_late Grid.w_pos ?_, ramp_early ?_⟩
    · rw [label, Hyper.up_zero]
      linarith
    · linarith

end

/-- With `k` cells, we use `k+1` slabs; specify rate on slab count. -/
abbrev ProperCount (k : RepresentativeSequence ℕ) :=
  (Hyper.mk k).Poly ∧ ‖(Hyper.mk k + 1).colNat‖ = Real.exp rate

/-- The dial can be set so any cell count of the right size works. -/
theorem spacing [Cuts] [Weight] [Weight.OK] [HarmonicTransfer.FarApart] :
    ∃ _ : Dial, ∀ k : RepresentativeSequence ℕ, [∀ i, NeZero (k i)] → ProperCount k →
      ∃ _ : Grid, K = k ∧ Spaced ∧ Nonempty Tolls := by
  obtain ⟨bad, hb⟩ := avoidable
  obtain ⟨d, hc⟩ := exists_dial (4 * ((bad.card + 1 : ℕ) : ℝ))
    (by push_cast; linarith)
  refine ⟨d, ?_⟩
  intro k _ hk
  obtain ⟨u, hu, um, price, period⟩ := unit_width hk.1 hk.2
  obtain ⟨x, lo, hi, avoid⟩ := shift_gap bad hc hu
  have sm : (pitch * u).Moderate := pitch_mod.mul um
  let g : Grid := ⟨k, left + x + pitch * u, u,
    ((Hyper.moderate_ofScientific ..).add (sm.of_le lo (by linarith))).add sm,
    um, hu, norm_pos_iff.mp (by rw [price]; exact Real.exp_pos _)⟩
  have label (n) : foot n = left + x + n.up * span := by
    change left + x + span + (n.up - 1) * span = _
    ring
  have sp := certify hk.1 price period lo hi label
  refine ⟨g, rfl, sp, hb ?_⟩
  intro n t ht
  unfold band roof center
  rw [label]
  exact avoid _ t ht

end

/-!
## Flattening a moment page

Finite lemma independent of prices or placement.
Encode a scalar and jet page into a flat label vector of prescribed
width, keeping the scalar and a certain number of whole cells for
a fixed positive-dimensional projection of the jet. Use partial
coordinates of the last cell to make the map onto. Decoder is a
right inverse landing in the projection.
-/

namespace Raw
variable {q K J L : ℕ}

/-- Number of cells: budget whole cells after the scalar, plus one extra cell. -/
def count (J q L : ℕ) := (L - 1) / (q * J) + 1

/-- All coordinates (including one scalar). -/
abbrev Slot (K q J : ℕ) := Option (Mark K q × Fin J)

/-- Read in order, so we can drop all but an initial segment. -/
def ordinal : Slot K q J ≃ Fin (K * (q * J) + 1) :=
  (Equiv.optionCongr
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv))).trans
    (finSuccEquiv _).symm

theorem capacity (h : K = count J q L) (hp : 0 < q * J) : L ≤ K * (q * J) + 1 := by
  rw [h, count, add_mul, one_mul]
  exact Nat.sub_le_iff_le_add.mp (Nat.lt_div_mul_add hp).le

theorem ordinal_none : (ordinal (none : Slot K q J)).val = 0 := rfl

theorem kept (h : K = count J q L)
    (d : Mark K q) (hd : d.1.val + 1 < K) (j : Fin J) :
    (ordinal (some (d, j))).val < L := by
  have hm : d.1.val + 1 ≤ (L - 1) / (q * J) := by unfold count at h; omega
  have hl : q * J * (d.1.val + 1) ≤ L - 1 :=
    (Nat.mul_le_mul_left _ hm).trans (Nat.mul_div_le _ _)
  change (finProdFinEquiv (d.2, j)).val + q * J * d.1.val + 1 < L
  rw [mul_add, mul_one] at hl
  omega

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : E →L[ℝ] E}

/-- Coordinate system on the range of `P`; `out` records the projection of the input. -/
structure Coordinates (P : E →L[ℝ] E) (J : ℕ) where
  inwards : (Fin J → ℝ) →L[ℝ] E
  out : E →L[ℝ] (Fin J → ℝ)
  out_in x : out (inwards x) = x
  in_out x : inwards (out x) = P x

theorem coordinates [FiniteDimensional ℝ E]
    (hid : ∀ x, P (P x) = P x) (hn : ∃ x, P x ≠ 0) :
    ∃ J, 0 < J ∧ Nonempty (Coordinates P J) := by
  let p := P.toLinearMap.rangeRestrict
  let S := P.toLinearMap.range
  let F := (Module.finBasis ℝ S).equivFun
  have fixed (x : S) : p x = x := by
    obtain ⟨_, y, rfl⟩ := x
    exact Subtype.ext (hid _)
  have : Nontrivial S := by
    obtain ⟨x, hx⟩ := hn
    exact ⟨p x, 0, fun h => hx (congrArg Subtype.val h)⟩
  refine ⟨_, Module.finrank_pos,
    ⟨⟨(S.subtype.comp F.symm.toLinearMap).toContinuousLinearMap,
    (F.toLinearMap.comp p).toContinuousLinearMap, ?_, ?_⟩⟩⟩
  · intro x
    change F (p (F.symm x)) = x
    rw [fixed, F.apply_symm_apply]
  · intro x
    change (F.symm (F (p x)) : S).val = (p x).val
    rw [F.symm_apply_apply]

namespace Coordinates
variable (g : Coordinates P J)

abbrev Packet (K q) (E : Type) := ℝ × (Mark K q → E)
abbrev Flat (L) := Fin L → ℝ

/-- Would-be contribution at a coordinate, before trimming. -/
def slot : Slot K q J → Packet K q E →L[ℝ] ℝ
  | none => .fst ..
  | some (d, j) => .comp (.proj j) (g.out.comp (.comp (.proj d) (.snd ..)))

/-- Flatten and trim. -/
def put (h : L ≤ K * (q * J) + 1) : Packet K q E →L[ℝ] Flat L :=
  .pi fun j => g.slot (ordinal.symm (Fin.castLE h j))

/-- Retrieve a coordinate, or zero if trimmed. -/
def get (s : Slot K q J) : Flat L →L[ℝ] ℝ :=
  if h : (ordinal s).val < L then .proj ⟨_, h⟩ else 0

/-- Decoder. -/
def unpack (K q) : Flat L →L[ℝ] Packet K q E :=
  .prod (get (none : Slot K q J)) (.pi fun d =>
    g.inwards.comp (.pi fun j => get (some (d, j))))

theorem put_unpack (h : L ≤ K * (q * J) + 1) (x : Flat L) :
    g.put h (g.unpack K q x) = x := by
  have atslot (s : Slot K q J) : g.slot s (g.unpack K q x) = get s x := by
    rcases s with _ | ⟨d, j⟩
    · rfl
    change g.out (g.inwards (fun i => get (some (d, i)) x)) j = _
    rw [g.out_in]
  funext j
  change g.slot (ordinal.symm (Fin.castLE h j)) (g.unpack K q x) = _
  rw [atslot, get]
  simp

theorem unpack_pos (x : Flat L) (d : Mark K q) :
    P ((g.unpack K q x).2 d) = (g.unpack K q x).2 d := by
  rw [← g.in_out]
  exact congrArg g.inwards (g.out_in _)

theorem get_put (h : L ≤ K * (q * J) + 1) (x : Packet K q E)
    (s : Slot K q J) (hs : (ordinal s).val < L) :
    get s (g.put h x) = g.slot s x := by
  rw [get, dite_eq_left hs]
  change g.slot (ordinal.symm (ordinal s)) x = _
  rw [Equiv.symm_apply_apply]

theorem unpack_put_scalar [NeZero L] (h : L ≤ K * (q * J) + 1) (x : Packet K q E) :
    (g.unpack K q (g.put h x)).1 = x.1 :=
  g.get_put h x none (by rw [ordinal_none]; exact NeZero.pos L)

theorem unpack_put_kept (h : L ≤ K * (q * J) + 1) (hn : K = count J q L)
    (x : Packet K q E) (d : Mark K q) (hd : d.1.val + 1 < K) :
    (g.unpack K q (g.put h x)).2 d = P (x.2 d) := by
  rw [← g.in_out]
  change g.inwards (fun j => get (some (d, j)) (g.put h x)) = _
  congr 1
  funext j
  exact g.get_put h x _ (kept hn d hd j)

theorem put_norm (h : L ≤ K * (q * J) + 1) :
    ‖g.put h‖ ≤ max 1 ‖g.out‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  change ‖g.slot (ordinal.symm (Fin.castLE h j)) x‖ ≤ _
  rcases ordinal.symm (Fin.castLE h j) with _ | ⟨d, i⟩
  · exact (norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))
  · refine (norm_le_pi_norm (g.out (x.2 d)) i).trans ((g.out.le_opNorm _).trans ?_)
    gcongr
    · exact le_max_right ..
    · exact (norm_le_pi_norm x.2 d).trans (norm_snd_le x)

theorem unpack_norm :
    ‖g.unpack (L := L) K q‖ ≤ max 1 ‖g.inwards‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have b (s : Slot K q J) : ‖get s x‖ ≤ ‖x‖ := by
    rw [get]
    split
    · rename_i h
      exact norm_le_pi_norm x (⟨_, h⟩ : Fin L)
    · simp
  rw [Prod.norm_def]
  refine max_le ((b none).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..)))
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun d => ?_)
  change ‖g.inwards (fun j => get (some (d, j)) x)‖ ≤ _
  refine (g.inwards.le_opNorm _).trans ?_
  gcongr
  · exact le_max_right ..
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ => b _

end Coordinates

end Raw

open FrameRegistration
open scoped FastVJet FastRealJet

variable [Scale] [p : Params]

/-! ## Positive jets (zero constant term) -/

def Raw.posPart : HighJet →L[ℝ] HighJet :=
  .id _ _ - (VJet.constant (p.K 1070)).comp (VJet.evalL 0)

section
variable [HarmCol]
open VJet

/-- Project a jet to vanish at the given station `z`. -/
def project (z : AsymptoticVector3) : FieldsAt →L[𝓡] FieldsAt :=
  .id _ _ - (cconstant (p.K 1070)).comp (cevalL z)

lemma project_apply (z x) :
    project z x = x - cconstant (p.K 1070) (ceval x z) := rfl

lemma eval_project (z x) : ceval (project z x) z = 0 := by
  rw [project_apply, ceval_sub, ceval_cconstant, sub_self]

lemma proj_twice (z u x) : project z (project u x) = project z x := by
  rw [project_apply u, map_sub, project_apply z (cconstant _ _), ceval_cconstant,
    sub_self, sub_zero]

/-- Projection to positive jets. -/
abbrev P := project 0

theorem P_P (x : FieldsAt) : P (P x) = P x := proj_twice ..

theorem represents_P {x : FieldsAt} {x₀} (hx : Represents x₀ x) :
    Represents (fun i => Raw.posPart (x₀ i)) (P x) :=
  hx.sub (represents_cconstant _ (represents_ceval (x' := fun _ => 0) hx Represents.zero))

theorem ni_P : NearlyInternal P := ⟨_, fun _ _ _ => represents_P⟩

theorem norm_P : ‖P‖ ≤ 1 := by
  rw [← Real.exp_zero, norm_CLM_repOn (L := fun _ => Raw.posPart) (fun _ _ _ => represents_P),
    scalePower_zero]
  exact Growth.const _

lemma Raw.posPart_posPart (x : HighJet) : posPart (posPart x) = posPart x := by
  have h (y : HighJet) : fixed (posPart y) = P (fixed y) :=
    (represents_fixed _).eq (represents_P (represents_fixed _))
  exact fixed_injective (by rw [h, h, P_P])

end

open scoped Matrix in
/-- The positive jet subspace is nontrivial: witness the diagonal `(1,-1,0)` flow. -/
theorem positive_coords [HarmCol] :
    ∃ J, 0 < J ∧ Nonempty (Raw.Coordinates Raw.posPart J) := by
  refine Raw.coordinates Raw.posPart_posPart ?_
  by_contra! h
  let M : AsymptoticMatrix3 := Matrix.diagonal ![1, -1, 0]
  let j := VJet.clinear (p.K 1070) M
  have hj (x) : VJet.ceval j x = M *ᵥ x := VJet.ceval_clinear (p.K_pos _)
    (by simp [M]) (by simp [M, Fin.sum_univ_three]) x
  have e : P j = 0 := (represents_P (represents_reprSeq j)).eq_of_eq Represents.zero
    (holds_of_all fun _ => h _)
  rw [P, project_apply, hj, Matrix.mulVec_zero, map_zero, sub_zero] at e
  have e' := congrFun (hj ![1, 0, 0]) 0
  rw [e, VJet.ceval_zero] at e'
  simp [M, Matrix.mulVec_diagonal] at e'

/-! ## Flattening -/

variable [Width] [Dial]
abbrev slots (i : ℕ) := (Width.table i).u

abbrev blocks (J : ℕ) (i : ℕ) := Raw.count J (q i) (slots i)

private theorem proper [Width.Sized] {J} (hj : 0 < J) :
    ProperCount (blocks J) := by
  let l := Hyper.mk slots
  let k := Hyper.mk (blocks J)
  let b := Hyper.mk q * Hyper.std J
  have rep : l.up.ProjectsTo (cpowN rate) :=
    Hyper.projectsTo_mk.mpr ((represents_cpowN _).congr
      (Width.Sized.pins.mono fun _ hi => hi.u.symm))
  have lnorm : ‖l.colNat‖ = Real.exp rate := by rw [Hyper.colNat, rep.col, norm_cpowN]
  have kl : k ≤ l := by
    transfer i
    have := NeZero.pos (slots i)
    exact le_trans (Nat.succ_le_succ (Nat.div_le_self ..)) (by omega)
  have lk : l ≤ (k + 1) * b := by
    transfer i
    have h : 0 < q i * J := Nat.mul_pos (NeZero.pos _) hj
    refine le_trans (Raw.capacity (K := blocks J i) rfl h) ?_
    rw [add_mul, one_mul]
    exact Nat.add_le_add_left h _
  have lp : l.Poly := rep.moderate
  have kp := lp.mono kl
  have one := Hyper.small_one.poly
  have kp' := kp.add one
  refine ⟨kp, le_antisymm ?_ ?_⟩
  · change ‖(k + 1).colNat‖ ≤ _
    rw [kp.colNat_add one, Hyper.colNat_one]
    refine um_add ((norm_mono kp.colNat_nonneg (lp.colNat_mono kl)).trans_eq lnorm) ?_
    rw [norm_one]
    exact Real.one_le_exp (p.S_pos _).le
  · have bs : b.Small := q_small.mul (Hyper.small_std _)
    rw [← lnorm]
    refine (norm_mono lp.colNat_nonneg ((kp'.mul bs.poly).colNat_mono lk)).trans ?_
    rw [kp'.colNat_mul bs.poly]
    exact um_mul_right le_rfl bs.norm_colNat_le

variable [Grid] [HarmCol]
abbrev Sheet := Page HighJet

def Positive (a : Sheet) : Prop := ∀ d, P (cget a d) = cget a d
abbrev Whole (d : Tag) := cell d + 1 < cells

/-- Specification of the exact width codec. Unpack is a right inverse,
positive; the other round trip is exact at scalar, projects at whole cells. -/
class Codec where
  pack : (𝓡 × Sheet) →L[𝓡] U
  unpack : U →L[𝓡] (𝓡 × Sheet)
  ni_pack : NearlyInternal pack
  ni_unpack : NearlyInternal unpack
  norm_pack : ‖pack‖ ≤ 1
  norm_unpack : ‖unpack‖ ≤ 1
  section_id (u) : pack (unpack u) = u
  positive (u) : Positive (unpack u).2
  scalar (x) : (unpack (pack x)).1 = x.1
  at_cell (x d) : Whole d → cget (unpack (pack x)).2 d = P (cget x.2 d)

export Codec (pack unpack)

private theorem codec {J} (hj : 0 < J) (g : Raw.Coordinates Raw.posPart J)
    (h : K = blocks J) : Nonempty Codec := by
  have hn (i) : K i = Raw.count J (q i) (slots i) := congrFun h i
  have cap (i) := Raw.capacity (hn i) (Nat.mul_pos (NeZero.pos _) hj)
  have pk : (fun i => g.put (cap i)) ≼ scalePower 0 := by
    rw [scalePower_zero]
    exact Growth.of_le_const _ (holds_of_all fun _ => g.put_norm _)
  have up : (fun i => g.unpack (L := slots i) (K i) (q i)) ≼ scalePower 0 := by
    rw [scalePower_zero]
    exact Growth.of_le_const _ (holds_of_all fun _ => g.unpack_norm)
  obtain ⟨pack, r⟩ := exists_CLM_repOn (X := 𝓡 × Sheet) (Y := U) pk.polyGrowth
  obtain ⟨unpack, s⟩ := exists_CLM_repOn (X := U) (Y := 𝓡 × Sheet) up.polyGrowth
  refine ⟨⟨pack, unpack, ⟨_, r⟩, ⟨_, s⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← Real.exp_zero]
    exact (norm_CLM_repOn r).mpr pk
  · rw [← Real.exp_zero]
    exact (norm_CLM_repOn s).mpr up
  · intro u
    exact (r trivial (s trivial (represents_reprSeq u))).eq_of_eq (represents_reprSeq u)
      (holds_of_all fun _ => g.put_unpack ..)
  · intro u d
    have ev := (s trivial (represents_reprSeq u)).snd.cget (represents_reprSeq d)
    exact (represents_P ev).eq_of_eq ev (holds_of_all fun _ => g.unpack_pos ..)
  · intro x
    exact (s trivial (r trivial (represents_reprSeq x))).fst.eq_of_eq (represents_reprSeq x).fst
      (holds_of_all fun _ => g.unpack_put_scalar ..)
  · intro x d hd
    refine ((s trivial (r trivial (represents_reprSeq x))).snd.cget (represents_reprSeq d)).eq_of_eq
      (represents_P ((represents_reprSeq x).snd.cget (represents_reprSeq d))) ?_
    transfer i [hd]
    exact g.unpack_put_kept (cap i) (hn i) _ _ hd

omit [Dial] [Grid] in
/-- Find grid with tolls and exact width codec. -/
theorem engage [HarmonicTransfer.FarApart] [Cuts] [Weight] [Weight.OK]
    [Width.Sized] :
    ∃ _ : Dial, ∃ _ : Grid, Spaced ∧ Nonempty Tolls ∧ Nonempty Codec := by
  obtain ⟨J, hj, ⟨g⟩⟩ := positive_coords
  obtain ⟨d, hd⟩ := spacing
  have nz (i) : NeZero (blocks J i) := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨G, e, hp, ht⟩ := hd (blocks J) (proper hj)
  exact ⟨d, G, hp, ht, codec hj g e⟩

end StableCascade.Tests.Stamp

end

end OAI.MathematicalPhysics.NavierStokes
