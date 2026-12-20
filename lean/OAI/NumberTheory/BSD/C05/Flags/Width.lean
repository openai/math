module

public import OAI.NumberTheory.BSD.C05.Flags.Push
import OAI.NumberTheory.BSD.C05.Flags.GradeFlag

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
open scoped unitInterval

namespace OAI.NumberTheory.HeckeWeil.AR

variable {X : Type*} [Flags X]

lemma InCap.pair_sub_le {a b : ℝ} {z : X} (h : InCap a b z) (x y : X) :
    pair x z - pair y z ≤ b * gap x y - a * gap y x := by
  have hx := pair_mono_diff (show x ⊓ y ≤ x from inf_le_left) h.2
  have hy := pair_mono_diff (show x ⊓ y ≤ y from inf_le_right) h.1
  simp only [pair_anchor] at hx hy
  rw [gap_eq, gap_eq, inf_comm y]
  linarith only [hx, hy]

lemma InCap.abs_pair_sub_le {M : ℝ} {z : X} (h : InCap (-M) M z) (x y : X) :
    |pair x z - pair y z| ≤ M * d1 x y := by
  rw [abs_le, d1_eq]
  constructor
  · linarith only [h.pair_sub_le y x]
  · linarith only [h.pair_sub_le x y]

end OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Blocks

variable {L : Type*} [RankLat L]

section

variable {ι : Type*} [Fintype ι] (b : Blocks L ι) (x y : F L) (c d : ι → ℝ)

/-- Binary charge is a cut indicator. -/
lemma flag_indicator (s : Set ι) : b.flag (s.indicator 1) = indic (b.mask s) := by
  refine cut_ext fun t => ?_
  rw [cut_flag, indic, cut_ind]
  split_ifs with h k
  · rw [show {i | t ≤ s.indicator (1 : ι → ℝ) i} = Set.univ by
      ext i; by_cases hi : i ∈ s <;> simp [hi] <;> linarith, mask_univ]
  · congr 1
    ext i; by_cases hi : i ∈ s <;> simp [hi] <;> linarith
  · rw [show {i | t ≤ s.indicator (1 : ι → ℝ) i} = ∅ by
      ext i; by_cases hi : i ∈ s <;> simp [hi] <;> linarith, mask_empty]

@[simp] lemma width_neg : b.width x (-c) = b.width x c := by
  unfold width
  rw [neg_neg]
  ring

@[simp] lemma width_zero_left : b.width 0 c = 0 := by simp [width]

lemma width_chord_le (t : I) :
    b.width (chord x y t) c ≤ (1 - t) * b.width x c + t * b.width y c := by
  unfold width
  linarith only [pair_chord x y (b.flag c) t, pair_chord x y (b.flag (-c)) t]

lemma width_cadd_le : b.width (cadd x y) c ≤ b.width x c + b.width y c := by
  unfold width
  linarith only [pair_cadd x y (b.flag c), pair_cadd x y (b.flag (-c))]

lemma width_dil {r : ℝ} (hr : 0 ≤ r) : b.width (dil r x) c = r * b.width x c := by
  rw [width, width, pair_dil_left hr, pair_dil_left hr]
  ring

lemma width_submod_left :
    b.width (x ⊓ y) c + b.width (x ⊔ y) c ≤ b.width x c + b.width y c := by
  unfold width
  linarith only [pair_supermod x y (b.flag c), pair_supermod x y (b.flag (-c))]

variable {κ : Type*} [Fintype κ]

lemma Fits.coarsen {b : Blocks L ι} {x} (hx : b.Fits x) (p : ι → κ) :
    (b.coarsen p).Fits x := fun t => (hx t).coarsen p

lemma flag_coarsen (p : ι → κ) (d : κ → ℝ) :
    (b.coarsen p).flag d = b.flag (d ∘ p) := by
  refine cut_ext fun t => ?_
  rw [cut_flag, cut_flag, mask_coarsen]
  rfl

lemma width_coarsen (p : ι → κ) (d : κ → ℝ) :
    (b.coarsen p).width x d = b.width x (d ∘ p) := by
  rw [width, flag_coarsen, flag_coarsen]
  rfl

lemma width_coarsen_grF_le {κ : Type} [Fintype κ] [LinearOrder κ] (p : ι → κ) :
    b.width ((b.coarsen p).grF x) c ≤ b.width x c := by
  have h (d : ι → ℝ) := (b.coarsen p).le_pair_grF x (b.flag d)
  simp_rw [((b.fits_flag _).coarsen p).grF] at h
  exact sub_le_sub (neg_le_neg (h c)) (h (-c))

end

variable {ι : Type} [Fintype ι] (b : Blocks L ι) (x y : F L) (c d : ι → ℝ)

/-! ### Charge flags -/

lemma flag_const (t : ℝ) : b.flag (fun _ => t) = anchor t := (b.fits_anchor t).mix_const

@[simp] lemma flag_zero : b.flag 0 = 0 := (b.flag_const 0).trans anchor_zero

lemma flag_inf : b.flag (c ⊓ d) = b.flag c ⊓ b.flag d := by
  refine (b.fits_flag _).ext_restr ((b.fits_flag c).inf (b.fits_flag d)) fun i => ?_
  rw [(b.fits_flag c).restr_inf (b.fits_flag d), restr_flag, restr_flag, restr_flag]
  exact anchor_mono.map_inf (c i) (d i)

lemma flag_sup : b.flag (c ⊔ d) = b.flag c ⊔ b.flag d := by
  refine (b.fits_flag _).ext_restr ((b.fits_flag c).sup (b.fits_flag d)) fun i => ?_
  rw [(b.fits_flag c).restr_sup (b.fits_flag d), restr_flag, restr_flag, restr_flag]
  exact anchor_mono.map_sup (c i) (d i)

lemma flag_add : b.flag (c + d) = cadd (b.flag c) (b.flag d) := by
  rw [← (b.fits_flag c).add_eq_cadd, ← zero_add_eq_flag, ← zero_add_eq_flag, add_add]

lemma flag_add_const (t : ℝ) : b.flag (c + fun _ => t) = shift (b.flag c) t := by
  rw [flag_add, flag_const, cadd_anchor]

lemma flag_smul {r : ℝ} (hr : 0 ≤ r) : b.flag (r • c) = dil r (b.flag c) := by
  refine (b.fits_flag _).ext_restr ((b.fits_flag c).dil r) fun i => ?_
  rw [restr_flag, restr_dil, restr_flag, dil_anchor hr]
  rfl

lemma continuous_flag : Continuous b.flag :=
  b.continuous_mix.comp <| continuous_pi fun i => continuous_anchor.comp (continuous_apply i)

lemma len_flag : len (b.flag c) = ∑ i, len (b.block i) * c i := by
  rw [(b.fits_flag c).len_eq]
  simp [rate_F, total_Iic, mul_comm]

@[simp] lemma len_flag_neg : len (b.flag (-c)) = -len (b.flag c) := by simp [len_flag]

@[simp] lemma size_flag_neg : size (b.flag (-c)) = size (b.flag c) := by
  refine (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).mp ?_
  simp [size_flag_sq]

lemma Fits.pair_flag {b : Blocks L ι} {x} (hx : b.Fits x) (c : ι → ℝ) :
    pair x (b.flag c) = ∑ i, c i * len (restr (b.block i) x) := by
  rw [hx.pair_eq (b.fits_flag _)]
  simp only [restr_flag, pair_anchor]

lemma pair_flag_flag :
    pair (b.flag c) (b.flag d) = ∑ i, len (b.block i) * c i * d i := by
  rw [(b.fits_flag c).pair_flag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [restr_flag, len_anchor, rate_F, total_Iic]
  ring

lemma dist_flag : dist (b.flag c) (b.flag d) = size (b.flag (c - d)) := by
  rw [← (b.fits_flag c).dist_add (b.fits_flag d) (-d), (b.fits_flag c).add_eq_cadd,
    (b.fits_flag d).add_eq_cadd, ← flag_add, ← flag_add, ← sub_eq_add_neg, add_neg_cancel,
    flag_zero, dist_origin]

lemma size_flag_sq_le {M : ℝ} (h : ∀ i, |c i| ≤ M) :
    size (b.flag c) ^ 2 ≤ total L * M ^ 2 := by
  rw [size_flag_sq, ← b.mass, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp (h i)).1
    (abs_le.mp (h i)).2) (len_nonneg _)

lemma inCap_flag {m M : ℝ} (h : ∀ i, c i ∈ Set.Icc m M) : InCap m M (b.flag c) := by
  unfold InCap
  rw [← b.flag_const, ← b.flag_const]
  exact ⟨b.mono_flag fun i => (h i).1, b.mono_flag fun i => (h i).2⟩

/-! ### Seminorm -/

@[simp] lemma width_zero : b.width x 0 = 0 := by simp [width]

lemma Fits.width_eq_zero {b : Blocks L ι} {x} (hx : b.Fits x) (c : ι → ℝ) :
    b.width x c = 0 := by simp [width, hx.pair_flag]

@[simp] lemma width_shift (t : ℝ) : b.width (shift x t) c = b.width x c := by
  rw [width, width, pair_shift_left, pair_shift_left, len_flag_neg]
  ring

lemma width_add_const (t : ℝ) : b.width x (c + fun _ => t) = b.width x c := by
  rw [width, width, neg_add, show -(fun _ : ι => t) = fun _ => -t from rfl,
    flag_add_const, flag_add_const, pair_shift_right, pair_shift_right]
  ring

lemma width_const (t : ℝ) : b.width x (fun _ => t) = 0 := by
  simpa using b.width_add_const x 0 t

lemma width_submod :
    b.width x (c ⊓ d) + b.width x (c ⊔ d) ≤ b.width x c + b.width x d := by
  unfold width
  rw [neg_inf, neg_sup, flag_inf, flag_sup, flag_sup, flag_inf]
  simp_rw [pair_comm x]
  linarith only [pair_supermod (b.flag c) (b.flag d) x,
    pair_supermod (b.flag (-c)) (b.flag (-d)) x]

lemma width_add_le : b.width x (c + d) ≤ b.width x c + b.width x d := by
  unfold width
  rw [neg_add, flag_add, flag_add]
  simp_rw [pair_comm x]
  linarith only [pair_cadd (b.flag c) (b.flag d) x,
    pair_cadd (b.flag (-c)) (b.flag (-d)) x]

lemma width_nonneg : 0 ≤ b.width x c := by
  have := b.width_add_le x c (-c)
  rw [add_neg_cancel, width_zero, width_neg] at this
  linarith

lemma width_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    b.width x (r • c) = r * b.width x c := by
  rw [width, width, ← smul_neg, flag_smul _ _ hr, flag_smul _ _ hr, pair_dil_right hr,
    pair_dil_right hr]
  ring

lemma width_smul (r : ℝ) : b.width x (r • c) = |r| * b.width x c := by
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h, b.width_smul_of_nonneg x c h]
  · rw [abs_of_nonpos h, ← b.width_smul_of_nonneg x c (neg_nonneg.mpr h), neg_smul, width_neg]

lemma convexOn_width : ConvexOn ℝ Set.univ (b.width x) := by
  refine ⟨convex_univ, fun c _ d _ p q hp hq _ => (b.width_add_le ..).trans_eq ?_⟩
  rw [b.width_smul_of_nonneg x c hp, b.width_smul_of_nonneg x d hq]
  rfl

lemma width_sum_le {α : Type*} (s : Finset α) (v : α → ι → ℝ) :
    b.width x (∑ a ∈ s, v a) ≤ ∑ a ∈ s, b.width x (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (b.width_add_le ..).trans (add_le_add le_rfl ih)

lemma width_expect_le {α : Type*} (s : Finset α) (v : α → ι → ℝ) :
    b.width x (s.expect v) ≤ s.expect (fun a => b.width x (v a)) := by
  unfold Finset.expect
  rw [← NNRat.cast_smul_eq_nnqsmul ℝ, ← NNRat.cast_smul_eq_nnqsmul ℝ,
    b.width_smul_of_nonneg x _ (NNRat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (b.width_sum_le ..) (NNRat.cast_nonneg _)

/-! ### Continuity -/

lemma abs_width_sub_left :
    |b.width x c - b.width y c| ≤ 2 * size (b.flag c) * dist x y := by
  have h := abs_le.mp (abs_pair_sub_left x y (b.flag c))
  have h' := abs_le.mp (abs_pair_sub_left x y (b.flag (-c)))
  rw [b.size_flag_neg] at h'
  unfold width
  rw [abs_le]
  constructor <;> linarith only [h, h']

lemma abs_width_sub_left_d1 {M : ℝ} (hc : ∀ i, |c i| ≤ M) :
    |b.width x c - b.width y c| ≤ 2 * M * d1 x y := by
  have h := abs_le.mp ((b.inCap_flag c fun i => abs_le.mp (hc i)).abs_pair_sub_le x y)
  have hn (i) : |(-c) i| ≤ M := by simpa using hc i
  have h' := abs_le.mp ((b.inCap_flag _ fun i => abs_le.mp (hn i)).abs_pair_sub_le x y)
  unfold width
  rw [abs_le]
  constructor <;> linarith only [h, h']

lemma width_le : b.width x c ≤ 2 * size x * size (b.flag c) := by
  refine le_trans ?_ (show 2 * size (b.flag c) * size x ≤ _ from le_of_eq (by ring))
  simpa [dist_origin] using (le_abs_self _).trans (b.abs_width_sub_left x 0 c)

lemma abs_width_sub_le : |b.width x c - b.width x d| ≤ b.width x (c - d) := by
  have h := b.width_add_le x (c - d) d
  have h' := b.width_add_le x (d - c) c
  rw [sub_add_cancel] at h h'
  rw [← neg_sub, width_neg] at h'
  rw [abs_le]
  constructor <;> linarith

lemma abs_width_sub_right :
    |b.width x c - b.width x d| ≤ 2 * size x * size (b.flag (c - d)) :=
  (b.abs_width_sub_le ..).trans (b.width_le ..)

lemma continuous_width : Continuous (Function.uncurry b.width) :=
  (continuous_fst.pair (b.continuous_flag.comp continuous_snd)).neg.sub
    (continuous_fst.pair (b.continuous_flag.comp continuous_snd.neg))

lemma continuous_width_left : Continuous (fun z => b.width z c) :=
  (continuous_id.pair (continuous_const (y := b.flag c))).neg.sub
    (continuous_id.pair (continuous_const (y := b.flag (-c))))

lemma continuous_width_right : Continuous (b.width x) :=
  ((continuous_const (y := x)).pair b.continuous_flag).neg.sub
    ((continuous_const (y := x)).pair (b.continuous_flag.comp continuous_id.neg))

end OAI.NumberTheory.ShaFiniteness.Blocks

end
end

/-!
# Supporting linear forms for width

Grade along the sectors in decreasing charge order with ties resolved
independently of the flag. The resulting split flag gives a linear
majorant of the pairing as a function of charges, sharp there and
depending well on the flag.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Blocks

open HeckeWeil.AR

variable {L : Type*} [RankLat L]

section

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (b : Blocks L ι)

lemma grade_inf_mask (A : L) {s : Set ι} (hs : IsLowerSet s) :
    b.grade (A ⊓ b.mask s) = b.grade A ⊓ b.mask s := by
  refine le_antisymm (le_inf (b.mono_grade inf_le_left)
    ((b.mono_grade inf_le_right).trans_eq (b.split_mask s).grade)) ?_
  rw [inf_comm (b.grade A), b.mask_inf_split (b.split_grade A)]
  refine iSup₂_le fun i hi => le_trans ?_ (inf_le_right (a := b.block i))
  have h : b.mask (Set.Iio i) ≤ b.mask s := b.mono_mask fun _ hj => hs (le_of_lt hj) hi
  rw [block_inf_grade, block_inf_grade, ← sup_inf_assoc_of_le A h, ← inf_assoc]
  exact le_inf le_rfl (inf_le_left.trans (b.block_le_mask hi))

end

variable {ι : Type} [Fintype ι] (b : Blocks L ι) (x y : F L)

lemma pair_grF_flag [LinearOrder ι] {c : ι → ℝ} (hc : Antitone c) :
    pair (b.grF x) (b.flag c) = pair x (b.flag c) := by
  refine BSD.pair_eq_of_len_inf fun s t => ?_
  rw [cut_grF, cut_flag, ← grade_inf_mask, len_grade]
  exact fun _ _ le h => le_trans h (hc le)

/-- Deterministic order sorting by decreasing charge (ties arbitrary). -/
@[expose, implicit_reducible] def chargeOrder (c : ι → ℝ) : LinearOrder ι :=
  LinearOrder.lift' (fun i => toLex (-c i, Fintype.equivFin ι i)) fun _ _ h =>
    (Fintype.equivFin ι).injective (congrArg (Prod.snd ∘ ofLex) h)

lemma chargeOrder_antitone (c : ι → ℝ) : letI := chargeOrder c; Antitone c := by
  let := chargeOrder c
  intro i j h
  change toLex (-c i, Fintype.equivFin ι i) ≤ toLex (-c j, Fintype.equivFin ι j) at h
  exact neg_le_neg_iff.mp (Prod.Lex.monotone_fst _ _ h)

variable (c d : ι → ℝ)

/-- Supporting functional for pairing (from above). -/
def pairForm : (ι → ℝ) →ₗ[ℝ] ℝ := by
  letI := chargeOrder c
  let z := b.grF x
  have hz := b.fits_grF x
  exact {
    toFun := fun v => pair z (b.flag v)
    map_add' v w := by simp [z, hz.pair_flag, add_mul, Finset.sum_add_distrib]
    map_smul' t v := by simp [z, hz.pair_flag, Finset.mul_sum, mul_assoc] }

lemma pairForm_apply :
    b.pairForm x c d = (letI := chargeOrder c; pair (b.grF x) (b.flag d)) := by
  unfold pairForm
  rfl

lemma pairForm_self : b.pairForm x c c = pair x (b.flag c) :=
  letI := chargeOrder c
  b.pair_grF_flag x (chargeOrder_antitone c)

lemma le_pairForm : pair x (b.flag d) ≤ b.pairForm x c d := by
  let := chargeOrder c
  have := b.le_pair_grF x (b.flag d)
  rw [(b.fits_flag d).grF] at this
  exact this

lemma abs_pairForm_sub_le {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, |d i| ≤ M) :
    |b.pairForm x c d - b.pairForm y c d| ≤ M * d1 x y :=
  letI := chargeOrder c
  ((b.inCap_flag d (fun i => abs_le.mp (hd i))).abs_pair_sub_le (b.grF x) (b.grF y)).trans
    (mul_le_mul_of_nonneg_left (b.d1_grF x y) hM)

/-- Supporting functional for width (from below). -/
def widthForm : (ι → ℝ) →ₗ[ℝ] ℝ := b.pairForm x (-c) - b.pairForm x c

lemma widthForm_apply : b.widthForm x c d = -b.pairForm x c d - b.pairForm x (-c) (-d) := by
  rw [map_neg, widthForm, LinearMap.sub_apply]
  ring

lemma widthForm_self : b.widthForm x c c = b.width x c := by
  rw [widthForm_apply, pairForm_self, pairForm_self, width]

lemma widthForm_le : b.widthForm x c d ≤ b.width x d := by
  rw [widthForm_apply]
  exact sub_le_sub (neg_le_neg (b.le_pairForm ..)) (b.le_pairForm ..)

lemma abs_widthForm_le : |b.widthForm x c d| ≤ b.width x d := by
  have := b.widthForm_le x c (-d)
  rw [map_neg, width_neg, neg_le] at this
  exact abs_le.mpr ⟨this, b.widthForm_le ..⟩

lemma abs_widthForm_sub_le {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, |d i| ≤ M) :
    |b.widthForm x c d - b.widthForm y c d| ≤ 2 * M * d1 x y := by
  have h := abs_le.mp (b.abs_pairForm_sub_le x y c d hM hd)
  have h' := abs_le.mp (b.abs_pairForm_sub_le x y (-c) d hM hd)
  rw [widthForm, widthForm, LinearMap.sub_apply, LinearMap.sub_apply, abs_le]
  constructor <;> linarith only [h, h']

end OAI.NumberTheory.ShaFiniteness.Blocks

end
end

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Blocks

open HeckeWeil.AR MeasureTheory
open scoped symmDiff BigOperators

variable {L : Type*} [RankLat L]

section

variable {ι : Type} [Fintype ι] (b : Blocks L ι) (x : F L) (c : ι → ℝ)

private lemma width_ind_cut :
    (fun t => b.width (ind (cut x t)) c) =
    (fun t => -layer (fun U => pair (ind U) (b.flag c)) x t -
      layer (fun U => pair (ind U) (b.flag (-c))) x t) := by
  funext t
  simp only [width, layer, ind_top, pair_anchor_left, len_flag_neg]
  split <;> ring

lemma integrable_width_ind :
    Integrable (fun t => b.width (ind (cut x t)) c) := by
  rw [width_ind_cut]
  exact (integrable_layer_pair ..).neg.sub (integrable_layer_pair ..)

lemma integral_width_ind : (∫ t, b.width (ind (cut x t)) c) = b.width x c := by
  rw [width_ind_cut, integral_sub]
  · rw [integral_neg, integral_layer_pair, integral_layer_pair, width]
  · exact (integrable_layer_pair ..).neg
  · exact integrable_layer_pair ..

lemma width_indicator (s : Set ι) :
    b.width x (s.indicator 1) =
      len x - pair x (indic (b.mask s)) - pair x (indic (b.mask sᶜ)) := by
  rw [← flag_indicator, ← flag_indicator, Set.indicator_compl, sub_eq_add_neg (1 : ι → ℝ),
    add_comm (1 : ι → ℝ), show (1 : ι → ℝ) = fun _ => 1 from rfl, flag_add_const,
    pair_shift_right, width]
  ring

lemma width_indic_indicator (A : L) (s : Set ι) :
    b.width (indic A) (s.indicator 1) =
      len A - len (A ⊓ b.mask s) - len (A ⊓ b.mask sᶜ) := by
  simp only [width_indicator, indic, pair_ind, len_ind]

end

section

variable {ι : Type*} [Fintype ι] (b : Blocks L ι)

@[simp] lemma coarsen_id : b.coarsen id = b := by
  ext i
  exact b.mask_singleton i

lemma coarsen_coarsen {κ τ : Type*} [Fintype κ] [Fintype τ] (f : ι → κ) (g : κ → τ) :
    (b.coarsen f).coarsen g = b.coarsen (g ∘ f) := by
  ext i
  exact b.mask_coarsen f _

lemma mask_inf_compl (s : Set ι) : b.mask s ⊓ b.mask sᶜ = ⊥ := by
  simp [← mask_inter]

lemma mask_sup_compl (s : Set ι) : b.mask s ⊔ b.mask sᶜ = ⊤ := by
  simp [← mask_union]

lemma Split.sup_mask_inf {b : Blocks L ι} {A : L} (h : b.Split A) (s : Set ι) :
    (b.mask s ⊓ A) ⊔ (b.mask sᶜ ⊓ A) = A := by
  refine le_antisymm (sup_le inf_le_right inf_le_right)
    (h.ge.trans (b.glue_le fun i => ?_))
  by_cases hi : i ∈ s
  · exact le_sup_of_le_left (inf_le_inf_right _ (b.block_le_mask hi))
  · exact le_sup_of_le_right (inf_le_inf_right _ (b.block_le_mask (show i ∈ sᶜ from hi)))

namespace Signs

variable {b} (σ : b.Signs)

@[simp] lemma act_empty : σ.act ∅ = 1 := by
  apply mul_left_cancel (a := σ.act ∅)
  rw [← act_xor]; simp

lemma act_mul_self (s) : σ.act s * σ.act s = 1 := by rw [← act_xor]; simp

lemma act_comm (s t) : σ.act s * σ.act t = σ.act t * σ.act s := by
  rw [← act_xor, ← act_xor, symmDiff_comm]

lemma fixed_iff (s) (A : L) :
    σ.act s A = A ↔ (b.mask s ⊓ A) ⊔ (b.mask sᶜ ⊓ A) = A := by
  rw [← meet_act, inf_eq_left]
  exact ⟨fun h => h.ge, fun h => (eq_of_len h ((σ.act s).len_eq _).le).symm⟩

@[simp] lemma act_univ : σ.act Set.univ = 1 := by
  ext A
  rw [RIso.one_apply, fixed_iff]
  simp

@[simp] lemma act_compl (s) : σ.act sᶜ = σ.act s := by
  have h : Set.univ ∆ s = sᶜ := by ext; simp [Set.mem_symmDiff]
  simpa [h] using σ.act_xor Set.univ s

lemma fixed_of_split (s) {A : L} (h : b.Split A) : σ.act s A = A :=
  (σ.fixed_iff s A).mpr (h.sup_mask_inf s)

@[simp] lemma act_mask (s t) : σ.act s (b.mask t) = b.mask t :=
  σ.fixed_of_split _ (b.split_mask _)

lemma pushF_act_self (s) (x : F L) :
    pushF (σ.act s) (pushF (σ.act s) x) = x := by
  rw [← RIso.pushF_mul, act_mul_self, RIso.pushF_one]

lemma pushF_act_comm (s t) (x : F L) :
    pushF (σ.act s) (pushF (σ.act t) x) = pushF (σ.act t) (pushF (σ.act s) x) := by
  rw [← RIso.pushF_mul, act_comm, RIso.pushF_mul]

lemma pushF_act_of_fits (s) {x : F L} (h : b.Fits x) : pushF (σ.act s) x = x :=
  cut_ext fun t => ((σ.act s).toPush.cut_pushF ..).trans (σ.fixed_of_split s (h t))

variable {κ : Type*} [Fintype κ]

/-- Sign action for grouped blocks. -/
@[expose] def coarsen (f : ι → κ) : (b.coarsen f).Signs where
  act t := σ.act (f ⁻¹' t)
  act_xor s t := by rw [Set.preimage_symmDiff, act_xor]
  meet_act s A := by rw [meet_act, mask_coarsen, mask_coarsen, Set.preimage_compl]

lemma act_coarsen (f : ι → κ) (s : Set κ) : (σ.coarsen f).act s = σ.act (f ⁻¹' s) := rfl

lemma pushF_act_of_fits_coarsen (f : ι → κ) (s : Set κ) {x}
    (h : (b.coarsen f).Fits x) : pushF (σ.act (f ⁻¹' s)) x = x :=
  (σ.coarsen f).pushF_act_of_fits s h

variable {α : Type*}

lemma split_coarsen_of_fixed (s : α → Set ι) (f : ι → κ)
    (hsep : ∀ i j, (∀ a, i ∈ s a ↔ j ∈ s a) → f i = f j)
    {A} (hA : ∀ a, σ.act (s a) A = A) : (b.coarsen f).Split A := by
  suffices ∀ t, (b.coarsen f).Split (b.mask t ⊓ A) by simpa using this Set.univ
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases t.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    by_cases h : ∃ a, ¬ t ⊆ s a ∧ ¬ t ⊆ (s a)ᶜ
    · obtain ⟨a, h, h'⟩ := h
      have hl := ih (s a ∩ t) ⟨Set.inter_subset_right,
        fun he => h (he.trans Set.inter_subset_left)⟩
      have hr := ih ((s a)ᶜ ∩ t) ⟨Set.inter_subset_right,
        fun he => h' (he.trans Set.inter_subset_left)⟩
      rw [mask_inter, inf_assoc] at hl hr
      have he : σ.act (s a) (b.mask t ⊓ A) = b.mask t ⊓ A := by
        rw [map_inf, act_mask, hA]
      rw [← (σ.fixed_iff ..).mp he]
      exact hl.sup hr
    refine (b.coarsen f).split_of_le (i := f i) (inf_le_left.trans (b.mono_mask ?_))
    intro j hj
    apply hsep j i
    intro a
    by_cases ha : t ⊆ s a
    · exact iff_of_true (ha hj) (ha hi)
    have hc : t ⊆ (s a)ᶜ := by by_contra hn; exact h ⟨a, ha, hn⟩
    exact iff_of_false (hc hj) (hc hi)

lemma fits_coarsen_of_fixed (s : α → Set ι) (f : ι → κ)
    (hsep : ∀ i j, (∀ a, i ∈ s a ↔ j ∈ s a) → f i = f j)
    {x} (h : ∀ a, pushF (σ.act (s a)) x = x) : (b.coarsen f).Fits x := by
  intro t
  refine σ.split_coarsen_of_fixed s f hsep fun a => ?_
  rw [← (σ.act (s a)).toPush.cut_pushF, h]

lemma split_iff (A : L) : b.Split A ↔ ∀ s, σ.act s A = A := by
  refine ⟨fun h s => σ.fixed_of_split s h, fun h => ?_⟩
  rw [← b.coarsen_id]
  exact σ.split_coarsen_of_fixed id id
    (fun i j he => (he {j}).mpr (Set.mem_singleton j)) h

lemma fits_iff (x : F L) : b.Fits x ↔ ∀ s, pushF (σ.act s) x = x := by
  refine ⟨fun h s => σ.pushF_act_of_fits s h, fun h => ?_⟩
  rw [← b.coarsen_id]
  exact σ.fits_coarsen_of_fixed id id
    (fun i j he => (he {j}).mpr (Set.mem_singleton j)) h

variable [Fintype α]

private lemma average (x : F L) (s : α → Set ι)
    (hsym : ∀ a, ∃ e : Equiv.Perm α, ∀ i, s (e i) = s a ∆ s i)
    (t : Finset α) :
    ∃ y : F L, (Simple x → Simple y) ∧
      (∀ a ∈ t, pushF (σ.act (s a)) y = y) ∧
      𝔼 i, dist x (pushF (σ.act (s i)) y) ^ 2 ≤ 𝔼 i, dist x (pushF (σ.act (s i)) x) ^ 2 := by
  classical
  have half (i) (u v : F L) : pushF (σ.act (s i)) (halfChord u v) =
      halfChord (pushF (σ.act (s i)) u) (pushF (σ.act (s i)) v) :=
    (σ.act (s i)).embed.pushF_chord ..
  induction t using Finset.induction_on with
  | empty => exact ⟨x, id, by simp, le_rfl⟩
  | @insert a t _ ih =>
    obtain ⟨y, hy, hfix, hcost⟩ := ih
    refine ⟨halfChord y (pushF (σ.act (s a)) y), fun hx =>
      (hy hx).chord ((hy hx).pushF (σ.act (s a)).toPush) _, fun i hi => ?_, le_trans ?_ hcost⟩
    · rw [half]
      rcases Finset.mem_insert.mp hi with rfl|hi
      · rw [pushF_act_self, halfChord_comm]
      · rw [pushF_act_comm, hfix _ hi]
    obtain ⟨e, he⟩ := hsym a
    let d (i) := dist x (pushF (σ.act (s i)) y) ^ 2
    apply le_trans (b := 𝔼 i, (d i + d (e i)) / 2)
    · refine Finset.expect_le_expect fun i _ => ?_
      dsimp only [d]
      rw [half, pushF_act_comm, he, act_xor, RIso.pushF_mul]
      exact (half_cn ..).trans (sub_le_self _ (by positivity))
    change _ ≤ 𝔼 i, d i
    rw [← Finset.expect_div, Finset.expect_add_distrib,
      Fintype.expect_equiv e (fun i => d (e i)) d (fun _ => rfl)]
    exact le_of_eq (by ring)

variable [Nonempty α]

lemma exists_fits' (x : F L) (s : α → Set ι)
    (hsym : ∀ a, ∃ e : Equiv.Perm α, ∀ i, s (e i) = s a ∆ s i)
    (f : ι → κ) (hsep : ∀ i j, (∀ a, i ∈ s a ↔ j ∈ s a) → f i = f j) :
    ∃ y, (Simple x → Simple y) ∧ (b.coarsen f).Fits y ∧
      dist x y ^ 2 ≤ 𝔼 a, dist x (pushF (σ.act (s a)) x) ^ 2 := by
  obtain ⟨y, hy, h, hc⟩ := σ.average x s hsym Finset.univ
  simp only [Finset.mem_univ, forall_true_left] at h
  exact ⟨y, hy, σ.fits_coarsen_of_fixed s f hsep h, by simpa [h] using hc⟩

lemma exists_fits (x : F L) (s : α → Set ι)
    (hsym : ∀ a, ∃ e : Equiv.Perm α, ∀ i, s (e i) = s a ∆ s i)
    (f : ι → κ) (hsep : ∀ i j, (∀ a, i ∈ s a ↔ j ∈ s a) → f i = f j) :
    ∃ y, (b.coarsen f).Fits y ∧ dist x y ^ 2 ≤ 𝔼 a, dist x (pushF (σ.act (s a)) x) ^ 2 := by
  obtain ⟨y, -, h⟩ := σ.exists_fits' x s hsym f hsep
  exact ⟨y, h⟩

lemma dist_sq_grF_le {κ : Type} [Fintype κ] [LinearOrder κ]
    (x : F L) (s : α → Set ι)
    (hsym : ∀ a, ∃ e : Equiv.Perm α, ∀ i, s (e i) = s a ∆ s i)
    (f : ι → κ) (hsep : ∀ i j, (∀ a, i ∈ s a ↔ j ∈ s a) → f i = f j) :
    dist x ((b.coarsen f).grF x) ^ 2 ≤ 4 * 𝔼 a, dist x (pushF (σ.act (s a)) x) ^ 2 := by
  obtain ⟨y, hy, hc⟩ := σ.exists_fits x s hsym f hsep
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle x y ((b.coarsen f).grF x)) 2
  have g := (b.coarsen f).dist_sq_grF y x
  rw [hy.grF, dist_comm y x] at g
  linarith only [hc, g, h, sq_nonneg (dist x y - dist y ((b.coarsen f).grF x))]

end Signs

end

namespace Signs

variable {ι : Type} [Fintype ι] {b : Blocks L ι} (σ : b.Signs)

lemma gap_act (s) (A : L) : gap A (σ.act s A) = b.width (indic A) (s.indicator 1) := by
  rw [gap_eq, meet_act, width_indic_indicator, inf_comm A, inf_comm A]
  have h := len_val (b.mask s ⊓ A) (b.mask sᶜ ⊓ A)
  rw [inf_inf_inf_comm, mask_inf_compl, bot_inf_eq, len_bot_eq] at h
  linarith only [h]

lemma gap_pushF_act (s) (x : F L) :
    gap x (pushF (σ.act s) x) = b.width x (s.indicator 1) := by
  rw [← integral_gap_cut, ← integral_width_ind]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [(σ.act s).toPush.cut_pushF]
  exact σ.gap_act ..

lemma d1_pushF_act (s) (x : F L) :
    d1 x (pushF (σ.act s) x) = 2 * b.width x (s.indicator 1) := by
  have h := gap_sub_rev x (pushF (σ.act s) x)
  rw [(σ.act s).len_pushF] at h
  rw [d1_eq, ← σ.gap_pushF_act]
  linarith only [h]

include σ in
lemma fits_iff_width (x : F L) : b.Fits x ↔ ∀ c, b.width x c = 0 := by
  refine ⟨fun h => h.width_eq_zero, fun h => (σ.fits_iff x).mpr fun s => ?_⟩
  symm
  rw [← d1_eq_zero, d1_pushF_act, h, mul_zero]

end Signs

end OAI.NumberTheory.ShaFiniteness.Blocks
