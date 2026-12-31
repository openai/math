module

public import OAI.Analysis.AsymptoticField.Taylor
public import OAI.Analysis.AsymptoticField.Chain
public import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.Ultrametric


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Set Metric Filter
open scoped Topology

variable [Scale]
variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

local notation "box(" r ")" => Set.ofPred (fun v => ‖v‖ ≤ (r))

/-! ## Pricing derivatives

A directional derivative costs the reciprocal width in that direction.
For ball tests that's the norm over the radius.
-/

section
variable {P S : Set X} {f : X → Y} {x y : X} {r A : ℝ}

namespace PositiveOrderJetBound

theorem dirDerivWithin_of_smul_mem (hf : PositiveOrderJetBound P f x box(A)) {v : X} {c : 𝓡}
    (hc : c ≠ 0) (hv : c • v ∈ P) : JetBound P (dirDerivWithin univ v f) x (A / ‖c‖) := by
  refine ⟨hf.reg.cd v, fun vs hvs => ?_⟩
  rw [le_div_iff₀' (norm_pos_iff.mpr hc), ← norm_smul, ← cds_singleton, ← cds_append,
    ← hf.reg.cdr.cds_smul_dir]
  exact hf.maps _ (List.forall_mem_append.mpr ⟨hvs, by simpa⟩) (by simp)

theorem cjet_dirDerivWithin (hf : PositiveOrderJetBound P f x box(A))
    {v : X} (hv : v ∈ P) : JetBound P (dirDerivWithin univ v f) x A := by
  simpa using hf.dirDerivWithin_of_smul_mem (v := v) one_ne_zero (by simpa)

theorem dirDerivWithin_of_width (h : PositiveOrderJetBound P f x box(A)) (v : X) (hr : 0 < r)
    (hp : ∀ c : 𝓡, ‖c‖ = r → c • v ∈ P) : JetBound P (dirDerivWithin univ v f) x (A / r) := by
  obtain ⟨c, rfl⟩ := exists_norm_col_eq hr
  exact h.dirDerivWithin_of_smul_mem (norm_pos_iff.mp hr) (hp c rfl)

theorem dirDerivWithin_of_ball_subset (hf : PositiveOrderJetBound P f x box(A)) (hr : 0 < r)
    (hp : closedBall 0 r ⊆ P) (v : X) :
    JetBound P (dirDerivWithin univ v f) x (‖v‖ * (A / r)) := by
  by_cases hv : v = 0
  · rw [hv, norm_zero, zero_mul, show dirDerivWithin univ 0 f =
      fun _ => 0 from funext fun _ => dirDerivWithin_zero_dir ..]
    exact .zero le_rfl
  have hn := norm_pos_iff.mpr hv
  rw [← mul_div_assoc, mul_comm _ A, ← div_div_eq_mul_div]
  refine hf.dirDerivWithin_of_width v (div_pos hr hn) fun c hc => hp ?_
  rw [mem_closedBall_zero_iff, norm_smul, hc, div_mul_cancel₀ _ hn.ne']

theorem dirDerivWithin_ball (hf : PositiveOrderJetBound box(r) f x box(A)) (hr : 0 < r) (v : X) :
    JetBound box(r) (dirDerivWithin univ v f) x (‖v‖ * (A / r)) :=
  hf.dirDerivWithin_of_ball_subset hr um_box_eq.ge v

end PositiveOrderJetBound

theorem JetBound.dirDerivWithin_of_smul_mem (hf : JetBound P f x A) {v : X} {c : 𝓡}
    (hc : c ≠ 0) (hv : c • v ∈ P) :
    JetBound P (AsymptoticField.dirDerivWithin univ v f) x (A / ‖c‖) :=
  hf.map.dirDerivWithin_of_smul_mem hc hv

theorem JetBound.cds_of_smul_mem (hf : JetBound P f x A) {c : 𝓡} (hc : c ≠ 0)
    (vs : List X) (hv : ∀ v ∈ vs, c • v ∈ P) :
    JetBound P (AsymptoticField.cds univ vs f) x (A / ‖c‖ ^ vs.length) := by
  induction vs with
  | nil =>
    rw [List.length_nil, pow_zero, div_one]
    exact hf
  | cons v vs ih =>
    rw [List.forall_mem_cons] at hv
    rw [List.length_cons, pow_succ, ← div_div]
    exact (ih hv.2).dirDerivWithin_of_smul_mem hc hv.1

/-- Width format for paying for a derivative with an anisotropic jet. -/
theorem JetBound.dirDerivWithin_of_width (h : JetBound P f x A) (v : X) (hr : 0 < r)
    (hp : ∀ c : 𝓡, ‖c‖ = r → c • v ∈ P) :
    JetBound P (AsymptoticField.dirDerivWithin univ v f) x (A / r) :=
  h.map.dirDerivWithin_of_width v hr hp

theorem JetBound.dirDerivWithin_of_cost (h : JetBound P f x A) (v : X) (hr : 0 < r)
    (hp : ∀ c : 𝓡, ‖c‖ = r⁻¹ → c • v ∈ P) :
    JetBound P (AsymptoticField.dirDerivWithin univ v f) x (A * r) := by
  simpa only [div_inv_eq_mul] using h.dirDerivWithin_of_width v (inv_pos.mpr hr) hp

theorem JetBound.dirDerivWithin_of_ball_subset (hf : JetBound P f x A) (hr : 0 < r)
    (hp : closedBall 0 r ⊆ P) (v : X) :
    JetBound P (AsymptoticField.dirDerivWithin univ v f) x (‖v‖ * (A / r)) :=
  hf.map.dirDerivWithin_of_ball_subset hr hp v

theorem JetBound.dirDerivWithin_ball (hf : JetBound (closedBall 0 r) f x A) (hr : 0 < r) (v : X) :
    JetBound (closedBall 0 r) (AsymptoticField.dirDerivWithin univ v f) x (‖v‖ * (A / r)) :=
  hf.dirDerivWithin_of_ball_subset hr (Subset.refl _) v

theorem JetBound.dirDerivWithin_left_one {P : Set (𝓡 × X)} {f : 𝓡 × X → Y} {x : 𝓡 × X} {A r : ℝ}
    (h : JetBound P f x A) (hr : 0 < r) (hp : ∀ t, ‖t‖ ≤ r → (t, 0) ∈ P) :
    JetBound P (AsymptoticField.dirDerivWithin Set.univ (1, 0) f) x (A / r) := by
  refine h.dirDerivWithin_of_width _ hr fun t ht => ?_
  simpa using hp t ht.le

end

/-- The step of size `r` is allowed with some room. -/
def SlackAt (P : Set X) (v : X) (r : ℝ) : Prop :=
  ∀ᶠ s in 𝓝 r, ∀ a : 𝓡, ‖a‖ = s → a • v ∈ P

namespace SlackAt

theorem prod {P : Set X} {Q : Set Y} {v : X × Y} {r : ℝ}
    (hx : SlackAt P v.1 r) (hy : SlackAt Q v.2 r) : SlackAt (P ×ˢ Q) v r := by
  filter_upwards [hx, hy] with s hx hy a ha
  exact ⟨hx a ha, hy a ha⟩

theorem ball {v : X} {r A : ℝ} (h : r * ‖v‖ < A) :
    SlackAt {x | ‖x‖ ≤ A} v r := by
  have he : ∀ᶠ s in 𝓝 r, s * ‖v‖ < A :=
    (continuousAt_id.mul continuousAt_const).eventually (gt_mem_nhds h)
  filter_upwards [he] with s hs a ha
  show ‖a • v‖ ≤ A
  rw [norm_smul, ha]
  exact hs.le

theorem ball_one {v : X} {r A : ℝ} (hr : r ≤ 1) (h : ‖v‖ < A) :
    SlackAt {x | ‖x‖ ≤ A} v r :=
  ball ((mul_le_of_le_one_left (norm_nonneg _) hr).trans_lt h)

end SlackAt

theorem JetBound.dirDerivWithin_lt {f : X → Y} {P : Set X} {x v : X} {A B : ℝ}
    (hf : JetBound P f x A) (hb : 0 < B) (h : SlackAt P v (A / B)) :
    ‖AsymptoticField.dirDerivWithin univ v f x‖ < B := by
  obtain ⟨s, hs, he⟩ := ((frequently_gt_nhds _).and_eventually h).exists
  have hp : 0 < s := (div_nonneg hf.nonneg hb.le).trans_lt hs
  exact (hf.dirDerivWithin_of_width v hp he).norm.trans_lt
    ((div_lt_iff₀' hp).mpr ((div_lt_iff₀ hb).mp hs))

/-! ## Consequences of MVT -/

section
variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]
variable {P S : Set X} {f : X → Y} {x y : X} {r A : ℝ}

theorem RegularOn.lip_of_cjet (hf : RegularOn f S) (hs : IsOpen S)
    (hseg : ∀ t ∈ Icc (0 : 𝓡) 1, x + t • (y - x) ∈ S)
    (hr : 0 < r) (hj : ∀ z ∈ S, JetBound (closedBall 0 r) f z A) :
    ‖f y - f x‖ ≤ ‖y - x‖ * (A / r) :=
  hf.step_to hs hseg fun t ht => ((hj _ (hseg t ht)).dirDerivWithin_ball hr _).norm

theorem RegularOn.lip_on_unit_ball [IsUltrametricDist X]
    (hf : RegularOn f {z | ‖z‖ ≤ 1}) (hj : ∀ z, ‖z‖ ≤ 1 → JetBound {v | ‖v‖ ≤ 1} f z 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖f y - f x‖ ≤ ‖y - x‖ := by
  rw [um_box_eq] at hj
  simpa using hf.lip_of_cjet (um_box_isOpen zero_lt_one) (fun _ ht => seg_box hx hy ht)
    zero_lt_one hj

variable {B : ℝ}

/-- Estimate the difference from a constant translate by the cost of
the translating direction. -/
theorem RegularOn.translate_jetNorm (hf : RegularOn f S) (ho : IsOpen S)
    {v : X} (hseg : ∀ t ∈ Icc (0 : 𝓡) 1, x + t • v ∈ S)
    (hj : ∀ t ∈ Icc (0 : 𝓡) 1, JetBound P f (x + t • v) A)
    {r : 𝓡} (hr : r ≠ 0) (hrv : r • v ∈ P) :
    JetBound P (fun y => f (y + v) - f y) x (A / ‖r‖) := by
  simp only [add_comm _ v]
  have a : RegularAt f x := by simpa using (hj 0 ⟨le_rfl, zero_le_one⟩).reg
  have b : RegularAt f (v + x) := by rw [add_comm]; simpa using (hj 1 ⟨zero_le_one, le_rfl⟩).reg
  have c := b.comp (f := fun y => v + y) ((RegularAt.const v).add RegularAt.id)
  refine ⟨c.sub a, fun vs hvs => ?_⟩
  rw [c.cdr.cds_sub a.cdr, b.cdr.cds_after_const_add v, add_comm v]
  exact (hf.cds_univ ho vs).step ho hseg fun t ht =>
    (((hj t ht).cds vs hvs).dirDerivWithin_of_smul_mem hr hrv).norm

/-- Estimate the difference of two slices, using joint jets
on the segment between them. -/
theorem RegularOn.sub_slice_jetNorm (hP : 0 ∈ P)
    {S : Set (𝓡 × X)} {g : 𝓡 × X → Y}
    (hg : RegularOn g S) (ho : IsOpen S)
    (hseg : ∀ t ∈ Icc (0 : 𝓡) 1, (t, x) ∈ S)
    (hj : ∀ t ∈ Icc (0 : 𝓡) 1, JetBound ({v : 𝓡 | ‖v‖ ≤ B} ×ˢ P) g (t, x) A)
    {r : 𝓡} (hr : r ≠ 0) (hr' : ‖r‖ ≤ B) :
    JetBound P (fun y => g (1, y) - g (0, y)) x (A / ‖r‖) := by
  have aff (t : 𝓡) : (0, x) + t • ((1, 0) : 𝓡 × X) = (t, x) := by simp
  have h := hg.translate_jetNorm ho (x := (0, x)) (v := (1, 0))
    (P := {v | ‖v‖ ≤ B} ×ˢ P) (fun t ht => by rw [aff]; exact hseg t ht)
    (A := A) (fun t ht => by rw [aff]; exact hj t ht) hr (by simp [hr', hP])
  simpa using h.right (Q := P) (fun _ hv => ⟨norm_zero.trans_le ((norm_nonneg _).trans hr'), hv⟩)

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] {F : I → X → Y}

/-- Joint nearly-internality from isotropic derivative bounds (no bound
on the value). Here is a convenient formulation on entire spaces. -/
theorem NearlyInternalOn.dirDerivWithin_of_map_ball {S : Set I}
    (hf : NearlyInternalOn (fun p => F p.1 p.2) (S ×ˢ univ))
    (hr : ∀ i ∈ S, Regular (F i))
    (h : ∀ i ∈ S, ∀ x, PositiveOrderJetBound {v | ‖v‖ ≤ r} (F i) x {v | ‖v‖ ≤ A})
    (hp : 0 < r) (v : X) :
    NearlyInternalOn (fun p => dirDerivWithin univ v (F p.1) p.2) (S ×ˢ univ) :=
  hf.cds_of_pos hr isOpen_univ (um_box_mem_nhds hp) .univ (fun i hi x _ => (h i hi x).maps) [v]

end

/-- Stability of relative size along a chord, à la Gronwall. Use a point
of maximal chord-direction derivative to get the sharp MVT bound. -/
theorem chord_stable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]
    {f : X → Y} {S : Set X} (hf : RegularOn f S)
    (ho : IsOpen S) {x y : X} (hm : ∀ t ∈ Icc (0 : 𝓡) 1, x + t • (y - x) ∈ S)
    (h : ∀ t ∈ Icc (0 : 𝓡) 1, ∀ B : ℝ, 0 < B → ‖f x‖ ≤ B → ‖f (x + t • (y - x))‖ ≤ B →
      ‖dirDerivWithin univ (y - x) f (x + t • (y - x))‖ < B) :
    ‖f y‖ = ‖f x‖ ∧ (0 < ‖f x‖ → ‖f y - f x‖ < ‖f x‖) := by
  let p (t : 𝓡) := x + t • (y - x)
  let d (t) := dirDerivWithin univ (y - x) f (p t)
  have dn : NearlyInternalOn d (Icc 0 1) :=
    (hf.cds_univ ho [y - x]).ni.comp (f := p) (.add (.const _) (.smul .id (.const _))) hm
  obtain ⟨z, hz, hmax⟩ := kSet_Icc.exists_max_norm (nonempty_Icc.mpr zero_le_one) dn
  have step (t) (ht : t ∈ Icc 0 1) : ‖f (p t) - f x‖ ≤ ‖d z‖ := by
    have hs : uIcc 0 t ⊆ Icc 0 1 := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    have ht' : ‖t‖ ≤ 1 := (norm_mono ht.1 ht.2).trans_eq norm_one
    refine (hf.ni.dc_dirDerivWithin hf.diff (fun s h => hm s (hs h)) ?_).trans
      (mul_le_of_le_one_left (norm_nonneg _) ht')
    intro s h
    rw [← cds_singleton, cds_of_mem_nhds (ho.mem_nhds (hm s (hs h)))]
    exact hmax s (hs h)
  have endpt : ‖f y - f x‖ ≤ ‖d z‖ := by simpa [p] using step 1 ⟨zero_le_one, le_rfl⟩
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist (Y₀ := Y₀)
  rcases le_or_gt ‖d z‖ 0 with h0 | h0
  · simp [sub_eq_zero.mp (norm_le_zero_iff.mp (endpt.trans h0))]
  have hb : ‖d z‖ < ‖f x‖ := by
    by_contra! he
    exact lt_irrefl _ (h z hz _ h0 he (um_pass (step z hz) he))
  exact ⟨um_eq_of_near (endpt.trans_lt hb), fun _ => endpt.trans_lt hb⟩

/-! ## Shrinking balls -/

namespace PositiveOrderJetBound
variable {i : X → Y} {x : X}
variable {r B e : ℝ}

/-- Shrink the ball of input directions by a factor `e`, gaining `e^k` for
derivative strings of length at least `k`. -/
theorem shrink_pow (hi : PositiveOrderJetBound box(r) i x box(B)) (he : 0 < e) (he' : e ≤ 1)
    (vs : List X) (hv : ∀ v ∈ vs, ‖v‖ ≤ e * r) (hn : vs ≠ []) (k : ℕ) (hk : k ≤ vs.length) :
    ‖cds univ vs i x‖ ≤ e ^ k * B := by
  obtain ⟨c, hc⟩ := exists_norm_col_eq (inv_pos.mpr he)
  rw [← inv_mul_le_iff₀ (pow_pos he k), ← inv_pow, ← hc]
  have h : 1 ≤ ‖c‖ := hc.symm ▸ (one_le_inv₀ he).mpr he'
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h hk) (norm_nonneg _)).trans
  refine hi.scaled_bound c vs (fun v hv' => ?_) hn
  show ‖_‖ ≤ _
  rw [norm_smul, hc]
  exact (inv_mul_le_iff₀ he).mpr (hv v hv')

theorem shrink_ball (hi : PositiveOrderJetBound box(r) i x box(B)) (he : 0 < e) (he' : e ≤ 1) :
    PositiveOrderJetBound box(e * r) i x box(e * B) := by
  refine ⟨hi.reg, fun vs hv hn => ?_⟩
  change ‖_‖ ≤ _
  simpa using hi.shrink_pow he he' vs hv hn 1 (List.length_pos_iff.mpr hn)

variable {f : X → Y} {R a b : ℝ}

theorem narrow (h : PositiveOrderJetBound box(R) f x box(a))
    (hr : 0 < r) (hl : r ≤ R) (ha : r / R * a ≤ b) :
    PositiveOrderJetBound box(r) f x box(b) := by
  have hp := hr.trans_le hl
  have j := h.shrink_ball (div_pos hr hp) ((div_le_one hp).mpr hl)
  rw [div_mul_cancel₀ _ hp.ne'] at j
  exact j.mono fun _ h => le_trans h ha

theorem narrow_ball (h : PositiveOrderJetBound (closedBall 0 R) f x (closedBall 0 a))
    (hr : 0 < r) (hl : r ≤ R) (ha : r / R * a ≤ b) :
    PositiveOrderJetBound (closedBall 0 r) f x (closedBall 0 b) := by
  rw [← um_box_eq, ← um_box_eq] at h ⊢
  exact h.narrow hr hl ha

end PositiveOrderJetBound

section
variable {f : X → Y} {x : X} {b : ℝ}

theorem JetBound.shrink_pow {r e : ℝ} (hf : JetBound box(r) f x b) (he : 0 < e) (he' : e ≤ 1)
    (vs : List X) (hv : ∀ v ∈ vs, ‖v‖ ≤ e * r) (k : ℕ) (hk : k ≤ vs.length) :
    ‖AsymptoticField.cds univ vs f x‖ ≤ e ^ k * b := by
  by_cases h : vs = []
  · subst vs
    simpa [cds_nil, Nat.eq_zero_of_le_zero hk] using hf.norm
  exact hf.map.shrink_pow he he' vs hv h k hk

/-- It suffices to control the derivatives in the step set shrunk
by scalars whose sharp norm approaches one from below. -/
theorem JetBound.of_shrink {P : Set X}
    (h : ∀ᶠ r : ℝ in 𝓝[<] 1, ∃ c : 𝓡, ‖c‖ = r ∧ JetBound ((c • ·) '' P) f x b) :
    JetBound P f x b := by
  obtain ⟨_, _, _, hj⟩ := h.exists
  refine ⟨hj.reg, fun vs hv => ?_⟩
  let g (r : ℝ) := r ^ vs.length * ‖AsymptoticField.cds univ vs f x‖
  suffices g 1 ≤ b by simpa [g]
  have hg : Continuous g := (continuous_id.pow _).mul continuous_const
  apply le_of_tendsto (show Tendsto g (𝓝[<] 1) _ from hg.continuousWithinAt)
  filter_upwards [h]
  rintro _ ⟨c, rfl, hc⟩
  exact hc.scaled_bound c vs (fun v h => ⟨v, hv v h, rfl⟩)

/-- It suffices to shrink the step-ball radius by factors nearing one from below. -/
theorem JetBound.of_shrink_ball {R : ℝ}
    (h : ∀ᶠ r : ℝ in 𝓝[<] 1, JetBound {v | ‖v‖ ≤ r * R} f x b) :
    JetBound {v | ‖v‖ ≤ R} f x b := by
  apply of_shrink
  filter_upwards [h, Ioo_mem_nhdsLT zero_lt_one] with r hj hr
  obtain ⟨c, rfl⟩ := exists_norm_col_eq hr.1
  refine ⟨c, rfl, hj.mono_set ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (norm_smul ..).trans_le (mul_le_mul_of_nonneg_left hv hr.1.le)

end

section
variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]
variable {p : X} {f : X → Y} {r R A B : ℝ}

attribute [local instance] ModelVectorSpace.ultraDist

/-- Given a coarse jet in width R throughout a smaller ball, improve
the price in the smaller width using sharper low coefficients at center. -/
theorem RegularOn.tune_ball (hf : RegularOn f (closedBall p r)) (hr : 0 < r) (le : r ≤ R) (n : ℕ)
    (jet : ∀ x ∈ closedBall p r, JetBound (closedBall 0 R) f x A)
    (center : ∀ vs : List X, vs.length < n → (∀ v ∈ vs, v ∈ closedBall 0 R) →
      ‖AsymptoticField.cds univ vs f p‖ ≤ B)
    (pay : (r / R) ^ n * A ≤ B) :
    ∀ x ∈ closedBall p r, JetBound (closedBall 0 r) f x B := by
  have o := IsUltrametricDist.isOpen_closedBall p hr.ne'
  suffices g : ∀ vs : List X, (∀ v ∈ vs, ‖v‖ ≤ r) → ∀ x ∈ closedBall p r,
      ‖AsymptoticField.cds univ vs f x‖ ≤ B by
    rw [← um_box_eq]
    exact fun x hx => ⟨(jet x hx).reg, fun vs hv => g vs hv x hx⟩
  have hp := hr.trans_le le
  intro vs
  induction vs using (measure (fun vs : List X => n - vs.length)).wf.induction with
  | h vs ih =>
    intro hv x hx
    rcases le_or_gt n vs.length with hn | hn
    · have j := jet x hx
      rw [← um_box_eq] at j
      exact (j.shrink_pow (div_pos hr hp) ((div_le_one hp).mpr le) vs
        (by rwa [div_mul_cancel₀ _ hp.ne']) n hn).trans pay
    -- Propagate from the center, inducting backwards.
    apply um_pass _ (center vs hn (fun v h => mem_closedBall_zero_iff.mpr ((hv v h).trans le)))
    exact (hf.cds_univ o vs).step_to o (fun _ h => seg_closedBall hx h) fun _ h =>
      ih ((x - p) :: vs) (show n - (vs.length + 1) < n - vs.length by omega)
        (List.forall_mem_cons.mpr ⟨mem_closedBall_iff_norm.mp hx, hv⟩) _ (seg_closedBall hx h)

end

/-! ## Estimates from implicit equations

We don't discuss existence here. Assuming regularity we recover bounds
by differentiating and inductively estimating the top-order term via
the equation's linearization.
-/

namespace PositiveOrderJetBound
variable {Z W : Type} {Z₀ W₀ : ℕ → Type} [ModelVectorSpace Y Y₀]
variable [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]
variable [Model W W₀] [NormedAddCommGroup W] [NormedSpace 𝓡 W] [ModelVectorSpace W W₀]
variable {P : Set X} {Q : Set Y} {R : Set Z} {S : Set W} {x : X} {i : X → Y}

section
variable {F : Y → Z}

theorem of_comp_aux (hi : RegularAt i x) (hF : RegularAt F (i x))
    (h : PositiveOrderJetBound P (F ∘ i) x R)
    (h0 : 0 ∈ R) (hs : ∀ a ∈ R, ∀ b ∈ R, a - b ∈ R)
    (hb : ∀ ws, (∀ w ∈ ws, w ∈ Q) → 2 ≤ ws.length → cds univ ws F (i x) ∈ R)
    (hd : ∀ vs, (∀ v ∈ vs, v ∈ P) → vs ≠ [] →
      dirDerivWithin univ (cds univ vs i x) F (i x) ∈ R → cds univ vs i x ∈ Q) :
    PositiveOrderJetBound P i x Q := by
  refine ⟨hi, ?_⟩
  intro vs
  induction vs using WellFounded.induction (measure (List.length (α := X))).wf with
  | h vs ih =>
    intro hv hn
    apply hd vs hv hn
    have ha : ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R :=
      fun a ha b hb => by simpa using hs a ha _ (hs 0 h0 b hb)
    have ht := cds_comp_sub_mem hi hF h0 ha vs hv hn
      (fun us hu hne hl => ih us hl hu hne) (fun _ hw hl _ => hb _ hw hl)
    simpa only [Function.comp_def, sub_sub_cancel] using hs _ (h.maps vs hv hn) _ ht

/-- Higher derivative estimate on `i` from one on `F ∘ i`: invert the linearization
in the leading term (`hd`), higher terms only need `hb` and the inductive estimate. -/
theorem of_comp (hi : RegularAt i x) (hF : RegularAt F (i x))
    (h : PositiveOrderJetBound P (F ∘ i) x R)
    (h0 : 0 ∈ R) (hs : ∀ a ∈ R, ∀ b ∈ R, a - b ∈ R)
    (hb : ∀ ws, (∀ w ∈ ws, w ∈ Q) → 2 ≤ ws.length → cds univ ws F (i x) ∈ R)
    (hd : ∀ w, dirDerivWithin univ w F (i x) ∈ R → w ∈ Q) :
    PositiveOrderJetBound P i x Q :=
  of_comp_aux hi hF h h0 hs hb fun _ _ _ => hd _

end

private theorem implicit_core {F : W × Y → Z} {j : X → W}
    (hi : RegularAt i x) (hj : PositiveOrderJetBound P j x S) (hF : RegularAt F (j x, i x))
    (h : PositiveOrderJetBound P (fun z => F (j z, i z)) x R)
    (h0 : 0 ∈ R) (hs : ∀ a ∈ R, ∀ b ∈ R, a - b ∈ R)
    (hb : ∀ ws, (∀ w ∈ ws, w ∈ S ×ˢ Q) → 2 ≤ ws.length →
      cds univ ws F (j x, i x) ∈ R)
    (hh : ∀ u ∈ S, dirDerivWithin univ (u, 0) F (j x, i x) ∈ R)
    (hd : ∀ v, dirDerivWithin univ (0, v) F (j x, i x) ∈ R → v ∈ Q) :
    PositiveOrderJetBound P i x Q := by
  have ht : PositiveOrderJetBound P (fun z => (j z, i z)) x (S ×ˢ Q) := by
    refine of_comp_aux (hj.reg.prod hi) hF h h0 hs hb fun vs hv hn => ?_
    rw [hj.reg.cdr.cds_prod hi.cdr]
    have hu := hj.maps vs hv hn
    refine fun he => ⟨hu, hd _ ?_⟩
    let u := cds univ vs j x
    let v := cds univ vs i x
    rw [show (0, v) = (u, v) - (u, 0) by ext <;> simp, dirDerivWithin, map_sub]
    exact hs _ he _ (hh u hu)
  exact ht.snd

/-- Given forward control of `F` on a product of testing sets, recover jets
of the vertical variable `i`, testing reflection on verticals only. -/
theorem implicit_vertical {F : W × Y → Z} {j : X → W}
    (hi : RegularAt i x) (hj : PositiveOrderJetBound P j x S)
    (hF : PositiveOrderJetBound (S ×ˢ Q) F (j x, i x) R)
    (h : PositiveOrderJetBound P (fun z => F (j z, i z)) x R)
    (h0 : 0 ∈ R) (hs : ∀ a ∈ R, ∀ b ∈ R, a - b ∈ R) (hQ : 0 ∈ Q)
    (hd : ∀ v, dirDerivWithin univ (0, v) F (j x, i x) ∈ R → v ∈ Q) :
    PositiveOrderJetBound P i x Q :=
  implicit_core hi hj hF.reg h h0 hs
    (fun ws hw hl => hF.maps ws hw (by rintro rfl; cases hl))
    (fun u hu => hF.maps [(u, 0)] (by simpa using And.intro hu hQ) (by simp)) hd

/-! ### Ball version -/

variable {p r B e K : ℝ}

/-- With `F(j,i)` (evaluated on the graph) and `F` having jet size B on directional balls
of radii p and r respectively (ignoring zeroth order), and the known
`j` mapping jets on p into r, recover a jet bound for `i` lossily.
Take `0 < e ≤ 1` with `e*K*B ≤ r` where `K` bounds the inverse linearized
map in the unknown; then `i` takes jets on `e²*p` to `e*r`. The fee uses
second-order gain from shrinking the directions in `hb`. -/
theorem implicit_ball {F : W × Y → Z} {j : X → W} (hi : RegularAt i x)
    (hj : PositiveOrderJetBound box(p) j x box(r))
    (hF : PositiveOrderJetBound box(r) F (j x, i x) box(B))
    (h : PositiveOrderJetBound box(p) (fun z => F (j z, i z)) x box(B))
    (hd : ∀ v, ‖v‖ ≤ K * ‖dirDerivWithin univ (0, v) F (j x, i x)‖)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (he : 0 < e) (he' : e ≤ 1) (hr : e * K * B ≤ r) :
    PositiveOrderJetBound box(e ^ 2 * p) i x box(e * r) := by
  have he2 := pow_pos he 2
  have he2' : e ^ 2 ≤ 1 := pow_le_one₀ he.le he'
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have : IsUltrametricDist Z := ModelVectorSpace.ultraDist
  refine implicit_core hi (hj.shrink_ball he2 he2') hF.reg (h.shrink_ball he2 he2')
    (norm_zero.trans_le (mul_nonneg he2.le hB)) (fun _ ha _ hb => um_sub ha hb) ?_ ?_ ?_
  · intro ws hw h2
    refine hF.shrink_pow he he' ws ?_ (by rintro rfl; cases h2) 2 h2
    intro w hmem
    obtain ⟨hu, hv⟩ := hw w hmem
    rw [Prod.norm_def]
    have hle : e ^ 2 ≤ e := by rw [sq]; exact mul_le_of_le_one_right he.le he'
    exact max_le (le_trans hu (mul_le_mul_of_nonneg_right hle hr0)) hv
  · intro u hu
    have hu' : (u, (0 : Y)) ∈ box(e ^ 2 * r) :=
      max_le hu (norm_zero.trans_le (mul_nonneg he2.le hr0))
    exact ((hF.shrink_ball he2 he2').cjet_dirDerivWithin hu').norm
  · intro v hvd
    have hk : K * (e ^ 2 * B) ≤ e * r := by
      rw [show K * (e ^ 2 * B) = e * (e * K * B) by ring]
      exact mul_le_mul_of_nonneg_left hr he.le
    exact (hd v).trans ((mul_le_mul_of_nonneg_left hvd hK).trans hk)

theorem of_comp_ball {F : Y → Z} (hi : RegularAt i x)
    (hF : PositiveOrderJetBound box(r) F (i x) box(B))
      (h : PositiveOrderJetBound box(p) (F ∘ i) x box(B))
    (hd : ∀ w, ‖w‖ ≤ K * ‖dirDerivWithin univ w F (i x)‖)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (he : 0 < e) (he' : e ≤ 1) (hr : e * K * B ≤ r) :
    PositiveOrderJetBound box(e ^ 2 * p) i x box(e * r) := by
  have hr₀ : 0 ≤ r := le_trans (by positivity) hr
  have h0 : ‖(0 : Y)‖ ≤ r := by simpa
  let g := fun y : Y × Y => F y.2
  have hg : PositiveOrderJetBound box(r) g (0, i x) box(B) :=
    hF.comp_snd fun y hy => (norm_snd_le y).trans hy
  refine implicit_ball hi (const 0 h0) hg h (fun v => ?_) hB hK he he' hr
  rw [← hg.reg.dirDerivWithin_right]
  exact hd v

end PositiveOrderJetBound

end AsymptoticField

end

end OAI.Analysis
