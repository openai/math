module

public import OAI.NumberTheory.Langlands.EN.EmitterPull

/-!
# Direct images

The right adjoint to predicate pullback, on a temperature interval.
In subobject language the variance is reversed:
* `pull` (or `inverse` for exact additive) corresponds to pushing the
  subobject along the dual map;
* `direct` (or `forward` for exact additive) corresponds to pulling
  the subobject along the dual map.

These correspondences are proved for any lens in `WireOps`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Em

open ALab Lab

variable {K : LabelKit} {G : Geo K} {N : Nulls K}
variable [EmErrorTheorem] [Control G] [Split G] {A B C : ALab K}

section Approx

variable (hr : RatesOK G N)

/-- Direct image at ceiling `b`. -/
def direct (f : Approx N A B) (b : ℝ) (x : Em G A) : Em G B :=
  ((x.pair (c G B b)).act hr (approxShear f)).quot (.right A B)

variable (f : Approx N A B) (b : ℝ)

/-- Characterization by emission. In particular `direct` is the right
adjoint to `pull` on the corresponding intervals. -/
theorem le_direct {x : Em G A} {y : Em G B} :
    y ≤ x.direct hr f b ↔ y ≤ c G B b ∧ Emit B f.toMap x.state y.state := by
  let r : Approx N (A.prod B) B :=
    .comp (.exact _ (.snd A B)) (approxShear f).fwd
  let u := c G B b
  let s := f.toMap.comp (.fst A.lab B.lab)
  rw [direct, le_quot, state_act, emit_push_iff]
  change Emit B r.toMap (x.pair u).state y.state ↔ _
  have hf : Emit B s (x.pair u).state y.state ↔ Emit B f.toMap x.state y.state :=
    emit_fst_iff ..
  have hs : Emit B (.snd ..) (x.pair u).state y.state ↔ y ≤ u :=
    emit_snd_iff B (.id _) ..
  constructor
  · intro h
    have h₁ := (x.pair_inl u).trans_approx hr h
    rw [show r.toMap.comp (Hom.inl A B).toMap = f.toMap from
      Map.ext fun z => zero_add (f z)] at h₁
    refine ⟨hs.mp ?_, h₁⟩
    have e : valueAdd B r.toMap (valueNeg B s) = .snd .. :=
      Map.ext fun z => add_neg_cancel_right z.2 (f z.1)
    rw [← e]
    exact h.add (hf.mpr h₁).neg
  · exact fun ⟨h, k⟩ => (hs.mpr h).add (hf.mpr k)

theorem direct_le (x : Em G A) : x.direct hr f b ≤ c G B b :=
  ((le_direct ..).mp le_rfl).1

theorem emit_direct (x : Em G A) : Emit B f.toMap x.state (x.direct hr f b).state :=
  ((le_direct ..).mp le_rfl).2

theorem pull_le_iff_le_direct {a b : ℝ} {x : Em G A} {y : Em G B}
    (hx : c G A a ≤ x) (hy : y ≤ c G B b) :
    y.pull hr f a ≤ x ↔ y ≤ x.direct hr f b := by
  rw [pull_le, le_direct, and_iff_right hx, and_iff_right hy]

theorem direct_mono : Monotone (direct hr f b) :=
  fun x _ h => (le_direct ..).mpr
    ⟨direct_le .., (le_def.mp h).trans_approx hr (x.emit_direct hr f b)⟩

theorem c_le_direct {a b : ℝ} (h : a ≤ b) {x : Em G A} (hx : c G A a ≤ x) :
    c G B a ≤ x.direct hr f b :=
  (le_direct ..).mpr ⟨c_le_c G B h, Low.all (B := A) hx B f.toMap⟩

theorem direct_c : (c G A b).direct hr f b = c G B b :=
  le_antisymm (direct_le ..) (c_le_direct _ _ le_rfl le_rfl)

theorem direct_id (x : Em G A) : x.direct hr (.id ..) b = c G A b ⊓ x := by
  apply eq_of_forall_le_iff
  intro y
  rw [le_inf_iff, le_direct]
  rfl

theorem direct_inf (x y : Em G A) :
    (x ⊓ y).direct hr f b = x.direct hr f b ⊓ y.direct hr f b := by
  refine le_antisymm (le_inf (direct_mono _ _ _ inf_le_left)
    (direct_mono _ _ _ inf_le_right)) ?_
  obtain ⟨a, -, -, h, -⟩ := (x ⊓ y).bounded
  have k : x.direct hr f b ⊓ y.direct hr f b ≤ c G B b :=
    inf_le_left.trans (direct_le ..)
  rw [← pull_le_iff_le_direct hr f h k, le_inf_iff,
    pull_le_iff_le_direct hr f (h.trans inf_le_left) k,
    pull_le_iff_le_direct hr f (h.trans inf_le_right) k]
  exact ⟨inf_le_left, inf_le_right⟩

theorem direct_direct (g : Approx N B C) (x : Em G A) :
    (x.direct hr f b).direct hr g b = x.direct hr (g.comp f) b := by
  obtain ⟨a₀, -, -, h₀, -⟩ := x.bounded
  let a := min a₀ b
  have h : c G A a ≤ x := (c_le_c G A (min_le_left ..)).trans h₀
  have k : a ≤ b := min_le_right ..
  apply eq_of_forall_le_iff
  intro z
  by_cases hz : z ≤ c G C b
  · rw [← pull_le_iff_le_direct hr g (c_le_direct hr f k h) hz,
      ← pull_le_iff_le_direct hr f h (pull_le_c hr g k hz),
      pull_pull, pull_le_iff_le_direct hr _ h hz]
  · rw [le_direct, le_direct]
    simp only [hz, false_and]

theorem direct_shift (x : Em G A) (s : ℝ) :
    (shift x s).direct hr f (b+s) = shift (x.direct hr f b) s := by
  rw [direct, direct, ← translate_c, shift_eq, pair_translate, ← shift_eq,
    act_shift, shift_eq, quot_translate]
  rfl

theorem dist_direct_le (x y : Em G A) :
    dist (x.direct hr f b) (y.direct hr f b) ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [direct, direct]
  refine (le_add_of_nonneg_right (sq_nonneg _)).trans ((dist_quot_ker ..).trans ?_)
  rw [dist_act, dist_pair_sq, dist_self, zero_pow (by decide : 2 ≠ 0), add_zero]

end Approx

/-- Ordinary direct image. -/
def forward (f : A.Hom B) (b : ℝ) (x : Em G A) : Em G B :=
  x.direct G.ratesOK (.exact _ f) b

variable (f : A.Hom B) (b : ℝ)

theorem le_forward {x : Em G A} {y : Em G B} :
    y ≤ x.forward f b ↔ y ≤ c G B b ∧ Emit B f.toMap x.state y.state :=
  le_direct G.ratesOK (.exact _ f) b

theorem forward_eq (hr : RatesOK G N) (x : Em G A) :
    x.forward f b = x.direct hr (.exact _ f) b := rfl

theorem forward_forward (g : B.Hom C) (x : Em G A) :
    (x.forward f b).forward g b = x.forward (g.comp f) b :=
  direct_direct G.ratesOK (.exact _ f) b (.exact _ g) x

theorem forward_mono : Monotone (forward (G := G) f b) :=
  direct_mono ..

theorem forward_inf (x y : Em G A) :
    (x ⊓ y).forward f b = x.forward f b ⊓ y.forward f b :=
  direct_inf ..

theorem forward_id (x : Em G A) : x.forward (.id A) b = c G A b ⊓ x :=
  direct_id G.ratesOK ..

theorem forward_le (x : Em G A) : x.forward f b ≤ c G B b :=
  direct_le ..

theorem emit_forward (x : Em G A) : Emit B f.toMap x.state (x.forward f b).state :=
  emit_direct G.ratesOK (.exact _ f) ..

theorem forward_c : (c G A b).forward f b = c G B b :=
  direct_c ..

theorem c_le_forward {a b : ℝ} (h : a ≤ b) {x : Em G A} (hx : c G A a ≤ x) :
    c G B a ≤ x.forward f b :=
  c_le_direct _ _ h hx

theorem forward_p (p : Flag C A B) (x : Em G A) :
    x.forward p.p b = c G B b ⊓ x.quot p := by
  apply eq_of_forall_le_iff
  intro y
  rw [le_forward, le_inf_iff, le_quot]

theorem dist_forward_le (x y : Em G A) :
    dist (x.forward f b) (y.forward f b) ≤ dist x y :=
  dist_direct_le ..

end OAI.NumberTheory.Langlands.EN.Em
