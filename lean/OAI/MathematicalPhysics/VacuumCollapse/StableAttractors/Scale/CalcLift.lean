module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcAttain

-- internal

/-!
# Lifting estimates between scales

When K is at most polynomial in S, one can lift K-subpower bounds to
S-subpower bounds. Thus also when K is subpower in S.

Conversely, a saturated property holding for all scales comparable to K (up to
powers) can be preserved at some strictly slower scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

public section
noncomputable section
open scoped Sat.Tactic

/-- K at most polynomial in S. -/
@[expose] def Lift (K S : Scale) : Prop := S.Modt K.val

namespace Lift

variable {K S T : Scale}

theorem of_bd {a : ℝ} (h : S.Bd a K.val) : Lift K S :=
  h.modt

theorem of_le (h : Ev (K.val ≤ S.val)) : Lift K S :=
  of_bd (S.val_mag.bd.mono_left (h.mono fun h => by
    rw [Real.norm_of_nonneg K.pos.le, Real.norm_of_nonneg S.pos.le]
    exact h))

theorem refl : Lift K K := of_le (Ev.all le_rfl)

private theorem to_pow (h : Lift K S) :
    ∃ a : ℝ, 0 < a ∧ Ev (K.val ≤ S.val ^ a) := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨a, ha⟩ := exists_gt (max 0 b)
  rw [max_lt_iff] at ha
  exact ⟨a, ha.left, (hb _ ha.right).mono fun h => (le_abs_self _).trans h⟩

theorem trans (h : Lift K S) (h' : Lift S T) : Lift K T := by
  obtain ⟨a, ha, he⟩ := h.to_pow
  obtain ⟨b, _, he'⟩ := h'.to_pow
  refine of_bd (a := b * a) (Bd.of_le ?_)
  evt [he, he']
  rw [Real.rpow_mul T.pos.le, Real.norm_of_nonneg K.pos.le]
  exact he.trans (Real.rpow_le_rpow S.pos.le he' ha.le)

theorem dom {E : ℋ (Type*)} [∀ [Cur], Norm E] {x : ℋ E} {y : ℋ ℝ}
    (h : Lift K S) (hx : K.g.Dom x y) : S.g.Dom x y := by
  obtain ⟨a, ha, he⟩ := h.to_pow
  intro c hc
  evt [he, hx _ (div_pos hc ha)] with he hx
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  refine (Real.rpow_le_rpow K.pos.le he (div_pos hc ha).le).trans ?_
  rw [← Real.rpow_mul S.pos.le, mul_div_cancel₀ _ ha.ne']

section
variable {E : ℋ (Type*)} [∀ [Cur], Norm E] {x : ℋ E}

theorem bd (h : Lift K S) (hx : K.Bd 0 x) : S.Bd 0 x :=
  Bd.zero_iff.mpr (h.dom (Bd.zero_iff.mp hx))

theorem lo (h : Lift K S) (hx : K.Lo 0 x) : S.Lo 0 x := by
  obtain ⟨a, ha, he⟩ := h.to_pow
  intro c hc
  have q := div_neg_of_neg_of_pos hc ha
  evt [he, hx _ q] with he hx
  refine le_trans ?_ hx
  refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos K.pos he q.le)
  rw [← Real.rpow_mul S.pos.le, mul_div_cancel₀ _ ha.ne']

theorem mag (h : Lift K S) (hx : K.Mag 0 x) : S.Mag 0 x :=
  ⟨h.bd hx.bd, h.lo hx.lo⟩

end

end Lift

/-- A saturated condition on scales holding at polynomially equivalent scales
also holds at some strictly smaller scale. Sat here means sat as a function of
`z` in any scale `B.enlarge z`. -/
theorem exists_smaller (K : Scale) (P : Scale → Prop)
    (hp : ∀ B : Scale, Sat fun z : ℋ ℝ => P (B.enlarge z))
    (h : ∀ S : Scale, K.Lift S → Ev (S.val ≤ K.val) → P S) :
    ∃ S : Scale, K.Bd 0 S.val ∧ P S := /-impl-/ by
  -- Seek S as B enlarged by z; B is a slower scale to ensure divergence.
  let B : Scale := {
    val := 1 + Real.log K.val
    one_lt := lt_add_of_pos_right _ (Real.log_pos K.one_lt)
    large := fun c => (K.log_tendsto.eventually (Filter.eventually_ge_atTop c)).mono
      fun _ hc => hc.trans (le_add_of_nonneg_left zero_le_one)
  }
  have hB : K.Bd 0 B.val := (K.const_bd 1).add K.log_mag.bd
  suffices H : ∃ z : ℋ ℝ, P (B.enlarge z) ∧ K.Bd 0 (B.enlarge z).val by
    obtain ⟨z, hz, hscale⟩ := H
    exact ⟨_, hscale, hz⟩
  refine (hp B).attain_bd K 0 (max B.val) (fun c hc => ?_)
  let a := min c 1
  let z : ℋ ℝ := K.val ^ a
  have ha : 0 < a := lt_min hc zero_lt_one
  have ha' : a ≤ 1 := min_le_right ..
  have hz : Ev ((B.enlarge z).val = z) := by
    evt [hB _ ha] with hb
    exact max_eq_right ((le_abs_self _).trans hb)
  refine ⟨z, h _ ?_ ?_, ?_⟩
  · refine Lift.of_bd (a := a⁻¹) (Bd.of_le ?_)
    evt [hz]
    rw [Real.norm_of_nonneg K.pos.le, hz]
    exact (Real.rpow_rpow_inv K.pos.le ha.ne').ge
  · evt [hz]
    rw [hz]
    exact (Real.rpow_le_rpow_of_exponent_le K.one_lt.le ha').trans (Real.rpow_one _).le
  · refine ((K.pow_mag a).bd.mono (min_le_left ..)).congr ?_
    exact hz.mono Eq.symm

/-- Choose a scale L subpower in K, still fast enough to cover the
subpower quantities in a given countable family. -/
theorem exists_slower (K : Scale) {I : Type*} [Countable I] (s : I → ℋ ℝ) :
    ∃ L : Scale, K.Bd 0 L.val ∧ ∀ i, K.Bd 0 (s i) → L.Bd 0 (s i) := /-impl-/
  K.exists_smaller (fun L => ∀ i, K.Bd 0 (s i) → L.Bd 0 (s i))
    (fun _ => by sati)
    (fun _ h _ _ => h.bd)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
