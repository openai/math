module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Taper.Plan
public import OAI.NumberTheory.Langlands.Profile.Step.RefineStep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Taper

/-!
# Decomposing a staircase level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

structure Tap (K : GField) where
  f : Profile K.G
  g : Profile K.G

namespace Tap

variable {F K : GField}

def piece (d : Tap F) (s : ℝ) : Profile F.G := d.f - s.toNNReal • d.g

structure Good (d : Tap F) (S : ℝ) : Prop where
  f_step : d.f.Step
  g_step : d.g.Step
  le : d.f ≤ S.toNNReal • d.g

theorem Good.step {d : Tap F} {S} (hd : d.Good S) (s) : (d.piece s).Step :=
  hd.f_step.sub (hd.g_step.smul _)

instance : Add (Tap F) := ⟨fun d e => ⟨d.f + e.f, d.g + e.g⟩⟩

theorem Good.add {d e : Tap F} {S} (hd : d.Good S) (he : e.Good S) :
    (d+e).Good S := by
  refine ⟨hd.f_step.add he.f_step, hd.g_step.add he.g_step,
    (add_le_add hd.le he.le).trans ?_⟩
  intro z
  rw [Profile.add_apply, Profile.smul_apply, Profile.smul_apply, Profile.smul_apply, ← mul_add]
  exact le_rfl

theorem sum (d e : Tap F) (s) :
    d.piece s + e.piece s = d.piece s ⊔ e.piece s ⊔ (d+e).piece s := by
  ext z
  change _ = (_ ⊔ ((d.f + e.f) - s.toNNReal • (d.g + e.g)) z)
  simp only [piece, Profile.add_apply, Profile.sup_apply, Profile.sub_apply, Profile.smul_apply,
    sup_add, add_sup, add_zero, zero_add]
  ring_nf
  ac_rfl

theorem Good.done {d : Tap F} {S} (hd : d.Good S) {s} (hs : S ≤ s) : d.piece s = 0 := by
  ext z
  rw [piece, Profile.sub_apply, Profile.zero_apply, sup_eq_right, sub_nonpos]
  exact (hd.le z).trans (mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal hs)) (d.g.nonneg_apply _))

def lift (d : Tap F) (le : F ≤ K) : Tap K :=
  ⟨refineSlot le d.f, refineSlot le d.g⟩

theorem piece_lift (d : Tap F) (le : F ≤ K) (s) :
    (d.lift le).piece s = refineSlot le (d.piece s) := by ext; rfl

theorem Good.lift {d : Tap F} {S} (hd : d.Good S) (le : F ≤ K) : (d.lift le).Good S :=
  ⟨hd.f_step.by_refine _, hd.g_step.by_refine _, fun _ => hd.le _⟩

private theorem static_part (a : Profile F.G) (ha : a.Step) (S : ℝ) (hS : 0 < S) :
    ∃ d : Tap F, d.Good S ∧ ∀ s : ℝ, 0 ≤ s → d.piece s = (1-s/S).toNNReal • a := by
  refine ⟨⟨a, (S⁻¹).toNNReal • a⟩, ⟨ha, ha.smul _, ?_⟩, ?_⟩
  · intro z
    dsimp only
    rw [Profile.smul_apply, Profile.smul_apply, Real.coe_toNNReal _ hS.le,
      Real.coe_toNNReal _ (by positivity), ← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]
  · intro s hs
    ext z
    simp only [piece, Profile.sub_apply, Profile.smul_apply, Real.coe_toNNReal _ hs,
      Real.coe_toNNReal _ (inv_nonneg.mpr hS.le)]
    rw [Real.coe_toNNReal', max_mul_of_nonneg _ _ (a.nonneg_apply z), zero_mul]
    congr 1
    ring

variable {r : Request F} {w : ℝ} {p : ℕ}

private theorem moving_part (hr : r.Fits p w) (S : ℝ) (hS : 0 ≤ S)
    (h : r.a ≤ r.b*S) (k g) :
    ∃ e : Tap F, e.Good S ∧ ∀ s, 0 ≤ s → e.piece s = r.leg p k g s := by
  let f := Profile.colored (r.x + k * Real.log p) (r.x + k * Real.log p + r.ℓ) {g}
  have step : ∀ t, (f t).Step := fun _ => Profile.step_bar _ _ .of_discrete _
  refine ⟨⟨f r.a, f r.b⟩, ⟨step _, step _, ?_⟩, ?_⟩
  · intro z
    simp only [f, Profile.smul_apply, Profile.colored, Profile.coe_bar,
      Real.coe_toNNReal _ hS, Set.indicator]
    split
    · rwa [max_eq_left hr.base_pos.le, max_eq_left hr.slope.le, mul_comm]
    · rw [mul_zero]
  · intro s hs
    ext z
    simp only [piece, Profile.sub_apply, Profile.smul_apply, Request.leg, f, Profile.colored,
      Profile.coe_bar, Real.coe_toNNReal _ hs, Set.indicator]
    split
    · rw [max_eq_left hr.base_pos.le, max_eq_left hr.slope.le, mul_comm]
    · simp

theorem decompose (le : F ≤ K) (hr : r.Fits p w) {S : ℕ} (hS : 0 < S)
    (h : r.a ≤ r.b*S) (t k g) :
    ∃ d e : Tap K, d.Good S ∧ e.Good S ∧ ∀ s, 0 ≤ s →
      refineSlot le ((Taper.stair S t).piece r p k g s) = d.piece s + e.piece s := by
  have hS' : (0:ℝ)<S := by exact_mod_cast hS
  obtain ⟨d, hd, hd'⟩ := static_part _ hr.step _ hS'
  obtain ⟨e, he, he'⟩ := moving_part hr _ hS'.le h k g
  refine ⟨_, _, hd.lift le, he.lift le, fun s hs => ?_⟩
  rw [Taper.piece, Taper.base, Taper.stair_age, piece_lift, piece_lift, hd' s hs, he' s hs]
  ext; rfl

end Tap

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
