module
public import OAI.NumberTheory.BSD.C03.ExtD.Trial.Defs
import OAI.NumberTheory.RankCircuits.Cash.Field

/-!
# Basic properties of trials

Slope bounds from variations. Mixed rule applied to cylinders.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C03.ExtD

open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

/-- A variation changes the slope bound by at most the Lipschitz constant. -/
theorem Costs.Var.bounded_source {S : AddSeed} {G : Stage} [G.Full]
    {m : S.Model G} {c : Costs m} {x y e L} (h : c.Var x y e L)
    {k} (hy : (c.d y).Bounded k) : (c.d x).Bounded (k + L) := by
  have hl := Obj.Hom.len_map_of_injective e.bijective.1
  have ht : e.hom.map ⊤ = ⊤ := Obj.Hom.range_eq_top.mpr e.bijective.2
  have hv : total (m.obj y).Cut = total (m.obj x).Cut := by
    rw [← len_top, ← ht, hl, len_top]
  refine ⟨add_nonneg hy.nonneg h.nonneg, ?_, ?_⟩
  · intro U hu
    have h₁ := h.lip U ⊤ hu (c.d x).reg_top
    rw [ht, dist_top] at h₁
    have h₂ := hy.lower ((h.reg U).mpr hu)
    rw [hv, hl] at h₂
    cash only [h₁, h₂]
  · intro U hu
    have h₁ := h.lip U ⊥ hu (c.d x).reg_bot
    rw [Obj.Hom.map_bot, Degree.d_bot, Degree.d_bot, dist_bot] at h₁
    have h₂ := hy.upper ((h.reg U).mpr hu)
    rw [hl] at h₂
    cash only [h₁, h₂]

namespace Trial

/-- Uniform bound for all trials (fixed expression). -/
theorem bounded_exists (I : Input) (x : I.S.Obj) :
    ∃ c, 0 ≤ c ∧ ∀ T : Trial I, (T.cost.d x).Bounded c := by
  obtain ⟨y, hy, e, L, he⟩ := I.exists_var x
  exact ⟨1 + L, add_nonneg zero_le_one he.nonneg,
    fun T => (T.var he).bounded_source ((T.good hy).mono T.err_le_one)⟩

variable {I : Input} (T : Trial I) {x : I.S.Obj} {U : T.Cut x}

theorem vol (x : I.S.Obj) : (T.A.model.obj x).vol = (I.m.obj x).vol := by
  change (T.A.b ⊗ₒ T.A.F.obj (I.m.obj x)).vol = _
  rw [TensorVol.vol_tens, T.vol_b, one_mul, T.A.volF]

theorem weave_self (U : T.Cut x) {y : I.S.Obj} (V : (I.m.obj y).Cut) :
    T.A.weave U U V = T.A.right y U := sup_eq_left.mpr inf_le_left

theorem reg_right (y : I.S.Obj) (h : (T.cost.d x).reg U) :
    (T.cost.d (x ⊗ₚ y)).reg (T.A.right y U) := by
  rw [← T.weave_self U ⊥]
  exact T.reg_weave h h le_rfl (I.cost.d y).reg_bot

theorem d_right (y : I.S.Obj) (h : (T.cost.d x).reg U) :
    (T.cost.d x).d U * (I.m.obj y).vol + len U * (I.cost.d y).d ⊤ ≤
      (T.cost.d (x ⊗ₚ y)).d (T.A.right y U) := by
  simpa only [T.weave_self, sub_self, zero_mul, add_zero] using
    T.d_weave h h le_rfl (I.cost.d y).reg_bot

theorem var_right {y y' e L} (he : I.cost.StableVar y y' e L)
    (h : (T.cost.d x).reg U) :
    (T.cost.d (x ⊗ₚ y')).d (T.A.right y' U) - (T.cost.d (x ⊗ₚ y)).d (T.A.right y U) =
      len U * ((I.cost.d y').d ⊤ - (I.cost.d y).d ⊤) := by
  simpa only [T.weave_self, sub_self, zero_mul, add_zero] using
    T.var_weave he h h le_rfl (I.cost.d y).reg_bot

theorem reg_left (y : I.S.Obj) (h : (T.cost.d x).reg U) :
    (T.cost.d (y ⊗ₚ x)).reg (T.A.left y U) :=
  (T.cost.iso_reg (I.S.braid x y) _).mpr (T.reg_right y h)

theorem d_left_eq_right (y : I.S.Obj) (U : T.Cut x) :
    (T.cost.d (y ⊗ₚ x)).d (T.A.left y U) = (T.cost.d (x ⊗ₚ y)).d (T.A.right y U) :=
  T.cost.iso_d (I.S.braid x y) _

theorem d_left (y : I.S.Obj) (h : (T.cost.d x).reg U) :
    (T.cost.d x).d U * (I.m.obj y).vol + len U * (I.cost.d y).d ⊤ ≤
      (T.cost.d (y ⊗ₚ x)).d (T.A.left y U) := by
  rw [T.d_left_eq_right]
  exact T.d_right y h

end Trial
end OAI.NumberTheory.BSD.C03.ExtD
