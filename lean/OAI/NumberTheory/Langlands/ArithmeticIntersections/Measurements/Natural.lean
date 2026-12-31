module

public import OAI.NumberTheory.Langlands.KraftPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameUnits
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Naturality from iso invariance
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K] [Abel K]
  [Measured K] {F : Frame c K}
  {X Y : PureWire c}

theorem Frame.Valid.bot_eq_top (h : F.Valid) (hX : X.mass = 0) :
    (⊥ : Sb (F X)) = ⊤ :=
  eq_of_le_of_rk_ge bot_le (by rw [Sb.rk_bot, Sb.rk_top, h.len_obj, hX])

theorem Frame.Valid.has_positive (h : F.Valid) (e : X.Matches Y)
    (hX : 0 < X.mass) (hY : 0 < Y.mass) :
    ∃ f, F.Has X Y f ∧ 0 < rk f.range := by
  rcases h.toLaw.retract_total e with ⟨f, g, hf, _, eq⟩|⟨g, f, _, hf, eq⟩
  · refine ⟨f, hf, ?_⟩
    calc
      _ < rk (f ≫ₐ g).range := by rw [eq, Mor.range_aid, Sb.rk_top, h.len_obj]; exact hX
      _ ≤ _ := by rw [Mor.range_seq]; exact (len K).sb_push_le _ _
  · refine ⟨f, hf, ?_⟩
    calc
      _ < rk (g ≫ₐ f).range := by rw [eq, Mor.range_aid, Sb.rk_top, h.len_obj]; exact hY
      _ ≤ _ := by rw [Mor.range_seq]; exact rk_mono (f.push_le_range _)

variable [LengthComplete K]

theorem Frame.Valid.flag_unique (h : F.Valid) (hX : X.mass = 0)
    (f g : F.Flag X) : f = g :=
  letI : Subsingleton (Sb (F X)) := subsingleton_of_bot_eq_top (h.bot_eq_top hX)
  Score2.toScore_injective (Score.ext (Subsingleton.elim ..))

variable [TensorMeasured K]

namespace Assignment

variable {x : Assignment F}

theorem Charge.sends (hx : x.Charge) {f} (hf : F.Has X Y f) (r : ℝ) :
    f.push ((x.flag X).ge r) ≤ (x.flag Y).ge r := by
  obtain ⟨m, rfl⟩ := hf.exists_map
  exact hx.natural X Y m r

theorem Charge.iso (hx : x.Charge) (e : F.Iso X Y) :
    carry e.toIsoA (x.flag X) = x.flag Y := by
  apply Score2.toScore_injective
  apply Score.ext
  funext r
  rw [carry_ge]
  apply le_antisymm (hx.sends e.has_hom r)
  have h := e.hom.push_mono (hx.sends e.has_inv r)
  rw [← Mor.seq_push, e.inv_hom, Mor.aid_push] at h
  exact h

/-- Simple checks for an assignment (including triviality at zero duration). -/
structure Regular (x : Assignment F) : Prop where
  tensor (X Y : PureWire c) : x.flag (X.tensor Y) = F.pack X Y (x.flag X) (x.flag Y)
  iso {X Y : PureWire c} (e : F.Iso X Y) : carry e.toIsoA (x.flag X) = x.flag Y
  short (X : PureWire c) (d : X.duration = 0) : x.flag X = 0

private theorem Regular.short_ge (hx : x.Regular) (X : PureWire c)
    {U : PureWire c} (d : U.duration = 0) (r : ℝ) :
    (x.flag (X.tensor U)).ge r =
      (F.mul X U).hom.push (((x.flag X).ge r).tensor ⊤) := by
  rw [hx.tensor, hx.short _ d, Frame.pack_zero, Frame.left, carry_ge, Sb.tensor_top]
  rfl

theorem Regular.sends_same (hx : x.Regular) (h : F.Valid)
    (e : X.Same Y) {f} (hf : F.Has X Y f) (r : ℝ) :
    f.push ((x.flag X).ge r) ≤ (x.flag Y).ge r := by
  obtain ⟨i⟩ := h.exists_iso e
  obtain ⟨a, b, rfl⟩ := h.toLaw.add_iso i hf
  have hs (e : F.Iso X Y) : e.hom.Sends ((x.flag X).ge r) ((x.flag Y).ge r) := by
    rw [Mor.sends_iff_push, ← hx.iso e, carry_ge]
  apply Mor.sends_iff_push.mp
  intro z hz
  rw [Mor.add_apply]
  exact Sb.add_mem _ (hs a hz) (hs b hz)

omit [LengthComplete K] in
private theorem rect_test {U V : K} {p q : Sb U} {a : Sb V} (ha : 0 < rk a)
    (h : p.tensor a ≤ q.tensor ⊤) : p ≤ q := by
  have e := inf_eq_left.mpr h
  rw [← Sb.rect_eq_tensor, ← Sb.rect_eq_tensor, IndepPair.rect_inf_rect, inf_top_eq] at e
  have r := congrArg rk e
  rw [IndepPair.rk_rect, IndepPair.rk_rect] at r
  exact inf_eq_left.mp (eq_of_le_of_rk_ge inf_le_left
    (mul_right_cancel₀ ha.ne' r).ge)

theorem Regular.charge (hx : x.Regular) (h : F.Valid) : x.Charge := by
  refine ⟨fun X Y m r => ?_, hx.tensor⟩
  by_cases e : X.Matches Y
  swap
  · rw [h.map_off e, Mor.zero_push]; exact bot_le
  rcases X.mass_nonneg.eq_or_lt with z|xp
  · have zf : (x.flag X).ge r = ⊥ :=
      le_bot_iff.mp (by rw [h.bot_eq_top z.symm]; exact le_top)
    rw [zf, Mor.push_bot]; exact bot_le
  rcases Y.mass_nonneg.eq_or_lt with z|yp
  · exact le_top.trans ((h.bot_eq_top z.symm).ge.trans bot_le)
  obtain ⟨U, ue, ud, um⟩ := PureWire.exists_short c yp.le
  obtain ⟨V, ve, vd, vm⟩ := PureWire.exists_short c xp.le
  have uv : U.Matches V := .of_forall fun i => by rw [ue, ve]
  obtain ⟨g, hg, pg⟩ := h.has_positive uv (um.symm ▸ yp) (vm.symm ▸ xp)
  have eq : (X.tensor U).Same (Y.tensor V) :=
    ⟨e.tensor uv, by simp [um, vm, mul_comm]⟩
  have le := hx.sends_same h eq (h.toLaw.has_tensor (Frame.has_map e m) hg) r
  rw [hx.short_ge X ud, hx.short_ge Y vd, ← Mor.seq_push, IsoA.hom_inv_seq, Mor.seq_push,
    Sb.push_tensor, Mor.push_top, (F.mul Y V).hom_monic.push_le_push] at le
  exact rect_test pg le

theorem regular_zero (F : Frame c K) : (0 : Assignment F).Regular where
  tensor X Y := (F.pack_zero_zero X Y).symm
  iso e := carry_zero e.toIsoA
  short _ _ := rfl

theorem Regular.add {y : Assignment F} (hx : x.Regular) (hy : y.Regular) : (x+y).Regular where
  tensor X Y := by simp only [flag_add, hx.tensor, hy.tensor, Frame.pack_add]
  iso e := by rw [flag_add, flag_add, carry_add, hx.iso, hy.iso]
  short X d := by
    rw [flag_add, hx.short _ d, hy.short _ d]
    exact Score2.toScore_injective (add_zero _)

theorem Regular.scale (hx : x.Regular) (a : ℝ) : (x.scale a).Regular where
  tensor X Y := by simp only [flag_scale, hx.tensor, Frame.pack_scale]
  iso e := by rw [flag_scale, flag_scale, carry_scale, hx.iso]
  short X d := by
    rw [flag_scale, hx.short _ d]
    exact Score2.toScore_injective (Score.zero_scale _)

end Assignment
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
