module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.FlatThick
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.RegularCoordinate
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Map
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.Affine.Union
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Smooth

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-! Flat thickenings and finite corners of flags in families. -/

namespace BFlag

variable {X Y S T : Scheme.{0}}


private theorem thicken {s : X.Raw} {L : X.Line} (hs : L.Reg s)
    (reg : ∀ x, IsRegular (s x)) (f : ∀ m, X.thick s m ⟶ S)
    (compat : ∀ {m n} (h : m ≤ n), X.thickIncl s h ≫ f n = f m)
    (finite : IsFinite (f 1)) (flat : Flat (f 1))
    (m : ℕ) (ft : IsSFT (f m)) : IsFinite (f m) ∧ Flat (f m) := by
  by_cases hm : 1 ≤ m
  · have hd : (X.thickι s 1).IsHypersurface s := by
      simpa only [pow_one] using hs.thick 1
    have hp := (hs.thick m).powFlat_scalar reg
    have hi := hd.factor (a := X.thickIncl s hm) (b := X.thickι s m) (X.cutIncl_ι _)
    rw [← compat hm] at finite flat
    have := hi.surjective_of_powFlat hp
    exact ⟨.of_comp_surjective (X.thickIncl s hm) _, hi.flat_of_powFlat hp flat⟩
  · have : m = 0 := by omega
    subst m
    constructor
    · rw [← compat (show 0 ≤ 1 by decide)]
      infer_instance
    · exact Flat.of_stalkMap _ fun x =>
        ((hs.thick 0).nonunit x (by rw [Pi.pow_apply, pow_zero]; exact isUnit_one)).elim

section

variable (F : BFlag X) (π : X ⟶ S)

@[reassoc (attr := simp)]
theorem onLine_fst (m : ℕ) :
    F.onLine π m ≫ prod.fst = F.ι m ≫ π := prod.lift_fst ..

theorem onLine_hasCoords (m : ℕ) :
    PSpace.HasCoords (F.onLine π m ≫ prod.snd) (fun b => F.axisD b m) := by
  rw [onLine, prod.lift_snd]
  exact (F.generatesD m).hasCoords

@[reassoc]
theorem incl_onLine {m n} (h : m ≤ n) :
    X.thickIncl F.x h ≫ F.onLine π n = F.onLine π m := by
  apply prod.hom_ext
  · rw [Category.assoc, onLine_fst, onLine_fst, ← Category.assoc,
      X.cutIncl_ι]
  · rw [Category.assoc]
    apply PSpace.HasCoords.unique _ (F.onLine_hasCoords π m)
    have := (F.onLine_hasCoords π n).comp (X.thickIncl F.x h)
    simp only [axisD, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, X.cutIncl_ι] at this
    exact this

theorem reg_axisD (b : Side) (m : ℕ) :
    ((F.ι m).lineMap F.H).Reg (F.axisD b m) :=
  (F.reg_axis b).pull _

end

namespace Over

variable {F : BFlag X} {π : X ⟶ S} {d : ℕ} (h : F.Over π d)
include h

theorem sft : IsSFT π where
  toQuasiCompact := h.qc
  toLocallyOfFiniteType := h.lft
  toIsSeparated := h.sep

theorem finite_flat (m : ℕ) : IsFinite (F.onLine π m) ∧ Flat (F.onLine π m) := by
  refine thicken F.reg_x h.x_regular (F.onLine π) (F.incl_onLine π)
    h.finite_onLine h.flat_onLine m ?_
  have := h.sft
  have : IsSFT (F.onLine π m ≫ prod.fst) := by rw [onLine_fst]; exact {}
  exact IsSFT.of_comp _ prod.fst

theorem axisD_regular (b : Side) (m : ℕ) (p : F.D m) :
    IsRegular (F.axisD b m p) := by
  have := (h.finite_flat m).2
  exact (F.onLine_hasCoords π m).regular_of_flat b p

theorem flat_D (m : ℕ) : Flat (F.ι m ≫ π) := by
  rw [← onLine_fst]
  have := (h.finite_flat m).2
  infer_instance

theorem proper_D (m : ℕ) : IsProper (F.ι m ≫ π) := by
  rw [← onLine_fst]
  have := (h.finite_flat m).1
  infer_instance

end Over

namespace Side

def other : Side → Side
  | .Y => .W
  | .W => .Y

@[simp] theorem other_ne (b : Side) : b.other ≠ b := by cases b <;> decide

theorem coords (b : Side) (S : Scheme.{0}) :
    (1 : S.Line).Generates (fun i => if i = b then 0 else 1) := by
  refine ⟨fun i => ?_, fun _ => ⟨b.other, by simp⟩⟩
  split
  · exact LineBundle.reg_zero _
  · exact LineBundle.reg_one _

/-- Point of P¹ characterized by vanishing of the corresponding coordinate. -/
def origin (b : Side) (S : Scheme.{0}) : S ⟶ S ⨯ PSpace Side :=
  prod.lift (𝟙 S) (coords b S).hom

theorem eq_origin (b : Side) (f : T ⟶ S ⨯ PSpace Side) (g : T ⟶ S) {c}
    (h : PSpace.HasCoords (f ≫ prod.snd) c) :
    f = g ≫ b.origin S ↔ f ≫ prod.fst = g ∧ c b = 0 := by
  rw [origin, prod.hom_ext_iff, Category.assoc, prod.lift_fst, Category.comp_id,
    Category.assoc, prod.lift_snd, h.eq_iff_cross ((coords b S).hasCoords.comp g)]
  apply and_congr_right'
  constructor
  · intro h; simpa using h b b.other
  · intro hc i j
    cases b <;> cases i <;> cases j <;> simp [hc]

end Side

section

variable (F : BFlag X) (π : X ⟶ S)

theorem corner_pullback (b : Side) (m : ℕ) :
    IsPullback (F.κι b m 1) (F.κι b m 1 ≫ F.ι m ≫ π) (F.onLine π m) (b.origin S) := by
  have aux {T : Scheme} (u : T ⟶ F.D m) (v : T ⟶ S) :
      u ≫ F.onLine π m = v ≫ b.origin S ↔
        u ≫ F.ι m ≫ π = v ∧ u.rawMap (F.axisD b m ^ 1) = 0 := by
    have := (F.onLine_hasCoords π m).comp u
    rw [← Category.assoc] at this
    rw [b.eq_origin _ _ this, pow_one, Category.assoc, onLine_fst]
  refine .mk' ((aux _ _).mpr ⟨rfl, ((F.reg_axisD b m).thick 1).eq_zero⟩)
    (fun _ _ _ h _ => (cancel_mono _).mp h) ?_
  intro T u v e
  obtain ⟨rfl, hu⟩ := (aux u v).mp e
  exact ⟨(F.D m).cutLift u hu, (F.D m).cutLift_ι u hu, (F.D m).cutLift_ι_assoc u hu _⟩

end

namespace Over

variable {F : BFlag X} {π : X ⟶ S} {d : ℕ} (h : F.Over π d)
include h

theorem finite_flat_corner (b : Side) (m n : ℕ) :
    IsFinite (F.κι b m n ≫ F.ι m ≫ π) ∧ Flat (F.κι b m n ≫ F.ι m ≫ π) := by
  refine thicken (F.reg_axisD b m) (h.axisD_regular b m)
    (fun i => F.κι b m i ≫ F.ι m ≫ π)
    (fun _ => (F.D m).cutIncl_ι_assoc _ _)
    (MorphismProperty.of_isPullback (P := @IsFinite) (F.corner_pullback π b m) (h.finite_flat m).1)
    (MorphismProperty.of_isPullback (P := @Flat) (F.corner_pullback π b m) (h.finite_flat m).2)
    n ?_
  have := h.sft
  exact {}

theorem rank_corner (b : Side) (s : S) :
    (F.κι b 1 1 ≫ F.ι 1 ≫ π).finrank s = d := by
  obtain ⟨_, _⟩ := h.finite_flat 1
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (F.corner_pullback π b 1)]
  exact h.rank_onLine _

end Over

end BFlag
end OAI.AlgebraicGeometry.FunctionFieldBSD
