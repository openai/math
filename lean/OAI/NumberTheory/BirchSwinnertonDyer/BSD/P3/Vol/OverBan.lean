module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.BanSlice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.Series

/-!
# Operator cost over slices

The sliced category has the same operator cost formalism, including
completeness. There are cost-preserving restriction functors from
the unsliced category.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable [P.Saturated] {U V : P.C}

namespace BanSlice

variable {X Y : BanSlice 𝕜 U}

theorem raw_series (f : ℕ → (X ⟶ Y))
    (h : ∀ n, raw X Y (f (n+1) - f n).hom (-↑n) ≤ ENNReal.ofReal (Real.exp (-↑n))) :
    ∃ g, ∀ t, Tendsto (fun n => raw X Y (f n - g).hom t) atTop (𝓝 0) := by
  exact Impl.raw_series f h

instance : CostCat (BanSlice 𝕜 U) where
  ocost f := raw _ _ f.hom
  ocost_zero := raw_zero _ _
  ocost_neg f := raw_neg f.hom
  ocost_add f g := raw_add f.hom g.hom
  ocost_comp f g := raw_comp f.hom g.hom
  ocost_id X := raw_id X
  ocost_mono f := raw_mono f.hom
  ocost_sep _ h := hom_ext (raw_sep h)
  ocost_tendsto f := f.cont
  ocost_series := raw_series

instance : CostLinear 𝕜 (BanSlice 𝕜 U) where
  ocost_smul z f := raw_comp_scalar f.hom z

instance : CostLinear ℝ (BanSlice 𝕜 U) where
  ocost_smul a f _ _ h := ocost_smul (𝕜 := 𝕜) (a : 𝕜) f (by simpa using h)

theorem ocost_eq (f : X ⟶ Y) (t : ℝ) : ocost f t = raw X Y f.hom t := rfl

variable {f : X ⟶ Y} {r t : ℝ} {c : ℝ≥0∞}

theorem ocost_scaled_le_iff (hr : 0 < r) :
    ocost f t ≤ c ↔ ∀ ⦃V⦄ (a : V ⟶ U) (x : X.base.obj V), X.ball r x →
      (Y.ball (Real.exp t*r)).cost (f.hom a x) ≤ c :=
  raw_scaled_le_iff f.linear hr

theorem ocost_scaled_eq_zero_iff (hr : 0 < r) :
    ocost f t = 0 ↔ ∀ ⦃V⦄ (a : V ⟶ U) (x : X.base.obj V), X.ball r x →
      Y.ball (Real.exp t*r) (f.hom a x) :=
  raw_scaled_eq_zero_iff f.linear hr

theorem ocost_le_iff :
    ocost f t ≤ c ↔ ∀ ⦃V⦄ (a : V ⟶ U) (x : X.base.obj V), X.ball 1 x →
      (Y.ball (Real.exp t)).cost (f.hom a x) ≤ c := by
  simpa using ocost_scaled_le_iff (f := f) (t := t) (c := c) zero_lt_one

theorem ocost_eq_zero_iff :
    ocost f t = 0 ↔ ∀ ⦃V⦄ (a : V ⟶ U) (x : X.base.obj V), X.ball 1 x →
      Y.ball (Real.exp t) (f.hom a x) := by
  simpa using ocost_scaled_eq_zero_iff (f := f) (t := t) zero_lt_one

theorem cost_le_ocost_scaled (f : X ⟶ Y) (t : ℝ) (hr : 0 < r) (a : V ⟶ U)
    {x} (hx : X.ball r x) : (Y.ball (Real.exp t*r)).cost (f.hom a x) ≤ ocost f t :=
  (ocost_scaled_le_iff hr).mp le_rfl a x hx

theorem cost_le_ocost (f : X ⟶ Y) (t : ℝ) (a : V ⟶ U) {x} (hx : X.ball 1 x) :
    (Y.ball (Real.exp t)).cost (f.hom a x) ≤ ocost f t :=
  ocost_le_iff.mp le_rfl a x hx

theorem send_of_ocost_eq_zero (h : ocost f t = 0) (a : V ⟶ U) {x} (hx : X.ball r x) :
    Y.ball (Real.exp t*r) (f.hom a x) := by
  rcases le_or_gt r 0 with hr | hr
  · have e : x = 0 := by
      change X.base.gauge.ball r x at hx
      simpa only [X.base.gauge.ball_nonpos hr, Part.bot_apply] using hx
    rw [e, f.hom.app_zero]
    exact Part.zero _
  exact (ocost_scaled_eq_zero_iff hr).mp h a x hx

@[simp] theorem ocost_real (f : X ⟶ Y) (t : ℝ) : ocost f.real t = ocost f t := rfl

theorem ocost_res (f : X ⟶ Y) (a : V ⟶ U) (t : ℝ) :
    ocost (f.res a) t ≤ ocost f t :=
  raw_restrict _ _ f.hom a t

end BanSlice

namespace Ban
open BanSlice

variable {X Y Z : Ban 𝕜 P}

theorem raw_over (f : X ⟶ Y) (U : P.C) (t : ℝ) :
    raw (X.over U) (Y.over U) ((P.over U).map f.hom) t = ocost f t := by
  apply le_antisymm
  · rw [raw_le_iff]
    intro r hr V a x hx
    exact cost_le_ocost_scaled f t hr hx
  · rw [ocost_le_iff]
    intro V x hx
    have h := cost_le_raw (X := X.over U) (Y := Y.over U)
      ((P.over U).map f.hom) t zero_lt_one (P.k.nonempty_hom V U).some hx
    rw [mul_one] at h
    exact h

/-- Restrict to a slice. -/
def Hom.over (f : X ⟶ Y) (U : P.C) : X.over U ⟶ Y.over U where
  hom := (P.over U).map f.hom
  linear := f.linear.map (P.over U)
  cont := cont_of_le (ocost_tendsto f) fun t => (raw_over f U t).le

@[simp] theorem over_hom (f : X ⟶ Y) :
    (f.over U).hom = (P.over U).map f.hom := rfl

@[simp] theorem ocost_over (f : X ⟶ Y) (U : P.C) (t : ℝ) :
    ocost (f.over U) t = ocost f t := raw_over f U t

@[simp] theorem id_over : Hom.over (𝟙 X) U = 𝟙 (X.over U) := rfl

@[simp] theorem comp_over (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).over U = f.over U ≫ g.over U := rfl

@[simp] theorem res_over (f : X ⟶ Y) (a : V ⟶ U) :
    (f.over U).res a = f.over V := rfl

@[instance_reducible]
def overFunctor (𝕜 : Type) [RCLike 𝕜] (U : P.C) : Ban 𝕜 P ⥤ BanSlice 𝕜 U where
  obj X := X.over U
  map f := f.over U
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem overFunctor_obj : (overFunctor 𝕜 U).obj X = X.over U := rfl
@[simp] theorem overFunctor_map (f : X ⟶ Y) : (overFunctor 𝕜 U).map f = f.over U := rfl

instance : (overFunctor 𝕜 U).Additive where
  map_add := rfl
instance : (overFunctor 𝕜 U).Linear 𝕜 where
  map_smul := by intros; rfl
instance : (overFunctor 𝕜 U).Linear ℝ where
  map_smul := by intros; rfl
instance : (overFunctor 𝕜 U).Faithful where
  map_injective h := hom_ext ((P.over U).map_injective (congrArg BanSlice.Hom.hom h))

instance : (overFunctor 𝕜 P.k.term).Full where
  map_surjective {X Y} f := by
    obtain ⟨g, hg⟩ := (P.over P.k.term).map_surjective (X := X.obj) (Y := Y.obj) f.hom
    refine ⟨⟨g, fun z => (P.over P.k.term).map_injective ?_⟩, BanSlice.hom_ext hg⟩
    rw [Functor.map_comp, Functor.map_comp, hg]
    exact f.linear z

theorem over_injective (U : P.C) : Function.Injective (fun f : X ⟶ Y => f.over U) :=
  (overFunctor 𝕜 U).map_injective

instance : (overFunctor 𝕜 U).ReflectsIsomorphisms where
  reflects f hf := by
    let a := (P.k.nonempty_hom P.k.term U).some
    have : IsIso ((overFunctor 𝕜 P.k.term).map f) :=
      inferInstanceAs (IsIso ((restrict 𝕜 a).map ((overFunctor 𝕜 U).map f)))
    exact isIso_of_reflects_iso f (overFunctor 𝕜 P.k.term)

instance (f : X ⟶ Y) [IsIso f] : IsIso (f.over U) :=
  inferInstanceAs (IsIso ((overFunctor 𝕜 U).map f))

@[simp] theorem inv_over (f : X ⟶ Y) [IsIso f] : (inv f).over U = inv (f.over U) :=
  (overFunctor 𝕜 U).map_inv f

@[simp] theorem zero_over : (0 : X ⟶ Y).over U = 0 := rfl
@[simp] theorem add_over (f g : X ⟶ Y) : (f + g).over U = f.over U + g.over U := rfl
@[simp] theorem neg_over (f : X ⟶ Y) : (-f).over U = -(f.over U) := rfl
@[simp] theorem sub_over (f g : X ⟶ Y) : (f - g).over U = f.over U - g.over U := rfl
@[simp] theorem smul_over (f : X ⟶ Y) (z : 𝕜) : (z • f).over U = z • f.over U := rfl
@[simp] theorem real_smul_over (f : X ⟶ Y) (r : ℝ) : (r • f).over U = r • f.over U := rfl

@[simp] theorem sum_over {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).over U = ∑ i ∈ s, (f i).over U :=
  (overFunctor 𝕜 U).map_sum f s

@[simp] theorem real_over (f : X ⟶ Y) : (f.over U).real = f.real.over U := rfl

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
