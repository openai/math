module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Distance
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Circle
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Center
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Wire Wire.Register

open OAI.NumberTheory.Transcendence.Schanuel.CAT MeasureTheory

class RimKit (M : World) : Prop extends DistanceKit M where
  spoke_norm (w : CircleFactor) : cnorm w.z = 1
  rim_const {a : ★ Arena} {A : Wire} (x : A.Register a) : ∃ u : A.Rim a, (∀ w, u w = x) ∧ u.hub = x
  hub_caps {a : ★ Arena} {A : Wire} {t : Temp} (u : A.Rim a) : (∀ w, (u w).Caps t) → u.hub.Caps t
  hub_fee {a : ★ Arena} {A : Wire} {B : Wire} (f : Hom A B) (u : A.Rim a) (v : B.Rim a) :
    ∃ w, fee f u.hub v.hub ≤ fee f (u w) (v w)
  hub_temp {a : ★ Arena} {A : Wire} {B : Wire} (t : Temp) (u : A.Rim a) (v : B.Rim a) :
    ∃ w, temp t u.hub - temp t v.hub ≤ temp t (u w) - temp t (v w)

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

open Arena DigitWindows.PairedData in
theorem RimKit.event : ∀ᵂ M, RimKit M := by
  eventually M =>
  refine' { toDistanceKit := ‡DistanceKit.event, .. }
  all_goals transfer

  · simp
  · intro a A x
    exact ⟨.const _ x,fun _ => rfl,wCenter_const x⟩
  · intros; exact caps_wCenter _ (by assumption)
  · intro a A B f u v
    obtain ⟨w,h⟩ := exists_integral_le <|
      loop_integrable ((continuous_defect (A.tr B f)).comp (v.continuous.prodMk u.continuous))
    exact ⟨w,(defect_wCenter _ _ _).trans h⟩
  · intro a A B t u v
    have i := loop_integrable (a.continuous_length.comp u.continuous)
    have j := loop_integrable (a.continuous_length.comp v.continuous)
    obtain ⟨w,h⟩ := exists_integral_le (i.sub j)

    rw [integral_sub' i j] at h
    use w
    rw [length_wCenter,length_wCenter]
    simp only [Function.comp_apply,Pi.sub_apply] at h
    linarith only [h]

variable [M : World] [Arith M] [RimKit M] {ρ : ★ ℝ} {t : Temp}
variable {a : ★ Arena} {A B C : Wire} {x : A.Register a} {y : B.Register a}

lemma free_hub {f : Hom A B} {u : A.Rim a} {v : B.Rim a}
    (h : ∀ w, Free ρ f (u w) (v w)) : Free ρ f u.hub v.hub := by
  obtain ⟨w,l⟩ := RimKit.hub_fee f u v
  exact .of_le l (h w)

lemma live_hub {u : A.Rim a} (h : ∀ w, Live ρ t (u w)) : Live ρ t u.hub :=
  ⟨RimKit.hub_caps u fun w => (h w).caps,
    free_hub fun w => (h w).free,free_hub fun w => (h w).free_neg⟩

namespace RegisterModel
open ValuedLattice

variable {b : RegisterModel ρ a t}

def Centers (b : RegisterModel ρ a t) (X : CircleFactor → b.Obj A) (X₀ : b.Obj A) :=
  ∃ u : A.Rim a, (∀ w, b.Rep (u w) (X w)) ∧ b.Rep u.hub X₀

namespace Centers

variable {X : CircleFactor → b.Obj A} {X₀ : b.Obj A} {Y : CircleFactor → b.Obj B} {Y₀ : b.Obj B}

lemma mk {u : A.Rim a} (h : ∀ w, b.Rep (u w) (X w)) :
    b.Centers X (b.obj u.hub) :=
  ⟨u,h,b.rep_obj (live_hub fun w => (h w).live)⟩

lemma const (X : b.Obj A) : b.Centers (fun _ => X) X := by
  obtain ⟨x,h⟩ := exists_rep X
  obtain ⟨u,r,k⟩ := RimKit.rim_const x
  exact ⟨u,by simp [r,h], by simpa [k]⟩

lemma arr (hx : b.Centers X X₀) (hy : b.Centers Y Y₀) {f : Hom A B}
    (h : ∀ w, Arr f (X w) (Y w)) : Arr f X₀ Y₀ := by
  obtain ⟨u,p,c⟩ := hx
  obtain ⟨v,q,d⟩ := hy
  exact (c.arr d f).mpr (free_hub fun w => ((p w).arr (q w) f).mp (h w))

lemma le {Y : CircleFactor → b.Obj A} {Y₀ : b.Obj A}
    (hx : b.Centers X X₀) (hy : b.Centers Y Y₀)
    (h : ∀ w, X w ≤ Y w) : X₀ ≤ Y₀ := by
  rw [← arr_id]
  exact hx.arr hy (by simpa)

lemma uniq {Y₀ : b.Obj A} (hx : b.Centers X X₀) (hy : b.Centers X Y₀) : X₀ = Y₀ :=
  le_antisymm (hx.le hy (fun _ => le_rfl)) (hy.le hx (fun _ => le_rfl))

lemma rep_hub (hx : b.Centers X X₀) {u : A.Rim a}
    (h : ∀ w, b.Rep (u w) (X w)) : b.Rep u.hub X₀ :=
  ⟨live_hub fun w => (h w).live,(mk h).uniq hx⟩

lemma size_le (hx : b.Centers X X₀) (hy : b.Centers Y Y₀)
    {d : ★ ℝ} (h : ∀ w, size (X w) - size (Y w) ≤ d) :
    size X₀ - size Y₀ ≤ d := by
  obtain ⟨u,p,c⟩ := hx
  obtain ⟨v,q,k⟩ := hy
  obtain ⟨w,l⟩ := RimKit.hub_temp t u v
  apply le_trans _ (h w)
  rw [c.size,k.size,(p w).size,(q w).size,← map_sub,← map_sub]
  exact zoom_mono (b.good.huge b.huge).nonneg l

lemma size_diff (hx : b.Centers X X₀) (hy : b.Centers Y Y₀)
    {d : ★ ℝ} (h : ∀ w, size (X w) - size (Y w) = d) :
    size X₀ - size Y₀ = d := by
  refine le_antisymm (hx.size_le hy fun w => (h w).le) ?_
  rw [← neg_le_neg_iff,neg_sub]
  exact hy.size_le hx (fun w => by rw [← h w,neg_sub])

lemma size_eq (hx : b.Centers X X₀)
    {d : ★ ℝ} (h : ∀ w, size (X w) = d) : size X₀ = d := by
  simpa using hx.size_diff (const (⊥ : b.Obj A)) (d := d) (by simpa)

end Centers
end RegisterModel

end OAI.AlgebraicGeometry.ZilberPink.Grid
