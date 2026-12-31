module

public import OAI.NumberTheory.Langlands.LMS.Subsystem
public import OAI.NumberTheory.Langlands.LMS.ResizeAPI
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.Geometry.Langlands.BTDilations
import OAI.Geometry.Langlands.Rescaled.RescaledCone
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Cones under closure and resizing
-/

public section
namespace OAI.NumberTheory.Langlands

open Geometry.Langlands Langlands

theorem _root_.OAI.NumberTheory.Langlands.Isometry.btCone_of_dilate {X Y : Type*}
    [Lattice X] [MetricSpace X] [Zero X] [CAT0 X]
    [Lattice Y] [MetricSpace Y] [Zero Y] [BTCone Y]
    {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0)
    (hle : ∀ x y, f x ≤ f y ↔ x ≤ y)
    (hd : ∀ x r, 0 ≤ r → dilate r (f x) ∈ Set.range f) : BTCone X := by
  have := hf.catCone_of_dilate h0 hd
  refine ⟨fun r x y h => ?_⟩
  rw [← hle, hf.dilate h0, hf.dilate h0]
  exact BTCone.dilate_mono r ((hle ..).mpr h)

namespace LMS

variable {C : Ac} [Tensor C] [Rows C] {S T : LMS C} {A B : Row C}

section
variable (S) [S.Cone]

theorem proj_dilate (h : A.Same B) (z : S h.sum) (r : ℝ) :
    S.proj h (dilate r z) = dilate r (S.proj h z) :=
  S.proj_naturality S h h _ _ (dilate r) (fun _ _ => dilate_sup ..)
    (fun _ _ => (S.sum_dilate ..).symm) _

theorem rest_dilate (h : A.Same B) (z : S h.sum) (r : ℝ) :
    S.rest h (dilate r z) = dilate r (S.rest h z) :=
  S.rest_naturality S h h _ (dilate r) _ (fun _ _ => dilate_inf ..)
    (fun _ _ => (S.sum_dilate ..).symm) _

end

theorem Embedding.map_dilate [S.Cone] [T.Cone] (e : S.Embedding T) (r : ℝ) (x : S A) :
    e (dilate r x) = dilate r (e x) :=
  (e.isometry A).dilate (e.map_zero A) r x

theorem Embedding.cone [T.Cone] (e : S.Embedding T)
    (hd : ∀ {A} (x : S A) r, 0 ≤ r → dilate r (e x) ∈ Set.range e.toFun) : S.Cone where
  btc A := (e.isometry A).btCone_of_dilate (e.map_zero A) (fun _ _ => e.map_le_map) hd

theorem Subsys.cone [S.Cone] (U : S.Subsys)
    (hd : ∀ ⦃A⦄ ⦃x : S A⦄, U.has x → ∀ r, 0 ≤ r → U.has (dilate r x)) : U.system.Cone :=
  U.incl.cone (fun x r hr => ⟨⟨_, hd (U.has_incl x) r hr⟩, rfl⟩)

theorem span_has_dilate [S.Cone] {P : ∀ {A}, S A → Prop} {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ ⦃A⦄ ⦃x : S A⦄, P x → (S.span P).has (dilate r x))
    {x : S A} (hx : (S.span P).has x) : (S.span P).has (dilate r x) := by
  let U := S.span P
  let V : S.Subsys := {
    has y := U.has (dilate r y)
    zero A := by rw [dilate_zero]; exact U.zero A
    shift h t := by rw [dilate_shift _ hr]; exact U.shift h _
    act h e := by rw [← S.act_dilate]; exact U.act h e
    sum hx hy h := by rw [← S.sum_dilate]; exact U.sum hx hy h
    mul hx hy := by rw [← S.mul_dilate]; exact U.mul hx hy
    sup hx hy := by rw [dilate_sup]; exact U.sup hx hy
    inf hx hy := by rw [dilate_inf]; exact U.inf hx hy
    proj h _ hx := by rw [← S.proj_dilate]; exact U.proj h hx
    rest h _ hx := by rw [← S.rest_dilate]; exact U.rest h hx
    closed A := (U.closed A).preimage (continuous_const.dilate continuous_id)
  }
  have h : U ≤ V := span_le.mpr hd
  exact h hx

namespace Resize
variable {c : ℝ}

theorem map_proj {p : S.Section} (e : Resize p c T) (h : A.Same B) (z : S h.sum) :
    e (S.proj h z) = T.proj h (e z) :=
  (S.proj_naturality T h h _ _ _ e.map_sup (e.map_sum h) z).symm

theorem map_rest {p : S.Section} (e : Resize p c T) (h : A.Same B) (z : S h.sum) :
    e (S.rest h z) = T.rest h (e z) :=
  (S.rest_naturality T h h _ _ _ e.map_inf (e.map_sum h) z).symm

variable (e : Resize (S := S) 0 c T)

private theorem isom (A) :
    Isometry (fun x : T A => (⟨e.inv x⟩ : Rescaled ⟨c, e.pos⟩ (S A))) :=
  Isometry.of_dist_eq fun x y =>
    (Rescaled.dist_eq ..).trans (by
      change c * dist (e.inv x) (e.inv y) = _
      rw [← e.dist_eq, e.apply_inv, e.apply_inv])

private theorem iz (A) : (⟨e.inv 0⟩ : Rescaled ⟨c, e.pos⟩ (S A)) = 0 := by
  rw [← e.map_center, e.inv_apply]
  rfl

include e in
theorem cone [S.Cone] : T.Cone where
  btc A := (e.isom A).btCone_of_dilate (e.iz A)
    (fun x y => Rescaled.le_def.trans (by
      change e.inv x ≤ e.inv y ↔ _
      rw [← e.le_iff, e.apply_inv, e.apply_inv]))
    (fun _ _ _ => by
      suffices ∀ z : Rescaled ⟨c, e.pos⟩ (S A), ∃ x : T A, Rescaled.mk (e.inv x) = z from this _
      exact fun z => ⟨e z.val, by rw [e.inv_apply]⟩)

theorem map_dilate [S.Cone] (x : S A) (r : ℝ) :
    e (dilate r x) = dilate r (e x) := by
  have := e.cone
  have h := congrArg Rescaled.val ((e.isom A).dilate (e.iz A) r (e x))
  rw [Rescaled.val_dilate] at h
  change e.inv (dilate ..) = dilate _ (e.inv (e _)) at h
  rw [e.inv_apply] at h
  rw [← h, e.apply_inv]

end Resize
end LMS
end OAI.NumberTheory.Langlands
