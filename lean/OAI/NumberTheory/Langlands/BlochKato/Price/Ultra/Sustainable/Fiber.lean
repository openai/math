module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Small
public import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Site

/-!
# Ultralimit coupon space
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Ultra

open Filter Topology
open scoped Classical

variable {k I J : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} {U : Ultrafilter J} {C : J → Room k s}
  {x y : ∀ j, (C j).V}

namespace Sustainable

variable (h : Sustainable U C)

abbrev Whole (U : Ultrafilter J) (C : J → Room k s) :=
  G k U.toFilter (fun j => (C j).V)

local notation "V" => Whole U C

include h in
def fiber : Submodule k V where
  carrier := {w | ∃ x, Small U C x ∧ cls k U.toFilter x = w}
  zero_mem' := ⟨_, Small.zero, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, h hx hy, map_add _ x y⟩
  smul_mem' := by
    rintro a _ ⟨x, hx, rfl⟩
    exact ⟨_, hx.smul a, map_smul _ a x⟩

theorem criterion (w : h.fiber) (hw : cls k U.toFilter x = w.val) : Small U C x := by
  obtain ⟨y, hy, e⟩ := w.property
  exact hy.congr ((cls_eq k U.toFilter).mp (e.trans hw.symm))

def unit : h.fiber := ⟨cls k U.toFilter (fun j => (C j).u), _, Small.unit, rfl⟩

def tensor0 : V →ₗ[k] V →ₗ[k] V := lift₂ U.toFilter (fun j => (C j).t)

def tensor : h.fiber →ₗ[k] h.fiber →ₗ[k] h.fiber := by
  refine LinearMap.mk₂ k (fun v w => ⟨tensor0 v w, ?_⟩) ?_ ?_ ?_ ?_
  · obtain ⟨x, hx, hvx⟩ := v.property
    obtain ⟨y, hy, hwy⟩ := w.property
    exact ⟨_, hx.tensor hy, by rw [← hvx, ← hwy, tensor0, lift₂_cls]⟩
  all_goals intros; apply Subtype.ext; simp

abbrev Spot (U : Ultrafilter J) (C : J → Room k s) (i : s) :=
  site U.toFilter (fun j => (C j).S i)

def act0 (i) : (Spot U C i).R →ₛₗ[algebraMap (o k) k] V →ₗ[k] V :=
  lift₂ U.toFilter (fun j => (C j).act i)

theorem act_cls (i) (a : ∀ j, ((C j).S i).R) (x : ∀ j, (C j).V) :
    act0 i (cls (o k) U.toFilter a) (cls k U.toFilter x) =
      cls k U.toFilter (fun j => (C j).act i (a j) (x j)) :=
  lift₂_cls _ (fun j => (C j).act i) a x

theorem act_mem (i a) {v : V} (hv : v ∈ h.fiber) : act0 i a v ∈ h.fiber := by
  obtain ⟨a, rfl⟩ := cls_surj (o k) U.toFilter a
  obtain ⟨x, hx, rfl⟩ := hv
  exact ⟨_, hx.act i a, (act_cls _ _ _).symm⟩

def act (i) : (Spot U C i).R →ₛₗ[algebraMap (o k) k] Module.End k h.fiber where
  toFun a := (act0 i a).restrict (fun _ hv => h.act_mem i a hv)
  map_add' a b := LinearMap.ext fun v => Subtype.ext
    (DFunLike.congr_fun (map_add (act0 i) a b) v.val)
  map_smul' c a := LinearMap.ext fun v => Subtype.ext
    (DFunLike.congr_fun ((act0 i).map_smulₛₗ c a) v.val)

@[instance_reducible]
def base : Base (o k) k s where
  S := Spot U C
  «V» := h.fiber
  act := h.act
  u := h.unit
  t := h.tensor
  law i a b := by
    obtain ⟨a, rfl⟩ := cls_surj (o k) U.toFilter a
    obtain ⟨b, rfl⟩ := cls_surj (o k) U.toFilter b
    rw [times_mul U.toFilter (fun j => ((C j).S i).toDraft)]
    refine LinearMap.ext fun v => Subtype.ext ?_
    change act0 i _ v.val = act0 i _ (act0 i _ v.val)
    obtain ⟨x, -, hv⟩ := v.property
    rw [← hv, act_cls, act_cls, act_cls, cls_eq]
    exact Eventually.of_forall fun j => DFunLike.congr_fun ((C j).law i (a j) (b j)) (x j)
  commute {i l} ne a b := by
    obtain ⟨a, rfl⟩ := cls_surj (o k) U.toFilter a
    obtain ⟨b, rfl⟩ := cls_surj (o k) U.toFilter b
    refine LinearMap.ext fun v => Subtype.ext ?_
    change act0 i _ (act0 l _ v.val) = act0 l _ (act0 i _ v.val)
    obtain ⟨x, -, hv⟩ := v.property
    rw [← hv, act_cls, act_cls, act_cls, act_cls, cls_eq]
    exact Eventually.of_forall fun j =>
      DFunLike.congr_fun ((C j).commute ne (a j) (b j)).eq (x j)

end Sustainable
end Ultra

end OAI.NumberTheory.Langlands.BlochKato.Price
