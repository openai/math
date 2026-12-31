module

public import OAI.NumberTheory.Langlands.AdeleBasic
public import OAI.NumberTheory.Langlands.Place.Map

/-!
# Functoriality of adeles and ideles
-/

public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field M] [NumberField M]
  (g : L →+* M) (f : K →+* L)

theorem Place.tendsto_restrict : Tendsto (fun w : Place L => w.restrict f) cofinite cofinite :=
  .cofinite_of_finite_preimage_singleton (Place.finite_fiber f)

namespace Adele

private theorem mapsTo_ring (w : Place L) :
    Set.MapsTo (Place.map (w := w) f rfl) (w.restrict f).ring w.ring :=
  fun _ => (Place.map_mem_ring _ _ _).mpr

/-- Base change on adeles. -/
def map : Adele K →+* Adele L :=
  RestrictedProduct.mapAlongRingHom Place.Comp Place.Comp
    (B₁ := Place.ring) (B₂ := Place.ring)
    _ (Place.tendsto_restrict f) (fun _ => Place.map f rfl)
    (Eventually.of_forall (mapsTo_ring f))

theorem map_apply {w : Place L} {v : Place K} (h : w.restrict f = v) (x : Adele K) :
    map f x w = Place.map f h (x v) := by
  subst v
  rfl

@[fun_prop] theorem continuous_map : Continuous (map f) :=
  RestrictedProduct.mapAlong_continuous Place.Comp Place.Comp _
    (Place.tendsto_restrict f) (fun _ => Place.map f rfl)
    (Eventually.of_forall (mapsTo_ring f)) (fun _ => Place.continuous_map f rfl)

@[simp] theorem map_algebraMap (x : K) :
    map f (algebraMap K _ x) = algebraMap L _ (f x) :=
  DFunLike.ext _ _ fun w => Place.map_algebraMap (w := w) f rfl x

@[simp] theorem map_id (x : Adele K) : map (RingHom.id K) x = x := by
  refine DFunLike.ext _ _ fun v => ?_
  rw [map_apply _ v.restrict_id, Place.map_id]
  rfl

theorem map_comp (x : Adele K) : map (g.comp f) x = map g (map f x) := by
  refine DFunLike.ext _ _ fun z => ?_
  rw [map_apply _ (z.restrict_comp g f), Place.map_comp f rfl g rfl, map_apply g rfl,
    map_apply f rfl, RingHom.comp_apply]

theorem map_injective : Function.Injective (map f) := by
  intro x y h
  refine DFunLike.ext _ _ fun v => ?_
  obtain ⟨w, rfl⟩ := Place.restrict_surjective f v
  have e := DFunLike.congr_fun h w
  rw [map_apply f rfl, map_apply f rfl] at e
  exact (Place.map (w := w) f rfl).injective e

end Adele

namespace Idele

/-- Base change on ideles. -/
def map : Idele K →ₜ* Idele L where
  __ := Units.map (Adele.map f).toMonoidHom
  continuous_toFun := Units.continuous_map (Adele.continuous_map f)

@[simp] theorem map_val (x : Idele K) : (map f x).val = Adele.map f x.val := by rfl

theorem map_apply {w : Place L} {v : Place K} (h : w.restrict f = v) (x : Idele K) :
    map f x w = Units.map (Place.map f h).toMonoidHom (x v) := by
  subst v
  rfl

@[simp] theorem map_principal (x : Kˣ) :
    map f (principal K x) = principal L (Units.map f.toMonoidHom x) :=
  Units.ext (Adele.map_algebraMap f _)

@[simp] theorem map_id (x : Idele K) : map (RingHom.id K) x = x :=
  Units.ext (Adele.map_id _)

theorem map_comp (x : Idele K) : map (g.comp f) x = map g (map f x) :=
  Units.ext (Adele.map_comp g f _)

theorem map_injective : Function.Injective (map f) :=
  fun _ _ h => Units.ext (Adele.map_injective f (congrArg Units.val h))

end Idele

namespace IdeleClass

/-- Base change on idele classes. -/
def map : IdeleClass K →ₜ* IdeleClass L :=
  lift ((mk L).comp (Idele.map f)) (by simp)

theorem map_mk (x : Idele K) :
    map f (mk K x) = mk L (Idele.map f x) := by rfl

@[simp] theorem map_id (x : IdeleClass K) : map (RingHom.id K) x = x := by
  obtain ⟨x, rfl⟩ := mk_surjective K x
  rw [map_mk, Idele.map_id]

theorem map_comp (x : IdeleClass K) :
    map (g.comp f) x = map g (map f x) := by
  obtain ⟨x, rfl⟩ := mk_surjective K x
  rw [map_mk, map_mk, map_mk, Idele.map_comp]

end IdeleClass

end OAI.NumberTheory.Langlands
