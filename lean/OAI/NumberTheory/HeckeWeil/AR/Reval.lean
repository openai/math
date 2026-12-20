module

public import OAI.NumberTheory.HeckeWeil.AR.Bnd

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

universe u

/-- Completion of a pooled lattice in the new valuation. -/
structure RevalKit {X : Type u} [ShiftLat X] (v : Val X) where
  Y : Type u
  [bt : BT Y]
  map : X → Y
  zero : map 0 = 0
  shift (x t) : map (AR.shift x t) = AR.shift (map x) t
  len (x) : AR.len (map x) = v x
  inf (x y) : map (x ⊓ y) = map x ⊓ map y
  sup (x y) : map (x ⊔ y) = map x ⊔ map y
  dense : DenseRange map

attribute [instance] RevalKit.bt

/-- Existence of completion kit for a shift-compatible revaluation. -/
class RevalAPI : Prop where
  exists_reval {X : Type u} [ShiftLat X] (cap : ∀ x : X, Capped x) (v : Val X)
      (hv : v 0 = 0) (r : ℝ) (hs : ∀ x t, v (shift x t) = v x + r * t) :
    Nonempty (RevalKit v)

export RevalAPI (exists_reval)

lemma reval_bnd [RevalAPI.{u}] {X : Type u} [ShiftLat X] (v : Val (Bnd X))
    (hv : v 0 = 0) (r : ℝ) (hs : ∀ x t, v (shift x t) = v x + r * t) :
    Nonempty (RevalKit v) :=
  exists_reval (fun x => Region.capped_val.mp (Bnd.capped x)) v hv r hs

end OAI.NumberTheory.HeckeWeil.AR
