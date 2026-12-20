module
public import OAI.NumberTheory.RankCircuits.Rectangle.Pages

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params)

/-- Cap strictly between `basic` and `bigger`. -/
def loft := (z.basic.mid z.bigger).v

/-- Cap strictly between `basic` and loft. -/
def ledge := (z.basic.mid (z.basic.mid z.bigger)).v

/-- Plus-slot range: allows low frequencies. -/
@[internal] def Extra (s : Slot) :=
  s.t ≤ z.loft ∧ s.a⁻¹ ≤ z.bar^2 ∧ s.b ≤ z.slotCap

end Params

/-- Extra cold laws for plus slots. Limited evaluation laws even outside live range; no radial/branch
laws required beyond live slots. -/
class PlusPage (z : Plates true) : Prop where
  plus_ev_self {s} : z.Extra s → z.ev s s.mu = Hom.id (z.X s)
  plus_ev_one {s x y} : z.Extra s → z.Pass x y 1 →
    (z.ev s y).comp (z.vx x y 1) = z.ev s x
  plus_res {s t x} : z.Extra s → t ≤ s → z.Width x →
    (z.res s t).comp (z.ev s x) = z.ev t x

namespace Plates
export PlusPage (plus_ev_self plus_ev_one plus_res)

/-- Reduction of a cold subobject of sections. -/
def onDouble {plain} (z : Plates plain) (p : HPrime) {x} (U : (z.V x).Sub) :
    (z.V₂ x p).Sub := (z.V₂ x p).hull (z.red₂ p U.zone)

/-- Like `onDouble` but read in the middle window. -/
def onMiddle {plain} (z : Plates plain) (p : HPrime) {x} (U : (z.V x).Sub) :
    (z.Vy x p).Sub := (z.slice x p).image
      ((z.film x p).inc.preimage (z.onDouble p U))

@[legal] theorem legal_onMiddle {plain} (z : Plates plain) :
    Legal (@onMiddle plain z) := by unfold onMiddle onDouble; legal

end Plates

structure Air (z : Plates true) where
  /-- Local action on double-bar slot vessels; used at the canonical order only. -/
  fly₂ (s : Slot) (p : HPrime) (A : z.localMat p) : z.Y₂ s p ⟶ₕ z.Y₂ s p
  legal_fly₂ : Legal fly₂

attribute [legal] Air.legal_fly₂

/-- Extras on raw station: plus-slot hot reading rule for reduced cold
kernel, and lattice actions on the double bar over live slots. -/
structure AirPage {z : Plates true} (a : Air z) : Prop where
  aux_spec {s p x y h} :
    z.Extra s → z.Has p → x = s.t * p.log → 0 ≤ y → 0 ≤ h →
    h ≤ z.bar → z.G.res (y + h*s.b) < z.G.res x → y ≤ x →
    ((z.arc p y s.a s.b).comp (z.cut p x y)).image
        (z.onMiddle p (z.ev s x).ker) ≤ (z.Vy y p).rollIm (z.G.res h)

  fly₂_one {s p} :
    z.Live s → z.Has p →
    a.fly₂ s p 1 = Hom.id _

  fly₂_add {s p A B} :
    z.Live s → z.Has p →
    z.Flies s p .canon .canon A → z.Flies s p .canon .canon B →
    a.fly₂ s p (A+B) = a.fly₂ s p A + a.fly₂ s p B

  fly₂_mul {s p A B} :
    z.Live s → z.Has p →
    z.Flies s p .canon .canon A → z.Flies s p .canon .canon B →
    a.fly₂ s p (A*B) = (a.fly₂ s p A).comp (a.fly₂ s p B)

  fly₂_res {s t p A} :
    z.Live s → z.Has p → t ≤ s → z.Flies s p .canon .canon A →
    (z.res₂ s t p).comp (a.fly₂ s p A) = (a.fly₂ t p A).comp (z.res₂ s t p)

  fly₂_mask {s p} :
    z.Live s → z.Has p → ∀ U f, (a.fly₂ s p (z.mask f)).image U ≤ U

  pour_fly {s p q m n A} :
    z.Live s → z.Has p → z.Seat q → z.Valid m → z.Valid n →
    z.Flies s p .canon .canon A → z.Flies s p m n A →
    Mounts (a.fly₂ s p A) (z.fly s p m n A) (z.pour s p q m) (z.pour s p q n)

  fly₂_ver {s p A} :
    z.Live s → z.Has p → z.OK A →
    a.fly₂ s p (z.atPrime p (z.vert A)) = z.ver₂ s p A

  emit₂_MM {s p x y A} :
    z.Live s → z.Has p → z.Wide x → z.Wide y →
    z.CheapB A → z.FliesB s p .canon .canon A →
    ((z.ey₂ s p x).prod (z.ey₂ s p y)).image
      ((z.V₂ x p ×ₕ z.V₂ y p).hull (z.red₂ p (z.MM s x y A))) ≤
        (a.fly₂ s p (z.atPrime p A)).graph

end OAI.NumberTheory.RankCircuits.Square
