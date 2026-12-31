module

public import OAI.NumberTheory.Langlands.EN.Pixels
public import OAI.NumberTheory.Langlands.EN.EntropyPull
public import OAI.NumberTheory.Langlands.EN.Geo.Sub

/-!
# Smooth sections in the ambient geometry

In the ambient geometry, only for some sections do we have
continuous evaluation. In subgeometries of interest, all regular
sections are smooth.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab MeasureTheory

variable {K L : LabelKit} {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]

structure PixelAmbient (G : Geo K) (μ : Measure Ω) (H : Ω → Geo K)
    extends PixelMap G μ H where
  Smooth {A} : State G A → Prop
  smooth_push {A B} (e : Gate A B) {x} : Smooth x → Smooth (push e x)
  smooth_tens {A B} {x : State G A} {y : State G B} :
    Smooth x → Smooth y → Smooth (x ⊗ₑ y)
  continuous_dist {A} {x y : State G A} :
    Smooth x → Smooth y →
      Continuous (fun ω => dist (image x ω) (image y ω))
  image_push {A B} (e : Gate A B) {x} (hx : Smooth x) (ω) :
    image (push e x) ω = push e (image x ω)
  image_tens {A B} {x : State G A} {y : State G B}
      (hx : Smooth x) (hy : Smooth y) (ω) :
    image (x ⊗ₑ y) ω = image x ω ⊗ₑ image y ω
  image_warm {A} {x : State G A} (hx : Smooth x) (t ω) :
    image (warm x t) ω = warm (image x ω) t
  image_interp {A} {x y : State G A} (hx : Smooth x) (hy : Smooth y) (t ω) :
    image (interp x y t) ω = interp (image x ω) (image y ω) t

namespace PixelAmbient

variable {G : Geo K} {μ : Measure Ω} {H : Ω → Geo K}
    (P : PixelAmbient G μ H)

def pull (F : KitFun L K) :
    PixelAmbient (G.pull F) μ (fun ω => (H ω).pull F) where
  image x := P.image (repeated x)
  rate_eq ω := funext fun A => congrFun (P.rate_eq ω) (F A)
  image_zero A := P.image_zero (F A)
  integrable_dist_sq x y := P.integrable_dist_sq (repeated x) (repeated y)
  integral_dist_sq x y := P.integral_dist_sq (repeated x) (repeated y)
  ae_push e x := P.ae_push (F.gate e) (repeated x)
  ae_tens {A B} x y := by
    rw [repeated_tens]
    filter_upwards [P.ae_push (F.mul A B) (repeated x ⊗ₑ repeated y),
      P.ae_tens (repeated x) (repeated y)] with ω h k
    rw [h, k]
    rfl
  ae_warm x := P.ae_warm (repeated x)
  ae_interp x y := P.ae_interp (repeated x) (repeated y)
  Smooth x := P.Smooth (repeated x)
  smooth_push {_ _} e {_} h := P.smooth_push (F.gate e) h
  smooth_tens {A B _ _} h k := P.smooth_push (F.mul A B) (P.smooth_tens h k)
  continuous_dist h k := P.continuous_dist h k
  image_push {_ _} e {_} h := P.image_push (F.gate e) h
  image_tens h k ω := by
    rw [repeated_tens, P.image_push _ (P.smooth_tens h k), P.image_tens h k]
    rfl
  image_warm h := P.image_warm h
  image_interp h k := P.image_interp h k

def sub (S : G.Sub) (hs : ∀ ⦃A⦄ {x : State S.geo A},
    P.Reg (S.incl x) → P.Smooth (S.incl x)) :
    Pixels S.geo μ H where
  image x := P.image (S.incl x)
  rate_eq := P.rate_eq
  image_zero := P.image_zero
  integrable_dist_sq x y := P.integrable_dist_sq (S.incl x) (S.incl y)
  integral_dist_sq x y := P.integral_dist_sq (S.incl x) (S.incl y)
  ae_push e x := P.ae_push e (S.incl x)
  ae_tens x y := P.ae_tens (S.incl x) (S.incl y)
  ae_warm x := P.ae_warm (S.incl x)
  ae_interp x y t := by
    rw [show S.incl (interp x y t) = _ from S.embed.map_interp x y t]
    exact P.ae_interp (S.incl x) (S.incl y) t
  continuous_dist h k := P.continuous_dist (hs h) (hs k)
  image_push {_ _} e {_} h := P.image_push e (hs h)
  image_tens h k := P.image_tens (hs h) (hs k)
  image_warm h := P.image_warm (hs h)
  image_interp {_ x y} h k t ω := by
    rw [show S.incl (interp x y t) = _ from S.embed.map_interp x y t]
    exact P.image_interp (hs h) (hs k) t ω

end PixelAmbient
end OAI.NumberTheory.Langlands.EN
