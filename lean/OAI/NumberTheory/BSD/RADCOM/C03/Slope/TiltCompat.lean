module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Tilt
public import OAI.NumberTheory.ShaFiniteness.Flags.Simple
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawWasserstein
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.TensorFlag
import OAI.NumberTheory.ShaFiniteness.Flags.SimpleDensity

/-! Tilted tensor compatibility: criteria and variations. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.ShaFiniteness

variable {W : Coh} [W.Metric] {A B : W.C.Ob} {X Y : W.G.Ob}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Bundle

theorem fullOn' (ha : W.Bundle A) (he : W.η.ob A = X) : (W.D A).FullOn X.full :=
  he ▸ ha.fullOn

theorem continuous_slope_tilt (ha : W.Bundle A) (he : W.η.ob A = X) :
    Continuous (fun x : ι → X.Flag => ((W.D A).tilt x).slope) :=
  (ha.fullOn' he).continuous_slope_tilt

end Bundle

namespace TiltCompat

theorem mul' [W.TiltCompat]
    (ha : W.Bundle A) (hb : W.Bundle B) (he : W.η.ob A = X) (hf : W.η.ob B = Y)
    (x : ι → X.Flag) (y : ι → Y.Flag) :
    ((W.D (A * B)).tilt (fun i => X.tensorFlag Y (x i) (y i))).slope =
      ((W.D A).tilt x).slope * ((W.D B).tilt y).slope := by
  subst X Y
  let e := (Fintype.equivFin ι).symm
  rw [← Deg.tilt_equiv _ _ e, ← Deg.tilt_equiv _ x e, ← Deg.tilt_equiv _ y e]
  exact mul ha hb (x ∘ e) (y ∘ e)

section Cylinder
variable [W.TiltCompat] (ha : W.Bundle A) (hb : W.Bundle B)
    (he : W.η.ob A = X) (hf : W.η.ob B = Y)
include ha hb he hf

theorem left (x : ι → X.Flag) :
    ((W.D (A * B)).tilt (fun i => X.lFlag Y (x i))).slope =
      ((W.D A).tilt x).slope * W.slope B := by
  simpa only [Ob.tensorFlag_zero, Deg.tilt_zero, slope] using mul' ha hb he hf x (fun _ => 0)

theorem right (y : ι → Y.Flag) :
    ((W.D (A * B)).tilt (fun i => X.rFlag Y (y i))).slope =
      W.slope A * ((W.D B).tilt y).slope := by
  simpa only [Ob.zero_tensorFlag, Deg.tilt_zero, slope] using mul' ha hb he hf (fun _ => 0) y

theorem mixed (x : ι → X.Flag) (y : κ → Y.Flag) :
    ((W.D (A * B)).tilt (Sum.elim
      (fun i => X.lFlag Y (x i))
      (fun j => X.rFlag Y (y j)))).slope =
      ((W.D A).tilt x).slope * ((W.D B).tilt y).slope := by
  have h := mul' ha hb he hf (Sum.elim x (fun _ => 0)) (Sum.elim (fun _ => 0) y)
  simp only [Deg.tilt_sum, Deg.tilt_zero] at h
  refine Eq.trans ?_ h
  congr 2
  funext i
  cases i <;> simp

end Cylinder

omit [Fintype ι] in
private theorem mul_ext
    {P Q R : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
    {t : P → Q → R} (ct : Continuous (Function.uncurry t))
    {s : Set P} {u : Set Q} (ds : _root_.Dense s) (du : _root_.Dense u)
    {f : (ι → P) → SLaw} {g : (ι → Q) → SLaw} {k : (ι → R) → SLaw}
    (cf : Continuous f) (cg : Continuous g) (ck : Continuous k)
    (h : ∀ x y, (∀ i, x i ∈ s) → (∀ i, y i ∈ u) →
      k (fun i => t (x i) (y i)) = f x * g y) (x y) :
    k (fun i => t (x i) (y i)) = f x * g y := by
  have cl : Continuous (fun z : (ι → P) × (ι → Q) => k (fun i => t (z.1 i) (z.2 i))) := by
    refine ck.comp' (continuous_pi fun i => ?_)
    exact ct.comp₂ ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp continuous_snd)
  refine congrFun (Continuous.ext_on
    ((dense_pi Set.univ (fun _ _ => ds)).prod (dense_pi Set.univ (fun _ _ => du)))
    cl ((cf.comp' continuous_fst).mul (cg.comp' continuous_snd)) ?_) (x,y)
  exact fun _ hz => h _ _ (fun i => hz.1 i trivial) (fun i => hz.2 i trivial)

variable [W.Strict]

theorem of_dense (S : (A : W.C.Ob) → Set (W.η.ob A).Flag)
    (hd : ∀ ⦃A⦄, W.Bundle A → _root_.Dense (S A))
    (h : ∀ {A B} (_ : W.Bundle A) (_ : W.Bundle B) {n : ℕ}
      (x : Fin n → (W.η.ob A).Flag) (y : Fin n → (W.η.ob B).Flag),
      (∀ i, x i ∈ S A) → (∀ i, y i ∈ S B) →
      ((W.D (A*B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))).slope =
        ((W.D A).tilt x).slope * ((W.D B).tilt y).slope) :
    W.TiltCompat where
  mul {A B} ha hb {_} :=
    mul_ext (Ob.continuous_tensorFlag _ _) (hd ha) (hd hb)
      (ha.continuous_slope_tilt rfl) (hb.continuous_slope_tilt rfl)
      ((ha.mul hb).continuous_slope_tilt (W.η.ob_mulT A B)) (h ha hb)

theorem of_simple
    (h : ∀ {A B} (_ : W.Bundle A) (_ : W.Bundle B) {n : ℕ}
      (x : Fin n → (W.η.ob A).Flag) (y : Fin n → (W.η.ob B).Flag),
      (∀ i, Simple (x i)) → (∀ i, Simple (y i)) →
      ((W.D (A*B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))).slope =
        ((W.D A).tilt x).slope * ((W.D B).tilt y).slope) :
    W.TiltCompat :=
  of_dense _ (fun _ _ => dense_simple) h

end TiltCompat
end OAI.NumberTheory.BSD.RADCOM.Coh
