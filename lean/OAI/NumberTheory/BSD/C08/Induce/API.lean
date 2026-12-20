module

public import OAI.NumberTheory.BSD.C08.Induce.Key
public import OAI.NumberTheory.BSD.C08.Induce.Stable
public import OAI.NumberTheory.BSD.C08.Induce.Envelope
public import OAI.NumberTheory.BSD.C04.BDiag.Tensor
public import OAI.NumberTheory.BSD.Cat.TensPi
public import OAI.NumberTheory.BSD.C07.Cross.Spec
public import OAI.NumberTheory.BSD.C08.Sections.Defs

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR MeasureTheory

namespace OAI.NumberTheory.BSD
open AC

variable {A : AC}

namespace AC.Bundle

/-- Alternative integral model. -/
structure Retie (C : A.Bundle) where
  obj : A.C.Obj
  link : A.η.Link obj C.fiber
  free : A.Free obj

@[expose, implicit_reducible]
def Retie.bundle {C : A.Bundle} (d : C.Retie) : A.Bundle :=
  ⟨d.obj, C.fiber, d.link, d.free⟩

end AC.Bundle

variable [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
  {x : RDiag A pr} {G : PhaseGroup}

namespace Masks
variable (M : Masks x G) (R : Rot V G)

def tapeLift (w : ℝ) (C : A.Bundle) (Y : C.Cut) :
    (x.tape w ⊗ᵦ C).Cut :=
  M.kernel.Γ R w C Y

theorem tapeLift_def (w : ℝ) (C : A.Bundle) (Y : C.Cut) :
    M.tapeLift R w C Y = M.kernel.Γ R w C Y := by rw [tapeLift]

/-- Evaluation image. -/
@[expose] def played (B : Box) (C : A.Bundle) (Y : C.Cut) (w : ℝ) :
    (x.slot B w ⊗ᵦ C).Cut :=
  ((x.rten C).eval B w).fiber.map (M.tapeLift R w C Y)

def hat (B : Box) (w : ℝ) (C : A.Bundle) (Y : C.Cut) :
    (x.slot B w ⊗ᵦ C).Cut :=
  ((x.rten C).slotRad B).envelope (M.played R B C Y) w

theorem hat_def (B : Box) (w : ℝ) (C : A.Bundle) (Y : C.Cut) :
    M.hat R B w C Y =
      ((x.rten C).slotRad B).envelope (M.played R B C Y) w := by rw [hat]

@[expose] def liftRF (C : A.Bundle) (Y : C.Cut) (v : RV) :
    ((x.rten C).obj v).Cut :=
  match v with
  | ⟨none, w⟩ => M.tapeLift R w C Y
  | ⟨some B, w⟩ => M.hat R B w C Y

@[expose] def liftBag (B : Box) (K : SlotKey G) (w : ℝ) (C : A.Bundle) (Y : C.Cut) :
    (M.bag B K w ⊗ᵦ C).Cut :=
  match K with
  | .full => M.hat R B w C Y
  | .part P =>
    (M.bagProj B (.part P) w ⊗ₕᵦ C.id).fiber.map (M.hat R B w C Y)

theorem map_hat (B : Box) (K : SlotKey G) (w : ℝ) (C : A.Bundle) (Y : C.Cut) :
    (M.bagProj B K w ⊗ₕᵦ C.id).fiber.map (M.hat R B w C Y) =
      M.liftBag R B K w C Y := by
  cases K with
  | full =>
    change ((x.slot B w).id ⊗ₕᵦ C.id).fiber.map _ = M.hat ..
    rw [Bundle.id_tens_id, Bundle.id_fiber, Obj.Hom.id_map]
  | part => rfl

/-- Lifting through one key (in particular through a whole box).

`proj_sat` complements the definitional projection rule `map_hat`.
`retie` compares degrees when using the same generic cuts in an alternate
bundle structure on the spectator (only an upper bound).
The PP laws work for operations on cuts in neutral ambient bundles. -/
structure BagLiftLaw (B : Box) (K : SlotKey G) : Prop where
  bag_rank (w : ℝ) : (M.bag B K w).rank = x.rho * (K.profile B).mass
  bag_mass (w v : ℝ) :
    (M.bag B K v).mass =
      (M.bag B K w).mass + (v - w) * (x.rho * (K.profile B).comass)
  good {C Y} (hy : R.Code C Y) (w : ℝ) :
    (M.bag B K w ⊗ᵦ C).Good (M.liftBag R B K w C Y)
  length {C Y} (hy : R.Code C Y) (w : ℝ) :
    len (M.liftBag R B K w C Y) = (M.bag B K w).rank * len Y
  price {C Y} (hy : R.Code C Y) (w : ℝ) :
    (M.bag B K w ⊗ᵦ C).price (M.liftBag R B K w C Y) =
      len Y * (M.bag B K w).mass + C.price Y * (x.rho * (K.profile B).comass)
  retie {C Y} (hy : R.Code C Y) (d : C.Retie) (ψ : Z G → ℝ)
      (hc : ContinuousOn ψ (closure (B.band.zone G)))
      (bound : ∀ z ∈ closure (B.band.zone G), d.bundle.deg (R.tr C Y z) ≤ ↑(ψ z))
      (w : ℝ) :
    (M.bag B K w ⊗ᵦ d.bundle).deg (M.liftBag R B K w C Y) ≤
      ↑(len Y * (M.bag B K w).mass +
        x.rho * ∫ z, ψ z ∂(LayerLaw.haar G).project (K.profile B))
  rad {C Y} (hy : R.Code C Y) (p : pr) {a b : ℝ} (h : a ≤ b) :
    (M.brad B K p h ⊗ₕᵦ C.id).fiber.map (M.liftBag R B K a C Y) = M.liftBag R B K b C Y
  proj_sat {C Y} (hy : R.Code C Y) (w : ℝ) :
    (M.bagProj B K w ⊗ₕᵦ C.id).obj.map ((x.slot B w ⊗ᵦ C).sat (M.hat R B w C Y)) =
      (M.bag B K w ⊗ᵦ C).sat (M.liftBag R B K w C Y)
  clear {C : A.Bundle} {Y} (hy : C.Clear Y) (w : ℝ) :
    M.liftBag R B K w C Y = ⊤ ⊗ₛ Y
  mono {C X Y} (hx : R.Code C X) (hy : R.Code C Y) (h : X ≤ Y) (w : ℝ) :
    M.liftBag R B K w C X ≤ M.liftBag R B K w C Y
  inf {C X Y} (hx : R.Code C X) (hy : R.Code C Y) (w : ℝ) :
    M.liftBag R B K w C (X ⊓ Y) = M.liftBag R B K w C X ⊓ M.liftBag R B K w C Y
  sup {C X Y} (hx : R.Code C X) (hy : R.Code C Y) (w : ℝ) :
    M.liftBag R B K w C (X ⊔ Y) = M.liftBag R B K w C X ⊔ M.liftBag R B K w C Y
  distance {C X Y} (hx : R.Code C X) (hy : R.Code C Y) (w : ℝ) :
    dist (M.liftBag R B K w C X) (M.liftBag R B K w C Y) =
      (M.bag B K w).rank * dist X Y
  map {C D X} (hx : R.Code C X) (f : C ⟶ᵦ D) (h : D.Neutral) (w : ℝ) :
    M.liftBag R B K w D (f.fiber.map X) =
      ((M.bag B K w).id ⊗ₕᵦ f).fiber.map (M.liftBag R B K w C X)
  comap {C D Y} (hy : R.Code D Y) (f : C ⟶ᵦ D) (h : C.Neutral) (w : ℝ) :
    M.liftBag R B K w C (f.fiber.comap Y) =
      ((M.bag B K w).id ⊗ₕᵦ f).fiber.comap (M.liftBag R B K w D Y)
  prod {C D X Y} (hx : R.Code C X) (hy : R.Code D Y) (w : ℝ) :
    M.liftBag R B K w (C ×ᵦ D) (X.prod Y) =
      (Obj.tensProd _ _ _).hom.comap ((M.liftBag R B K w C X).prod (M.liftBag R B K w D Y))
  spectator {C X} (hx : R.Code C X) {D : A.Bundle} (h : D.Neutral) (w : ℝ) :
    M.liftBag R B K w (C ⊗ᵦ D) (X ⊗ₛ ⊤) =
      (Obj.assoc _ _ _).hom.map (M.liftBag R B K w C X ⊗ₛ ⊤)

structure InductionLaw : Prop where
  bag {B : Box} {K} (hk : M.BagGood B K) : M.BagLiftLaw R B K
  full (B : Box) : M.BagLiftLaw R B .full
  good {C Y} (hy : R.Code C Y) (v : RV) :
    ((x.rten C).obj v).Good (M.liftRF R C Y v)
  mono {C X Y} (hx : R.Code C X) (hy : R.Code C Y) (h : X ≤ Y) (v : RV) :
    M.liftRF R C X v ≤ M.liftRF R C Y v
  natural {C Y} (hy : R.Code C Y) {a b} (e : REdge pr a b) :
    ((x.rten C).map e).fiber.map (M.liftRF R C Y a) ≤ M.liftRF R C Y b
  morphism {x' : RDiag A pr} {N : Masks x' G} (hn : N.Good R) (hn' : x'.Full V)
      {f : x ⟶ᴰ x'} (hf : M.Respects N f) {C Y} (hy : R.Code C Y) (v : RV) :
    ((f.rten C.id).app v).fiber.map (M.liftRF R C Y v) ≤ N.liftRF R C Y v
  tape_clear {C Y} (hy : R.Code C Y) (w : ℝ) :
    (x.tape w ⊗ᵦ C).Clear (M.tapeLift R w C Y)
  tape_length {C Y} (hy : R.Code C Y) (w : ℝ) :
    len (M.tapeLift R w C Y) = x.rho * C.D.callOn Y (-w)
  eval_length {C Y} (hy : R.Code C Y) (B : Box) (w : ℝ) :
    len (((x.rten C).eval B w).fiber.map (M.tapeLift R w C Y)) =
      x.rho * (C.D.callOn Y (-w) - C.D.callOn Y (-(w - B.m)))
  tape_rad {C Y} (hy : R.Code C Y) (p : pr) {a b : ℝ} (h : a ≤ b) :
    ((x.rten C).trad p h).fiber.comap (M.tapeLift R b C Y) = M.tapeLift R a C Y
  res {C Y} (hy : R.Code C Y) {B D : Box} (h : D ≤ B) (w : ℝ) :
    ((x.rten C).res h w).fiber.map (M.hat R B w C Y) = M.hat R D w C Y
  cross {C Y} (hy : R.Code C Y) (p : pr) {t : ℝ} {B D : Box}
      (hc : (x.rten C).HasCross (V.place p) t B D) (w : ℝ) :
    ((x.rten C).cross (V.place p) t B D w).map
      ((V.place p).spec t (x.slot B w ⊗ᵦ C) (M.hat R B w C Y)) =
    (V.place p).spec t (x.slot D w ⊗ᵦ C) (M.hat R D w C Y)
  stable_length {C Y} (hy : R.Code C Y) {B L} (h : M.Stable B L) (w : ℝ) :
    len (M.hat R B w C Y ⊓ (L w ⊗ₛ ⊤)) = len (L w) * len Y
  stable_price {C Y} (hy : R.Code C Y) {B L} (h : M.Stable B L) (w : ℝ) :
    (x.slot B w ⊗ᵦ C).price (M.hat R B w C Y ⊓ (L w ⊗ₛ ⊤)) =
      len Y * (x.slot B w).price (L w) + C.price Y * M.moment B w (L w)

end Masks

class InduceAPI : Prop where
  induce {A : AC} [A.Tensor] [A.Ambient] {pr} {V : PlaceEnv A pr} {x : RDiag A pr}
    {G : PhaseGroup} {R : Rot V G} [R.Rich] {M : Masks x G} (h : M.Good R) (f : x.Full V) :
    M.InductionLaw R

namespace Masks.Good
export InduceAPI (induce)
end Masks.Good

end OAI.NumberTheory.BSD
