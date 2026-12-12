module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.VisibleFlag

/-!
# Seam for expression bookkeeping
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace PowerFrame
open Availability

open OrderBound Op

variable [M : World] [Arith M] [BandRules M] [AutWorld M]
variable {X : InternalSystem} {H : Hall'}

/-- Tablet pen reads the connection. -/
def Reads (F : CField) (y : X.Place) (e : ★ TensorExpr) [Finite (IxOf X e)]
    (p : JetAction F (IxOf X e → F)) : Prop :=
  ∀ {A}, TensorConnection (inc F) X e y A →
    ∀ D z, p.X D z = covK A D z

/-- Charge pays availability and book costs at a given lab rate,
allowing an extra +1 in the cost (framework padding). -/
def Paid (X : InternalSystem) (c : ℕ) (cost : ★ ℕ) (L : ℕ) : Prop :=
  ☆(X.X.bud * cost) ≤ (L : ★ ℕ) ∧ c * cost ≤ (L : ★ ℕ)

/-- A gem with pen and costs. -/
structure Token (F : CField) (y : X.Place) (k : ★ ℝ) (P : PRoot X) (c L : ℕ) where
  e : ★ TensorExpr
  [finite : Finite (IxOf X e)]
  z : IxOf X e → F
  v : Z X e
  gem : FieldDatum k P e z v
  pen : JetAction F (IxOf X e → F)
  reads : Reads F y e pen
  cost (i) : Holds (Cost k L) (zReal (asVec ℤ (IxOf X e) v i))
  paid : Paid X c ☆(Period.cost e + 1) L

attribute [instance] Token.finite

def Stays (f : Pass' H X) (e : ★ TensorExpr) [Finite (IxOf X e)] (v : Z X e) : Prop :=
  ∀ g, (rider f g e).val *ᵥ (stone ∘ asVec ℤ (IxOf X e) v) =
    stone ∘ asVec ℤ (IxOf X e) v

structure Room (F : CField) (f : Pass' H X) (k : ★ ℝ) (G : GSpace X) (y : X.Place)
    (P : PRoot X) (c : ℕ) : Prop where
  nib {e} [Finite (IxOf X e)] : FinStock e → ∃ p, Reads F y e p
  /-- Pay power costs linearly in m. Spot h coordinates growth. -/
  raise {e} [Finite (IxOf X e)] {s : IxOf X e → F} {v h A} :
    TensorConnection (inc F) X e y A →
    FieldDatum k P e s v → Expect G e v h →
    ∃ B, ∀ m, 0 < m →
      ∃ W : Token F y k P c (B*m),
        Lower G W.e W.v ((m+1)^h) ∧
        ∀ D, covK A D s = 0 → W.pen.X D W.z = 0
  /-- Augment invariant with exists_legendre constants. -/
  attach {e} [Finite (IxOf X e)] {t : IxOf X e → F} {w A} :
    TensorConnection (inc F) X e y A →
    FieldDatum k P e t w → ☆(MumfordTate.FixesTensor G e w) →
    ∀ {C : Set F}, C.Finite → (∀ z ∈ C, FieldCondition k z) →
      ∃ B, ∃ Y : Token F y k P c B,
        Stays f Y.e Y.v ∧
        ∀ D, Y.pen.X D Y.z = 0 → covK A D t = 0 ∧ ∀ z ∈ C, D z = 0
  /-- Lay out template slots. -/
  draft {u v L} (W : Token F y k P c u) (Y : Token F y k P c v) :
    u ≤ L → v ≤ L → ∀ h,
    ∃ (t : ★ TensorExpr) (_ : Finite (IxOf X t))
      (J : Type) (_ : DecidableEq J) (_ : Fintype J) (_ : FrameIx J)
      (e : Layout (IxOf X t) J (IxOf X W.e) (IxOf X Y.e)),
      FinStock t ∧ h ≤ Fintype.card J ∧
      ☆(X.X.bud * Period.cost t) ≤ (L : ★ ℕ) ∧ c * ☆(Period.cost t) ≤ (L : ★ ℕ) ∧
      center P t = slotData e (center P W.e) (center P Y.e) ∧
      (∀ a, rider f a t = slotData e (rider f a W.e) (rider f a Y.e)) ∧
      ∀ A, TensorConnection (inc F) X t y A → ∀ D, compatible e W.pen Y.pen D (covK A D)

variable {F : CField} {f : Pass' H X} {k : ★ ℝ} {G : GSpace X}
  {y : X.Place} {P : PRoot X} {c : ℕ}

theorem Room.image (r : Room F f k G y P c) (s : FieldPoint F f k G y P)
    {u v L} (W : Token F y k P c u) (Y : Token F y k P c v)
    (hu : u ≤ L) (hv : v ≤ L) (stable : Stays f Y.e Y.v) {q}
    (low : Lower G W.e W.v q)
    {Z : Type} [AddCommGroup Z] [Module F Z] (σ : Dir F →ₗ[F] Z)
    (ok : ∀ D, σ D = 0 → W.pen.X D W.z = 0)
    (n : ℕ) :
    Image F f k G y P c L n ((n+1)^exponent Y.pen Y.z σ) q := by
  have : Giant k := ⟨s.huge⟩
  have := s.finite
  obtain ⟨h,pick⟩ := burning W.pen Y.pen W.z Y.z σ ok n
  obtain ⟨t,_,J,_,_,_,e,stock,count,bud,cost,C,R,D⟩ := r.draft W Y hu hv h
  obtain ⟨S,fits,full,lit,griff⟩ := pick count e L
  refine ⟨t,W.e,inferInstance,inferInstance,J,J × IxOf X Y.e,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,S,
    valve e (asVec ℤ (IxOf X Y.e) Y.v),W.v,
    ⟨stock,bud,cost,fits,full,fun A a d => griff d _ (D _ a d)⟩,
    W.gem.stock, W.gem.cheap, low, ?_, ?_⟩
  · rw [flash,C]
    exact lit.glass (good_of_fits fits) (inc F) (k := k) s.soft
      (s.softCenter _ W.gem.stock) (s.softCenter _ Y.gem.stock)
      W.gem.comparison Y.gem.comparison
      (fun i => Cost.mono (W.cost i) (Nat.cast_le.mpr hu))
      (fun i => Cost.mono (Y.cost i) (Nat.cast_le.mpr hv))
  · intro a
    rw [R]
    exact shifts e _ _ (stable a)

def Rooms (M : World) [Arith M] [BandRules M] [AutWorld M] : Prop :=
  ∀ {X : InternalSystem} {H : Hall'} {f : Pass' H X} {F k G y P},
    FieldPoint F f k G y P → ∀ c, Room F f k G y P c

theorem Rooms.refraction (r : Rooms M) : TransverseEstimate M := by
  intro X H f F k G y P sun c rule orb e _ s t v w h gs gt expect keep C cf dust A dot
  have room := r sun c
  obtain ⟨δ,b,pos,l,u,box⟩ := sun.mail
  obtain ⟨p,reads⟩ := room.nib gs.stock
  let σ := p.write s
  obtain ⟨B,Y,stable,zero⟩ := room.attach dot gt keep cf dust
  obtain ⟨E,raise⟩ := room.raise dot gs expect
  have le : h ≤ exponent Y.pen Y.z σ := by
    refine rate (C := max B E) l u ?_
    intro m n _ mp
    obtain ⟨W,low,ok⟩ := raise m mp
    refine box.pay sun.good sun.huge pos sun.pay
      (room.image sun W Y (Nat.mul_le_mul_right _ (le_max_right ..))
        ((le_max_left ..).trans (Nat.le_mul_of_pos_right _ mp)) stable low σ
        (fun D hz => ok D ((reads dot D s).symm.trans hz)) n) orb rule

  let U := (Y.pen.write Y.z).ker.map σ
  obtain ⟨d,ld⟩ := exists_linearIndependent_of_le_finrank
    (show h ≤ Module.finrank F U from le)
  choose D hz eq using (show ∀ i, ∃ D, Y.pen.X D Y.z = 0 ∧ σ D = d i from fun i => (d i).property)
  refine ⟨D,fun i => (zero _ (hz i)).1, fun i => (zero _ (hz i)).2, ?_⟩
  rw [show (fun i => covK A (D i) s) = U.subtype ∘ d from
    funext fun i => (reads dot _ _).symm.trans (eq i)]
  exact ld.map' U.subtype U.ker_subtype

end PowerFrame
end OAI.AlgebraicGeometry.ZilberPink.Jet
