module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Venue

/-!
# Reading volumes as actual ranks

* Widths signed: if any actual width ≤0 then zero rank; otherwise all slots pay
  the literal width (`max width 0`).
* `Venue.rank` equals actual rank on any scene, normalized on active vertices.
* For y → x with profile P the imposed two-body cut before deployment is
  `diag y x P`. It is the intersection in manuscript
  `fc:alignment:vol`. Orientation: room x then y.
* A bond (deployed diagonal) agrees after reversing or changing a.e.
* A smaller mask in a spectator subproduct can be used in an edge condition
  encoded on all spectators: lift it by cylinder.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

open _root_.MeasureTheory

/-- Rectangle test from y→x. Here A is a profile on x, B on y,
v and u are testing x and y respectively. -/
def Test (P : LProfile G) (A B : Profile G) : Prop :=
  ∀ v u, 0 < A v → 0 < B u →
    A v + B u / scale (v * u⁻¹) ≤ P (v * u⁻¹)

structure Reading (s : Sample p G) : Prop where
  slot (x : Slot s) :
    x.room.Neutral ∧ 0 < x.mu ∧ x.space.rank = x.mu * x.paid
  reversal (P Q : LProfile G) :
    P.rev.mass = P.moment ∧ P.rev.rev = P ∧ (P + Q).rev = P.rev + Q.rev
  box {T U : Room R} (X : T.space.Cut) (Y : U.space.Cut) :
    X.boxPlus Y = cyl (.inl ..) X ⊔ cyl (.inr ..) Y
  empty_edge {T : Room R} (g h : Guest s T) : bond g h 0 = ⊤
  rectangles (y x : Slot s) (P : LProfile G) :
    diag y x P =
      ⨅ A, ⨅ B, ⨅ _ : Test P A B,
        (x.M.k.ker x.paid A).boxPlus (y.M.k.ker y.paid B)
  flip {T : Room R} (g h : Guest s T) (P : LProfile G) :
    bond g h P = bond h g P.rev
  ae {T : Room R} (g h : Guest s T) (P Q : LProfile G)
      (hPQ : (P : TimeGroup G → ℝ) =ᵐ[kappa G] Q) :
    bond g h P = bond g h Q
  lift {T U : Room R} (L : Trace T) (a : T.Emb U) :
    U.space.Rational (cyl a L.val)
  cyl_trans {T U V : Room R} (a : T.Emb U) (b : U.Emb V) (X : T.space.Cut) :
    cyl b (cyl a X) = cyl (a.trans b) X
  cofinite {k : KernelSource R G} {t : Sample p G} (hk : k.Good t 1)
      (hs : s.Valid 1)
      (he : ∀ᶠ q in Filter.cofinite, s.sel q ⊆ t.sel q ∧ s.h q = t.h q) :
    k.Good s 1
  scene {I : Type} [LinearOrder I] [Fintype I]
      (T : Room R) (x : I → Slot s) : Nonempty (Scene T x)
  read {I : Type} [LinearOrder I] [Fintype I] {T : Room R} (B : Venue s T I)
      (x : I → Slot s) (P : Link I → LProfile G) (sc : Scene T x) :
    B.rank x P = rk (B.eval sc.a sc.g P) / ∏ i, (x i).mu
  zero {I : Type} [LinearOrder I] [Fintype I] {T : Room R} (B : Venue s T I)
      (x : I → Slot s) (P : Link I → LProfile G) (i : I) (hi : (x i).w ≤ 0) :
    B.rank x P = 0

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
