module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Price

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace Music

open Module

variable {R S : Type} [CommRing R] [CommRing S] {I J : Tracks}
  {M : Music R I} {N : Music R J} {M' : Music S I} {N' : Music S J}

/-- Pairing of total degree 2. -/
structure Beat (M : Music R I) (N : Music R J) where
  low : M.C.X0 →ₗ[R] N.C.X2 →ₗ[R] R
  mid : M.C.X1 →ₗ[R] N.C.X1 →ₗ[R] R
  high : M.C.X2 →ₗ[R] N.C.X0 →ₗ[R] R
  low_diff x y : mid (M.C.d0 x) y + low x (N.C.d1 y) = 0
  high_diff x y : high (M.C.d1 x) y = mid x (N.C.d0 y)

namespace Beat

variable (b : Beat M N)

/-- Pairing nondegenerate on cohomology, formulated on representatives.
Just the sides needed by the determinant argument. -/
structure Perfect : Prop where
  low_left x : M.C.d0 x = 0 → (∀ y, b.low x y = 0) → x = 0
  low_right y : (∀ x, M.C.d0 x = 0 → b.low x y = 0) → ∃ t, N.C.d1 t = y
  mid_left x : M.C.d1 x = 0 → (∀ y, N.C.d1 y = 0 → b.mid x y = 0) → ∃ t, M.C.d0 t = x
  high_right y : N.C.d0 y = 0 → (∀ x, b.high x y = 0) → y = 0

structure Specializes (b' : Beat M' N') {σ : R →+* S} (f : Map σ M M') (g : Map σ N N') : Prop where
  low x y : b'.low (f.m.f0 x) (g.m.f2 y) = σ (b.low x y)
  mid x y : b'.mid (f.m.f1 x) (g.m.f1 y) = σ (b.mid x y)
  high x y : b'.high (f.m.f2 x) (g.m.f0 y) = σ (b.high x y)

def h1 (x : M.C.H1) (y : N.C.H1) : R :=
  b.mid (M.C.q1_surjective x).choose (N.C.q1_surjective y).choose

lemma h1_repr (z : M.C.Z) (w : N.C.Z) :
    b.h1 (M.C.q1 z) (N.C.q1 w) = b.mid z w := by
  suffices ∀ z' w', M.C.q1 z' = M.C.q1 z → N.C.q1 w' = N.C.q1 w → b.mid z' w' = b.mid z w by
    exact this _ _ (M.C.q1_surjective _).choose_spec (N.C.q1_surjective _).choose_spec
  intro z' w' hz hw
  obtain ⟨x,hx⟩ := (M.C.q1_eq_zero (x := z' - z)).mp (by rw [map_sub,hz,sub_self])
  obtain ⟨y,hy⟩ := (N.C.q1_eq_zero (x := w' - w)).mp (by rw [map_sub,hw,sub_self])
  trans b.mid z w'
  · have h := b.low_diff x w'
    rwa [show N.C.d1 _ = 0 from w'.prop, map_zero, add_zero, hx, Submodule.coe_sub,
      map_sub, LinearMap.sub_apply, sub_eq_zero] at h
  · apply sub_eq_zero.mp
    rw [← map_sub, ← Submodule.coe_sub, ← hy, ← b.high_diff, show M.C.d1 _ = 0 from z.prop]
    simp

/-- A scalar computing determinant pairing in all pure specializations. -/
def Measures (ι : Type) [Fintype ι] [DecidableEq ι] (u : R) : Prop :=
  ∀ {S : Type} [Field S] {σ : R →+* S} {M' : Music S I} {N' : Music S J}
    (b' : Beat M' N') (f : Map σ M M') (g : Map σ N N'),
    b.Specializes b' f g → M'.C.Pure → N'.C.Pure →
    ∀ (x : Basis ι S M'.C.H1) (y : Basis ι S N'.C.H1),
    σ u * M'.rawCost x * N'.rawCost y =
      (Matrix.of (fun i j => b'.h1 (x i) (y j))).det

end Beat
end Music
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
