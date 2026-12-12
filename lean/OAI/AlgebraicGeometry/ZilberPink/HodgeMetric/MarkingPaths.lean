module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Turn

/-!
# Transport along nearby-marking paths

We keep a point y on the boundary and a nearby-marking contract:
the marking in the open fiber and the ray to it from y. Tangent
transport relative to these composes. Deforming produces no movement;
changing just the marking produces the Betti displacement.
Thus also inertia at y is exactly the inverse turn.

This follows the Tangent work.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

namespace NearbyMark

open Tangent
open scoped unitInterval

structure NearbyPath (B : BoundaryPair E ι) (y : B.D.Mark) where
  x : B.U.Mark
  ray : Ray B.A
  runs : B.edge.Runs ray (B.D.loc y).toRingHom (B.U.loc x).toRingHom

variable (b : NearbyMark B)

def bird (y τ) (h : ‖Puiseux.q τ‖ ≤ 2*b.rad y) : NearbyPath B y :=
  ⟨_,_,b.runs _ _ h⟩

def nest (y) : NearbyPath B y :=
  b.bird y _ (b.bound_home y)

variable [Current] (V : ArithmeticSystem 2 B.U n) {y z z' : B.D.Mark}

def fare (a : NearbyPath B y) (d : NearbyPath B z) (p : B.D.Route (B.D.loc y) (B.D.loc z)) :
    GL n ℚ_[2] :=
  V.tr _ _ (B.edge.up a.runs d.runs p)

def fly (a d : NearbyPath B y) : GL n ℚ_[2] :=
  fare V a d (.refl _)

lemma fare_trans (a : NearbyPath B y) (d : NearbyPath B z) (e : NearbyPath B z') (p q) :
    fare V a e (p.trans q) = fare V d e q * fare V a d p := by
  unfold fare
  erw [← V.tr_trans]
  exact congrArg (V.tr _ _) (B.edge.up_trans a.runs d.runs e.runs p q)

lemma fare_split (a : NearbyPath B y) (d e : NearbyPath B z) (p) :
    fare V a e p = fly V d e * fare V a d p :=
  (Site.FPath.trans_refl p) ▸ fare_trans V a d e p (.refl _)

lemma fly_split (a d e : NearbyPath B y) : fly V a e = fly V d e * fly V a d :=
  fare_split V a d e _

lemma fly_cast (a d : NearbyPath B y) (h : B.U.loc a.x = B.U.loc d.x) (e : a.ray = d.ray) :
    fly V a d = GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) (V.shift _ _ h) := by
  unfold fly fare
  have t := B.edge.up_dock a.runs d.runs rfl h e
  rw [Hall.dock_rfl] at t
  rw [t, V.tr_dock]

lemma fly_sail (a d : NearbyPath B y) (p : Path a.x d.x) (r : I → Ray B.A)
    (h0 : r 0 = a.ray) (h1 : r 1 = d.ray)
    (hr : ∀ i, B.edge.Runs (r i) (B.D.loc y).toRingHom (B.U.loc (p i)).toRingHom)
    (hf : B.edge.Family r) :
    fly V a d = 1 := by
  have t := B.edge.up_hall_sail a.runs d.runs (.refl _) (p.map B.U.loc.continuous)
    r h0 h1 hr hf
  erw [B.D.sail_refl] at t
  unfold fly fare
  rw [t]
  exact V.tr_sail _ _ ⟦p⟧

lemma fly_bird (y τ) (h : ‖Puiseux.q τ‖ ≤ 2*b.rad y) :
    fly V (b.nest y) (b.bird y τ h) = 1 := by
  obtain ⟨p,hp⟩ := b.path_argument y _ τ (b.bound_home y) h
  exact fly_sail V _ _
    ⟨⟨fun i => b.seat y (p i),
      b.cont.comp_continuous (continuous_const.prodMk p.continuous) hp⟩,
      congrArg _ p.source, congrArg _ p.target⟩
    (fun i => b.ray y _ (hp i))
    (by simp [nest,bird,p.source])
    (by simp [bird,p.target])
    (fun _ => b.runs _ _ _)
    (b.family continuous_const p.continuous hp)

/-- Fly from the marked endpoint at the turned argument
to a shaft with the same ray but the original argument marking. -/
lemma fly_return {z : B.D.Mark} (a d : NearbyPath B y) (τ)
    (h : ‖Puiseux.q τ‖ ≤ 2*b.rad z) (k : ℤ) (ha : a.x = b.seat z (τ+k))
    (hd : d.x = b.seat z τ) (e : a.ray = d.ray) :
    fly V a d = GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) ((turn b V)^k)⁻¹ := by
  rw [fly_cast V a d (by rw [ha,hd]; exact (b.turn_loc _ _ h k).symm) e,
    ← b.turn_shift V k _ _ h, ← V.shift_symm]
  congr

theorem inertia_map (y : B.D.Mark) :
    V.tr (b.funnel.lift y) (b.funnel.lift y) (B.edge.inertia (b.funnel.runs y)) =
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) (turn b V)⁻¹ := by
  let d : NearbyPath B y := ⟨_,_,(b.nest y).runs.turn 1⟩
  change fly V (b.nest y) d = _
  let h := b.bound_home y
  let hh := b.add_turn _ _ h 1
  rw [fly_split V _ (b.bird y _ hh), b.fly_bird, mul_one,
    b.fly_return V _ _ _ h 1 rfl rfl (B.ray_turn _ _ _ _ _).symm, zpow_one]

end NearbyMark

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
