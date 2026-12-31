module

public import OAI.Geometry.PlaneColoring.Skeleton.OrbitTurn

/-!
# Separation by signed conservation

For a clear voice `x`, write `M(y,z)` for the mixed triple moment of `x` and two
clear voices at the same gate and eigenvalue. Call `x` atomic if `M(y,z)` is nonzero
whenever both `M(y,y)` and `M(z,z)` are nonzero.

A voice supported on one port is atomic. Conservation of mixed moments preserves
this property under transport. In the multiplicity-one case, testing with a spike at
each center shows that `x` and its across transport cannot both have nonzero values
at their centers. At least one of the two therefore has turning period dividing
five.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Skeleton

open Function Voices Voices.Side
open scoped Classical

variable (S : Skeleton)

def moment : Signal S.Port → Signal S.Port → Signal S.Port → ℚ :=
  S.board.moment (fun a b c => a * (b * c))

def Atomic (t : ℚ) (x : Signal S.Port) : Prop :=
  ∀ y z : Signal S.Port, S.board.Clear t y → S.board.Clear t z →
    y.g = x.g → z.g = x.g →
    S.moment x y y ≠ 0 → S.moment x z z ≠ 0 → S.moment x y z ≠ 0

variable {t : ℚ} {x y z : Signal S.Port} {p : S.Port}

lemma moment_spike_left (g p y z) :
    S.moment (S.spike g p) y z = S.m g plus p * (y.f p * z.f p) := by
  change ∑ᶠ q, S.m g plus q * ((if q = p then 1 else 0) * (y.f q * z.f q)) = _
  rw [finsum_eq_single _ p]
  · simp
  · intro q hq; simp [hq]

lemma moment_spike_mid (x : Signal S.Port) (p : S.Port) (z) :
    S.moment x (S.spike x.g p) z = S.m x.g plus p * (x.f p * z.f p) := by
  change ∑ᶠ q, S.m x.g plus q * (x.f q * ((if q = p then 1 else 0) * z.f q)) = _
  rw [finsum_eq_single _ p]
  · simp
  · intro q hq; simp [hq]

lemma atomic_spike (t g p) : S.Atomic t (S.spike g p) := by
  intro y z _ _ _ _
  simp only [moment_spike_left, ne_eq, mul_eq_zero, not_or]
  exact fun hy hz => ⟨hy.1, hy.2.1, hz.2.1⟩

lemma moment_R (hx : S.board.Clear t x) (hy : S.board.Clear t y) (hz : S.board.Clear t z)
    (ey : y.g = x.g) (ez : z.g = x.g) :
    S.moment (S.board.R x) (S.board.R y) (S.board.R z) = S.moment x y z :=
  hx.moment_R hy hz ey ez (zero_mul _)

lemma moment_A (hx : S.board.Clear t x) (hy : S.board.Clear t y) (hz : S.board.Clear t z)
    (ey : y.g = x.g) (ez : z.g = x.g) :
    S.moment (S.board.A t x) (S.board.A t y) (S.board.A t z) = S.moment x y z :=
  hx.moment_A hy hz ey ez (zero_mul _)

lemma atomic_R (hx : S.board.Clear t x) (ha : S.Atomic t x) :
    S.Atomic t (S.board.R x) := by
  intro y z hy hz ey ez
  have ey' : (S.board.L y).g = x.g := by simp [ey]
  have ez' : (S.board.L z).g = x.g := by simp [ez]
  have h := ha _ _ hy.left hz.left ey' ez'
  rw [← S.moment_R hx hy.left hy.left ey' ey', ← S.moment_R hx hz.left hz.left ez' ez',
      ← S.moment_R hx hy.left hz.left ey' ez', Board.R_L, Board.R_L] at h
  exact h

lemma atomic_A (hx : S.board.Clear t x) (ha : S.Atomic t x) :
    S.Atomic t (S.board.A t x) := by
  intro y z hy hz ey ez
  have ey' : (S.board.A t y).g = x.g := by simp [ey]
  have ez' : (S.board.A t z).g = x.g := by simp [ez]
  have h := ha _ _ hy.across hz.across ey' ez'
  rw [← S.moment_A hx hy.across hy.across ey' ey', ← S.moment_A hx hz.across hz.across ez' ez',
      ← S.moment_A hx hy.across hz.across ey' ez', hy.invol, hz.invol] at h
  exact h

lemma active_test (hx : S.board.Clear t x) (hc : S.Center p.base)
    (hp : x.f p ≠ 0) :
    S.moment x (S.spike x.g p) (S.spike x.g p) ≠ 0 := by
  rw [moment_spike_mid, S.m_center (S.active_ok hx hp) hc (S.active_coherent hx hp)]
  simpa [spike] using mul_ne_zero (S.sign_ne x.g p.base) hp

lemma separated (hs : S.Small) (hx : S.board.Clear t x) (ha : S.Atomic t x) :
    S.board.R^[5] x = x ∨ S.board.R^[5] (S.board.A t x) = S.board.A t x := by
  by_contra! h
  obtain ⟨p,hc,hp,_⟩ := S.turn_moved hx h.1
  obtain ⟨q,hd,hq,_⟩ := S.turn_moved hx.across h.2
  have hy := S.active_spike hs hx hc hp
  let z' := S.spike (S.board.A t x).g q
  have hz' : S.board.Clear t z' := S.active_spike hs hx.across hd hq
  let z := S.board.A t z'
  have hz : S.board.Clear t z := hz'.across
  have iz : S.board.A t z = z' := hz'.invol
  have ez : z.g = x.g := x.g.A_A
  have mz : S.moment x z z ≠ 0 := by
    rw [← S.moment_A hx hz hz ez ez, iz]
    exact S.active_test hx.across hd hq
  have hne := ha _ _ hy hz rfl ez (S.active_test hx hc hp) mz
  rw [moment_spike_mid] at hne
  have hpo := S.active_ok hx hp
  obtain ⟨r,hl,_⟩ := S.exists_link hpo (p.adj hc) (hpo.slot hc) (fun _ => rfl)
  have ht : S.Test z.g p r := ez.symm ▸ S.link_test hl
  have hr : r ≠ q := fun he => S.no_center hc hl.adj (he.symm ▸ hd)
  have hzero : z'.f r = 0 := ite_eq_right hr
  rw [hz.agree ht, iz, hzero, mul_zero, mul_zero] at hne
  exact hne rfl

end OAI.Geometry.PlaneColoring.Skeleton
