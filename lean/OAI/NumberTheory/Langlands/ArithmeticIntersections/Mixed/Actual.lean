module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StageReady
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Treaty
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Panorama

/-!
# Tools to use the actual powered stages in the final arithmetic

For the choice of a sequence of stages for `mixed:raw`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith
namespace Actual

theorem dock : Countable First.DockIndex ∧ First.dockU.CI :=
  ⟨inferInstance, inferInstance⟩

theorem hop_single (p : Nat.Primes) {w W : ℝ} (hw : 0 ≤ w) (hle : w ≤ W) :
    Hop W w (Finsupp.single p (W - w)) :=
  ⟨Finsupp.single_nonneg.mpr (sub_nonneg.mpr hle), hw, by simp⟩

open Suite

variable [HaveSun] {B D P : Base} {T : PlaceTower}

theorem couple [B.Valid] [P.Valid] (h : Treaty)
    {r : Reversal B.R P.R} (hr : B.Dual P r)
    {x : Raw B T} (hx : x.Valid) :
    Coupled (P := P) r x := by
  let := h.wealth
  exact ⟨hr, hx, Base.HaveWealth.start B, Base.HaveWealth.start P⟩

variable [Full D.R]

/-- Use first with constant Coupled system, then with stage-dependent ones for the
powered diagrams. Also obtains a bounded partner and corresponding partner relay. -/
theorem power [GoodModelAPI] [Full B.R] [Trimmed D.R] (h : Treaty)
    {I : Type} {U : UFrame I} [U.CI]
    (p : Base.Relay U (fun _ => B) D)
    {r : Reversal B.R P.R} {x : I → Raw B T}
    (hx : ∀ i, Coupled (P := P) r (x i)) :
    ∃ (P' : Base) (s : Reversal D.R P'.R) (y : Raw D T),
      Coupled (P := P') s y ∧ Raw.Passes p x y ∧ D.SizePreserved P' ∧
      ∃ q : Base.Relay U (fun _ => P) P',
        Nonempty (p.p.Mirror q.p (fun _ => r.symm) s) := by
  let := h.duality
  obtain ⟨P', hb, s, hs⟩ := Base.DualBaseAPI.exists_dual D
  have := Base.DualBaseAPI.full hs inferInstance
  have := Base.DualBaseAPI.trimmed hs inferInstance
  obtain ⟨q, hq⟩ := Base.DualityAPI.relay (fun i => (hx i).dual) hs p
  obtain ⟨y, hy, hm⟩ := h.pass hx hs p q (.refl _ _)
  exact ⟨P', s, y, hy, hm, hb, q, hq⟩

theorem duo [PanoramaAPI] [D.Regular] (hd : Wide D)
    {r : Reversal D.R P.R} {x : Raw D T} (hx : Coupled (P := P) r x)
    {I : Ribbon D.R.B} (hi : I.Valid)
    {K : GField} {a : Hub D.R} {w : ℝ}
    (hw : 0 < w) (ha : a.Works D.pal (.Iic K) 1 w) :
    ∃ y : Raw D T, x.View y ∧ y.archive = x.archive ∧ y.physical = x.physical ∧
      Coupled (P := P) r y ∧ DuoMatches a K w I y.spindle := by
  obtain ⟨Y, Z, hY, hZ, h⟩ := hd.duo hw ha hx.raw.spindle hi
  have hv : x.View ((x.zoom 0 Y).zoom 0 Z) :=
    .zoom (.zoom .here 0 hY.1 (by rw [hY.2, Real.exp_zero])) 0 hZ.1
      (by rw [hZ.2, Real.exp_zero])
  exact ⟨_, hv, rfl, rfl, { hx with raw := hx.raw.panorama.valid hv }, h⟩

end Actual

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
