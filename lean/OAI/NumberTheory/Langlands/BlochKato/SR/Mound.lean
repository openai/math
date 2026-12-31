module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Leaves
public import OAI.NumberTheory.Langlands.BlochKato.SR.Loop
public import OAI.NumberTheory.Langlands.BlochKato.SR.Blend
import OAI.NumberTheory.Langlands.BlochKato.SR.Rates

/-!
# Taking the word ultralimit about pressure seats
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

theorem Screen.Running.warm_reg (h : T.Running) (i) (x : T.W i a) (t : ℝ) :
    dist (warm x t) x ^ 2 = t^2 * T.size a := by
  rw [dist_warm_self_sq, ← h.rate_reg i]

namespace Arena

/-- A loop on a pressure root. -/
structure Mound (A : Arena T) (r : Root A.toVenue) : Prop extends A.Loop where
  recovery a :
    (tracks a).ur.RecoversPair (A.bare a) (fun i => T.frame i a)
      (r.level false) (r.level true)
  slots : A.g.n = (n:ℝ)^2
  seat a : A.Sees (A.g.o a) (fun i => r.seat i a)
  ins {a b c : T.R} (j : Join a b c) (P) {x u} :
    A.Sees x u → A.Sees (A.g.ins j x P) (fun i => T.ins i j (u i) P)
  drop {a b c : T.R} (j : Join a b c) {x u} :
    A.Sees x u → A.Sees (A.g.drop j x) (fun i => T.cut i j (u i))
  warm {a : T.R} (t) {x u} :
    A.Sees x u → A.Sees (A.warm a x t) (fun i => EN.warm (u i) t)

namespace Mound

variable {A : Arena T} {r : Root A.toVenue} (h : A.Mound r)
  {x y : A.g.X a} {u v : ∀ i, T.W i a}
include h

lemma realizes : (h.tracks a).ur.Realizes u x ↔ A.Sees x u :=
  (h.tracks a).realizes ..

lemma dist_tendsto (hx : A.Sees x u) (hy : A.Sees y v) :
    Tendsto (fun i => dist (u i) (v i)) T.U.f (𝓝 (dist x y)) :=
  (h.tracks a).distances (h.realizes.mpr hx) (h.realizes.mpr hy)

lemma unique (hx : A.Sees x u) (hy : A.Sees y v)
    (hc : Tendsto (fun i => dist (u i) (v i)) T.U.f (𝓝 0)) : x = y :=
  dist_eq_zero.mp (tendsto_nhds_unique (h.dist_tendsto hx hy) hc)

lemma eq (hx : A.Sees x u) (hy : A.Sees y v) (hc : ∀ i, u i = v i) : x = y :=
  h.unique hx hy (by simp [hc])

lemma close (hx : A.Sees x u) (hc : Tendsto (fun i => dist (v i) (u i)) T.U.f (𝓝 0)) :
    A.Sees x v :=
  h.realizes.mp ((h.realizes.mpr hx).iff.mpr (by simpa using hc))

lemma sees (x : A.g.X a) : A.Sees x (fun i => A.rep i x) :=
  h.realizes.mp ((h.tracks a).ur.realizes_rep x)

end Mound
end Arena
end OAI.NumberTheory.Langlands.BlochKato.SR
