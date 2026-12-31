module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Award
public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
public import OAI.NumberTheory.Langlands.Ac.Quiver.Presentation
public import OAI.NumberTheory.Langlands.Ac.Quiver.Abel

/-!
# Recording mesh values

End-user API: a reward rule on the positive part of a grid across measured
abelian categories. This file only specifies properties. It does not require
the DG framework used to realize such a recorder.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open LatticeModifications

/-- Partial reward assignment. -/
structure Recorder (Q : Ac.Quiver.{0}) where
  has (H : Heart) : Q.cat H.C → Weight → Prop

namespace Recorder

variable {Q : Ac.Quiver.{0}} (r : Recorder Q)

/-- Rewarded rank profiles. -/
def owns (p : Q.Test → ℝ) (w : Weight) : Prop :=
  ∃ (H : Heart) (Y : Q.cat H.C), r.has H Y w ∧ Q.ranks Y = p

structure OK (k c : ℝ) : Prop where
  awards (H) : Awards k c (r.has H)
  transfers : Transfers r.owns
  iso {H X Y w} : r.has H X w → IsoA X Y → r.has H Y w
  move {H X w} (hx : r.has H X w) {J : Heart} {F : AF H.C J.C}
    {s : ℝ} (scales : F.Scales s) (pos : 0 < s) :
    r.has J (Q.map F X) (s • w)

variable {r} {k c : ℝ}

theorem OK.blend (ok : r.OK k c) {H : Heart} {X : Q.cat H.C} {w : Weight}
    (hx : r.has H X w) {I : Type*} {J : I → Heart}
    {Y : ∀ i, Q.cat (J i).C} {a : I → Weight}
    (hy : ∀ i, r.has (J i) (Y i) (a i))
    (can : CanSelect (fun t i => Q.ranks (Y i) t) (Q.ranks X)) :
    Blended a w :=
  ok.transfers.blend ⟨_, _, hx, rfl⟩ (fun i => ⟨_, _, hy i, rfl⟩) can

open scoped Ac

/-! ## Trials from a fixed diagram in any additive category A

`X : Q.cat A` is our master diagram. It is observed along functors
into different coefficients, where it is valued via this recorder.
-/

variable {A : Ac} (ok : r.OK k c) (X : Q.cat A)
include ok

/-- An unpriced finite-contrast property of the observations implies
the valued observation lies in the closed convex hull. We use only
rank tests of arrows in the additive category. -/
theorem OK.contrast {H : Heart} {F : AF A H.C} {w : Weight}
    (h : r.has H (Q.map F X) w) {I : Type*} {J : I → Heart}
    {G : ∀ i, AF A (J i).C} {a : I → Weight}
    (hy : ∀ i, r.has (J i) (Q.map (G i) X) (a i))
    (test : ∀ (L : Type) [Finite L] (l : (L → ℝ) →ₗ[ℝ] ℝ)
      (S T : L → A) (f : ∀ j, Mor (S j) (T j)) (b : ℝ),
      l (fun j => (len H.C).rk (F.map (f j))) < b →
      ∃ i, l (fun j => (len (J i).C).rk ((G i).map (f j))) < b) :
    Blended a w := by
  refine ok.blend h hy ?_
  intro s l b hb
  specialize test s (-l) _ _ (fun t => (Q.walk X).map t.1.a) (-b)
  simpa only [LinearMap.neg_apply, neg_lt_neg_iff, ← Q.ranks_map] using
    test (by simpa only [LinearMap.neg_apply, neg_lt_neg_iff, ← Q.ranks_map])

omit ok in
def component {B : Ac} {F G : AF A B} (f : AT F G) :
    Mor (Q.map F X) (Q.map G X) :=
  Q.hom (fun i => f.app (Q.eval i X)) (fun e => (f.natural (Q.arrow e X)).symm)

/-- Repeat SESs in one heart on the master diagram. -/
theorem OK.repeat_coarser {H : Heart} (n : ℕ) (F : ℕ → AF A H.C)
    (w : ℕ → Weight) (hw : ∀ i ≤ n, r.has H (Q.map (F i) X) (w i))
    (step : ∀ i < n, ∃ (f : AT (F i) (F (i+1))) (g : AT (F (i+1)) (F 0)),
      ∀ j, ShortExactA (f.app (Q.eval j X)) (g.app (Q.eval j X))) :
    Coarser k (w n) ((n + 1 : ℝ) • w 0) := by
  apply (ok.awards H).repeat_coarser _ _ _ hw
  intro i hi
  obtain ⟨f, g, h⟩ := step i hi
  exact ⟨component X f, component X g, Q.short_iff.mpr h⟩

/-- Crossing via natural transformations of observations. -/
theorem OK.threads {H : Heart} {F G K L : AF A H.C}
    {x y z u : Weight}
    (hx : r.has H (Q.map F X) x) (hy : r.has H (Q.map G X) y)
    (hz : r.has H (Q.map K X) z) (hu : r.has H (Q.map L X) u)
    (f : AT F G) (g : AT G K) (t : AT K L)
    (s : ∀ i, ShortExactA
      (f.app (Q.eval i X) ≫ₐ g.app (Q.eval i X)) (t.app (Q.eval i X))) :
    Threads c x y z u :=
  (ok.awards H).threads (f := component X f) (g := component X g) (t := component X t)
    (Q.short_iff.mpr s) hx hy hz hu

end Recorder
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
