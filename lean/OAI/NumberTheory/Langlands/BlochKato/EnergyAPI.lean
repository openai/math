module

public import OAI.NumberTheory.Langlands.BlochKato.Read
public import OAI.NumberTheory.Langlands.BlochKato.Gesture
public import OAI.NumberTheory.Langlands.BlochKato.Trim
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Paint
public import OAI.NumberTheory.Langlands.BlochKato.Section.Paste
public import OAI.NumberTheory.Langlands.BlochKato.Section.Framer
public import OAI.NumberTheory.Langlands.FlagChain
public import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# The pointwise energy API

* Depth: intrinsic exceptional degree at a model.
* Or: use slots, tilting the pulled footprint of external scores along rays.

A fixed finite collection of active slots suffices. For application one may
choose the slots pointwise among finitely many configurations. The gesture,
in contrast, can even be an arbitrary pointwise choice. This flexibility is
a result of pure-lifting the ray height before use.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section _root_.MeasureTheory Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

/-- Curve of footprints of a divisor. -/
def Surface.footCurve (B : Surface G) (m : Mesh) {p} (z : PhasePair G p) (d : B.D) :
    Curve m :=
  Curve.valueEquiv.symm fun s => B.foot z s.val d

variable {n : ℕ} {E : Type} [CompleteLattice E] [Ranked E]

/-- External rank embedding splits into F on each finite frame. -/
structure Suspends (e : RankHom E F.Generic) : Prop where
  scale : e.scale = 1
  regular (x) : F.Regular (e x)
  hangs {I : Type} [Fintype I] (A : CellFrame E I) :
    ∃ U : Framer F I, ∀ s, U s = F.rep (e (A s))

namespace Radar

/-- Energy of readings along a chain (unhalved). -/
def strain (C : FlagChain F.Generic n) {m : Mesh} (f : F.Generic → Curve m) : ℝ :=
  ∑ i, ‖f (C.hi i) - f (C.lo i)‖ ^ 2 / C.mass i

variable (R : Radar F)

def defect (M : F.Model) (C : FlagChain F.Generic n) (p : Nat.Primes)
    (z : PhasePair G p) : ℝ :=
  ∑ i, (R.j p z (M.sect (C.lo i) (C.hi i)) (M.sect ⊥ (C.hi i) ⊔ F.rep (C.lo i))).toReal

theorem defect_nonneg (M : F.Model) (C : FlagChain F.Generic n) (p : Nat.Primes)
    (z : PhasePair G p) : 0 ≤ R.defect M C p z :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- Curve anchored at the model. -/
def depthCurve (m : Mesh) (M : F.Model) (p : Nat.Primes) (z : PhasePair G p)
    (x : F.Generic) : Curve m :=
  Curve.valueEquiv.symm fun s => R.depth p s.val z x M

/-- Curve tilted to read ray targets, minus the pull for M. -/
def wind {m : Mesh} (M : F.Model) (p : Nat.Primes) (z : PhasePair G p)
    (goal : m.Index → Score2 F.Generic) (x : F.Generic) : Curve m :=
  Curve.valueEquiv.symm fun s =>
    R.shade p s.val z x ((R.ray p s.val z).sun (goal s)) - R.pull p s.val z x M

structure EnergyLaws : Prop where
  defect_integrable {M : F.Model} (hm : M.Tame) {n} (C : FlagChain F.Generic n)
      (hc : ∀ i, F.Regular (C.cut i)) {p} (hp : p ∈ B.good) :
    Integrable (R.defect M C p) (legMeasure G p)
  defect_cost {M : F.Model} (hm : M.Tame) {n} (C : FlagChain F.Generic n)
      (hc : ∀ i, F.Regular (C.cut i)) (S : Finset Nat.Primes) (hS : ∀ p ∈ S, p ∈ B.good) :
    ∑ p ∈ S, ∫ z, R.defect M C p z ∂(legMeasure G p) ≤
      (∑ i, (M.chiOn (C.lo i) (C.hi i)).toReal) - M.chi.toReal

  depth_strain {M : F.Model} (hm : M.Tame) (hm0 : F.free ≤ M)
      (m : Mesh) {n} (C : FlagChain F.Generic n)
      (hc : ∀ i, F.Regular (C.cut i)) {p} (hp : p ∈ B.good) :
    ∀ᵐ z ∂(legMeasure G p),
      strain C (R.depthCurve m M p z) ≤ 2 * R.defect M C p z

  wind_strain {E : Type} [CompleteLattice E] [Ranked E] [CutOK E] {e : RankHom E F.Generic}
      (he : Suspends e)
      {M : F.Model} (hm : M.Tame)
      {J : Type} [Fintype J] {d : J → B.D}
      (hd : Split Finset.univ d) (hdc : ∀ j, (B.age (d j)).Compact)
      {X Y : J → Score2 E} (hy : ∀ j, Trim (X j) (Y j))
      {a : B.D} (ha : 0 ≤ a) (hac : (B.age a).Compact)
      (hna : Near a M (paste F.free Finset.univ d
        fun j => F.free.paint (d j) (e.mapScore2 (Y j))))
      (m : Mesh) {n} (C : FlagChain F.Generic n)
      (hc : ∀ i, F.Regular (C.cut i)) {p} (hp : p ∈ B.good) :
    ∀ᵐ z ∂(legMeasure G p), B.footCurve m z a = 0 →
      ∀ {goal twice},
        Gesture.Allows (fun j => B.footCurve m z (d j)) X goal twice →
        strain C (R.wind M p z (e.mapScore2 ∘ goal)) ≤ 2 * R.defect M C p z +
          (Real.sqrt twice + ∑ j, ‖B.footCurve m z (d j)‖ * dist (X j) (Y j))^2

end Radar
end OAI.NumberTheory.Langlands.BlochKato
