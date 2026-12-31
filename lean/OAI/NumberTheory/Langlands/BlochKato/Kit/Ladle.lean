module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Site.SiteCorrection
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Engine
public import OAI.NumberTheory.Langlands.BlochKato.EngineCore

/-!
# Placement of a reading

Transfer a potential shift on a register to a correction on the
exterior plans (the raw generic score cone).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

namespace Kit

variable (K : Kit F) (w : Place A)

structure Placed (f : Score2 F.Generic → ℝ) (g : State K.X A → ℝ) : Prop where
  shift : K.Correction w f
  eq (x) : f (K.draw w x) = g x

variable {K w}

namespace Placed

variable {f f' : Score2 F.Generic → ℝ} {g g' : State K.X A → ℝ}

lemma add (h : K.Placed w f g) (k : K.Placed w f' g') :
    K.Placed w (fun x => f x + f' x) (fun x => g x + g' x) :=
  ⟨h.shift.add k.shift, fun x => congrArg₂ (· + ·) (h.eq x) (k.eq x)⟩

lemma mul (h : K.Placed w f g) (a : ℝ) :
    K.Placed w (fun x => a * f x) (fun x => a * g x) :=
  ⟨h.shift.smul a, fun x => congrArg (a * ·) (h.eq x)⟩

lemma sum {ι : Type*} {s : Finset ι}
    {f : ι → Score2 F.Generic → ℝ} {g : ι → State K.X A → ℝ}
    (h : ∀ j ∈ s, K.Placed w (f j) (g j)) :
    K.Placed w (fun x => ∑ j ∈ s, f j x) (fun x => ∑ j ∈ s, g j x) :=
  ⟨by
      convert Cart.Correction.sum (fun j hj => (h j hj).shift) using 1
      ext; rw [Finset.sum_apply],
    fun x => Finset.sum_congr rfl fun j hj => (h j hj).eq x⟩

end Placed

variable (K w)

/-- Placement on remote sites. -/
@[expose]
def pit (i) (z : (K.remote.test i).Refs A) (x : Score2 F.Generic) : ℝ :=
  letI := K.finite
  letI := Fintype.ofFinite B.Bad
  ∑ p : B.Bad, B.D.deg (B.far i p) i * (F.farScope i p).J x (K.far i p w (z p))

/-- Placement on slots. -/
@[expose]
def stack (i) {ι : Type} [Fintype ι] (d : ι → B.D)
    (y : (K.engine.test i d).Refs A) (x : Score2 F.Generic) : ℝ :=
  ∑ j, B.D.deg (d j) i * (F.axisScope (d j) F.free i).J x (K.hall i (d j) w (y j))

variable {K} (k : K.Basic) [SiteAPI] [StabilizeAPI] [Fam.SweepAPI]
  [Scope.SunAPI] [Cart.WindowAPI]
include k

theorem Basic.stack (i) {ι : Type} [Fintype ι] {d : ι → B.D}
    (hd : ∀ j, 0 ≤ d j) (y : (K.engine.test i d).Refs A) :
    K.Placed w (K.stack w i d y) ((K.engine.test i d).value y) := by
  change K.Placed w _ (fun x => ∑ j, B.D.deg (d j) i * K.J i (d j) x (y j))
  unfold Kit.stack
  exact Placed.sum fun j _ => ⟨(k.site i _).correction k.toValid w (y j) (hd j),
    fun x => (k.site i _).value w x (y j) (hd j)⟩

theorem Basic.pit (i) (z : (K.remote.test i).Refs A) :
    K.Placed w (K.pit w i z) ((K.remote.test i).value z) := by
  let := K.finite
  let := Fintype.ofFinite B.Bad
  change K.Placed w _ (fun x => ∑ p : B.Bad, logPrime p.val * K.remote.J i p x (z p))
  unfold Kit.pit
  apply Placed.sum
  intro p _
  have r := k.far i p
  have a : (K.farSite i p).Works := ⟨r.toSound, fun _ _ => r.toRealizes⟩
  refine ⟨a.correction k.toValid w (z p) (B.far_nonneg ..), ?_⟩
  intro x
  simpa using! a.value w x (z p) (B.far_nonneg ..)

end Kit
end OAI.NumberTheory.Langlands.BlochKato
