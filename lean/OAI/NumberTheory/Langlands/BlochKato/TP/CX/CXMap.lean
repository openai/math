module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.MatrixOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Dot

/-!
# Zero-fee matrices on degree one

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Studio DC Function


open Fabric Fabric.Op

variable {R : Type} [Ring R] {J L T : Type} [Fintype L]
section
variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {K : Set D}

/-- Zero-fee matrix action on degree one. -/
def cxMap (C : Matrix J L (Op F F K 0)) (d : D) :
    (L → (F.slot K d).H 1) →ₗ[R] (J → (F.slot K d).H 1) :=
  mh C 1 (add_zero _).le

variable {d e : D}

theorem cxMap_up (C : Matrix J L (Op F F K 0)) (h : d ≤ e) (x) :
    cxMap C e (fun j => (F.up K h).H 1 (x j)) =
      fun j => (F.up K h).H 1 (cxMap C d x j) := by
  unfold cxMap
  rw [mh_pre, mh_post]

@[simp] theorem cxMap_zero :
    cxMap (0 : Matrix J L (Op F F K 0)) d = 0 := by
  refine LinearMap.ext fun x => funext fun j => ?_
  simp [cxMap, mh_apply]

@[simp] theorem cxMap_one [DecidableEq L] :
    cxMap (1 : Matrix L L (Op F F K 0)) d = LinearMap.id := by
  have : (1 : Matrix L L (Op F F K 0)) = mid F K L := by
    ext i j : 1
    rw [Matrix.one_apply, mid_apply]
    rfl
  rw [this]
  refine LinearMap.ext fun x => funext fun j => ?_
  simp [cxMap, mh_mid]
  rw [show F.up K (le_refl d) = (F.slot K d).id from Hom.ext_apply (F.up_self _ _), id_H]
  rfl

theorem cxMap_mul [Fintype J]
    (C : Matrix T J (Op F F K 0)) (B : Matrix J L (Op F F K 0)) (d : D) :
    cxMap (C * B) d = (cxMap C d).comp (cxMap B d) := by
  have : C * B = mcompPay C B (add_zero _).le := by
    ext i j : 1
    simp only [Matrix.mul_apply, mul_eq, mcompPay, mpay_apply, mcomp_apply, pay_sum]
  rw [this]
  exact mh_mcomp C B 1 (add_zero _).le (add_zero _).le

end


open Scale
variable {I : Batch}
  {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {F : Fabric R (HD I K)} {s : Set (HD I K)} {d : HD I K}

theorem cxMap_dot {p : F.Spin} {C : Matrix J L (Op F F s 0)}
    (st : ∀ j l, (C j l).Stirs p p I.e)
    {x : L → (F.slot s d).H 1} (hx : ∀ l, x l ∈ p.dot s d 1) :
    ∀ j, cxMap C d x j ∈ p.dot s d 1 := by
  intro j
  rw [cxMap, mh_apply]
  exact Submodule.sum_mem _ fun l _ => ((st j l).dots _ _).maps (hx l)


end OAI.NumberTheory.Langlands.BlochKato.TP.CX
