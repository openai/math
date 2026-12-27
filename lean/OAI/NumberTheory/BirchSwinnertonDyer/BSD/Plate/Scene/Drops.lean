module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IsFiniteCover.Transfer
public import Mathlib.Topology.Homotopy.Contractible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DropsImpl

/-!
# Push along finite covers or proper finite-degree
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene

open Sing _root_.Topology Topology Filter

variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
variable {A : Scene X} {B : Scene E} {t : ℕ} {e : E} {f : X → E}
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable {R : Type} [CommRing R]


namespace Feeds
variable (h : A.Feeds B t e f) {C : Scene Y}
include h

/-- Compatibility with precomposing a finite cover. -/
theorem pour_bTransfer {p : Y → X} {f' : Y → E} (h' : C.Feeds B t e f')
    (hp : IsFiniteCover p) (hol : C.Hol A p)
    (bij : ∀ y, Function.Bijective (C.D A p y))
    (w : ∀ y, f (p y) = f' y) (a : Betti Y M) :
    h.pour M (hp.bTransfer M a) = h'.pour M a := by
  exact DropsImpl.pour_bTransfer h h' hp hol bij w a

end Feeds

/-- Over any open missing `e` on which the map is a finite cover, the push
restricts to ordinary transfer. Used also in pencil evaluations. -/
theorem Feeds.bPull_pour (h : A.Feeds B 0 e f)
    {L : Type} [TopologicalSpace L]
    {j : L → E} {i : Y → X} {p : Y → L} (sq : TopPB i p f j)
    (oj : IsOpenEmbedding j) (miss : e ∉ Set.range j)
    (hp : IsFiniteCover p)
    (hol : ∀ y, A.HolAt B f (i y))
    (bij : ∀ y, Function.Bijective (A.D B f (i y)))
    {a : Betti X M} (ha : (Betti X M).Deg 1 a) :
    bPull sq.continuous_bottom M (h.pour M a) =
    hp.bTransfer M (bPull sq.continuous_fst M a) := by
  exact DropsImpl.bPull_pour h sq oj miss hp hol bij ha

/-- Pencil variant. Over curve target contractible (e.g. affine line),
for a proper map of curves, the transfer on a finite-cover open
kills restrictions of degree-one classes. -/
theorem bTransfer_bPull_zero (dim : ∀ x, A.cdim x = 1)
    (dimE : ∀ z, B.cdim z = 1) (contr : ContractibleSpace E)
    (hf : IsProperMap f)
    {L : Type} [TopologicalSpace L]
    {j : L → E} {i : Y → X} {p : Y → L} (sq : TopPB i p f j)
    (oj : IsOpenEmbedding j)
    (hp : IsFiniteCover p)
    (hol : ∀ y, A.HolAt B f (i y))
    (bij : ∀ y, Function.Bijective (A.D B f (i y)))
    {a : Betti X M} (ha : (Betti X M).Deg 1 a) :
    hp.bTransfer M (bPull sq.continuous_fst M a) = 0 := by
  exact DropsImpl.bTransfer_bPull_zero dim dimE contr hf sq oj hp hol bij ha

theorem Feeds.pour_bPull (h : A.Feeds B t e f)
    {C : Scene Y} {p : Y → X} {f' : Y → E} (h' : C.Feeds B t e f')
    (hp : IsProperMap p) (hol : C.Hol A p)
    {d : ℕ} (deg : C.DegreeWitness A p d)
    (w : ∀ y, f (p y) = f' y) (a : Betti X M) :
    h'.pour M (bPull hp.continuous M a) = d • h.pour M a := by
  exact DropsImpl.pour_bPull h h' hp hol deg w a

theorem DegreeWitness.bPull_injective {C : Scene Y} {p : Y → X}
    {d : ℕ} (deg : C.DegreeWitness A p d)
    (hp : IsProperMap p) (hol : C.Hol A p)
    (dimX : ∀ x, A.cdim x = t) (dimY : ∀ y, C.cdim y = t)
    {K : Type} [Field K] (hd : (d:K) ≠ 0) :
    Function.Injective (bPull hp.continuous K) := by
  exact DropsImpl.degree_injective deg hp hol dimX dimY hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
