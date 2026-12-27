module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DRK
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ConeLes

/-!
# Spec of the smooth period map with supports

Also `Stage.perRel`: a wrapper for the diagram period of a pair.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

open Function Set Topology Filter Sing

variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']
  (A : Stage X) (B : Stage Y) (A' : Stage X') (B' : Stage Y')
  {f : X → Y} {f' : X' → Y'} {u : X → X'} {v : Y → Y'}
  (hf : A.Smooth B f) (hf' : A'.Smooth B' f')
  (hu : A.Smooth A' u) (hv : B.Smooth B' v)
  (sq : ∀ x, v (f x) = f' (u x))

abbrev dRRel := (A.dRPull B hf).Fiber

instance : (A.dRPull B hf).Fiber.Linear ℂ :=
  (A.dRPull_linear B hf).fiber

/-- Smooth period of a pair. -/
@[instance_reducible] def perRel : (A.dRRel B hf).H.Hom (RelBetti hf.continuous ℂ) :=
  (Dia.pair hf.hom).globPer

lemma perRel_bijective : Bijective (A.perRel B hf) :=
  (Dia.pair hf.hom).globPer_bijective

lemma perRel_linear : (A.perRel B hf).Linear ℂ :=
  (Dia.pair hf.hom).globPer_linear

@[simp] lemma perRel_smul (z : ℂ) (a) :
    A.perRel B hf (z • a) = z • A.perRel B hf a :=
  A.perRel_linear B hf z a

lemma perRel_fiberIn (a) :
    A.perRel B hf ((A.dRPull B hf).fiberIn.H a) = bRelIn hf.continuous ℂ (A.per a) := by
  have h := Glob.period.natural (Dia.pairπ hf.hom) a
  rw [Dia.ev_pairπ, Dia.ev_pairπ] at h
  exact h

lemma per_fiberFst (a) :
    B.per ((A.dRPull B hf).fiberFst.H a) = bRelOut hf.continuous ℂ (A.perRel B hf a) := by
  have h := Glob.period.natural (Dia.pairι hf.hom) a
  rw [Dia.ev_pairι, Dia.ev_pairι] at h
  exact h

abbrev dRRelPull : (A'.dRRel B' hf').Hom (A.dRRel B hf) :=
  (A'.dRPull B' hf').fiberMap (A.dRPull B hf) (B.dRPull B' hv) (A.dRPull A' hu)
    (fun z => by
      rw [dRPull_dRPull, dRPull_dRPull]
      congr 2
      exact funext sq)

open CategoryTheory in
lemma perRel_pull (a) :
    A.perRel B hf ((A.dRRelPull B A' B' hf hf' hu hv sq).H a) =
      bRelPull hf.continuous hf'.continuous hu.continuous hv.continuous sq ℂ (A'.perRel B' hf' a) := by
  have e : hf.hom ≫ hv.hom = hu.hom ≫ hf'.hom := by
    ext x; exact sq x
  exact Glob.period.natural (Dia.pairMap _ _ e) a

/-- A lift of the diagram periods to smooth forms with supports. -/
structure SmoothPeriod where
  map {X : Type} [TopologicalSpace X] (A : Stage X) (F : Filter X) :
    (A.dRK F).H.Hom (KCo F ℂ).H
  linear {X : Type} [TopologicalSpace X] (A : Stage X) (F : Filter X) :
    (map A F).Linear ℂ
  compact {X : Type} [TopologicalSpace X] (A : Stage X) :
    Bijective (map A (cocompact X))
  pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Stage X) (B : Stage Y) {F : Filter X} {G : Filter Y}
    {f : X → Y} (hf : A.Smooth B f) (ht : Tendsto f F G) (a) :
    map A F ((A.dRKPull B hf ht).H a) = (kPull hf.continuous ht ℂ).H (map B G a)
  cup {X : Type} [TopologicalSpace X] (A : Stage X)
    {F G L : Filter X} (h : L ≤ F ⊔ G) (a b) :
    map A L ((A.dRKCup h).H a b) = (kCup h ℂ).H (map A F a) (map A G b)
  forget {X : Type} [TopologicalSpace X] (A : Stage X) (F : Filter X) (a) :
    (kι F ℂ).H (map A F a) = A.per ((A.dRKι F).H a)
  rel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Stage X) (B : Stage Y) {G : Filter Y}
    {f : X → Y} (hf : A.Smooth B f) (h : 𝓟 (range f) ≤ G) (a) :
    (kRel hf.continuous h ℂ).H (map B G a) = A.perRel B hf ((A.dRKRel B hf h).H a)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
