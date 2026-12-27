module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.QDG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphPair

/-!
# Operations on graded cords
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord

open scoped TensorProduct
open ExtQ Function

variable {G : Mesh}
  {A : G.V → DG} [∀ v, Module ℚ (A v)] [∀ v, (A v).Linear ℚ]
  {B : G.V → DG} [∀ v, Module ℚ (B v)] [∀ v, (B v).Linear ℚ]
  {C : G.V → DG} [∀ v, Module ℚ (C v)] [∀ v, (C v).Linear ℚ]

namespace GKit

variable (X : GKit G A) (Y : GKit G B) (Z : GKit G C)

abbrev total : Cord G := X.all.cord

abbrev atDegree (i : ℤ) : Cord G := (X.degree i).cord

@[instance_reducible] def twist (n : ℤ) : GKit G A where
  all := (X.total.twist n).kit
  degree i := ((X.atDegree i).twist n).kit
  incl i := (X.incl i).twist n
  proj i := (X.proj i).twist n

@[instance_reducible] def restrict {H : Mesh} (m : H.Map G) :
    GKit H (fun v => A (m.vert v)) where
  all := (X.total.restrict m).kit
  degree i := ((X.atDegree i).restrict m).kit
  incl i := (X.incl i).restrict m
  proj i := (X.proj i).restrict m

theorem incl_via (i) : (X.atDegree i).Hom X.total (fun v => (A v).sliceIn ℚ i) :=
  X.incl i

theorem fromTotal {T : Cord G} (f : ∀ v, A v →ₗ[ℚ] T v) :
    X.total.Hom T f ↔ ∀ i, (X.atDegree i).Hom T (fun v => f v ∘ₗ (A v).sliceIn ℚ i) := by
  refine ⟨fun h i => h.comp (X.incl_via i), fun h => hom_of_emb ?_⟩
  intro v w e x
  induction x using DG.induction with
  | add _ _ a b => simp only [map_add, a, b]
  | deg i x dx =>
    let y : (A v).slice i := ⟨x,dx⟩
    have p := (h i).comm e (emb ℂ y)
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply, (X.incl_via i).comm,
      baseChange_emb, baseChange_emb] at p
    exact p

theorem par (n) :
    X.total.Hom X.total (fun v => ((A v).par n).toRatLinearMap) := by
  apply (X.fromTotal _).mpr
  intro i
  by_cases h : Even (n*i)
  · exact (X.incl_via i).congr_apply fun v x => by
      change (x : A v) = (A v).par n x
      rw [DG.Deg.par (DG.mem_slice.mp x.2)]
      simp [tw,h]
  · exact (X.incl_via i).neg.congr_apply fun v x => by
      change -(x : A v) = (A v).par n x
      rw [DG.Deg.par (DG.mem_slice.mp x.2)]
      simp [tw,h]

theorem slice_bc_ext {D : DG} [Module ℚ D] [D.Linear ℚ] {K : Type} [Field K] [CharZero K]
    {x y : K ⊗[ℚ] D}
    (h : ∀ i, (D.sliceProjLinear ℚ i).baseChange K x = (D.sliceProjLinear ℚ i).baseChange K y) :
    x = y := by
  have hj : Injective (LinearMap.pi (D.sliceProjLinear ℚ)) := fun _ _ hxy =>
    DG.part_ext fun i => congrArg Subtype.val (congrFun hxy i)
  apply (BC.injective_bc K).mpr hj
  apply BC.proj_ext
  intro i
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  exact h i

theorem intoTotal {T : Cord G} (f : ∀ v, T v →ₗ[ℚ] A v) :
    T.Hom X.total f ↔ ∀ i, T.Hom (X.atDegree i)
      (fun v => (A v).sliceProjLinear ℚ i ∘ₗ f v) :=
  ⟨fun h i => (X.proj i).comp h, fun h => ⟨fun e x =>
    slice_bc_ext (fun i => (X.proj i).after (h i) e x)⟩⟩

theorem sliceMapQ {k : ℤ} (f : ∀ v, (A v).Hom (B v) k)
    (hf : X.total.Hom Y.total (fun v => (f v).overQ))
    (i j : ℤ) (h : i + k = j) :
    (X.atDegree i).Hom (Y.atDegree j) (fun v => (f v).sliceMapQ i j h) :=
  (Y.incl_via j).of_injective (fun v => (B v).sliceIn_injective ℚ j)
    (hf.comp (X.incl_via i))

theorem iff_sliceMapQ {k : ℤ} (f : ∀ v, (A v).Hom (B v) k) :
    X.total.Hom Y.total (fun v => (f v).overQ) ↔
      ∀ i, (X.atDegree i).Hom (Y.atDegree (i+k)) (fun v => (f v).sliceMapQ i _ rfl) :=
  ⟨fun h i => X.sliceMapQ Y f h i _ _, fun h =>
    (X.fromTotal _).mpr fun i => (Y.incl_via _).comp (h i)⟩

theorem sliceQ (f : ∀ v, (A v).Hom (B v))
    (hf : X.total.Hom Y.total (fun v => (f v).overQ)) (i : ℤ) :
    (X.atDegree i).Hom (Y.atDegree i) (fun v => (f v).sliceQ i) :=
  X.sliceMapQ Y f hf i i (add_zero _)

theorem sliceId (Y : GKit G A) (hf : X.total.Hom Y.total (fun _ => LinearMap.id)) (i : ℤ) :
    (X.atDegree i).Hom (Y.atDegree i) (fun _ => LinearMap.id) :=
  X.sliceQ Y (fun v => (A v).id) hf i

theorem sliceProdQ (p : ∀ v, (A v).Pair (B v) (C v))
    (hp : X.total.Pair Y.total Z.total (fun v => (p v).overQ))
    (i j k : ℤ) (h : i+j = k) :
    (X.atDegree i).Pair (Y.atDegree j) (Z.atDegree k)
      (fun v => (p v).sliceProdQ i j k h) :=
  (Z.incl_via k).pair_of_injective (fun v => (C v).sliceIn_injective ℚ k)
    (hp.compl₁₂ (X.incl_via i) (Y.incl_via j))

end GKit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
