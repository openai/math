module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BaseEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathsSpec

/-!
# The performance criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig

open Plate Cord Function
open scoped TensorProduct

open CategoryTheory Common Mesh
open scoped Common.Analytic

open TruncPath in
abbrev centered {X : Type} [TopologicalSpace X] {x : X} {d : ℕ}
    (p q : TruncPath.P ℚ d x x) : TruncPath.P ℚ d x x :=
  TruncPath.comp p q - aug p • q - aug q • p

variable {k R : Type} [CommRing k] [CommRing R]

abbrev band (D : Dia (QP R)) (x : R →+* Qbar) (r n : ℤ) : Cord meshAlg :=
  (D.cordFiberN x placeAlg n).twist r

abbrev place (x : R →+* Qbar) (v : meshAlg.V) := fiberArch x (placeAlg v)

variable (a : k →+* R) (e : meshAlg.V → k →+* ℂ)
variable (x : R →+* Qbar) (ex : ∀ v, (place x v).comp a = e v)

abbrev lead (ex : ∀ v, (place x v).comp a = e v) (v) : (Sch.spec a).pt (e v) :=
  ⟨_,ex v⟩

abbrev totalSpace (D : Dia (QP R)) (v : meshAlg.V) (n : ℤ) :=
  ((D.total (.spec a (e v))).B ℚ).slice n

abbrev shift (D : Dia (QP R)) (v) (p : Path (lead a e x ex v) (lead a e x ex v)) (n : ℤ) :=
  (D.motion (.spec a (e v)) ℚ p).sliceQ n

abbrev rest (D : Dia (QP R)) (v n) :=
  (D.toFiber (.spec a (e v)) ℚ (lead a e x ex v)).sliceQ n

abbrev row {D E : Dia (QP R)} (f : D ⟶ᵈ E) (v n) := ((f.pt (place x v)).B ℚ).sliceQ n

variable {m : ℤ}

/-- Fiberwise critical coordinates. -/
structure Piece (b : Beat m) (U : Cord meshAlg) (π : FMap U (unit meshAlg))
    (D D' F F' A : Cord meshAlg)
    (f : FMap D F) (cap : FMap A D) (bd : FMap F' A)
    (d : FMap (unit meshAlg) F') (u : FMap U F)
    (L : meshAlg.V → Type)
    (g : ∀ v, L v → Module.End ℚ (A v))
    (h : ∀ v, L v → Module.End ℚ (D v)) where
  S : Sheet b cap
  steps v p : S.Steps v (g v p) (h v p)
  van v : Subsingleton (D' v)
  gen v : Bijective (d v)
  star v : S.V v b.star = bd v (d v (1 : ℚ))
  lift v z : π v z = (1 : ℚ) → u v z + f v (S.e v) = 0

abbrev SetPiece
    (b : Beat m) (r j n : ℤ) (jn : j + 1 = n)
    (D : Dia (QP R))
    {F A : Dia (QP R)} {f : F ⟶ᵈ D} (c : Dia.ConeView f A)
    (U : Cord meshAlg) (π : ∀ v, U v →ₗ[ℚ] ℚ)
    (d : ∀ v, ℚ →ₗ[ℚ] totalSpace a e F v j)
    (u : ∀ v, U v →ₗ[ℚ] totalSpace a e F v n) :=
  Piece b U π (band D x r n) (band D x r j) (band F x r n) (band F x r j)
    (band A x r n)
    (fun v => row x f v n)
    (fun v => row x c.ι v n)
    (fun v => ((c.π.pt (place x v)).B ℚ).sliceMapQ j n jn)
    (fun v => rest a e x ex F v j ∘ₗ d v)
    (fun v => rest a e x ex F v n ∘ₗ u v)
    (fun v => Path (lead a e x ex v) (lead a e x ex v))
    (fun v p => shift a e x ex A v p n)
    (fun v p => shift a e x ex D v p n)

/-- The performance criterion on an open. -/
def ReadyQ (a : ℚ →+* R) (ha : a.Smooth)
    (b : Beat m) (k : ℚ) (W U : Cord meshQ)
    (ι : W.space →ₗ[ℚ] U.space) (π : U.space →ₗ[ℚ] ℚ)
    (test : W.space →ₗ[ℚ] (QP.spec a ha).BQ.slice 1) : Prop :=
  ∃ (r j n : ℤ) (jn : j + 1 = n)
    (D : Dia (QP R))
    (F A : Dia (QP R)) (f : F ⟶ᵈ D) (c : Dia.ConeView f A)
    (d : ℚ →ₗ[ℚ] (F.restrict a ha).BQ.slice j)
    (u : U.space →ₗ[ℚ] (F.restrict a ha).BQ.slice n),
    F.Threaded (.spec a archQ) ∧
    D.Threaded (.spec a archQ) ∧
    A.Threaded (.spec a archQ) ∧
    U.HomQ (((F.restrict a ha).cordNQ n).twist r) u ∧
    (∀ y, (u (ι y)).val = F.bqBaseCup a ha (k • (test y).val) (d 1).val) ∧
    ∀ (x : R →+* Qbar), Nonempty (SetPiece a (fun _ => archQ) x
      (fun _ => Subsingleton.elim _ _) b r j n jn D c U.algRes
      (fun _ => π) (fun _ => d) (fun _ => u))

/-- On some pool one has a critical chart. -/
def Ready (X : QP ℚ) (m : ℤ) (U : Cord meshQ)
    (ι : X.cordOne.space →ₗ[ℚ] U.space) (π : U.space →ₗ[ℚ] ℚ) : Prop :=
  ∃ (c : X.Pool) (b : Beat m) (k : ℚ), k ≠ 0 ∧
    ReadyQ c.a c.smooth b k (X.cordOne.twist m) U ι π c.ι.pullOneBQ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig
