module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MerTilt
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Tip
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom

/-!
# Principal parts on the thick curve: interface

For neutral E, the coordinate space of Laurent jets is a two-lattice
model of cohomology:

* H⁰(E) = `mer E` intersect vertical
* H¹(E) = jets modulo `mer E` + vertical

We already have the map from sections to jets, `secExp`. Use the
boundary map from jets onto H¹. We specify it with just the kernel and
naturality properties needed (e.g., signs irrelevant when we use one
coherent system of maps).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d)

open Scheme Matrix

variable [ExpansionLaw]

structure PartsSystem where
  injective {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {E : (P.D n).TB I}
    (h : E.Neutral) : Function.Injective (P.secExp E)
  range {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {E : (P.D n).TB I}
    (h : E.Neutral) : LinearMap.range (P.secExp E) = P.mer E ⊓ vertical
  cut_mer {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {E : (P.D n).TB I}
    (h : E.Neutral) {m : ℕ} (hm : m ≤ n) :
    (P.mer E).map (cutVec hm) = P.mer (E.pull (P.X.thickIncl P.F.x hm))
  δ {n} {I : Type} [Fintype I] [DecidableEq I] (E : (P.D n).TB I) :
    letI := E.sheaf.scalar (P.baseD n).spSections
    (I → Jet k (Mark d) n) →ₗ[k] E.sheaf.H 1
  surjective {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {E : (P.D n).TB I}
    (h : E.Neutral) : Function.Surjective (δ E)
  ker {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {E : (P.D n).TB I}
    (h : E.Neutral) :
    letI := E.sheaf.scalar (P.baseD n).spSections
    LinearMap.ker (δ E) = P.mer E ⊔ vertical
  hom {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {E : (P.D n).TB I}
    {J : Type} [Fintype J] [DecidableEq J] {F : (P.D n).TB J}
    (h : E.Neutral) (h' : F.Neutral) {A} (g : E.Hom F A) (z) :
    g.sheaf.H 1 (δ E z) = δ F ((A.map (P.expn n)) *ᵥ z)
  tilt {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {E : (P.D n).TB I}
    (h : E.Neutral) {q m : ℕ} [NeZero q] (T : P.Tilt q) (o : T.Over) (hm : m ≤ q*n) (z) :
    (E.pullSheafMap (T.onD hm)).H 1 (δ E z) =
      δ (E.pull (T.onD hm)) (fun i ↦ Jet.inflate q hm (z i))

class PrincipalLaw : Prop where
  nonempty : ∀ [ExpansionLaw] {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d),
    Nonempty P.PartsSystem

variable [PrincipalLaw]

def partsSystem : P.PartsSystem := Classical.choice (PrincipalLaw.nonempty P)

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {E : (P.D n).TB I}

lemma injective_secExp (h : E.Neutral) : Function.Injective (P.secExp E) :=
  P.partsSystem.injective h

lemma range_secExp (h : E.Neutral) : LinearMap.range (P.secExp E) = P.mer E ⊓ vertical :=
  P.partsSystem.range h

lemma map_mer_cutVec (h : E.Neutral) {m : ℕ} (hm : m ≤ n) :
    (P.mer E).map (cutVec hm) = P.mer (E.pull (P.X.thickIncl P.F.x hm)) :=
  P.partsSystem.cut_mer h hm

variable (E) in
/-- Boundary for a neutral bundle, from Laurent jets onto H¹.
Unspecified without neutrality. -/
def boundary :
    letI := E.sheaf.scalar (P.baseD n).spSections
    (I → Jet k (Mark d) n) →ₗ[k] E.sheaf.H 1 :=
  P.partsSystem.δ E

lemma surjective_boundary (h : E.Neutral) : Function.Surjective (P.boundary E) :=
  P.partsSystem.surjective h

lemma ker_boundary (h : E.Neutral) :
    letI := E.sheaf.scalar (P.baseD n).spSections
    LinearMap.ker (P.boundary E) = P.mer E ⊔ vertical :=
  P.partsSystem.ker h

lemma boundary_eq_zero_iff (h : E.Neutral) {z} :
    P.boundary E z = 0 ↔ z ∈ P.mer E ⊔ vertical := by
  let := E.sheaf.scalar (P.baseD n).spSections
  rw [← ker_boundary P h, LinearMap.mem_ker]

lemma boundary_hom {J : Type} [Fintype J] [DecidableEq J] {F : (P.D n).TB J}
    (h : E.Neutral) (h' : F.Neutral) {A} (g : E.Hom F A) (z) :
    g.sheaf.H 1 (P.boundary E z) = P.boundary F ((A.map (P.expn n)) *ᵥ z) :=
  P.partsSystem.hom h h' g z

lemma boundary_tilt (h : E.Neutral) {q m : ℕ} [NeZero q] (T : P.Tilt q)
    (o : T.Over) (hm : m ≤ q*n) (z) :
    (E.pullSheafMap (T.onD hm)).H 1 (P.boundary E z) =
      P.boundary (E.pull (T.onD hm)) (fun i ↦ Jet.inflate q hm (z i)) :=
  P.partsSystem.tilt h T o hm z

lemma boundary_cut (h : E.Neutral) {m : ℕ} (hm : m ≤ n) (z) :
    (E.pullSheafMap (P.X.thickIncl P.F.x hm)).H 1 (P.boundary E z) =
      P.boundary (E.pull (P.X.thickIncl P.F.x hm)) (cutVec hm z) := by
  have := P.boundary_tilt h (Tilt.id P) (Tilt.id_over P) (m := m) (by simpa) z
  rw [Jet.inflate_one] at this
  exact this

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
