module

public import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Surface
public import OAI.NumberTheory.Langlands.ParamArchDefs
public import OAI.NumberTheory.Langlands.PlacesRestrict
public import OAI.NumberTheory.Langlands.SU2.Torus
public import OAI.NumberTheory.Langlands.GaloisMap
public import OAI.RepresentationTheory.Langlands.MackeyCondition.Mackey

/-!
# Local embeddings and compatibility

Second file after `Surface`: consider compatibility of a Langlands-group
assignment across number fields. We ask for an embedding per extension, with
an abstract double-coset matching for the places (`MackeyCondition`; not
specifying representatives via Galois projections).
We moreover ask these embeddings to arise from a common absolute group `X`
(here `X` denotes a group, not the representation from the manuscript).

Conclusion, with a finite-place comparison clause, in `Ramified`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open NumberField Topology

namespace OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence

open Langlands RepresentationTheory.Langlands

open Langlands.LocalWeil

variable (F : Type) [Field F] [NumberField F]

structure Scene extends World F where
  finite (v : FinPlace F) : LocalWeil v.Comp × SU2 →ₜ* Z K
  infinite (v : InfinitePlace F) : LocalWeil v.Comp →ₜ* Z K

variable {F} (G : Scene F)

/-! ## Finite places -/

def FiniteGeometry (v : FinPlace F) : Prop :=
  IsAlgClosure v.Comp (AlgClosure v.Comp) ∧
  IsClosedEmbedding (G.finite v) ∧
  (∀ wu, (G.finite v wu).1.toAdd =
    (degree _ wu.1).toAdd * Real.log v.asIdeal.absNorm) ∧
  (∃ w, (degree _ w).toAdd = -1 ∧ G.frob v = G.finite v (w, 1)) ∧
  (∀ x, x ∈ G.inertia v ↔ ∃ wu, degree _ wu.1 = 1 ∧ G.finite v wu = x) ∧
  ∃ i : G.L →+* AlgClosure v.Comp,
    (∀ x, i (algebraMap F _ x) = algebraMap v.Comp _ (algebraMap F _ x)) ∧
    ∀ wu x, i (G.gal (G.finite v wu) x) = toGalois _ wu.1 (i x)

/-- Evaluate the Laurent polynomial at `exp (-t / 2)`. -/
def Evaluate (t : ℝ) (χ : Circle → ℂ) (y : ℂ) : Prop :=
  ∃ terms : Multiset (ℤ × ℂ),
    let eval := fun z : ℂ ↦ (terms.map fun a ↦ a.2 * z ^ a.1).sum
    (∀ z, χ z = eval z) ∧ y = eval (Real.exp (-t / 2))

/-- WD Weil trace of the localized representation. The sign in `Evaluate`
doesn't matter (Weyl symmetry). -/
def WeilTrace (v : FinPlace F) {n : ℕ} (ρ : Z G.K →ₜ* GLC n)
    (c : LocalWeil v.Comp → ℂ) : Prop :=
  ∀ w, Evaluate (G.finite v (w, 1)).1.toAdd
    (fun z ↦ (ρ (G.finite v (w, SU2.torus z))).val.trace) (c w)

/-! ## Archimedean places -/

def InfiniteGeometry (v : InfinitePlace F) : Prop :=
  let a := ofComplex v.Comp
  let j := j v.Comp
  (∀ n, n ≠ 0 → (G.atlas n).axis v = archEmb v.Comp) ∧
  IsOpenEmbedding a ∧
  (∀ w, ∃ z, w = a z ∨ w = a z * j) ∧
  IsClosedEmbedding (G.infinite v) ∧
  (∀ z, (G.infinite v (a z)).1.toAdd = 2 * Real.log ‖(z : ℂ)‖ ∧
    G.gal (G.infinite v (a z)) = 1) ∧
  (¬v.IsReal → j = 1) ∧
  (v.IsReal →
    j ^ 2 = a (-1) ∧ (∀ z, j * a z = a (star z) * j) ∧
    ∃ i : G.L →+* ℂ,
      (∀ x, i (algebraMap F _ x) = archEmb v.Comp (algebraMap F _ x)) ∧
      ∀ x, i (G.gal (G.infinite v j) x) = star (i x))

/-- Localized traces in terms of the archimedean labels. -/
def InfiniteComparison (v : InfinitePlace F) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ (π : Global F n) (ρ),
    Matches G.atlas G.frob π ρ →
    ∀ s, (G.atlas n).ArchMatch π v s →
      ∀ z,
        (ρ (G.infinite v (ofComplex _ z))).val.trace =
          (s.labels.map fun b ↦ b.complexChar z).sum ∧
        (ρ (G.infinite v (ofComplex _ z * j _))).val.trace =
          (s.labels.map fun b ↦ b.jChar z).sum

/-! ## Extensions -/

variable {E : Type} [Field E] [NumberField E]

section
variable (H : Scene E) (f : F →+* E)

/-- Double cosets: a Mackey square with the local Weil inclusions. Works with any lifts
of the maps of completions to maps of algebraic closures. -/
def RelativeFinite (i : Z H.K →ₜ* Z G.K) (v : FinPlace F) : Prop :=
  let S := {w : FinPlace E // w.restrict f = v}
  let Lifts := {l : ∀ w : S, ClosureHom v.Comp w.val.Comp //
    (∀ w, Continuous (l w).base) ∧
    (∀ w x, (l w).base (algebraMap F _ x) = algebraMap E _ (f x))}
  Nonempty Lifts ∧
  ∀ l : Lifts,
    ∃ (b : ∀ w : S, LocalWeil w.val.Comp →ₜ* LocalWeil v.Comp)
      (r : S → Z G.K),
      (∀ w g x, (l.val w).bar (toGalois _ (b w g) x) = toGalois _ g ((l.val w).bar x)) ∧
      MackeyCondition i.toMonoidHom (G.finite v).toMonoidHom
        (fun w : S ↦ (H.finite w.val).toMonoidHom)
        (fun w ↦ (b w).toMonoidHom.prodMap (.id SU2)) r

/-- Complex coordinates agree up to the indicated continuous automorphism, its own inverse.
Thus b transports backwards even though the coordinates are compared forwards. -/
def RelativeInfinite (i : Z H.K →ₜ* Z G.K) (v : InfinitePlace F) : Prop :=
  let S := {w : InfinitePlace E // w.comap f = v}
  ∃ (b : ∀ w : S, LocalWeil w.val.Comp →ₜ* LocalWeil v.Comp)
    (r : S → Z G.K),
    (∀ w, (w.val.IsReal → b w (j _) = j _) ∧
      ∃ t : ℂ →+* ℂ, Continuous t ∧
        (∀ x, t (archEmb v.Comp (algebraMap F _ x)) =
          archEmb w.val.Comp (algebraMap E _ (f x))) ∧
        (∀ z, b w (ofComplex _ z) = ofComplex _ (Units.map t.toMonoidHom z))) ∧
    MackeyCondition i.toMonoidHom (G.infinite v).toMonoidHom
      (fun w : S ↦ (H.infinite w.val).toMonoidHom)
      (fun w ↦ (b w).toMonoidHom) r

end

structure Ground where
  X : Type
  [grp : Group X]
  [top : TopologicalSpace X]
  gal : X →ₜ* Gal(AlgClosure ℚ/ℚ)

attribute [instance] Ground.grp Ground.top

structure Placed (D : Ground) (F : Type) [Field F] [NumberField F] extends Scene F where
  mark : L ≃+* AlgClosure ℚ
  map : Z K →ₜ* D.X

variable {D : Ground} (s : Placed D F) (t : Placed D E)

/-- `s.map` identifies the field Langlands group over `F` with exactly the subgroup of
the absolute one fixing `F` pointwise (in the marking). For the field ℚ itself
this identifies all of X with the ℚ Langlands group. -/
def Embedding : Prop :=
  IsOpenEmbedding s.map ∧
  (∀ g x, s.mark (s.gal g x) = D.gal (s.map g) (s.mark x)) ∧
  ∀ g : D.X, (∀ x : F, D.gal g (s.mark (algebraMap F _ x)) = s.mark (algebraMap F _ x)) →
    g ∈ Set.range s.map

/-- Along an extension, the inclusion is by conjugation in `X` using some element
realizing this inclusion of fields (by its inverse action). -/
def Relative (f : F →+* E) : Prop :=
  ∃ (g : D.X) (i : Z t.K →ₜ* Z s.K),
    (∀ x, D.gal g (t.mark (algebraMap E _ (f x))) = s.mark (algebraMap F _ x)) ∧
    (∀ x, s.map (i x) = g * t.map x * g⁻¹) ∧
    (∀ x, (i x).1 = x.1) ∧
    (∀ v, RelativeFinite s.toScene t.toScene f i v) ∧
    (∀ v, RelativeInfinite s.toScene t.toScene f i v)

end OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence
