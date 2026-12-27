module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor

/-!
# Geometric meshes

Tracking all actors in Cords (in particular, mixed Hodge structures
and Galois actions at all primes).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open scoped TensorProduct
open ExtQ Function

namespace Mesh

variable {R S V W : Type} [CommRing R] [CommRing S]
variable (b : V → R →+* Qbar)

/-- Edges of a geometric mesh. -/
structure Arrow (v w : V) where
  g : GalAbs ℚ
  h : Joins b v w g
  wave : ℂˣ
  act : Actor g wave

namespace Arrow

variable {b} {v w : V}

def loop (p : Pulse) : Arrow b v v :=
  ⟨1,fun _ => rfl,p.wave,Actor.pulse p⟩

def gal (ℓ : Nat.Primes) (g : GalAbs ℚ) (h : Joins b v w g) : Arrow b v w :=
  ⟨g,h,galWave ℓ g,Actor.gal ℓ g⟩

def dr (σ : AlgAut) : Arrow b v v :=
  ⟨1,fun _ => rfl,drWave σ,Actor.dr σ⟩

end Arrow

/-- Mesh from a family of algebraic points. -/
abbrev geo : Mesh where
  V := V
  E := Arrow b
  wave := Arrow.wave

theorem geo_wave_loop (v : V) (p) :
    (geo b).wave (v := v) (Arrow.loop p) = p.wave := rfl

theorem geo_wave_gal {v w} (ℓ g) (h : Joins b v w g) :
    ((geo b).wave (Arrow.gal ℓ g h) : ℂ) = padArch ℓ (cycl ℓ g) := rfl

/-- Change of geometric mesh, preserving the labelled edges. -/
@[instance_reducible] def geoMap (c : W → S →+* Qbar) (j : V → W)
    (h : ∀ v w g, Joins b v w g → Joins c (j v) (j w) g) :
    (geo b).Map (geo c) where
  vert := j
  edge {v w} e :=
    let e : Arrow b v w := e
    ⟨e.g, h _ _ _ e.h, e.wave, e.act⟩
  wave _ := rfl

/-- Mesh map corresponding to base change of geometric objects along `φ`,
with compatible labels. -/
abbrev along (c : W → S →+* Qbar) (φ : S →+* R) (j : V → W)
    (h : ∀ v, (b v).comp φ = c (j v)) : (geo b).Map (geo c) :=
  geoMap b c j fun v w _ t x => by rw [← h, ← h]; exact t (φ x)

end Mesh
open Mesh

/-- Single rational point. -/
abbrev placeQ (_ : Unit) : ℚ →+* Qbar := algebraMap ℚ (AlgebraicClosure ℚ)

/-- Absolute arithmetic mesh over ℚ. -/
abbrev meshQ := geo placeQ

theorem joinsQ (g : GalAbs ℚ) : Joins placeQ () () g := g.commutes

/-- Canonical map forgetting the labels. -/
abbrev Mesh.toQ {R V : Type} [CommRing R] (b : V → R →+* Qbar) :
    (geo b).Map meshQ :=
  geoMap b placeQ (fun _ => ()) fun _ _ g _ => joinsQ g

/-- Arithmetic mesh over Qbar (full orbit). -/
abbrev meshAlg := geo placeAlg

theorem joinsAlg (v g) : Joins placeAlg v (g*v) g := fun _ => rfl

theorem joinsAlg_iff (v w g) : Joins placeAlg v w g ↔ g*v = w :=
  ⟨fun h => DFunLike.ext _ _ h, by rintro rfl; exact joinsAlg v g⟩

namespace Cord

section
variable {R V : Type} [CommRing R] {b : V → R →+* Qbar}
variable (X : Cord (geo b))

/-- Complex mixed Hodge structure encoding the three loops. -/
structure MH (v : V) (H : Hodge (ℂ ⊗[ℚ] X v)) : Prop where
  good : H.Good
  loop (p) : (X.fly (v := v) (.loop p)).toLinearMap = H.pulse p

/-- ℓ-adic transport encoding a Galois edge. -/
structure Flight (v w : V) (ℓ : Nat.Primes) (g : GalAbs ℚ)
    (f : ℚ_[ℓ.val] ⊗[ℚ] X v →ₗ[ℚ_[ℓ.val]] ℚ_[ℓ.val] ⊗[ℚ] X w) : Prop where
  joins : Joins b v w g
  gal : (X.fly (.gal ℓ g joins)).toLinearMap = changeL (padArch ℓ) f

end

/-! ## Honest objects -/

variable (X Y Z : Cord meshQ)

abbrev space : Type := X ()

/-- Chosen mixed Hodge structure; unspecified when none compatible. -/
@[no_expose] def hodge : Hodge (ℂ ⊗[ℚ] X.space) :=
  letI : Nonempty (Hodge (ℂ ⊗[ℚ] X.space)) := ⟨Hodge.tate _ 0⟩
  Classical.epsilon (X.MH ())

theorem MH.chosen {X : Cord meshQ} {H} (h : X.MH () H) : X.MH () X.hodge :=
  Classical.epsilon_spec (p := X.MH ()) ⟨_, h⟩

/-- Chosen ℓ-adic Galois action (unspecified on edges not ℓ-adic). -/
@[no_expose] def gal (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    Module.End ℚ_[ℓ.val] (ℚ_[ℓ.val] ⊗[ℚ] X.space) :=
  Classical.epsilon (X.Flight () () ℓ g)

theorem Flight.chosen {X : Cord meshQ} {ℓ g f} (h : X.Flight () () ℓ g f) :
    X.Flight () () ℓ g (X.gal ℓ g) :=
  Classical.epsilon_spec (p := X.Flight () () ℓ g) ⟨_, h⟩

/-- A rational lift of the action of complex conjugation at all primes,
preserving F after composing with scalar conjugation. -/
structure RealOp (c : Module.End ℚ X.space) : Prop where
  gal (ℓ) : c.baseChange ℚ_[ℓ.val] = X.gal ℓ qbarConj
  filtration : ∀ i, ∀ ⦃x⦄, x ∈ X.hodge.F i →
    c.baseChange ℂ (changeV (starRingEnd ℂ) x) ∈ X.hodge.F i

/-- Rational conjugation operator (when compatible lift exists). -/
@[no_expose] def real : Module.End ℚ X.space := Classical.epsilon X.RealOp

theorem RealOp.chosen {X : Cord meshQ} {c} (h : X.RealOp c) : X.RealOp X.real :=
  Classical.epsilon_spec (p := X.RealOp) ⟨_, h⟩

/-- The cord underlies compatible mixed Hodge and continuous Galois structures,
with rational complex conjugation. We will prove closure under all subquotients
(in Cords). -/
structure Honest : Prop where
  mh : X.MH () X.hodge
  bar : X.hodge.Into X.hodge.swap (changeV (starRingEnd ℂ))
  flight (ℓ g) : X.Flight () () ℓ g (X.gal ℓ g)
  one (ℓ) : X.gal ℓ 1 = 1
  mul (ℓ g h) : X.gal ℓ (g*h) = X.gal ℓ g * X.gal ℓ h
  cont (ℓ : Nat.Primes) (x) (e : Module.Dual ℚ_[ℓ.val] (ℚ_[ℓ.val] ⊗[ℚ] X.space)) :
    Continuous (fun g => e (X.gal ℓ g x))
  real : X.RealOp X.real

/-! ## Convenience on one-vertex mesh -/

abbrev HomQ (f : X.space →ₗ[ℚ] Y.space) := X.Hom Y (fun _ => f)
abbrev OverQ (f : X.space ≃ₗ[ℚ] Y.space) := X.Over Y (fun _ => f)
abbrev PairQ (f : X.space →ₗ[ℚ] Y.space →ₗ[ℚ] Z.space) :=
  X.Pair Y Z (fun _ => f)
abbrev StableQ (p : Submodule ℚ X.space) := X.Stable (fun _ => p)
abbrev FixedQ (x : X.space) := X.Fixed (fun _ => x)
abbrev SeqQ (i : X.space →ₗ[ℚ] Y.space) (p : Y.space →ₗ[ℚ] Z.space) :=
  X.Seq Y Z (fun _ => i) (fun _ => p)

abbrev subQ (p) (h : X.StableQ p) := X.sub (fun _ => p) h
abbrev quotQ (p) (h : X.StableQ p) := X.quot (fun _ => p) h

abbrev mapQ {W : Type} [AddCommGroup W] [Module ℚ W] (u : X.space ≃ₗ[ℚ] W) :=
  X.map (W := fun _ => W) (fun _ => u)

/-! ## Restricting geometric mesh -/

section
variable {R S V W : Type} [CommRing R] [CommRing S]
  {b : V → R →+* Qbar} {c : W → S →+* Qbar} (j : V → W)
  (h : ∀ v w g, Joins b v w g → Joins c (j v) (j w) g) {T : Cord (geo c)}

theorem MH.restrict (v : V) {H} (ht : T.MH (j v) H) :
    (T.restrict (geoMap b c j h)).MH v H :=
  ⟨ht.good, ht.loop⟩

theorem Flight.restrict {v w g} (hj : Joins b v w g) {ℓ f}
    (ht : T.Flight (j v) (j w) ℓ g f) :
    (T.restrict (geoMap b c j h)).Flight v w ℓ g f :=
  ⟨hj, ht.gal⟩

end

/-- Restriction from ℚ to the full algebraic mesh. -/
abbrev algRes : Cord meshAlg := X.restrict (Mesh.toQ placeAlg)

theorem homQ_of_algRes {X Y : Cord meshQ} {f : X.space →ₗ[ℚ] Y.space}
    (h : X.algRes.Hom Y.algRes (fun _ => f)) : X.HomQ Y f where
  comm {v w} e x := by
    rcases e with ⟨g,h',k,a⟩
    exact h.comm ⟨g,joinsAlg 1 g,k,a⟩ x

end Cord

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
