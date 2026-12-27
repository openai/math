module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Big
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Ray

/-!
# Full image that persists over the layer
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Common BSDSpec BSDSpec.Abelian BSDSpec.Conductor BSDSpec.P8.VII
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

open Law BSDSpec.P8.Law

variable {A : AV ℚ} {P : Biext A.toGS A.toGS} {p : Nat.Primes}

lemma tight_pairing (p : Nat.Primes)
    (du : P.IsDuality) (s : P.IsAdjoint P.flip (𝟙 _) (𝟙 _)) :
    Tight (P.eP p.val) (splitImage A p) := by
  refine ⟨P.eP_isAlt _ s, Biext.Universal.eP_nondegenerate p.val du.1,fun L h x y => ?_⟩
  obtain ⟨σ,hσ,rfl⟩ := h
  rw [P.eP_galois, MonoidHom.mem_ker.mp hσ, Units.val_one, one_mul]

lemma tight_big (d : Big A p) :
    Tight d.pairing (splitImage A p) :=
  ⟨d.alt,d.perfect,fun L => (d.full L).mpr⟩

lemma big_of_ray (b : LinearMap.BilinForm (ZMod p.val) (Space A p))
    (t : Tight b (splitImage A p)) (r : ∀ v, Ray (splitImage A p) v) :
    Nonempty (Big A p) :=
  ⟨⟨b,t.alt,t.nd,fun L => ⟨t.full r L,t.iso L⟩⟩⟩

variable (J : AV ℚ) {F : Type} [Field F] [NumberField F]
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure F)

/-- All of the split image still occurs. -/
structure Rich (p : Nat.Primes) where
  big : Big J p
  reach : ∀ L ∈ splitImage J p, ∃ σ : GalAbs F, GalAbs.restrict i σ ∈ split p ∧
    J.ρₙ p.val (GalAbs.restrict i σ) = L

variable {J i}

local notation "B" => J.bc (algebraMap ℚ F)

lemma Rich.twist (r : Rich J i p)
    (e : (A.bc (algebraMap ℚ F)).toGS ≅ (B).toGS)
    (du : P.IsDuality) (s : P.IsAdjoint P.flip (𝟙 _) (𝟙 _)) : Nonempty (Big A p) := by
  obtain ⟨X⟩ := transport i (A := J) («B» := B) (CategoryTheory.Iso.refl _) p
  obtain ⟨Y⟩ := transport i (A := A) («B» := B) e p
  let L := X.iso.trans Y.iso.symm
  refine big_of_ray _ (tight_pairing p du s) ?_
  rintro w
  obtain ⟨v,rfl⟩ := L.surjective w
  refine ((tight_big r.big).ray_of_full (fun g => (r.big.full g).mp) v).transport L ?_
  intro g hg
  obtain ⟨σ,hσ,rfl⟩ := r.reach g hg
  refine ⟨_, (mem_splitImage ..).mpr ⟨_, hσ,rfl⟩, fun x => Y.iso.injective ?_⟩
  rw [Y.equivariance]
  simp [L,X.equivariance]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
