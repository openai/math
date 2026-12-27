module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerLoc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1GalRam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BoundedAt

/-!
# Local conditions and Selmer subgroups

Local conditions on H¹ for a Tate module or the p-power torsion module:
* at finite places the Kummer image of the *bounded* subgroup
  (of its completion in the Tate module case);
* at infinite places all of H¹ in the Tate module case,
  the Kummer image in the finite coefficient case.

Definitions both for the absolute Galois group, and for arbitrary models
of the coefficients with action through restricted ramification
(then imposing local conditions at the specified primes and infinity).

For AVs, boundedness imposes no restriction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory

variable {K : Type} [Field K]

namespace GS

section Local
variable [CharZero K] {F : Type} [NontriviallyNormedField F] [CharZero F] [Algebra K F]
    (G : GS K) [G.FiniteType] [G.IsSmooth] [G.GeomConnected]
    (p : Nat.Primes) (n : ℕ) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)

/-- Kummer for bounded points after base change. -/
def kummerPowBounded :
    ModPow p n (G.boundedOver F) →ₗ[ℤ_[p]]
      ((G.torsGalP p n).res (GalAbs.restrict i)).H1 :=
  (G.kummerPowLoc p n i).comp (ModPow.map p n (G.boundedOver F).subtype)

/-- Completed Kummer for bounded points after base change. -/
def kummerBounded :
    PadicCompletion p (G.boundedOver F) →ₗ[ℤ_[p]]
      ((G.TpRep p).res (GalAbs.restrict i)).H1 :=
  (G.kummerLocCompletion p i).comp (PadicCompletion.map p (G.boundedOver F).subtype)

lemma kummerPowBounded_mk (x : G.boundedOver F) :
    G.kummerPowBounded p n i (ModPow.mk p n x) =
      G.kummerPowLoc p n i (ModPow.mk p n x.val) :=
  congrArg (G.kummerPowLoc p n i) (ModPow.map_mk p n (G.boundedOver F).subtype x)

lemma kummerBounded_of (x : G.boundedOver F) :
    G.kummerBounded p i (PadicCompletion.of p x) =
      G.kummerLoc p i x.val :=
  congrArg (G.kummerLocCompletion p i) (PadicCompletion.map_of p (G.boundedOver F).subtype x)

lemma kummerBounded_proj (x : PadicCompletion p (G.boundedOver F)) :
    ((G.galProj p n).res (GalAbs.restrict i)).H1 (G.kummerBounded p i x) =
      G.kummerPowBounded p n i (PadicCompletion.eval n x) :=
  G.kummerLocCompletion_proj p i n _

lemma range_kummerPowBounded_le :
    (G.kummerPowBounded p n i).range ≤ (G.kummerPowLoc p n i).range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, rfl⟩

lemma range_kummerBounded_le :
    (G.kummerBounded p i).range ≤ (G.kummerLocCompletion p i).range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, rfl⟩

end Local

variable [NumberField K] [Places K] (G : GS K)
    [G.FiniteType] [G.IsSmooth] [G.GeomConnected]
    (p : Nat.Primes) (n : ℕ) (r : Ref K)

/-- Finite-level Selmer subgroup. -/
def selmerPowAbs : Submodule ℤ_[p] (G.torsGalP p n).H1 :=
  (⨅ v : FPlace K, (G.kummerPowBounded p n (r (.finite v))).range.comap
      ((G.torsGalP p n).restH1 (r.loc (.finite v)))) ⊓
  (⨅ v : IPlace K, (G.kummerPowLoc p n (r (.infinite v))).range.comap
      ((G.torsGalP p n).restH1 (r.loc (.infinite v))))

lemma mem_selmerPowAbs (c : (G.torsGalP p n).H1) :
    c ∈ G.selmerPowAbs p n r ↔
      (∀ v : FPlace K, (G.torsGalP p n).restH1 (GalAbs.restrict (r (.finite v))) c ∈
        (G.kummerPowBounded p n (r (.finite v))).range) ∧
      (∀ v : IPlace K, (G.torsGalP p n).restH1 (GalAbs.restrict (r (.infinite v))) c ∈
        (G.kummerPowLoc p n (r (.infinite v))).range) := by
  rw [selmerPowAbs, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_iInf]
  rfl

/-- Integral Selmer subgroup. No extra archimedean condition. -/
def selmerAbs : Submodule ℤ_[p] (G.TpRep p).H1 :=
  ⨅ v : FPlace K, (G.kummerBounded p (r (.finite v))).range.comap
    ((G.TpRep p).restH1 (r.loc (.finite v)))

lemma mem_selmerAbs (c : (G.TpRep p).H1) :
    c ∈ G.selmerAbs p r ↔
      ∀ v : FPlace K, (G.TpRep p).restH1 (GalAbs.restrict (r (.finite v))) c ∈
        (G.kummerBounded p (r (.finite v))).range := by
  rw [selmerAbs, Submodule.mem_iInf]
  rfl

end GS

namespace CRep
variable [NumberField K] [Places K] {G : GS K}
    [G.FiniteType] [G.IsSmooth] [G.GeomConnected]
    {s : Set Nat.Primes} {p : Nat.Primes} {n : ℕ}
    (M : CRep ℤ_[p] (GalRam K s))

section Pow
variable (e : M.absGal ≅ G.torsGalP p n) (r : Ref K)

/-- Finite-level Kummer map with coefficients modeled on `M`. -/
def kummerPowLoc (v : Place K) :
    ModPow p n (G.pts v.Completion) →ₗ[ℤ_[p]] (M.loc r v).H1 :=
  (h1Congr (M.inflateLocIso e r v)).symm.toLinearMap.comp
    (G.kummerPowLoc p n (r v))

lemma kummerPowLoc_inflate (v : Place K) (x : ModPow p n (G.pts v.Completion)) :
    h1Congr (M.inflateLocIso e r v) (M.kummerPowLoc e r v x) =
      G.kummerPowLoc p n (r v) x :=
  LinearEquiv.apply_symm_apply _ _

lemma kummerPowLoc_injective (v : Place K) :
    Function.Injective (M.kummerPowLoc e r v) := by
  intro x y h
  apply G.kummerPowLoc_injective p n (r v)
  exact (M.kummerPowLoc_inflate e r v x).symm.trans
    ((congrArg _ h).trans (M.kummerPowLoc_inflate e r v y))

/-- Finite-level Kummer map on bounded points with coefficients modeled on `M`. -/
def kummerPowBounded (v : FPlace K) :
    ModPow p n (G.boundedOver v.Completion) →ₗ[ℤ_[p]] (M.loc r (.finite v)).H1 :=
  (h1Congr (M.inflateLocIso e r (.finite v))).symm.toLinearMap.comp
    (G.kummerPowBounded p n (r (.finite v)))

lemma kummerPowBounded_inflate (v : FPlace K) (x : ModPow p n (G.boundedOver v.Completion)) :
    h1Congr (M.inflateLocIso e r (.finite v)) (M.kummerPowBounded e r v x) =
      G.kummerPowBounded p n (r (.finite v)) x :=
  LinearEquiv.apply_symm_apply _ _

lemma kummerPowBounded_apply (v : FPlace K) (x : ModPow p n (G.boundedOver v.Completion)) :
    M.kummerPowBounded e r v x =
      M.kummerPowLoc e r (.finite v) (ModPow.map p n (G.boundedOver v.Completion).subtype x) := rfl

lemma kummerPowBounded_mk (v : FPlace K) (x : G.boundedOver v.Completion) :
    M.kummerPowBounded e r v (ModPow.mk p n x) =
      M.kummerPowLoc e r (.finite v) (ModPow.mk p n x.val) := by
  rw [kummerPowBounded_apply, ModPow.map_mk]
  rfl

end Pow

section Integral
variable (e : M.absGal ≅ G.TpRep p) (r : Ref K)

/-- Completed Kummer map with coefficients modeled on `M`. -/
def kummerLoc (v : Place K) :
    PadicCompletion p (G.pts v.Completion) →ₗ[ℤ_[p]] (M.loc r v).H1 :=
  (h1Congr (M.inflateLocIso e r v)).symm.toLinearMap.comp
    (G.kummerLocCompletion p (r v))

lemma kummerLoc_inflate (v : Place K) (x : PadicCompletion p (G.pts v.Completion)) :
    h1Congr (M.inflateLocIso e r v) (M.kummerLoc e r v x) =
      G.kummerLocCompletion p (r v) x :=
  LinearEquiv.apply_symm_apply _ _

lemma kummerLoc_injective (v : Place K) :
    Function.Injective (M.kummerLoc e r v) := by
  intro x y h
  apply G.kummerLocCompletion_injective p (r v)
  exact (M.kummerLoc_inflate e r v x).symm.trans
    ((congrArg _ h).trans (M.kummerLoc_inflate e r v y))

/-- Completed Kummer map on bounded points with coefficients modeled on `M`. -/
def kummerBounded (v : FPlace K) :
    PadicCompletion p (G.boundedOver v.Completion) →ₗ[ℤ_[p]] (M.loc r (.finite v)).H1 :=
  (h1Congr (M.inflateLocIso e r (.finite v))).symm.toLinearMap.comp
    (G.kummerBounded p (r (.finite v)))

lemma kummerBounded_inflate (v : FPlace K) (x : PadicCompletion p (G.boundedOver v.Completion)) :
    h1Congr (M.inflateLocIso e r (.finite v)) (M.kummerBounded e r v x) =
      G.kummerBounded p (r (.finite v)) x :=
  LinearEquiv.apply_symm_apply _ _

lemma kummerBounded_apply (v : FPlace K) (x : PadicCompletion p (G.boundedOver v.Completion)) :
    M.kummerBounded e r v x =
      M.kummerLoc e r (.finite v) (PadicCompletion.map p (G.boundedOver v.Completion).subtype x) := rfl

lemma kummerBounded_of (v : FPlace K) (x : G.boundedOver v.Completion) :
    M.kummerBounded e r v (PadicCompletion.of p x) =
      M.kummerLoc e r (.finite v) (PadicCompletion.of p x.val) := by
  rw [kummerBounded_apply, PadicCompletion.map_of]
  rfl

end Integral

section Reduction
variable {M} {N : CRep ℤ_[p] (GalRam K s)}
    (e : M.absGal ≅ G.TpRep p) (f : N.absGal ≅ G.torsGalP p n)
    (u : M ⟶ N) (h : u.absGal ≫ f.hom = e.hom ≫ G.galProj p n)
    (r : Ref K)

include h

lemma kummerLoc_reduce (v : Place K) (x : PadicCompletion p (G.pts v.Completion)) :
    (u.loc r v).H1 (M.kummerLoc e r v x) =
      N.kummerPowLoc f r v (PadicCompletion.eval n x) := by
  apply (h1Congr (N.inflateLocIso f r v)).injective
  rw [kummerPowLoc_inflate, inflateLocIso_H1_natural e f u _ h, kummerLoc_inflate]
  exact G.kummerLocCompletion_proj p (r v) n x

lemma kummerBounded_reduce (v : FPlace K) (x : PadicCompletion p (G.boundedOver v.Completion)) :
    (u.loc r (.finite v)).H1 (M.kummerBounded e r v x) =
      N.kummerPowBounded f r v (PadicCompletion.eval n x) := by
  rw [kummerBounded_apply, kummerPowBounded_apply, kummerLoc_reduce e f u h,
    PadicCompletion.eval_map]

end Reduction

lemma kummerLoc_of_mk_iff (e : M.absGal ≅ G.TpRep p) (r : Ref K)
    (v : Place K) (x : G.pts v.Completion) (z : (M.loc r v).Z1) :
    M.kummerLoc e r v (PadicCompletion.of p x) = H1.mk z ↔
      G.IsKummerLoc p (r v) x (fun σ => e.hom (z σ)) := by
  rw [← (h1Congr (M.inflateLocIso e r v)).injective.eq_iff, kummerLoc_inflate]
  exact G.kummerLoc_eq_mk_iff p (r v) x (_)

lemma kummerBounded_of_mk_iff (e : M.absGal ≅ G.TpRep p) (r : Ref K)
    (v : FPlace K) (x : G.boundedOver v.Completion) (z : (M.loc r (.finite v)).Z1) :
    M.kummerBounded e r v (PadicCompletion.of p x) = H1.mk z ↔
      G.IsKummerLoc p (r (.finite v)) x.val (fun σ => e.hom (z σ)) := by
  rw [kummerBounded_of, kummerLoc_of_mk_iff]

section Pow
variable (e : M.absGal ≅ G.torsGalP p n) (r : Ref K)

/-- Finite-level Selmer subgroup with restricted ramification. -/
def selmerPow : Submodule ℤ_[p] M.H1 :=
  (⨅ v : FPlace K, ⨅ _ : v.p ∈ s,
    (M.kummerPowBounded e r v).range.comap (M.locH1 r (.finite v))) ⊓
  (⨅ v : IPlace K,
    (M.kummerPowLoc e r (.infinite v)).range.comap (M.locH1 r (.infinite v)))

lemma mem_selmerPow (c : M.H1) :
    c ∈ M.selmerPow e r ↔
      (∀ v : FPlace K, v.p ∈ s →
        M.locH1 r (.finite v) c ∈ (M.kummerPowBounded e r v).range) ∧
      (∀ v : IPlace K,
        M.locH1 r (.infinite v) c ∈ (M.kummerPowLoc e r (.infinite v)).range) := by
  simp only [selmerPow, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]

end Pow

section Integral
variable (e : M.absGal ≅ G.TpRep p) (r : Ref K)

/-- Integral Selmer subgroup with restricted ramification. -/
def selmer : Submodule ℤ_[p] M.H1 :=
  ⨅ v : FPlace K, ⨅ _ : v.p ∈ s,
    (M.kummerBounded e r v).range.comap (M.locH1 r (.finite v))

lemma mem_selmer (c : M.H1) :
    c ∈ M.selmer e r ↔ ∀ v : FPlace K, v.p ∈ s →
      M.locH1 r (.finite v) c ∈ (M.kummerBounded e r v).range := by
  simp only [selmer, Submodule.mem_iInf, Submodule.mem_comap]

end Integral

section Rat
variable {Y : GS ℚ} [Y.FiniteType] [Y.IsSmooth] [Y.GeomConnected]
    (M : CRep ℤ_[p] (GalRam ℚ s))

lemma mem_selmer_rat (e : M.absGal ≅ Y.TpRep p) (r : Ref ℚ) (c : M.H1) :
    c ∈ M.selmer e r ↔ ∀ q ∈ s,
      M.locH1 r (.finite (ratPlace q)) c ∈ (M.kummerBounded e r (ratPlace q)).range :=
  M.mem_selmer e r c

lemma mem_selmerPow_rat (e : M.absGal ≅ Y.torsGalP p n) (r : Ref ℚ) (c : M.H1) :
    c ∈ M.selmerPow e r ↔ (∀ q ∈ s,
      M.locH1 r (.finite (ratPlace q)) c ∈ (M.kummerPowBounded e r (ratPlace q)).range) ∧
      M.locH1 r (.infinite ratInf) c ∈ (M.kummerPowLoc e r (.infinite ratInf)).range := by
  rw [mem_selmerPow]
  exact and_congr Iff.rfl ⟨fun h => h ratInf, fun h _ => h⟩

end Rat
end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
