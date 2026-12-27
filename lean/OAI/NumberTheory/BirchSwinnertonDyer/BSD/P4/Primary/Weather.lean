module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.KIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.MatrixSplitting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.ToV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LeftExact

/-!
# Ranks of candidate Hodge filtrations

`RankMatch` asks for a complex subspace to have the same dimension
as each p-adic F⁰. Exact sequence and transport rules. The transport
rule allows a Gaussian-equivariant isomorphism: just extend the base
field temporarily.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function Module
namespace BSD.P4.Primary

open Common Hodge

/-- F passes the dimension test for the Hodge filtration on V. -/
@[expose] def RankMatch (V : Primary) (F : Submodule ℂ (V.obj.ι → ℂ)) : Prop :=
  ∀ p : Nat.Primes, finrank ℂ F = finrank ℚ_[p] (V.fil p)

variable (A B C : Primary)

lemma deRham (p : Nat.Primes) : IsDR (base p) (A.obj.localRep p).V :=
  ((MatRep.isDR_iff _).mp ((MatRep.drWeights_iff ..).mp (A.height_spec.localRep p)).1).isDR

lemma finrank_dR_card (p : Nat.Primes) :
    finrank ℚ_[p] (A.dR p) = Fintype.card A.obj.ι := by
  refine (A.deRham p).finrank_eq.trans ?_
  exact Module.finrank_fintype_fun_eq_card _

lemma rankMatch_codim (F : Submodule ℂ (A.obj.ι → ℂ)) :
    A.RankMatch F ↔
      ∀ p : Nat.Primes, finrank ℂ ((A.obj.ι → ℂ) ⧸ F) = finrank ℚ_[p] (A.tangent p) := by
  refine forall_congr' fun p => ?_
  have h₁ := F.finrank_quotient_add_finrank
  rw [Module.finrank_fintype_fun_eq_card] at h₁
  have h₂ := (A.tan p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (A.tan_surjective p), finrank_top, A.ker_tan, A.finrank_dR_card] at h₂
  omega

lemma rankMatch_positive {n : ℤ} (h : A.obj.DRWeights 1 n) : A.RankMatch ⊥ := by
  intro p
  have e : A.fil p = ⊥ :=
    ((MatRep.drWeights_iff ..).mp (h.localRep p)).2.2
  rw [e, finrank_bot, finrank_bot]

lemma rankMatch_nonpositive {n : ℤ} (h : A.obj.DRWeights n 0) : A.RankMatch ⊤ := by
  intro p
  have e : A.fil p = ⊤ :=
    ((MatRep.drWeights_iff ..).mp (h.localRep p)).2.1
  rw [e]
  simp [A.finrank_dR_card p]

section Exact

section
variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

private lemma rank_map {f : U →ₗ[K] V} (hf : Function.Injective f) (F : Submodule K U) :
    finrank K (F.map f) = finrank K F := by
  have h : Function.Injective (f.comp F.subtype) := hf.comp F.subtype_injective
  have e := LinearMap.finrank_range_of_inj h
  rwa [LinearMap.range_comp, Submodule.range_subtype] at e

private lemma rank_exact [Module.Finite K V] (f : U →ₗ[K] V) (g : V →ₗ[K] W)
    (hf : Function.Injective f) (he : Exact f g) (F : Submodule K V) :
    finrank K F = finrank K (F.comap f) + finrank K (F.map g) := by
  have h := (g.comp F.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, he.linearMap_ker_eq,
      ← F.finrank_map_subtype_eq (f.range.comap F.subtype), Submodule.map_comap_eq,
      Submodule.range_subtype, inf_comm, ← Submodule.map_comap_eq, rank_map hf, add_comm] at h
  exact h.symm

end

variable (i : A.obj ⟶ B.obj) (q : B.obj ⟶ C.obj)
  (s : Nonempty (Matrix.Splitting i.matrix q.matrix))

include s

lemma fil_rank_exact (p : Nat.Primes) :
    finrank ℚ_[p] (B.fil p) = finrank ℚ_[p] (A.fil p) + finrank ℚ_[p] (C.fil p) := by
  let z := s.some.map (Int.castRingHom ℚ_[p])
  have hf : Function.Injective (i.localV p).hom := z.injective
  have he : Exact (i.localV p).hom (q.localV p).hom := z.exact_iff
  have hg : Surjective (q.localV p).hom := z.surjective

  let f : A.dR p →ₗ[ℚ_[p]] B.dR p := DR.map (base p) (i.localV p)
  let g : B.dR p →ₗ[ℚ_[p]] C.dR p := DR.map (base p) (q.localV p)

  have hi : (B.fil p).comap f = A.fil p :=
    Submodule.ext (fun x => DR.map_mem_fil_iff (K := base p) hf 0 x)
  have hq : (B.fil p).map g = C.fil p :=
    le_antisymm
      (Submodule.map_le_iff_le_comap.mpr (fun _ hx => DR.map_mem_fil (base p) _ hx))
      (fun _ hx => (B.deRham p).fil_surjective hg hx)
  rw [← hi, ← hq]
  exact rank_exact f g (D.map_injective .dr hf) (D.map_exact .dr hf he) _

private lemma arch_rank_exact (F : Submodule ℂ (B.obj.ι → ℂ)) :
    finrank ℂ F = finrank ℂ (F.comap (i.matrix.castInt ℂ).toLin') +
      finrank ℂ (F.map (q.matrix.castInt ℂ).toLin') := by
  let z := s.some.map (Int.castRingHom ℂ)
  exact rank_exact (i.matrix.castInt ℂ).toLin' (q.matrix.castInt ℂ).toLin'
    z.injective z.exact_iff F

/-- Rank comparison along a strict short exact sequence. -/
lemma rankMatch_exact {F : Submodule ℂ (B.obj.ι → ℂ)}
    (hi : A.RankMatch (F.comap (i.matrix.castInt ℂ).toLin'))
    (hq : C.RankMatch (F.map (q.matrix.castInt ℂ).toLin')) : B.RankMatch F := by
  intro p
  rw [arch_rank_exact A B C i q s F, hi p, hq p, fil_rank_exact A B C i q s]

/-- Given rank comparison, strictness of the injection implies strictness
of the surjection. -/
lemma map_eq_of_rankMatch {F : Submodule ℂ (B.obj.ι → ℂ)} {G : Submodule ℂ (C.obj.ι → ℂ)}
    (hi : A.RankMatch (F.comap (i.matrix.castInt ℂ).toLin'))
    (hF : B.RankMatch F) (hG : C.RankMatch G)
    (hq : F.map (q.matrix.castInt ℂ).toLin' ≤ G) :
    F.map (q.matrix.castInt ℂ).toLin' = G := by
  apply Submodule.eq_of_le_of_finrank_le hq
  have e := fil_rank_exact A B C i q s default
  rw [← hi, ← hF, ← hG, arch_rank_exact A B C i q s] at e
  exact (add_left_cancel e).ge

omit s in
private lemma overlap {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module ℂ U] [Module ℂ V]
    (f : U →ₗ[ℂ] V) {F : Submodule ℂ U} {G : Submodule ℂ V}
    (h : G.comap f ≤ F) : (G ⊔ F.map f).comap f = F := by
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mp le_sup_right)
  intro x hx
  obtain ⟨y,hy,_,⟨z,hz,rfl⟩,e⟩ := Submodule.mem_sup.mp (Submodule.mem_comap.mp hx)
  have hx' : x - z ∈ F := h (by rw [Submodule.mem_comap, map_sub, ← e, add_sub_cancel_right]; exact hy)
  simpa using F.add_mem hx' hz

lemma rankMatch_sup {F : Submodule ℂ (A.obj.ι → ℂ)} {G : Submodule ℂ (B.obj.ι → ℂ)}
    (hi : G.comap (i.matrix.castInt ℂ).toLin' ≤ F) (hF : A.RankMatch F)
    (hG : C.RankMatch (G.map (q.matrix.castInt ℂ).toLin')) :
    B.RankMatch (G ⊔ F.map (i.matrix.castInt ℂ).toLin') := by
  apply rankMatch_exact A B C i q s
  · rwa [overlap _ hi]
  · rwa [Submodule.map_sup, ← Submodule.map_comp, ← Matrix.toLin'_mul,
      ← Matrix.castInt_mul, s.some.zero, Matrix.castInt_zero, map_zero,
      Submodule.map_zero, sup_bot_eq]

end Exact

section Gaussian

variable (p : Nat.Primes)

private lemma res_rank (L : Base p) (h : base p ≤ L) :
    finrank ℚ_[p] (A.fil p) = finrank L
      (DR.fil L ((A.obj.localRep p).V.res ((base p).res L h)) 0) := by
  obtain ⟨_, _, hb⟩ := DR.adapted_exists (K := base p) (A.finrank_dR_card p)
  exact (hb.finrank_fil 0).trans ((hb.res (A.deRham p) L h).finrank_fil 0).symm

private lemma dr_rank_mono {L : Base p} {U V : CRep ℚ_[p] (GalAbs L)}
    [Module.Finite ℚ_[p] V] (f : U ⟶ V) (hf : Function.Injective f.hom) :
    finrank L (DR.fil L U 0) ≤ finrank L (DR.fil L V 0) := by
  let g : DR.fil L U 0 →ₗ[L] DR.fil L V 0 :=
    (DR.map L f).restrict fun _ => DR.map_mem_fil L f
  exact LinearMap.finrank_le_finrank_of_injective (f := g) fun _ _ e =>
    Subtype.ext (D.map_injective .dr hf (congrArg Subtype.val e))

open scoped _root_.Matrix

private lemma matrix_injective (e : A.obj.KIso B.obj) (R : Type) [CommRing R] :
    Function.Injective (e.matrix.val.castInt R).mulVec := by
  intro x y h
  have h' := congrArg ((e.matrix.inv.castInt R) *ᵥ ·) h
  simpa [Matrix.mulVec_mulVec, ← Matrix.castInt_mul] using h'

private lemma kIso_rank_le (e : A.obj.KIso B.obj) :
    finrank ℚ_[p] (A.fil p) ≤ finrank ℚ_[p] (B.fil p) := by
  let g := (ratPlace p).loc
  let H := gaussSub.comap g.toMonoidHom g.continuous
  obtain ⟨L,h,hL⟩ := (base p).exists_range_res _ H.isOpen
  rw [res_rank A p L h, res_rank B p L h]

  let r := (base p).res L h
  have c : ((A.obj.localRep p).res r).IsEquivariant ((B.obj.localRep p).res r)
      (e.matrix.val.castInt _) := by
    intro s
    apply e.isKEquivariant p (g (r s))
    change r s ∈ H.toSubgroup
    rw [← hL]
    exact ⟨s,rfl⟩
  exact dr_rank_mono p c.Vhom (matrix_injective A B e ℚ_[p])

lemma rankMatch_transport {F : Submodule ℂ (A.obj.ι → ℂ)} (h : A.RankMatch F)
    (e : A.obj.KIso B.obj) : B.RankMatch (F.map (e.matrix.val.castInt ℂ).toLin') := by
  intro p
  rw [rank_map, h p]
  · exact le_antisymm (kIso_rank_le A B p e) (kIso_rank_le B A p e.symm)
  · exact matrix_injective A B e ℂ

end Gaussian

/-! ## Quotient charts -/

open scoped _root_.Matrix

/-- A matrix of quotient coordinates together with any choice of lifts. -/
structure ArchChart (F : Submodule ℂ (A.obj.ι → ℂ)) {ι : Type} [DecidableEq ι]
    (q : Matrix ι A.obj.ι ℂ) (u : Matrix A.obj.ι ι ℂ) : Prop where
  mem (x) : x ∈ F ↔ q *ᵥ x = 0
  split : q * u = 1

lemma exists_archChart (F : Submodule ℂ (A.obj.ι → ℂ)) :
    ∃ (n : ℕ) (q : Matrix (Fin n) A.obj.ι ℂ) (u : Matrix A.obj.ι (Fin n) ℂ),
      A.ArchChart F q u := by
  let e := (Module.finBasis ℂ ((A.obj.ι → ℂ) ⧸ F)).equivFun
  let f := e.toLinearMap.comp F.mkQ
  have h : Surjective f := e.surjective.comp F.mkQ_surjective
  choose v hv using fun i => h (Pi.single i 1)
  refine ⟨_, f.toMatrix', Matrix.of fun j i => v i j, ?_, ?_⟩
  · intro x
    simp [LinearMap.toMatrix'_mulVec, f]
  · ext i j
    change (f.toMatrix' *ᵥ v j) i = _
    rw [LinearMap.toMatrix'_mulVec, hv, Pi.single_apply, Matrix.one_apply]

variable {A} {F : Submodule ℂ (A.obj.ι → ℂ)} {ι : Type} [DecidableEq ι]
  {q : Matrix ι A.obj.ι ℂ} {u : Matrix A.obj.ι ι ℂ}

lemma ArchChart.annihilates (h : A.ArchChart F q u) (i : ι) {x} (hx : x ∈ F) :
    q i ⬝ᵥ x = 0 :=
  congrFun ((h.mem x).mp hx) i

lemma ArchChart.dot (h : A.ArchChart F q u) (i j : ι) :
    q i ⬝ᵥ u.col j = if i = j then 1 else 0 := by
  change (q * u) i j = _
  rw [h.split, Matrix.one_apply]

lemma ArchChart.finite_basis [Fintype ι] (h : A.ArchChart F q u) (hF : A.RankMatch F)
    (p : Nat.Primes) : Nonempty (Basis ι ℚ_[p] (A.tangent p)) := by
  have he : F = q.toLin'.ker := Submodule.ext h.mem
  have hs : Surjective q.toLin' :=
    fun y => ⟨u *ᵥ y, by rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h.split, Matrix.one_mulVec]⟩
  have hdim : finrank ℚ_[p] (A.tangent p) = Fintype.card ι := by
    rw [← (A.rankMatch_codim F).mp hF p, he,
      (q.toLin'.quotKerEquivOfSurjective hs).finrank_eq, Module.finrank_fintype_fun_eq_card]
  have : Module.Finite ℚ_[p] (A.tangent p) :=
    Module.Finite.of_surjective _ (A.tan_surjective p)
  exact ⟨(finBasisOfFinrankEq _ _ hdim).reindex (Fintype.equivFin ι).symm⟩

end BSD.P4.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
