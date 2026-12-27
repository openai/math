module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilCores
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Induction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Tau
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Perm

/-!
# Permutation modules

Finite Galois sets from finite extensions. Permutation lattice and Shapiro.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends
open Common Hodge

variable {p : Nat.Primes} (K : Base p)

abbrev subgroup := K.iota.toMonoidHom.range
abbrev Sites := Gp p ⧸ subgroup K

namespace Site

scoped instance : Finite (Sites K) :=
  (subgroup K).quotient_finite_of_isOpen K.openEmbedding_iota.isOpen_range

scoped instance : Fintype (Sites K) := Fintype.ofFinite _

scoped instance : IsDiscreteAction (Gp p) (Sites K) := by
  have : DiscreteTopology (Sites K) :=
    QuotientGroup.discreteTopology K.openEmbedding_iota.isOpen_range
  constructor
  intro i g
  exact ((continuous_id.smul (continuous_const (y := i))).tendsto g)
    ((isOpen_discrete {g • i}).mem_nhds rfl)

end Site
open scoped Site

def center : Sites K := ↑(1 : Gp p)

-- Variant of GalAbs.cosetEquiv.
def emb : Sites K ≃ (K →ₐ[ℚ_[p]] PadicAlgCl p) := by
  let i := IsScalarTower.toAlgHom ℚ_[p] K (PadicAlgCl p)
  let f (σ : Gp p) := σ.toAlgHom.comp i
  have h (σ τ : Gp p) :
      (QuotientGroup.leftRel (subgroup K)) σ τ ↔ f σ = f τ := by
    rw [QuotientGroup.leftRel_apply, subgroup, K.iota_range,
      IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h
      ext x
      change σ (i x) = τ _
      simpa using (congrArg σ (h (i x) ⟨_,rfl⟩)).symm
    · rintro h _ ⟨x,rfl⟩
      have hx : σ (i x) = τ (i x) := DFunLike.congr_fun h x
      change (σ⁻¹ * τ) (i x) = i x
      rw [AlgEquiv.mul_apply, ← hx]
      simp
  refine Equiv.ofBijective (Quotient.lift f fun σ τ => (h σ τ).mp) ⟨?_,?_⟩
  · rintro ⟨σ⟩ ⟨τ⟩ e; exact Quotient.sound ((h σ τ).mpr e)
  · intro j
    obtain ⟨σ,hσ⟩ := exists_gal_postcomp i j
    exact ⟨⟦σ⟧, AlgHom.ext hσ⟩

lemma emb_mk (g : Gp p) (x : K) :
    emb K (g : Sites K) x = g (algebraMap _ _ x) := rfl

lemma sites_card : Fintype.card (Sites K) = Module.finrank ℚ_[p] K :=
  (Fintype.card_congr (emb K)).trans (AlgHom.card ..)

abbrev triv (p : Nat.Primes) (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    CRep R (Gp p) :=
  CRep.of (Representation.trivial R (Gp p) R) continuous_snd

abbrev perm (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    CRep R (Gp p) :=
  (triv p R).perm (Sites K)

abbrev P : CRep ℚ_[p] (Gp p) := perm K ℚ_[p]

lemma finite_range : (Set.range (P K).ρ).Finite := by
  let f (e : Equiv.Perm (Sites K)) : P K →ₗ[ℚ_[p]] P K :=
    LinearMap.pi (fun i => LinearMap.proj (e i))
  exact (Set.finite_range f).subset (by rintro _ ⟨g,rfl⟩; exact ⟨MulAction.toPerm g⁻¹,rfl⟩)

lemma character_P (g : Gp p) :
    (P K).ρ.character g = Representation.permCount (subgroup K) g := by
  let e : (P K).ρ.Equiv (Representation.perm ℚ_[p] (subgroup K)) :=
    Representation.permFunEquiv ℚ_[p] (Gp p) (Sites K)
  have : (subgroup K).FiniteIndex := ⟨(Nat.card_pos (α := Sites K)).ne'⟩
  rw [Representation.char_iso e, Representation.character_perm]

abbrev pinc : CRep.SHom (algebraMap ℤ_[p] ℚ_[p]) (perm K ℤ_[p]) (P K) where
  hom :=
    { toFun := fun x i => algebraMap _ _ (x i)
      map_add' := fun _ _ => funext fun _ => map_add (algebraMap _ _) _ _
      map_smul' := fun _ _ => funext fun _ => map_mul (algebraMap _ _) _ _ }
  comm _ _ := rfl
  cont := continuous_pi (fun i => continuous_subtype_val.comp (continuous_apply i))

abbrev lattice : (P K).ZLattice p where
  T := perm K ℤ_[p]
  inc := pinc K
  injective := fun _ _ h => funext fun i => PadicInt.ext (congrFun h i)
  span := by
    classical
    refine top_unique (((Pi.basisFun ℚ_[p] (Sites K)).span_eq.ge).trans
      (Submodule.span_mono ?_))
    rintro _ ⟨i,rfl⟩
    exact ⟨Pi.single i 1, funext fun j => by
      change (algebraMap ℤ_[p] ℚ_[p]) ((Pi.single i 1 : Sites K → ℤ_[p]) j) = _
      simp [Pi.single_apply]⟩

lemma stab : MulAction.stabilizer (Gp p) (center K) = subgroup K :=
  MulAction.stabilizer_quotient _

open _root_.CategoryTheory CategoryTheory CRep Function
section
variable {R : Type} [CommRing R]
    (M : CRep R (Gp p)) {N : CRep R (GalAbs K)}

private lemma shapiro_aux (e : M.res K.iota ≅ N) :
    Bijective (mapH1 K.iota ((M.permEval K.iota (center K) (stab K)) ≫ e.hom)) := by
  let u := M.permEval K.iota (center K) (stab K)
  let S := ((HFunctor R _ 1).mapIso
    (M.permCoind K.iota K.openEmbedding_iota (center K) (stab K))) ≪≫
    shapiroH K.iota K.openEmbedding_iota _ 1
  let T := S ≪≫ (HFunctor R _ 1).mapIso e
  have t : mapH K.iota (u ≫ e.hom) 1 = T.hom := by
    rw [mapH_post, ← coindLift_shapiroH K.iota K.openEmbedding_iota]
    rfl
  let a := ((M.perm (Sites K)).h1Equiv.symm.trans T.toLinearEquiv).trans N.h1Equiv
  have eq : (mapH1 K.iota (u ≫ e.hom) : _ → _) = a := by
    ext x
    obtain ⟨x,rfl⟩ := (M.perm (Sites K)).h1Equiv.surjective x
    rw [← h1Equiv_map, t]
    simp [a]
    rfl
  exact eq.symm ▸ a.bijective
end

section
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R]

abbrev localLine (n : ℤ) :
    (CRep.line (tateChar ℚ_[p] p R n)).res K.iota ≅ CRep.line (tateChar K p R n) :=
  (triv p R).tateTwistRes p K.iota
    (fun g => cyc_restrict p _ _ K.clos.toRingEquiv.toRingHom (K.iota_apply g)) n

abbrev eval (n : ℤ) :
    ((perm K R).tateTwist p n).res K.iota ⟶ CRep.line (tateChar K p R n) :=
  (CRep.line (tateChar ℚ_[p] p R n)).permEval K.iota (center K) (stab K) ≫ (localLine K R n).hom

@[no_expose] def shapiro (n : ℤ) :
    ((perm K R).tateTwist p n).H1 ≃ₗ[R] (CRep.line (tateChar K p R n)).H1 :=
  LinearEquiv.ofBijective (mapH1 K.iota (eval K R n))
    (shapiro_aux K (CRep.line (tateChar ℚ_[p] p R n)) (localLine K R n))

lemma shapiro_apply (n : ℤ) (x) :
    shapiro K R n x = mapH1 K.iota (eval K R n) x := by rfl
end

lemma torsion_free_H1 : Module.IsTorsionFree ℤ_[p] (perm K ℤ_[p]).H1 := by
  let M := triv p ℤ_[p]
  let E := LinearEquiv.ofBijective _ (shapiro_aux K M (Iso.refl _))
  constructor
  intro r hr x y h
  have he : r • E x = r • E y := by rw [← map_smul, ← map_smul]; exact congrArg E h
  apply E.injective
  revert he
  generalize E x = a
  generalize E y = b
  obtain ⟨u,rfl⟩ := H1.mk_surjective a
  obtain ⟨v,rfl⟩ := H1.mk_surjective b
  rw [← map_smul, ← map_smul, H1.mk_eq_mk_iff]
  rintro ⟨z,hz⟩
  apply congrArg H1.mk
  refine Z1.ext fun g => hr.1 ?_
  have t := DFunLike.congr_fun hz g
  exact sub_eq_zero.mp (t.symm.trans (sub_self z))

variable {K} {L : Base p}

def down (h : K ≤ L) : Sites L → Sites K :=
  Quotient.lift (fun g => ↑g) (fun g g' hg => Quotient.sound (by
    change (QuotientGroup.leftRel (subgroup L)) g g' at hg
    change (QuotientGroup.leftRel (subgroup K)) g g'
    rw [QuotientGroup.leftRel_apply] at hg ⊢
    obtain ⟨x,hx⟩ := hg
    exact ⟨_, (K.iota_res L h x).trans hx⟩))

lemma down_smul (h : K ≤ L) (g : Gp p) (x : Sites L) :
    down h (g • x) = g • down h x := by
  obtain ⟨x⟩ := x
  rfl

lemma down_center (h : K ≤ L) :
    down h (center L) = center K := rfl

open scoped Classical in
lemma down_card [Algebra K L] [IsScalarTower K L (PadicAlgCl p)]
    (h : K ≤ L) (y : Sites K) :
    Fintype.card {x // down h x = y} = Module.finrank K L := by
  have e (z : Sites K) : Fintype.card {x // down h x = z} =
      Fintype.card {x // down h x = y} := by
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (Gp p) z y
    refine Fintype.card_congr (Equiv.subtypeEquiv (MulAction.toPerm g) (fun x => ?_))
    rw [← hg, MulAction.toPerm_apply, down_smul]
    exact (MulAction.toPerm g).injective.eq_iff.symm
  have := Fintype.card_congr (Equiv.sigmaFiberEquiv (down h))
  have ht := K.toEmbedded.tower₂ L.toEmbedded
  rw [Fintype.card_sigma, sites_card, ← Module.finrank_mul_finrank ℚ_[p] K L,
    Finset.sum_congr rfl (fun z _ => e z), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, sites_card] at this
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos this

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

abbrev pull (h : K ≤ L) : perm K R ⟶ perm L R where
  hom := LinearMap.pi fun i => LinearMap.proj (down h i)
  comm g x := funext fun i => congrArg x (down_smul h g⁻¹ i).symm
  cont := continuous_pi fun _ => continuous_apply _

section
variable [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R]

lemma shapiro_pull (h : K ≤ L) (n : ℤ)
    (φ : GalAbs L →ₜ* GalAbs K) (hφ : ∀ g, K.iota (φ g) = L.iota g)
    (f : (CRep.line (tateChar K p R n)).res φ ⟶ CRep.line (tateChar L p R n))
    (hf : ∀ x : R, f x = x) (x : ((perm K R).tateTwist p n).H1) :
    shapiro L R n (((pull R h).tateTwist p n).H1 x) =
      mapH1 φ f (shapiro K R n x) := by
  obtain ⟨z,rfl⟩ := H1.mk_surjective x
  rw [Hom.H1_mk, shapiro_apply, shapiro_apply, mapH1_mk, mapH1_mk, mapH1_mk]
  apply congrArg H1.mk
  ext g
  change z (L.iota g) (down h (center L)) = f (z (K.iota (φ g)) (center K))
  rw [hf, down_center, hφ]

end

open scoped Classical

omit [TopologicalSpace R] [IsTopologicalRing R] in
lemma fiber_sum [Algebra K L] [IsScalarTower K L (PadicAlgCl p)]
    (h : K ≤ L) (f : Sites K → R) (j : Sites K) :
    ∑ i, (if down h i = j then f (down h i) else 0) = (Module.finrank K L : R) * f j := by
  simp only [← Finset.sum_filter]
  rw [Finset.sum_congr rfl (g := fun _ => f j) (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
    Finset.sum_const, ← Fintype.card_subtype, down_card, nsmul_eq_mul]

abbrev push (h : K ≤ L) : perm L R ⟶ perm K R where
  hom :=
    { toFun := fun x j => ∑ i, if down h i = j then x i else 0
      map_add' := fun x y => funext fun j => by simp [← Finset.sum_filter, Finset.sum_add_distrib]
      map_smul' := fun r x => funext fun j => by simp [← Finset.sum_filter, Finset.mul_sum] }
  comm g x := funext fun j => by
    change ∑ i, (if down h i = j then x (g⁻¹ • i) else 0) =
      ∑ i, (if down h i = g⁻¹ • j then x i else 0)
    apply Fintype.sum_equiv (MulAction.toPerm g⁻¹)
    intro i
    rw [MulAction.toPerm_apply, down_smul]
    exact if_congr (MulAction.toPerm g⁻¹).injective.eq_iff.symm rfl rfl
  cont := continuous_pi fun j => continuous_finsetSum _ fun i _ => by
    by_cases he : down h i = j
    · simpa [he] using continuous_apply i
    · simp [he, continuous_const]

lemma push_pull [Algebra K L] [IsScalarTower K L (PadicAlgCl p)]
    (h : K ≤ L) (x : perm K R) :
    push R h (pull R h x) = (Module.finrank K L : R) • x :=
  funext (fiber_sum R h x)

lemma pull_dot (h : K ≤ L) (x : perm K R) (y : perm L R) :
    ∑ i, pull R h x i * y i = ∑ j, x j * push R h y j := by
  change ∑ i, x (down h i) * y i =
    ∑ j, x j * ∑ i, if down h i = j then y i else 0
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

lemma push_inc (h : K ≤ L) (x : perm L ℤ_[p]) :
    push ℚ_[p] h (pinc L x) = pinc K (push ℤ_[p] h x) := by
  ext j
  change ∑ i, (if down h i = j then algebraMap ℤ_[p] ℚ_[p] (x i) else 0) =
    algebraMap _ _ (∑ i, if down h i = j then x i else 0)
  simp only [← Finset.sum_filter, map_sum]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends
