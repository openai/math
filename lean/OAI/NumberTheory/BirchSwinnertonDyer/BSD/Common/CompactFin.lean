module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open _root_.CategoryTheory CategoryTheory Function

variable (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes)

/-- Finite places above `S`. -/
abbrev SFPlace := { v : FPlace K // v.p ∈ S }

variable {K S}

abbrev SFPlace.toSPlace (v : SFPlace K S) : SPlace K S := .finite v.1 v.2

lemma SFPlace.toSPlace_injective : Injective (SFPlace.toSPlace (K := K) (S := S)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  cases h
  rfl

namespace CRep

variable {R : Type} [CommRing R] (M : CRep R (GalS K S)) (r : Ref K) (i : ℤ)

abbrev finiteLocalH := (v : SFPlace K S) → (M.loc r v.toSPlace).H i

abbrev infiniteLocalH := (v : IPlace K) → (M.loc r (.infinite v)).H i

def localFromFinite : M.finiteLocalH r i →ₗ[R] M.localH r i :=
  (M.localHEquiv r i).symm.toLinearMap ∘ₗ LinearMap.pi (fun v =>
    v.cases (finite := fun w hw => LinearMap.proj (⟨w,hw⟩ : SFPlace K S))
      (infinite := fun _ => 0))

def localToFinite : M.localH r i →ₗ[R] M.finiteLocalH r i :=
  LinearMap.pi (fun v => (M.localProj r v.toSPlace i).hom)

def localToInfinite : M.localH r i →ₗ[R] M.infiniteLocalH r i :=
  LinearMap.pi (fun v => (M.localProj r (.infinite v) i).hom)

/-- Contribution of finite places to compact cohomology. -/
def toCompactFin : M.finiteLocalH r i →ₗ[R] M.Hc r (i+1) :=
  (M.toCompact r i).hom ∘ₗ M.localFromFinite r i

/-- Localization at the infinite places. -/
def locInfiniteH : M.H i →ₗ[R] M.infiniteLocalH r i :=
  M.localToInfinite r i ∘ₗ (M.locH r i).hom

def locFiniteH : M.H i →ₗ[R] M.finiteLocalH r i :=
  M.localToFinite r i ∘ₗ (M.locH r i).hom

lemma locInfiniteH_apply (x : M.H i) (v : IPlace K) :
    M.locInfiniteH r i x v = M.locAtH r (.infinite v) i x :=
  M.localHEquiv_locH r i x (.infinite v)

lemma locFiniteH_apply (x : M.H i) (v : SFPlace K S) :
    M.locFiniteH r i x v = M.locAtH r (.finite v.1) i x :=
  M.localHEquiv_locH r i x v.toSPlace

lemma localFromFinite_finite (x : M.finiteLocalH r i) (v : SFPlace K S) :
    M.localProj r v.toSPlace i (M.localFromFinite r i x) = x v := by
  rw [← localHEquiv_apply, localFromFinite, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

lemma localFromFinite_infinite (x : M.finiteLocalH r i) (v : IPlace K) :
    M.localProj r (.infinite v) i (M.localFromFinite r i x) = 0 := by
  rw [← localHEquiv_apply, localFromFinite, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

lemma localToFinite_from (x : M.finiteLocalH r i) :
    M.localToFinite r i (M.localFromFinite r i x) = x :=
  funext (M.localFromFinite_finite r i x)

lemma localToInfinite_from (x : M.finiteLocalH r i) :
    M.localToInfinite r i (M.localFromFinite r i x) = 0 :=
  funext (M.localFromFinite_infinite r i x)

lemma eq_localFromFinite {y : M.localH r i} {x : M.finiteLocalH r i} :
    y = M.localFromFinite r i x ↔
      M.localToFinite r i y = x ∧ M.localToInfinite r i y = 0 := by
  constructor
  · rintro rfl
    exact ⟨M.localToFinite_from r i _, M.localToInfinite_from r i _⟩
  · rintro ⟨rfl,h⟩
    refine M.localH_ext r (fun v => v.cases (finite := ?_) (infinite := ?_))
    · exact fun w hw => (M.localFromFinite_finite r i (M.localToFinite r i y) ⟨w,hw⟩).symm
    · exact fun w => (congrFun h w).trans (M.localFromFinite_infinite r i _ w).symm

lemma localFromFinite_sum [Fintype (SFPlace K S)] (x : M.finiteLocalH r i) :
    M.localFromFinite r i x =
      ∑ v : SFPlace K S, M.localIncl r v.toSPlace i (x v) := by
  refine M.localH_ext r (fun v => v.cases (finite := ?_) (infinite := ?_))
  · intro w hw
    rw [map_sum, Finset.sum_eq_single_of_mem (⟨w,hw⟩ : SFPlace K S) (Finset.mem_univ _)]
    · exact (M.localFromFinite_finite r i x ⟨w,hw⟩).trans
        (ConcreteCategory.congr_hom (M.localIncl_proj r _ i) _).symm
    · intro v _ h
      exact ConcreteCategory.congr_hom (M.localIncl_proj_ne r
        (SFPlace.toSPlace_injective.ne h) i) _
  · intro w
    rw [localFromFinite_infinite, map_sum]
    exact (Finset.sum_eq_zero fun v _ => ConcreteCategory.congr_hom
      (M.localIncl_proj_ne r (show v.toSPlace ≠ .infinite w by intro h; cases h) i) _).symm

lemma toCompactFin_sum [Fintype (SFPlace K S)] (x : M.finiteLocalH r i) :
    M.toCompactFin r i x =
      ∑ v : SFPlace K S, M.toCompactAt r v.toSPlace i (x v) := by
  change M.toCompact r i (M.localFromFinite r i x) = _
  rw [localFromFinite_sum, map_sum]
  rfl

lemma toCompactFin_single [DecidableEq (SFPlace K S)] (v : SFPlace K S)
    (x : (M.loc r v.toSPlace).H i) :
    M.toCompactFin r i (Pi.single v x) = M.toCompactAt r v.toSPlace i x := by
  let := Fintype.ofFinite (SFPlace K S)
  rw [toCompactFin_sum, Finset.sum_eq_single_of_mem v (Finset.mem_univ _), Pi.single_eq_same]
  intro w _ h
  rw [Pi.single_eq_of_ne h, map_zero]

lemma toCompactFin_naturality {N : CRep R (GalS K S)} (f : M ⟶ N) (x : M.finiteLocalH r i) :
    N.toCompactFin r i (fun v => (f.loc r v.toSPlace).H i (x v)) =
      f.Hc r (i+1) (M.toCompactFin r i x) := by
  let := Fintype.ofFinite (SFPlace K S)
  rw [toCompactFin_sum, toCompactFin_sum, map_sum]
  exact Finset.sum_congr rfl fun v _ =>
    ConcreteCategory.congr_hom (toCompactAt_naturality r f v.toSPlace i) _

/-- Kernel of `u_i`. -/
lemma toCompactFin_eq_zero_iff (x : M.finiteLocalH r i) :
    M.toCompactFin r i x = 0 ↔
      ∃ y, M.locFiniteH r i y = x ∧ M.locInfiniteH r i y = 0 :=
  ((M.loc_exact₃ r i).ex _).trans (exists_congr fun _ => M.eq_localFromFinite r i)

lemma exact_toCompactFin (h : Surjective (M.locInfiniteH r i)) :
    Exact (M.toCompactFin r i) (M.fromCompact r (i+1)) := by
  intro x
  rw [(M.loc_exact₁ r i).ex]
  refine ⟨?_, ?_⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := h (M.localToInfinite r i y)
    have hw : M.localToInfinite r i (y - M.locH r i z) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hz.symm
    refine ⟨M.localToFinite r i (y - M.locH r i z), ?_⟩
    change M.toCompact r i (M.localFromFinite r i _) = _
    rw [← (M.eq_localFromFinite r i).mpr ⟨rfl,hw⟩, map_sub,
      ((M.loc_exact₃ r i).ex _).mpr ⟨z,rfl⟩, sub_zero]
  · rintro ⟨w,rfl⟩
    exact ⟨_,rfl⟩

lemma toCompactFin_surjective (h : Surjective (M.locInfiniteH r i))
    (h' : Injective (M.locH r (i+1))) :
    Surjective (M.toCompactFin r i) := by
  intro x
  refine (M.exact_toCompactFin r i h x).mp ?_
  apply h'
  rw [map_zero]
  exact ((M.loc_exact₂ r (i+1)).ex _).mpr ⟨x,rfl⟩

/-- If a five-term sequence is exact at the three interior terms,
the cardinality at the middle term is the product of those of the
cokernel on the left and kernel on the right. -/
lemma card_mid_five {A B C D E : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    [Module R A] [Module R B] [Module R C] [Module R D] [Module R E]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (s : C →ₗ[R] D) (t : D →ₗ[R] E)
    (hfg : Exact f g) (hgs : Exact g s) (hst : Exact s t) :
    Nat.card (B ⧸ f.range) * Nat.card t.ker = Nat.card C := by
  rw [← hfg.linearMap_ker_eq, Nat.card_congr g.quotKerEquivRange.toEquiv,
    ← hgs.linearMap_ker_eq, hst.linearMap_ker_eq,
    ← Nat.card_congr s.quotKerEquivRange.toEquiv,
    ← Submodule.card_eq_card_quotient_mul_card]

/-- If localization to archimedean places is onto in degree `i`, its
kernel in degree `i+1` is accounted for by the adjacent finite-place
maps to compact cohomology. -/
lemma card_toCompactFin (h : Surjective (M.locInfiniteH r i)) :
    Nat.card (M.Hc r (i+1) ⧸ (M.toCompactFin r i).range) *
      Nat.card (M.toCompactFin r (i+1)).ker =
      Nat.card (M.locInfiniteH r (i+1)).ker := by
  let j := i+1
  let U := (M.locInfiniteH r j).ker
  let g := (M.fromCompact r j).hom.codRestrict U (fun x => by
    change M.localToInfinite r j (M.locH r j (M.fromCompact r j x)) = 0
    rw [((M.loc_exact₂ r j).ex _).mpr ⟨x,rfl⟩, map_zero])
  apply card_mid_five _ g ((M.locFiniteH r j).domRestrict U)
  · exact fun x => Subtype.ext_iff.trans (M.exact_toCompactFin r i h x)
  · intro y
    change M.localToFinite r j (M.locH r j y) = 0 ↔ _
    refine (and_iff_left (show M.localToInfinite r j (M.locH r j y) = 0 from y.2)).symm.trans ?_
    rw [← M.eq_localFromFinite r j, map_zero, (M.loc_exact₂ r j).ex]
    exact exists_congr (fun x => (show g x = y ↔ _ from Subtype.ext_iff).symm)
  · intro x
    rw [toCompactFin_eq_zero_iff]
    constructor
    · rintro ⟨y,h₁,h₂⟩
      exact ⟨⟨y,h₂⟩,h₁⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,hy,y.prop⟩

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
