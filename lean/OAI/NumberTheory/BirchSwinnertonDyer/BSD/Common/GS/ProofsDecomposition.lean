module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AffCoalgebra.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ProofsCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LangPoints

/-!
Descend the torus projector and count the unipotent part.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.GS

variable {K : Type} [Field K]

namespace AffDec

section

variable {V D : Type} [AddCommGroup V] [AddCommGroup D]

/-- The retraction e=s∘a onto the torus has an intrinsic characterization:
e x is the unique y divisible by q such that q y = q x. -/
lemma proj_char (q : ℕ) (a : V →+ D) (s : D →+ V)
    (h : ∀ x, q • s (a x) = q • x) (bij : Function.Bijective (fun z : D => q • z))
    (x y : V) : y = s (a x) ↔ (∃ z, q • z = y) ∧ q • y = q • x := by
  constructor
  · rintro rfl
    obtain ⟨t,ht : q • _ = _⟩ := bij.surjective (a x)
    exact ⟨⟨s t, by rw [← map_nsmul, ht]⟩, h x⟩
  · rintro ⟨⟨z,rfl⟩,hz⟩
    have : q • a z = a x := bij.injective (by rw [← map_nsmul, ← map_nsmul, hz, map_nsmul])
    rw [← this, map_nsmul,h]

end

section

variable {L : Type} [Field L] [Algebra K L]
variable (G : GS K) [G.IsSmooth] [G.GeomConnected]

lemma invariant [IsAlgClosed L] (q : ℕ) (e : G.HomOver G L)
    (h : ∀ x y : G.pts L, y = e.onBase x ↔ (∃ z, q • z = y) ∧ q • y = q • x)
    (σ : Gal(L/K)) : e.gal σ = e := by
  suffices he : ∀ x : G.pts L, (e.gal σ).onBase x = e.onBase x by
    let H := G.bc (algebraMap K L)
    have : AlgebraicGeometry.IsIntegral H.space.scheme.left := H.integral_of_smooth_conn
    have := H.separated_field
    apply (forgetSpace L).map_injective
    exact Sch.hom_ext_ac (X := H.space) (Y := H.space) he
  intro x
  rw [e.gal_onBase, h]
  obtain ⟨⟨y,hy⟩,he⟩ := (h (σ⁻¹ • x) _).mp rfl
  exact ⟨⟨σ • y, by rw [smul_comm,hy]⟩, by rw [smul_comm,he,smul_comm,smul_inv_smul]⟩

end

section
open Preadditive

variable {G T U : GS K} {e : G ⟶ G}

structure Fac (e : G ⟶ G) (T : GS K) where
  a : G ⟶ T
  i : T ⟶ G
  ai : a ≫ i = e
  ia : i ≫ a = 𝟙 T

lemma fac [G.IsSmooth] [G.GeomConnected] [G.FiniteType] [IsAffine G.scheme.left]
    (he : e ≫ e = e) :
    ∃ T, Nonempty (Fac e T) ∧ T.IsSmooth ∧ T.GeomConnected ∧ T.FiniteType ∧
      IsAffine T.scheme.left := by
  obtain ⟨T,a,i,h⟩ := exists_image e
  have := h.mono
  have := h.fpqcExact.epi
  have := h.closed
  refine ⟨T,⟨a,i,h.fac,?_⟩,h.isSmooth,h.geomConnected,h.finiteType,isAffine_of_isAffineHom i.scheme.left⟩
  rw [← cancel_mono i, ← cancel_epi a, Category.id_comp,h.fac,Category.assoc,h.fac,
    ← Category.assoc,h.fac,he]

namespace Fac

variable (t : Fac e T)

lemma ie : t.i ≫ e = t.i := by
  exact (congrArg (t.i ≫ ·) t.ai.symm).trans (by rw [← Category.assoc,t.ia,Category.id_comp])

lemma ea : e ≫ t.a = t.a :=
  (congrArg (· ≫ t.a) t.ai.symm).trans (by rw [Category.assoc,t.ia,Category.comp_id])

include t in
lemma kill (n : ℕ) (hk : n • e = 0) : n • 𝟙 T = 0 := by
  have : n • t.i = 0 := by rw [← t.ie, ← comp_nsmul, hk, Limits.comp_zero]
  rw [← t.ia, ← nsmul_comp, this, Limits.zero_comp]

lemma comp (u : Fac e U) : (t.i ≫ u.a) ≫ (u.i ≫ t.a) = 𝟙 T := by
  rw [Category.assoc, ← Category.assoc u.a, u.ai, t.ea, t.ia]

def iso (u : Fac e U) : T ≅ U := ⟨_,_,t.comp u,u.comp t⟩

variable (u : Fac (𝟙 G - e) U)

def splitProd : G ≅ T.prod U where
  hom := prodLift t.a u.a
  inv := (prodFst T U ≫ t.i) + (prodSnd T U ≫ u.i)
  hom_inv_id := by
    rw [comp_add, ← Category.assoc, prodLift_fst, t.ai, ← Category.assoc, prodLift_snd,
        u.ai, add_sub_cancel]
  inv_hom_id := by
    have h : u.i ≫ t.a = 0 := by
      rw [← u.ie, Category.assoc, sub_comp, Category.id_comp, t.ea, sub_self, Limits.comp_zero]
    have h' : t.i ≫ u.a = 0 := by
      rw [← u.ea, ← Category.assoc, comp_sub, Category.comp_id, t.ie, sub_self, Limits.zero_comp]
    apply prod_ext <;> rw [Category.assoc] <;> simp [t.ia,u.ia,h,h']

def bc (L : Type) [Field L] [Algebra K L] :
    Fac (e.baseChange L) (T.bc (algebraMap K L)) where
  a := t.a.baseChange L
  i := t.i.baseChange L
  ai := by rw [← NatHom.comp_baseChange, t.ai]
  ia := by rw [← NatHom.comp_baseChange,t.ia,NatHom.id_baseChange]

end Fac

local notation "L" => AlgebraicClosure K
local notation "g" => algebraMap K L

lemma torus_of_split [T.IsSmooth] [T.GeomConnected] [T.FiniteType] (h : (T.bc g).Split) :
    T.IsTorus where
  smooth := inferInstance
  finiteType := inferInstance
  geomConnected := inferInstance
  geometric_split {S} _ _ i := by
    let := i.toAlgebra
    let j : L →ₐ[K] S := IsAlgClosed.lift
    rw [show i = j.toRingHom.comp g from j.comp_algebraMap.symm]
    exact h.bc j.toRingHom

variable (G) [G.IsSmooth] [G.GeomConnected] [G.FiniteType]

lemma projector [G.Aff] [PerfectField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    ∃ (m n : ℕ) (e : G ⟶ G), e ≫ e = e ∧ p ^ m • e = p ^ m • 𝟙 G ∧
      Nonempty (Fac (e.baseChange L) (splitTorus L (Fin n))) := by
  have := CharP.of_ringHom_of_ne_zero g p hp.out.ne_zero
  obtain ⟨m,n,a,s,id,q,b⟩ := AffCoalgebra.split_high (G.bc g) p
  obtain ⟨e,he⟩ := hom_descent (a ≫ s)
    (invariant G (p ^ m) _ (fun x y => proj_char _ (a.onPts L) (s.onPts L)
      (fun z => congrArg (fun u => u.onPts L z) q) b x y))
  refine ⟨m,n,e,?_,?_,⟨a,s,he.symm,id⟩⟩
  · apply baseChange_injective («L» := L)
    dsimp only
    rw [NatHom.comp_baseChange, he, Category.assoc, ← Category.assoc s, id,Category.id_comp]
  · apply baseChange_injective («L» := L)
    dsimp only
    rw [NatHom.nsmul_baseChange, NatHom.nsmul_baseChange, he,NatHom.id_baseChange,q]

end

end AffDec

open AffDec Preadditive

public lemma exists_torus_prod_aux [PerfectField K] (hp : 0 < ringChar K)
    (G : GS K) [G.GeomConnected] [G.IsSmooth] [G.FiniteType]
    (h : IsAffine G.scheme.left) :
    ∃ T U : GS K, T.IsTorus ∧ U.GeomConnected ∧ U.IsSmooth ∧ U.FiniteType ∧
      IsAffine U.scheme.left ∧ (∃ m : ℕ, ringChar K ^ m • 𝟙 U = 0) ∧
      Nonempty (G ≅ T.prod U) := by
  have : G.Aff := (Sch.aff_iff_model _).mpr h
  have : NeZero (ringChar K) := ⟨hp.ne'⟩
  have := CharP.char_is_prime_of_pos K (ringChar K)
  obtain ⟨m,n,e,he,q,⟨s⟩⟩ := projector G (ringChar K)
  obtain ⟨T,⟨t⟩,_,_,_,_⟩ := fac he
  have e' : (𝟙 G - e) ≫ (𝟙 G - e) = 𝟙 G - e := by
    rw [sub_comp, Category.id_comp, comp_sub, Category.comp_id, he,sub_self,sub_zero]
  obtain ⟨U,⟨u⟩,us,uc,uf,ua⟩ := fac e'
  refine ⟨T,U, torus_of_split ⟨n,⟨(t.bc _).iso s⟩⟩,uc,us,uf,ua,⟨m,u.kill _ ?_⟩,⟨t.splitProd u⟩⟩
  rw [smul_sub, q, sub_self]

namespace AffCount

/-! Descent of an additive character: evaluate in the tensor product,
then postcompose with a linear functional. -/

open scoped TensorProduct
open Algebra.TensorProduct AffCoalgebra

section

variable {G : GS K} {L : Type} [Field L] [Algebra K L]
variable {R S : Type} [CommRing R] [CommRing S]
variable (u : G.bc (algebraMap K L) ⟶ Ga L)

section

variable [Algebra K R] [Algebra K S]

def left : L →ₐ[K] L ⊗[K] R := includeLeft
def right : R →ₐ[K] L ⊗[K] R := includeRight

lemma sq_map :
    ((right (K := K) (L := L)).toRingHom).comp (algebraMap K R) =
      left.toRingHom.comp (algebraMap K L) := right.comp_algebraMap.trans left.comp_algebraMap.symm

def lift : G.pts R →+ (L ⊗[K] R) :=
  (u.app left.toRingHom).comp (G.map _ sq_map)

omit [Algebra K S] in
lemma probe (x : G.pts R) (j : L →+* S) (i : R →+* S)
    (w : i.comp (algebraMap K R) = j.comp (algebraMap K L))
    (h : (L ⊗[K] R) →+* S)
    (hl : h.comp left.toRingHom = j) (hr : h.comp right.toRingHom = i) :
    h (lift u x) = u.app j (G.map i w x) := by
  subst i
  subst j
  have hn := u.naturality h rfl (G.map _ sq_map x)
  exact hn.symm.trans (congrArg (u.app (h.comp left.toRingHom)) (G.map_map _ sq_map h rfl x))

lemma lift_map (i : R →ₐ[K] S) (x : G.pts R) :
    lift u (G.map i.toRingHom i.comp_algebraMap x) =
      Algebra.TensorProduct.map (AlgHom.id K L) i (lift u x) := by
  change u.app _ (G.map _ sq_map (G.map i.toRingHom i.comp_algebraMap x)) = _
  rw [G.map_map]
  refine (probe u x _ _ _ (Algebra.TensorProduct.map (AlgHom.id K L) i).toRingHom ?_ ?_).symm
  · exact congrArg AlgHom.toRingHom (map_comp_includeLeft _ _)
  · exact congrArg AlgHom.toRingHom (map_comp_includeRight _ _)

lemma cut_map (l : L →ₗ[K] K) (i : R →ₐ[K] S) (x : G.pts R) :
    cut l (lift u (G.map i.toRingHom i.comp_algebraMap x)) = i (cut l (lift u x)) := by
  rw [lift_map]
  induction lift u x with
  | add _ _ h₁ h₂ => simp [h₁,h₂]
  | tmul => simp

end

def down (l : L →ₗ[K] K) : G ⟶ Ga K where
  app i :=
    letI := i.toAlgebra
    (cut l).toAddMonoidHom.comp (lift u)
  naturality := by
    intro R S _ _ i j g h x
    let := i.toAlgebra
    let := j.toAlgebra
    exact cut_map u l { g with commutes' := DFunLike.congr_fun h } x

lemma exists_down (hne : u ≠ 0) : ∃ v : G ⟶ Ga K, v ≠ 0 := by
  by_contra! h
  apply hne
  ext R _ j x
  let i := j.comp (algebraMap K L)
  let := i.toAlgebra
  let a : L →ₐ[K] R := { j with commutes' := fun _ => rfl }
  have hz : lift u (R := R) x = 0 := cut_ext fun l => by
    rw [map_zero]
    exact congrArg (fun u => u.app i x) (h (down u l))
  have he := probe u (R := R) x j (.id R) rfl (productMap a (.id K R)).toRingHom
    (by ext y; simp [left,a]) (by ext y; simp [right])
  rw [hz, map_zero] at he
  exact (he.trans (congrArg (u.app j) (G.map_id (f := i) x))).symm

end

variable (G : GS K) [G.IsSmooth] [G.GeomConnected]

lemma no_mult [IsAlgClosed K] (u : G ⟶ Gm K) (p m : ℕ) [Fact p.Prime] [CharP K p]
    (e : p ^ m • 𝟙 G = 0) : u = 0 := by
  have : AlgebraicGeometry.IsIntegral G.space.scheme.left := G.integral_of_smooth_conn
  apply (forgetSpace K).map_injective
  have := (Gm K).separated_field
  apply Sch.hom_ext_ac (X := G.space) (Y := (Gm K).space)
  intro (x : G.pt _)
  have hx : p ^ m • x = (0 : G.pt (.id K)) := congrArg (fun u => u.app _ x) e
  have hu : p ^ m • u.app _ x = 0 := by rw [← map_nsmul, hx, map_zero]
  apply Additive.toMul.injective
  apply Units.ext
  apply (iterateFrobeniusEquiv K p m).injective
  change _ = (iterateFrobeniusEquiv K p m) 1
  rw [map_one]
  exact congrArg (fun x => x.toMul.val) hu

lemma exists_additive [G.Aff] (hne : 𝟙 G ≠ 0) (p m : ℕ) [hp : Fact p.Prime] [CharP K p]
    (e : p ^ m • 𝟙 G = 0) : ∃ u : G ⟶ Ga K, u ≠ 0 := by
  let L := AlgebraicClosure K
  let H := G.bc (algebraMap K L)
  have he : p ^ m • 𝟙 H = 0 := congrArg (fun u => u.baseChange L) e
  have hn : 𝟙 H ≠ 0 := fun h => hne (baseChange_injective (L := L) h)
  have := CharP.of_ringHom_of_ne_zero (algebraMap K L) p hp.out.ne_zero
  rcases exists_character_aux H hn with ⟨u,hu⟩|⟨u,hu⟩
  · exact exists_down u hu
  · exact (hu (no_mult H u p m he)).elim

/-! On geometric points A of G, the Lang map F is surjective
with kernel the rational points. Same for a quotient B (such as Ga),
and a smooth connected subgroup D of the kernel of A→B. When the latter
inclusion has finite index, we get multiplicativity of point counts as if
the inclusion were equality: count the index
`[F⁻¹(ker(a)) : D] = [a⁻¹(ker Lang_B) : D]` two ways. -/

section

open AddSubgroup

lemma index_count {D A B : Type} [AddCommGroup D] [AddCommGroup A] [AddCommGroup B]
    (i : D →+ A) (a : A →+ B) (hi : Function.Injective i) (ha : Function.Surjective a)
    (le : i.range ≤ a.ker) (hne : i.range.relIndex a.ker ≠ 0)
    (F : A →+ A) (FD : D →+ D) (FB : B →+ B)
    (sqD : ∀ x, F (i x) = i (FD x)) (sqB : ∀ x, a (F x) = FB (a x))
    (hF : Function.Surjective F) (hFD : Function.Surjective FD) :
    Nat.card F.ker = Nat.card FD.ker * Nat.card FB.ker := by
  have sq : a.ker.comap F = FB.ker.comap a := by
    ext x; change a (F x) = 0 ↔ FB (a x) = 0; rw [sqB]
  have hm : i.range.map F = i.range := by
    apply le_antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,(sqD x).symm⟩
    · rintro _ ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := hFD y
      exact ⟨_,⟨x,rfl⟩, sqD x⟩
  have hc : i.range.comap F = i.range ⊔ F.ker := by rw [← comap_map_eq,hm]
  have ha' := relIndex_mul_relIndex _ _ (FB.ker.comap a) le (fun x hx =>
    show a x ∈ FB.ker by rw [show a x = 0 from hx]; exact zero_mem _)
  have hf' := relIndex_mul_relIndex i.range _ _ (by rw [hc]; exact le_sup_left)
    (show i.range.comap F ≤ a.ker.comap F from fun _ hx => le hx)
  rw [relIndex_ker, map_comap_eq_self_of_surjective ha] at ha'
  rw [relIndex_comap, map_comap_eq_self_of_surjective hF,hc,relIndex_sup_left,sq, mul_comm] at hf'
  have eq := mul_left_cancel₀ hne (hf'.trans ha'.symm)
  have hker : i.range ⊓ F.ker = FD.ker.map i := by
    apply le_antisymm
    · rintro _ ⟨⟨x,rfl⟩,hx⟩
      exact ⟨x,show FD x = 0 by apply hi; rw [← sqD, map_zero]; exact hx,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨x,rfl⟩,show F (i x) = 0 by rw [sqD, show FD x = 0 from hx,map_zero]⟩
  have h := relIndex_mul_relIndex ⊥ (i.range ⊓ F.ker) F.ker bot_le inf_le_right
  rw [inf_relIndex_right, hker,relIndex_bot_left,relIndex_bot_left,
    eq, card_map_of_injective hi] at h
  exact h.symm

end

variable [Finite K]

local notation "Ω" => AlgebraicClosure K

omit [G.IsSmooth] [G.GeomConnected] in
lemma card_exact : Nat.card (G.pts K) = Nat.card (G.lang.onPts Ω).ker := by
  rw [lang, ker_lang]
  exact Nat.card_congr (Equiv.ofInjective (G.extend K Ω) (G.map_injective_ff (ff_field _) _))

variable [G.FiniteType]

lemma count_product {D B : GS K} (a : G ⟶ B)
    [Surjective a.scheme.left] (j : D ⟶ ker a) (h : ReducedComponent j) :
    Nat.card (G.pts K) = Nat.card (D.pts K) * Nat.card (B.pts K) := by
  have := ker_ft a
  have := h.geomConnected
  have := h.smooth
  have := h.finiteType
  have := h.mono
  have := G.separated_field
  have := D.separated_field
  let i := j ≫ kerι a
  have hi : Function.Injective (i.onPts Ω) := (mono_iff_app i).mp (by unfold i; infer_instance) _
  have ha : Function.Surjective (a.onPts Ω) := by
    have : LocallyOfFiniteType a.space.scheme.left := a.lft
    have : Surjective a.space.scheme.left := inferInstanceAs (Surjective a.scheme.left)
    exact Sch.surjective_app_ac a.space _
  rw [card_exact,card_exact D,card_exact B]
  refine index_count _ _ hi ha ?_ ?_ _ _ _
    (fun x => congrArg (fun u => u.onPts Ω x) (lang_naturality i).symm)
    (fun x => congrArg (fun u => u.onPts Ω x) (lang_naturality a))
    (G.surjective_lang _) (D.surjective_lang _)
  · rintro _ ⟨x,rfl⟩
    exact (j.onPts Ω x).property
  · have he : (i.onPts Ω).range.addSubgroupOf (a.onPts Ω).ker = (j.onPts Ω).range := by
      ext x
      exact ⟨fun ⟨y,hy⟩ => ⟨y,Subtype.ext hy⟩, fun ⟨y,hy⟩ => ⟨y,congrArg Subtype.val hy⟩⟩
    rw [AddSubgroup.relIndex,he]
    have := h.finite_quotient (algebraMap K Ω)
    exact AddSubgroup.index_ne_zero_iff_finite.mpr this

lemma count [G.Aff] (m : ℕ) (e : ringChar K ^ m • 𝟙 G = 0) :
    Nat.card (G.pts K) = Nat.card K ^ G.dim := by
  generalize hn : G.dim = n
  induction n using Nat.strongRecOn generalizing G with | ind n ih =>
  by_cases hne : 𝟙 G = 0
  · let t : G ≅ trivial K := ⟨0, 0, by simpa using hne.symm, hom_ext (fun _ _ => rfl)⟩
    have hz (x : G.pts K) : x = 0 := congrArg (fun u => u.onPts K x) hne
    have : Subsingleton (G.pts K) := ⟨fun x y => (hz x).trans (hz y).symm⟩
    rw [Nat.card_unique, ← hn, dim_iso t, dim_trivial,pow_zero]
  have : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  obtain ⟨a,ha⟩ := exists_additive G hne _ _ e
  have := a.surjective_one dim_Ga.le ha
  have := ker_ft a
  obtain ⟨D,j,h⟩ := exists_reducedComponent (ker a)
  have := h.smooth
  have := h.geomConnected
  have := h.finiteType
  have := h.mono
  have := h.closed
  have : IsAffine (ker a).scheme.left := (Sch.aff_iff_model _).mp (inferInstanceAs (ker a).Aff)
  have : D.Aff := (Sch.aff_iff_model _).mpr (isAffine_of_isAffineHom j.scheme.left)
  have e' : ringChar K ^ m • 𝟙 D = 0 := by
    rw [← cancel_mono (j ≫ kerι a), nsmul_comp, Category.id_comp,
      ← Category.comp_id (j ≫ kerι a)]
    rw [← comp_nsmul, e]
    simp
  have hd : D.dim + 1 = n := (by rw [h.dim, ← hn]; simpa only [dim_Ga] using dim_ker_add a)
  rw [count_product G a j h, ih D.dim (by omega) D e' rfl, ← hd,pow_succ]
  rfl

end AffCount

public lemma card_points_unipotent_aux [Finite K] (G : GS K)
    [G.GeomConnected] [G.IsSmooth] [G.FiniteType]
    (h : IsAffine G.scheme.left)
    (e : ∃ m : ℕ, ringChar K ^ m • 𝟙 G = 0) :
    Nat.card (G.pts K) = Nat.card K ^ G.dim := by
  have : G.Aff := (Sch.aff_iff_model _).mpr h
  obtain ⟨m,hm⟩ := e
  exact AffCount.count G m hm

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
