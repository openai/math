module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeNTors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Components
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog

/-!
# Local point index

The kernel/cokernel ratio for multiplication by n.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory

namespace CasselsIndex
open Function AddSubgroup

section
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def ratio (f : A →+ B) : ℝ := Nat.card f.ker / (f.range.index : ℝ)

lemma card_rel {H K : AddSubgroup A} (h : H ≤ K) :
    Nat.card K = Nat.card H * H.relIndex K := by
  simpa using (relIndex_mul_relIndex ⊥ H K bot_le h).symm

lemma comp (f : A →+ B) (g : B →+ C) (h : f.range.index ≠ 0 ∨ Nat.card g.ker ≠ 0) :
    ratio (g.comp f) = ratio f * ratio g := by
  have e₁ := (relIndex_mul_index (le_sup_left : f.range ≤ f.range ⊔ g.ker)).symm
  rw [relIndex_sup_left] at e₁
  have e₂ := card_rel (inf_le_right : f.range ⊓ g.ker ≤ g.ker)
  rw [inf_relIndex_right] at e₂
  have hn : (f.range.relIndex g.ker : ℝ) ≠ 0 := by
    rw [e₁,e₂] at h
    exact_mod_cast h.elim left_ne_zero_of_mul right_ne_zero_of_mul
  rw [ratio,ratio,ratio, AddMonoidHom.range_comp, index_map,
    show (g.comp f).ker = g.ker.comap f from rfl,
    card_rel (show f.ker ≤ g.ker.comap f from fun a ha =>
      (congrArg g ha).trans g.map_zero), relIndex_ker, map_comap_eq, e₁,e₂]
  push_cast
  rw [div_mul_div_comm,mul_comm _ (f.range.relIndex g.ker : ℝ),
    mul_left_comm _ (f.range.relIndex g.ker : ℝ),mul_assoc,mul_div_mul_left _ _ hn]

def mass (A : Type) [AddCommGroup A] (n : ℕ) :=
  ratio (nsmulAddMonoidHom n : A →+ A)

lemma compare (f : A →+ B) (hk : Finite f.ker) (hr : f.range.index ≠ 0) (n : ℕ) :
    mass A n = mass B n := by
  apply mul_right_cancel₀ (show ratio f ≠ 0 by
    unfold ratio
    exact div_ne_zero (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast hr))
  rw [mul_comm (mass B n),mass,mass, ← comp f _ (.inl hr)]
  rw [← comp _ f (.inr Nat.card_pos.ne')]
  exact congrArg ratio (AddMonoidHom.ext (map_nsmul f n))

lemma ker_subsingleton (f : A →+ B) (hf : Injective f) : Subsingleton f.ker :=
  ⟨fun x y => Subtype.ext (hf (x.property.trans y.property.symm))⟩

lemma mass_sub (H : AddSubgroup A) (h : H.index ≠ 0) (n : ℕ) :
    mass H n = mass A n :=
  have := ker_subsingleton H.subtype Subtype.val_injective
  compare H.subtype inferInstance (by simpa) n

lemma ratio_surj (f : A →+ B) (hf : Surjective f) :
    ratio f = Nat.card f.ker := by
  rw [ratio,AddMonoidHom.range_eq_top.mpr hf,index_top, Nat.cast_one,div_one]

lemma index_open [TopologicalSpace A] [IsTopologicalAddGroup A] [CompactSpace A]
    (H : AddSubgroup A) (h : IsOpen (H : Set A)) :
    H.index ≠ 0 := by
  have : DiscreteTopology (A ⧸ H) := QuotientAddGroup.discreteTopology_iff.mpr h
  have := @finite_of_compact_of_discrete (A ⧸ H) _ _ _
  exact Nat.card_pos.ne'

end

open scoped Analytic

lemma mass_arch {F : Type} [RCLike F] (A : AV F) (n : ℕ) [NeZero n] :
    mass (A.pts F) n = (n : ℝ) ^ (Module.finrank ℝ F * A.dim) := by
  let H := A.exp.range
  change mass (A.pt (.id F)) n = _
  rw [← mass_sub H (index_open H A.isOpenMap_exp.isOpen_range) n,mass]
  let E : A.Lie →+ H := A.exp.rangeRestrict
  have h : Surjective E := by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
  let N : H →+ H := nsmulAddMonoidHom n
  let s := (n : F)⁻¹
  have es (x : A.Lie) : N (E (s • x)) = E x := by
    change n • E _ = _
    rw [← map_nsmul,← Nat.cast_smul_eq_nsmul F,smul_inv_smul₀ (by exact_mod_cast NeZero.ne n)]
  have hn : Surjective N := h.forall.mpr (fun x => ⟨_, es x⟩)
  change ratio N = _
  rw [ratio_surj N hn]
  let f : A.lattice →+ N.ker := AddMonoidHom.mk'
    (fun x => ⟨E (s • x.val), (es _).trans (Subtype.ext x.property)⟩)
    (fun x y => Subtype.ext (by simp))
  have sf : Surjective f := by
    rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := h z
    have he : E (n • x) = 0 := (map_nsmul ..).trans hz
    refine ⟨⟨n • x,congrArg Subtype.val he⟩,Subtype.ext ?_⟩
    change E (s • n • x) = E x
    rw [← Nat.cast_smul_eq_nsmul F,inv_smul_smul₀ (by exact_mod_cast NeZero.ne n)]
  have k : f.ker = (nsmulAddMonoidHom n).range := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨s • x.val,congrArg (fun t : N.ker => t.val.val) hx⟩,Subtype.ext ?_⟩
      change n • s • x.val = _
      rw [← Nat.cast_smul_eq_nsmul F,smul_inv_smul₀ (by exact_mod_cast NeZero.ne n)]
    · rintro ⟨y,rfl⟩
      change f (n • y) = 0
      rw [map_nsmul]
      exact Subtype.ext (f y).property
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f sf).toEquiv]
  change (f.ker.index : ℝ) = _
  rw [k,index_range_nsmul, A.finrank_lattice_av, Nat.cast_pow]

variable (p : Nat.Primes)

lemma index_padic (n : ℕ) (hn : n ≠ 0) :
    ((nsmulAddMonoidHom n : ℤ_[p] →+ ℤ_[p]).range.index : ℝ) = ‖(n : ℚ_[p])‖⁻¹ := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one =>
    rw [AddMonoidHom.range_eq_top.mpr (fun x => ⟨x, one_smul _ _⟩),index_top]
    simp
  | mul m n ih jh =>
    rw [show (nsmulAddMonoidHom (m*n) : ℤ_[p] →+ ℤ_[p]) =
      (nsmulAddMonoidHom m).comp (nsmulAddMonoidHom n) from
        AddMonoidHom.ext (mul_smul m n), AddMonoidHom.range_comp,
      index_map_of_injective _ (show Injective (nsmulAddMonoidHom m : ℤ_[p] →+ _) from
        nsmul_right_injective (left_ne_zero_of_mul hn)),
      Nat.cast_mul, ih (left_ne_zero_of_mul hn), jh (right_ne_zero_of_mul hn),
      Nat.cast_mul,norm_mul,mul_inv_rev]
  | prime q hq =>
    by_cases h : p.val = q
    · subst q
      let f : ℤ_[p] →+* ZMod (p.val^1) := PadicInt.toZModPow 1
      have k : f.toAddMonoidHom.ker = (nsmulAddMonoidHom p.val).range := by
        ext x
        change x ∈ RingHom.ker (PadicInt.toZModPow 1) ↔ ∃ y, p.val • y = x
        rw [PadicInt.ker_toZModPow,pow_one,Ideal.mem_span_singleton]
        exact exists_congr fun y => by rw [nsmul_eq_mul]; exact eq_comm
      rw [← k,index_ker,AddMonoidHom.range_eq_top.mpr (ZMod.ringHom_surjective f),
        card_top,Nat.card_zmod,Padic.norm_p,pow_one,inv_inv]
    · have hc := (Nat.coprime_primes p.prop hq).mpr h
      rw [Padic.norm_natCast_eq_one_iff.mpr hc,inv_one,AddMonoidHom.range_eq_top.mpr,
        index_top,Nat.cast_one]
      obtain ⟨u,hu⟩ := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hc)
      intro x
      refine ⟨(↑u⁻¹ : ℤ_[p])*x, ?_⟩
      change q • ((↑u⁻¹ : ℤ_[p])*x) = x
      rw [nsmul_eq_mul,← hu]; simp

lemma mass_box (d n : ℕ) [NeZero n] :
    mass (Fin d → ℤ_[p]) n = ‖(n : ℚ_[p])‖ ^ d := by
  let f : (Fin d → ℤ_[p]) →+ _ := nsmulAddMonoidHom n
  have := ker_subsingleton f (nsmul_right_injective (NeZero.ne n))
  have hr : f.range = AddSubgroup.pi Set.univ (fun _ => (nsmulAddMonoidHom n).range) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩ i _; exact ⟨y i,rfl⟩
    · intro hx
      choose y hy using fun i => hx i trivial
      exact ⟨y,funext hy⟩
  change ratio f = _
  rw [ratio,Nat.card_unique,Nat.cast_one,one_div,hr,GS.index_pi]
  simp [index_padic p n (NeZero.ne n),inv_pow]

lemma mass_open {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalAddGroup A] [IsTopologicalAddGroup B] [CompactSpace A] [CompactSpace B]
    (f : A →+ C) (cf : Continuous f) (ofi : IsOpen (Set.range f)) [Finite f.ker]
    (g : B →+ C) (eg : Topology.IsOpenEmbedding g) (n : ℕ) :
    mass A n = mass B n := by
  let X : AddSubgroup (A × B) := (f.comp (AddMonoidHom.fst A B) - g.comp (AddMonoidHom.snd A B)).ker
  let r := (AddMonoidHom.fst A B).comp X.subtype
  let s := (AddMonoidHom.snd A B).comp X.subtype
  have val (x : X) : f (r x) = g (s x) := sub_eq_zero.mp x.2
  have rr : (r.range : Set A) = f ⁻¹' Set.range g := by
    ext a
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨s x,(val x).symm⟩
    · rintro ⟨b,h⟩; exact ⟨⟨(a,b), sub_eq_zero.mpr h.symm⟩,rfl⟩
  have sr : (s.range : Set B) = g ⁻¹' Set.range f := by
    ext b
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨r x,val x⟩
    · rintro ⟨a,h⟩; exact ⟨⟨(a,b), sub_eq_zero.mpr h⟩,rfl⟩
  have ri : Injective r := fun x y h => Subtype.ext
    (Prod.ext h (eg.injective ((val x).symm.trans ((congrArg f h).trans (val y)))))
  have := ker_subsingleton r ri
  rw [← compare r inferInstance (index_open _ (rr ▸ eg.isOpen_range.preimage cf))]
  refine compare s ?_ (index_open _ (sr ▸ ofi.preimage eg.continuous)) n
  let t (x : s.ker) : f.ker := ⟨r x, (val x).trans ((congrArg g x.property).trans g.map_zero)⟩
  exact Finite.of_injective t (fun x y h => Subtype.ext (ri (congrArg Subtype.val h)))

lemma mass_finite {F : Type} [NontriviallyNormedField F] [LocalFld F] [NormedAlgebra ℚ_[p] F]
    (A : AV F) (n : ℕ) [NeZero n] :
    mass (A.pts F) n = ‖(n : F)‖ ^ (Module.finrank ℚ_[p] F * A.dim) := by
  have : Module.Finite ℚ_[p] F := FiniteDimensional.of_locallyCompactSpace _
  have : Module.Finite ℚ_[p] A.Lie := Module.Finite.trans F _
  let d := Module.finrank ℚ_[p] A.Lie
  let e : (Fin d → ℚ_[p]) ≃L[ℚ_[p]] A.Lie :=
    (Module.finBasis ℚ_[p] A.Lie).equivFun.symm.toContinuousLinearEquiv
  let i : (Fin d → ℤ_[p]) →+ (Fin d → ℚ_[p]) :=
    AddMonoidHom.mk' (fun v k => (v k : ℚ_[p])) (by intros; rfl)
  have ei : Topology.IsOpenEmbedding i := Topology.IsOpenEmbedding.piMap
    (fun _ => PadicInt.isOpenEmbedding_coe)
  rw [← mass_sub A.bounded (by rw [GS.bounded_eq_top, index_top]; decide),
    mass_open A.padicLog A.continuous_padicLog A.isOpenMap_padicLog.isOpen_range
      (e.toLinearEquiv.toAddEquiv.toAddMonoidHom.comp i)
      (e.toHomeomorph.isOpenEmbedding.comp ei),
    mass_box, ← A.finrank_lie, Module.finrank_mul_finrank]
  congr 1
  simpa using (norm_algebraMap F (n : ℚ_[p])).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CasselsIndex
