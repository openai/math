module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1

/-!
# Restriction on low-degree cohomology

* Conjugacy invariance
* Inflation (along a quotient map)
* For a finite group, order kills H¹
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open CategoryTheory

variable {R G H : Type} [CommRing R]
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (M : CRep R G)

section Conjugacy
variable {M}

lemma Z1.conjugate (z : M.Z1) {a b : G} (g : G) (h : g * a = b * g) :
    M.ρ g (z a) = z b + (M.ρ b (z g) - z g) := by
  have h' := congrArg z h
  rw [z.mul, z.mul] at h'
  apply add_left_cancel (a := z g)
  rw [h']
  abel

variable (M) (φ ψ : H →ₜ* G) (g : G)
    (h : ∀ a, g * φ a = ψ a * g)

/-- Intertwiner between pullbacks along conjugate maps. -/
def conjResHom (h : ∀ a, g * φ a = ψ a * g) : M.res φ ⟶ M.res ψ where
  hom := M.ρ g
  comm a x := by
    have h' := congrArg M.ρ (h a)
    rw [map_mul, map_mul] at h'
    exact DFunLike.congr_fun h' x
  cont := continuous_ρ continuous_const continuous_id

lemma conjResHom_apply (x : M) : M.conjResHom φ ψ g h x = M.ρ g x := rfl

/-- Isomorphism between pullbacks along conjugate maps. -/
def conjResIso (h : ∀ a, g * φ a = ψ a * g) : M.res φ ≅ M.res ψ where
  hom := M.conjResHom φ ψ g h
  inv := M.conjResHom ψ φ g⁻¹ fun a => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
  hom_inv_id := hom_ext fun x => by
    change M.ρ g⁻¹ (M.ρ g x) = x
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  inv_hom_id := hom_ext fun x => by
    change M.ρ g (M.ρ g⁻¹ x) = x
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

lemma conjResHom_restZ1 (z : M.Z1) :
    (M.conjResHom φ ψ g h).Z1 (M.restZ1 φ z) =
      M.restZ1 ψ z + (M.res ψ).coboundary (z g) :=
  Z1.ext fun a => z.conjugate g (h a)

lemma conjResHom_restH1 (c : M.H1) :
    (M.conjResHom φ ψ g h).H1 (M.restH1 φ c) = M.restH1 ψ c := by
  cases c
  rw [restH1_mk, Hom.H1_mk, conjResHom_restZ1, map_add,
    H1.mk_coboundary, add_zero, restH1_mk]

lemma conjResIso_restH1 (c : M.H1) :
    h1Congr (M.conjResIso φ ψ g h) (M.restH1 φ c) = M.restH1 ψ c :=
  M.conjResHom_restH1 φ ψ g h c

variable {M}

lemma mapH1_conjugate (h : ∀ a, g * φ a = ψ a * g)
    {N : CRep R H} (u : M.res φ ⟶ N) (v : M.res ψ ⟶ N)
    (hu : ∀ x, v (M.ρ g x) = u x) :
    mapH1 φ u = mapH1 ψ v := by
  have : M.conjResHom φ ψ g h ≫ v = u := hom_ext hu
  rw [mapH1_eq, mapH1_eq, ← this, Hom.H1_comp]
  exact LinearMap.ext fun c => congrArg v.H1 (M.conjResHom_restH1 φ ψ g h c)

end Conjugacy

section Inflation
variable (φ : H →ₜ* G)

lemma restInv_injective : Function.Injective (M.restInv φ) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : (M.res φ).invariants => x.val) h)

lemma restInv_bijective (h : Function.Surjective φ) :
    Function.Bijective (M.restInv φ) :=
  ⟨M.restInv_injective φ, fun x => ⟨⟨x, fun g => by
    obtain ⟨a, rfl⟩ := h g
    exact x.2 a⟩, rfl⟩⟩

lemma restZ1_injective (h : Function.Surjective φ) :
    Function.Injective (M.restZ1 φ) :=
  fun _ _ hz => Z1.ext fun g => by
    obtain ⟨a, rfl⟩ := h g
    exact DFunLike.congr_fun hz a

lemma restH1_injective (h : Function.Surjective φ) :
    Function.Injective (M.restH1 φ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c
  cases c with
  | mk z =>
    rw [restH1_mk, H1.mk_eq_zero_iff, H1.mk_eq_zero_iff]
    rintro ⟨x, hx⟩
    exact ⟨x, M.restZ1_injective φ h (by rw [restZ1_coboundary, hx])⟩

/-- Evaluate a cocycle at an element acting trivially. -/
def evalH1 (g : G) (hg : M.ρ g = 1) : M.H1 →ₗ[R] M :=
  H1.desc (Z1.eval g) fun x => by rw [Z1.eval_apply, coboundary_apply, hg]; exact sub_self _

@[simp] lemma evalH1_mk (g : G) (hg : M.ρ g = 1) (z : M.Z1) :
    M.evalH1 g hg (H1.mk z) = z g := rfl

lemma res_ρ_eq_one (a : H) (ha : φ a = 1) : (M.res φ).ρ a = 1 :=
  show M.ρ (φ a) = 1 from by rw [ha, map_one]

lemma evalH1_restH1 (a : H) (ha : φ a = 1) (c : M.H1) :
    (M.res φ).evalH1 a (M.res_ρ_eq_one φ a ha) (M.restH1 φ c) = 0 := by
  cases c; simp [ha]

lemma mem_range_restZ1 (h : Topology.IsQuotientMap φ) (z : (M.res φ).Z1) :
    z ∈ (M.restZ1 φ).range ↔ ∀ a, φ a = 1 → z a = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ a ha
    rw [restZ1_apply, ha, z.one]
  · intro hz
    choose s hs using h.surjective
    have hs' (a : H) : z (s (φ a)) = z a := by
      calc
        _ = z (a * (a⁻¹ * s (φ a))) := by rw [mul_inv_cancel_left]
        _ = z a := by rw [z.mul, hz (a⁻¹ * _) (by rw [map_mul, map_inv, hs, inv_mul_cancel]),
          map_zero, add_zero]
    let f : G → M := fun g => z (s g)
    have hf (a : H) : f (φ a) = z a := hs' a
    refine ⟨.mk f ?_ ?_, Z1.ext hf⟩
    · exact h.continuous_iff.mpr (z.continuous.congr fun a => (hf a).symm)
    · intro g g'
      obtain ⟨a, rfl⟩ := h.surjective g
      obtain ⟨b, rfl⟩ := h.surjective g'
      rw [← map_mul, hf, hf, hf]
      exact z.mul a b

lemma mem_range_restH1 (h : Topology.IsQuotientMap φ) (c : (M.res φ).H1) :
    c ∈ (M.restH1 φ).range ↔
      ∀ a (ha : φ a = 1), (M.res φ).evalH1 a (M.res_ρ_eq_one φ a ha) c = 0 := by
  constructor
  · rintro ⟨c, rfl⟩ a ha
    exact M.evalH1_restH1 φ a ha c
  · cases c with
    | mk z =>
      intro hz
      obtain ⟨z, rfl⟩ := (M.mem_range_restZ1 φ h z).mpr hz
      exact ⟨H1.mk z, M.restH1_mk φ z⟩

end Inflation

section Kernel

/-- Subgroup acting trivially where the cocycle vanishes. -/
def Z1.ker {M : CRep R G} (z : M.Z1) : Subgroup G where
  carrier := {g | M.ρ g = 1 ∧ z g = 0}
  one_mem' := ⟨map_one _, z.one⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by rw [map_mul, ha, hb, one_mul], by rw [z.mul, ha', hb', map_zero, add_zero]⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨M.ρ.ker.inv_mem ha, by rw [z.inv, ha', map_zero, neg_zero]⟩

variable {M}

lemma Z1.mem_ker (z : M.Z1) (g : G) :
    g ∈ z.ker ↔ M.ρ g = 1 ∧ z g = 0 := Iff.rfl

instance (z : M.Z1) : z.ker.Normal where
  conj_mem a ha g := by
    have h : M.ρ (g * a * g⁻¹) = 1 :=
      (inferInstance : M.ρ.ker.Normal).conj_mem a ha.1 g
    refine ⟨h, ?_⟩
    have e := z.conjugate (a := a) (b := g * a * g⁻¹) g (by rw [inv_mul_cancel_right])
    rw [ha.2, map_zero, h] at e
    simpa using e.symm

lemma Z1.isClosed_ker [T2Space M] (z : M.Z1) : IsClosed (z.ker : Set G) := by
  have : (z.ker : Set G) = {g | ∀ x, M.ρ g x = x} ∩ {g | z g = 0} := by
    ext g
    rw [SetLike.mem_coe, z.mem_ker, Set.mem_inter_iff, _root_.Set.mem_ofPred, _root_.Set.mem_ofPred,
      LinearMap.ext_iff]
    rfl
  rw [this, _root_.Set.ofPred_forall]
  exact (isClosed_iInter fun x =>
    isClosed_eq (continuous_ρ continuous_id' continuous_const) continuous_const).inter
      (isClosed_eq z.continuous continuous_const)

lemma H1.exists_ker (c : M.H1) : ∃ S : Subgroup G,
    ∀ g, g ∈ S ↔ ∃ hg : M.ρ g = 1, M.evalH1 g hg c = 0 := by
  cases c with
  | mk z => exact ⟨z.ker, fun g => by simp only [z.mem_ker, evalH1_mk, exists_prop]⟩

/-- Subgroup acting trivially where a (hence every) cocycle representative vanishes. -/
def H1.ker (c : M.H1) : Subgroup G :=
  c.exists_ker.choose

lemma H1.mem_ker (c : M.H1) (g : G) :
    g ∈ c.ker ↔ ∃ hg : M.ρ g = 1, M.evalH1 g hg c = 0 :=
  c.exists_ker.choose_spec g

@[simp] lemma H1.ker_mk (z : M.Z1) : (mk z).ker = z.ker := by
  ext; simp only [mem_ker, evalH1_mk, exists_prop, z.mem_ker]

instance (c : M.H1) : c.ker.Normal := by
  cases c; rw [H1.ker_mk]; infer_instance

lemma H1.isClosed_ker [T2Space M] (c : M.H1) : IsClosed (c.ker : Set G) := by
  cases c; rw [H1.ker_mk]; apply Z1.isClosed_ker

variable (M) (φ : H →ₜ* G)

/-- Kernel under restriction along a group homomorphism. -/
lemma ker_restH1 (c : M.H1) :
    (M.restH1 φ c).ker = c.ker.comap φ.toMonoidHom := by
  cases c
  rw [restH1_mk, H1.ker_mk, H1.ker_mk]
  rfl

lemma mem_range_restH1_ker (h : Topology.IsQuotientMap φ) (c : (M.res φ).H1) :
    c ∈ (M.restH1 φ).range ↔ φ.toMonoidHom.ker ≤ c.ker := by
  rw [M.mem_range_restH1 φ h]
  exact ⟨fun hc a ha => (c.mem_ker a).mpr ⟨_, hc a ha⟩,
    fun hc a ha => by obtain ⟨_, h⟩ := (c.mem_ker a).mp (hc ha); exact h⟩

variable {M} {N : CRep R G}

lemma ker_h1Congr (e : M ≅ N) (c : M.H1) :
    (h1Congr e c).ker = c.ker := by
  cases c with
  | mk z =>
    rw [h1Congr_apply, Hom.H1_mk, H1.ker_mk, H1.ker_mk]
    ext g
    rw [Z1.mem_ker, Z1.mem_ker, LinearMap.ext_iff, LinearMap.ext_iff, Hom.Z1_apply]
    have hi (x : M) : e.inv (e.hom x) = x :=
      congrArg (fun f => f.hom x) e.hom_inv_id
    have hs (y : N) : e.hom (e.inv y) = y :=
      congrArg (fun f => f.hom y) e.inv_hom_id
    simp only [Module.End.one_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun x => by rw [← hi x, ← e.inv.comm, h1],
        by rw [← hi (z g), h2, map_zero]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun y => by rw [← hs y, ← e.hom.comm, h1],
        by rw [h2, map_zero]⟩

end Kernel

/-- The order of a finite group kills H¹. -/
lemma card_smul_H1 [Finite G] (c : M.H1) : Nat.card G • c = 0 := by
  let := Fintype.ofFinite G
  cases c with
  | mk z =>
    rw [← map_nsmul, H1.mk_eq_zero_iff]
    refine ⟨-(∑ g, z g), Z1.ext fun g => ?_⟩
    have h : ∑ a, z (g * a) = ∑ a, z a :=
      Equiv.sum_comp (Equiv.mulLeft g) z
    simp only [z.mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ] at h
    rw [coboundary_apply, map_neg, map_sum, sub_neg_eq_add,
      Z1.nsmul_apply, Nat.card_eq_fintype_card, ← h]
    abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
