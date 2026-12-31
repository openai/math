module

public import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Semisimplicity on restriction

For normal subgroups and for finite index (in characteristic zero). Also conjugation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Function

variable {k : Type} [Field k] {G : Type*} [Group G] {N : Subgroup G}
  {X Y : FRep k G}

section Conjugation

variable [N.Normal] (A B : FRep k N) (g h : G)

/-- Conjugate representation of a normal subgroup: act by `g⁻¹ n g`. -/
@[instance_reducible] def conjugate : FRep k N :=
  A.comp (MulAut.conjNormal g⁻¹).toMonoidHom

theorem conjugate_one : A.conjugate (1 : G) = A := by
  unfold conjugate
  rw [inv_one, map_one]; rfl

theorem conjugate_mul : A.conjugate (g * h) = (A.conjugate h).conjugate g := by
  unfold conjugate
  rw [mul_inv_rev, map_mul]; rfl

@[simp] theorem dim_conjugate : (A.conjugate g).dim = A.dim := rfl

@[simp] theorem simple_conjugate : (A.conjugate g).Simple ↔ A.Simple :=
  A.simple_comp_iff (MulAut.conjNormal g⁻¹).surjective

@[simp] theorem semisimple_conjugate : (A.conjugate g).Semisimple ↔ A.Semisimple :=
  A.semisimple_comp_iff (MulAut.conjNormal g⁻¹).surjective

variable {A B} in
theorem Iso.conjugate (e : A.Iso B) : (A.conjugate g).Iso (B.conjugate g) :=
  e.comp _

variable {A B}

/-- Translate an N-subrepresentation map by an element of G. -/
def conjugateInto (f : A.Hom (X.comp N.subtype)) :
    (A.conjugate g).Hom (X.comp N.subtype) :=
  Hom.mk' _ _ (X.ρ g ∘ₗ f.toLinearMap) fun n a => by
    change X.ρ g (f (A.ρ (MulAut.conjNormal g⁻¹ n) a)) = X.ρ n (X.ρ g (f a))
    rw [f.comm]
    change X.ρ g (X.ρ ((MulAut.conjNormal g⁻¹ n : N) : G) (f a)) = _
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      MulAut.conjNormal_apply, inv_inv, ← mul_assoc, mul_inv_cancel_left]

theorem conjugateInto_apply (f : A.Hom (X.comp N.subtype)) (a : A) :
    conjugateInto g f a = X.ρ g (f a) := rfl

/-- Clifford spanning: translates of any nonzero subrepresentation span a simple. -/
theorem Simple.conjugate_span (hX : X.Simple) {f : A.Hom (X.comp N.subtype)} (hf : f ≠ 0) :
    ⨆ g : G, (conjugateInto g f).range = ⊤ := by
  let U g := (conjugateInto g f).range
  have stable (g : G) :
      (⨆ h, (U h).toSubmodule) ≤ (⨆ h, (U h).toSubmodule).comap (X.ρ g) := by
    refine iSup_le fun h _ hx => ?_
    obtain ⟨a, rfl⟩ := hx
    apply Submodule.mem_iSup_of_mem (g * h)
    refine ⟨a, ?_⟩
    change X.ρ (g * h) (f a) = X.ρ g (X.ρ h (f a))
    rw [map_mul]; rfl
  let T : X.Subrep := ⟨⨆ h, (U h).toSubmodule, fun g _ hx => stable g hx⟩
  rcases hX.eq_bot_or_top T with he|he
  · exfalso; apply hf; ext a
    have hm : f a ∈ T.toSubmodule := by
      apply Submodule.mem_iSup_of_mem 1
      exact ⟨a, by change X.ρ 1 (f a) = _; rw [map_one]; rfl⟩
    rw [he] at hm
    exact hm
  · apply Subrepresentation.ext
    rw [Subrepresentation.toSubmodule_iSup]
    change T.toSubmodule = _
    rw [he]; rfl

variable (N)

theorem Simple.semisimple_normal (h : X.Simple) : (X.comp N.subtype).Semisimple := by
  let Y := X.comp N.subtype
  obtain ⟨S, hS⟩ := Y.exists_simple_sub h.dim_pos
  have hne : Y.subtype S ≠ 0 := by
    rw [Ne, ← Representation.IntertwiningMap.range_eq_bot, range_subtype]
    exact ((Y.simple_sub_iff S).mp hS).1
  refine semisimple_of_iSup (fun g => ?_) (h.conjugate_span hne)
  apply Semisimple.range
  exact (semisimple_conjugate ..).mpr hS.semisimple

/-- Clifford: restriction to a normal subgroup preserves semisimplicity. -/
theorem Semisimple.res_normal (h : X.Semisimple) : (X.comp N.subtype).Semisimple :=
  h.induction (P := fun X => (X.comp N.subtype).Semisimple)
    (fun _ _ e => (e.comp _).semisimple.mp)
    (semisimple_of_dim_zero (by simp))
    (fun _ _ hx _ ih => (hx.semisimple_normal N).prod ih)

end Conjugation

section FiniteIndex

variable {H : Subgroup G}

private theorem coset_orbit {x : X} (hx : ∀ h : H, X.ρ h x = x) :
    ∃ f : G ⧸ H → X, ∀ g : G, f g = X.ρ g x := by
  refine ⟨Quotient.lift (fun g => X.ρ g x) ?_, fun _ => rfl⟩
  intro g k hgk
  have hk : X.ρ (g⁻¹ * k) x = x := hx ⟨_, QuotientGroup.leftRel_apply.mp hgk⟩
  rw [map_mul, Module.End.mul_apply] at hk
  exact (congrArg (X.ρ g) hk.symm).trans (X.ρ.self_inv_apply ..)

/-- Averaging a splitting over cosets. -/
theorem exists_retract_of_res [H.FiniteIndex] (h : (H.index : k) ≠ 0) (i : X.Hom Y)
    (f : (Y.comp H.subtype).Hom (X.comp H.subtype)) (hf : LeftInverse f i) :
    ∃ r : Y.Hom X, LeftInverse r i := by
  let ρ := Y.ρ.linHom X.ρ
  obtain ⟨u, hu⟩ : ∃ u : G ⧸ H → Y →ₗ[k] X, ∀ g : G, u g = ρ g f.toLinearMap := by
    apply coset_orbit (X := Y.linHom X)
    intro h
    apply LinearMap.ext
    intro y
    change X.ρ h (f (Y.ρ (h : G)⁻¹ y)) = f y
    exact (f.comm h _).symm.trans (congrArg f (Y.ρ.self_inv_apply ..))
  let := Fintype.ofFinite (G ⧸ H)
  let r := (H.index : k)⁻¹ • ∑ q, u q
  have hinv (g : G) : ρ g r = r := by
    dsimp only [r]
    rw [map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H b =>
      change ρ g (u b) = u ((g * b : G) : G ⧸ H)
      rw [hu, hu, map_mul]; rfl
  have hr (g : G) (y : Y) : r (Y.ρ g y) = X.ρ g (r y) :=
    (DFunLike.congr_fun (hinv g).symm _).trans
      (congrArg (fun z => X.ρ g (r z)) (Y.ρ.inv_self_apply ..))
  refine ⟨Hom.mk' _ _ r hr, fun x => ?_⟩
  have hui (q : G ⧸ H) : u q (i x) = x := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [hu]
      change X.ρ g (f (Y.ρ g⁻¹ (i x))) = x
      rw [← i.comm, hf _, Representation.self_inv_apply]
  change (H.index : k)⁻¹ • (∑ q, u q) (i x) = x
  simp only [LinearMap.sum_apply, hui, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul k]
  exact inv_smul_smul₀ h x

theorem semisimple_of_res [H.FiniteIndex] (h : (H.index : k) ≠ 0)
    (hx : (X.comp H.subtype).Semisimple) : X.Semisimple := by
  refine X.semisimple_iff_retract.mpr fun S => ?_
  obtain ⟨f, hf⟩ := hx.exists_leftInverse ((X.subtype S).restrict H.subtype)
    (X.subtype_injective S)
  exact exists_retract_of_res h _ f hf

variable [CharZero k]

theorem Semisimple.res (H : Subgroup G) [H.FiniteIndex] (hx : X.Semisimple) :
    (X.comp H.subtype).Semisimple :=
  semisimple_of_res (H := H.normalCore.subgroupOf H)
    (by exact_mod_cast Subgroup.FiniteIndex.index_ne_zero)
    ((hx.res_normal H.normalCore).comp_of_surjective
      (f := (Subgroup.subgroupOfEquivOfLe H.normalCore_le).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe H.normalCore_le).surjective)

variable (X)

theorem semisimple_res_iff (H : Subgroup G) [H.FiniteIndex] :
    (X.comp H.subtype).Semisimple ↔ X.Semisimple :=
  ⟨semisimple_of_res (by exact_mod_cast Subgroup.FiniteIndex.index_ne_zero), Semisimple.res H⟩

theorem semisimple_comp_iff_of_finiteIndex {H : Type*} [Group H] (f : H →* G)
    [f.range.FiniteIndex] : (X.comp f).Semisimple ↔ X.Semisimple :=
  ((X.comp f.range.subtype).semisimple_comp_iff f.rangeRestrict_surjective).trans
    (X.semisimple_res_iff f.range)

end FiniteIndex

end OAI.NumberTheory.Langlands.FRep
