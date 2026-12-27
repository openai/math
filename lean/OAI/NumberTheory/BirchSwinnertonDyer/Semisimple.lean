module

public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.LinearAlgebra.Dual.Lemmas


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped RepNotation MonoidAlgebra

namespace Representation
open _root_.Representation

open Function

variable {k G H V W : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}

/-- Inclusion of the space of a subrepresentation. -/
def _root_.OAI.NumberTheory.BirchSwinnertonDyer.Subrepresentation.subtype (P : Subrepresentation ρ) : P.toRepresentation →ᵣ ρ :=
  .ofLinearMap P.toSubmodule.subtype (fun _ _ => rfl)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Subrepresentation.isCompl_iff_toSubmodule {P Q : Subrepresentation ρ} :
    IsCompl P Q ↔ IsCompl P.toSubmodule Q.toSubmodule := by
  simp only [isCompl_iff, disjoint_iff, codisjoint_iff]
  rw [← Subrepresentation.toSubmodule_injective.eq_iff (a := P ⊓ Q),
    ← Subrepresentation.toSubmodule_injective.eq_iff (a := P ⊔ Q)]
  rfl

namespace IsSemisimpleRepresentation

lemma asModule (h : ρ.IsSemisimpleRepresentation) : IsSemisimpleModule k[G] ρ.asModule :=
  (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp h

lemma of_injective (h : σ.IsSemisimpleRepresentation) (f : ρ →ᵣ σ) (hf : Injective f) :
    ρ.IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  have := h.asModule
  exact IsSemisimpleModule.of_injective (IntertwiningMap.equivLinearMapAsModule _ _ f) hf

lemma of_surjective (h : ρ.IsSemisimpleRepresentation) (f : ρ →ᵣ σ) (hf : Surjective f) :
    σ.IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  have := h.asModule
  exact IsSemisimpleModule.of_surjective (IntertwiningMap.equivLinearMapAsModule _ _ f) hf

lemma congr (h : ρ.IsSemisimpleRepresentation) (e : ρ ≃ᵣ σ) :
    σ.IsSemisimpleRepresentation :=
  h.of_surjective e.toIntertwiningMap (EquivLike.surjective e)

lemma sub (h : ρ.IsSemisimpleRepresentation) (P : Subrepresentation ρ) :
    P.toRepresentation.IsSemisimpleRepresentation :=
  h.of_injective P.subtype Subtype.val_injective

lemma rightInverse (h : ρ.IsSemisimpleRepresentation) (f : ρ →ᵣ σ) (hf : Surjective f) :
    ∃ g : σ →ᵣ ρ, RightInverse g f := by
  have := h.asModule
  obtain ⟨g, hg⟩ := IsSemisimpleModule.lifting_property
    (IntertwiningMap.equivLinearMapAsModule _ _ f) hf LinearMap.id
  exact ⟨(IntertwiningMap.equivLinearMapAsModule _ _).symm g, fun x => DFunLike.congr_fun hg x⟩

lemma leftInverse (h : σ.IsSemisimpleRepresentation) (f : ρ →ᵣ σ) (hf : Injective f) :
    ∃ g : σ →ᵣ ρ, LeftInverse g f := by
  have := h.asModule
  obtain ⟨g, hg⟩ := IsSemisimpleModule.extension_property
    (IntertwiningMap.equivLinearMapAsModule _ _ f) hf LinearMap.id
  exact ⟨(IntertwiningMap.equivLinearMapAsModule _ _).symm g, fun x => DFunLike.congr_fun hg x⟩

lemma complement (h : ρ.IsSemisimpleRepresentation) (P : Subrepresentation ρ) :
    ∃ Q : Subrepresentation ρ, IsCompl P.toSubmodule Q.toSubmodule := by
  obtain ⟨Q, hQ⟩ := ComplementedLattice.exists_isCompl P
  exact ⟨Q, Subrepresentation.isCompl_iff_toSubmodule.mp hQ⟩

lemma of_leftInverse
    (h : ∀ P : Subrepresentation ρ, ∃ f : ρ →ᵣ P.toRepresentation, LeftInverse f P.subtype) :
    ρ.IsSemisimpleRepresentation := by
  refine ⟨fun P => ?_⟩
  obtain ⟨f, hf⟩ := h P
  exact ⟨f.ker _ _, Subrepresentation.isCompl_iff_toSubmodule.mpr (LinearMap.isCompl_of_proj hf)⟩

/-- If two maps from semisimples jointly span, the target module is also
semisimple. -/
private lemma span_aux {R M N P : Type*} [Ring R] [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    [IsSemisimpleModule R M] [IsSemisimpleModule R N]
    (f : M →ₗ[R] P) (g : N →ₗ[R] P)
    (h : ∀ z, ∃ x y, z = f x + g y) : IsSemisimpleModule R P := by
  have : IsSemisimpleModule R ↥(f.range ⊔ g.range) := IsSemisimpleModule.sup
    (IsSemisimpleModule.of_surjective f.rangeRestrict f.surjective_rangeRestrict)
    (IsSemisimpleModule.of_surjective g.rangeRestrict g.surjective_rangeRestrict)
  refine IsSemisimpleModule.of_surjective (f.range ⊔ g.range).subtype (fun z => ?_)
  obtain ⟨x, y, rfl⟩ := h z
  exact ⟨⟨_, Submodule.mem_sup.mpr
    ⟨f x, ⟨x, rfl⟩, g y, ⟨y, rfl⟩, rfl⟩⟩, rfl⟩

lemma prod (h : ρ.IsSemisimpleRepresentation) (h' : σ.IsSemisimpleRepresentation) :
    (ρ.prod σ).IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  have := h.asModule
  have := h'.asModule
  refine span_aux (IntertwiningMap.equivLinearMapAsModule _ _ (.inl k ρ σ))
    (IntertwiningMap.equivLinearMapAsModule _ _ (.inr k ρ σ)) ?_
  rintro ⟨x, y⟩
  exact ⟨x, y, Prod.ext (add_zero x).symm (zero_add y).symm⟩

lemma pi {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
    {π : ∀ i, Representation k G (X i)}
    (h : ∀ i, (π i).IsSemisimpleRepresentation) :
    (pi π).IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  have : ∀ i, IsSemisimpleModule k[G] (π i).asModule := fun i => (h i).asModule
  let f (i) : Representation.pi π →ᵣ π i := .ofLinearMap (LinearMap.proj i) (fun _ _ => rfl)
  exact IsSemisimpleModule.of_injective
    (LinearMap.pi fun i => IntertwiningMap.equivLinearMapAsModule _ _ (f i))
    (fun _ _ h => funext fun i => congrFun h i)

lemma trivial : (trivial k G V).IsSemisimpleRepresentation := by
  refine of_leftInverse fun P => ?_
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective
    P.toSubmodule.subtype P.toSubmodule.ker_subtype
  exact ⟨.ofLinearMap f (fun _ _ => rfl), fun x => DFunLike.congr_fun hf x⟩

lemma subsingleton [Subsingleton V] : ρ.IsSemisimpleRepresentation :=
  of_leftInverse fun _ => ⟨0, fun _ => Subsingleton.elim ..⟩

lemma twist (h : ρ.IsSemisimpleRepresentation) (χ : G →* k) :
    (ρ.twist χ).IsSemisimpleRepresentation := by
  refine of_leftInverse fun P => ?_
  let Q : Subrepresentation ρ := ⟨P.toSubmodule, fun g x hx => by
    have := P.toSubmodule.smul_mem (χ (g⁻¹)) (P.apply_mem_toSubmodule g hx)
    simpa only [twist_apply, LinearMap.smul_apply, smul_smul, ← map_mul,
      inv_mul_cancel, map_one, one_smul] using this⟩
  obtain ⟨f, hf⟩ := h.leftInverse Q.subtype Subtype.val_injective
  exact ⟨f.twistMap χ, hf⟩

lemma line (χ : G →* k) : (line χ).IsSemisimpleRepresentation :=
  trivial.twist χ

private def double [Module.Finite k V] (ρ : Representation k G V) : ρ ≃ᵣ ρ.dual.dual :=
  .ofLinearEquiv (Module.evalEquiv k V) (by
    intro g x
    apply LinearMap.ext; intro y
    change y (ρ g x) = y (ρ (g⁻¹⁻¹) x)
    rw [inv_inv])

/-- Dual preserves semisimplicity. The inclusion `i : P → Vᘁ` gives
a surjection `V → Pᘁ`. Dualizing a section yields a retraction of `i`. -/
lemma dual [Module.Finite k V] (h : ρ.IsSemisimpleRepresentation) :
    ρ.dual.IsSemisimpleRepresentation := by
  refine of_leftInverse fun P => ?_
  obtain ⟨f, hf⟩ := (h.congr (double ρ)).rightInverse P.subtype.dualIntertwining
    (by
      change Surjective P.toSubmodule.subtype.dualMap
      exact LinearMap.dualMap_surjective_of_injective (V₁ := P.toSubmodule) Subtype.val_injective)
  let g := f.dualIntertwining.comp (double ρ.dual).toIntertwiningMap
  let e := double (V := P.toSubmodule) P.toRepresentation
  refine ⟨e.symm.toIntertwiningMap.comp g, fun x => ?_⟩
  change e.symm (g (P.subtype x)) = x
  refine Eq.trans (congrArg e.symm ?_) (e.symm_apply_apply x)
  exact LinearMap.ext fun y => DFunLike.congr_fun (hf y) x

/-- Socle argument at the submodule level. -/
private lemma socle_aux {L : Type*} [CompleteLattice L] [WellFoundedLT L]
    (h : ∀ a : L, (∀ e : L ≃o L, a ≤ e a) → ∃ b, IsCompl a b) :
    sSup {x : L | IsAtom x} = ⊤ := by
  let a := sSup {x : L | IsAtom x}
  have ha : ∀ e : L ≃o L, a ≤ e a := fun e => sSup_le fun x hx =>
    e.symm_apply_le.mp (le_sSup ((e.symm.isAtom_iff x).mpr hx))
  obtain ⟨b, hb⟩ := h a ha
  rcases IsAtomic.eq_bot_or_exists_atom_le b with rfl | ⟨x, hx, hxb⟩
  · simpa using hb.sup_eq_top
  · exact (hx.1 (le_bot_iff.mp (hb.disjoint (le_sSup hx) hxb))).elim

/-- For semisimplicity, it suffices to complement subrepresentations
invariant under *all* automorphisms of the lattice. Indeed the socle
(join of all atoms) is one such, and a complement must be zero since
it contains no atom. -/
private lemma of_invariant [Module.Finite k V]
    (h : ∀ P : Subrepresentation ρ,
      (∀ e : Subrepresentation ρ ≃o Subrepresentation ρ, P ≤ e P) → ∃ Q, IsCompl P Q) :
    ρ.IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule,
    ← sSup_simples_eq_top_iff_isSemisimpleModule]
  simp_rw [isSimpleModule_iff_isAtom]
  let f : Subrepresentation ρ ≃o Submodule k[G] ρ.asModule :=
    Subrepresentation.subrepresentationSubmoduleOrderIso
  have : WellFoundedLT (Submodule k[G] ρ.asModule) := by
    refine StrictMono.wellFoundedLT
      (f := fun a => Module.finrank k (f.symm a).toSubmodule) ?_
    intro a b hab
    exact Submodule.finrank_lt_finrank_of_lt (f.symm.strictMono hab)
  refine socle_aux fun a ha => ?_
  obtain ⟨Q, hQ⟩ := h (f.symm a) fun e =>
    f.symm_apply_le.mpr (ha (f.symm.trans (e.trans f)))
  exact ⟨_, f.apply_symm_apply a ▸ hQ.map f⟩

variable (N : Subgroup G) [hn : N.Normal]

private def rotate (g : G) (P : Subrepresentation (ρ.pull N.subtype)) :
    Subrepresentation (ρ.pull N.subtype) :=
  ⟨P.toSubmodule.comap (ρ g), fun n x hx => by
    change ρ g (ρ n x) ∈ P.toSubmodule
    let m : N := ⟨_, hn.conj_mem _ n.property g⟩
    have : ρ m (ρ g x) ∈ P.toSubmodule := P.apply_mem_toSubmodule m hx
    simpa [m, map_mul] using this⟩

private def rotateIso (g : G) :
    Subrepresentation (ρ.pull N.subtype) ≃o Subrepresentation (ρ.pull N.subtype) where
  toFun := rotate N g
  invFun := rotate N g⁻¹
  left_inv P := SetLike.ext fun x => by
    change ρ g (ρ g⁻¹ x) ∈ P ↔ _
    rw [self_inv_apply]
  right_inv P := SetLike.ext fun x => by
    change ρ g⁻¹ (ρ g x) ∈ P ↔ _
    rw [inv_self_apply]
  map_rel_iff' {P Q} := by
    refine ⟨?_, fun h _ hx => h hx⟩
    intro h x hx
    rw [← self_inv_apply ρ g x] at hx ⊢
    exact @h (ρ g⁻¹ x) hx

/-- Clifford-type lemma. -/
lemma normal [Module.Finite k V] (h : ρ.IsSemisimpleRepresentation) :
    (ρ.pull N.subtype).IsSemisimpleRepresentation := by
  refine of_invariant fun P hP => ?_
  let P' : Subrepresentation ρ :=
    ⟨P.toSubmodule, fun g _ hx => hP (rotateIso N g) hx⟩
  obtain ⟨Q, hQ⟩ := h.complement P'
  exact ⟨⟨Q.toSubmodule, fun n => Q.apply_mem_toSubmodule n⟩,
    Subrepresentation.isCompl_iff_toSubmodule.mpr hQ⟩

variable [CharZero k]

/-- Average a retraction over cosets of the image. -/
private lemma average (φ : H →* G) (hφ : φ.range.FiniteIndex) (i : σ →ᵣ ρ)
    (f : ρ.pull φ →ᵣ σ.pull φ) (hf : LeftInverse f i) :
    ∃ r : ρ →ᵣ σ, LeftInverse r i := by
  let t (g : G) := σ g ∘ₗ f.toLinearMap ∘ₗ ρ g⁻¹
  let T : G ⧸ φ.range → V →ₗ[k] W := Quotient.lift t (by
    intro a b hab
    obtain ⟨h, hh⟩ := QuotientGroup.leftRel_apply.mp hab
    ext x
    change σ a (f (ρ a⁻¹ x)) = σ b (f (ρ b⁻¹ x))
    have := f.comm h (ρ b⁻¹ x)
    simp only [pull_apply, hh, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_right] at this
    rw [this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left])
  let := Fintype.ofFinite (G ⧸ φ.range)
  let n := Fintype.card (G ⧸ φ.range)
  let r : V →ₗ[k] W := (n : k)⁻¹ • ∑ c, T c
  have hr : ∀ g x, r (ρ g x) = σ g (r x) := by
    intro g x
    simp only [r, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    symm
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun c => ?_
    refine Quotient.inductionOn c fun a => ?_
    change σ g (t a x) = t (g * a) (ρ g x)
    simp [t]
  refine ⟨.ofLinearMap r hr, fun x => ?_⟩
  have hh : ∀ c, T c (i x) = x := by
    intro c
    refine Quotient.inductionOn c fun a => ?_
    change σ a (f (ρ a⁻¹ (i x))) = x
    rw [← i.comm, hf, self_inv_apply]
  change r (i x) = x
  simp only [r, LinearMap.smul_apply, LinearMap.sum_apply, hh]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) x

lemma of_pull (φ : H →* G) (hφ : φ.range.FiniteIndex)
    (h : (ρ.pull φ).IsSemisimpleRepresentation) : ρ.IsSemisimpleRepresentation := by
  refine of_leftInverse fun P => ?_
  obtain ⟨f, hf⟩ := h.leftInverse (P.subtype.pullMap φ) Subtype.val_injective
  exact average φ hφ P.subtype f hf

lemma restrict [Module.Finite k V] (h : ρ.IsSemisimpleRepresentation)
    (S : Subgroup G) [S.FiniteIndex] : (ρ.pull S.subtype).IsSemisimpleRepresentation := by
  refine of_pull (Subgroup.inclusion S.normalCore_le) ?_ (h.normal _)
  rw [Subgroup.inclusion_range]
  infer_instance

lemma of_restrict (S : Subgroup G) [S.FiniteIndex]
    (h : (ρ.pull S.subtype).IsSemisimpleRepresentation) : ρ.IsSemisimpleRepresentation :=
  of_pull _ (by rw [Subgroup.range_subtype]; infer_instance) h

lemma pull [Module.Finite k V] (h : ρ.IsSemisimpleRepresentation)
    (φ : H →* G) (hφ : φ.range.FiniteIndex) : (ρ.pull φ).IsSemisimpleRepresentation := by
  refine of_leftInverse fun P => ?_
  let Q : Subrepresentation (ρ.pull φ.range.subtype) := ⟨P.toSubmodule, by
    rintro ⟨_, g, rfl⟩; exact P.apply_mem_toSubmodule g⟩
  obtain ⟨f, hf⟩ := (h.restrict _).leftInverse Q.subtype Subtype.val_injective
  exact ⟨f.pullMap φ.rangeRestrict, hf⟩

omit [CharZero k] in
private lemma restrict_ker : ρ.pull ρ.ker.subtype = Representation.trivial k _ _ :=
  MonoidHom.ext fun g => g.2

lemma of_ker (h : ρ.ker.FiniteIndex) : ρ.IsSemisimpleRepresentation :=
  of_restrict ρ.ker (by rw [restrict_ker]; exact trivial)

open _root_.TensorProduct

omit [CharZero k] in
lemma trivial_tprod [Module.Finite k V] (h : σ.IsSemisimpleRepresentation) :
    ((Representation.trivial k G V).tprod σ).IsSemisimpleRepresentation := by
  let b := Module.finBasis k V
  let p := Representation.pi (fun _ : Fin (Module.finrank k V) => σ)
  let f : p →ᵣ (Representation.trivial k G V).tprod σ :=
    .ofLinearMap (∑ i, (mk k V W (b i)) ∘ₗ LinearMap.proj i) (by
      intro g x
      simp [LinearMap.sum_apply, p])
  refine (pi fun _ => h).of_surjective f fun z => ?_
  induction z with
  | add _ _ hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add ..⟩
  | tmul x y =>
    refine ⟨fun i => b.repr x i • y, ?_⟩
    simp only [f, IntertwiningMap.ofLinearMap_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, mk_apply, ← smul_tmul, ← sum_tmul, b.sum_repr]

/-- Tensoring with an Artin representation preserves semisimplicity
by restriction to a finite-index subgroup. -/
lemma tprod [Module.Finite k V] [Module.Finite k W] (h : σ.IsSemisimpleRepresentation)
    (hρ : ρ.ker.FiniteIndex) : (ρ.tprod σ).IsSemisimpleRepresentation := by
  refine of_restrict ρ.ker ?_
  change ((ρ.pull ρ.ker.subtype).tprod (σ.pull ρ.ker.subtype)).IsSemisimpleRepresentation
  rw [restrict_ker]
  exact (h.restrict _).trivial_tprod

end IsSemisimpleRepresentation

end Representation

end OAI.NumberTheory.BirchSwinnertonDyer
