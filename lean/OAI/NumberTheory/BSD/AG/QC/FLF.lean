module
public import OAI.NumberTheory.BSD.AG.QC.Affine
public import OAI.NumberTheory.BSD.AG.End.FLFMap
public import OAI.NumberTheory.BSD.AG.End.FLFMore

/-!
# Finite locally free sheaves

These are QC. On affines they correspond to finite locally free
modules; we use constant rank throughout. Thus they push along finite
locally free morphisms.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

open scoped TensorProduct

namespace BC

section

variable {R S : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
variable [Module R M] [Module S N]
variable {f : M →ₛₗ[σ] N} {m n : ℕ}

theorem flf (hf : BC f) (h : FLF R M n) : FLF S N n := by
  let := σ.toAlgebra
  let := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := ⟨fun _ _ _ => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  exact h.isBaseChange (BC.isBaseChange (f := f) hf)

theorem flf_push (hf : Function.Bijective f) (hσ : σ.FLF m) (h : FLF S N n) :
    FLF R M (m*n) := by
  let := σ.toAlgebra
  let := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := ⟨fun _ _ _ => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  exact (hσ.module.trans h).equiv (LinearEquiv.ofBijective (linearize f) hf).symm

end

section

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module R M] [Module S N] [Module T P]

theorem move_basis {ι : Type*}
    {f : M →ₛₗ[algebraMap R S] N} (hf : BC f) (b : Module.Basis ι S N)
    {g : M →ₛₗ[algebraMap R T] P} (hg : BC g) (τ : S →ₐ[R] T) :
    Nonempty (Module.Basis ι T P) := by
  obtain ⟨h, e, -⟩ := hf.extend τ.toRingHom g (fun a => τ.commutes a)
  have hh := (hf.comp_iff_of h g (fun a => τ.commutes a) e).mp hg
  obtain ⟨b', -⟩ := ((Sh.IsFrame.basis b).bc_iff _).mp hh
  exact ⟨b'⟩

theorem basis_iff_localized {ι : Type*} (D : Submonoid R) [IsLocalization D S]
    {f : M →ₛₗ[algebraMap R S] N} (hf : BC f) :
    Nonempty (Module.Basis ι S N) ↔
      Nonempty (Module.Basis ι (Localization D) (Localization D ⊗[R] M)) := by
  have hg := (semilin_iff (S := Localization D) (TensorProduct.mk R (Localization D) M 1)).mpr
    (TensorProduct.isBaseChange _ _ _)
  let e := IsLocalization.algEquiv D S (Localization D)
  exact ⟨fun ⟨b⟩ => hf.move_basis b hg e.toAlgHom,
    fun ⟨b⟩ => hg.move_basis b hf e.symm.toAlgHom⟩

end
end BC

namespace Sh

variable {X Y : Space} {M : Sh X} {N : Sh Y}
variable {ι : Type} {m n : ℕ}

section affine
variable [Affine X]

theorem LocallyFree.flf [Finite ι] (h : M.LocallyFree ι) :
    FLF (O X) M.Γ (Nat.card ι) := by
  refine FLF.of_local ?_
  intro p
  obtain ⟨x, rfl⟩ := Affine.surjective_prime p
  obtain ⟨U, hx, hU⟩ := h.locally_frame x
  obtain ⟨a, ha, e⟩ := Affine.exists_basicOpen hx
  obtain ⟨s, hs⟩ := hU (basicOpen a).incl (fun y => e y.x.property) _ (M.isPull _)
  obtain ⟨b, -⟩ := hs.isFrame
  obtain ⟨b'⟩ := (BC.basis_iff_localized (Submonoid.powers a) (ι := ι)
    ((M.isPull _).bc h.qc)).mp ⟨b⟩
  exact ⟨a, Germ.notMem_prime.mpr ha, FLF.of_basis b'⟩

theorem LocallyFree.flf_fin (h : M.LocallyFree (Fin n)) :
    FLF (O X) M.Γ n := Nat.card_fin n ▸ h.flf

theorem QC.frame (h : M.QC) (b : Module.Basis ι (O X) M.Γ) : Frame b :=
  fun x => ((IsFrame.basis b).bc_iff _).mp (h.bc x)

theorem QC.locallyFree (h : M.QC) (hf : FLF (O X) M.Γ n) :
    M.LocallyFree (Fin n) := by
  rw [locallyFree_iff_frame]
  intro x
  obtain ⟨a, ha, b⟩ := hf.basis_local x.prime
  obtain ⟨b'⟩ := (BC.basis_iff_localized (Submonoid.powers a) (h.bc_basicOpen a)).mpr b
  exact ⟨basicOpen a, Germ.notMem_prime.mp ha, b', (h.restrict _).frame b'⟩

theorem locallyFree_iff_flf : M.LocallyFree (Fin n) ↔ M.QC ∧ FLF (O X) M.Γ n :=
  ⟨fun h => ⟨h.qc, h.flf_fin⟩, fun h => h.1.locallyFree h.2⟩

theorem LocallyFree.lift [Finite ι] (h : M.LocallyFree ι)
    {L K : Sh X} {u : Arrow L K} (hu : u.Surjective)
    (hL : L.QC) (hK : K.QC) (v : Arrow M K) :
    ∃ w : Arrow M L, u.comp w = v := by
  have := h.flf.projective
  obtain ⟨l, e⟩ := Module.projective_lifting_property u.G v.G (hu.Γ hL hK)
  obtain ⟨w, ew⟩ := (h.qc.maps (Hom.id X) L).2 l
  change w.G = l at ew
  subst l
  exact ⟨w, h.qc.map_ext (LinearMap.congr_fun e)⟩

theorem QC.generated (h : M.QC) [Module.Finite (O X) M.Γ] :
    ∃ (n : ℕ) (u : Arrow (trivialBundle X (Fin n)) M), u.Surjective := by
  obtain ⟨n, s, e⟩ := Module.Finite.exists_fin (R := O X) (M := M.Γ)
  obtain ⟨u, eu, -⟩ := (trivialBundle.frame X (Fin n)).unique (Hom.id X) s
  refine ⟨n, u, Map.surjective_of_Γ h ?_⟩
  have le : (⊤ : Submodule (O X) M.Γ) ≤ LinearMap.range u.G := by
    rw [← e]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨_, eu i⟩
  exact fun t => le (Submodule.mem_top (x := t))

end affine

theorem LocallyFree.fin [Finite ι] (h : M.LocallyFree ι) :
    M.LocallyFree (Fin (Nat.card ι)) :=
  h.reindex (Finite.equivFin ι).symm

theorem LocallyFree.stalk_flf [Finite ι] (h : M.LocallyFree ι) (x) :
    FLF (Germ x) (M.stalk x) (Nat.card ι) := by
  obtain ⟨s, hs⟩ := h x
  obtain ⟨b, -⟩ := hs.self_of_nhds.2
  exact FLF.of_basis b

theorem LocallyFree.rank_unique (h : M.LocallyFree (Fin m))
    (h' : M.LocallyFree (Fin n)) (x : Point X) : m = n := by
  simpa using (h.stalk_flf x).uniq (h'.stalk_flf x)

variable [QCS X]

theorem locallyFree_of_affine
    (h : ∀ (U : Open X) [Affine U.space], (M.restrict U).LocallyFree ι) :
    M.LocallyFree ι := by
  apply locallyFree_local
  intro x
  obtain ⟨_, U, ha, hU⟩ := QCS.cover (X := X)
  obtain ⟨i, hx⟩ := hU x
  exact ⟨_, (U i).incl, (U i).isOpenImmersion_incl, by rw [Open.range_incl]; exact hx,
    _, _, M.isPull _, h _⟩

theorem Map.IsPush.locallyFree {f : Hom Y X} {φ : Map f M N}
    (hφ : φ.IsPush) (hf : f.FLF m) (h : N.LocallyFree (Fin n)) :
    M.LocallyFree (Fin (m*n)) := by
  apply locallyFree_of_affine
  intro U _
  obtain ⟨ha, hr⟩ := hf (f.cart_restrict U).flip inferInstance
  have h' := h.pull (N.isPull (f.pre U).incl)
  exact ((hφ.restrict U).qc h'.qc).locallyFree
    (BC.flf_push (hφ.restrict U).Γ hr h'.flf_fin)

theorem SES.locallyFree_left {L K : Sh X} {u : Arrow M L} {v : Arrow L K}
    (h : SES u v) (hL : L.LocallyFree (Fin m)) (hK : K.LocallyFree (Fin n)) :
    M.LocallyFree (Fin (m-n)) := by
  apply locallyFree_of_affine
  intro U _
  have r := h.pull_open U.isOpenImmersion_incl
  have l := hL.pull (L.isPull U.incl)
  have k := hK.pull (K.isPull U.incl)
  exact (r.2.1.qc_left r.1 l.qc k.qc).locallyFree
    (FLF.kernel (f := (u.pull U.incl).G) (g := (v.pull U.incl).G) l.flf_fin k.flf_fin
      r.1.Γ (r.2.1.Γ r.1) (r.2.2.Γ l.qc k.qc))

end Sh
end OAI.NumberTheory.BSD.AG
