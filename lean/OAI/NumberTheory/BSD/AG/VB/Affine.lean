module
public import OAI.NumberTheory.BSD.AG.VB.Triv
public import OAI.NumberTheory.BSD.AG.VB.Split
public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import OAI.NumberTheory.BSD.AG.QC.BC
public import OAI.NumberTheory.BSD.AG.End.FLF

import OAI.NumberTheory.BSD.AG.VB.Sheaf
import OAI.NumberTheory.BSD.AG.VB.Subquot
import OAI.NumberTheory.BSD.AG.VB.Pi
import OAI.NumberTheory.BSD.AG.QC.FLF
import OAI.NumberTheory.BSD.AG.Coh.BC

/-!
# Vector bundles on affine spaces

* Sections of a bundle on an affine form a finite locally free module of the given rank.
* Pullback of sections realizes scalar extension (even on a non-affine test space).
* Morphisms, surjections, injections and short exact sequences correspond to linear maps,
  surjections, split injections and short exact sequences on sections.
* Every bundle is a retract of a finite trivial bundle.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.AG

open Function

variable {X Y : Space} {E F G : VB X} {V : VB Y}

namespace VB

variable [Affine X] {f : E ⟶ᵥ F} {g : F ⟶ᵥ G}

theorem flf_Γ (E : VB X) : FLF (O X) E.Γ E.rank := by
  simpa only [Nat.card_eq_fintype_card, rank] using E.sh_locallyFree.flf.equiv E.shΓ.symm

theorem bc_eval (E : VB X) (p) : BC (E.eval p) := by
  have h := (E.sh_qc.bc p).comp (BC.equiv E.shΓ)
  exact (h.comp_iff_of _ _
    (fun s => Germ.eval_mouth (s.reg.regAt p))
    (fun s => stalkEval_germ (s.isSection p))).mpr (E.bc_stalkEval p)

/-! ### Morphisms -/

namespace Hom

theorem bijective_comp_Γpull (E : VB X) (V : VB Y) (k : AG.Hom Y X) :
    Bijective (fun f : E.pull k ⟶ᵥ V => f.Γ.comp (E.Γpull k)) := by
  constructor
  · intro f g h
    refine (shOfPull_bijective E V k).1 (E.sh_qc.map_ext ?_)
    intro s
    obtain ⟨s, rfl⟩ := E.shΓ.surjective s
    rw [shOfPull_Γ, shOfPull_Γ]
    exact congrArg V.shΓ (LinearMap.congr_fun h s)
  · intro m
    obtain ⟨φ, e⟩ := (E.sh_qc.maps k V.sh).2
      (V.shΓ.toLinearMap.comp (m.comp E.shΓ.symm.toLinearMap))
    obtain ⟨f, rfl⟩ := (shOfPull_bijective E V k).2 φ
    refine ⟨f, LinearMap.ext fun s => V.shΓ.injective ?_⟩
    beta_reduce at e
    rw [LinearMap.comp_apply, ← shOfPull_Γ, e, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

def ΓpullEquiv (E : VB X) (V : VB Y) (k : AG.Hom Y X) :
    (E.pull k ⟶ᵥ V) ≃ₗ[O Y] (E.Γ →ₛₗ[k.reg] V.Γ) :=
  LinearEquiv.ofBijective
    { toFun := fun f => f.Γ.comp (E.Γpull k)
      map_add' := fun f g => by rw [add_Γ]; rfl
      map_smul' := fun s f => by rw [osmul_Γ]; rfl }
    (bijective_comp_Γpull E V k)

@[simp] theorem ΓpullEquiv_apply (k : AG.Hom Y X) (f : E.pull k ⟶ᵥ V) :
    ΓpullEquiv E V k f = f.Γ.comp (E.Γpull k) := rfl

@[simp] theorem ΓpullEquiv_symm_Γ_apply (k : AG.Hom Y X) (m) (s) :
    ((ΓpullEquiv E V k).symm m).Γ (E.Γpull k s) = m s :=
  LinearMap.congr_fun ((ΓpullEquiv E V k).apply_symm_apply m) s

theorem bijective_Γ (E F : VB X) :
    Bijective (fun f : E ⟶ᵥ F => f.Γ) :=
  bijective_comp_Γpull E F (.id X)

def ΓEquiv (E F : VB X) :
    (E ⟶ᵥ F) ≃ₗ[O X] (E.Γ →ₗ[O X] F.Γ) :=
  LinearEquiv.ofBijective (ΓLinear E F) (bijective_Γ E F)

@[simp] theorem ΓEquiv_apply (f : E ⟶ᵥ F) :
    ΓEquiv E F f = f.Γ := rfl

@[simp] theorem ΓEquiv_symm_Γ (m) :
    ((ΓEquiv E F).symm m).Γ = m :=
  (ΓEquiv E F).apply_symm_apply m

theorem ext_Γ {g : E ⟶ᵥ F} (h : f.Γ = g.Γ) : f = g :=
  (bijective_Γ E F).1 h

/-! ### Exactness -/

omit [Affine X] in
private theorem shΓ_comm (f : E ⟶ᵥ F) :
    f.sh.Γ ∘ E.shΓ = F.shΓ ∘ f.Γ :=
  funext (f.sh_Γ ·)

theorem surj_iff_Γ : f.Surj ↔ Surjective f.Γ := by
  rw [surj_iff_sh, Sh.Map.surjective_iff_Γ E.sh_qc F.sh_qc,
    ← E.shΓ.surjective.of_comp_iff, shΓ_comm]
  exact Surjective.of_comp_iff' F.shΓ.bijective _

theorem bij_iff_Γ : f.Bij ↔ Bijective f.Γ := by
  rw [bij_iff_sh, Sh.Map.bijective_iff_Γ E.sh_qc F.sh_qc,
    ← E.shΓ.bijective.of_comp_iff, shΓ_comm]
  exact Bijective.of_comp_iff' F.shΓ.bijective _

theorem Surj.Γ (h : f.Surj) : Surjective f.Γ :=
  surj_iff_Γ.mp h

end Hom

theorem SES.Γ (h : SES f g) : LinSES f.Γ g.Γ :=
  ⟨h.inj.Γ, h.Γ_exact, h.surj.Γ⟩

theorem ses_iff_Γ : SES f g ↔ LinSES f.Γ g.Γ := by
  refine ⟨SES.Γ, fun h => ?_⟩
  rw [ses_iff_sh, Sh.Map.ses_iff_Γ E.sh_qc F.sh_qc G.sh_qc]
  have H : LinSES f.sh.G g.sh.G :=
    h.transfer E.shΓ F.shΓ G.shΓ f.sh_Γ g.sh_Γ
  exact ⟨H.inj, H.exact, H.surj⟩

namespace Hom

theorem Surj.rightInverse (h : f.Surj) : ∃ r, f.comp r = F.id := by
  have := F.flf_Γ.projective
  obtain ⟨r, hr⟩ := SplitSurj.of_projective h.Γ
  exact ⟨(ΓEquiv F E).symm r, ext_Γ (by rw [comp_Γ, ΓEquiv_symm_Γ, id_Γ, hr])⟩

theorem leftInverse_of_split (h : SplitInj f.Γ) :
    ∃ r : F ⟶ᵥ E, r.comp f = E.id := by
  obtain ⟨r, hr⟩ := h
  exact ⟨(ΓEquiv F E).symm r, ext_Γ (by rw [comp_Γ, ΓEquiv_symm_Γ, id_Γ, hr])⟩

theorem inj_iff_Γ : f.Inj ↔ SplitInj f.Γ := by
  constructor
  · intro h
    obtain ⟨G, g, H⟩ := h.coker
    have := G.flf_Γ.projective
    exact H.Γ.splitInj
  · intro h
    obtain ⟨r, hr⟩ := leftInverse_of_split h
    exact inj_of_leftInverse r hr

theorem Inj.leftInverse (h : f.Inj) :
    ∃ r : F ⟶ᵥ E, r.comp f = E.id :=
  leftInverse_of_split (inj_iff_Γ.mp h)

end Hom

theorem noExt (E F : VB X) : E.NoExt F :=
  fun h => h.inj.leftInverse

/-! ### Retracts -/

private theorem retract_of_Γ (E : VB X) (T : ℕ → VB X)
    (e : ∀ n, (T n).Γ ≃ₗ[O X] (Fin n → O X)) :
    ∃ n, ∃ i : E ⟶ᵥ T n, ∃ r : T n ⟶ᵥ E, r.comp i = E.id := by
  have := E.flf_Γ.finite
  obtain ⟨n, m, hm⟩ := Module.Finite.exists_fin' (O X) E.Γ
  obtain ⟨r, hr⟩ := (Hom.bijective_Γ (T n) E).2 (m.comp (e n).toLinearMap)
  beta_reduce at hr
  have h : r.Surj := by
    rw [Hom.surj_iff_Γ, hr]
    exact hm.comp (e n).surjective
  obtain ⟨i, h⟩ := h.rightInverse
  exact ⟨_, i, r, h⟩

theorem retract_triv (E : VB X) :
    ∃ n, ∃ i : E ⟶ᵥ triv X (Fin n), ∃ r : triv X (Fin n) ⟶ᵥ E, r.comp i = E.id :=
  retract_of_Γ E _ (fun _ => trivΓEquiv ..)

theorem generated (E : VB X) : E.Generated := by
  obtain ⟨n, i, r, h⟩ := E.retract_triv
  exact ⟨n, r, Hom.surj_of_rightInverse i h⟩

theorem retract_pi_zero (E : VB X) :
    ∃ n, ∃ i : E ⟶ᵥ pi (fun _ : Fin n => (0 : Line X).vb),
    ∃ r : pi (fun _ : Fin n => (0 : Line X).vb) ⟶ᵥ E, r.comp i = E.id := by
  let e : (0 : Line X).vb.Γ ≃ₗ[O X] O X :=
    (trivΓEquiv X Unit).trans (LinearEquiv.funUnique ..)
  exact retract_of_Γ E _ (fun _ => (piΓEquiv _).trans (LinearEquiv.piCongrRight fun _ => e))

theorem sum_retract (E : VB X) :
    ∃ n, ∃ i : Fin n → (E ⟶ᵥ (0 : Line X).vb), ∃ r : Fin n → ((0 : Line X).vb ⟶ᵥ E),
      ∑ j, (r j).comp (i j) = E.id := by
  obtain ⟨n, i, r, h⟩ := E.retract_pi_zero
  let B := fun _ : Fin n => (0 : Line X).vb
  refine ⟨n, fun j => (proj B j).comp i, fun j => r.comp (single B j), ?_⟩
  rw [← Hom.comp_id r, ← sum_single_comp_proj, Hom.comp_sum, Hom.sum_comp] at h
  exact h

/-! ### Base change -/

omit [Affine X] in
theorem bc_Γpull_triv (ι : Type) [Fintype ι] [DecidableEq ι] (k : AG.Hom Y X) :
    BC ((triv X ι).Γpull k) := by
  let b (Z : Space) := (Pi.basisFun (O Z) ι).map (trivΓEquiv Z ι).symm
  let m : (triv X ι).Γ →ₛₗ[k.reg] (triv Y ι).Γ := (triv X ι).Γpull k
  change BC m
  rw [(Sh.IsFrame.basis (b X)).bc_iff]
  refine ⟨b Y, fun i => ?_⟩
  dsimp only [b]
  rw [Module.Basis.map_apply, Module.Basis.map_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  apply Subtype.ext
  funext j
  change ι at j
  change ((Pi.single i 1 : ι → O Y) j).val = (k.reg ((Pi.single i 1 : ι → O X) j)).val
  simp only [Pi.single_apply]
  split <;> simp

omit [Affine X] in
theorem bc_Γpull_of_retract (k : AG.Hom Y X)
    (i : E ⟶ᵥ F) (r : F ⟶ᵥ E) (hi : r.comp i = E.id)
    (h : BC (F.Γpull k)) : BC (E.Γpull k) := by
  refine h.retract i.Γ r.Γ (i.pull k).Γ (r.pull k).Γ
    ?_ ?_ (i.Γpull_Γ k) (r.Γpull_Γ k)
  · intro s; rw [← LinearMap.comp_apply, ← Hom.comp_Γ, hi, Hom.id_Γ]; rfl
  · intro s; rw [← LinearMap.comp_apply, ← Hom.comp_Γ, ← Hom.comp_pull, hi, Hom.id_pull, Hom.id_Γ]; rfl

theorem bc_Γpull (E : VB X) (k : AG.Hom Y X) : BC (E.Γpull k) := by
  obtain ⟨n, i, r, h⟩ := E.retract_triv
  exact bc_Γpull_of_retract k i r h (bc_Γpull_triv _ k)

theorem flf_pull_Γ (E : VB X) (k : AG.Hom Y X) :
    FLF (O Y) (E.pull k).Γ E.rank :=
  (E.bc_Γpull k).flf E.flf_Γ

/-- On pullbacks from affines, maps _out_ of the pulled bundle can be described
on sections, even without affineness of `Y`. -/
theorem Hom.bijective_Γ_of_pull_source (E : VB X) (V : VB Y) (k : AG.Hom Y X) :
    Bijective (fun f : E.pull k ⟶ᵥ V => f.Γ) := by
  constructor
  · intro f g h
    change f.Γ = g.Γ at h
    exact (bijective_comp_Γpull E V k).1 (by dsimp only; rw [h])
  · intro m
    obtain ⟨f, e⟩ := (bijective_comp_Γpull E V k).2 (m.comp (E.Γpull k))
    exact ⟨f, (E.bc_Γpull k).hom_ext (LinearMap.congr_fun e)⟩

end VB

namespace Line

variable [Affine X]

theorem flf_Γ (L : Line X) : FLF (O X) L.Γ 1 :=
  L.vb.flf_Γ.equiv L.ΓEquiv

theorem bc_eval (L : Line X) (p) : BC (L.eval p) := by
  let e : L.vb.Fiber p ≃ₗ[p.R] p.R := LinearEquiv.funUnique Unit p.R p.R
  exact (L.vb.bc_eval p).transfer L.ΓEquiv e L.ΓEquiv.bijective e.bijective (fun _ => rfl)

theorem bc_Γpull (L : Line X) (k : AG.Hom Y X) : BC (L.Γpull k) :=
  (L.vb.bc_Γpull k).transfer L.ΓEquiv (L.pull k).ΓEquiv.toLinearMap
    L.ΓEquiv.bijective (L.pull k).ΓEquiv.bijective (fun _ => rfl)

theorem flf_pull_Γ (L : Line X) (k : AG.Hom Y X) :
    FLF (O Y) (L.pull k).Γ 1 :=
  (L.bc_Γpull k).flf L.flf_Γ

theorem generated (L : Line X) : L.Generated :=
  L.vb.generated

end Line
end OAI.NumberTheory.BSD.AG
