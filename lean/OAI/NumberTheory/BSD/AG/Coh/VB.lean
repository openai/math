module
public import OAI.NumberTheory.BSD.AG.VB.Sheaf
public import OAI.NumberTheory.BSD.AG.Coh.QCS
public import OAI.NumberTheory.BSD.AG.Coh.StableSections
public import OAI.NumberTheory.BSD.AG.Coh.Euler
import OAI.NumberTheory.BSD.AG.Coh.Restrict
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Vector bundle cohomology

Specialization of sheaf cohomology.

* `E.H n`, `E.Acyclic`, `E.Hpull f n`, `E.Hzero` identifying degree
  zero with `E.Γ`. Also for lines.
* Functoriality, SES, flat base change, affine vanishing,
  Euler characteristic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

open Function

variable {X Y Z : Space} {E F G : VB X} {L M : Line X} {f : AG.Hom Y X}
  {A B K : Type} [CommRing A] [CommRing B] [Field K] {σ : A →+* B} {n : ℕ}

namespace VB

abbrev H (E : VB X) (n : ℕ) : Type 1 := E.sh.H n
abbrev Acyclic (E : VB X) : Prop := E.sh.Acyclic

@[implicit_reducible] def Hzero (E : VB X) : E.H 0 ≃ₗ[O X] E.Γ :=
  E.shΓ.symm

namespace Hom

@[implicit_reducible] def H (u : E ⟶ᵥ F) (n : ℕ) : E.H n →ₗ[O X] F.H n :=
  u.sh.LH n

theorem H_Hzero_symm (u : E ⟶ᵥ F) (s : E.Γ) :
    u.H 0 (E.Hzero.symm s) = F.Hzero.symm (u.Γ s) :=
  u.sh_Γ s

theorem Hzero_H (u : E ⟶ᵥ F) (x : E.H 0) : F.Hzero (u.H 0 x) = u.Γ (E.Hzero x) := by
  rw [← LinearEquiv.eq_symm_apply, ← H_Hzero_symm, LinearEquiv.symm_apply_apply]

@[simp] theorem id_H (E : VB X) (n : ℕ) : E.id.H n = .id := by
  ext; simp [H]

@[simp] theorem comp_H (v : F ⟶ᵥ G) (u : E ⟶ᵥ F) (n : ℕ) :
    (v.comp u).H n = (v.H n).comp (u.H n) := by
  rw [H, comp_sh]
  exact LinearMap.ext (Sh.Map.comp_H _ _)

@[simp] theorem zero_H (n : ℕ) : (0 : E ⟶ᵥ F).H n = 0 := by
  ext; simp [H]

@[simp] theorem add_H (u v : E ⟶ᵥ F) (n : ℕ) : (u + v).H n = u.H n + v.H n := by
  ext; simp [H]

@[simp] theorem osmul_H (a : O X) (u : E ⟶ᵥ F) (n : ℕ) : (a • u).H n = a • u.H n := by
  ext; simp [H]

def HLinear (E F : VB X) (n : ℕ) :
    (E ⟶ᵥ F) →ₗ[O X] E.H n →ₗ[O X] F.H n where
  toFun u := u.H n
  map_add' := by simp
  map_smul' := by simp

@[simp] theorem HLinear_apply (u : E ⟶ᵥ F) (n : ℕ) : HLinear E F n u = u.H n := rfl

@[simp] theorem neg_H (u : E ⟶ᵥ F) (n : ℕ) : (-u).H n = -u.H n :=
  map_neg (HLinear E F n) u

@[simp] theorem sub_H (u v : E ⟶ᵥ F) (n : ℕ) : (u - v).H n = u.H n - v.H n :=
  map_sub (HLinear E F n) u v

@[simp] theorem sum_H {ι : Type*} (s : Finset ι) (u : ι → E ⟶ᵥ F) (n : ℕ) :
    (∑ i ∈ s, u i).H n = ∑ i ∈ s, (u i).H n :=
  map_sum (HLinear E F n) u s

theorem Bij.H {u : E ⟶ᵥ F} (h : u.Bij) (n : ℕ) : Bijective (u.H n) :=
  h.sh.H n

section
variable (A) [Over A X]

@[implicit_reducible] def Hbase (u : E ⟶ᵥ F) (n : ℕ) : E.H n →ₗ[A] F.H n :=
  (u.H n).restrictScalars A

@[simp] theorem Hbase_apply (u : E ⟶ᵥ F) (x : E.H n) : u.Hbase A n x = u.H n x := rfl

def HbaseLinear (E F : VB X) (n : ℕ) :
    (E ⟶ᵥ F) →ₗ[A] E.H n →ₗ[A] F.H n where
  toFun u := u.Hbase A n
  map_add' := by intros; ext; simp
  map_smul' a u := LinearMap.ext fun x ↦ by
    change ((algebraMap A (O X) a • u).H n) x = a • u.H n x
    rw [osmul_H, LinearMap.smul_apply, Sh.h_algebraMap_smul]

end

end Hom

theorem H_retract (i : E ⟶ᵥ F) (r : F ⟶ᵥ E) (e : r.comp i = E.id) (n : ℕ) :
    LeftInverse (r.H n) (i.H n) := by
  intro x; rw [← LinearMap.comp_apply, ← Hom.comp_H, e, Hom.id_H]; rfl

theorem Acyclic.of_retract (i : E ⟶ᵥ F) (r : F ⟶ᵥ E) (e : r.comp i = E.id)
    (h : F.Acyclic) : E.Acyclic :=
  fun n ↦ have := h n; (H_retract i r e (n+1)).injective.subsingleton

theorem Acyclic.iso (h : E.Acyclic) (e : E ≃ᵥ F) : F.Acyclic :=
  h.of_retract _ _ e.hom_inv

namespace Iso

def H (e : E ≃ᵥ F) (n : ℕ) : E.H n ≃ₗ[O X] F.H n :=
  LinearEquiv.ofLinearMap (e.hom.H n) (e.inv.H n)
    (by rw [← Hom.comp_H, e.hom_inv, Hom.id_H])
    (by rw [← Hom.comp_H, e.inv_hom, Hom.id_H])

theorem H_apply (e : E ≃ᵥ F) (x : E.H n) : e.H n x = e.hom.H n x := rfl

@[simp] theorem symm_H (e : E ≃ᵥ F) (n : ℕ) : e.symm.H n = (e.H n).symm := rfl

@[simp] theorem refl_H (E : VB X) (n : ℕ) : (refl E).H n = .refl _ _ := by
  ext; simp [H_apply]

@[simp] theorem trans_H (e : E ≃ᵥ F) (e' : F ≃ᵥ G) (n : ℕ) :
    (e.trans e').H n = (e.H n).trans (e'.H n) := by
  ext; simp [H_apply]

theorem Hzero_H (e : E ≃ᵥ F) (x : E.H 0) : F.Hzero (e.H 0 x) = e.Γ (E.Hzero x) :=
  e.hom.Hzero_H x

theorem acyclic_iff (e : E ≃ᵥ F) : E.Acyclic ↔ F.Acyclic :=
  ⟨fun h ↦ h.iso e, fun h ↦ h.iso e.symm⟩

end Iso

/-! ## Pullback -/

@[implicit_reducible] def Hpull (E : VB X) (f : AG.Hom Y X) (n : ℕ) :
    E.H n →ₛₗ[f.reg] (E.pull f).H n :=
  (E.shPull f).H n

@[simp] theorem Hpull_id (x : E.H n) : E.Hpull (.id X) n x = x := by
  rw [Hpull, shPull_id]; exact Sh.Map.id_H _

theorem Hpull_comp (f : AG.Hom Y X) (g : AG.Hom Z Y) (x : E.H n) :
    E.Hpull (f.comp g) n x = (E.pull f).Hpull g n (E.Hpull f n x) := by
  rw [Hpull, shPull_comp]; exact Sh.Map.comp_H _ _ _

theorem Hpull_Hzero_symm (f : AG.Hom Y X) (s : E.Γ) :
    E.Hpull f 0 (E.Hzero.symm s) = (E.pull f).Hzero.symm (E.Γpull f s) :=
  shPull_Γ f s

theorem Hzero_Hpull (f : AG.Hom Y X) (x : E.H 0) :
    (E.pull f).Hzero (E.Hpull f 0 x) = E.Γpull f (E.Hzero x) := by
  rw [← LinearEquiv.eq_symm_apply, ← Hpull_Hzero_symm, LinearEquiv.symm_apply_apply]

theorem Hom.Hpull_H (u : E ⟶ᵥ F) (f : AG.Hom Y X) (x : E.H n) :
    F.Hpull f n (u.H n x) = (u.pull f).H n (E.Hpull f n x) :=
  (Sh.Map.comp_H (F.shPull f) u.sh x).symm.trans (by
    rw [shPull_natural]
    exact Sh.Map.comp_H _ _ _)

theorem Iso.Hpull_H (e : E ≃ᵥ F) (f : AG.Hom Y X) (x : E.H n) :
    F.Hpull f n (e.H n x) = (e.pull f).H n (E.Hpull f n x) :=
  e.hom.Hpull_H f x

theorem Hpull_bijective (E : VB X) (hf : f.IsIso) (n : ℕ) : Bijective (E.Hpull f n) :=
  (E.isPull_shPull f).H_iso hf n

theorem acyclic_pull_iff_iso (E : VB X) (hf : f.IsIso) : (E.pull f).Acyclic ↔ E.Acyclic :=
  forall_congr' fun n ↦ ⟨fun _ ↦ (E.Hpull_bijective hf (n+1)).1.subsingleton,
    fun _ ↦ (E.Hpull_bijective hf (n+1)).2.subsingleton⟩

section
variable [Over A X] [Over A Y]

@[implicit_reducible] def HpullOver (E : VB X) (hf : f.IsOver A) (n : ℕ) :
    E.H n →ₗ[A] (E.pull f).H n :=
  (E.shPull f).HOver hf n

@[simp] theorem HpullOver_apply (hf : f.IsOver A) (x : E.H n) :
    E.HpullOver hf n x = E.Hpull f n x := rfl

end

section
variable [Over A X] [Over B Y]

@[implicit_reducible] def HpullBase (E : VB X) (hf : f.OverMap σ) (n : ℕ) :
    E.H n →ₛₗ[σ] (E.pull f).H n :=
  (E.shPull f).HBase hf n

@[simp] theorem HpullBase_apply (hf : f.OverMap σ) (x : E.H n) :
    E.HpullBase hf n x = E.Hpull f n x := rfl

theorem bc_H_zero_iff (E : VB X) (hf : f.OverMap σ) :
    BC (E.HpullBase hf 0) ↔ BC (E.ΓpullBase hf) :=
  BC.transfer_iff (E.Hzero.restrictScalars A) ((E.pull f).Hzero.restrictScalars B).toLinearMap
    E.Hzero.bijective (E.pull f).Hzero.bijective (fun x ↦ (Hzero_Hpull f x).symm)

theorem bc_H_affine [Affine X] (E : VB X) (c : f.CartOver σ) (n : ℕ) :
    BC (E.HpullBase c.overMap n) :=
  (E.isPull_shPull f).bc_H_affine c E.sh_qc n

theorem bc_Γ_affine [Affine X] (E : VB X) (c : f.CartOver σ) :
    BC (E.ΓpullBase c.overMap) :=
  (E.bc_H_zero_iff _).mp (E.bc_H_affine c 0)

variable [QCS X] [Algebra A B] [Module.Flat A B]

theorem bc_H_flat (E : VB X) (c : f.CartOver (algebraMap A B)) (n : ℕ) :
    BC (E.HpullBase c.overMap n) :=
  (E.isPull_shPull f).bc_H_flat c E.sh_qc n

theorem bc_Γ_flat (E : VB X) (c : f.CartOver (algebraMap A B)) :
    BC (E.ΓpullBase c.overMap) :=
  (E.bc_H_zero_iff _).mp (E.bc_H_flat c 0)

theorem Acyclic.pull_flat (h : E.Acyclic) (c : f.CartOver (algebraMap A B)) :
    (E.pull f).Acyclic :=
  fun n ↦ (E.bc_H_flat c _).subsingleton (h n)

end

section
variable [QCS X] [Over K X] [Over B Y] {τ : K →+* B}

theorem bc_H_field (E : VB X) (c : f.CartOver τ) (n : ℕ) :
    BC (E.HpullBase c.overMap n) :=
  letI := τ.toAlgebra
  E.bc_H_flat (A := K) (B := B) c n

theorem bc_Γ_field (E : VB X) (c : f.CartOver τ) :
    BC (E.ΓpullBase c.overMap) :=
  (E.bc_H_zero_iff _).mp (E.bc_H_field c 0)

theorem Acyclic.pull_field (h : E.Acyclic) (c : f.CartOver τ) : (E.pull f).Acyclic :=
  fun n ↦ (E.bc_H_field c _).subsingleton (h n)

end

theorem van_cover [QCS X] (E : VB X) {d} (c : QCS.CoverNum X d) (hn : d ≤ n) :
    Subsingleton (E.H n) :=
  E.sh_qc.van_cover c hn

theorem acyclic_affine [Affine X] (E : VB X) : E.Acyclic :=
  E.sh_qc.acyclic

/-! ## Euler characteristic -/

section
variable [Over K X]

variable (K) in abbrev FiniteCoh (E : VB X) : Prop := E.sh.FiniteCoh K
variable (K) in abbrev euler (E : VB X) : ℤ := E.sh.euler K

theorem Acyclic.finiteCoh (h : E.Acyclic) (hf : Module.Finite K E.Γ) : E.FiniteCoh K :=
  Sh.Acyclic.finiteCoh h (.equiv (E.Hzero.symm.restrictScalars K))

theorem FiniteCoh.finite_Γ (h : E.FiniteCoh K) : Module.Finite K E.Γ :=
  have := h.finite 0
  .equiv (E.Hzero.restrictScalars K)

theorem FiniteCoh.iso (h : E.FiniteCoh K) (e : E ≃ᵥ F) : F.FiniteCoh K :=
  h.of_equiv (fun n ↦ (e.H n).restrictScalars K)

variable (K)

theorem euler_pure (q : ℕ) (h : ∀ n, n ≠ q → Subsingleton (E.H n)) :
    E.euler K = (-1)^q * (Module.finrank K (E.H q) : ℤ) :=
  Sh.euler_pure K q h

theorem Acyclic.euler (h : E.Acyclic) : E.euler K = (Module.finrank K E.Γ : ℤ) := by
  rw [← (E.Hzero.restrictScalars K).finrank_eq]
  exact Sh.Acyclic.euler K h

theorem Iso.euler (e : E ≃ᵥ F) : E.euler K = F.euler K :=
  Sh.euler_congr (fun n ↦ (e.H n).restrictScalars K)

end

/-! ## Coefficient exact sequence

These follow by applying the sheaf lemmas to `s.sh`; see also e.g.
`Sh.SES.van₁`, `Sh.SES.finiteCoh₁`, `Sh.SES.natural`.
-/

namespace SES

variable {u : E ⟶ᵥ F} {v : F ⟶ᵥ G} (s : SES u v)

@[implicit_reducible] def δ (n : ℕ) : G.H n →ₗ[O X] E.H (n+1) :=
  s.sh.δ n

variable (A) in
@[implicit_reducible] def δbase [Over A X] (n : ℕ) : G.H n →ₗ[A] E.H (n+1) :=
  (s.δ n).restrictScalars A

variable (A) in
@[simp] theorem δbase_apply [Over A X] (x : G.H n) : s.δbase A n x = s.δ n x := rfl


include s

theorem injective_H : Injective (u.H 0) := s.sh.injective

theorem exact₁ (n : ℕ) : Function.Exact (s.δ n) (u.H (n+1)) := s.sh.exact₁ n
theorem exact₂ (n : ℕ) : Function.Exact (u.H n) (v.H n) := s.sh.exact₂ n
theorem exact₃ (n : ℕ) : Function.Exact (v.H n) (s.δ n) := s.sh.exact₃ n

theorem van₁ (hG : Subsingleton (G.H n)) (hF : Subsingleton (F.H (n+1))) :
    Subsingleton (E.H (n+1)) :=
  s.sh.van₁ hG hF

theorem van₂ (hE : Subsingleton (E.H n)) (hG : Subsingleton (G.H n)) :
    Subsingleton (F.H n) :=
  s.sh.van₂ hE hG

theorem van₃ (hF : Subsingleton (F.H n)) (hE : Subsingleton (E.H (n+1))) :
    Subsingleton (G.H n) :=
  s.sh.van₃ hF hE

theorem acyclic₂ (hE : E.Acyclic) (hG : G.Acyclic) : F.Acyclic :=
  s.sh.acyclic₂ hE hG

theorem acyclic₃ (hE : E.Acyclic) (hF : F.Acyclic) : G.Acyclic :=
  s.sh.acyclic₃ hE hF

theorem shift (h : F.Acyclic) (n : ℕ) : Bijective (s.δ (n+1)) := s.sh.shift h n

theorem euler [Over K X] (hE : E.FiniteCoh K) (hG : G.FiniteCoh K) :
    F.euler K = E.euler K + G.euler K := s.sh.euler hE hG

theorem Hpull_δ (f : AG.Hom Y X) (x : G.H n) :
    E.Hpull f (n+1) (s.δ n x) = (s.pull f).δ n (G.Hpull f n x) :=
  s.sh.natural' (s.pull f).sh (shPull_natural u f) (shPull_natural v f) x

theorem natural {E' F' G' : VB X} {u' : E' ⟶ᵥ F'} {v' : F' ⟶ᵥ G'}
    (s' : SES u' v') {a : E ⟶ᵥ E'} {b : F ⟶ᵥ F'} {c : G ⟶ᵥ G'}
    (h : b.comp u = u'.comp a) (h' : c.comp v = v'.comp b) (x : G.H n) :
    a.H (n+1) (s.δ n x) = s'.δ n (c.H n x) :=
  s.sh.natural' s'.sh (a := a.sh) (b := b.sh) (c := c.sh)
    (by rw [← Hom.comp_sh, ← Hom.comp_sh, h]) (by rw [← Hom.comp_sh, ← Hom.comp_sh, h']) x

def δΓ : G.Γ →ₗ[O X] E.H 1 :=
  (s.δ 0).comp G.Hzero.symm.toLinearMap

theorem exact_δΓ : Function.Exact v.Γ s.δΓ := by
  intro x
  change s.δ 0 (G.Hzero.symm x) = 0 ↔ _
  rw [s.exact₃ 0 _]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,(v.Hzero_H y).symm.trans (by rw [hy, LinearEquiv.apply_symm_apply])⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,v.H_Hzero_symm y⟩

theorem exact_δΓ_H : Function.Exact s.δΓ (u.H 1) := by
  intro x
  refine (s.exact₁ 0 x).trans ⟨?_, ?_⟩
  · rintro ⟨y,rfl⟩
    refine ⟨G.Hzero y,?_⟩
    simp [δΓ]
  · rintro ⟨y,rfl⟩
    exact ⟨_,rfl⟩

theorem surj_Γ_of_van (h : Subsingleton (E.H 1)) : Surjective v.Γ :=
  Exact.surjective s.exact_δΓ h

theorem van₁_of_surj_Γ (h : Surjective v.Γ) (hf : Subsingleton (F.H 1)) :
    Subsingleton (E.H 1) := by
  have hv (x : E.H 1) : x = 0 := by
    obtain ⟨y,rfl⟩ := Exact.surjective s.exact_δΓ_H hf x
    exact (s.exact_δΓ y).mpr (h y)
  exact ⟨fun a b ↦ (hv a).trans (hv b).symm⟩

theorem acyclic₁_iff (hF : F.Acyclic) (hG : G.Acyclic) :
    E.Acyclic ↔ Surjective v.Γ := by
  refine ⟨fun h ↦ s.surj_Γ_of_van (h 0), fun h n ↦ ?_⟩
  cases n with
  | zero => exact s.van₁_of_surj_Γ h (hF 0)
  | succ n => exact s.van₁ (hG n) (hF _)

end SES
end VB

/-! ## Lines -/

namespace Line

abbrev H (L : Line X) (n : ℕ) : Type 1 := L.sh.H n
abbrev Acyclic (L : Line X) : Prop := L.sh.Acyclic

@[implicit_reducible] def Hzero (L : Line X) : L.H 0 ≃ₗ[O X] L.Γ :=
  L.shΓ.symm

def Iso.H (e : L.Iso M) (n : ℕ) : L.H n ≃ₗ[O X] M.H n :=
  e.vb.H n

theorem Iso.acyclic_iff (e : L.Iso M) : L.Acyclic ↔ M.Acyclic :=
  e.vb.acyclic_iff

theorem Acyclic.iso (h : L.Acyclic) (e : L.Iso M) : M.Acyclic :=
  e.acyclic_iff.mp h

theorem Iso.Hzero_H (e : L.Iso M) (x : L.H 0) : M.Hzero (e.H 0 x) = e.Γ (L.Hzero x) :=
  (congrArg M.ΓEquiv (e.vb.Hzero_H x)).trans (e.vb_Γ _)

@[implicit_reducible] def Hpull (L : Line X) (f : AG.Hom Y X) (n : ℕ) :
    L.H n →ₛₗ[f.reg] (L.pull f).H n :=
  (L.shPull f).H n

@[simp] theorem Hpull_id (x : L.H n) : L.Hpull (.id X) n x = x := by
  exact L.vb.Hpull_id x

theorem Hpull_comp (f : AG.Hom Y X) (g : AG.Hom Z Y) (x : L.H n) :
    L.Hpull (f.comp g) n x = (L.pull f).Hpull g n (L.Hpull f n x) := by
  exact L.vb.Hpull_comp f g x

theorem Hpull_Hzero_symm (f : AG.Hom Y X) (s : L.Γ) :
    L.Hpull f 0 (L.Hzero.symm s) = (L.pull f).Hzero.symm (L.Γpull f s) :=
  shPull_Γ f s

theorem Hzero_Hpull (f : AG.Hom Y X) (x : L.H 0) :
    (L.pull f).Hzero (L.Hpull f 0 x) = L.Γpull f (L.Hzero x) := by
  rw [← LinearEquiv.eq_symm_apply, ← Hpull_Hzero_symm, LinearEquiv.symm_apply_apply]

theorem Iso.Hpull_H (e : L.Iso M) (f : AG.Hom Y X) (x : L.H n) :
    M.Hpull f n (e.H n x) = (e.pull f).H n (L.Hpull f n x) :=
  e.vb.Hpull_H f x

theorem Hpull_bijective (L : Line X) (hf : f.IsIso) (n : ℕ) : Bijective (L.Hpull f n) :=
  (L.isPull_shPull f).H_iso hf n

theorem acyclic_pull_iff_iso (L : Line X) (hf : f.IsIso) : (L.pull f).Acyclic ↔ L.Acyclic :=
  forall_congr' fun n ↦ ⟨fun _ ↦ (L.Hpull_bijective hf (n+1)).1.subsingleton,
    fun _ ↦ (L.Hpull_bijective hf (n+1)).2.subsingleton⟩

section
variable [Over A X] [Over A Y]

@[implicit_reducible] def HpullOver (L : Line X) (hf : f.IsOver A) (n : ℕ) :
    L.H n →ₗ[A] (L.pull f).H n :=
  (L.shPull f).HOver hf n

@[simp] theorem HpullOver_apply (hf : f.IsOver A) (x : L.H n) :
    L.HpullOver hf n x = L.Hpull f n x := rfl

end

section
variable [Over A X] [Over B Y]

@[implicit_reducible] def HpullBase (L : Line X) (hf : f.OverMap σ) (n : ℕ) :
    L.H n →ₛₗ[σ] (L.pull f).H n :=
  (L.shPull f).HBase hf n

@[simp] theorem HpullBase_apply (hf : f.OverMap σ) (x : L.H n) :
    L.HpullBase hf n x = L.Hpull f n x := rfl

theorem bc_H_zero_iff (L : Line X) (hf : f.OverMap σ) :
    BC (L.HpullBase hf 0) ↔ BC (L.ΓpullBase hf) :=
  BC.transfer_iff (L.Hzero.restrictScalars A) ((L.pull f).Hzero.restrictScalars B).toLinearMap
    L.Hzero.bijective (L.pull f).Hzero.bijective (fun x ↦ (Hzero_Hpull f x).symm)

theorem bc_H_affine [Affine X] (L : Line X) (c : f.CartOver σ) (n : ℕ) :
    BC (L.HpullBase c.overMap n) :=
  (L.isPull_shPull f).bc_H_affine c L.vb.sh_qc n

theorem bc_Γ_affine [Affine X] (L : Line X) (c : f.CartOver σ) :
    BC (L.ΓpullBase c.overMap) :=
  (L.bc_H_zero_iff _).mp (L.bc_H_affine c 0)

variable [QCS X] [Algebra A B] [Module.Flat A B]

theorem bc_H_flat (L : Line X) (c : f.CartOver (algebraMap A B)) (n : ℕ) :
    BC (L.HpullBase c.overMap n) :=
  (L.isPull_shPull f).bc_H_flat c L.vb.sh_qc n

theorem bc_Γ_flat (L : Line X) (c : f.CartOver (algebraMap A B)) :
    BC (L.ΓpullBase c.overMap) :=
  (L.bc_H_zero_iff _).mp (L.bc_H_flat c 0)

theorem Acyclic.pull_flat (h : L.Acyclic) (c : f.CartOver (algebraMap A B)) :
    (L.pull f).Acyclic :=
  fun n ↦ (L.bc_H_flat c _).subsingleton (h n)

end

section
variable [QCS X] [Over K X] [Over B Y] {τ : K →+* B}

theorem bc_H_field (L : Line X) (c : f.CartOver τ) (n : ℕ) :
    BC (L.HpullBase c.overMap n) :=
  letI := τ.toAlgebra
  L.bc_H_flat (A := K) (B := B) c n

theorem bc_Γ_field (L : Line X) (c : f.CartOver τ) :
    BC (L.ΓpullBase c.overMap) :=
  (L.bc_H_zero_iff _).mp (L.bc_H_field c 0)

theorem Acyclic.pull_field (h : L.Acyclic) (c : f.CartOver τ) : (L.pull f).Acyclic :=
  fun n ↦ (L.bc_H_field c _).subsingleton (h n)

end

theorem van_cover [QCS X] (L : Line X) {d} (c : QCS.CoverNum X d) (hn : d ≤ n) :
    Subsingleton (L.H n) :=
  L.vb.sh_qc.van_cover c hn

theorem acyclic_affine [Affine X] (L : Line X) : L.Acyclic :=
  L.vb.sh_qc.acyclic

/-! ### Euler characteristic -/

section
variable [Over K X]

variable (K) in abbrev FiniteCoh (L : Line X) : Prop := L.sh.FiniteCoh K
variable (K) in abbrev euler (L : Line X) : ℤ := L.sh.euler K

theorem Acyclic.finiteCoh (h : L.Acyclic) (hf : Module.Finite K L.Γ) : L.FiniteCoh K :=
  Sh.Acyclic.finiteCoh h (.equiv (L.Hzero.symm.restrictScalars K))

theorem FiniteCoh.finite_Γ (h : L.FiniteCoh K) : Module.Finite K L.Γ :=
  have := h.finite 0
  .equiv (L.Hzero.restrictScalars K)

theorem FiniteCoh.iso (h : L.FiniteCoh K) (e : L.Iso M) : M.FiniteCoh K :=
  h.of_equiv (fun n ↦ (e.H n).restrictScalars K)

variable (K)

theorem euler_pure (q : ℕ) (h : ∀ n, n ≠ q → Subsingleton (L.H n)) :
    L.euler K = (-1)^q * (Module.finrank K (L.H q) : ℤ) :=
  Sh.euler_pure K q h

theorem Acyclic.euler (h : L.Acyclic) : L.euler K = (Module.finrank K L.Γ : ℤ) := by
  rw [← (L.Hzero.restrictScalars K).finrank_eq]
  exact Sh.Acyclic.euler K h

theorem Iso.euler (e : L.Iso M) : L.euler K = M.euler K :=
  Sh.euler_congr (fun n ↦ (e.H n).restrictScalars K)

end

end Line
end OAI.NumberTheory.BSD.AG
