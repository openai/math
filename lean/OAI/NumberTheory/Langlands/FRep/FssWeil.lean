module

public import OAI.NumberTheory.Langlands.CommonPower
public import OAI.NumberTheory.Langlands.FRep.TwistMore
public import OAI.NumberTheory.Langlands.FRep.FRepSubquot
import OAI.NumberTheory.Langlands.Jordan.Spectrum

/-!
# Semisimplifying open-kernel Weil representations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open WeilDegree

variable {k : Type} {W : Type*} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable {X Y : FRep k W}

open Module End Function

/-- Canonical Frobenius semisimplification of the underlying Weil representation. -/
@[instance_reducible]
def fss (X : FRep k W) (h : X.OpenKer) : FRep k W :=
  of (show Representation k W X from
    { toFun := fun g => Jordan.ss (X.ρ g)
      map_one' := by simp
      map_mul' := h.ss_mul })

theorem ρ_fss (h : X.OpenKer) (g : W) : (X.fss h).ρ g = Jordan.ss (X.ρ g) := rfl

theorem OpenKer.fss (h : X.OpenKer) : (X.fss h).OpenKer := by
  rw [openKer_iff_eventually]
  filter_upwards [h.eventually] with g hg
  rw [ρ_fss, hg, Jordan.ss_one]

theorem semisimple_fss (h : X.OpenKer) : (X.fss h).Semisimple :=
  h.fss.semisimple_iff.mpr (Jordan.semisimple_ss _)


theorem Semisimple.fss_eq (hs : X.Semisimple) (h : X.OpenKer) : X.fss h = X := by
  apply ext_action X
  intro g
  exact LinearMap.congr_fun (Jordan.ss_eq_self.mpr (hs.ρ_weil h g))

@[simp] theorem dim_fss (h : X.OpenKer) : (X.fss h).dim = X.dim := rfl

@[simp] theorem charpoly_fss (h : X.OpenKer) : (X.fss h).charpoly = X.charpoly :=
  funext fun g => Jordan.charpoly_ss (X.ρ g)

@[simp] theorem roots_fss (h : X.OpenKer) : (X.fss h).roots = X.roots := by
  funext; rw [roots, roots, charpoly_fss]

@[simp] theorem char_fss (h : X.OpenKer) : (X.fss h).char = X.char := by
  funext g
  have ht := (LinearMap.isNilpotent_trace_of_isNilpotent (Jordan.nilpotent_sub (X.ρ g))).eq_zero
  rw [map_sub, sub_eq_zero] at ht
  exact ht.symm

section

variable (hx : X.OpenKer) (hy : Y.OpenKer)

def Hom.fss (f : X.Hom Y) : (X.fss hx).Hom (Y.fss hy) :=
  mk' _ _ f.toLinearMap fun g => Jordan.semiconj_ss f.toLinearMap (f.comm g)

@[simp] theorem Hom.fss_apply (f : X.Hom Y) (x : X) : f.fss hx hy x = f x := rfl

def Equiv.fss (e : X.Equiv Y) : (X.fss hx).Equiv (Y.fss hy) :=
  Representation.Equiv.mk e.toLinearEquiv (fun g =>
    LinearMap.ext (Hom.comm (Hom.fss hx hy e.toIntertwiningMap) g))

theorem Iso.fss (e : X.Iso Y) : (X.fss hx).Iso (Y.fss hy) :=
  let ⟨e⟩ := e
  ⟨e.fss hx hy⟩

variable {Z : FRep k W} (hz : Z.OpenKer)

theorem ShortExact.fss {i : X.Hom Y} {p : Y.Hom Z} (h : ShortExact i p) :
    ShortExact (i.fss hx hy) (p.fss hy hz) :=
  ⟨h.injective, h.surjective, h.exact⟩

theorem SES.fss (h : X.SES Y Z) : (X.fss hx).SES (Y.fss hy) (Z.fss hz) :=
  let ⟨_, _, h⟩ := h
  ⟨_, _, h.fss hx hy hz⟩

theorem fss_prod : (X.prod Y).fss (hx.prod hy) = (X.fss hx).prod (Y.fss hy) := by
  apply ext_action (X × Y)
  intro g
  exact LinearMap.congr_fun (Jordan.ss_prodMap (X.ρ g) (Y.ρ g))

theorem fss_tensor : (X.tensor Y).fss (hx.tensor hy) = (X.fss hx).tensor (Y.fss hy) := by
  apply ext_action (X.tensor Y)
  intro g
  exact LinearMap.congr_fun (Jordan.ss_tensor (X.ρ g) (Y.ρ g))

theorem fss_dual : X.dual.fss hx.dual = (X.fss hx).dual := by
  apply ext_action (Dual k X)
  intro g
  exact LinearMap.congr_fun (Jordan.ss_dual (X.ρ g⁻¹))

theorem fss_twist (χ : W →* k) (hχ : IsOpen (χ.ker : Set W)) :
    (X.twist χ).fss (hx.twist χ hχ) = (X.fss hx).twist χ := by
  apply ext_action X
  intro g
  exact LinearMap.congr_fun (Jordan.ss_smul (χ g) (X.ρ g))

theorem fss_pi {ι : Type} [Finite ι] {A : ι → FRep k W} (h : ∀ i, (A i).OpenKer) :
    (pi A).fss (OpenKer.pi h) = pi (fun i => (A i).fss (h i)) := by
  apply ext_action (∀ i, A i)
  intro g
  exact LinearMap.congr_fun (Jordan.ss_piMap fun i => (A i).ρ g)

theorem fss_comp {G : Type*} [Group G] [TopologicalSpace G] [WeilDegree G]
    (f : G →* W) (hf : Continuous f) :
    (X.comp f).fss (hx.comp f hf) = (X.fss hx).comp f := rfl

end

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.FRep

open Module End Function

variable {k : Type} [Field k] [CharZero k] {G : Type*} [Group G]
  {V U : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]

/-- Second action given by semisimple parts of the first. -/
def PointwiseSs (σ τ : Representation k G V) : Prop :=
  ∀ g, τ g = Jordan.ss (σ g)

namespace PointwiseSs

variable {σ τ : Representation k G V} {σ' τ' : Representation k G U}

theorem of_injective (h : PointwiseSs σ τ) (i : U →ₗ[k] V) (hi : Injective i)
    (hσ : ∀ g, Semiconj i (σ' g) (σ g)) (hτ : ∀ g, Semiconj i (τ' g) (τ g)) :
    PointwiseSs σ' τ' :=
  fun g => LinearMap.ext fun v => hi (by rw [hτ, Jordan.semiconj_ss i (hσ g), h g])

theorem of_surjective (h : PointwiseSs σ τ) (p : V →ₗ[k] U) (hp : Surjective p)
    (hσ : ∀ g, Semiconj p (σ g) (σ' g)) (hτ : ∀ g, Semiconj p (τ g) (τ' g)) :
    PointwiseSs σ' τ' := by
  intro g
  ext x
  obtain ⟨v, rfl⟩ := hp x
  rw [← hτ, ← Jordan.semiconj_ss p (hσ g), h g]

variable (h : PointwiseSs σ τ) (S T : (of σ).Subrep)

@[instance_reducible]
def lift : (of τ).Subrep where
  toSubmodule := S.toSubmodule
  apply_mem_toSubmodule g v hv := by
    have hs : Semiconj S.toSubmodule.subtype (((of σ).sub S).ρ g) (σ g) := fun _ => rfl
    have he := Jordan.semiconj_ss _ hs ⟨v, hv⟩
    simp only [Submodule.coe_subtype] at he
    change τ g v ∈ S.toSubmodule
    rw [h g, ← he]
    exact Subtype.property _

theorem sub : PointwiseSs ((of σ).sub S).ρ ((of τ).sub (h.lift S)).ρ :=
  h.of_injective S.toSubmodule.subtype S.toSubmodule.subtype_injective
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem quot : PointwiseSs ((of σ).quot S).ρ ((of τ).quot (h.lift S)).ρ :=
  h.of_surjective S.toSubmodule.mkQ S.toSubmodule.mkQ_surjective
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem subquot : PointwiseSs ((of σ).subquot S T).ρ
    ((of τ).subquot (h.lift S) (h.lift T)).ρ :=
  (h.sub S).quot ((of σ).subInter S T)

include h in
theorem eq_fss [TopologicalSpace G] [WeilDegree G] (ho : (of σ).OpenKer) :
    of τ = (of σ).fss ho :=
  ext_action V (fun g => LinearMap.congr_fun (h g))

end PointwiseSs

variable [TopologicalSpace G] [WeilDegree G]
  {X : FRep k G} (hx : X.OpenKer) (S : X.Subrep)

theorem pointwiseSs_fss : PointwiseSs X.ρ (X.fss hx).ρ := fun _ => rfl

@[instance_reducible]
def OpenKer.lift : (X.fss hx).Subrep := (pointwiseSs_fss hx).lift S

theorem fss_sub : (X.sub S).fss (hx.sub S) = (X.fss hx).sub (hx.lift S) :=
  (((pointwiseSs_fss hx).sub S).eq_fss _).symm

theorem fss_quot : (X.quot S).fss (hx.quot S) = (X.fss hx).quot (hx.lift S) :=
  (((pointwiseSs_fss hx).quot S).eq_fss _).symm

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] [CharZero k] {G : Type*} [Group G] [TopologicalSpace G] [WeilDegree G]
  {X Y : FRep k G} (hx : X.OpenKer) (hy : Y.OpenKer)

theorem fss_linHom :
    (X.linHom Y).fss (hx.linHom hy) = (X.fss hx).linHom (Y.fss hy) := by
  have h : PointwiseSs (X.dual.tensor Y).ρ ((X.fss hx).dual.tensor (Y.fss hy)).ρ := by
    intro g
    change TensorProduct.map (Jordan.ss (X.ρ g⁻¹)).dualMap (Jordan.ss (Y.ρ g)) =
      Jordan.ss (k := k) (V := TensorProduct k (Module.Dual k X) Y)
        (TensorProduct.map (X.ρ g⁻¹).dualMap (Y.ρ g))
    rw [Jordan.ss_tensor, Jordan.ss_dual]
  let e := Representation.Equiv.dualTensorHom X.ρ Y.ρ
  let e' := Representation.Equiv.dualTensorHom (X.fss hx).ρ (Y.fss hy).ρ
  have h' : PointwiseSs (X.linHom Y).ρ ((X.fss hx).linHom (Y.fss hy)).ρ :=
    h.of_surjective e.toLinearMap e.surjective
      (fun g => e.toIntertwiningMap.isIntertwining _ _ g)
      (fun g => e'.toIntertwiningMap.isIntertwining _ _ g)
  exact (h'.eq_fss _).symm

end OAI.NumberTheory.Langlands.FRep
