module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Representations with open kernel

These are the representations that are continuous with respect to a
discrete topology on the field. Important e.g. for Weil groups.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

open Filter Topology

variable {k : Type} [Field k] {G : Type*} [Group G] [TopologicalSpace G]
variable {X Y Z : FRep k G}

/-- Representation has open kernel. -/
def OpenKer (X : FRep k G) : Prop := IsOpen (X.ρ.ker : Set G)

theorem OpenKer.eventually (h : X.OpenKer) : ∀ᶠ g in 𝓝 (1 : G), X.ρ g = 1 :=
  h.mem_nhds (X.ρ.ker.one_mem)

variable [IsTopologicalGroup G]

theorem openKer_iff_eventually : X.OpenKer ↔ ∀ᶠ g in 𝓝 (1 : G), X.ρ g = 1 :=
  ⟨OpenKer.eventually, fun h => X.ρ.ker.isOpen_of_mem_nhds h⟩


theorem OpenKer.of_injective (h : Y.OpenKer) (f : X.Hom Y) (hf : Function.Injective f) :
    X.OpenKer := by
  rw [openKer_iff_eventually]
  filter_upwards [h.eventually] with g hg
  ext x
  apply hf
  rw [f.isIntertwining, hg]
  rfl

theorem OpenKer.of_surjective (h : X.OpenKer) (f : X.Hom Y) (hf : Function.Surjective f) :
    Y.OpenKer := by
  rw [openKer_iff_eventually]
  filter_upwards [h.eventually] with g hg
  ext y
  obtain ⟨x, rfl⟩ := hf y
  rw [← f.isIntertwining, hg]
  rfl

theorem Iso.openKer (he : X.Iso Y) : X.OpenKer ↔ Y.OpenKer := by
  obtain ⟨e⟩ := he
  exact ⟨fun h => h.of_surjective e.toIntertwiningMap e.surjective,
    fun h => h.of_injective e.toIntertwiningMap e.injective⟩

theorem OpenKer.sub (h : X.OpenKer) (S : X.Subrep) : (X.sub S).OpenKer := by
  rw [openKer_iff_eventually]
  filter_upwards [h.eventually] with g hg
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change X.ρ g x.1 = _
  rw [hg]
  rfl

theorem OpenKer.quot (h : X.OpenKer) (S : X.Subrep) : (X.quot S).OpenKer := by
  rw [openKer_iff_eventually]
  filter_upwards [h.eventually] with g hg
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := S.toSubmodule.mkQ_surjective y
  change S.toSubmodule.mkQ (X.ρ g x) = _
  rw [hg]
  rfl

theorem OpenKer.prod (h : X.OpenKer) (i : Y.OpenKer) : (X.prod Y).OpenKer := by
  rw [openKer_iff_eventually]
  filter_upwards [h.eventually, i.eventually] with g hg hj
  change (X.ρ g).prodMap (Y.ρ g) = 1
  rw [hg, hj]; rfl

theorem OpenKer.pi {ι : Type} [Finite ι] {V : ι → FRep k G} (h : ∀ i, (V i).OpenKer) :
    (FRep.pi V).OpenKer := by
  rw [openKer_iff_eventually]
  have : ∀ᶠ g in 𝓝 (1 : G), ∀ i, (V i).ρ g = 1 :=
    eventually_all.mpr fun i => (h i).eventually
  filter_upwards [this] with g hg
  apply LinearMap.ext
  intro x
  funext i
  change (V i).ρ g (x i) = _
  rw [hg]; rfl

theorem OpenKer.tensor (h : X.OpenKer) (i : Y.OpenKer) : (X.tensor Y).OpenKer := by
  rw [openKer_iff_eventually]
  filter_upwards [h.eventually, i.eventually] with g hg hj
  change TensorProduct.map (X.ρ g) (Y.ρ g) = 1
  rw [hg, hj]
  exact TensorProduct.map_id

theorem OpenKer.dual (h : X.OpenKer) : X.dual.OpenKer := by
  rw [openKer_iff_eventually]
  filter_upwards [h.eventually] with g hg
  change X.ρ.dual g = 1
  have hi : X.ρ (g⁻¹) = 1 := X.ρ.ker.inv_mem hg
  rw [Representation.dual_apply, hi]; rfl

theorem OpenKer.linHom (h : X.OpenKer) (i : Y.OpenKer) : (X.linHom Y).OpenKer := by
  rw [openKer_iff_eventually]
  filter_upwards [h.eventually, i.eventually] with g hg hj
  apply LinearMap.ext
  intro φ
  change X.ρ.linHom Y.ρ g φ = φ
  have hi : X.ρ g⁻¹ = 1 := X.ρ.ker.inv_mem hg
  rw [Representation.linHom_apply, hi, hj]; rfl

omit [IsTopologicalGroup G] in
theorem OpenKer.comp {H : Type*} [Group H] [TopologicalSpace H]
    (h : X.OpenKer) (f : H →* G) (hf : Continuous f) : (X.comp f).OpenKer :=
  h.preimage hf

theorem OpenKer.twist (h : X.OpenKer) (χ : G →* k)
    (hχ : IsOpen (χ.ker : Set G)) : (X.twist χ).OpenKer := by
  rw [openKer_iff_eventually]
  have : ∀ᶠ g in 𝓝 (1 : G), χ g = 1 := hχ.mem_nhds χ.ker.one_mem
  filter_upwards [h.eventually, this] with g hg hi
  change χ g • X.ρ g = 1
  rw [hi, hg, one_smul]

theorem openKer_zero : (0 : FRep k G).OpenKer :=
  openKer_iff_eventually.mpr <| Eventually.of_forall fun _ => rfl

theorem openKer_one : (1 : FRep k G).OpenKer :=
  openKer_iff_eventually.mpr <| Eventually.of_forall fun _ => rfl

theorem OpenKer.map {l : Type} [Field l] (h : X.OpenKer) (f : k →+* l) :
    (X.map f).OpenKer := by
  let := f.toAlgebra
  rw [openKer_iff_eventually]
  filter_upwards [h.eventually] with g hg
  change (Module.End.baseChangeHom k l X) (X.ρ g) = 1
  rw [hg, map_one]

theorem OpenKer.eventually_eq (h : X.OpenKer) (g : G) :
    ∀ᶠ x in 𝓝 g, X.ρ x = X.ρ g := by
  have hm : Tendsto (fun x => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
    simpa using (show Continuous (fun x => g⁻¹ * x) by fun_prop).tendsto g
  filter_upwards [hm.eventually h.eventually] with x hx
  calc
    X.ρ x = X.ρ (g * (g⁻¹ * x)) := by rw [mul_inv_cancel_left]
    _ = X.ρ g := by rw [map_mul, hx, mul_one]

theorem OpenKer.finite_image (h : X.OpenKer) {S : Set G} (hs : IsCompact S) :
    (X.ρ '' S).Finite := by
  obtain ⟨t, _, ht⟩ := hs.elim_nhds_subcover (fun g => {x | X.ρ x = X.ρ g})
    (fun g _ => h.eventually_eq g)
  refine (t.finite_toSet.image X.ρ).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨x, hx, he⟩ := Set.mem_iUnion₂.mp (ht hg)
  exact ⟨x, hx, Eq.symm he⟩

theorem OpenKer.isContinuous [TopologicalSpace k] (h : X.OpenKer) : X.IsContinuous := by
  intro x f
  rw [continuous_iff_continuousAt]
  intro g
  refine (continuousAt_const (y := f (X.ρ g x))).congr_of_eventuallyEq ?_
  filter_upwards [h.eventually_eq g] with g' hg'
  rw [hg']

end OAI.NumberTheory.Langlands.FRep
