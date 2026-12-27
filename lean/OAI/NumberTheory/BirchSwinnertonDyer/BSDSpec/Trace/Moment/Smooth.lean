module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Mean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pieces

/-! # Vectors fixed by open subgroups -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter
open scoped BigOperators RepNotation Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (W : Rho G)


def silkSub : Subrepresentation W.ρ where
  toSubmodule := {
    carrier := {x | ∀ᶠ g in 𝓝 (1 : G), W.ρ g x = x}
    zero_mem' := Eventually.of_forall fun _ => map_zero _
    add_mem' := fun hx hy => (Eventually.and hx hy).mono fun g h => by rw [map_add,h.1,h.2]
    smul_mem' := fun c _ hx => Eventually.mono hx fun g h => by rw [map_smul,h] }
  apply_mem_toSubmodule y x hx := by
    have ht : Tendsto (fun g => y⁻¹*g*y) (𝓝 1) (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := y⁻¹)).mul (tendsto_id (α := G) (x := 𝓝 1))).mul
        (tendsto_const_nhds (x := y))
    exact (ht.eventually hx).mono fun g h => by
      rw [← Module.End.mul_apply, ← map_mul, show g*y = y*(y⁻¹*g*y) by group,
        map_mul, Module.End.mul_apply,h]

/-- Smooth vectors. -/
abbrev silk := W.sub (silkSub W)

lemma silk_artin : (silk W).Artin := by
  let b := Module.finBasis ℂ (silk W)
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have : ∀ᶠ g in 𝓝 (1 : G), ∀ j, W.ρ g (b j).1 = (b j).1 :=
    eventually_all.mpr fun j => (b j).2
  exact this.mono fun g h =>
    show (silk W).ρ g = 1 from b.ext fun j => Subtype.ext (h j)

lemma silk_kernel (g : G) (hg : g ∈ (silk W).ρ.ker) (x : silk W) :
    W.ρ g x.1 = x.1 :=
  congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) x)

def silk_map {A B : Rho G} (f : A.ρ →ᵣ B.ρ) : (silk A).ρ →ᵣ (silk B).ρ := by
  have hf (x : silk A) : f x.1 ∈ (silkSub B).toSubmodule :=
    Eventually.mono x.2 fun g h => by rw [← f.comm,h]
  exact .ofLinearMap
    ((f.toLinearMap.comp (silkSub A).toSubmodule.subtype).codRestrict _ hf)
    fun g x => Subtype.ext (f.comm g x.1)

lemma hom_silk (V : Rho G) (hv : V.Artin) :
    V.homDim (silk W) = V.homDim W := by
  let t : (V.ρ →ᵣ (silk W).ρ) →ₗ[ℂ] (V.ρ →ᵣ W.ρ) :=
    { toFun := (silkSub W).subtype.comp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine (LinearEquiv.ofBijective t ⟨?_, ?_⟩).finrank_eq
  · intro f g h
    exact DFunLike.ext _ _ fun x => Subtype.ext (DFunLike.congr_fun h x)
  · intro f
    have one : ∀ᶠ g in 𝓝 (1 : G), V.ρ g = 1 :=
      IsOpen.mem_nhds hv (V.ρ.ker.one_mem)
    have hf (x) : f x ∈ (silkSub W).toSubmodule :=
      one.mono fun g h => by rw [← f.comm,h]; rfl
    exact ⟨.ofLinearMap (f.toLinearMap.codRestrict _ hf)
      (fun g x => Subtype.ext (f.comm g x)), rfl⟩

variable {D : Type} [Group D] (π : G →* D)
    (hs : Function.Surjective π) (ho : IsOpen (π.ker : Set G))

include ho in
private lemma silk_ker_fix :
    ∃ i : (W.invKer π hs) →ₗ[ℂ] (silk W),
      Fixed ((silk W).ρ.comp π.ker.subtype) i ∧
      ∀ g y, (silk W).ρ g (i y) = i ((W.invKer π hs).ρ (π g) y) := by
  let i := W.kerIncl π hs
  have he (x : W.invKer π hs) : i x ∈ (silkSub W).toSubmodule := by
    have : ∀ᶠ g in 𝓝 (1 : G), g ∈ π.ker := ho.mem_nhds π.ker.one_mem
    exact this.mono fun g h => x.2 (⟨g,h⟩ : π.ker)
  refine ⟨i.toLinearMap.codRestrict _ he, ⟨?_,?_⟩, fun g y => Subtype.ext (i.comm g y).symm⟩
  · exact fun x y h => Subtype.ext (congrArg (fun x : silk W => x.1) h)
  · intro x
    constructor
    · rintro ⟨y,rfl⟩ g; exact Subtype.ext (y.2 g)
    · intro h
      exact ⟨⟨x.1, fun g => congrArg Subtype.val (h g)⟩, rfl⟩

lemma silk_char (eq : π.ker = (silk W).ρ.ker) (g : G) :
    (silk W).char g = (W.invKer π hs).char (π g) := by
  obtain ⟨i,hi,he⟩ := silk_ker_fix W π hs (by rw [eq]; exact silk_artin W)
  have h : ((W.invKer π hs).pull π).Iso (silk W) := by
    have sur : Function.Surjective i := by
      refine fun x => (hi.2 x).mpr fun g => Subtype.ext (silk_kernel W g.1 ?_ x)
      rw [← eq]
      exact g.2
    exact ⟨.ofLinearEquiv (LinearEquiv.ofBijective i ⟨hi.1,sur⟩)
      fun x y => (he x y).symm⟩
  exact congrFun h.char_eq.symm g

variable [CompactSpace G]

include ho in
lemma silk_mean [Fintype D] (b : D → ℂ) :
    mean (fun g => b (π g) * (silk W).char g) =
      𝔼 d, (W.invKer π hs).char d * b d := by
  obtain ⟨i,hi,he⟩ := silk_ker_fix W π hs ho
  exact mean_inner _ (lc_ker _ (silk_artin W)) π hs ho i hi _ he b

lemma artin_mean (hw : W.Artin) : mean W.char = W.invDim := by
  have h : Fixed W.ρ W.ρ.invariants.subtype :=
    ⟨Subtype.val_injective, fun x =>
      ⟨by rintro ⟨y,rfl⟩; exact y.2, fun h => ⟨⟨x,h⟩,rfl⟩⟩⟩
  exact h.rank (lc_ker _ hw)

lemma inner_product (M V : Rho G) (hm : M.Artin) (hv : V.Artin) :
    mean (fun g => V.char g⁻¹ * M.char g) = V.homDim M := by
  rw [V.homDim_eq_invDim, ← artin_mean _ (hv.dual.tprod hm)]
  simp only [← Rho.char_dual, ← Rho.char_tprod]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
