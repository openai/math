module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Bpf
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exactness for a pencil via dimensions

When the spaces of sections have the expected dimension relation,
the Koszul sequence on sections is short exact for a base-point-free pair.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG
open Line Space Function Module

variable {F : Type} [Field F] {X : Space F} {L M N : Line X} {s t : X.Fn}

/-- Pencil decomposition, by dimension count. -/
public theorem Bpf.split_dim (h : Bpf s t) (hs : s ∈ L.sects) (ht : t ∈ M.sects)
    [Module.Finite F N.sects] [Module.Finite F (N-L).sects] [Module.Finite F (N-M).sects]
    [Module.Finite F (N-L-M).sects]
    (hd : finrank F N.sects + finrank F (N-L-M).sects =
      finrank F (N-L).sects + finrank F (N-M).sects)
    {x} (hx : x ∈ N.sects) :
    ∃ a ∈ (N-L).sects, ∃ b ∈ (N-M).sects, x = s*a + t*b := by
  let p : (N-L).sects × (N-M).sects →ₗ[F] N.sects :=
    { toFun := fun v => ⟨s*v.1.val - t*v.2.val, by
        apply Submodule.sub_mem
        · simpa using mul_mem hs v.1.property
        · simpa using mul_mem ht v.2.property⟩
      map_add' := by intros; apply Subtype.ext; simp [mul_add]; abel
      map_smul' := by intros; apply Subtype.ext; simp [smul_sub] }
  let g : (N-L-M).sects →ₗ[F] (N-L).sects × (N-M).sects :=
    { toFun := fun c => (⟨t*c.val, by simpa using mul_mem ht c.property⟩,
          ⟨s*c.val, by
            simpa only [show L+(N-L-M)=N-M by abel] using mul_mem hs c.property⟩)
      map_add' := by intros; exact Prod.ext (Subtype.ext (mul_add ..)) (Subtype.ext (mul_add ..))
      map_smul' := by
        intros
        exact Prod.ext (Subtype.ext (mul_smul_comm ..)) (Subtype.ext (mul_smul_comm ..)) }
  have hker : LinearMap.ker p ≤ LinearMap.range g := by
    rintro ⟨a,b⟩ e
    have e' : s*a.val = t*b.val := sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp e))
    have ha : a.val ∈ (M+(N-L-M)).sects := by simp
    have hb : b.val ∈ (L+(N-L-M)).sects := by
      rw [show L+(N-L-M)=N-M by abel]
      exact b.property
    obtain ⟨c,hc,ea,eb⟩ := h.symm.kernel ht hs ha hb e'
    exact ⟨⟨c,hc⟩, Prod.ext (Subtype.ext ea.symm) (Subtype.ext eb.symm)⟩
  have hsurj : Surjective p := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    have hk := (Submodule.finrank_mono hker).trans (LinearMap.finrank_range_le g)
    have hp := p.finrank_range_add_finrank_ker
    rw [finrank_prod] at hp
    omega
  obtain ⟨⟨a,b⟩,e⟩ := hsurj ⟨x,hx⟩
  refine ⟨a.val,a.property,-b.val,neg_mem b.property,?_⟩
  rw [mul_neg, ← sub_eq_add_neg]
  exact congrArg Subtype.val e.symm

end OAI.NumberTheory.BSD.RADCOM.AG
