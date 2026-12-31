module

public import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.FixedHom
import OAI.NumberTheory.Langlands.FRep.Desc
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import Mathlib.LinearAlgebra.Contraction

/-!
# External tensor product; simples for a product of groups
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H]
  (X : FRep k G) (Y : FRep k H)

/-- External tensor product. -/
@[instance_reducible] def box : FRep k (G × H) :=
  (X.comp (.fst ..)).tensor (Y.comp (.snd ..))

@[simp] theorem dim_box : (X.box Y).dim = X.dim * Y.dim := dim_tensor ..

@[simp] theorem char_box (g : G × H) : (X.box Y).char g = X.char g.1 * Y.char g.2 := by
  rw [box, char_tensor]
  rfl

theorem ρ_box (g : G × H) :
    (X.box Y).ρ g = TensorProduct.map (X.ρ g.1) (Y.ρ g.2) := rfl

variable {X Y}

theorem Iso.box {X' : FRep k G} {Y' : FRep k H} (hx : X.Iso X') (hy : Y.Iso Y') :
    (X.box Y).Iso (X'.box Y') :=
  (hx.comp _).tensor (hy.comp _)

open scoped TensorProduct

theorem span_range_box (hx : Submodule.span k (Set.range X.ρ) = ⊤)
    (hy : Submodule.span k (Set.range Y.ρ) = ⊤) :
    Submodule.span k (Set.range (X.box Y).ρ) = ⊤ := by
  let f := (homTensorHomEquiv k X Y X Y).toLinearMap
  apply top_unique
  have hm := Submodule.map₂_span_span k (TensorProduct.mk k _ _) (Set.range X.ρ) (Set.range Y.ρ)
  rw [hx, hy, TensorProduct.map₂_mk_top_top_eq_top] at hm
  have ht := congrArg (Submodule.map f) hm
  rw [Submodule.map_top, Submodule.map_span, LinearMap.range_eq_top.mpr
    (homTensorHomEquiv k X Y X Y).surjective] at ht
  refine le_trans ht.le (Submodule.span_mono ?_)
  rintro _ ⟨_, ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩, rfl⟩
  refine ⟨(g, h), ?_⟩
  rw [ρ_box]
  change TensorProduct.map (X.ρ g) (Y.ρ h) =
    homTensorHomEquiv k X Y X Y (X.ρ g ⊗ₜ Y.ρ h)
  rw [homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply]

theorem Simple.box [IsAlgClosed k] (hx : X.Simple) (hy : Y.Simple) :
    (X.box Y).Simple :=
  simple_of_span_range (dim_box X Y ▸ mul_pos hx.dim_pos hy.dim_pos)
    (span_range_box hx.span_range hy.span_range)

variable {Z : FRep k (G × H)}

private theorem exists_box_hom (hy : 0 < Y.homDim (Z.comp (.inr ..))) :
    ∃ X : FRep k G, X.Simple ∧ 0 < (X.box Y).homDim Z := by
  -- Multiplicity space: H-invariants of Y^∨ ⊗ Z.
  let V := (Y.comp (.snd ..)).dual.tensor Z
  let f := MonoidHom.fst G H
  have hf : Function.Surjective f := fun g => ⟨(g, 1), rfl⟩
  let M := (V.fixed f.ker).desc f hf (V.le_ker_fixed _)
  have hdim : 0 < M.dim := by
    have hk : (⊤ : Subgroup H).map (MonoidHom.inr G H) = f.ker := by
      ext ⟨g, h⟩
      rw [Subgroup.mem_map, MonoidHom.mem_ker]
      change _ ↔ g = 1
      exact ⟨by rintro ⟨x, -, e⟩; exact congrArg Prod.fst e.symm,
        by rintro rfl; exact ⟨h, True.intro, rfl⟩⟩
    change 0 < V.fixedDim f.ker
    rw [← hk, ← fixedDim_comp]
    rw [homDim_eq_fixedDim_tensor] at hy
    exact hy
  obtain ⟨S, hs⟩ := M.exists_simple_sub hdim
  refine ⟨_, hs, ?_⟩
  rw [box, homDim_tensor_left, ← (hs.comp_of_surjective hf).embeds_iff]
  refine ((M.embeds_sub S).comp f).trans ?_
  have hm : M.comp f = V.fixed f.ker := comp_desc ..
  rw [hm]
  exact V.embeds_fixed _

/-- Classification of simple objects of a product. -/
theorem Simple.exists_box [IsAlgClosed k] (hz : Z.Simple) :
    ∃ (X : FRep k G) (Y : FRep k H), X.Simple ∧ Y.Simple ∧ Z.Iso (X.box Y) := by
  obtain ⟨S, hs⟩ := (Z.comp (.inr ..)).exists_simple_sub hz.dim_pos
  obtain ⟨X, hx, hp⟩ := exists_box_hom (Z := Z) (hs.embeds_iff.mp (embeds_sub ..))
  exact ⟨_, _, hx, hs, (((hx.box hs).homDim_pos_iff hz).mp hp).symm⟩

private theorem embeds_comp_one (hx : 0 < X.dim) :
    (1 : FRep k H).Embeds (X.comp 1) := by
  rw [simple_one.embeds_iff, homDim_one_left, fixedDim_comp]
  simpa using hx

theorem embeds_box_left (hy : 0 < Y.dim) :
    X.Embeds ((X.box Y).comp (.inl ..)) := by
  simp only [box, comp_tensor, comp_comp]
  change X.Embeds (X.tensor (Y.comp 1))
  exact X.tensor_one.symm.embeds.trans ((Embeds.refl X).tensor (embeds_comp_one hy))

theorem embeds_box_right (hx : 0 < X.dim) :
    Y.Embeds ((X.box Y).comp (.inr ..)) := by
  simp only [box, comp_tensor, comp_comp]
  change Y.Embeds ((X.comp 1).tensor Y)
  exact Y.one_tensor.symm.embeds.trans ((embeds_comp_one hx).tensor (Embeds.refl Y))

theorem prod_box (X X' : FRep k G) (Y : FRep k H) :
    ((X.prod X').box Y).Iso ((X.box Y).prod (X'.box Y)) := by
  simp only [box, comp_prod]
  exact prod_tensor ..

theorem box_prod (X : FRep k G) (Y Y' : FRep k H) :
    (X.box (Y.prod Y')).Iso ((X.box Y).prod (X.box Y')) := by
  simp only [box, comp_prod]
  exact tensor_prod ..

theorem Semisimple.box [IsAlgClosed k] (hx : X.Semisimple) (hy : Y.Semisimple) :
    (X.box Y).Semisimple := by
  refine hx.induction (P := fun X => (X.box Y).Semisimple)
    (fun _ _ e => (e.box (.refl _)).semisimple.mp) (semisimple_of_dim_zero (by simp)) ?_
  intro A B ha _ ih
  rw [(A.prod_box B Y).semisimple]
  refine Semisimple.prod ?_ ih
  refine hy.induction (P := fun Y => (A.box Y).Semisimple)
    (fun _ _ e => ((Iso.refl _).box e).semisimple.mp) (semisimple_of_dim_zero (by simp)) ?_
  intro C D hc _ ih
  rw [(A.box_prod C D).semisimple]
  exact (ha.box hc).semisimple.prod ih

end OAI.NumberTheory.Langlands.FRep
