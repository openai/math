module

public import OAI.NumberTheory.Langlands.FRep.Isotypic
public import OAI.NumberTheory.Langlands.FRep.Invariants

/-!
# Multiplicity representations

For normal `N ≤ G`, the representation `Hom_N(X,Y)` of `G ⧸ N`.
Also twist criterion for abelian quotients.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Function
open scoped TensorProduct

variable {k : Type} [Field k] {G : Type*} [Group G]
  (X Y : FRep k G) (N : Subgroup G) [N.Normal]
  (A : FRep k (G ⧸ N))

local notation "q" => QuotientGroup.mk' N

/-! ### Invariants -/

/-- `N`-invariants, with quotient action. -/
@[instance_reducible] def normalFixed : FRep k (G ⧸ N) :=
  of (X.ρ.quotientToInvariants N)

def normalFixedLift : ((X.normalFixed N).comp q).Hom X :=
  X.ρ.quotientToInvariants_lift N

@[simp] theorem dim_normalFixed :
    (X.normalFixed N).dim = (1 : FRep k N).homDim (X.comp N.subtype) :=
  (homDim_one (X.comp N.subtype)).symm

theorem normalFixed_embeds : ((X.normalFixed N).comp q).Embeds X :=
  ⟨X.normalFixedLift N, Subtype.val_injective⟩

theorem ρ_comp_mk_mem (g : G) (hg : g ∈ N) : (A.comp q).ρ g = 1 := by
  change A.ρ (g : G ⧸ N) = 1
  rw [(QuotientGroup.eq_one_iff _).mpr hg, map_one]

theorem res_comp_mk :
    ((A.comp q).comp N.subtype).Iso (trivial k N A) :=
  ⟨Equiv.mkOf _ _ (LinearEquiv.refl k A) fun n a => by
    change (A.comp q).ρ n a = a
    rw [ρ_comp_mk_mem N A n n.prop]; rfl⟩

/-- Inflation-invariants adjunction. -/
def homNormalFixed : A.Hom (X.normalFixed N) ≃ₗ[k] (A.comp q).Hom X where
  toFun f := (X.normalFixedLift N).comp (f.restrict q)
  invFun f :=
    Hom.mk' _ _ (f.toLinearMap.codRestrict ((X.comp N.subtype).ρ.invariants) (fun a n => by
      change X.ρ n (f a) = _
      rw [← f.comm, ρ_comp_mk_mem N A n n.prop]; rfl)) (fun g a => by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N g
        exact Subtype.ext (f.comm g a))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Multiplicity space -/

/-- Intertwiners between the restrictions, with quotient action. -/
@[instance_reducible] def normalHom : FRep k (G ⧸ N) :=
  (X.linHom Y).normalFixed N

def normalHomEquiv :
    (X.normalHom Y N) ≃ₗ[k] (X.comp N.subtype).Hom (Y.comp N.subtype) :=
  Representation.invariantsEquivIntertwiningMap (X.comp N.subtype).ρ (Y.comp N.subtype).ρ

@[simp] theorem dim_normalHom :
    (X.normalHom Y N).dim = (X.comp N.subtype).homDim (Y.comp N.subtype) :=
  (X.normalHomEquiv Y N).finrank_eq

def normalEval : (((X.normalHom Y N).comp q).tensor X).Hom Y :=
  ((X.linHom Y).normalFixedLift N).uncurry

theorem normalEval_tmul (f : X.normalHom Y N) (x : X) :
    X.normalEval Y N (f ⊗ₜ[k] x) = X.normalHomEquiv Y N f x := rfl

theorem range_normalEval :
    ((X.normalEval Y N).restrict N.subtype).range =
      (Y.comp N.subtype).component (X.comp N.subtype) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | add _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
    | tmul f x => exact mem_component (X.normalHomEquiv Y N f) x
  · refine (component_le_iff ..).mpr fun f x => ?_
    obtain ⟨f, rfl⟩ := (X.normalHomEquiv Y N).surjective f
    exact ⟨f ⊗ₜ[k] x, rfl⟩

def homNormalHom :
    A.Hom (X.normalHom Y N) ≃ₗ[k] ((A.comp q).tensor X).Hom Y :=
  ((X.linHom Y).homNormalFixed N A).trans ((A.comp q).curryEquiv X Y).symm

theorem homDim_normalHom :
    A.homDim (X.normalHom Y N) = ((A.comp q).tensor X).homDim Y :=
  (X.homNormalHom Y N A).finrank_eq

theorem res_tensor :
    (((A.comp q).tensor X).comp N.subtype).Iso ((X.comp N.subtype).copies A.dim) := by
  rw [comp_tensor]
  exact ((res_comp_mk N A).tensor (.refl _)).trans (trivial_tensor ..)

variable [IsAlgClosed k] {X N}

theorem normalEval_injective (hx : (X.comp N.subtype).Simple) :
    Injective (X.normalEval Y N) := by
  let t := (X.normalEval Y N).restrict N.subtype
  have he := (Y.comp N.subtype).dim_component_mul hx
  rw [hx.homDim_self, mul_one] at he
  have hi := (Hom.rangeRestrict t).bijective_of_surjective_of_dim
    (Hom.rangeRestrict_surjective t) (by
      unfold t; rw [range_normalEval, he, dim_comp, dim_tensor, dim_comp, dim_normalHom,
        dim_comp, Nat.mul_comm])
  exact fun _ _ h => hi.1 (Subtype.ext h)

theorem tensor_normalHom_iso (hx : (X.comp N.subtype).Simple)
    (hy : (Y.comp N.subtype).Isotypic (X.comp N.subtype)) :
    (((X.normalHom Y N).comp q).tensor X).Iso Y := by
  have hr := (Y.comp N.subtype).component_eq_top hx |>.mpr hy
  rw [← range_normalEval, Representation.IntertwiningMap.range_eq_top] at hr
  exact ⟨(X.normalEval Y N).ofBijective ⟨normalEval_injective Y hx, hr⟩⟩

variable {Y A}

/-- If a simple restricts to include the type, it is the tensor product. -/
theorem Simple.tensor_normalHom (hy : Y.Simple) (hx : (X.comp N.subtype).Simple)
    (he : (X.comp N.subtype).Embeds (Y.comp N.subtype)) :
    (((X.normalHom Y N).comp q).tensor X).Iso Y := by
  have hp : 0 < (((X.normalHom Y N).comp q).tensor X).dim := by
    rw [dim_tensor, dim_comp, dim_normalHom]
    exact Nat.mul_pos (hx.embeds_iff.mp he) hx.dim_pos
  have hi := normalEval_injective Y hx
  have := (dim_pos_iff ..).mp hp
  obtain ⟨x, hx⟩ := exists_ne (0 : ((X.normalHom Y N).comp q).tensor X)
  exact ⟨(X.normalEval Y N).ofBijective ⟨hi, hy.surjective (fun h => hx (hi (by rw [h]; rfl)))⟩⟩

theorem Simple.tensor_comp_mk (ha : A.Simple) (hx : (X.comp N.subtype).Simple) :
    ((A.comp q).tensor X).Simple := by
  have hp : 0 < ((A.comp q).tensor X).dim := by
    rw [dim_tensor, dim_comp]
    exact Nat.mul_pos ha.dim_pos hx.dim_pos
  obtain ⟨Y, hy, h⟩ := exists_simple_quotient hp
  have hs : Y.IsSubquotient ((A.comp q).tensor X) := by
    obtain ⟨f, hf⟩ := (homDim_pos ..).mp h
    exact f.isSubquotient (hy.surjective hf)
  rw [← homDim_normalHom, ← ha.embeds_iff] at h
  have he : ((A.comp q).tensor X).Embeds Y :=
    ((h.comp q).tensor (.refl _)).trans ⟨_, normalEval_injective _ hx⟩
  exact (he.iso_of_dim (le_antisymm he.dim_le hs.dim_le)).simple.mpr hy

theorem simple_tensor_comp_mk_iff (hx : (X.comp N.subtype).Simple) :
    ((A.comp q).tensor X).Simple ↔ A.Simple := by
  refine ⟨fun h => ?_, fun ha => ha.tensor_comp_mk hx⟩
  have hp := h.dim_pos
  rw [dim_tensor, dim_comp, mul_pos_iff_of_pos_right (show 0 < X.dim from hx.dim_pos)] at hp
  obtain ⟨U, hU⟩ := A.exists_simple_sub hp
  have hs := hU.tensor_comp_mk hx
  have he := (hs.homDim_pos_iff h).mp (hs.embeds_iff.mp
    (((A.embeds_sub U).comp q).tensor (.refl _)))
  have hd := he.dim
  rw [dim_tensor, dim_tensor, dim_comp, dim_comp] at hd
  exact ((A.embeds_sub U).iso_of_dim (Nat.eq_of_mul_eq_mul_right (show 0 < X.dim from hx.dim_pos) hd)).simple.mp hU

theorem Simple.normalHom (hy : Y.Simple) (hx : (X.comp N.subtype).Simple)
    (he : (X.comp N.subtype).Embeds (Y.comp N.subtype)) :
    (X.normalHom Y N).Simple :=
  (simple_tensor_comp_mk_iff hx).mp ((hy.tensor_normalHom hx he).simple.mpr hy)

theorem Simple.normalHom_tensor (ha : A.Simple) (hx : (X.comp N.subtype).Simple) :
    (X.normalHom ((A.comp q).tensor X) N).Iso A := by
  have hs := ha.tensor_comp_mk hx
  have hp := hs.homDim_self_pos
  rw [← homDim_normalHom, ← ha.embeds_iff] at hp
  refine (hp.iso_of_dim ?_).symm
  rw [dim_normalHom, (Iso.refl _).homDim (res_tensor X N A), homDim_copies_right, hx.homDim_self,
    mul_one]

variable [IsMulCommutative (G ⧸ N)]

theorem Simple.exists_twist_of_res (hx : X.Simple) (hy : Y.Simple)
    (h : 0 < (X.comp N.subtype).homDim (Y.comp N.subtype)) :
    ∃ χ : (G ⧸ N) →* k, (X.twist (χ.comp q)).Iso Y := by
  rw [← dim_normalHom] at h
  obtain ⟨U, hU⟩ := (X.normalHom Y N).exists_simple_sub h
  have he := (iso_line hU.dim_of_comm).symm.embeds.trans ((X.normalHom Y N).embeds_sub U)
  generalize ((X.normalHom Y N).sub U).det = χ at he
  have hp := (simple_line χ).embeds_iff.mp he
  rw [homDim_normalHom] at hp
  change 0 < ((line (χ.comp q)).tensor X).homDim Y at hp
  rw [(line_tensor ..).homDim (.refl _)] at hp
  exact ⟨χ, ((hx.twist _).homDim_pos_iff hy).mp hp⟩

end OAI.NumberTheory.Langlands.FRep
