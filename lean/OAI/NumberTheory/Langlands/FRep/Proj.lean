module

public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Projective representations

We use Higman's trace criterion as a convenient explicit notion. No semisimplicity assumption.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep
noncomputable section

open Function (Surjective Injective)

variable {k G : Type} [Field k] [Group G]

variable (X Y Z : FRep k G)

section Transfer

variable [Fintype G]

/-- Sum a linear map over the action. -/
def transfer : (X →ₗ[k] Y) →ₗ[k] X.Hom Y where
  toFun f := {
    toLinearMap := (X.ρ.linHom Y.ρ).norm f
    isIntertwining' := by
      intro g
      have h := (X.ρ.linHom Y.ρ).self_norm_apply g f
      ext x
      simpa [-Representation.self_norm_apply] using (DFunLike.congr_fun h (X.ρ g x)).symm
  }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem transfer_val (f : X →ₗ[k] Y) :
    (transfer X Y f).toLinearMap = ∑ g : G, Y.ρ g ∘ₗ f ∘ₗ X.ρ g⁻¹ := by
  change (X.ρ.linHom Y.ρ).norm f = _
  simp [Representation.norm]

theorem transfer_apply (f : X →ₗ[k] Y) (x : X) :
    transfer X Y f x = ∑ g : G, Y.ρ g (f (X.ρ g⁻¹ x)) := by
  simp [← Representation.IntertwiningMap.coe_toLinearMap, transfer_val]

variable {X Y Z}

theorem transfer_comp_right (f : Y.Hom Z) (l : X →ₗ[k] Y) :
    transfer X Z (f.toLinearMap ∘ₗ l) = f.comp (transfer X Y l) := by
  ext
  simp [transfer_apply, f.isIntertwining]

theorem transfer_comp_left (l : Y →ₗ[k] Z) (f : X.Hom Y) :
    transfer X Z (l ∘ₗ f.toLinearMap) = (transfer Y Z l).comp f := by
  ext
  simp [transfer_apply, f.isIntertwining]

end Transfer

/-- For finite groups: projectivity via a trace splitting. -/
def Proj : Prop :=
  ∀ [Fintype G], ∃ t, transfer X X t = .id X.ρ

variable {X Y Z}

theorem Proj.transfer_surjective [Fintype G] (h : X.Proj) (Y : FRep k G) :
    Surjective (transfer X Y) := by
  obtain ⟨t, ht⟩ := h
  intro f
  exact ⟨f.toLinearMap ∘ₗ t, by rw [transfer_comp_right, ht]; ext; rfl⟩

theorem Proj.transfer_surjective' [Fintype G] (h : X.Proj) (Y : FRep k G) :
    Surjective (transfer Y X) := by
  obtain ⟨t, ht⟩ := h
  intro f
  exact ⟨t ∘ₗ f.toLinearMap, by rw [transfer_comp_left, ht]; ext; rfl⟩

open LinearMap

section TransferPairing
variable [Fintype G]

private theorem transfer_trace (a : X →ₗ[k] Y) (b : Y →ₗ[k] X) :
    trace k X ((transfer Y X b).toLinearMap ∘ₗ a) =
      trace k X (b ∘ₗ (transfer X Y a).toLinearMap) := by
  have sum_comp (f : G → Y →ₗ[k] X) : (∑ g, f g) ∘ₗ a = ∑ g, f g ∘ₗ a := by ext; simp
  have comp_sum (f : G → X →ₗ[k] Y) : b ∘ₗ (∑ g, f g) = ∑ g, b ∘ₗ f g := by ext; simp
  rw [transfer_val, transfer_val, sum_comp, comp_sum, map_sum, map_sum]
  refine Fintype.sum_bijective (·⁻¹) inv_bijective _ _ fun g => ?_
  rw [inv_inv, comp_assoc, trace_comp_comm']
  simp only [comp_assoc]

private theorem homDim_le_of_transfer_surjective (h : Surjective (transfer X Y)) :
    X.homDim Y ≤ Y.homDim X := by
  obtain ⟨s, hs⟩ := (transfer X Y).exists_rightInverse_of_surjective (range_eq_top.mpr h)
  let p : X.Hom Y →ₗ[k] Module.Dual k (Y.Hom X) := {
    toFun f := {
      toFun g := trace k X (g.toLinearMap ∘ₗ s f)
      map_add' := by intros; simp [add_comp]
      map_smul' := by intros; simp [smul_comp]
    }
    map_add' := by intros; ext; simp [comp_add]
    map_smul' := by intros; ext; simp [comp_smul]
  }
  have inj : Injective p := by
    refine (injective_iff_map_eq_zero p).2 fun f hf => ?_
    ext x
    change f x = 0
    apply (Module.forall_dual_apply_eq_zero_iff k (f x)).mp
    intro φ
    have hz := DFunLike.congr_fun hf (transfer Y X (φ.smulRight x))
    change trace k X (_ ∘ₗ s f) = 0 at hz
    rw [transfer_trace, ← comp_apply, hs, id_apply] at hz
    change trace k X ((φ ∘ₗ f.toLinearMap).smulRight x) = 0 at hz
    rwa [trace_smulRight] at hz
  simpa [homDim] using p.finrank_le_finrank_of_injective inj

end TransferPairing

variable [Finite G]

theorem Proj.homDim_symm (h : X.Proj) (Y : FRep k G) : X.homDim Y = Y.homDim X := by
  cases nonempty_fintype G
  exact le_antisymm
    (homDim_le_of_transfer_surjective (h.transfer_surjective Y))
    (homDim_le_of_transfer_surjective (h.transfer_surjective' Y))

theorem Proj.exists_lift {P : FRep k G} (h : P.Proj) (q : X.Hom Y) (hq : Surjective q)
    (f : P.Hom Y) : ∃ g : P.Hom X, q.comp g = f := by
  cases nonempty_fintype G
  obtain ⟨l, rfl⟩ := h.transfer_surjective Y f
  obtain ⟨s, hs⟩ := q.toLinearMap.exists_rightInverse_of_surjective (range_eq_top.mpr hq)
  exact ⟨transfer _ _ (s ∘ₗ l), by rw [← transfer_comp_right, ← comp_assoc, hs, id_comp]⟩

omit [Finite G] in
private theorem exactLift {P : FRep k G} (i : X.Hom Y) (q : Y.Hom Z)
    (h : ShortExact i q) (f : P.Hom Y) (hf : q.comp f = 0) :
    ∃ g : P.Hom X, i.comp g = f := by
  choose g hg using fun x => (h.exact _).mp (show q (f x) = 0 from DFunLike.congr_fun hf x)
  refine ⟨⟨⟨⟨g, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intros; apply h.injective; simp [hg]
  · intros; apply h.injective; simp [hg]
  · intro; ext; apply h.injective; simp [hg, i.isIntertwining, f.isIntertwining]
  · ext; apply hg

theorem Proj.homDim_add {P : FRep k G} (hP : P.Proj) (h : X.SES Y Z) :
    P.homDim Y = P.homDim X + P.homDim Z := by
  obtain ⟨i, q, h⟩ := h
  let i' := Representation.IntertwiningMap.llcomp P.ρ _ _ i
  let q' := Representation.IntertwiningMap.llcomp P.ρ _ _ q
  have hi : Injective i' := by
    intro _ _ h'
    ext x
    exact h.injective (DFunLike.congr_fun h' x)
  have hq : Surjective q' := hP.exists_lift q h.surjective
  have he : q'.ker = i'.range := by
    ext f
    constructor
    · exact exactLift i q h f
    · rintro ⟨g, rfl⟩
      apply mem_ker.mpr
      ext
      exact h.exact.apply_apply_eq_zero _
  unfold homDim
  rw [← q'.finrank_range_add_finrank_ker, range_eq_top.mpr hq, finrank_top, he,
      i'.finrank_range_of_inj hi, add_comm]
