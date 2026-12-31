module

public import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Operations on simples and semisimples
-/

@[expose] public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

open Function

/-! ### Induction -/

@[elab_as_elim]
theorem dim_induction {P : FRep k G → Prop}
    (step : ∀ X : FRep k G, (∀ Y : FRep k G, Y.dim < X.dim → P Y) → P X) : P X :=
  (measure dim).wf.induction X step

theorem exists_simple_sub (h : 0 < X.dim) :
    ∃ S, (X.sub S).Simple := by
  have ht : (⊤ : X.Subrep) ≠ ⊥ := by
    rw [Ne, ← X.dim_sub_eq_zero, X.sub_top.dim]
    exact h.ne'
  obtain ⟨S, hS, hm⟩ := (measure fun S => (X.sub S).dim).wf.has_min {S | S ≠ ⊥} ⟨⊤, ht⟩
  refine ⟨S, (X.simple_sub_iff S).mpr ⟨hS, fun T hT => ?_⟩⟩
  by_contra h'
  exact hm T h' (X.strictMono_dim_sub hT)

/-- Dévissage by successively removing simple subrepresentations. -/
@[elab_as_elim]
theorem ses_induction {P : FRep k G → Prop}
    (zero : ∀ X : FRep k G, X.dim = 0 → P X)
    (step : ∀ X Y Z : FRep k G, X.SES Y Z → X.Simple → P Z → P Y) :
    P X := by
  induction X using dim_induction with
  | step Y ih =>
    rcases Y.dim.eq_zero_or_pos with h|h
    · exact zero Y h
    obtain ⟨S, hS⟩ := Y.exists_simple_sub h
    exact step _ _ _ (Y.ses_sub_quot S) hS
      (ih _ (Y.dim_quot_lt ((Y.simple_sub_iff S).mp hS).1))

theorem Semisimple.induction {P : FRep k G → Prop} {X : FRep k G} (h : X.Semisimple)
    (iso : ∀ X Y : FRep k G, X.Iso Y → P X → P Y)
    (zero : P 0)
    (step : ∀ X Y : FRep k G, X.Simple → Y.Semisimple → P Y → P (X.prod Y)) :
    P X := by
  induction X using ses_induction with
  | zero X hd => exact iso _ _ ((iso_zero_iff X).mpr hd).symm zero
  | step X Y Z e hx ih =>
    have hz := (e.semisimple h).2
    exact iso _ _ (e.split h).symm (step _ _ hx hz (ih hz))

variable {X Y Z}

theorem Simple.ses (h : Y.Simple) (e : X.SES Y Z) : X.dim = 0 ∨ Z.dim = 0 := by
  obtain ⟨S, hx, hz⟩ := e.exists_sub
  rw [hx.dim, ← hz.dim, dim_sub_eq_zero, dim_quot_eq_zero]
  exact h.eq_bot_or_top S

variable (Y) in
theorem simple_iff_ses : Y.Simple ↔
    0 < Y.dim ∧ ∀ X Z : FRep k G, X.SES Y Z → X.dim = 0 ∨ Z.dim = 0 :=
  ⟨fun h => ⟨h.dim_pos, fun _ _ => h.ses⟩, fun ⟨hd, h⟩ =>
    Y.simple_iff.mpr ⟨hd, fun S => by simpa using h _ _ (Y.ses_sub_quot S)⟩⟩

/-! ### Duals -/

theorem Simple.dual (h : X.Simple) : X.dual.Simple := by
  refine X.dual.simple_iff_ses.mpr ⟨by simpa using h.dim_pos, fun Y Z e => ?_⟩
  simpa using ((X.dual_dual.simple.mpr h).ses e.dual).symm

@[simp] theorem simple_dual : X.dual.Simple ↔ X.Simple :=
  ⟨fun h => X.dual_dual.simple.mp h.dual, Simple.dual⟩

theorem Semisimple.dual (h : X.Semisimple) : X.dual.Semisimple :=
  h.induction (P := fun X => X.dual.Semisimple)
    (fun _ _ e => e.dual.semisimple.mp)
    (dual_zero.semisimple.mpr semisimple_zero)
    (fun X Y hx _ ih => (X.dual_prod Y).semisimple.mpr (hx.dual.semisimple.prod ih))

@[simp] theorem semisimple_dual : X.dual.Semisimple ↔ X.Semisimple :=
  ⟨fun h => X.dual_dual.semisimple.mp h.dual, Semisimple.dual⟩

/-! ### Twisting -/

variable (χ : G →* k)

theorem Simple.twist (h : X.Simple) : (X.twist χ).Simple := by
  refine (simple_iff_ses _).mpr ⟨h.dim_pos, fun Y Z e => ?_⟩
  have e' := e.twist (invChar χ)
  rw [twist_invChar] at e'
  simpa using h.ses e'

@[simp] theorem simple_twist : (X.twist χ).Simple ↔ X.Simple :=
  ⟨fun h => by rw [← twist_invChar X χ]; exact h.twist _, fun h => h.twist χ⟩

theorem twist_prod (X Y : FRep k G) (χ : G →* k) :
    (X.prod Y).twist χ = (X.twist χ).prod (Y.twist χ) := rfl

theorem semisimple_of_dim_zero (h : X.dim = 0) : X.Semisimple :=
  ((X.iso_zero_iff).mpr h).semisimple.mpr semisimple_zero

theorem Semisimple.twist (h : X.Semisimple) : (X.twist χ).Semisimple :=
  h.induction (P := fun X => (X.twist χ).Semisimple)
    (fun _ _ e => (e.twist χ).semisimple.mp)
    (semisimple_of_dim_zero (by simp))
    (fun _ _ hx _ ih => by rw [twist_prod]; exact (hx.twist χ).semisimple.prod ih)

@[simp] theorem semisimple_twist : (X.twist χ).Semisimple ↔ X.Semisimple :=
  ⟨fun h => by rw [← twist_invChar X χ]; exact h.twist _, fun h => h.twist χ⟩

/-! ### Restriction and inflation -/

variable (X Y) (f : H →* G)

/-- A subrepresentation is still one on restriction. -/
def compSub (S : X.Subrep) : (X.comp f).Subrep :=
  ⟨S.toSubmodule, fun a => S.apply_mem_toSubmodule (f a)⟩

theorem comp_sub (S : X.Subrep) : (X.sub S).comp f = (X.comp f).sub (X.compSub f S) := rfl
theorem comp_quot (S : X.Subrep) : (X.quot S).comp f = (X.comp f).quot (X.compSub f S) := rfl

@[simp] theorem toSubmodule_compSub (S : X.Subrep) :
    (X.compSub f S).toSubmodule = S.toSubmodule := rfl

theorem compSub_injective : Injective (X.compSub f) :=
  fun _ _ h => Subrepresentation.ext (congrArg (fun S : (X.comp f).Subrep => S.toSubmodule) h)

variable {f}

theorem compSub_surjective (hf : Surjective f) : Surjective (X.compSub f) := by
  intro T
  exact ⟨⟨T.toSubmodule, fun g x hx => by
    obtain ⟨a, rfl⟩ := hf g
    exact T.apply_mem_toSubmodule a hx⟩, rfl⟩

def compSubEquiv (h : Surjective (X.compSub f)) : X.Subrep ≃o (X.comp f).Subrep where
  toEquiv := _root_.Equiv.ofBijective _ ⟨X.compSub_injective _, h⟩
  map_rel_iff' := Iff.rfl

theorem simple_comp_iff_of_sub (h : Surjective (X.compSub f)) :
    (X.comp f).Simple ↔ X.Simple :=
  (X.compSubEquiv h).isSimpleOrder_iff.symm

theorem semisimple_comp_iff_of_sub (h : Surjective (X.compSub f)) :
    (X.comp f).Semisimple ↔ X.Semisimple :=
  (X.compSubEquiv h).complementedLattice_iff.symm

theorem simple_comp_iff (hf : Surjective f) : (X.comp f).Simple ↔ X.Simple :=
  X.simple_comp_iff_of_sub (X.compSub_surjective hf)

theorem semisimple_comp_iff (hf : Surjective f) : (X.comp f).Semisimple ↔ X.Semisimple :=
  X.semisimple_comp_iff_of_sub (X.compSub_surjective hf)

variable {X} in
theorem simple_of_comp (h : (X.comp f).Simple) : X.Simple :=
  X.simple_iff_ses.mpr ⟨h.dim_pos, fun _ _ e => by simpa using h.ses (e.comp f)⟩

variable {X} in
theorem Simple.comp_of_surjective (h : X.Simple) (hf : Surjective f) : (X.comp f).Simple :=
  (X.simple_comp_iff hf).mpr h

variable {X} in
theorem Semisimple.comp_of_surjective (h : X.Semisimple) (hf : Surjective f) :
    (X.comp f).Semisimple :=
  (X.semisimple_comp_iff hf).mpr h

variable (f)

def compHom : X.Hom Y →ₗ[k] (X.comp f).Hom (Y.comp f) where
  toFun := Hom.restrict f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem compHom_apply (u : X.Hom Y) : X.compHom Y f u = u.restrict f := rfl

theorem compHom_injective : Injective (X.compHom Y f) :=
  fun _ _ h => by
    have := DFunLike.congr_fun h
    exact DFunLike.ext _ _ this

theorem homDim_le_comp : X.homDim Y ≤ (X.comp f).homDim (Y.comp f) :=
  LinearMap.finrank_le_finrank_of_injective (X.compHom_injective Y f)

variable {f}

theorem compHom_surjective (hf : Surjective f) : Surjective (X.compHom Y f) :=
  fun u => ⟨Hom.mk' _ _ u.toLinearMap (fun g x => by
    obtain ⟨a, rfl⟩ := hf g
    exact u.comm a x), rfl⟩

theorem homDim_comp_of_full (h : Surjective (X.compHom Y f)) :
    (X.comp f).homDim (Y.comp f) = X.homDim Y :=
  (LinearEquiv.ofBijective _ ⟨X.compHom_injective Y f, h⟩).finrank_eq.symm

theorem embeds_comp_iff_of_full (h : Surjective (X.compHom Y f)) :
    (X.comp f).Embeds (Y.comp f) ↔ X.Embeds Y := by
  refine ⟨?_, fun h => h.comp f⟩
  rintro ⟨u, hu⟩
  obtain ⟨v, rfl⟩ := h u
  exact ⟨v, hu⟩

theorem iso_comp_iff_of_full (h : Surjective (X.compHom Y f)) :
    (X.comp f).Iso (Y.comp f) ↔ X.Iso Y :=
  ⟨fun e => ((X.embeds_comp_iff_of_full Y h).mp e.embeds).iso_of_dim e.dim, fun e => e.comp f⟩

theorem homDim_comp (hf : Surjective f) :
    (X.comp f).homDim (Y.comp f) = X.homDim Y :=
  X.homDim_comp_of_full Y (X.compHom_surjective Y hf)

theorem embeds_comp_iff (hf : Surjective f) : (X.comp f).Embeds (Y.comp f) ↔ X.Embeds Y :=
  X.embeds_comp_iff_of_full Y (X.compHom_surjective Y hf)

theorem iso_comp_iff (hf : Surjective f) : (X.comp f).Iso (Y.comp f) ↔ X.Iso Y :=
  X.iso_comp_iff_of_full Y (X.compHom_surjective Y hf)

theorem isSubquotient_comp_iff (hf : Surjective f) :
    (X.comp f).IsSubquotient (Y.comp f) ↔ X.IsSubquotient Y := by
  refine ⟨?_, fun h => h.comp f⟩
  rintro ⟨S, u, hu⟩
  obtain ⟨T, rfl⟩ := Y.compSub_surjective hf S
  obtain ⟨v, rfl⟩ := (Y.sub T).compHom_surjective X hf u
  exact ⟨T, v, hu⟩

variable (k G) in
theorem semisimple_trivial (V : Type) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] : (trivial k G V).Semisimple := by
  let f : G →* Unit := 1
  change ((trivial k Unit V).comp f).Semisimple
  exact ((trivial k Unit V).semisimple_of_card_ne_zero (by simp)).comp_of_surjective
    (fun _ => ⟨1, rfl⟩)

end OAI.NumberTheory.Langlands.FRep
