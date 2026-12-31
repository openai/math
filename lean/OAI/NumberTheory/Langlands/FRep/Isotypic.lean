module

public import OAI.NumberTheory.Langlands.FRep.FRepFactors

/-!
# Isotypic components

`X.component S` for `S` simple is the largest subrepresentation semisimple
with all factors isomorphic to `S`. Also `X.homEval S`.
-/

@[expose] public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y S T : FRep k G)

open Function
open scoped TensorProduct

/-! ### Isotypic -/

/-- Isotypic (including semisimplicity). -/
structure Isotypic : Prop where
  semisimple : X.Semisimple
  iso (i : Irr k G) : i ∈ X.factors → i.out.Iso S

section
variable {X Y S}

theorem Simple.isotypic (h : S.Simple) : S.Isotypic S := by
  refine ⟨h.semisimple, fun i hi => ?_⟩
  rw [h.factors, Multiset.mem_singleton] at hi
  subst i
  exact S.out_cl

theorem IsSubquotient.isotypic (h : X.IsSubquotient Y) (hy : Y.Isotypic S) : X.Isotypic S :=
  ⟨h.semisimple hy.semisimple, fun i hi => hy.iso i (Multiset.mem_of_le h.factors_le hi)⟩

theorem Iso.isotypic (h : X.Iso Y) : X.Isotypic S ↔ Y.Isotypic S :=
  ⟨h.symm.embeds.isSubquotient.isotypic, h.embeds.isSubquotient.isotypic⟩

namespace Isotypic

theorem copies (h : X.Isotypic S) (n : ℕ) : (X.copies n).Isotypic S := by
  refine ⟨h.semisimple.copies n, fun i hi => ?_⟩
  rw [factors_copies, Multiset.mem_nsmul] at hi
  exact h.iso i hi.2

theorem factors (h : X.Isotypic S) (hs : S.Simple) :
    X.factors = Multiset.replicate X.factors.card (S.irr hs) :=
  Multiset.eq_replicate_of_mem (fun i hi => Irr.ext <| i.cl_out.symm.trans (h.iso i hi).cl)

theorem iso_copies (h : X.Isotypic S) (hs : S.Simple) :
    X.Iso (S.copies X.factors.card) := by
  rw [← h.semisimple.factors_inj (hs.semisimple.copies _), factors_copies, hs.factors,
    Multiset.nsmul_singleton]
  exact h.factors hs

end Isotypic

theorem isotypic_iff_copies (hs : S.Simple) :
    X.Isotypic S ↔ ∃ n, X.Iso (S.copies n) :=
  ⟨fun h => ⟨_, h.iso_copies hs⟩, fun ⟨n, e⟩ => e.isotypic.mpr (hs.isotypic.copies n)⟩

theorem Isotypic.embeds (h : X.Isotypic S) (hx : 0 < X.dim) : S.Embeds X := by
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero (mt X.factors_eq_zero.mp hx.ne')
  exact (h.iso i hi).symm.embeds.trans (((X.mem_factors i).mp hi).embeds h.semisimple)

end

variable (k G) in
theorem trivial_copies (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    (trivial k G V).Iso (copies 1 (Module.finrank k V)) := by
  let e := LinearEquiv.ofFinrankEq _ _ (show
      (trivial k G V).dim = ((1 : FRep k G).copies (Module.finrank k V)).dim by
        simp; rfl)
  exact ⟨Equiv.mkOf _ _ e fun _ _ => rfl⟩

theorem trivial_tensor (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    ((trivial k G V).tensor X).Iso (X.copies (Module.finrank k V)) := by
  rw [← cl_eq_iff, cl_tensor, (trivial_copies ..).cl, cl_copies, cl_copies, cl_one, smul_mul_assoc,
    one_mul]

/-! ### Component -/

/-- The sum of the images of all maps from `S`. -/
def component : X.Subrep := ⨆ f : S.Hom X, f.range

variable {X S} in
theorem range_le_component (f : S.Hom X) : f.range ≤ X.component S :=
  le_iSup (fun f : S.Hom X => f.range) f

variable {X S} in
theorem mem_component (f : S.Hom X) (s : S) : f s ∈ X.component S :=
  range_le_component f ⟨_, rfl⟩

theorem component_le_iff (U : X.Subrep) :
    X.component S ≤ U ↔ ∀ (f : S.Hom X) (s : S), f s ∈ U :=
  ⟨fun h f s => h (mem_component f s),
    fun h => iSup_le fun f => by rintro _ ⟨s, rfl⟩; exact h f s⟩

theorem component_eq_bot : X.component S = ⊥ ↔ S.homDim X = 0 := by
  rw [← le_bot_iff, component_le_iff, homDim_eq_zero]
  exact ⟨fun h f => DFunLike.ext _ _ (fun s => h f s),
    fun h f s => by rw [h f]; exact rfl⟩

variable {S T} in
theorem component_congr (h : S.Iso T) : X.component S = X.component T := by
  suffices ∀ {S T : FRep k G}, S.Iso T → X.component S ≤ X.component T from
    (this h).antisymm (this h.symm)
  rintro S T ⟨e⟩
  rw [component_le_iff]
  intro f s
  obtain ⟨t, rfl⟩ := e.symm.surjective s
  exact mem_component (f.comp e.symm.toIntertwiningMap) t

variable {X Y}

theorem Hom.map_component (f : X.Hom Y) :
    X.component S ≤ (Y.component S).comap f :=
  (component_le_iff ..).mpr fun g s => mem_component (f.comp g) s

variable (X)

def homComponent : S.Hom (X.sub (X.component S)) ≃ₗ[k] S.Hom X where
  toFun := (X.subtype _).comp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := f.codRestrict _ (mem_component f)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem homDim_component : S.homDim (X.sub (X.component S)) = S.homDim X :=
  (X.homComponent S).finrank_eq

def homEval : ((trivial k G (S.Hom X)).tensor S).Hom X :=
  Hom.uncurry (Hom.mk' _ _ {
    toFun := fun f : S.Hom X => f.toLinearMap,
    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } (fun g (f : S.Hom X) => by
      apply LinearMap.ext
      intro s
      change f s = X.ρ g (f (S.ρ g⁻¹ s))
      rw [← f.comm, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl))

@[simp] theorem homEval_tmul (f : S.Hom X) (s : S) :
    X.homEval S (f ⊗ₜ[k] s) = f s := rfl

@[simp] theorem range_homEval : (X.homEval S).range = X.component S := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | add _ _ h h' => rw [map_add]; exact (X.component S).toSubmodule.add_mem h h'
    | tmul f s => exact mem_component f s
  · exact (component_le_iff ..).mpr fun f s => ⟨f ⊗ₜ[k] s, rfl⟩

theorem homEval_surjective : Surjective (X.homEval S) ↔ X.component S = ⊤ := by
  rw [← range_homEval, (X.homEval S).range_eq_top]

variable {S}

theorem isotypic_component (hs : S.Simple) :
    (X.sub (X.component S)).Isotypic S := by
  rw [← range_homEval]
  exact ((X.homEval S).rangeRestrict.isSubquotient
    (X.homEval S).rangeRestrict_surjective).isotypic
      ((trivial_tensor ..).isotypic.mpr (hs.isotypic.copies _))

variable {X} in
theorem Isotypic.dim_mul (h : X.Isotypic S) (hs : S.Simple) :
    X.dim * S.homDim S = S.dim * S.homDim X := by
  rw [(h.iso_copies hs).dim, dim_copies, (Iso.refl S).homDim (h.iso_copies hs),
    homDim_copies_right]
  ac_rfl

theorem dim_component_mul (hs : S.Simple) :
    (X.sub (X.component S)).dim * S.homDim S = S.dim * S.homDim X := by
  rw [(X.isotypic_component hs).dim_mul hs, homDim_component]

theorem component_eq_top (hs : S.Simple) :
    X.component S = ⊤ ↔ X.Isotypic S := by
  constructor
  · intro ht
    apply X.sub_top.isotypic.mp
    rw [← ht]
    exact X.isotypic_component hs
  · intro h
    rw [← dim_sub_eq]
    exact Nat.eq_of_mul_eq_mul_right hs.homDim_self_pos
      ((X.dim_component_mul hs).trans (h.dim_mul hs).symm)

variable {X} in
theorem Isotypic.range_le_component (h : X.Isotypic S) (hs : S.Simple) (f : X.Hom Y) :
    f.range ≤ Y.component S := by
  rintro _ ⟨x, rfl⟩
  have := f.map_component S
  rw [(X.component_eq_top hs).mpr h] at this
  exact this (show x ∈ (⊤ : X.Subrep) from True.intro)

theorem embeds_of_le {U V : X.Subrep} (h : U ≤ V) : (X.sub U).Embeds (X.sub V) :=
  ⟨_, X.inclusion_injective h⟩

theorem le_component_iff (hs : S.Simple) (U : X.Subrep) :
    U ≤ X.component S ↔ (X.sub U).Isotypic S := by
  constructor
  · intro h
    exact (X.embeds_of_le h).isSubquotient.isotypic (X.isotypic_component hs)
  · intro h x hx
    exact h.range_le_component hs (X.subtype U) ⟨⟨x, hx⟩, rfl⟩

theorem homEval_injective_of_homDim (hs : S.Simple) (hd : S.homDim S = 1) :
    Injective (X.homEval S) := by
  have he := X.dim_component_mul hs
  rw [hd, mul_one] at he
  have hi := ((X.homEval S).rangeRestrict.bijective_of_surjective_of_dim
    (X.homEval S).rangeRestrict_surjective (by
      rw [range_homEval, he, dim_tensor, Nat.mul_comm]; rfl)).injective
  exact fun _ _ h => hi (Subtype.ext h)

theorem homEval_injective [IsAlgClosed k] (hs : S.Simple) :
    Injective (X.homEval S) :=
  X.homEval_injective_of_homDim hs hs.homDim_self

variable {X}

theorem Semisimple.homDim_eq_count_mul [DecidableEq (Irr k G)]
    (hx : X.Semisimple) (i : Irr k G) :
    i.out.homDim X = X.factors.count i * i.out.homDim i.out := by
  rw [← Class.homDim_cl, ← Class.homDim_cl, i.cl_out, ← Class.factors_cl]
  exact ((Class.semisimple_cl X).mpr hx).homDim_eq_count_mul i

theorem Semisimple.factors_component [DecidableEq (Irr k G)]
    (hx : X.Semisimple) (i : Irr k G) :
    (X.sub (X.component i.out)).factors = Multiset.replicate (X.factors.count i) i := by
  have h := X.isotypic_component i.simple_out
  obtain ⟨n, e⟩ := (isotypic_iff_copies i.simple_out).mp h
  have hn := (Iso.refl i.out).homDim e
  rw [homDim_component, homDim_copies_right, hx.homDim_eq_count_mul] at hn
  rw [Nat.eq_of_mul_eq_mul_right i.simple_out.homDim_self_pos hn, e.factors, factors_copies,
    i.factors_out, Multiset.nsmul_singleton]

theorem Semisimple.iso_component [DecidableEq (Irr k G)]
    (hx : X.Semisimple) (i : Irr k G) :
    (X.sub (X.component i.out)).Iso (i.out.copies (X.factors.count i)) :=
  ((hx.sub _).factors_inj (i.simple_out.semisimple.copies _)).mp (by
    rw [hx.factors_component, factors_copies, i.factors_out, Multiset.nsmul_singleton])

theorem Semisimple.dim_component [DecidableEq (Irr k G)]
    (hx : X.Semisimple) (i : Irr k G) :
    (X.sub (X.component i.out)).dim = X.factors.count i * i.out.dim := by
  rw [(hx.iso_component i).dim, dim_copies]

theorem Semisimple.mem_factors_iff (hx : X.Semisimple) (i : Irr k G) :
    i ∈ X.factors ↔ i.out.Embeds X :=
  (X.mem_factors i).trans ⟨fun h => h.embeds hx, Embeds.isSubquotient⟩

theorem Semisimple.component_eq_bot (hx : X.Semisimple) (i : Irr k G) :
    X.component i.out = ⊥ ↔ i ∉ X.factors := by
  rw [FRep.component_eq_bot, hx.mem_factors_iff, i.simple_out.embeds_iff, Nat.not_lt, Nat.le_zero]

theorem exists_simple_quotient (hx : 0 < X.dim) :
    ∃ S : FRep k G, S.Simple ∧ 0 < X.homDim S := by
  obtain ⟨U, hU⟩ := X.dual.exists_simple_sub (by rwa [dim_dual])
  refine ⟨_, hU.dual, ?_⟩
  rw [X.dual_dual.symm.homDim (.refl _), homDim_dual]
  exact hU.embeds_iff.mp (embeds_sub ..)

end OAI.NumberTheory.Langlands.FRep
