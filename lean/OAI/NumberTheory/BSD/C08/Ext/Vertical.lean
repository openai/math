module

public import OAI.NumberTheory.BSD.C08.Replace.Renewal
public import OAI.NumberTheory.BSD.C07.Persistence.TensorRight
public import OAI.NumberTheory.BSD.C06.Decor.Form
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.C12.BLex.Tensor
public import OAI.NumberTheory.BSD.C12.Amp.VB
public import OAI.NumberTheory.BSD.C12.Gram.Defs

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)
open MeasureTheory

namespace OAI.NumberTheory.BSD

open AG

variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {G : PhaseGroup}

/-- Vertical extension data.

`M` is normally a strong extension of the base system into a limit.
`renew` is at `M` followed by tensoring with `J.eval 0`; `form` gives the
elliptic families on the slots, in skeletal form with fixed generic
fiber. Width `w` in the restriction family is distinct from width
`W` in the elliptic tower. -/
structure VerticalExt (E : Geo) (i : Axis)
    (R : Rot V G) (R' : Rot V' G) (M : V.Map V') (k' : A'.KLin Kalg) where
  J : BLex (widthChart E {i}) A'
  exact_J : J.Exact
  linear_J : J.IsLinear k'
  rank_J : (J.eval 0).rank = 1
  neutral_J {W} : GoodWidthIn {i} W → (J.eval W).Neutral
  hasLines : (widthChart E {i}).X.HasLines
  renew : Renewal R R' (M.tensorRight (J.eval 0))
  form (x : MObj R) (B : Box) (K : SlotKey G) (w : ℝ) :
    BLex.Form A' (J.gen.tensLeft (M.F.G.obj (x.bag B K w).fiber))
  lawful (x : MObj R) (B K w) (b : x.masks.BagGood B K) :
    let F := (form x B K w).toBLex
    F.Exact ∧ F.IsLinear k' ∧
    (F.eval 0).rank = (x.bag B K w).rank ∧
    (F.eval 0).mass = (x.bag B K w).mass ∧
    (0 < (x.bag B K w).rank →
      (x.bag B K w).rank * F.pair i.row i.row = x.x.rho * (K.profile B).comass)
  renewal_iso (x : MObj R) (B K w) (b : x.masks.BagGood B K) :
    ∃ e : (form x B K w).toBLex.eval 0 ≅ᵦ (renew.obj x).bag B K w,
      e.fiber = (renew.bagLink x B K w b).fiber.iso
  proj_exists (x : MObj R) (B K w) (b : x.masks.BagGood B K)
      (W : Width) (h : GoodWidthIn {i} W) :
    ∃ p : (form x B .full w).toBLex.eval W ⟶ᵦ (form x B K w).toBLex.eval W,
      p.fiber = M.F.G.map (x.masks.bagProj B K w).fiber ⊗ₕ (J.eval W).fiber.id ∧
      Function.Surjective p.obj

namespace VerticalExt

variable {E : Geo} {i j : Axis}
variable {R : Rot V G} {R' : Rot V' G} {M : V.Map V'} {k' : A'.KLin Kalg}
variable (v : VerticalExt E i R R' M k')
variable (x : MObj R) (B : Box) (K : SlotKey G) (w : ℝ) (b : x.masks.BagGood B K)

/-- Elliptic family on a slot. -/
@[implicit_reducible] def family : BLex (widthChart E {i}) A' := (v.form x B K w).toBLex

theorem family_gen :
    (v.family x B K w).gen =
      v.J.gen.tensLeft (M.F.G.obj (x.bag B K w).fiber) := rfl

theorem family_form : (v.family x B K w).form = v.form x B K w :=
  (v.form x B K w).toBLex_form

def Mixed (H : BLex (widthChart E {j}) A') (p : Z G → ℝ) : Prop :=
  ∀ (x : MObj R) B K w, x.masks.BagGood B K → 0 < (x.bag B K w).rank →
    (x.bag B K w).rank * ((v.family x B K w).box ({i} ∪ {j}) H).pair i.row j.row =
      x.x.rho * ∫ z, p z ∂(LayerLaw.haar G).project (K.profile B)

include b

theorem exact : (v.family x B K w).Exact := (v.lawful x B K w b).1

theorem linear : (v.family x B K w).IsLinear k' := (v.lawful x B K w b).2.1

theorem rank_eval_zero : ((v.family x B K w).eval 0).rank = (x.bag B K w).rank :=
  (v.lawful x B K w b).2.2.1

theorem mass_eval_zero : ((v.family x B K w).eval 0).mass = (x.bag B K w).mass :=
  (v.lawful x B K w b).2.2.2.1

theorem pair_self (h : 0 < (x.bag B K w).rank) :
    (x.bag B K w).rank * (v.family x B K w).pair i.row i.row =
      x.x.rho * (K.profile B).comass :=
  (v.lawful x B K w b).2.2.2.2 h

/-- Identification with the renewed bag. -/
def renewalIso (b : x.masks.BagGood B K) :
    (v.family x B K w).eval 0 ≅ᵦ (v.renew.obj x).bag B K w :=
  (v.renewal_iso x B K w b).choose

theorem renewalIso_fiber :
    (v.renewalIso x B K w b).fiber = (v.renew.bagLink x B K w b).fiber.iso :=
  (v.renewal_iso x B K w b).choose_spec

variable (W : Width) (h : GoodWidthIn {i} W)

/-- Projection from box to profile slot, on lines. -/
def proj (b : x.masks.BagGood B K) (W : Width) (h : GoodWidthIn {i} W) :
    (v.family x B .full w).eval W ⟶ᵦ (v.family x B K w).eval W :=
  (v.proj_exists x B K w b W h).choose

theorem proj_fiber :
    (v.proj x B K w b W h).fiber =
      M.F.G.map (x.masks.bagProj B K w).fiber ⊗ₕ (v.J.eval W).fiber.id :=
  (v.proj_exists x B K w b W h).choose_spec.1

theorem proj_surjective : Function.Surjective (v.proj x B K w b W h).obj :=
  (v.proj_exists x B K w b W h).choose_spec.2

end VerticalExt

/-! ## Working with slots -/

/-- A slot of some old restriction family. -/
structure VerticalSlot (R : Rot V G) where
  x : MObj R
  B : Box
  K : SlotKey G
  w : ℝ
  good : x.masks.BagGood B K

variable {R : Rot V G}

namespace VerticalSlot

abbrev bag (σ : VerticalSlot R) : A.Bundle := σ.x.bag σ.B σ.K σ.w

variable [A.TorsionComplete] [BagAPI]

@[implicit_reducible] def full (x : MObj R) (B : Box) (w : ℝ) : VerticalSlot R :=
  ⟨x, B, .full, w, x.base.bagGood_full B⟩

/-- Full slot (forget profile). -/
abbrev toFull (σ : VerticalSlot R) := full σ.x σ.B σ.w

abbrev proj (σ : VerticalSlot R) : σ.toFull.bag ⟶ᵦ σ.bag :=
  σ.x.masks.bagProj σ.B σ.K σ.w

end VerticalSlot

namespace VerticalExt

variable {E : Geo} {i : Axis}
variable {R' : Rot V' G} {M : V.Map V'} {k' : A'.KLin Kalg}
variable (v : VerticalExt E i R R' M k')
variable (σ τ υ : VerticalSlot R)

/-- The elliptic family. -/
abbrev slot := v.family σ.x σ.B σ.K σ.w

theorem exact_slot : (v.slot σ).Exact := v.exact _ _ _ _ σ.good

theorem linear_slot : (v.slot σ).IsLinear k' := v.linear _ _ _ _ σ.good

/-- New bag (renewal of the old slot). -/
abbrev bag : A'.Bundle := (v.renew.obj σ.x).bag σ.B σ.K σ.w

/-- Comparison old → new. -/
abbrev bagLink :
    (M.tensorRight (v.J.eval 0)).WeakLink σ.bag (v.bag σ) :=
  v.renew.bagLink _ _ _ _ σ.good

/-- Comparison family at 0 → new. -/
abbrev slotIso : (v.slot σ).eval 0 ≅ᵦ v.bag σ :=
  v.renewalIso _ _ _ _ σ.good

theorem slotIso_fiber :
    (v.slotIso σ).fiber = (v.bagLink σ).fiber.iso :=
  v.renewalIso_fiber _ _ _ _ σ.good

/-- Extension to families of the generic map induced by an old-slot arrow. -/
def genHom (f : σ.bag.fiber ⟶ₒ τ.bag.fiber) :
    (v.slot σ).gen.Hom (v.slot τ).gen :=
  v.J.gen.mapTensLeft (M.F.G.map f)

theorem genHom_app (f : σ.bag.fiber ⟶ₒ τ.bag.fiber) (U) :
    (v.genHom σ τ f).app U = M.F.G.map f ⊗ₕ (v.J.obj U).fiber.id := rfl

theorem genHom_eval (f : σ.bag.fiber ⟶ₒ τ.bag.fiber) (W : Width) :
    (v.genHom σ τ f).eval W = M.F.G.map f ⊗ₕ (v.J.eval W).fiber.id := rfl

@[simp] theorem genHom_id : v.genHom σ σ σ.bag.fiber.id = (v.slot σ).gen.id := by
  unfold genHom
  rw [M.F.G.map_id]
  exact LexMod.mapTensLeft_id

theorem genHom_comp (g : τ.bag.fiber ⟶ₒ υ.bag.fiber) (f : σ.bag.fiber ⟶ₒ τ.bag.fiber) :
    v.genHom σ υ (g ∘ₒ f) = (v.genHom τ υ g).comp (v.genHom σ τ f) := by
  unfold genHom
  rw [M.F.G.map_comp]
  exact v.J.gen.mapTensLeft_comp _ _

theorem genHom_sq {f : σ.bag.fiber ⟶ₒ τ.bag.fiber} {f'}
    (h : (v.bagLink σ).fiber.relHom (v.bagLink τ).fiber f f') :
    Sq (v.slotIso σ).fiber.hom (v.slotIso τ).fiber.hom ((v.genHom σ τ f).eval 0) f' := by
  rw [slotIso_fiber, slotIso_fiber]
  exact h.sq

theorem slotIso_naturality (g : (v.slot σ).Hom (v.slot τ)) (f' : v.bag σ ⟶ᵦ v.bag τ)
    {f : σ.bag.fiber ⟶ₒ τ.bag.fiber} (hg : g.gen = v.genHom σ τ f)
    (h : (v.bagLink σ).fiber.relHom (v.bagLink τ).fiber f f'.fiber) :
    (v.slotIso τ).hom ∘ᵦ g.eval 0 = f' ∘ᵦ (v.slotIso σ).hom := by
  apply AC.Bundle.Hom.ext_fiber
  change (v.slotIso τ).fiber.hom ∘ₒ g.gen.eval 0 = _
  rw [hg]
  exact (v.genHom_sq σ τ h).w

omit [A'.Tensor] in
private theorem integral_of_sq {C D C' D' : A'.Bundle} {p : C ≅ᵦ C'} {q : D ≅ᵦ D'}
    {g : C.fiber ⟶ₒ D.fiber} {g' : C'.fiber ⟶ₒ D'.fiber}
    (s : Sq p.fiber.hom q.fiber.hom g g') (h : C.Integral D g) :
    C'.Integral D' g' := by
  have e : (q.fiber.hom ∘ₒ g) ∘ₒ p.symm.fiber.hom = g' := by
    rw [s.w, Obj.Hom.assoc]
    simp
  rw [← e]
  exact (q.hom.integral.comp h).comp p.symm.hom.integral

theorem integral_genHom_eval_zero {f : σ.bag.fiber ⟶ₒ τ.bag.fiber} {f'}
    (h : (v.bagLink σ).fiber.relHom (v.bagLink τ).fiber f f') :
    ((v.slot σ).eval 0).Integral ((v.slot τ).eval 0) ((v.genHom σ τ f).eval 0) ↔
      (v.bag σ).Integral (v.bag τ) f' :=
  ⟨integral_of_sq (v.genHom_sq σ τ h),
   integral_of_sq (p := (v.slotIso σ).symm) (q := (v.slotIso τ).symm)
     (v.genHom_sq σ τ h).vinv⟩

end VerticalExt
end OAI.NumberTheory.BSD
