module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Side
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.CapGrid
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.CapTools
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.TensorLoss
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.RectTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible

/-!
# Tape realization of coupling hypotheses
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


namespace Coupling

open OAI.NumberTheory.HeckeWeil.AR Sheet Filter
open scoped Topology

variable {W : Coh} [W.Core] {G : QGroup}
variable {R : Rotor W G} {T S : Kernel W G}


variable [R.ActionRules] [R.KernelRules]

lemma early_gap (hT : T.Input R) {X : W.G.Cut} (hX : W.Visible T.obj X)
    (P : Profile G) :
    Tendsto (fun z => gap X (T.ker (P.rt z))) Z.early
      (𝓝 (⨆ z, gap X (T.ker (P.rt z)))) := by
  have h := CoreAction.Basic.early (hT.core P).orbit hX
  simp_rw [hT.tr_ker, inf_comm _ X] at h
  have bdd : BddBelow (Set.range (fun z => len (X ⊓ T.ker (P.rt z)))) :=
    ⟨0, Set.forall_mem_range.mpr fun _ => Cut.len_nonneg _⟩
  simp_rw [gap_eq]
  have key (c : ℝ) (f : Z G → ℝ) (hf : BddBelow (Set.range f)) :
      (⨆ z, c - f z) = c - ⨅ z, f z := by
    have hle z := sub_le_sub_left (ciInf_le hf z) c
    apply le_antisymm (ciSup_le hle)
    rw [sub_le_comm]
    exact le_ciInf fun z => sub_le_comm.mp (le_ciSup ⟨_,Set.forall_mem_range.mpr hle⟩ z)
  rw [key _ _ bdd]
  exact h.const_sub _

def tape (hT : T.Input R) (f : W.G.Cut → W.G.Cut)
    (join : ∀ X Y, f (X ⊔ Y) = f X ⊔ f Y) :
    Side W.G.Cut G where
  host := (W.η.ob T.obj).full
  cyl := f
  join _ _ _ _ := join _ _
  good := W.Visible T.obj
  on _ h := h.le
  nonneg := Cut.len_nonneg
  K := T.ker
  zero := hT.toBasic.ker_zero
  inter := hT.ker_sup
  cost := ⟨T.ρ, fun P Q _ => by
    refine le_trans ?_ (hT.toBasic.dist_ker_le P Q)
    rw [Cut.dist_eq, d1_eq]
    exact le_add_of_nonneg_right (gap_nonneg ..)⟩
  good_inf _ h P := (show W.Visible _ _ from h).inf (hT.visible P)
  generic _ h P := early_gap hT h P

def tapeLeft (hT : T.Input R) (S : Kernel W G) : Side W.G.Cut G :=
  tape hT (· * (W.η.ob S.obj).full) (fun _ _ => Cut.sup_mul_cut ..)

def tapeRight (T : Kernel W G) (hS : S.Input R) : Side W.G.Cut G :=
  tape hS ((W.η.ob T.obj).full * ·) (fun _ _ => Cut.mul_sup_cut ..)

lemma tape_coupled (hR : R.RectangleSpec) (hT : T.Input R) (hS : S.Input R)
    {P : Profile G} (hP : P.Lsc) :
    Coupled ((tapeLeft hT S).flank P.rev) ((tapeRight T hS).flank P) (T.diag S P) := by
  apply Side.coupled _ _ _ hP
  · intro X X' Y hle hr
    have h := hR.increment hT hS hr X 0
    rw [hS.toBasic.ker_zero, zero_add, add_tsub_cancel_of_le hle] at h
    exact h
  · intro X X' Y hle hr
    have h := hR.increment hT hS hr.rev 0 X
    rw [Profile.rev_rev, hT.toBasic.ker_zero, zero_add, add_tsub_cancel_of_le hle] at h
    rw [sup_comm]; exact h
  · intro X Y Z U hx hy hz hu
    change gap ((X * (W.η.ob S.obj).full) ⊓ ((W.η.ob T.obj).full * Y)) _ = _
    change X ≤ (W.η.ob T.obj).full at hx
    change Y ≤ (W.η.ob S.obj).full at hy
    rw [Cut.mul_inf_mul_cut hx le_rfl le_rfl hy, inf_eq_left.mpr hx, inf_eq_right.mpr hy]
    exact gap_mul_cross hx hz hy hu

/-- An exhaustion budget for additional slots of total mass `c`. -/
def Exhausts (T : Kernel W G) (X : W.G.Cut) (c : ℝ) : Prop :=
  ∃ (U : W.G.Cut) (F : Profile G), X ≤ U ⊓ T.ker F ∧
    ∀ P : Profile G, F.mass + c ≤ P.mass → len (U ⊓ T.ker P) ≤ 0

omit [W.Core] in
lemma exhausts_slot (hT : T.Basic) (F : Profile G) (c : ℝ)
    (h : T.width ≤ F.mass + c) : Exhausts T (T.ker F) c :=
  ⟨_, F, le_inf (hT.visible F).le le_rfl, fun P hp => by
    refine (len_mono inf_le_right).trans ?_
    rw [hT.len_ker, max_eq_right (sub_nonpos.mpr (h.trans hp)), mul_zero]⟩

lemma tangents_cap {A : W.C.Ob} (a : W.Bundle A) (X : W.G.Cut) :
    Tangents (W.cap A X) (len ∘ W.capHi A X) where
  continuous := a.continuous_cap X
  lower _ := a.cap_tangent X _ _
  upper {s t} _ := by
    simp only [Function.comp_apply]
    linarith only [a.cap_tangent X t s]

lemma coupling_loss [TensorPressureTheory] (hR : R.RectangleSpec)
    (hT : T.Input R) (hS : S.Input R) {P : Profile G} (hP : P.Lsc)
    {X Y : W.G.Cut} (x : W.Reg T.obj X) (y : W.Reg S.obj Y)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ex : Exhausts T X (m * P.comass)) (ey : Exhausts S Y (n * P.mass))
    {t : ℝ} (ht : 0 ≤ t) :
    ((n:ℝ)+m-1)/(n*m) * W.cap (T.obj*S.obj) (X*Y) t ≤
      W.cap (T.obj*S.obj) (X*Y) t - W.cap (T.obj*S.obj) (X*Y ⊓ T.diag S P) t := by
  have a := x.bundle
  have b := y.bundle
  have z := hT.neutral.mul hS.neutral
  have ab := z.bundle
  rw [add_comm (n:ℝ), mul_comm (n:ℝ)]
  refine (tape_coupled hR hT hS hP).capacity hm hn
    (W.capHi _ X) (W.capHi _ Y) _ _ (W.cap _ Y) _ _
    _ (x.upper_pre (hT.neutral.cap_zero X))
    (fun t => (a.reg_capHi X t).visible) (fun t => (b.reg_capHi Y t).visible)
    ?_ ?_ ?_ ?_ (x.len_capHi) (x.cap_mul_left y.toHost)
    (b.monotone_cap Y) (b.cap_nonneg Y) (hS.neutral.cap_zero Y)
    (z.cap_zero _) (z.cap_zero _)
    (tangents_cap b Y) (tangents_cap ab _) (tangents_cap ab _) ht
  · obtain ⟨U,F,l,e⟩ := ex
    rw [← P.mass_rev] at e
    intro f
    exact Side.budget _ _ U _ e _ _ F (fun i => (a.capHi_le X (f i)).trans l) le_rfl
  · obtain ⟨U,F,l,e⟩ := ey
    intro f
    exact Side.budget _ _ U _ e _ _ F (fun i => (b.capHi_le Y (f i)).trans l) le_rfl
  · intro s t
    change (W.capHi _ X s * (W.η.ob S.obj).full) ⊓
      ((W.η.ob T.obj).full * W.capHi _ Y t) ≤ _
    have ax := (a.reg_capHi X s).le
    have by' := (b.reg_capHi Y t).le
    rw [Cut.mul_inf_mul_cut ax le_rfl le_rfl by',
      inf_eq_left.mpr ax, inf_eq_right.mpr by']
    exact x.capHi_mul y s t
  · intro t
    exact le_inf (ab.capHi_mono inf_le_left t) ((ab.capHi_le _ t).trans inf_le_right)

end Coupling
end OAI.NumberTheory.BSD.RADCOM.C09
