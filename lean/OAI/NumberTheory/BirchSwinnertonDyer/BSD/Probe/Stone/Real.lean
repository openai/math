module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Group
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Separation.Profinite

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Real labels

Continuous real labels on Stone spaces of probes, modulo those
that locally (in the probe topology) are constant on fibres of a
privacy field (i.e. locally pull
back from its quotient). We work on the same sites as for the discrete
coefficients. This file: definitions and basic calculus.
-/

namespace BSD.Probe.Stone

open RAb
variable {P : Probe.{0}} (B : P.Stone)
variable {U V : P.C}

abbrev RL (U : P.C) := C(B.X U, ℝ)

def Rpull (a : V ⟶ U) (x : B.RL U) : B.RL V := x.comp (B.fwd a)

@[simp] lemma Rpull_apply (a : V ⟶ U) (x : B.RL U) (v) :
    B.Rpull a x v = x (B.fwd a v) := rfl

@[instance_reducible]
def Rlabels : P.PreAb where
  val := B.RL
  res := B.Rpull
  res_id x := by ext; simp [fwd_id]
  res_comp a b x := by ext; simp [fwd_comp]
  addGroup _ := inferInstance
  res_add _ _ _ := rfl

def toRL : (B.L U ℤ) →+ B.RL U :=
  AddMonoidHom.mk'
    (fun x => ⟨fun u => (x u : ℝ), (x.isLocallyConstant.comp (fun i : ℤ => (i : ℝ))).continuous⟩)
    (by intro x y; ext u; exact Int.cast_add _ _)

@[simp] lemma toRL_apply (x : B.L U ℤ) (u) : B.toRL x u = (x u : ℝ) := rfl

namespace Privacy

variable {B} (q : B.Privacy)

def RRead (x : B.RL U) : Prop := ∀ u v, q.agree u v → x u = x v

lemma RRead_quiet (h : P.k.quiet U) (x : B.RL U) : q.RRead x := by
  classical
  intro u v huv
  apply congrArg x
  by_contra e
  obtain ⟨C,hC,hu,hv⟩ := exists_isClopen_of_totally_separated e
  rw [← LocallyConstant.ofIsClopen_fiber_zero hC] at hu
  rw [← LocallyConstant.ofIsClopen_fiber_one hC] at hv
  change _ = (0 : Fin 2) at hu
  change _ = (1 : Fin 2) at hv
  exact zero_ne_one (hu.symm.trans ((q.read_quiet h _ u v huv).trans hv))

lemma RRead_zero : q.RRead (0 : B.RL U) := fun _ _ _ => rfl

@[simp] lemma RRead_toRL (x : B.L U ℤ) : q.RRead (B.toRL x) ↔ q.read x := by
  simp [RRead, read]

variable {q} {x y : B.RL U}

lemma RRead.add (hx : q.RRead x) (hy : q.RRead y) : q.RRead (x + y) :=
  fun _ _ h => congrArg₂ (·+·) (hx _ _ h) (hy _ _ h)

lemma RRead.neg (hx : q.RRead x) : q.RRead (-x) :=
  fun _ _ h => congrArg Neg.neg (hx _ _ h)

lemma RRead.pull (hx : q.RRead x) (a : V ⟶ U) : q.RRead (B.Rpull a x) :=
  fun _ _ h => hx _ _ (h.fwd a)

variable (q)

def Rkernel : B.Rlabels.Kernel where
  sub _ :=
    { carrier := {x | q.RRead x}
      add_mem' := RRead.add
      zero_mem' := RRead_zero _
      neg_mem' := RRead.neg }
  res a _ h := RRead.pull h a
  quiet := q.RRead_quiet

def WR : P.RAb := q.Rkernel.Quo

def Rcls : B.RL U →+ q.WR U := q.Rkernel.π.appAdd _

lemma loc_Rcls (w : q.WR U) :
    Loc (fun a => ∃ x, q.Rcls x = q.WR.res a w) :=
  q.Rkernel.isProjection_π.surj _

@[simp] lemma res_Rcls (a : V ⟶ U) (x : B.RL U) :
    q.WR.res a (q.Rcls x) = q.Rcls (B.Rpull a x) :=
  q.Rkernel.π.natural _ _

lemma RRead.Rcls_eq_zero {q : B.Privacy} (hx : q.RRead x) : q.Rcls x = 0 :=
  q.Rkernel.isProjection_π.kills hx

lemma of_Rcls_eq_zero (hx : q.Rcls x = 0) :
    Loc (fun a => q.RRead (B.Rpull a x)) :=
  q.Rkernel.isProjection_π.reflects hx

def Wι : q.W ℤ ⟶ q.WR :=
  q.desc (fun _ => q.Rcls.comp B.toRL)
    (fun _ _ a x => q.res_Rcls a (B.toRL x))
    (fun _ _ hx => ((q.RRead_toRL _).mpr hx).Rcls_eq_zero)

@[simp] lemma Wι_cls (x : B.L U ℤ) : q.Wι (q.cls x) = q.Rcls (B.toRL x) :=
  q.desc_cls ..

variable (S q : B.Privacy)

def RPart : q.WR.Part :=
  Part.localize (fun w => ∃ x, S.RRead x ∧ q.Rcls x = w)
    ⟨0,S.RRead_zero,map_zero _⟩

lemma RPart_apply (w : q.WR U) :
    S.RPart q w ↔ Loc (fun a => ∃ x, S.RRead x ∧ q.Rcls x = q.WR.res a w) := Iff.rfl

lemma isGroup_RPart : (S.RPart q).IsGroup where
  add _ _ _ h k := by
    rw [RPart_apply] at *
    apply (h.and k).mono
    rintro V a ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    exact ⟨_,hx.add hy,by rw [map_add,ex,ey,PreAb.res_add]⟩
  neg _ _ h := by
    rw [RPart_apply] at *
    apply h.mono
    rintro V a ⟨x,hx,ex⟩
    exact ⟨_,hx.neg,by rw [map_neg,ex,PreAb.res_neg]⟩

def RGroup : Subobject q.WR := (S.isGroup_RPart q).subobject

lemma part_RGroup : (S.RGroup q).part = S.RPart q :=
  (S.isGroup_RPart q).part_subobject

lemma RGroup_apply (w : q.WR U) :
    (S.RGroup q).part w ↔ Loc (fun a => ∃ x, S.RRead x ∧ q.Rcls x = q.WR.res a w) := by
  rw [part_RGroup,RPart_apply]

lemma Rcls_mem {S : B.Privacy} (hx : S.RRead x) : (S.RGroup q).part (q.Rcls x) :=
  (RGroup_apply ..).mpr (.pure (fun a => ⟨_,hx.pull a,(q.res_Rcls a _).symm⟩))

lemma Wι_le : (S.group q ℤ).part ≤ (S.RGroup q).part.preimage q.Wι :=
  group_part_le (fun _ x hx => by
    rw [Part.preimage_apply, Wι_cls]
    exact q.Rcls_mem ((S.RRead_toRL _).mpr hx))

def incl : (S.group q ℤ : P.RAb) ⟶ (S.RGroup q : P.RAb) :=
  (S.RGroup q).factorThru ((S.group q ℤ).arrow ≫ q.Wι)
    ((Subobject.factors_part ..).mpr (fun _ x => S.Wι_le q ((S.group q ℤ).arrow_part x)))

@[reassoc (attr := simp)]
lemma incl_arrow :
    S.incl q ≫ (S.RGroup q).arrow = (S.group q ℤ).arrow ≫ q.Wι :=
  Subobject.factorThru_arrow ..

/-- Radius-r ball, with parameter clamped to nonnegative. -/
def Rball (r : ℝ) : q.WR.Part :=
  Part.localize (fun w => ∃ x : B.RL _, (∀ u, x u ∈ Set.Icc 0 (max r 0)) ∧ q.Rcls x = w)
    ⟨0,fun _ => ⟨le_rfl,le_max_right ..⟩,map_zero _⟩

lemma Rball_apply (r : ℝ) (w : q.WR U) :
    q.Rball r w ↔ Loc (fun a =>
      ∃ x : B.RL _, (∀ u, x u ∈ Set.Icc 0 (max r 0)) ∧ q.Rcls x = q.WR.res a w) := Iff.rfl

end Privacy
end BSD.Probe.Stone

end OAI.NumberTheory.BirchSwinnertonDyer
