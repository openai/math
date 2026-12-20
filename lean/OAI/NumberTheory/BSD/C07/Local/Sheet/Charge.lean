module

public import OAI.NumberTheory.BSD.C07.Local.Sheet.Bridge
public import OAI.NumberTheory.BSD.C07.Local.Sheet.Through
public import OAI.NumberTheory.BSD.C12.Test.Short

/-!
# Charge

To a valid sheet assign H at its grid origin (via a model).
The charge is monotone w.r.t. monomorphisms on the grid.
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj

structure Gauge (E : Geo) (C : Stage) [C.Tensor] where
  k : C.KLin Kalg
  P : Probes E C
  good : P.Good k

/-- Equality of charges on specified axes. -/
structure Match (s : Scope) (L M : QPair) : Prop where
  entry {i j : Axis} (hi : i ∈ s) (hj : j ∈ s) : L.entry i j = M.entry i j

namespace Match

variable {s t : Scope} {L M N P : QPair}

theorem apply (h : Match s L M) {x y : QRow} (hx : x.support ⊆ s) (hy : y.support ⊆ s) :
    L x y = M x y :=
  QPair.ext_entry_on (fun _ h₁ _ h₂ => h.entry h₁ h₂) hx hy

theorem diag (h : Match s L M) {x : QRow} (hx : x.support ⊆ s) :
    L.diag x = M.diag x :=
  congrArg _ (h.apply hx hx)

theorem mono (h : Match s L M) (sub : t ⊆ s) : Match t L M :=
  ⟨fun hi hj => h.entry (sub hi) (sub hj)⟩

protected theorem refl : Match s L L := ⟨fun _ _ => rfl⟩

theorem symm (h : Match s L M) : Match s M L :=
  ⟨fun hi hj => (h.entry hi hj).symm⟩

theorem trans (h : Match s L M) (k : Match s M N) : Match s L N :=
  ⟨fun hi hj => (h.entry hi hj).trans (k.entry hi hj)⟩

theorem add (h : Match s L M) (k : Match s N P) : Match s (L + N) (M + P) :=
  ⟨fun hi hj => by
    simp only [QPair.entry, QPair.add_apply]
    exact congrArg₂ (· + ·) (h.entry hi hj) (k.entry hi hj)⟩

theorem sub (h : Match s L M) (k : Match s N P) : Match s (L - N) (M - P) :=
  ⟨fun hi hj => by
    simp only [QPair.entry, QPair.sub_apply]
    exact congrArg₂ (· - ·) (h.entry hi hj) (k.entry hi hj)⟩

theorem smul (h : Match s L M) (a : ℝ) : Match s (a • L) (a • M) :=
  ⟨fun hi hj => by
    simp only [QPair.entry, QPair.smul_apply]
    exact congrArg (a • ·) (h.entry hi hj)⟩

theorem sum {ι : Type*} {f g : ι → QPair} (h : ∀ i, Match s (f i) (g i)) (u : Finset ι) :
    Match s (∑ i ∈ u, f i) (∑ i ∈ u, g i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using Match.refl
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

end Match

namespace Sheet

variable {E : Geo} {C : Stage} [C.Tensor] {g g' : Grid E}
variable {X Y : Sheet C} {L M : QPair}
variable {F G : LexMod (widthChart E g.J) C}

abbrev _root_.OAI.NumberTheory.BSD.C07.Local.Gauge.r (d : Gauge E C) := d.k.toScalars

def charge (X : Sheet C) (d : Gauge E C) (g : Grid E) : QPair :=
  d.P.H (X.assembly g d.r) 0

structure HC (X : Sheet C) (d : Gauge E C) (g : Grid E) (L : QPair) : Prop where
  valid : X.Valid g d.r
  matchOn : Match g.J (X.charge d g) L

variable {d : Gauge E C}

theorem Valid.hc (h : X.Valid g d.r) : X.HC d g (X.charge d g) :=
  ⟨h,.refl⟩

theorem HC.trans (h : X.HC d g L) (k : Match g.J L M) : X.HC d g M :=
  ⟨h.valid,h.matchOn.trans k⟩

theorem HC.uniq (h : X.HC d g L) (k : X.HC d g M) : Match g.J L M :=
  h.matchOn.symm.trans k.matchOn

theorem Model.regular {k : C.KLin Kalg} (h : Model g X k.toScalars F) : F.Regular k :=
  ⟨h.linear,h.good.hasGood⟩

private theorem eq_of_pos (h : (M - L).Pos) (k : (L - M).Pos) : L = M := by
  apply sub_eq_zero.mp
  apply k.eq_zero
  intro i
  rw [← neg_sub] at h
  exact le_antisymm (neg_nonneg.mp (by
    simpa only [QPair.diag, QPair.neg_apply, Quaternion.re_neg] using h i.qrow)) (k i.qrow)

variable [C.TensorFlat] [C.TensorVol] [ChorusAPI]

theorem Valid.pos [Probes.API] (h : X.Valid g d.r) : (X.charge d g).Pos :=
  d.good.api.H_pos h.model.linear h.model.good

variable [Probes.ShortAPI]

theorem Model.pos_diff (h : Model g X d.r F) (k : Model g Y d.r G)
    (f : MapOn g X Y) (mono : f.Mono) :
    (d.P.H G 0 - d.P.H F 0).Pos := by
  obtain ⟨t,inj⟩ := h.exists_mono k f mono
  exact d.good.H_pos_diff t inj k.linear h.good k.good

theorem Model.iso_charge (h : Model g X d.r F) (k : Model g Y d.r G)
    (e : IsoOn g X Y) : d.P.H F 0 = d.P.H G 0 :=
  eq_of_pos (h.pos_diff k e.map e.mono) (k.pos_diff h e.symm.map e.symm.mono)

theorem Valid.diff_pos (h : X.Valid g d.r) (k : Y.Valid g d.r)
    (f : MapOn g X Y) (mono : f.Mono) :
    (Y.charge d g - X.charge d g).Pos :=
  h.model.pos_diff k.model f mono

variable [MarkAPI]

theorem Model.charge (h : Model g X d.r F) : X.charge d g = d.P.H F 0 :=
  h.valid.model.iso_charge h (.refl X)

theorem Model.hc (h : Model g X d.r F) : X.HC d g (d.P.H F 0) :=
  h.charge ▸ h.valid.hc

theorem Valid.iso_charge (h : X.Valid g d.r) (e : IsoOn g X Y) :
    X.charge d g = Y.charge d g :=
  h.model.iso_charge (h.iso e).model e

theorem HC.iso (h : X.HC d g L) (e : IsoOn g X Y) : Y.HC d g L :=
  ⟨h.valid.iso e, h.valid.iso_charge e ▸ h.matchOn⟩

end Sheet
end OAI.NumberTheory.BSD.C07.Local
