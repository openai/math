module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DeskClock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Coalesce
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Windows: full principal opens on a desk

Throughout pinching proofs use the class `Geared` combining `Equipped` and `Valid`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open Shadow Sites Filter CategoryTheory

variable {k : Type} [Field k] (X : Desk k)

class Geared : Prop extends X.Valid where
  gear : X.Equipped

export Geared (gear)

abbrev Preserves (f : X.B.Fold) := X.s.Pres X.s 1 (f.atModel X.a)

abbrev fuse := Stage.coalesce X.Preserves
abbrev Fusion := Stage.Coalescence X.Preserves

instance [X.Geared] (I) : (X.fuse I).NeBot := X.gear.merges.neBot _

lemma fold_backward [X.Geared] (f : X.B.Fold) : X.d.push (X.fold f) = X.d := by
  obtain ⟨p,q,h⟩ := f.compare
  have e : X.row p ≫ X.fold f = X.row q := CommAlgCat.hom_ext (AlgHom.ext h)
  calc
    X.d.push _ = (X.d.push (X.row p)).push (X.fold f) := by
      rw [X.gear.marked.backward]
    _ = X.d := by rw [Deco.push_push, e, X.gear.marked.backward]

lemma through_fold {f} (hf : X.Preserves f) :
    X.meter.Through X.meter 1 (f.atModel X.a) where
  nonneg := zero_le_one
  one := map_one _
  mul _ _ := map_mul ..
  rat := hf.rat
  bound := ⟨0, fun x hx => by
    change |X.s.height _ - _ * X.s.height x| ≤ _
    rw [hf.height hx, mul_comm, sub_self, abs_zero]⟩

lemma fold_maps [X.Geared] {f} (hf : X.Preserves f) : X.Maps X 1 (X.fold f) where
  ok := by simpa only [X.fold_backward] using X.d.hom_push (X.fold f)
  word _ := ⟨_,fun _ => f.map_mem⟩
  scale := ⟨_, X.through_fold hf, fun _ => rfl⟩

variable [Points k]

structure Window extends X.board.Open where
  u : X.R
  prin : IsPrincipal map.op u
  comm : map ≫ into = X.inc
  push : X.d.push map = dec

abbrev whole : X.Window where
  toOpen := X.board.whole
  u := 1
  prin := by
    change IsLocalization.Away (1 : X.R) X.R
    exact IsLocalization.away_of_isUnit_of_bijective _ isUnit_one (Equiv.refl _).bijective
  comm := rfl
  push := X.d.push_id

abbrev patch (x : X.R) (h : X.board.Full x) : X.Window where
  toOpen := X.board.patch x h
  u := x
  prin := principal_toAway ..
  comm := (principal_toAway _ x).comp_lift _ h
  push := rfl

namespace Window

variable {X} (V : X.Window)

abbrev act := X.eval.comp V.into.hom

@[simp] lemma into_map (x) : V.into (V.map x) = X.inc x :=
  congrArg (fun f => f x) V.comm

@[simp] lemma act_map (x) : V.act (V.map x) = X.act x :=
  (congrArg X.eval (V.into_map x)).trans (X.probe.eval_inc _)

lemma ok : X.d.Hom V.dec V.map := by rw [← V.push]; exact X.d.hom_push _

lemma bills : V.dec.unitBills = X.d.unitBills := by rw [← V.push]; rfl

lemma unit_pow (n : ℕ) : IsUnit (V.map (V.u^n)) := by
  simpa only [map_pow] using V.prin.map_unit.pow n

variable [X.Geared]

lemma rat (x) : X.s.rat (V.act x) := X.probe.rational_eval X.rat _

lemma injective : Function.Injective V.act := by
  apply (injective_iff_map_eq_zero V.act).mpr
  intro x hx
  obtain ⟨a,n,h⟩ := principal_surj V.prin x
  have : a = 0 := X.gear.act_injective (by rw [← V.act_map, ← h, map_mul, hx, zero_mul, map_zero])
  exact (V.unit_pow n).mul_left_inj.mp (by rw [zero_mul, h, this]; exact map_zero _)

lemma map_injective : Function.Injective V.map := fun _ _ h =>
  X.gear.act_injective (by rw [← V.act_map, ← V.act_map, h])

lemma unit_denom {x} (hx : x ∈ V.dec.denom) : IsUnit (V.into x) := by
  rw [← V.push] at hx
  obtain ⟨a,ha,hd⟩ := hx
  have h := map_dvd V.into.hom hd
  have hb : IsUnit (V.into (V.map a)) := by
    rw [V.into_map]
    exact (X.probe.unit_inc _).mpr (X.gear.marked.denom _ ha)
  exact isUnit_of_dvd_unit h hb

end Window

variable {X}

omit [Points k] in
lemma cover (x : X.R) : ∃ I, x ∈ X.B.word I := Stage.Chart.cover x

omit [Points k] in
lemma cover_pair (x y : X.R) : ∃ I, x ∈ X.B.word I ∧ y ∈ X.B.word I := by
  classical
  obtain ⟨i,hx⟩ := cover x
  obtain ⟨j,hy⟩ := cover y
  exact ⟨i ⊔ j, X.B.word_mono le_sup_left hx, X.B.word_mono le_sup_right hy⟩

namespace Window

variable (V : X.Window)

/-- Principal-open fold restriction, if the denominator is carried there. -/
def Retrace (f : X.B.Fold) (j : V.S ⟶ V.S) : Prop :=
  V.map ≫ j = X.fold f ≫ V.map

lemma retrace {f} (h : f.map V.u = V.u) : ∃ j, V.Retrace f j :=
  V.prin.exists_lift _ (by change IsUnit (V.map (f.map V.u)); rw [h]; exact V.prin.map_unit)

lemma retrace_fusion {I} (hu : V.u ∈ X.B.word I) (c : X.Fusion I) :
    ∃ j, V.Retrace c.f j :=
  V.retrace (c.fixes.map hu le_rfl)

variable {V}

lemma Retrace.map {f j} (h : V.Retrace f j) (x) :
    j (V.map x) = V.map (f.map x) := congrArg (fun k => k x) h

lemma Retrace.fixed {I} {c : X.Fusion I} {j} (h : V.Retrace c.f j) {x}
    (hx : x ∈ X.B.word I) : j (V.map x) = V.map x := by
  rw [h.map, c.fixes.map hx le_rfl]

lemma retrace_holding (V : X.Window) (x : V.S) (y : X.R) :
    ∃ I, y ∈ X.B.word I ∧ ∀ c : X.Fusion I, ∃ j, V.Retrace c.f j ∧ j x = x := by
  classical
  obtain ⟨a,n,hx⟩ := principal_surj V.prin x
  obtain ⟨I,hu,ha⟩ := cover_pair V.u a
  obtain ⟨J,hy⟩ := cover y
  refine ⟨I ⊔ J, X.B.word_mono le_sup_right hy, fun c => ?_⟩
  obtain ⟨j,hj⟩ := V.retrace_fusion (X.B.word_mono le_sup_left hu) c
  refine ⟨j,hj, (V.unit_pow n).mul_left_inj.mp ?_⟩
  rw [hx, ← hj.fixed (X.B.word_mono le_sup_left (pow_mem hu n)), ← map_mul, hx]
  exact hj.fixed (X.B.word_mono le_sup_left ha)

lemma Retrace.ok [X.Geared] {f j} (h : V.Retrace f j) :
    V.dec.Hom V.dec j := by
  have hh : V.dec.push j = V.dec := by
    rw [← V.push, Deco.push_push, h, ← Deco.push_push, X.fold_backward]
  simpa only [hh] using V.dec.hom_push j
