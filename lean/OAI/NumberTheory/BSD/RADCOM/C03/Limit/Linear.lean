module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Linear
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Reps

/-!
# Linear structure in bundle ultraproducts

* Linear iff scalar action transports on the unit link.
* Diagonal criterion, including constant extension.
* Scalar and scalar-multiple transport for bundle and torsion links.
* Installation: with chosen generic action or existentially.
* Scalar extensions via representatives as in rank ultraproducts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V Z : Coh}
variable (L : Ultra U W V) {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem linear_iff_link_unit
    [∀ i, (W i).G.Linear K] [∀ i, (W i).G.Compatible K]
    [V.G.Linear K] [V.G.Compatible K] :
    L.Linear K ↔ ∀ a : K, (1 : L.g.UPLink).Arr 1
      (fun i => (1 : (W i).G.Ob).sca a) ((1 : V.G.Ob).sca a) := by
  refine ⟨fun _ a => .sca 1 a, fun h => L.g.linear_iff_unit.mpr fun a => ?_⟩
  apply Ob.Hom.ext
  rw [L.g.arr_mapUnit]
  have z := (h a).transport
  rw [UP.arr_sca (X := fun i => (1 : (W i).G.Ob)) (1 : L.g.UPLink).fits a,
    Sheet.Map.UPLink.toLink_one, UP.ob_one] at z
  exact z

namespace Diag

variable [Z.Strict] [∀ i, (W i).Strict] [V.Strict]
    {F : ∀ i, Z.Strong (W i)} {L} (D : L.Diag F)

section
variable [Z.G.Linear K] [Z.G.Compatible K]
    [∀ i, (W i).G.Linear K] [∀ i, (W i).G.Compatible K]
    [V.G.Linear K] [V.G.Compatible K] [∀ i, (F i).g.Linear K]

theorem g_linear_iff : D.g.Linear K ↔ L.Linear K := by
  rw [D.g.linear_iff_unit_strict, L.linear_iff_link_unit]
  apply forall_congr'
  intro a
  have z := D.link_arr (X := 1) (Y := 1) (f := Ob.sca 1 a) (by wt)
  simp only [link_one, Sheet.Map.arr_sca_one] at z
  exact ⟨fun h => h ▸ z, z.unique⟩

instance [L.Linear K] : D.g.Linear K := D.g_linear_iff.mpr (by infer_instance)

end

variable [Z.Linear K] [∀ i, (W i).Linear K] [V.Linear K] [∀ i, (F i).Linear K]

theorem linear_iff : D.Linear K ↔ L.Linear K :=
  (⟨fun h => h.g, D.linear_of_g⟩ : D.Linear K ↔ D.g.Linear K).trans D.g_linear_iff

instance [L.Linear K] : D.Linear K := D.linear_iff.mpr (by infer_instance)

end Diag

section Transport
variable {L} [∀ i, (W i).Linear k] [V.Linear K]
variable {R : ScalarReps U k K}

namespace BLink.Arr

theorem smul_rep {x y : L.BLink} {f g} (h : x.Arr y f g)
    (hc : R.Compatible L.g) (a : K) :
    x.Arr y (fun i => R.rep a i • f i) (a • g) where
  host := h.host.mono fun _ hi => by wt
  on := by have := h.on; wt
  eta := by
    simp only [Sheet.Map.arr_smulT]
    exact h.eta.smul_rep hc a

theorem sca_rep (x : L.BLink) (hc : R.Compatible L.g) (a : K) :
    x.Arr x (fun i => (x.src i).sca (R.rep a i)) (x.tgt.sca a) where
  host := .of_forall fun _ => by wt
  on := by wt
  eta := by
    simp only [Sheet.Map.arr_scaT, x.eta_tgt]
    exact (hc.sca x.g a).congr (x.eta_src.mono fun _ hi => by rw [hi])

variable [V.Linear k] [L.Linear k]

theorem smul {x y : L.BLink} {f g} (h : x.Arr y f g) (a : k) :
    x.Arr y (fun i => a • f i) (a • g) :=
  h.smul_rep (ScalarReps.compatible_const _) a

theorem sca (x : L.BLink) (a : k) :
    x.Arr x (fun i => (x.src i).sca a) (x.tgt.sca a) :=
  sca_rep x (ScalarReps.compatible_const _) a

end BLink.Arr

namespace TLink.Arr

variable [L.FractionLaws] [L.CutLaws]
open Sheet.Ob Sheet.Arr

theorem sca_rep (x : L.TLink) (hc : R.Compatible L.g) (a : K) :
    x.Arr x (fun i => (x.src i).sca (R.rep a i)) (x.tgt.sca a) := by
  refine CutLaws.square (.sca_rep x.num hc a) ?_ (by wt) ?_
  · exact x.frac.host.mono fun i hi =>
      ⟨by wt, by rw [sca_comp _ hi.2.1.tgt, comp_sca _ hi.2.1.src]⟩
  · rw [sca_comp _ x.frac.on.tgt, comp_sca _ x.frac.on.src]

theorem smul_rep [L.ArrowLaws] {x y : L.TLink} {f g} (h : x.Arr y f g)
    (hc : R.Compatible L.g) (a : K) :
    x.Arr y (fun i => R.rep a i • f i) (a • g) := by
  have z := ArrowLaws.comp (sca_rep y hc a) h
  rw [sca_comp _ h.on.tgt] at z
  -- Change representatives using graph uniqueness.
  obtain ⟨g', w⟩ := ArrowLaws.total x y (f := fun i => R.rep a i • f i)
    (h.host.mono fun _ hi => by wt)
  refine ⟨w.host, z.on, ?_⟩
  rw [show (a • g).graph = g'.graph from le_antisymm
    (CutLaws.mono z.graph w.graph (h.host.mono fun _ hi => by rw [sca_comp _ hi.tgt]))
    (CutLaws.mono w.graph z.graph (h.host.mono fun _ hi => by rw [sca_comp _ hi.tgt]))]
  exact w.graph

variable [V.Linear k] [L.Linear k]

theorem smul [L.ArrowLaws] {x y : L.TLink} {f g} (h : x.Arr y f g) (a : k) :
    x.Arr y (fun i => a • f i) (a • g) :=
  h.smul_rep (ScalarReps.compatible_const _) a

theorem sca (x : L.TLink) (a : k) :
    x.Arr x (fun i => (x.src i).sca a) (x.tgt.sca a) :=
  sca_rep x (ScalarReps.compatible_const _) a

end TLink.Arr
end Transport

section Install

variable [∀ i, (W i).Strict] [∀ i, (W i).Linear k] [L.BundleLaws]

theorem integral_sca_rep [V.G.Linear K] {R : ScalarReps U k K}
    (hc : R.Compatible L.g) (a : K) :
    V.Integral 1 1 ((1 : V.G.Ob).sca a) := by
  let f (i : ι) := (1 : (W i).C.Ob).sca (R.rep a i)
  have z := BundleLaws.arr (1 : L.BLink) 1 (f := f)
    (.of_forall fun i => by dsimp [f]; wt)
  refine V.integral V.bundle_one V.bundle_one z.on ?_
  apply z.eta.unique
  simp only [f, Sheet.Map.arr_sca_one]
  exact hc.sca 1 a

theorem integral_sca [V.G.Linear k] [L.Linear k] (a : k) :
    V.Integral 1 1 ((1 : V.G.Ob).sca a) :=
  L.integral_sca_rep (ScalarReps.compatible_const _) a

variable [V.Strict]

variable (k) in
/-- Install at a fixed generic linear structure. -/
@[instance_reducible]
def installLinear [V.G.Linear k] [V.G.Compatible k] [L.Linear k] : V.Linear k :=
  V.linearOfG L.integral_sca

variable (k) in
theorem exists_linear : ∃ _ : V.Linear k, L.Linear k := by
  let := L.g.pushLinear k
  have := L.g.compatible_push k
  have h := L.g.linear_push k
  exact ⟨L.installLinear k, h⟩

theorem exists_extension [V.Linear k] [L.Linear k]
    (R : ScalarReps U k K) :
    ∃ _ : V.Linear K, V.Tower k K ∧ R.Compatible L.g := by
  obtain ⟨lin, hp, h⟩ := R.exists_compatible L.g
  let := V.linearOfG (L.integral_sca_rep h)
  exact ⟨inferInstance, .of_g h.tower, h⟩

end Install

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
