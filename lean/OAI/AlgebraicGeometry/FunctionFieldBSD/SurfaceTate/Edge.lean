module

import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Family
import OAI.NumberTheory.Transcendence.Deep.Et.SchPairLES
import OAI.NumberTheory.Transcendence.MixedTate.Andre.Edge
import OAI.NumberTheory.Transcendence.Deep.Et.Detect

/-!
# Edge surjection: lower cohomology supported on a point
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence


open Function Et CxSh

variable {S : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K]
  (u : Sp K ⟶ S) [IsClosedImmersion u] [EtIntegralBC.{1}]


lemma supported (X : CxSh.{_,1} (EtSite S)) (h : X.BoundedBelow)
    (sup : ∀ x, x.center ∉ Set.range u → (X.stalk x).Acyclic)
    (j : ℤ) (van : ∀ x, Subsingleton ((X.stalk x).H j)) :
    Subsingleton (X.Rsections.H j) := by
  let Y := (EtSite.map u).pullCx X
  have b : Y.BoundedBelow := h.imp fun _ h x => h _
  have e := Arrow.rg_qiso_of_closed_support u
    ((EtSite.map u).pullCxArrow X) rfl b (fun _ => Cx.Hom.qiso_id) sup
  let y := Scheme.GeomPt.of (𝟙 (Sp K))
  have : Subsingleton ((Y.stalk y).H j) := van _
  have := (Y.augment_qiso b y j).surjective.subsingleton
  have : Subsingleton (Y.Rsections.H j) :=
    (Y.god.globalEval_qiso (p := y) (isStrictCenter_field _).etCenter j).injective.subsingleton
  exact (e j).injective.subsingleton

lemma edge_surj (X : CxSh.{_,1} (EtSite S)) (h : X.BoundedBelow) (i : ℤ)
    (sup : ∀ x, x.center ∉ Set.range u → (X.stalk x).IsHGE i) :
    Function.Surjective (X.edge i) := by
  have z := supported u _ ((X.truncGEKer i).boundedBelow_cx h)
    (fun x hx => ((X.stalk x).truncGEKer i).shortExact.qiso_g_iff.mp
      (Cx.truncGE.qiso_iff.mpr (sup x hx)))
    (i+1) (fun x => truncGEKer.isHLE (sub_add_cancel i 1) x _ (by omega))
  intro s
  let f : X.Hom (X.truncGE i) := (X.truncGEKer i).π
  obtain ⟨b,hb⟩ := truncGE.isGE.H.bijective_edge.surjective
    ((f.H i).onSection (.const _ Unit) s)
  obtain ⟨a,rfl⟩ := ((X.truncGEKer i).shortExact.rg.exact_right rfl b).mp
    (Subsingleton.elim ..)
  exact ⟨a,(f.H i).onSection_injective_over (.const _ Unit) (fun _ _ => (Cx.truncGE.H_bijective le_rfl).1)
    ((f.edgeOn _ a).symm.trans hb)⟩

public lemma Family.germ_exists (A : Family S) (n : ℕ) (i : ℤ)
    (sup : ∀ x, x.center ∉ Set.range u → ((A.R n).stalk x).IsHGE i)
    (s : (A.R' n i).Sections) :
    ∃ v, ∀ x, A.germ n i x v = s x () := by
  obtain ⟨b,rfl⟩ := edge_surj u (A.R n) ((A.boundedBelow n).Rpush _) i sup s
  obtain ⟨v,rfl⟩ := ((EtSite.map A.p).leray_qiso (A.boundedBelow n) i).surjective b
  refine ⟨v, fun x => ?_⟩
  rw [Family.germ, Geom.toStalk, Geom.pushToStalk, Geom.leray,
    Cx.Hom.comp_H, Cx.Hom.comp_H]
  exact ((A.R n).coEdge_H_into (.const _ Unit) x () _).symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate
