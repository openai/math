module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Sea
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.CellTrace
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.SeriesCompare

/-!
# Upgrading a compact model to the full-series canonical pack

The geometric objects in Sel.CoeffG use the constant extension of the
arithmetic local field as local terms. Upgrade to the full Laurent
series field; our boundary comparison supplies the quasi-isomorphism.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence Function _root_.AlgebraicGeometry CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

lemma Pocket.Arrow.pull_L {S : Site} {T : Bool → Site} {S' : Site} {T' : Bool → Site}
    {F : Pocket S T} {F' : Pocket S' T'} (i : F.Arrow F') {r r'}
    (h : F.Pulling r) (h' : F'.Pulling r') (hi : i.U.IsPull) (v : Bool) :
    (i.L v).IsPull := by
  apply AbSh.Arrow.IsPull.of_comp (u := F.res v) (h.bijective v)
  rw [← i.res]
  exact AbSh.Arrow.IsPull.comp (h'.bijective v) hi

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open Sel La Sea

variable {p : ℕ} [Fact p.Prime]

abbrev periodic (p : ℕ) [Fact p.Prime] (v : Bool) :=
  EtSite.map (Sp.map (ιg (p := p) v))

abbrev enlarge (p : ℕ) [Fact p.Prime] :=
  EtSite.map (Sp.map (lg p).subtype)

lemma enlarge_rim (v : Bool) :
    (periodic p v).comp (enlarge p) = (C p).rim v := by
  rw [periodic, enlarge, ← EtSite.map_comp, ← Sp.map_comp]
  rfl


lemma pull_single {S T : Site} {A : AbSh S} {B : AbSh T}
    {i : A.Arrow B} (h : i.IsPull) (n : ℤ) :
    (i.single n).IsPull :=
  fun t j => ⟨Cx.single.map_f_injective n j _ (h t).1, Cx.single.map_f_surjective n j _ (h t).2⟩

theorem CompactModel.upgrade [EtLocalBC.{1}]
    {A : SystemCoeff p} {B : CoeffG p} {F i} (m : CompactModel A B F i) :
    ∃ e : B.Arrow (sea A),
      e.U.base = Geom.id _ ∧ e.U.comp i = unit A ∧ (∀ v, (e.L v).base = enlarge p) ∧
      e.comp F = (act (φk p) A).comp e ∧ e.C.Qiso := by
  have h : B.Pulling (periodic p) := m.pulling
  have hi : i.IsPull := m.pull
  obtain ⟨e,he,ht⟩ := i.exists_over hi (.id _) (unit A) (by rw [Geom.comp_id,m.base]; rfl)
  obtain ⟨w, rfl, hw⟩ := h.arrow_exists (M := sea A) e (fun _ => enlarge p)
    (fun v => by rw [he,Geom.id_comp, enlarge_rim]; rfl)
  have hu : w.U.IsPull := hi.of_comp (by rw [ht]; exact (down p).isPull_pullAbArrow A)
  refine ⟨w, he, ht, hw, h.arrow_ext ?_ (fun v => ?_), ?_⟩

  · change w.U.comp F.U = (actBase _ _).comp w.U
    apply hi.cancel
    · rw [AbSh.Arrow.comp_base, AbSh.Arrow.comp_base, he, m.baseF, Geom.comp_id, Geom.id_comp]
      rfl
    · rw [AbSh.Arrow.comp_assoc, AbSh.Arrow.comp_assoc, m.comp, ht, act_unit]
  · rw [Pocket.Arrow.comp_L, Pocket.Arrow.comp_L, AbSh.Arrow.comp_base, AbSh.Arrow.comp_base,
      hw, m.baseL, act_rim, enlarge, Shore.spin, ← EtSite.map_comp, ← EtSite.map_comp,
      ← Sp.map_comp, ← Sp.map_comp]
    rfl
  · refine Cx.fiber.qiso_map w.bank.square ?_ (Cx.pi.qiso_map fun v => ?_)
    · exact Geom.Compare.id.arrow (w.U.single 0) he (pull_single hu _)
    · have := w.pull_L h (pack_pulling _ _) hu v
      exact (compare_Lg (AbSh.single.boundedBelow _ _)).arrow ((w.L v).single 0) (hw v)
        (pull_single this _)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
