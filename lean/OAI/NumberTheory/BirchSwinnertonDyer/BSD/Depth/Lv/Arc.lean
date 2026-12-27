module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Focus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Substitute

/-! # Compatibility with analytic disk actions

The local series action agrees with the action via arcs, whenever
an arc has matching Taylor series. In particular, for substitution
from entire series we recover the same analytic germ morphism as
given by the substitution in PV.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv

open _root_.CategoryTheory CategoryTheory BSD.P3 Vol Germ Precision TopologicalSpace Filter

variable {S : Probe} [S.Saturated] (i : Index) {D : Disk} {U : Opens ℂ}
  (hD : D.set ⊆ U)

theorem arc (hD : D.set ⊆ U) {A B : ArcCat U S} (f : A ⟶ B)
    (k : LSeries.of (r := D.r) A.base ⟶ LSeries.of B.base)
    (he : k.series = f.raw ⟨D.c,hD D.center_mem⟩) :
    (reader i D).map k = (PV.sheaf i D hD).map f := by
  change Read.act i ((lock _ _).map k) = _
  apply Read.ext
  obtain ⟨r,hr,hU⟩ := ArcCat.enlarge_radius hD
  filter_upwards [Read.radius.eventually (ge_mem_nhds hr), Read.center,
    Read.always ((lock _ _).map k)] with P hp c a
  have j : P.val.disk.set ⊆ U := by
    rw [Disk.set,c]
    exact (Metric.closedBall_subset_closedBall hp).trans hU
  have eq : scale (P.val.disk.r:ℂ) k.series = (ArcCat.expands _ j).map f := by
    ext n : 1
    rw [ArcCat.expands_apply,scale_apply,he]
    congr 3
    exact c.symm
  have e : Read.test i _ a = (PV.chart i _ j).map f := by
    unfold Read.test
    rw [PV.chart_map]
    exact asMap_congr (fun _ => by rw [Lens.on,lock_series,eq,PV.aj])
  erw [Read.ι_act _ _ _ c a, PV.ι_sheaf _ _ _ j, e]
  rfl

variable {A B : Entire (Ban ℂ S)}

theorem arcSelf (f : A ⟶ B) :
    (reader i D).map (((Hol.self D).cone _).map f) = (O i D).map f := by
  have hD : D.set ⊆ (⊤ : Opens ℂ) := fun _ _ => trivial
  exact (arc i hD ((ArcCat.ofEntire ⊤).map f) _ (Hol.focus_self f.isEntire)).trans
    (PV.sheaf_ofEntire i hD f)

variable {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U)

def Hol.sub (hD : D.set ⊆ U) (hg : AnalyticOnNhd ℂ g U) : Hol D :=
  ⟨g,hg.mono hD⟩

theorem focus_sub (f : A ⟶ B) :
    (Hol.sub hD hg).focus f.series =
      ((ArcCat.pull hg).map ((ArcCat.ofEntire ⊤).map f)).raw ⟨D.c,hD D.center_mem⟩ := by
  exact (Hol.sub hD hg).focus_eq _

theorem arcSub (f : A ⟶ B) :
    (reader i D).map (((Hol.sub hD hg).cone _).map f) =
      (PV.sheaf i D hD).map ((ArcCat.pull hg).map ((ArcCat.ofEntire ⊤).map f)) :=
  arc i hD _ _ (focus_sub hD hg f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv
