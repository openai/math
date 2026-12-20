module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Route
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Net
import OAI.NumberTheory.BSD.RADCOM.C11.Guarding.HBounds
import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.ScalarLimit
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.UltraPD
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.Pressure.Host

/-!
# Admissibility of limit realization modes

At any column link and modes, the stage horizontal degrees enjoy
bounded energy by comparison. Thus we have slope law convergence
(and UI); in particular get letter realizations on limit.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

theorem Coh.Form.slope_lat {D : Coh} [D.Metric] {A : D.C.Ob}
    {X : D.G.Ob} (h : D.Form A X) :
    ((D.D A).comap (Subtype.val : X.Lat → _)).slope = D.slope A := by
  obtain ⟨h, rfl⟩ := h
  exact Deg.slope_comap_Iic (fun _ => h.fullOn.le) (fun _ => rfl)

namespace C11.Build.Route
open Sheet Diag Filter Topology

variable [UPTheory]
  {W T D D' : Coh} [W.Here] [T.Here] [D.Here] [D'.Here]
  [D.G.Linear KB] [D'.G.Linear KB] [D'.G.Linear ℂ]
  {ι : Type 1} {U : Ultrafilter ι} {u : Ultrafilter ℕ}
variable {β : Beta} {G : QGroup} {F : W.Strong T}
  {L : Joint U T D} {M : Joint u D D'}
  (b : Route β G F L M)

namespace Pair
variable {b} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (c : b.Pair I)
variable (m : I → WaveMode G (ℕ × ι) PProbe)

omit [DecidableEq I] [Nonempty I] in
theorem form (i) : D.Form (c.obj m i) (c.a i).total :=
  (b.sim i).valid.form_amp ..

omit [DecidableEq I] [Nonempty I] in
theorem base_stage : ∀ᶠ i in u, (c.hor m i).EBase :=
  .of_forall fun i => (c.form m i).eBaseLat

theorem ver_net : Deg.ENet u (c.d m) := by
  rw [← funext (c.matrix_test m)]
  exact (c.limit m).net.test (c.tendsto_test m) (c.test_nonneg m)

theorem hor_net : Deg.ENet u (c.hor m) :=
  (c.ver_net m).compare (c.base_stage m) β.pos (c.tendsto_corr m)
    (.of_forall fun i => (c.vis_stage i).2) (.of_forall (c.cmp_stage m))

theorem adm [FreeUl u] : Coh.Adm u (fun _ => D) (c.obj m) where
  bundle := .of_forall fun i => (c.form m i).bundle
  ui := (SLaw.UI.of_tendsto ((c.hor_net m).limit c.cone).flow.tendsto_slope).congr
    (.of_forall fun i => (c.form m i).slope_lat)

end Pair

theorem adm [FreeUl u] (m : WaveMode G (ℕ × ι) PProbe) :
    Coh.Adm u (fun _ => D) (fun i => (b.r i).obj (m.comp (Prod.mk i))) := by
  have eq (i) : b.unitPair.obj (fun _ => m) i = (b.r i).obj (m.comp (Prod.mk i)) :=
    ((b.sim i).valid.ampObj_oneCol _).trans ((b.r i).wordObj_unary _ ())
  rw [← funext eq]
  exact b.unitPair.adm _

variable {N : Joint (jointU u U) T D'}
  {ν : Coh.Limit.Flatten Prod.mk (fun _ => T) (fun _ => L) M N}

structure Landing (ν : Coh.Limit.Flatten Prod.mk (fun _ => T) (fun _ => L) M N) where
  r : Realize G F N PProbe
  valid : r.Valid b.l.tgt
  flat : Realize.Flat ν b.r b.l r

variable (ν)

theorem exists_landing [FreeUl u] [Pack.Flat.Intro F (fun _ => L) M N] :
    Nonempty (b.Landing ν) := by
  have hv : ∀ᶠ i in u, (b.r i).Valid (b.l.src i) := by
    rw [b.ver.src]
    exact .of_forall fun i => (b.sim i).valid
  obtain ⟨r, h, hh⟩ := Realize.exists_flat ν b.r b.l hv b.adm
  exact ⟨⟨r,h,hh⟩⟩

end C11.Build.Route
end OAI.NumberTheory.BSD.RADCOM
