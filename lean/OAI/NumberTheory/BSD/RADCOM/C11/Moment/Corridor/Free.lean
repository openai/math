module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.StageModify
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Keep
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# The joint chart on subquotients

Here we collect consequences of relaxations and degree comparison in
the free completion (which also contains the old frames).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor
open Sheet Energy Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {u : Ultrafilter ℕ} [UPTheory]
  {C D : Sheet} [C.Length] [C.Complete] {F : (UP u (fun _ => C)).Map D}
  {r : Corridor F v}

abbrev Joint.frame (a : r.Joint) : r.shell.Free := r.shell.embed a

variable [D.Length] [D.Complete] [F.PP]

namespace Limit
variable (w : r.Limit)

abbrev d (a : r.Joint) := w.c.free.D a.frame

variable [D.Ab] [F.LengthPreserving] [Chart.FreeTheory]

theorem freeLaw (X : Form v) (hX : 0 ≤ X) : (w.c.free.test X).Law :=
  (w.echoFree X hX).law'

theorem ok (a : r.Joint) : (r.shell.free w.c.Reg).Ok a.frame :=
  (Chart.FreeTheory.embed_ok (w.law 0 le_rfl)).mp trivial

theorem testSame (a : r.Joint) (X : Form v) (hX : 0 ≤ X) :
    ((w.d a).test X).Same ((w.c.D a).test X) := by
  change ((w.c.free.test X).D _).Same _
  rw [Chart.test, Chart.map_free _ _ (map_sub _)]
  exact Chart.FreeTheory.embed_same (w.law _ hX) a

theorem same (a : r.Joint) : (w.d a).Same (w.c.D a) where
  iff := (w.testSame a 0 le_rfl).iff
  eq hx := Form.ext_dot_pd fun _ hX => (w.testSame a _ hX.nonneg).eq hx

theorem total_d (a : r.Joint) : (w.d a).deg a.obj.full = 0 :=
  ((w.same a).eq ((w.freeLaw 0 le_rfl).full (w.ok a))).trans (w.total a)

theorem relax_d (a : r.Joint) {X} (hX : X.PD) :
    Deg.Relax u a.m.Cut (fun i => (a.A i).D.test X) ((w.d a).test X) :=
  ((w.relax hX).relax a.links).congr (.of_forall fun _ => Deg.Same.refl _)
    (w.testSame a _ hX.nonneg).symm

theorem ei_d (a : r.Joint) {e E} (he : Deg.EINet u (fun i => (a.A i).lat) e E) :
    Deg.EILimit a.ends.rankCone (fun i => (a.A i).lat)
      (w.c.free.lat a.frame) e E :=
  ⟨he, vrelax_transfer (w.formLimit.vRelax_lat a.links) (fun _ => Deg.Same.refl _)
    ((w.same a).symm.comap _)⟩

theorem lit (a : r.Joint) {xs : ℕ → C.Cut} {x : D.Cut}
    (hr : a.m.Cut xs x) (h : ∀ i, Lit (a.A i).D (xs i)) : Lit (w.d a) x := by
  have aux (X : Form v) (hX : X.PD) :=
    (w.relax_d a hX).lower_bound hr (.of_forall fun i => (h i X hX.nonneg).1)
      tendsto_const_nhds (.of_forall fun i => (h i X hX.nonneg).2)
  have hx : 0 ≤ (w.d a).deg x := Form.le_of_dot_pd fun X hX => by
    rw [map_zero]
    exact (aux X hX).2
  exact fun _ hX => ⟨(aux _ Form.pd_one).1, Form.dot_nonneg hX hx⟩

theorem lit_plus (a b : r.Joint) {xs : ℕ → C.Cut} {x : D.Cut}
    (hr : (a.m.plus b.m).Cut xs x)
    (h : ∀ i, Lit ((a.A i).plus (b.A i)).D (xs i)) :
    Lit (w.c.free.D (a.frame.plus b.frame)) x := by
  rw [Joint.frame, Joint.frame, ← Shell.embed_plus]
  exact w.lit (a.plus b) hr h

end Limit
end OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor
