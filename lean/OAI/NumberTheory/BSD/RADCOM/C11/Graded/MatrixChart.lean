module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Relax
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColOver
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.MatrixNet
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Test
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word

/-!
# Matrix limit charts, and column link families
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Filter Energy Sheet
open scoped Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} {D : Sheet} [∀ i, (C i).Length] {F : (UP U C).Map D}

section cols
variable {x : ∀ i, (C i).Ob} {X : D.Ob}

namespace Sheet.Map.UPLink

abbrev colLinks (l : F.UPLink) :
    X.columnShell.Links (fun i => (x i).columnShell) F :=
  fun A a m => l.Col m a A

theorem Endpoints.linked {l : F.UPLink} (h : l.Endpoints x X) :
    Shell.Linked (l.colLinks (x := x) (X := X)) where
  ok _ := trivial
  ev _ := .of_forall fun _ => trivial
  src h := h.ends.src
  tgt h := h.ends.tgt
  exists_link {A} _ := ⟨_, h.exists_col A⟩
  plus := Col.plus

end Sheet.Map.UPLink


theorem Chart.Relax.columns [F.PP] {l : F.UPLink}
    {c : Chart X.columnShell ℝ} {d : ∀ i, Chart (x i).columnShell ℝ}
    (h : c.Relax d l.colLinks) (hd : ∀ᶠ i in U, (d i).Columns) :
    c.Columns where
  inc A j := by
    obtain ⟨_,m,e,he⟩ := h.exists_link A.ok
    exact h.integral he.base.col_one he.col (he.inc j) (hd.mono fun _ hi => hi.inc _ _)
  pr A j := by
    obtain ⟨_,m,e,he⟩ := h.exists_link A.ok
    exact h.integral he.col he.base.col_one (he.pr j) (hd.mono fun _ hi => hi.pr _ _)

end cols

variable {S : ∀ i, Shell (C i)} {T : Shell D} {L : T.Links S F}

theorem Shell.Linked.ends (h : Shell.Linked L) {m A a} (ha : L A a m) :
    m.Endpoints (fun i => (S i).η (a i)) (T.η A) :=
  ⟨h.src ha,h.tgt ha⟩

namespace Chart
variable [∀ i, (C i).Complete] [F.PP]
variable {B : Blocks} {v : Dims B}

structure FormLimit (c : Chart T (Form v))
    (d : ∀ i, Chart (S i) (Form v)) (L : T.Links S F) : Prop extends Shell.Linked L where
  ok_of_reg {A x} : c.Reg A x → T.Ok A
  net {m A a} : L A a m →
    Deg.MatrixNet U (fun i => (d i).D (a i)) (fun i => (S i).η (a i))
  relax {m A a} : L A a m →
    Deg.VRelax U m.Cut (fun i => (d i).D (a i)) (c.D A)

namespace FormLimit
variable [D.Length] [D.Complete] [F.LengthPreserving]
variable {c : Chart T (Form v)} {d : ∀ i, Chart (S i) (Form v)}
    (h : c.FormLimit d L)
variable {m : F.UPLink} {A a} (ha : L A a m)
include h

theorem bdd (ha : L A a m) : Deg.VRelaxBdd U (fun i => (d i).D (a i)) :=
  (h.net ha).bdd (h.ends ha)

theorem recover_bot (ha : L A a m) :
    Deg.VRecover U m.Cut (fun i => (d i).D (a i)) (c.D A) ⊥ ⊥ :=
  (h.net ha).recover_bot (h.ends ha) (h.relax ha)

theorem recover_full (ha : L A a m) :
    Deg.VRecover U m.Cut (fun i => (d i).D (a i)) (c.D A)
      (fun i => ((S i).η (a i)).full) (T.η A).full :=
  (h.net ha).recover_full (h.ends ha) (h.relax ha)

theorem tendsto_d (ha : L A a m) :
    Tendsto (fun i => (d i).d (a i)) U (𝓝 (c.d A)) :=
  (h.recover_full ha).lim


theorem testPD {x : ι → Form v} {X}
    (hx : Tendsto x U (𝓝 X)) (hp : X.PD)
    (hd : ∀ᶠ i in U, ((d i).test (x i)).Law) :
    (c.test X).Relax (fun i => (d i).test (x i)) L where
  toLinked := h.toLinked
  laws := hd
  ok_of_reg := h.ok_of_reg
  relax ha := (h.relax ha).testPD (h.bdd ha) hx hp
  recover_bot ha := (h.recover_bot ha).test hx
  recover_full ha := (h.recover_full ha).test hx

theorem vRelax_lat (ha : L A a m) :
    Deg.VRelax U (h.ends ha).rankCone.Rep (fun i => (d i).lat (a i)) (c.lat A) :=
  (h.ends ha).vRelax_rankCone (h.relax ha)

theorem eiLimit (ha : L A a m) {e E}
    (hn : Deg.EINet U (fun i => (d i).lat (a i)) e E) :
    Deg.EILimit (h.ends ha).rankCone (fun i => (d i).lat (a i)) (c.lat A) e E :=
  ⟨hn, h.vRelax_lat ha⟩

end FormLimit

section cols
variable {x : ∀ i, (C i).Ob} {X : D.Ob} {l : F.UPLink}
variable {c : Chart X.columnShell (Form v)} {d : ∀ i, Chart (x i).columnShell (Form v)}

theorem UltraLink.formLimit (h : UltraLink l d c)
    (hn : ∀ ⦃m a A⦄, l.Col m (a : ∀ i, (x i).Col) (A : X.Col) →
      Deg.MatrixNet U (fun i => (d i).D (a i)) (fun i => (a i).total)) :
    c.FormLimit d l.colLinks where
  toLinked := Map.UPLink.Endpoints.linked ⟨h.src,h.tgt⟩
  ok_of_reg _ := trivial
  net ha := hn ha
  relax := h.relax

end cols

section cols
variable {V : Type*} [TopologicalSpace V] [PartialOrder V]
variable [D.Length] [D.Complete] [F.LengthPreserving]
variable {x : ∀ i, (C i).Ob} {X : D.Ob} {l : F.UPLink}

omit [∀ i, (C i).Complete] in
theorem UltraLink.vRelax_lat {d : ∀ i, Chart (x i).columnShell V}
    {c : Chart X.columnShell V} (h : UltraLink l d c)
    {m} {a : ∀ i, (x i).Col} {A : X.Col} (ha : l.Col m a A) :
    Deg.VRelax U ha.ends.rankCone.Rep (fun i => (d i).lat (a i)) (c.lat A) :=
  ha.ends.vRelax_rankCone (h.relax ha)

end cols

end Chart
end OAI.NumberTheory.BSD.RADCOM
