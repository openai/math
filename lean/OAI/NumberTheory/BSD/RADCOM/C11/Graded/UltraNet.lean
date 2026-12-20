module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Phase
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.MatrixChart
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr

/-!
# Limit of matrix column charts

For each phase and column, assume a net in the EI sense.
Matrices have common trace over all phases.

Then the vector-relaxed limit chart exists. At each phase we get
a `FormLimit`. In particular the limit retains laws on PD targets, and
columns (likewise). See the TestLaw API for extending to PSD.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Filter Energy Sheet
open scoped Topology

universe u
variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} {D : Sheet}
  [∀ i, (C i).Length] [∀ i, (C i).Complete] {F : (UP U C).Map D}
variable {P : Type*} {B : Blocks} {v : Dims B}
variable {x : ∀ i, (C i).Ob}


structure UltraNet (l : F.UPLink) (X : D.Ob)
    (d : ∀ i, Chart (x i).columnShell (P → Form v)) : Prop where
  ends : l.Endpoints x X
  laws : ∀ᶠ i in U, ∀ p (T : Form v), T.PD →
    (((d i).phase p).test T).Law ∧ (((d i).phase p).test T).Columns
  trace (p q : P) : ∀ᶠ i in U, ∀ A z, (d i).Reg A z →
    (1 : Form v).dot ((d i).deg A z p) = (1 : Form v).dot ((d i).deg A z q)
  net {m} {a : ∀ i, (x i).Col} {A : X.Col} (ha : l.Col m a A) (p : P) :
    ∃ e E, Deg.EINet U (fun i => ((d i).phase p).lat (a i)) e E

namespace UltraNet
variable {X : D.Ob} {l m : F.UPLink}
variable {d : ∀ i, Chart (x i).columnShell (P → Form v)}
    (h : UltraNet l X d)
variable {a : ∀ i, (x i).Col} {A : X.Col}
include h

theorem matrixNet (ha : l.Col m a A) (p : P) :
    Deg.MatrixNet U (fun i => ((d i).phase p).D (a i)) (fun i => (a i).total) where
  host := h.laws.mono fun _ hi _ hz => (hi p 1 Form.pd_one).1.le hz
  eiNet := h.net ha p

variable [F.PP] [D.Length] [D.Complete] [F.LengthPreserving]


theorem phaseBound (ha : l.Col m a A) :
    Deg.PhaseBound U (fun i => (d i).D (a i)) where
  bdd p := (h.matrixNet ha p).bdd ha.ends
  trace p q := (h.trace p q).mono fun _ hi _ hz => hi _ _ hz

theorem finite_limit (ha : l.Col m a A) (p : P)
    {xs : ∀ i, (C i).Cut} (ev : ∀ᶠ i in U, (d i).Reg (a i) (xs i))
    (hl : ∃ c, ∀ᶠ i in U, c ≤ (1 : Form v).dot ((d i).deg (a i) (xs i) p)) :
    ∃ t, Tendsto (fun i => (d i).deg (a i) (xs i)) U (𝓝 t) :=
  (h.phaseBound ha).finite_limit p ev hl

section consequences
variable {c : Chart X.columnShell (P → Form v)}
    (hc : UltraLink l d c)
include hc

theorem phase (p : P) :
    UltraLink l (fun i => (d i).phase p) (c.phase p) :=
  ⟨hc.src,hc.tgt,fun ha => (hc.relax ha).phase (h.phaseBound ha) p⟩

theorem formLimit (p : P) :
    (c.phase p).FormLimit (fun i => (d i).phase p) l.colLinks :=
  (h.phase hc p).formLimit fun _ _ _ ha => h.matrixNet ha p

theorem testPD (p : P) {T : Form v} (hp : T.PD) :
    ((c.phase p).test T).Relax (fun i => ((d i).phase p).test T) l.colLinks :=
  (h.formLimit hc p).testPD tendsto_const_nhds hp
    (h.laws.mono fun _ hi => (hi p T hp).1)


theorem lawPD (p : P) {T : Form v} (hp : T.PD) :
    ((c.phase p).test T).Law :=
  (h.testPD hc p hp).law

theorem columnsPD (p : P) {T : Form v} (hp : T.PD) :
    ((c.phase p).test T).Columns :=
  (h.testPD hc p hp).columns (h.laws.mono fun _ hi => (hi p T hp).2)

theorem nonneg [Nonempty P] (ha : l.Col m a A)
    {xs y} (hy : m.Cut xs y)
    (ev : ∀ᶠ i in U, (d i).Reg (a i) (xs i) ∧ 0 ≤ (d i).deg (a i) (xs i)) :
    c.Reg A y ∧ 0 ≤ c.deg A y := by
  let p : P := Classical.ofNonempty
  obtain ⟨t,ht⟩ := h.finite_limit ha p (ev.mono fun _ hi => hi.1)
    ⟨0,ev.mono fun _ hi => Form.dot_nonneg zero_le_one (hi.2 p)⟩
  obtain ⟨r,le⟩ := (hc.relax ha).lower hy (ev.mono fun _ hi => hi.1) ht
  exact ⟨r,(ge_of_tendsto ht (ev.mono fun _ hi => hi.2)).trans le⟩

end consequences


variable [Nonempty P] {n : F.UPLink} {b : ∀ i, (x i).Col}

omit [D.Length] [D.Complete] [F.LengthPreserving] in
private theorem attainable_subset (ha : l.Col m a A) (hb : l.Col n b A) (y) :
    Deg.attainable U m.Cut (fun i => (d i).D (a i)) y ⊆
      Deg.attainable U n.Cut (fun i => (d i).D (b i)) y := by
  obtain ⟨ea,ha⟩ := ha
  obtain ⟨eb,hb⟩ := hb
  rintro t ⟨xs,hr,ev,lim⟩
  have hr' := (ha.compare hb).map hr
  rw [Ob.map_id, inf_eq_left.mpr (ha.ends.le_full hr)] at hr'
  refine ⟨_,hr',?_,lim.congr' ?_⟩
  · filter_upwards [h.laws,ev] with i hi he
    obtain ⟨hl,hc⟩ := hi Classical.ofNonempty _ Form.pd_one
    exact (hc.isom_compare hl _ _ _ _).toRational.map hl he
  · filter_upwards [h.laws,ev] with i hi he
    funext p
    symm
    apply le_antisymm <;> apply Deg.le_of_pd_tests <;> intro T hp
    · exact ((hi p T hp).2.isom_compare (hi p T hp).1 _ _ _ _).deg_map (hi p T hp).1 he |>.le
    · exact ((hi p T hp).2.isom_compare (hi p T hp).1 _ _ _ _).deg_map (hi p T hp).1 he |>.ge


variable [FreeUl U] [Deg.MatrixLimitService.{u}]

private theorem exists_degree (A : X.Col) :
    ∃ c, ∀ ⦃m⦄ ⦃a : ∀ i, (x i).Col⦄, l.Col m a A →
      Deg.VRelax U m.Cut (fun i => (d i).D (a i)) c := by
  obtain ⟨n,hn⟩ := h.ends.exists_col A
  obtain ⟨c,hc⟩ := (h.phaseBound hn).exists_vRelax
    (fun p => (h.matrixNet hn p).exists_relax hn.ends)
  exact ⟨_,fun _ _ ha => hc.of_attainable fun y => Set.Subset.antisymm
    (h.attainable_subset ha hn y) (h.attainable_subset hn ha y)⟩

theorem exists_ultraLink :
    ∃ c : Chart X.columnShell (P → Form v), UltraLink l d c := by
  choose c hc using h.exists_degree
  exact ⟨⟨c⟩,h.ends.src,h.ends.tgt,fun ha => hc _ ha⟩

end UltraNet
end OAI.NumberTheory.BSD.RADCOM.Chart
