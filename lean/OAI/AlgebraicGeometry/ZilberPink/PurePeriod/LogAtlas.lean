module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ConnectionDescent
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Atlas
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Moderate
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Transversality
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.AdaptedDescent

/-!
# Atlas
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}
namespace SNCModel
variable {C : SNCModel V} {N : ℕ} {x : C.T} {d : s.D} {i : C.ι}
variable {I : Type} [Fintype I] {z : C.T → I → ℂ} {b : Finset I} {δ : CDer}
variable [QForm V.X] [QForm C.T] {e : C.T → Mat s.n}

-- As in GoodChart.through
omit [QForm V.X] in
lemma QChart.through (h : C.QChart z b x) :
    ∃ a, C.QChart z a x ∧ ∀ i ∈ a, z x i = 0 := by
  classical
  let a := b.filter (fun i => z x i = 0)
  have m (i) : i ∈ a ↔ i ∈ b ∧ z x i = 0 := Finset.mem_filter
  have ev : ∀ᶠ y in qnhds x, ∀ i ∈ b, i ∉ a → z y i ≠ 0 := by
    simp only [eventually_all]
    exact fun i hi hn => (h.qmorphAt.apply i).tendsto.eventually
      (zc_singleton.compl.mem_qnhds (defined_singleton.mpr (show QPt (0 : ℂ) by intro; simp)).compl
        (fun he => hn ((m i).mpr ⟨hi,he⟩)))
  refine ⟨a, ⟨h.qmorphAt,?_⟩,fun i hi => ((m i).mp hi).2⟩
  filter_upwards [h.eventually_chart,qev ev] with y hy e
  refine ⟨hy.coord,?_⟩
  filter_upwards [hy.mem,e.filter_mono znhds_le_qnhds] with z hz he
  exact hz.trans ⟨fun hh i hi => hh i ((m i).mp hi).1,
    fun hh i hi => if ha : i ∈ a then hh i ha else he i hi ha⟩

lemma AlgebraicSNCModel.page (G : C.AlgebraicSNCModel) (P : FormEmbedding V) (x : C.T) :
    ∃ b : Page C, x ∈ b.U ∧ (∀ i ∈ b.b, b.z x i = 0) ∧
      ∃ e, b.e = C.mark e ∧ ∀ y ∈ b.U, C.QF e y := by
  classical
  obtain ⟨I,_,z,_,hz⟩ := G.snc x
  obtain ⟨b,hz,zx⟩ := hz.through
  obtain ⟨p,e,a⟩ := G.adapt P x
  obtain ⟨i,hi⟩ := C.projModel.some x
  obtain ⟨U,h,o,d,xU⟩ := mem_qnhds.mp (hz.eventually.and ((G.ev_v hi).and a))
  have q {y} (m : y ∈ U) := (h m).1
  have f {y} (m : y ∈ U) := (h m).2.2.1
  have flag {y} (m : C.p y ∈ U) := push_mark (h m).2.2.2
  refine ⟨{
    U, I, z, b
    zo := o
    defined := d
    chart m := (q m).chart
    qz m := (q m).qmorphAt
    e := C.mark e
    hol m := (f m).af.frame.mark_hol.lit_entry
    unit m := (f m).af.frame.mark_unit
    eqvt _ _ hg := C.mark_smul _ hg _
    grade := p
    flag m := (flag m).symm
    P := fun y => C.gram y (e y)
    qP m := (f m).gram.entry
    nondeg m := C.gram_unit (f m).unit
    pairing _ := C.gram_mark e _
    A := C.conn z b e
    qA m j := ((f m).conn (q m) j).entry
    conn c hc m := (f m).af.frame.curve (q m).chart.sncChart hc
    griff m := (f m).af.griff (q m).chart
      (((C.tendsto_above _).eventually (o.isOpen.mem_nhds m)).mono fun _ my => flag my)
    nil m v hv := (f m).af.frame.nil (q m).chart.sncChart v
      (fun j hj => by rw [spoke,ite_eq_left (hv j hj).1,(hv j hj).2])
    moderate := moderate G.bright o ⟨i,fun _ m => (h m).2.1⟩ (fun _ m => (f m).af)
    },xU,zx,e,rfl,fun _ m => f m⟩

lemma AlgebraicSNCModel.atlas (G : C.AlgebraicSNCModel) (P : FormEmbedding V) : Nonempty (Atlas V) := by
  choose page through zeros ok using G.page P
  refine ⟨{ C, page, through, zeros, rational := G.toRational, compat := ?_ }⟩
  intro x y
  obtain ⟨e,me,he⟩ := ok x
  obtain ⟨f,mf,hf⟩ := ok y
  refine ⟨fun z => (e z)⁻¹ * f z,fun z m =>
    ⟨(mat_inv_unit (he z m.1).unit).mul (hf z m.2).unit,
      ((he z m.1).ratio (hf z m.2)).entry⟩, fun d m => ?_⟩
  rw [me,mf,mark,mul_assoc,mir (he _ m.1).unit,mark]

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
