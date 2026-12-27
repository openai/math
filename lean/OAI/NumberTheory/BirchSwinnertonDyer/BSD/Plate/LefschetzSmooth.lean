module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.CacheBetti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Silent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Smooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothTrace

/-!
# Cube periods of a smooth form vanishing along faces
-/

@[expose] public section


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.DCube

open CategoryTheory Function Set _root_.Topology Topology Filter TopologicalSpace

variable {I : Type} (P : DCube StageCat I)

abbrev base := (P.X ∅).stage
abbrev side (i : I) := (P.X {i}).stage

abbrev edge (i : I) : P.X {i} ⟶ P.X ∅ := P.face (Finset.empty_subset _)

/-- Pullback along each face is zero. -/
def Vanishes (a : P.base.Form) : Prop :=
  ∀ i, (P.side i).pull P.base (P.edge i) a = 0

theorem vanishes_of_supp {U : Set (P.X ∅)} (h : (P.map StageCat.space).Off U)
    {a : P.base.Form} (s : P.base.supp a ⊆ U) : P.Vanishes a := by
  intro i
  funext x
  apply (P.side i).eq_zero_of_notMem_supp
  intro hx
  exact (h _).mp (s ((P.side i).supp_pull P.base (P.edge i).continuous a hx)) i ⟨x,rfl⟩

theorem vanishes_iff [LinearOrder I] {a : P.base.dR} :
    P.Vanishes a.val ↔ P.FacesZero Glob a := by
  refine forall_congr' (fun i => ?_)
  change _ ↔ Glob.pull (P.face (Finset.empty_subset (insert i ∅))) a = 0
  rw [show (insert i ∅ : Finset I) = {i} by simp]
  symm; exact Subtype.ext_iff

theorem vanishes_of_silent {U : Set (P.X ∅)} (h : (P.map StageCat.space).Off U)
    {a} (s : P.base.Silent Uᶜ a) : P.Vanishes a :=
  fun i => s.pull_zero (P.edge i).smooth (fun x m => (h _).mp m i ⟨x,rfl⟩)

section

variable [LinearOrder I] [Finite I]

/-- Period of a first-component smooth form. -/
def seedPeriod (a : P.base.dR) (da : P.base.dR.Cycle a) (va : P.Vanishes a.val) :
    (P.dia.map StageCat.space).B ℂ :=
  P.dia.globPer ((P.dia.eval Glob).cl _ (P.cycle_seed Glob (P.vanishes_iff.mp va) da))

variable {a b : P.base.dR} (da : P.base.dR.Cycle a) (va : P.Vanishes a.val)
  (db : P.base.dR.Cycle b) (vb : P.Vanishes b.val)

theorem seedPeriod_eq (c : P.base.dR) (vc : P.Vanishes c.val)
    (dc : P.base.dR.d c = b - a) :
    P.seedPeriod b db vb = P.seedPeriod a da va := by
  refine congrArg P.dia.globPer ((DG.cl_eq _ _).mpr ⟨P.seed Glob c, ?_⟩)
  rw [d_seed P Glob (P.vanishes_iff.mp vc), ← map_sub]
  exact congrArg _ dc

/-- Invariance under a homotopy preserving the boundary. -/
theorem seedPeriod_homotopy {f : ℝ × P.X ∅ → P.X ∅}
    (hf : P.base.tube.Smooth P.base f) (z : ∀ x, f (0,x) = x)
    (e : P.base.pull P.base (fun x => f (1,x)) a.val = b.val)
    {U : Set (P.X ∅)} (h : (P.map StageCat.space).Off U) (s : P.base.Silent Uᶜ a.val)
    (m : ∀ t, MapsTo (fun x => f (t,x)) Uᶜ Uᶜ) :
    P.seedPeriod b db vb = P.seedPeriod a da va := by
  have path (x) : P.base.PathAt P.base f 0 1 x := fun _ _ => hf _
  refine P.seedPeriod_eq da va db vb ⟨_, fun x => (path x).good_sweep (fun _ _ => a.2 _)⟩ ?_ ?_
  · exact P.vanishes_of_silent h (s.sweep a.2 hf m 0 1)
  · apply P.base.dR_ext
    funext x
    refine ((path x).d_sweep (fun _ _ => a.2 _)).trans ?_
    rw [P.base.dR_cycle.mp da, Stage.sweep_zero, funext z, Stage.pull_id, e, Pi.zero_apply, sub_zero]
    rfl

end

open Sing

private theorem cutAug (N : Opens (P.X ∅)) (hn : ∀ i x, P.edge i x ∈ N) :
    ∃ a : P.Aug (StageCat.incl N), a.main = 𝟙 _ := by
  let face (s : Finset I) := P.face (Finset.empty_subset s)
  have L (s : Finset I) (hs : s.Nonempty) (x) : face s x ∈ N := by
    obtain ⟨i,hi⟩ := hs
    have e : P.face (Finset.singleton_subset_iff.mpr hi) ≫ P.edge i = face s := P.face_trans ..
    rw [← e]
    exact hn _ _
  exact ⟨{
    main := 𝟙 _
    sub s hs := ⟨fun x => (⟨_, L s hs x⟩ : N), (Stage.smooth_toCut_iff _ _ N).mpr (face s).smooth⟩
    comm := fun _ _ => rfl
    natural := fun h _ => StageCat.ext fun x => Subtype.ext
      (ConcreteCategory.congr_hom (P.face_trans h (Finset.empty_subset _)) x)
  }, rfl⟩

variable [LinearOrder I] [Finite I]

private theorem pair_seedPeriod {A : StageCat} {j : A ⟶ P.X ∅}
    (aug : P.Aug j) (e : aug.main = 𝟙 _)
    {F : Filter (P.X ∅)} (dj : 𝓟 (range j) ≤ F)
    {a} (ha : P.base.HoldsK F a) (va : P.Vanishes a) :
    (aug.toPair.map StageCat.space).B ℂ ((kRel j.continuous dj ℂ).H (P.base.periodK F a)) =
      P.seedPeriod ha.holds.form ha.holds.cycle va := by
  have eq : aug.toPair.eval Glob (ha.holds.form,0) = P.seed Glob ha.holds.form := by
    rw [aug.toPair_eval_seed Glob, e, Theory.pull_id]
  rw [A.stage.kRel_periodK P.base ha j.smooth dj]
  refine (Dia.globPer_natural aug.toPair _).symm.trans ?_
  apply congrArg P.dia.globPer
  erw [Dia.Hom.ev, DG.Hom.H_cl]
  exact DG.cl_congr eq

/-- Smooth cube period agrees with compact-support period. -/
theorem includeCompact_periodCompact [CompactSpace (P.X ∅)]
    {U : StageCat} (i : U ⟶ P.X ∅) (hi : IsOpenEmbedding i)
    (off : (P.map StageCat.space).Off (range i))
    {a} (ha : P.base.Holds a) (s : P.base.supp a ⊆ range i) :
    (off.includeCompact hi ℂ).H (U.stage.periodCompact (U.stage.pull P.base i a)) =
      P.seedPeriod ha.form ha.cycle (P.vanishes_of_supp off s) := by
  have : T4Space (StageCat.space.obj (P.X ∅)) := inferInstanceAs (T4Space (P.X ∅))
  let N : Opens (P.X ∅) := ⟨_, (P.base.isClosed_supp a).isOpen_compl⟩
  obtain ⟨aug,e⟩ := P.cutAug N (fun j x h => (off _).mp (s h) j ⟨x,rfl⟩)
  have dj : 𝓟 (range (StageCat.incl N)) ≤ outside (P.base.supp a) :=
    principal_mono.mpr (by rintro _ ⟨x,rfl⟩; exact x.2)
  have t : Tendsto i (cocompact _) (outside (P.base.supp a)) := by
    have c : IsCompact (i ⁻¹' P.base.supp a) := by
      rw [hi.isEmbedding.isCompact_iff, image_preimage_eq_of_subset s]
      exact (P.base.isClosed_supp a).isCompact
    exact tendsto_principal.mpr c.compl_mem_cocompact
  rw [Stage.periodCompact, U.stage.periodK_pull P.base ha.supported i.smooth t]
  exact (aug.toPair_kRel_compact StageCat.space hi off i.continuous
    (by rw [e]; rfl) dj t _).trans (P.pair_seedPeriod aug e dj ha.supported _)

end BSD.Plate.DCube

namespace BSD.Plate
open Common CategoryTheory Set
open scoped Common.Analytic

variable {R : Type} [CommRing R] {d : ℕ}

namespace QP
variable (X : QP R) (p : X.Proj) (h : X.Dim d) (s : R →+* ℂ)
include h

theorem trace_period {a} (ha : (X.scene s).Holds a) :
    X.trace p s ℂ ((X.scene s).period a) = (X.scene s).integral a := by
  rw [trace_eq]
  exact (X.scene s).orientation.classic_period (h.rdim s) ha

theorem trace_per {a} (ha : (X.scene s).dR.Cycle a) :
    X.trace p s ℂ ((X.scene s).per ((X.scene s).dR.cl a ha)) = (X.scene s).integral a.val := by
  rw [← Stage.period_val]
  exact X.trace_period p h s ((X.scene s).holds_val ha)

theorem pd_period {a b} (ha : (X.scene s).Holds a) (hb : (X.scene s).Holds b) :
    X.pd p s ℂ ((X.scene s).period a) ((X.scene s).period b) = (X.scene s).integral (a*b) := by
  erw [pd_eq, ← Stage.period_mul _ ha hb]
  exact X.trace_period p h s (ha.mul hb)

end QP

namespace SNC

variable (K : SNC R) (s : R →+* ℂ) {a : (K.X.scene s).Form}

abbrev ccScene := K.D.ccube.map (QP.toScene s)
abbrev ccStage := (K.ccScene s).map SceneCat.forget

abbrev jPull := (K.U.scene s).pull (K.X.scene s) (K.j.pt s)

abbrev Vanishes (a : (K.X.scene s).Form) := (K.ccStage s).Vanishes a

theorem vanishes_iff :
    K.Vanishes s a ↔ ∀ i : K.D.I,
      ((K.D.cell {i}).scene s).pull (K.X.scene s) ((K.D.cellι {i}).pt s) a = 0 := Iff.rfl

theorem vanishes_of_supp (hs : (K.X.scene s).supp a ⊆ range (K.j.pt s)) :
    K.Vanishes s a :=
  (K.ccStage s).vanishes_of_supp (K.closedCube s).off hs

theorem vanishes_of_silent (hs : (K.X.scene s).Silent (range (K.j.pt s))ᶜ a) :
    K.Vanishes s a :=
  (K.ccStage s).vanishes_of_silent (K.closedCube s).off hs

theorem holdsCompact_jPull (ha : (K.X.scene s).Holds a)
    (hs : (K.X.scene s).supp a ⊆ range (K.j.pt s)) :
    (K.U.scene s).HoldsCompact (K.jPull s a) :=
  (K.U.scene s).holdsCompact_pull _ ha.fullCompact (K.j.hol_pt s).smooth (K.open_pt s) hs

variable [LinearOrder K.D.I]

def seedPeriod (ha : (K.X.scene s).Holds a) (va : K.Vanishes s a) :
    (K.cache.pt s).B ℂ :=
  (K.ccStage s).seedPeriod ha.form ha.cycle va

theorem seedPeriod_homotopy (ha : (K.X.scene s).Holds a)
    (sa : (K.X.scene s).Silent (range (K.j.pt s))ᶜ a)
    {b} (hb : (K.X.scene s).Holds b) (vb : K.Vanishes s b)
    {f : ℝ × K.X.pt s → K.X.pt s}
    (hf : (K.X.scene s).tube.Smooth (K.X.scene s) f) (z : ∀ x, f (0,x) = x)
    (m : ∀ t, MapsTo (fun x => f (t,x)) (range (K.j.pt s))ᶜ (range (K.j.pt s))ᶜ)
    (e : (K.X.scene s).pull (K.X.scene s) (fun x => f (1,x)) a = b) :
    K.seedPeriod s hb vb = K.seedPeriod s ha (K.vanishes_of_silent s sa) :=
  (K.ccStage s).seedPeriod_homotopy ha.cycle (K.vanishes_of_silent s sa) hb.cycle vb hf z e
    (K.closedCube s).off sa m

theorem toCache_periodCompact (ha : (K.X.scene s).Holds a)
    (hs : (K.X.scene s).supp a ⊆ range (K.j.pt s)) :
    K.toCache s ℂ ((K.U.scene s).periodCompact (K.jPull s a)) =
      K.seedPeriod s ha (K.vanishes_of_supp s hs) := by
  have : CompactSpace ((K.ccStage s).X ∅) := inferInstanceAs (CompactSpace (K.X.pt s))
  exact (K.ccStage s).includeCompact_periodCompact (K.j.hol_pt s).smooth.hom
    (K.open_pt s) (K.closedCube s).off ha hs

theorem pd_seedPeriod (h : K.X.Dim d)
    (ha : (K.X.scene s).Holds a) (hs : (K.X.scene s).supp a ⊆ range (K.j.pt s))
    {b} (hb : (K.U.scene s).Holds b) :
    K.pd s ℂ (K.seedPeriod s ha (K.vanishes_of_supp s hs)) ((K.U.scene s).period b) =
      (K.U.scene s).integral (K.jPull s a * b) := by
  rw [← K.toCache_periodCompact s ha hs, pd_toCache]
  exact (K.U.scene s).orientation.pd_period ((h.of_etale K.j).rdim s)
    (K.holdsCompact_jPull s ha hs) hb

end SNC
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
