module

import Mathlib.Analysis.Convex.Contractible
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.AdmissibleLoops

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Riding marked loops
-/
open _root_.Topology Filter
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B}

local instance : ContractibleSpace I :=
  (convex_Icc _ _).contractibleSpace (Set.nonempty_Icc.mpr zero_le_one)

variable {X : Type} [TopologicalSpace X] [ContractibleSpace X]

-- adapting release PeriodBounds.GeometricFamilies.Thread lift to noneffective pointed;
-- copying/adapting contraction-lifting code.
lemma mount {H : Hall} (g : C(X,H.Pt)) (x₀ u) (p : g x₀ = H.loc u) :
    ∃ f : C(X,H.Mark), (∀ x, H.loc (f x) = g x) ∧ f x₀ = u := by
  obtain ⟨a,⟨F⟩⟩ := id_nullhomotopic X
  obtain ⟨z,hz⟩ := H.surjective (g a)
  let h := g.comp F.symm.toContinuousMap
  have e (x) : h (0,x) = H.loc ((ContinuousMap.const X z) x) := by
    change g (F.symm (0,x)) = H.loc z
    rw [hz,F.symm.apply_zero]; rfl
  let k := H.covering.liftHomotopy h _ e
  let f : C(X,H.Mark) := ⟨fun x => k (1,x), by fun_prop⟩
  have l (x) : H.loc (f x) = g x :=
    (congrFun (H.covering.liftHomotopy_lifts h _ e) (1,x)).trans (congrArg g (F.symm.apply_one x))
  obtain ⟨b,r,s⟩ := (Hom.id H).through (f x₀) u ((l x₀).trans p)
  exact ⟨b.lift.comp f, fun x => (b.loc_lift _).trans (by rw [r]; exact l x), s⟩

namespace Cart

structure MarkedLoop (C : Cart G) where
  v : G.Arena
  ride : G.Tag → C(I,G.U.Mark)
  map (i t) : G.open.total.coord (G.U.loc (ride i t)) = C.address v i t
  start (i) : ride i 0 = ride none 0

variable {C : Cart G}

namespace MarkedLoop
variable (r : C.MarkedLoop)

def u := r.ride none 0
def endpt (i) := r.ride i 1

lemma arrive (i) : G.U.loc r.u = G.U.loc (r.endpt i) := by
  apply G.open.total.injective_coord
  rw [u,endpt,r.map,r.map,address,address,show ((1:I):ℝ) = 1 from rfl,C.finish,C.start _ i]; rfl

lemma ext (s : C.MarkedLoop) (e : r.v = s.v) (b : r.u = s.u) : r = s := by
  have l : r.ride = s.ride := funext fun i => DFunLike.coe_injective
    (G.U.covering.eq_of_comp_eq (r.ride i).continuous (s.ride i).continuous
      (funext fun t => G.open.total.injective_coord ((r.map i t).trans (by rw [e,← s.map]; rfl)))
        0 (by rw [r.start,s.start]; exact b))
  obtain ⟨_,_,_,_⟩ := r; obtain ⟨_,_,_,_⟩ := s; cases e; cases l; rfl

end MarkedLoop

def ContinuousLifts (R : X → C.MarkedLoop) : Prop :=
  ∀ i, Continuous (fun y : X × I => (R y.1).ride i y.2)

omit [ContractibleSpace X] in
lemma ContinuousLifts.stop {R : X → C.MarkedLoop} (h : ContinuousLifts R) (i t) :
    Continuous (fun x => (R x).ride i t) :=
  (h i).comp (continuous_id.prodMk continuous_const)

lemma travel {v : X → G.Arena} (c : Continuous v) (m : ∀ x, C.WeightBasis (v x))
    (x₀ u) (p : G.open.total.coord (G.U.loc u) = C.address (v x₀) none 0) :
    ∃ R : X → C.MarkedLoop, (∀ x, (R x).v = v x) ∧ ContinuousLifts R ∧ (R x₀).u = u := by
  let g (i) (y : X × I) := G.open.total.point _ (m y.1 i y.2)
  have l (i) (y : X × I) :
      G.open.total.coord (g i y) = C.address (v y.1) i y.2 := G.open.total.coord_point ..
  have cg (i) : Continuous (g i) := G.open.total.continuous_of_coord
    (((C.con_address i).comp ((c.comp continuous_fst).prodMk continuous_snd)).congr
      fun y => (l i y).symm)
  have z (i x) : g i (x,0) = g none (x,0) :=
    G.open.total.injective_coord (by
      simp only [l,address,show ((0:I):ℝ) = 0 from rfl,C.start _ i])
  choose f q b using fun i => mount (H := G.U) ⟨_,cg i⟩ (x₀,0) u
    ((z i x₀).trans (G.open.total.injective_coord ((l none _).trans p.symm)))
  have cf (i) : Continuous (fun x => f i (x,0)) := by fun_prop
  have a (i) := G.U.covering.eq_of_comp_eq (cf i) (cf none)
    (funext fun x => (q i _).trans ((z i x).trans (q none _).symm)) x₀ ((b i).trans (b none).symm)
  exact ⟨fun x => {
    v := v x
    ride := fun i => ⟨fun t => f i (x,t), by fun_prop⟩
    map := fun i t => (congrArg _ (q i (x,t))).trans (l i _)
    start := fun i => congrFun (a i) x
  }, fun _ => rfl, fun i => (f i).continuous, b none⟩

lemma MarkedLoop.camp (r : C.MarkedLoop) (m : C.AdmissibleLoops r.v) :
    ∃ R : I → C.MarkedLoop, ContinuousLifts R ∧ R 0 = r ∧ C.Starts (R 1).v := by
  obtain ⟨_,s,p,h⟩ := m
  obtain ⟨R,e,t,k⟩ := travel p.continuous h 0 r.u (by rw [p.source]; exact r.map ..)
  exact ⟨R,t,(R 0).ext r ((e 0).trans p.source) k, by rw [e,p.target]; exact s⟩

namespace MarkedLoop
variable (r : C.MarkedLoop) {M : G.Choice} (h : M.Good)
include h

def point (M : G.Choice) := M.openBase.lift r.u

lemma stops (i t) : stop B (M.openBase.lift (r.ride i t)) = r.v.1 := by
  rw [stop, ← h.base_open,G.open.base_coord,r.map]; rfl

lemma stop_point : stop B (r.point M) = r.v.1 := r.stops h none 0

def loopLift (i : G.Tag) : C(I,M.Fiber (r.point M)) :=
  ⟨fun t => ⟨r.ride i t,
    (B.U.covering.const_of_comp (M.openBase.lift.continuous.comp (r.ride i).continuous)
      (fun s w => B.open.injective_coord ((r.stops h i s).trans (r.stops h i w).symm)) t 0).trans
        (congrArg M.openBase.lift (r.start i))⟩, (r.ride i).continuous.subtype_mk _⟩

end MarkedLoop

lemma alongside {M : G.Choice} (h : M.Good) (g : G.Good)
    {v : X → G.Arena} (c : Continuous v) (m : ∀ x, C.WeightBasis (v x))
    {b : X → B.U.Mark} (d : Continuous b) (k : ∀ x, stop B (b x) = (v x).1) :
    ∃ R : X → C.MarkedLoop, (∀ x, (R x).v = v x) ∧ ContinuousLifts R ∧ ∀ x, (R x).point M = b x := by
  let a : X := Classical.ofNonempty
  let V := h.view g (b a)
  have l : C.z (v a).2 none 0 ∈ Set.range V.z := by
    rw [V.range_z, ← splice_open,k]; exact m a none 0
  obtain ⟨u,e⟩ := l
  have p : G.open.total.coord (G.U.loc u) = C.address (v a) none 0 := by
    rw [← Plain.splice_eta (G.open.total.coord _), ← G.open.base_coord,h.loc_base u.prop]
    exact congrArg₂ Plain.splice (k a) e
  obtain ⟨R,w,t,r⟩ := travel c m a u p
  refine ⟨R,w,t,congrFun (B.U.covering.eq_of_comp_eq
    (M.openBase.lift.continuous.comp (t.stop none 0)) d
    (funext fun x => B.open.injective_coord (((R x).stop_point h).trans
      ((congrArg Prod.fst (w x)).trans (k x).symm)))
    a ((congrArg M.openBase.lift r).trans u.prop))⟩
