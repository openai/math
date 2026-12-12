module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.AtInfinity
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalMonodromy
import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-!
# Tuple loop classes can be realized vertically
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Path.Homotopic.Quotient
open _root_.Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private lemma stem {x y : X} (p : Path x y) (hp : ∀ i, p i = x)
    (q : Path y y) (r : Path x x) (h : ∀ i, q i = r i) :
    mk ((p.trans q).trans p.symm) = mk r := by
  obtain rfl : x = y := (hp 1).symm.trans p.target
  have : p = .refl _ := by ext i; exact hp i
  have : q = r := by ext i; exact h i
  subst p; subst q
  simp

private lemma stem_null {x y : X} (p : Path x y) (q : Path y y)
    (h : mk q = mk (.refl y)) :
    mk ((p.trans q).trans p.symm) = mk (.refl x) := by
  rw [mk_trans,mk_trans,h]
  simp

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {P : Plain E ι} {B : P.Strip}
  [StronglyLocallyContractibleSpace Y]
  (m : B.poly.Monic)
  (f : C(B.total.H.Pt,Y)) (y : Y)
  (h : ∀ s, Filter.Tendsto f (far B s) (𝓝 y))

include m h

private lemma sea_loop (t) (p : Path (B.base.pt t) (B.base.pt t)) :
    ∃ q : Path t t,
      mk (q.map B.base.pt.continuous) = mk p ∧
      mk (q.map f.continuous) = mk (.refl _) := by
  let K := Set.range p
  have hK : IsCompact K := isCompact_range p.continuous
  obtain ⟨U,hU,con⟩ := (contractible_basis y).ex_mem
  obtain ⟨w,e⟩ := (uniform_far B m hK (p := fun v => f v ∈ U)
    (fun s _ => (h s).eventually (Filter.eventually_mem_set.mpr hU))).exists
  obtain ⟨g,hg⟩ := e _ p.source_mem_range
  have wi (i) := (e _ (Set.mem_range_self i))
  let u := B.make _ _ g
  let r : Path u u :=
    { toFun := fun i => B.make _ _ (wi i).choose
      continuous_toFun := B.continuous_make p.continuous continuous_const
      source' := by dsimp only [u]; simp
      target' := by dsimp only [u]; simp }
  obtain ⟨a,ha⟩ := B.fiber_joined (show B.base.pt t = B.base.pt u from (B.make_base ..).symm)
  refine ⟨(a.trans r).trans a.symm,?_,?_⟩
  · rw [Path.map_trans,Path.map_trans,← Path.map_symm]
    apply stem
    · exact ha
    · exact fun i => B.make_base _ _ (wi i).choose
  · rw [Path.map_trans,Path.map_trans,← Path.map_symm]
    refine stem_null _ _ (Curves.path_class_eq (s := U) ?_ ?_ ?_)
    · exact inferInstanceAs (SimplyConnectedSpace U)
    · exact Set.range_subset_iff.mpr fun i => (wi i).choose_spec
    · exact Set.range_subset_iff.mpr fun _ => hg

lemma tide_vertical (hex : LoopExact B.base.pt)
    (t) (p : Path t t) :
    ∃ r : Path t t, FixedBase B.base.pt r ∧
      (r.map f.continuous).Homotopic (p.map f.continuous) := by
  obtain ⟨q,e,u⟩ := sea_loop m f y h t (p.map B.base.pt.continuous).symm
  obtain ⟨r,k,d⟩ := hex _ (p.trans q) (eq.mp (by
    rw [Path.map_trans,mk_trans,e]; simp [-Path.map_symm]))
  refine ⟨r,d,(k.symm.map f).trans (eq.mp ?_)⟩
  rw [Path.map_trans,mk_trans,u]; simp
