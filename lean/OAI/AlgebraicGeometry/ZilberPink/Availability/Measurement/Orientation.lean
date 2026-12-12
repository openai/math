module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.Basic
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Length
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.StandardComplex
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.IntegralFrames

/-!
# Single orientation

The low row in §L.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ ℝ} {a : ★ Arena} {c : ℕ}

structure OrientationData (k β : ★ℝ) (a : ★ Arena) (c : ℕ) extends GridSystem k a c where
  generic : toGridSystem.Generic β

namespace OrientationData
variable (e : OrientationData k β a c)
variable {I J : Type} [DecidableEq I] [Fintype I] [FrameIx I]
  [DecidableEq J] [Fintype J] [FrameIx J]
variable {P Q : ℕ} {F G : ModuleFlag (★ℂ) I} {F' G' : ModuleFlag (★ℂ) J}

include e in
lemma giant : Giant k := ⟨e.huge_k⟩

variable {d : I → ℤ} {d' : J → ℤ} {g : GL I (★ℂ)} {g' : GL J (★ℂ)}

omit [FrameIx I] [BandRules M] in
lemma limited_frame (h : F.Good) : ∃ d, ∃ g : GL I (★ℂ), Shows F d g.val ∧ Both Limited g := by
  let R := complexLimited (M := M)
  obtain ⟨g,d,w⟩ := h.exists_integral_frame (↥R) ValuationRing.dvd_total
  let y := GeneralLinearGroup.map (n := I) (algebraMap R (★ℂ))
  refine ⟨d,y g, ⟨(y g).isUnit,w.symm⟩, ?_, ?_⟩
  · exact fun i j => (g.val i j).2
  · rw [← map_inv]
    exact fun i j => (g⁻¹.val i j).2

def OrbitCoordinates (P : ℕ) (F : ModuleFlag (★ℂ) I) (x : e.Orb I) : Prop :=
  ∃ d, ∃ g : GL I (★ℂ), Shows F d g.val ∧ Both (Subpower k) g ∧
    x = act g (stack fun i => e.node (d i,-P))

lemma OrbitCoordinates.maps {e : OrientationData k β a c} {x : e.Orb I} {y : e.Orb J}
    (h : e.OrbitCoordinates P F x) (t : e.OrbitCoordinates P F' y)
    {f} (a : MaxEntry (Subpower k) f) (w : FlagInterpolation.Maps F F' f) :
    Maps f x y := by
  have := e.giant
  obtain ⟨d,g,s,b,rfl⟩ := h
  obtain ⟨d',g',s',b',rfl⟩ := t

  rw [s.maps_iff s'] at w
  rw [Matrix.inv_eq_left_inv g'.inv_val] at w
  refine (maps_frame (f := g'⁻¹.val * f * g.val) g.det_ne_zero g'.det_ne_zero
    (by simp [← Matrix.mul_assoc]) _ _).mp ?_
  rw [maps_stacks]
  exact fun j i n => (scale_le n (((b'.back.mul a).mul b.val) j i) _).trans
    (e.node_mono ⟨le_of_not_gt fun l => n (w (sub_neg.mpr l)),le_rfl⟩)

lemma exists_picture (P) (h : F.Good) : ∃ x, e.OrbitCoordinates P F x := by
  have := e.giant
  obtain ⟨d,g,w,a⟩ := limited_frame h
  exact ⟨_, d,g,w,a.relax .subpower,rfl⟩

open Classical in
def row (P : ℕ) (F : ModuleFlag (★ℂ) I) :=
  if h : F.Good then (e.exists_picture P h).choose else padSections I (e.lo P)

lemma picture (P) (h : F.Good) : e.OrbitCoordinates P F (e.row P F) := by
  rw [row,dite_eq_left h]; exact (e.exists_picture P h).choose_spec

lemma row_maps (P) (h : F.Good) (t : F'.Good)
    {f} (a : MaxEntry (Subpower k) f) (w : FlagInterpolation.Maps F F' f) :
    Maps f (e.row P F) (e.row P F') :=
  (e.picture P h).maps (e.picture P t) a w

lemma row_eq (P) (h : F.Good) (s : Shows F d g.val) (b : Both (Subpower k) g) :
    e.row P F = act g (stack fun i => e.node (d i,-P)) := by
  have := e.giant
  have x := e.picture P h
  have y : e.OrbitCoordinates P F _ := ⟨d,g,s,b,rfl⟩
  exact ((maps_one ..).mp (x.maps y .one (maps_one_iff.mpr le_rfl))).antisymm
    ((maps_one ..).mp (y.maps x .one (maps_one_iff.mpr le_rfl)))

lemma row_anti (h : F.Good) (l : P ≤ Q) : e.row Q F ≤ e.row P F := by
  obtain ⟨d,g,s,b,w⟩ := e.picture Q h
  rw [w,e.row_eq P h s b]
  refine (act g).monotone ((stack_le_stack ..).mpr fun i => ?_)
  exact e.node_mono ⟨le_rfl,neg_le_neg (by exact_mod_cast l)⟩

def edge (P : ℕ) := e.node (P,-P)

lemma edge_order (P) : e.lo P ≤ e.edge P :=
  e.node_mono ⟨show -(P:ℤ) ≤ P by omega,le_rfl⟩

lemma edge_le (P) : e.edge P ≤ e.hi P :=
  e.node_mono ⟨le_rfl,show -(P:ℤ) ≤ P by omega⟩

lemma row_mem (h : Fits P F) :
    e.row P F ∈ Set.Icc (padSections I (e.lo P)) (padSections I (e.edge P)) := by
  obtain ⟨d,g,s,b,w⟩ := e.picture P (good_of_fits h)

  have tame : FitsFrame k 0 g := ⟨b.val,b.back⟩
  rw [w, ← fixes_tutti tame, ← fixes_tutti tame (e.edge P), Set.mem_Icc,
    OrderIso.le_iff_le, OrderIso.le_iff_le,padSections,padSections,stack_le_stack,stack_le_stack]
  have t := s.fits_iff.mp h
  exact ⟨fun i => e.node_mono ⟨(t i).1,le_rfl⟩, fun i => e.node_mono ⟨(t i).2,le_rfl⟩⟩

lemma row_box (h : Fits P F) : e.row P F ∈ e.box P I :=
  ⟨(e.row_mem h).1, (e.row_mem h).2.trans (tutti_mono _ (e.edge_le P))⟩

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
