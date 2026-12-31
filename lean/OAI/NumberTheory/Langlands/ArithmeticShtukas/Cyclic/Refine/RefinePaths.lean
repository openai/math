module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Refinement
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Refine.RefineShape
public import OAI.NumberTheory.Langlands.LatticeModifications.EdgeMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Modify
public import OAI.NumberTheory.Langlands.FlagPoint.AlgebraBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PolygonPath
import OAI.NumberTheory.Langlands.LatticeModifications.ShiftMod
import OAI.NumberTheory.Langlands.LatticeModifications.StepBC

/-!
# Chains from a refining flag

The coarse and fine chains share endpoints definitionally.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

namespace Refine
open AG LatticeModifications Step

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type}
  {R S : Type} [CommRing R] [CommRing S]
  [ZeroCast R p] [ZeroCast S p] [PerfectRing R p] [PerfectRing S p]
  (s : Step n E) (L : Lats p n E R)

abbrev Flag := FlagPoint R (L s.factor).Red (shape s)

variable (F : Flag s L)

open Classical in
def stage (j : Fin (s.rank+2)) : Lats p n E R :=
  Function.update L s.factor (shrinkBy (shift s) ((L s.factor).modify (F.project j)))

def spot (v : Fin (s.rank+1)) : Lats p n E R :=
  stage s L F (vertex s v)

lemma spot_active (v) :
    spot s L F v s.factor =
    shrinkBy (shift s) ((L s.factor).modify (F.project (vertex s v))) := by
  simp [spot,stage]

lemma spot_other (v) {e : E} (h : e ≠ s.factor) : spot s L F v e = L e := by
  simp [spot,stage,h]

lemma spot_down (v) :
    Lat.Down (if s.down then v.val else n - v.val) (L s.factor)
      (shrinkBy s.grShift (spot s L F v s.factor)) := by
  rw [spot_active, ←shrinkBy_add, show s.grShift + shift s = 0 by
    unfold Step.grShift shift; split <;> rfl,
    shrinkBy_zero, ←pos]
  exact Lat.down_modify _

lemma spot_zero : spot s L F 0 = L := by
  funext e
  by_cases h : e = s.factor
  · subst e
    have := spot_down s L F 0
    rw [Fin.val_zero, Nat.sub_zero, Step.grShift] at this
    split at this
    · rwa [shrinkBy_zero,Lat.down_zero,eq_comm] at this
    · simpa [←shrinkBy_add] using congrArg (shrinkBy (-1)) (Lat.down_full.mp this)
  · exact spot_other _ _ _ _ h

def coarse : Chain p [s] R :=
  Path.single _ L (spot s L F (Fin.last _))
    (Lats.edge_iff.mpr ⟨spot_down s L F (Fin.last _),
      fun _ h => (spot_other s L F (Fin.last _) h).symm⟩)

lemma stage_down (i : Fin (s.rank+1)) :
    Lat.Down (shape s i) (stage s L F i.castSucc s.factor) (stage s L F i.succ s.factor) := by
  simp only [Lat.Down, stage,Function.update_self, ←Lat.shift_sub, Inverts.mod_shift]
  exact downPath_flag F (leg_p ..) i

lemma fine_edge [NeZero n] (i : Fin s.rank) :
    Lats.Edge (thin n s.factor s.down) (spot s L F i.castSucc) (spot s L F i.succ) := by
  refine ⟨?_, fun e he =>
    (spot_other s L F i.castSucc he).trans (spot_other s L F i.succ he).symm⟩
  have h := stage_down s L F (edge s i)
  rw [shape_edge] at h
  rw [spot, spot, src,tgt]
  simp only
  split <;> exact h

variable [NeZero n]

def fine : Chain p (finer s) R where
  src := L
  tgt := spot s L F (Fin.last _)
  v i := spot s L F ⟨min i s.rank,by omega⟩
  v_zero := by simp [spot_zero]
  v_last i h := by simp [finer] at h; exact congrArg _ (Fin.ext (min_eq_right h))
  edge i h := by
    simp only [finer,List.getElem_replicate]
    simp only [finer,List.length_replicate] at h
    simp only [min_eq_left h.le,min_eq_left (show i+1 ≤ s.rank from h)]
    exact fine_edge s L F ⟨i,h⟩

variable (f : R →+* S)

def flagMap : Flag s (L.map f) :=
  F.map (((L s.factor).isBC_baseMap f).change (τ := f) rfl)

lemma fine_v (i : Fin (s.rank+1)) :
    (fine s L F).v i.val = spot s L F i :=
  congrArg (spot s L F) (Fin.ext (min_eq_left (show i.val ≤ s.rank by omega)))

omit [NeZero n] in
lemma map_spot (v) :
    (spot s L F v).map f = spot s _ (flagMap s L F f) v := by
  funext e
  change (spot s L F v e).map f = _
  by_cases h : e = s.factor
  · subst e
    rw [spot_active, spot_active, Lat.map_shrink]
    refine congrArg _ (Lat.sub_injective ?_)
    exact (modify_map (f := Lat.mapVec f) (τ := f) rfl (map_natCast _ p)
      (L' := (L.map f s.factor).sub)
      (fun _ h => mem_spanMap h) ((L s.factor).isBC_baseMap f)
      (leg_p ..) (leg_p ..) (F.project (vertex s v))).symm
  · rw [spot_other _ _ _ _ h,spot_other _ _ _ _ h]; rfl

omit [NeZero n] in
lemma map_coarse : (coarse s L F).baseChange f = coarse s _ (flagMap s L F f) := by
  refine Path.ext fun i => ?_
  simp only [Chain.baseChange_v,coarse,Path.single_v]
  split
  · rfl
  · exact map_spot ..

lemma map_fine : (fine s L F).baseChange f = fine s _ (flagMap s L F f) :=
  Path.ext fun i => map_spot s L F f ⟨min i _, by omega⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Refine
