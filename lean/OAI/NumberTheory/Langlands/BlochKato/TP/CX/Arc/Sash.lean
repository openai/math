module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Welt
public import OAI.NumberTheory.Langlands.BlochKato.TP.CapOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.CapCut
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Chirp

/-!
# Sashes: extensions of slot maps to the cap

We use uniqueness given continuity at every pane stage.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open OAI.NumberTheory.Langlands.BlochKato.TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

section

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {S : List (ℝ →+o D)}
  {F G H : Fabric R D} {k l m : Set D} {a b c r : D}

abbrev sash (S : List (ℝ →+o D)) (F : Fabric R D) (k : Set D) (a : D) : Welt R :=
  ⟨F.slot k a, F.cap S k a, F.slotCap S k a⟩

def Smooth (f : Welt.Map (sash S F k a) (sash S G l b)) : Prop :=
  ∀ t (ht : 0 ≤ t) x y,
    (F.capEval S k a t ht).f x = (F.capEval S k a t ht).f y →
    (G.capEval S l b t ht).f (f.cap.f x) = (G.capEval S l b t ht).f (f.cap.f y)

namespace Smooth

variable {f g : Welt.Map (sash S F k a) (sash S G l b)}

theorem of_by (p : Fabric.CapBy f.cap) : Smooth f := by
  intro t h x y e
  rw [p.eval,p.eval,e]

theorem comp {z : Welt.Map (sash S G l b) (sash S H m c)} (hz : Smooth z) (hf : Smooth f) :
    Smooth (z.comp f) :=
  fun t h x y e => hz t h _ _ (hf t h x y e)


theorem ext (hf : Smooth f) (hg : Smooth g) (e : f.body = g.body) : f = g := by
  apply Welt.Map.ext e
  refine DC.Hom.ext_apply fun x => G.cap_ext S l b fun t h => ?_
  obtain ⟨z,v⟩ := F.res_surj (subset_panes S k t) a ((F.capEval S k a t h).f x)
  have p : (F.capEval S k a t h).f ((sash S F k a).cut.f z) = (F.capEval S k a t h).f x :=
    (F.capEval_slot ..).trans v
  rw [← hf t h _ _ p, ← hg t h _ _ p, ← f.comm, ← g.comm, e]

end Smooth

variable (S)

def hem (p : Fabric.Op F G k r) (h : a+r ≤ b) : Welt.Map (sash S F k a) (sash S G k b) :=
  ⟨p.map h, p.capMap S h, fun x => (p.capMap_slot S h x).symm⟩

def hemRes (F : Fabric R D) (i : k ⊆ l) (a) : Welt.Map (sash S F k a) (sash S F l a) :=
  ⟨F.res i a, F.capRes S i a,
    fun x => ((F.capResTo S i a).map_slot (F.to_res i a) x).symm⟩

theorem smooth_hem (p : Fabric.Op F G k r) (h : a+r ≤ b) : Smooth (hem S p h) :=
  .of_by (p.capMapBy S h)

theorem smooth_res (F : Fabric R D) (i : k ⊆ l) (a) : Smooth (hemRes S F i a) :=
  .of_by (F.capResBy S i a)


end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {F G : Fabric R (Paint K)} {k l : Set (Paint K)} {a b : Paint K}

theorem Chirp.smooth {i : k ⊆ l} {f : F.slot k a ⟶d G.slot l b} {z}
    (h : Chirp i f z) (S) :
    ∃ g : Welt.Map (sash S F k a) (sash S G l b), Smooth g ∧ g.body = f := by
  obtain ⟨_,p,j,rfl,_⟩ := h
  exact ⟨_,(smooth_hem S p j).comp (smooth_res S F i a),rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
