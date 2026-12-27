module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Monitor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rescale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Loss

/-!
# Calibration helpers

* CRT additivity of the triple gap.
* Zooming the secondary realization.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.H
open SharedCat _root_.CategoryTheory CategoryTheory

variable {A : Arith.{0}} {X : A.C}

namespace Depth

private lemma miss_to_gap (d : Depth A) (K U V : Cut X) :
    d.miss K U V = d.gap (sat K) (sat U ⊔ sat V) := by
  rw [gap, Subobject.push_sup]; rfl

lemma miss_sum {ι : Type} {s : Finset ι} {D : ι → Depth A}
    (h : (s : Set ι).Pairwise (fun i j => (D i).Coprm (D j)))
    (K U V : Cut X) :
    (∑ i ∈ s, D i).miss K U V = ∑ i ∈ s, (D i).miss K U V := by
  simp only [miss_to_gap]
  exact gap_sum _ _ h

end Depth

variable {a : ℝ} (ha : 0 < a)

private lemma Rescale.miss (d : Depth A) (K U V : Cut X) :
    (depth ha d).miss (cut ha K) (cut ha U) (cut ha V) = d.miss K U V / a := by
  simp only [Depth.miss,Rescale.spec,dirDist,sub_div]
  rfl

private lemma Rescale.qualities (h : Qualities A) : Qualities (A.rescale ha) := by
  have := h.frame
  refine {
    frame := inferInstance
    deck := h.deck.map (fun d => d.rescale ha)
    neutral := ?_
  }
  intro m hm
  obtain ⟨Y,hy,hY⟩ := h.neutral hm
  exact ⟨obj ha Y, inferInstance, hY⟩

end BSD.P2.H

namespace BSD.H.Restrict.Body
open P2 P2.H

variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [SharedCat.LengthLattice Y]
  {F : Level} {B : Body Y (shares F)}

lemma Glass.acceptable (g : B.Glass 1) : B.Acceptable := by
  intro a ha
  refine ⟨{
    A := g.A.rescale ha
    depth := fun p => Rescale.depth ha (g.depth (a • p))
    qualities := Rescale.qualities ha g.qualities
    field := g.field.rescale ha
    T := Rescale.obj ha g.T
    cast := g.cast
    clone := g.clone
    rank := g.rank
    empty := g.empty
    rational := g.rational
    sells := ?_
    gap := ?_
  }⟩
  · intro y c h
    obtain ⟨K,hK,ck⟩ := g.sells (c := c*a) (y := y) (by rwa [mul_one])
    refine ⟨Rescale.cut ha K, hK, ?_⟩
    rwa [Rescale.cutDeg, ← neg_div, div_le_iff₀ ha]
  · intro k x y K U V hk hx hy s hs t ht
    rw [smul_smul, mul_comm a t]
    refine (Rescale.miss (X := g.T) ha _ K U V).trans ?_
    rw [g.gap hk hx hy hs (mul_nonneg ht ha.le),mul_one,div_one]

end BSD.H.Restrict.Body

end OAI.NumberTheory.BirchSwinnertonDyer
