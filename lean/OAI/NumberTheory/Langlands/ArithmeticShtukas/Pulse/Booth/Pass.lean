module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Cube
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.CubeOps
import OAI.NumberTheory.Langlands.SceneBounds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Screen
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.PathGap

/-!
# Matching paths
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period Real Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

lemma Booth.pass [Panel] {p : Nat.Primes} {v : AbovePrime E p}
    {G : Geo finiteKit} {M : PhysicalModel p G} {w t : ℝ}
    {P : PlaceTower} (k : Booth s P v M w)
    {κ' : Type} [Fintype κ'] {Z : Sheet ι κ'} (ht : 0 ≤ t)
    (e : Fr.SubTo t (s.path P v) ((s.change Z).path P v) ∧
      Fr.SubTo t ((s.change Z).path P v) (s.path P v))
    {x} (h : s.Spoken P v M z t x) : (s.change Z).Spoken P v M z t x := by
  obtain ⟨b,m,h⟩ := h
  have n : (s.change Z).through P v b t :=
    ⟨Scene.step ..,m.le,m.lower.trans e.1,(k.change Z).good.upper P _⟩
  have q := k.player.point_dist (s.env b) e.1 m n ht
  have q' := k.player.point_dist (s.env b) e.2 n m ht
  rw [dist_comm] at q'
  have r : s.digit P v M b t = (s.change Z).digit P v M b t := by
    apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    exact q.trans (by linarith)
  unfold Scene.plays at h
  rw [r] at h
  exact ⟨b,n,h⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
