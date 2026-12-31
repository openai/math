module

public import OAI.NumberTheory.Langlands.BlochKato.Tank
public import OAI.NumberTheory.Langlands.BlochKato.Least.Difference
import OAI.NumberTheory.Langlands.EN.EntropyHeat
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic

/-!
# The roundtrip commutes with packing to the replica
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Lab EN ALab _root_.Filter Topology

namespace Least

section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] [CAT0 Y]

theorem ray_natural {ξ : Tits X} {η : Tits Y} (f : X → Y)
    {d : ℝ} (hd : 0 ≤ d) (dist_eq : ∀ x y, dist (f x) (f y) = d * dist x y)
    (a : X) (h : ∀ t, 0 ≤ t → f (ξ.ray a t) = η.ray (f a) t)
    (x : X) {s} (hs : 0 ≤ s) :
    f (ξ.ray x s) = η.ray (f x) s := by
  have p : IsGeoRay (fun t => f (ξ.ray x t)) := by
    intro u v hu hv
    simp only [dist_eq]
    rw [ξ.isGeoRay x hu hv]
    ring
  have l : ∀ᶠ t in atTop, dist (f (ξ.ray x t)) (η.ray (f a) t) ≤ d * dist x a := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [← h t ht, dist_eq]
    exact mul_le_mul_of_nonneg_left (ξ.ray_dist_le ..) hd
  simpa using p.asymptotic_bounded η (f a) _ l hs

end

variable {G : Geo finiteKit} {A B : Lab finiteKit}

theorem exhaust_ray (p : Piece A B) {s : ℝ} (hs : 0 ≤ s) :
    (exhaustDir G p).ray 0 s = readLine G p (-s) := by
  let f t := readLine G p (-t)
  have a : IsGeoRay f := by
    refine .of_dist (√(rate G B)) fun u v _ _ => ?_
    rw [show dist (f u) (f v) = _ from dist_readLine G p (-u) (-v),
      show -u - -v = -(u-v) by ring, abs_neg]
  have z : f 0 = 0 := by simp [f]
  exact Classical.epsilon_spec
    (p := fun ξ : Tits (State G A) => ∀ t, 0 ≤ t → ξ.ray 0 t = readLine G p (-t))
    ⟨titsEnd f, fun t ht => by simpa only [z] using a.titsEnd_ray ht⟩ s hs

theorem travel_continuous (p : Piece A B) (t : ℝ) : Continuous (roundtrip (X := G) p t) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [NNReal.coe_one, one_mul]
  exact (Tits.ray_dist_le ..).trans (Tits.ray_dist_le ..)

theorem cool_pair (p : Piece A B) {t : ℝ} (ht : 0 ≤ t) {r : State G A}
    {x : State G B} {y : State G p.rest}
    (e : push p.coord (heat p r t) = warm x t ⊗ₑ y) :
    push p.coord (roundtrip p t r) = x ⊗ₑ y := by
  let f s := push p.coord.symm (warm (warm x t) (-s) ⊗ₑ y)
  have a : IsGeoRay f := by
    refine .of_dist (√(rate G B)) fun u v _ _ => ?_
    unfold f
    rw [dist_push,dist_tens_tens_right,dist_warm_warm_self,
      show -u - -v = -(u-v) by ring, abs_neg]
  have k : ∀ᶠ s in atTop, dist (f s) ((exhaustDir G p).ray 0 s) ≤
      √(dist (warm x t) 0 ^ 2 + dist y 0 ^ 2) := by
    filter_upwards [eventually_ge_atTop 0] with s hs
    apply Real.le_sqrt_of_sq_le
    rw [exhaust_ray _ hs]
    unfold f readLine
    rw [dist_push, dist_tens_sq,anchor,dist_warm]
  have v := a.asymptotic_bounded _ _ _ k ht
  have z : f 0 = heat p r t := by simp [f, ← e]
  rw [roundtrip,← z, ← v]
  simp [f]

theorem travel_natural {H : Geo finiteKit} {C D : Lab finiteKit}
    (p : Piece A B) (q : Piece C D)
    (f : State G A → State H C)
    {d : ℝ} (hd : 0 ≤ d) (dist_eq : ∀ x y, dist (f x) (f y) = d * dist x y)
    (line : ∀ t, f (readLine G p t) = readLine H q t)
    {t} (ht : 0 ≤ t) (x) :
    f (roundtrip p t x) = roundtrip q t (f x) := by
  have z : f 0 = 0 := by simpa using line 0
  unfold roundtrip heat
  rw [ray_natural (η := exhaustDir H q) f hd dist_eq 0 _ _ ht,
    ray_natural (η := readDir H q) f hd dist_eq 0 _ _ ht]
  · intro s hs
    rw [z,readDir_ray _ _ hs,line,readDir_ray _ _ hs]
  · intro s hs
    rw [z,exhaust_ray _ hs,line,exhaust_ray _ hs]

variable (n : ℕ) (Y Z : ALab finiteKit)

abbrev draft := (Flag.diff (Y.prod Z)).piece

private theorem shuffle_wash :
    (wash (many n Y) (many n Z)).trans (repack n Y Z) =
      (repack n Y Z).trans ((rep n).gate (wash Y Z)) := by
  apply Gate.ext
  intro x
  apply (rep n).read_ext
  intro i
  simp [wash,repack,pack]
  exact Prod.ext (Prod.ext (map_sub (coord n Y i) x.2.1 x.1.1)
    (map_sub (coord n Z i) x.2.2 x.1.2)) rfl

variable (G) (d : PosReal) [ReplicaAPI]

theorem draft_line (t : ℝ) :
    repEmbed d (push (repack n Y Z) (readLine G (draft (many n Y) (many n Z)) t)) =
      readLine (replica d G) (draft Y Z) t := by
  apply push_injective (wash Y Z)
  rw [← repEmbed_push, ← push_trans, ← shuffle_wash, push_trans, readLine, readLine]
  change repEmbed d (push (repack n Y Z) (push (wash (many n Y) (many n Z))
    (push (wash (many n Y) (many n Z)).symm (anchor G _ t ⊗ₑ 0)))) =
      push (wash Y Z) (push (wash Y Z).symm (anchor (replica d G) _ t ⊗ₑ 0))
  rw [push_push_symm,push_push_symm,repack,push_trans,push_prod,push_zero,push_anchor,
    ← repEmbed_zero d G (Y.prod Z).lab n, ← repEmbed_anchor d G _ n t,
    ← repEmbed_tens]
  rfl

variable {G d Y Z}

theorem rep_travel
    {u : ∀ n, State G (double ((many n Y).prod (many n Z)).lab)} {x}
    (rep : RepTo (G := G) (d := d)
      (fun n => push (repack n Y Z) (u n)) x)
    {t : ℝ} (ht : 0 ≤ t) :
    RepTo (fun n => push (repack n Y Z)
      (roundtrip (draft (many n Y) (many n Z)) t (u n)))
      (roundtrip (draft Y Z) t x) := by
  refine (((travel_continuous ..).tendsto _).comp rep.tendsto).congr fun n => ?_
  symm
  refine travel_natural _ _ (fun y => repEmbed d (push (repack n Y Z) y))
    (repScale_pos d n).le (fun _ _ => ?_) (draft_line G n Y Z d) ht _
  rw [dist_repEmbed,dist_push]

end Least

end OAI.NumberTheory.Langlands.BlochKato
