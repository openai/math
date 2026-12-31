module

public import OAI.NumberTheory.Langlands.EN.HeatSplitAPI
public import OAI.NumberTheory.Langlands.EN.Direction
import OAI.NumberTheory.Langlands.EN.HeatKick
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EN.GradeEntropy
import OAI.NumberTheory.Langlands.EN.CapPair
import OAI.NumberTheory.Langlands.SplitTest
import OAI.NumberTheory.Langlands.CAT0Ray

/-!
# Heating and cooling split off a part

`HeatSplitAPI` (`heat:split`) closure. Also the Busemann bound from
a one-sided upper cap, dual to `Low.entropy_le`.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab _root_.Filter

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

lemma readDir_fst (G : Geo K) (A B : Lab K) :
    readDir G (.fst A B) = tensDir (thermalDir G A 1) 0 :=
  Tits.unique 0 fun _ ht => by
    rw [readDir_ray _ _ ht, readLine_fst, tensDir_zero_ray _ _ ht, thermalDir_ray _ _ _ ht,
      mul_one, zero_warm, Tits.zero_ray]

lemma coolDir_fst (G : Geo K) (A B : Lab K) :
    coolDir G (.fst A B) = tensDir (thermalDir G A (-1)) 0 :=
  Tits.unique 0 fun _ ht => by
    rw [coolDir_ray _ _ ht, readLine_fst, tensDir_zero_ray _ _ ht, thermalDir_ray _ _ _ ht,
      mul_neg_one, zero_warm, Tits.zero_ray]

lemma thermalDir_speed_sq (G : Geo K) (A : Lab K) (r : ℝ) :
    dist (thermalDir G A r) 0 ^ 2 = r ^ 2 * rate G A := by
  have := (thermalDir G A r).dist_ray_base 0 zero_le_one
  rw [thermalDir_ray _ _ _ zero_le_one, one_mul, one_mul] at this
  rw [← this, dist_warm_sq, lon_zero, dist_self]
  ring


open HeatKick in
theorem heatSplitAPI : HeatSplitAPI where
  heat_split := by
    intro K G _ L B x l u t lo hi ht hw
    have k := plus (readDir G (.fst ..)) lo hi ht hw (by
      intro _ hs
      rw [readDir_ray _ _ hs, readLine_fst]
      exact (low_anchor G L (.id _) le_rfl).fst _)
    refine (k.swap ht (negGate L) ?_ _ (readDir_fst ..)).trans ?_
    · intro (a : L) m (b : L)
      change (((a:L) + (b + -a), m), b + -a + -(a + (b + -a))) = ((b, m), -a)
      rw [show (a:L) + (b + -a) = b by abel, show (b:L) + -a + -b = -a by abel]
    · rw [busemann_thermalDir, lon_anchor, thermalDir_speed_sq, entropy]
      exact le_of_eq (by ring)
  cool_split := by
    intro K G _ L B x l u t lo hi ht hw
    have k := minus (coolDir G (.fst ..)) lo hi ht hw (by
      intro _ hs
      rw [coolDir_ray _ _ hs, readLine_fst]
      exact (high_anchor G (Shift.reg L) le_rfl).onFst _)
    refine (k.swap ht (negGate L) ?_ _ (coolDir_fst ..)).trans ?_
    · intro (a : L) m (b : L)
      change (((a:L) + b + (b + -(a + b)), m), b + -(a + b)) = ((b, m), -a)
      rw [show (b:L) + -(a + b) = -a by abel, show (a:L) + b + -a = b by abel]
    · rw [busemann_thermalDir, lon_anchor, thermalDir_speed_sq]
      exact le_of_eq (by ring)

variable [Split G] {L : ALab K} {u : ℝ}

private lemma high_aux {x : State G (A.prod L.lab)}
    (h : High ((Shift.reg L).onSnd _) x u) :
    entropy (.fst ..) x + lon x ≤ u * rate G L.lab := by
  suffices lon x - u * rate G L.lab ≤ -entropy (.fst ..) x by linarith
  apply ge_of_tendsto (tendsto_lon_gradeAt x)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have k := ((splitRetraction_split G).high_snd (h.heat_keep (.fst ..) (fun _ _ => rfl) t)).lon_le
  dsimp only [gradeAt]
  rw [lon_warm]
  have hx := lon_split (heat (.fst ..) x t)
  rw [lon_heat _ _ ht] at hx
  linarith

lemma High.coolDir_le {x : State G A} {p : Piece A L.lab}
    (h : High (p.shift L) x u) :
    (coolDir G p).busemann 0 x ≤ u * rate G L.lab := by
  rw [busemann_coolDir, ← entropy_coord, ← lon_push p.compl.coord x]
  apply high_aux
  exact h.push _ _ (fun a b => congrArg (Gate.swap ..) (p.coord.apply_symm_apply _))

end OAI.NumberTheory.Langlands.EN
