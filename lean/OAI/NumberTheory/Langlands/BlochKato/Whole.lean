module

import OAI.NumberTheory.Langlands.BlochKato.Doubling
public import OAI.NumberTheory.Langlands.BlochKato.ReplicationReplica
import OAI.NumberTheory.Langlands.EN.EntropyPull
import OAI.NumberTheory.Langlands.EN.Geo.Core.GeoCore
import OAI.NumberTheory.Langlands.CAT0Completion
import OAI.Geometry.Langlands.Rescaled.CAT0Rescaled
import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.Langlands.EN.EntropyGeo
import OAI.NumberTheory.Langlands.UltraLimit
import OAI.NumberTheory.Langlands.UFrame.NSABasic
import OAI.NumberTheory.Langlands.UltraCAT0
import OAI.NumberTheory.Langlands.UltraLimit.UltraComplete
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Whole ultralimit geometry

Fixed (not necessarily finite) labels, exactly matched rates. Used
to construct the replica by closing the union of the stages.
-/



noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab UltraLimit _root_.Filter
open scoped NNReal Topology

variable {K : LabelKit}

structure Whole (K : LabelKit) where
  G : ℕ → Geo K
  s : ℕ → ℝ≥0
  cost : Lab K → ℝ
  exact_rate (n A) : (s n : ℝ)^2 * rate (G n) A = cost A

namespace Whole

variable (W : Whole K) {A B : Lab K}

abbrev Seq (A) := ∀ n, State (W.G n) A
abbrev lim (A) := UltraLimit UFrame.omega.ultra W.s (0 : W.Seq A)

def take (u : W.Seq A) : W.lim A :=
  Classical.epsilon (Represents u)

def act (e : Gate A B) (x : W.lim A) : W.lim B :=
  W.take fun n => push e (x.rep n)

def prod (x : W.lim A) (y : W.lim B) : W.lim (A.prod B) :=
  W.take fun n => x.rep n ⊗ₑ y.rep n

def translate (x : W.lim A) (t : ℝ) : W.lim A :=
  W.take fun n => warm (x.rep n) t

def longitude (x : W.lim A) : ℝ := pairing x (W.translate 0 1)

variable {W} {x : W.lim A} {y : W.lim B} {u : W.Seq A} {v : W.Seq B}

theorem take_of_bound (h : UltraBound UFrame.omega.ultra W.s 0 u) :
    Represents u (W.take u) :=
  Classical.epsilon_spec (p := Represents u) ⟨_, represents_mk u h⟩

theorem act_rep (e : Gate A B) (hx : Represents u x) :
    Represents (fun n => push e (u n)) (W.act e x) := by
  have h : Represents (fun n => push e (x.rep n)) (W.act e x) := by
    apply take_of_bound
    obtain ⟨C, h⟩ := x.represents_rep.bound
    exact ⟨C, by simpa only [Pi.zero_apply, dist_push_zero] using h⟩
  rw [h.represents_iff]
  simp only [dist_push]
  exact x.represents_rep.represents_iff.mp hx

theorem translate_rep (t) (hx : Represents u x) :
    Represents (fun n => warm (u n) t) (W.translate x t) := by
  have h : Represents (fun n => warm (x.rep n) t) (W.translate x t) := by
    apply take_of_bound
    apply x.represents_rep.bound.trans
    refine ⟨Real.sqrt (t^2 * W.cost A), Eventually.of_forall fun n => ?_⟩
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, dist_warm_self_sq, ← W.exact_rate n]
    exact le_of_eq (by ring)
  rw [h.represents_iff]
  simp only [dist_warm]
  exact x.represents_rep.represents_iff.mp hx

private theorem prod_dist {x' : W.lim A} {y' : W.lim B} {u' v'}
    (hx : Represents u x) (hy : Represents v y)
    (hx' : Represents u' x') (hy' : Represents v' y') :
    Tendsto (fun n => (W.s n : ℝ) * dist (u n ⊗ₑ v n) (u' n ⊗ₑ v' n)) UFrame.omega.f
      (𝓝 (Real.sqrt (dist x x' ^ 2 + dist y y' ^ 2))) := by
  refine (((hx.tendsto_dist hx').pow 2).add ((hy.tendsto_dist hy').pow 2)).sqrt.congr fun n => ?_
  rw [mul_pow, mul_pow, ← mul_add, ← dist_tens_sq, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (by positivity) dist_nonneg)]

theorem prod_rep (hx : Represents u x) (hy : Represents v y) :
    Represents (fun n => u n ⊗ₑ v n) (W.prod x y) := by
  have h : Represents (fun n => x.rep n ⊗ₑ y.rep n) (W.prod x y) := by
    apply take_of_bound
    have h := prod_dist x.represents_rep y.represents_rep
      (represents_zero (o := (0 : W.Seq A))) (represents_zero (o := (0 : W.Seq B)))
    simp only [Pi.zero_apply, zero_tens_zero] at h
    exact UltraBound.of_tendsto h
  rw [h.represents_iff]
  simpa using prod_dist hx hy x.represents_rep y.represents_rep

theorem longitude_lim (hx : Represents u x) :
    Tendsto (fun n => (W.s n : ℝ)^2 * lon (u n)) UFrame.omega.f (𝓝 (W.longitude x)) := by
  simp only [lon_eq]
  exact hx.pairing (translate_rep 1 represents_zero)

private theorem unique {z : W.lim A} {w}
    (hx : Represents u x) (hz : Represents w z) (e : ∀ n, u n = w n) :
    x = z :=
  (hx.congr (Eventually.of_forall e)).unique hz

variable (W)

private theorem dist_translate (x y : W.lim A) (t) :
    dist (W.translate x t) y ^ 2 =
      dist x y ^ 2 + 2*t*(W.longitude x - W.longitude y) + t^2*W.cost A := by
  have hx := x.represents_rep
  have hy := y.represents_rep
  refine tendsto_nhds_unique (((translate_rep t hx).tendsto_dist hy).pow 2)
    (((((hx.tendsto_dist hy).pow 2).add
      (((longitude_lim hx).sub (longitude_lim hy)).const_mul _)).add_const _).congr fun n => ?_)
  rw [mul_pow, mul_pow, dist_warm_sq, ← W.exact_rate n]
  ring

def geo : Geo K where
  carrier := W.lim
  complete _ := inferInstance
  cat _ := inferInstance
  unit := ⟨fun x y => unique x.represents_rep y.represents_rep fun _ => Subsingleton.elim ..⟩
  act := W.act
  prod := W.prod
  rate := W.cost
  translate := W.translate
  longitude := W.longitude
  act_refl x := unique (act_rep _ x.represents_rep) x.represents_rep fun _ => push_refl _
  act_trans _ _ x := unique (act_rep _ x.represents_rep) (act_rep _ (act_rep _ x.represents_rep))
    fun _ => push_trans ..
  act_zero _ := unique (act_rep _ represents_zero) represents_zero fun _ => push_zero ..
  dist_act e x y := by
    apply tendsto_nhds_unique
      ((act_rep e x.represents_rep).tendsto_dist (act_rep e y.represents_rep))
    simp only [dist_push]
    exact x.represents_rep.tendsto_dist y.represents_rep

  act_prod e f x y := unique
    (act_rep _ (prod_rep x.represents_rep y.represents_rep))
    (prod_rep (act_rep _ x.represents_rep) (act_rep _ y.represents_rep))
    fun _ => push_prod ..
  act_assoc x y z := unique
    (act_rep _ (prod_rep (prod_rep x.represents_rep y.represents_rep) z.represents_rep))
    (prod_rep x.represents_rep (prod_rep y.represents_rep z.represents_rep))
    fun _ => push_assoc ..
  act_swap x y := unique
    (act_rep _ (prod_rep x.represents_rep y.represents_rep))
    (prod_rep y.represents_rep x.represents_rep)
    fun _ => push_swap ..
  act_unit x := unique
    (act_rep _ (prod_rep x.represents_rep represents_zero))
    x.represents_rep
    fun _ => push_prodUnit ..
  prod_zero _ _ := unique
    (prod_rep represents_zero represents_zero)
    represents_zero
    fun _ => zero_tens_zero ..
  translate_add x s t := unique
    (translate_rep _ (translate_rep _ x.represents_rep))
    (translate_rep _ x.represents_rep)
    fun _ => warm_warm ..
  act_translate _ x _ := unique
    (act_rep _ (translate_rep _ x.represents_rep))
    (translate_rep _ (act_rep _ x.represents_rep))
    fun _ => push_warm ..
  translate_prod x y _ := unique
    (translate_rep _ (prod_rep x.represents_rep y.represents_rep))
    (prod_rep (translate_rep _ x.represents_rep) (translate_rep _ y.represents_rep))
    fun _ => warm_tens ..
  anchor_control e he s t h := unique
    (act_rep _ (prod_rep (translate_rep _ represents_zero) (translate_rep _ represents_zero)))
    (prod_rep (translate_rep _ represents_zero) (translate_rep _ represents_zero))
    fun _ => push_anchor_control _ _ (fun x => he x.1 x.2) h
  dist_prod x x' y y' := by
    rw [tendsto_nhds_unique
      ((prod_rep x.represents_rep y.represents_rep).tendsto_dist
        (prod_rep x'.represents_rep y'.represents_rep))
      (prod_dist x.represents_rep y.represents_rep x'.represents_rep y'.represents_rep)]
    exact Real.sq_sqrt (by positivity)
  longitude_zero A := by
    apply tendsto_nhds_unique (longitude_lim represents_zero)
    simp only [Pi.zero_apply, lon_zero, mul_zero]
    exact tendsto_const_nhds
  dist_translate := W.dist_translate

end Whole

namespace ReplicaCtor

open Geometry.Langlands Langlands

variable (d : PosReal) (G : Geo K) {A B : Lab K} {n m : ℕ}

def bath : Whole K where
  G n := G.pull (rep n)
  s n := ⟨repScale d n, (repScale_pos ..).le⟩
  cost A := d.val^2 * rate G A
  exact_rate n A := repScale_rate d G A n

variable {G}
variable (x y : State G (rep n A))

def inc : State (bath d G).geo A := (bath d G).take (repFurther x)

theorem inc_mem : Represents (X := fun n => State ((bath d G).G n) A)
    (repFurther x) (show (bath d G).lim A from inc d x) := by
  apply Whole.take_of_bound
  refine ⟨repScale d n * dist x 0, ?_⟩
  filter_upwards [UFrame.omega_le_atTop (eventually_ge_atTop n)] with m hm
  change repScale d m * dist (repFurther x m) 0 ≤ _
  rw [← repFurther_zero G A hm, repScale_dist_further _ _ _ hm]

theorem inc_dist : dist (inc d x) (inc d y) = repScale d n * dist x y :=
  tendsto_nhds_unique ((inc_mem d x).tendsto_dist (inc_mem d y))
    (tendsto_const_nhds.congr' (UFrame.omega_le_atTop
      ((eventually_ge_atTop n).mono fun _ h => (repScale_dist_further d x y h).symm)))

theorem inc_lon : lon (inc d x) = repScale d n ^ 2 * lon x :=
  tendsto_nhds_unique (Whole.longitude_lim (inc_mem d x))
    (tendsto_const_nhds.congr' (UFrame.omega_le_atTop
      ((eventually_ge_atTop n).mono fun _ h => (repScale_lon_further d x h).symm)))

theorem inc_tens (z : State G (rep n B)) : inc d (repTens x z) = inc d x ⊗ₑ inc d z :=
  ((inc_mem ..).congr (UFrame.omega_le_atTop
    ((eventually_ge_atTop n).mono fun _ h => repFurther_tens x z h))).unique
      (Whole.prod_rep (inc_mem ..) (inc_mem ..))

theorem inc_zero (G : Geo K) (A : Lab K) (n) : inc d (0 : State G (rep n A)) = 0 :=
  ((inc_mem ..).congr (UFrame.omega_le_atTop
    ((eventually_ge_atTop n).mono fun _ h => repFurther_zero G A h))).unique represents_zero

theorem inc_push (e : Gate A B) :
    inc d (push ((rep n).gate e) x) = push e (inc d x) :=
  ((inc_mem ..).congr (UFrame.omega_le_atTop
    ((eventually_ge_atTop n).mono fun _ h => repFurther_push x e h))).unique
      (Whole.act_rep e (inc_mem ..))

theorem inc_warm (t) : inc d (warm x t) = warm (inc d x) t :=
  ((inc_mem ..).congr (UFrame.omega_le_atTop
    ((eventually_ge_atTop n).mono fun _ h => repFurther_warm x t h))).unique
      (Whole.translate_rep t (inc_mem ..))

theorem inc_next : inc d (repNext x) = inc d x :=
  ((inc_mem ..).congr (UFrame.omega_le_atTop
    ((eventually_ge_atTop (n+1)).mono fun _ h => repFurther_next x h))).unique (inc_mem ..)

theorem inc_further (h : n ≤ m) : inc d (repFurther x m) = inc d x := by
  induction m, h using Nat.le_induction with
  | base => rw [repFurther_self]
  | succ m h ih => rw [repFurther_succ _ h, inc_next, ih]

theorem inc_isometry (G : Geo K) (A : Lab K) (n) :
    Isometry (fun x : Rescaled ⟨_, repScale_pos d n⟩ (State G (rep n A)) => inc d x.val) :=
  Isometry.of_dist_eq fun _ _ => inc_dist ..

variable (G)

def core : (bath d G).geo.Core where
  mem z := ∃ (n : ℕ) (x : State G (rep n _)), inc d x = z
  mem_zero A := ⟨0, _, inc_zero ..⟩
  mem_push e _ := by rintro ⟨_, _, rfl⟩; exact ⟨_, _, inc_push ..⟩
  mem_warm t := by rintro ⟨_, _, rfl⟩; exact ⟨_, _, inc_warm ..⟩

  mem_tens := by
    rintro A B _ _ ⟨n, x, rfl⟩ ⟨m, y, rfl⟩
    rw [← inc_further d x (le_max_left n m), ← inc_further d y (le_max_right n m)]
    exact ⟨_, _, inc_tens ..⟩
  mem_interp := by
    rintro A _ _ t ⟨n, x, rfl⟩ ⟨m, y, rfl⟩
    rw [← inc_further d x (le_max_left n m), ← inc_further d y (le_max_right n m)]
    exact ⟨_, _, (inc_isometry d G A (max n m)).interp
      ⟨repFurther x _⟩ ⟨repFurther y _⟩ t⟩

def data : ReplicaData G where
  geo := (core d G).geo
  embed x := (core d G).ofMem (x := inc d x) ⟨_, _, rfl⟩

theorem spec : IsReplica d G (data d G).geo (data d G).embed where
  dist_embed x y := inc_dist d x y
  embed_next x := Subtype.ext (inc_next d x)
  dense A := by
    apply ((core d G).dense A).mono
    rintro z ⟨n, x, e⟩
    exact Set.mem_iUnion.mpr ⟨n, x, Subtype.ext e⟩
  embed_zero n A := Subtype.ext (inc_zero d G A n)
  embed_push e x := Subtype.ext (inc_push d x e)
  embed_tens x y := Subtype.ext (inc_tens d x y)
  embed_warm x t := Subtype.ext (inc_warm d x t)
  rate A := rfl
  lon_embed x := inc_lon d x

theorem chosen : IsReplica d G (replica d G) (repEmbed d) :=
  Classical.epsilon_spec (p := fun D : ReplicaData G => IsReplica d G D.geo D.embed) ⟨_, spec d G⟩

theorem cone [IsCone G] : IsCone (replica d G) := by
  constructor
  intro A
  let X n := Rescaled ⟨_, repScale_pos d n⟩ (State G (rep n A))
  let f n (x : X n) := repEmbed d x.val
  have fi n : Isometry (f n) :=
    Isometry.of_dist_eq fun _ _ => (chosen d G).dist_embed ..
  have f0 n : f n 0 = 0 := (chosen d G).embed_zero ..
  have fd : DenseRange (fun x : Σ n, X n => f x.1 x.2) := by
    apply ((chosen d G).dense A).mono
    intro _ h
    obtain ⟨n, x, rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨⟨n, ⟨x⟩⟩, rfl⟩
  have fg {n m} (x : X n) (h : n ≤ m) : ∃ z, f n x = f m z := by
    induction m, h using Nat.le_induction with
    | base => exact ⟨_, rfl⟩
    | succ m _ ih =>
      obtain ⟨z, e⟩ := ih
      exact ⟨⟨repNext z.val⟩, e.trans ((chosen d G).embed_next z.val).symm⟩

  apply CAT0Cone.of_dense fd
  · rintro ⟨n, x⟩ ⟨m, y⟩ t lo hi
    obtain ⟨z, ez⟩ := fg x (le_max_left n m)
    obtain ⟨w, ew⟩ := fg y (le_max_right n m)
    dsimp only
    rw [ez, ew, ← f0 (max n m), ← (fi _).interp, ← (fi _).interp, (fi _).dist_eq, (fi _).dist_eq]
    exact CAT0Cone.similar z w t lo hi
  · rintro ⟨n, x⟩ r hr
    obtain ⟨z, hz⟩ := CAT0Cone.radial x r hr
    refine ⟨f n z, ?_⟩
    dsimp only
    rw [IsRadialPoint, ← f0 n, (fi _).dist_eq, (fi _).dist_eq, (fi _).dist_eq]
    exact hz

end ReplicaCtor

public theorem replicaAPI : ReplicaAPI where
  isReplica := ReplicaCtor.chosen
  cone := ReplicaCtor.cone

end OAI.NumberTheory.Langlands.BlochKato
