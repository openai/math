module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Cinder
public import OAI.NumberTheory.Langlands.BlochKato.SR.Torch
import OAI.NumberTheory.Langlands.BlochKato.SR.Trestle
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-!
# Lighting the torches

Positive-temperature flares identify activated-line readings. On
level-one activations, estimate leakage on the passive asymptote by
the residual bill.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

namespace Sky
variable (Y : Sky T)

@[instance_reducible] def star (o l) : Torch Y.g (T.spotlight o l) where
  side := o
  tip j := Y.zenith o j.right

abbrev Bright (l) := ∀ o, (Y.star o l).Lit

/-- Calibration defect on the passive asymptote. -/
def miss {o l b} (j : Join a (T.spotlight o l) b) (x) (s t) :=
  t-s + (Y.zenith o j.right).busemann (Y.g.split j x t) (Y.g.split j x s)

def Crackle (l : Fin 20) : Prop :=
  ∀ {a b : T.R} (o) (j : Join a (T.spotlight o l) b), ∀ x ∈ (Y.g.d a).dom,
    ∃ B, 0 ≤ B ∧ ∀ s,
      Y.miss j x s (s+1) ≤ B * Real.exp (-(3/2)*s)

namespace Ignited
variable {Y} (h : Y.Ignited) {o l} {b : T.R} (j : Join a (T.spotlight o l) b)
include h

lemma unit : dist (Y.zenith o j.right) 0 = 1 := (h.zenith j zero_lt_one).unit

omit h in
lemma miss_add (x s t r) :
    Y.miss j x s t + Y.miss j x t r = Y.miss j x s r := by
  unfold miss
  rw [← Tits.busemann_add _ (Y.g.split j x r) (Y.g.split j x t) (Y.g.split j x s)]
  ring

lemma miss_mem (x) {s t} (hst : s ≤ t) : Y.miss j x s t ∈ Set.Icc 0 (2*(t-s)) := by
  have l := (Y.zenith o j.right).abs_busemann (Y.g.split j x t) (Y.g.split j x s)
  rw [h.unit j,mul_one,dist_comm,h.split_dist j hst,abs_le] at l
  unfold miss; constructor <;> linarith

lemma miss_mono (x s) : Monotone (Y.miss j x s) := by
  intro t r htr
  rw [←miss_add j x s t r]
  exact le_add_of_nonneg_right (h.miss_mem j x htr).1

lemma bright_of_crackle (v : Y.Crackle l) : Y.Bright l := by
  intro o
  refine ⟨h.crown.ready,h.spot_mass _,?_,?_,?_,?_⟩
  · intro a b j; rw [show (Y.star o l).tip j = Y.zenith o j.right from rfl,h.unit j]; ring
  · intro a b j s hs
    have eq : side (Y.g.d b) (Y.star o l).opp = ((Y.G o).d b).v := by cases o <;> rfl
    rw [eq]
    change Raises _ _ ((Y.zenith o j.right).ray · s)
    refine rise_along ?_ hs
    intro x t ht
    rw [(h.zenith j zero_lt_one).buse,div_one,div_one]
    exact sub_nonpos.mpr ((h.flare _ _ zero_lt_one).prox _ t ht)
  · intro a c u w r j k z m s P Q x y
    have e : m.right = j.right.trans k.left := by ext; exact (s.two _).symm
    change (Y.zenith o m.right).busemann _ _ = (Y.zenith o j.right).busemann _ _
    rw [(h.zenith m zero_lt_one).buse,(h.zenith j zero_lt_one).buse,
      div_one,div_one,div_one,div_one,e]
    exact h.flare_ins zero_lt_one (h.zenith j zero_lt_one) k ..
  intro a b j x hx
  obtain ⟨C,c,g⟩ := v o j x hx
  exact ⟨C,c,fun s _ _ _ ht => (h.miss_mono j x s ht).trans (g s)⟩

lemma bright : Y.Bright 1 := by
  apply h.bright_of_crackle
  intro a b o j x hx
  have mem : x ∈ (side (Y.g.d a) o).dom := by cases o; exact hx.1; exact hx.2
  obtain ⟨C,c,p⟩ := stake_spark h.cpos (h.cinder_nonneg mem) (le_refl 0)
  refine ⟨C,c,fun s => p _ _ ?_ ?_⟩
  · exact ((h.miss_mem j x (le_add_of_nonneg_right zero_le_one)).2).trans (by linarith)
  intro m hm
  rw [miss, add_sub_cancel_left]
  rw [add_zero] at hm
  exact h.residual_at j mem hm

lemma glows (lit : Y.Bright l) {s} (hs : 0 < s) (x) :
    Y.Glow o (Y.pipes o j.right s) s ((Y.star o l).act j x) := by
  have eq : ((Y.G o).d b).v = side (Y.g.d b) (Y.star o l).opp := by cases o <;> rfl
  constructor
  · intro r t; rw [(lit o).metric]; simp
  · let y := (Y.star o l).act j x
    let f := Y.flare o j.right s
    have g {r t} (hrt : r ≤ t) : f (y t) - f (y r) = s * (r-t) := by
      have a := (Y.zenith o j.right).busemann_ray (y t) (sub_nonneg.mpr hrt)
      rw [show (Y.zenith o j.right).ray (y t) (t-r) = y r from (lit o).faces _ _ hrt,
        (h.zenith j hs).buse, h.unit j,←sub_div,div_eq_iff hs.ne'] at a
      exact a.trans (by ring)
    intro r t
    change f (y t)-f (y r) = _
    rcases le_total r t with b|b; exact g b; linear_combination -(g b)
  · intro r hr u v
    rw [eq,(lit o).env _ _ _ hr, (lit o).env _ _ _ hr]
  intro r hr u v
  rw [eq,(lit o).prox _ _ _ hr,(lit o).metric,(lit o).metric]; ring

lemma roof_calib (lit : Y.Bright l) {s} (hs : 0 < s) {f} (w : Y.stage.FaceSpot f) (x t u) :
    let a := (Y.star o l).act j x
    let b := (Y.roof o w).score ((Y.roof o w).fire j.right (Y.weft o w) s)
    b (a t) - b (a u) = s * (u-t) :=
  (h.flare _ _ hs).compact (h.glows j lit hs x) f w u t

lemma miss_tail (j : Join a (T.spotlight o 1) b) {x}
    (mem : x ∈ (side (Y.g.d a) o).dom) {s} {m : ℕ} (ms : 5*(m:ℝ) ≤ s) (t) :
    stakeW Y.C m * Y.miss j x s t ≤ 10 * Y.cinder o x := by
  let B := Y.cinder o x
  have Bp : 0 ≤ B := h.cinder_nonneg mem
  let w := stakeW Y.C
  have wp : ∀ i, 0 < w i := stakeW.pos h.cpos
  have one (i : ℕ) {r} (ir : 5*(i:ℝ) ≤ r) :
      w i * Y.miss j x r (r+1) ≤ B := by
    rw [miss,add_sub_cancel_left]; exact h.residual_at j mem ir
  obtain ⟨k,p⟩ := exists_nat_gt ((t-s)/5)
  have p' : t ≤ s + 5 * k := by linarith
  clear p
  induction k generalizing m s with
  | zero =>
    have z : Y.miss j x s s = 0 := by simp [miss]
    have le : t ≤ s := by simpa using p'
    exact (mul_nonpos_of_nonneg_of_nonpos (wp m).le ((h.miss_mono j x s le).trans_eq z)).trans
      (show 0 ≤ 10 * B by positivity)
  | succ k ih =>
    have a (d : ℕ) : w m * Y.miss j x s (s+d) ≤ d * B := by
      induction d with
      | zero => simp [miss]
      | succ d ih =>
        rw [Nat.cast_succ,←add_assoc,←miss_add _ _ _ (s+d), mul_add,add_mul,one_mul]
        exact add_le_add ih (one _ (by linarith))
    specialize a 5
    push_cast at a p'
    suffices u : w m * Y.miss j x (s+5) t ≤ 5*B by
      rw [←miss_add _ _ _ (s+5),mul_add]
      exact (add_le_add a u).trans_eq (by change _ = 10*B; ring)
    rcases le_total (Y.miss j x (s+5) t) 0 with g|g
    · exact (mul_nonpos_of_nonneg_of_nonpos (wp m).le g).trans (by positivity)
    have q : 2 * w m ≤ w (m+1) :=
      (mul_le_mul_of_nonneg_right (by norm_num) (wp m).le).trans (stakeW.step_lower h.cpos m)
    have f : 2 * w m * Y.miss j x (s+5) t ≤ 10*B :=
      (mul_le_mul_of_nonneg_right q g).trans (ih (by push_cast;linarith) (by linarith))
    linarith

lemma roof_leak (j : Join a (T.spotlight o 1) b) {x}
    (mem : x ∈ (side (Y.g.d a) o).dom)
    {f} (w : Y.stage.FaceSpot f) {s} (hs : 0 < s)
    {u} {m : ℕ} (mu : 5*(m:ℝ) ≤ u) (t) :
    let g := (Y.roof o w).score ((Y.roof o w).fire j.right (Y.weft o w) s)
    stakeW Y.C m * (t-u +
      (g (Y.g.split j x t) - g (Y.g.split j x u))/s) ≤ 10 * Y.cinder o x := by
  intro g
  have cw := stakeW.pos h.cpos m
  have speed : dist ((Y.star o 1).tip j) 0 ^ 2 = 1 := (h.bright o).speed j
  have lip (p q) : g q/s - g p/s ≤ dist ((Y.star o 1).tip j) 0 * dist p q := by
    have un : dist ((Y.star o 1).tip j) 0 = 1 := h.unit j
    rw [un,one_mul,←sub_div,div_le_iff₀' hs,dist_comm]
    exact (h.roof _ _).valid.fire_lip _ _ hs.le q p
  rw [← le_div_iff₀' cw,sub_div]
  suffices (t-u)*dist ((Y.star o 1).tip j) 0 ^ 2 +
      (g (Y.g.split j x t)/s - g (Y.g.split j x u)/s) ≤ 10*Y.cinder o x/stakeW Y.C m by
    rwa [speed,mul_one] at this
  refine leakage_compare (fun z => g z/s) lip ((h.bright o).faces j x)
    ?_ ((h.bright o).chills j x) ?_ u ?_ t
  · intro p q
    rw [speed,h.crown.ready.toLaw.split_dist,h.spot_mass,dist_self]; ring
  · intro p
    let y := (Y.star o 1).act j x
    have a : g (y 0) - g (y p) = s*(p-0) := h.roof_calib j h.bright hs w x 0 p
    rw [speed,mul_one]
    change g (y p)/s = g (y 0)/s-p
    field_simp
    linarith
  · intro v _
    rw [speed,mul_one, le_div_iff₀' cw]
    exact h.miss_tail j mem mu v

end Ignited
end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
