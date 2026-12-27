module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Deficit.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Loss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset


noncomputable section

/-!
## Restricted lattice inequalities

A restriction of an ambient lattice full on generic fiber. Several
restrictions on coprime windows give one such restriction. We develop
degrees under restrictions and a transfer inequality.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.FullSha.Terminal.Deficit

open _root_.CategoryTheory CategoryTheory SharedCat P2 P2.H

variable {A : Arith} {X Y Z : A.C}

/-- Full on generic fiber. -/
def Reserve (S : Subobject X) : Prop := liftCut S = ⊤

/-- Restricting to S. -/
def wall (S : Subobject X) (x : Cut X) : Subobject X := sat x ⊓ S

/-- Degree at a rational cut with the lattice restricted to S,
plus a fixed rate times rank. -/
def credit (r : ℝ) (S : Subobject X) (x : Cut X) := subdeg (wall S x) + r * size x

variable {S T : Subobject X} {x y : Cut X}

theorem wall_mono (h : S ≤ T) (hx : Rational x) (hy : Rational y) (hxy : x ≤ y) :
    wall S x ≤ wall T y := inf_le_inf (hx.sat_mono hy hxy) h

theorem credit_top (r : ℝ) (x : Cut X) :
    credit r ⊤ x = cutDeg x + r * size x := by
  rw [credit,wall,inf_top_eq]; rfl

namespace Reserve

theorem up (hs : Reserve S) (h : S ≤ T) : Reserve T :=
  top_unique (hs.ge.trans (liftCut_mono h))

theorem of_down (d : Depth A) (h : d.down X ≤ S) : Reserve S :=
  up (d.liftCut_down X) h

theorem lift (hs : Reserve S) (hx : Rational x) : liftCut (wall S x) = x := by
  rw [wall,liftCut_inf,hx.liftCut_sat,hs,inf_top_eq]

theorem score (hs : Reserve S) (r : ℝ) (hx : Rational x)
    (U : Subobject X) (hu : U ≤ S) (e : liftCut U = x) :
    subdeg U + r * size x ≤ credit r S x :=
  add_le_add (subdeg_le (le_inf (hx.le_sat_iff.mpr e.le) hu)
    (e.trans (hs.lift hx).symm)) le_rfl

theorem inf (hs : Reserve S) (ht : Reserve T) : Reserve (S ⊓ T) := by
  rw [Reserve,liftCut_inf,hs,ht,inf_idem]

theorem sort (hs : Reserve S) (ht : Reserve T) (r : ℝ)
    {I J : Subobject X} (i : S ⊓ T ≤ I) (j : S ⊔ T ≤ J)
    (hx : Rational x) (hy : Rational y) :
    credit r S x + credit r T y ≤ credit r I (x ⊓ y) + credit r J (x ⊔ y) := by
  have wi : wall S x ⊓ wall T y ≤ I := (inf_le_inf inf_le_right inf_le_right).trans i
  have wj : wall S x ⊔ wall T y ≤ J := (sup_le_sup inf_le_right inf_le_right).trans j
  refine le_trans ?_ (add_le_add
    (((hs.inf ht).up i).score r (hx.inf hy) _ wi (by rw [liftCut_inf,hs.lift hx,ht.lift hy]))
    ((hs.up (le_sup_left.trans j)).score r (hx.sup hy) _ wj (by
      rw [liftCut_sup,hs.lift hx,ht.lift hy])))
  unfold credit
  linarith only [subdeg_modular (wall S x) (wall T y),
    congrArg (r * ·) (size_inf_add_size_sup x y)]

theorem incr (hs : Reserve S) (h : S ≤ T) (r : ℝ) (hx : Rational x) (hy : Rational y)
    (hxy : x ≤ y) :
    credit r S y - credit r S x ≤ credit r T y - credit r T x := by
  have le := hs.sort (hs.up h) r inf_le_left (sup_le h le_rfl) hy hx
  rw [inf_of_le_right hxy,sup_of_le_left hxy] at le
  linarith only [le]

/-- Transport of increments along a generic surjection, factoring both
maps through a proxy. At the source take preimage. -/
theorem transfer [Bundle Y] (hs : Reserve S) {T : Subobject Y} (ht : Reserve T) (r : ℝ)
    (f : X ⟶ Z) (j : Y ⟶ Z) [Mono j] (d : Depth A)
    {w z : Cut Y} (hx : Rational x) (hw : Rational w)
    (gen : pushCut f x = pushCut j w)
    (intg : (wall S x).push f ≤ (d.onSub (wall T w)).push j)
    (hz : Rational z) (h : z ≤ w) :
    credit r S x - credit r S (x ⊓ pullCut f (pushCut j z)) ≤
      credit r T w - credit r T z - (size w - size z) * d.cost := by
  let P v := (d.onSub (wall T v)).push j
  have generic {v} (hv : Rational v) : liftCut (P v) = pushCut j v := by
    rw [liftCut_push,Depth.liftCut_onSub,ht.lift hv]
  have degree {v} (hv : Rational v) :
      subdeg (P v) = subdeg (wall T v) - size v * d.cost := by
    rw [subdeg_push_mono, Depth.subdeg_onSub, ← size_liftCut, ht.lift hv]
  have join : pushCut f x ⊔ pushCut j z = pushCut j w := by
    rw [gen,sup_of_le_left (pushCut_mono j h)]
  have large : subdeg ((wall S x).push f ⊔ P z) ≤ subdeg (P w) := by
    apply subdeg_le (sup_le intg (Subobject.push_mono j (d.onSub_mono
      (wall_mono le_rfl hz hw h))))
    rw [liftCut_sup, generic hw, generic hz, liftCut_push, hs.lift hx, join]
  have small := hs.score r (hx.inf ((hz.push j).pull f)) (wall S x ⊓ (P z).pull f)
    (inf_le_left.trans inf_le_right) (by rw [liftCut_inf,hs.lift hx,liftCut_pull,generic hz])
  have mass := size_cut_exchange f x (pushCut j z)
  rw [join, size_pushCut_mono, size_pushCut_mono] at mass
  unfold credit at small ⊢
  linarith only [degree hw,degree hz,large,small,subdeg_exchange f (wall S x) (P z),
    congrArg (r * ·) mass]

end Reserve

theorem credit_down [Bundle X] (d : Depth A) (hx : Rational x) :
    credit d.cost (d.down X) x = cutDeg x := by
  rw [credit,wall,inf_comm, ← d.onSub_of_saturated _ hx.saturated,
    Depth.subdeg_onSub, ← size_liftCut,hx.liftCut_sat,mul_comm (size x),sub_add_cancel]
  rfl

section CRT
variable {ι : Type*} {s : Finset ι} {d : ι → Depth A}
variable (pair : (s : Set ι).Pairwise (fun i j => (d i).Coprm (d j)))
variable (L : ι → Subobject X) (bound : ∀ i ∈ s, (d i).down X ≤ L i)
include pair bound

theorem down_le_inf : (∑ i ∈ s, d i).down X ≤ s.inf L := by
  rw [Depth.down_finset_sum pair]
  exact Finset.inf_mono_fun bound

theorem reserve_inf : Reserve (s.inf L) :=
  .of_down _ (down_le_inf pair L bound)

theorem loss_inf (R : Subobject X) :
    subdeg R - subdeg (R ⊓ s.inf L) =
      ∑ i ∈ s, (subdeg R - subdeg (R ⊓ L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have pair' := pair.mono (show (s : Set ι) ⊆ _ from fun _ => Finset.mem_insert_of_mem)
    have b : ∀ j ∈ s, _ := fun j h => bound j (Finset.mem_insert_of_mem h)
    have c : (d i).Coprm (∑ j ∈ s, d j) :=
      Depth.coprm_sum_right fun j h => pair (Finset.mem_insert_self ..)
        (Finset.mem_insert_of_mem h) (by rintro rfl; contradiction)
    have span : R ⊓ L i ⊔ R ⊓ s.inf L = R := by
      refine le_antisymm (sup_le inf_le_left inf_le_left) ((c.onSub_sup R).ge.trans ?_)
      refine sup_le_sup (le_inf (Depth.onSub_le ..) ?_) (le_inf (Depth.onSub_le ..) ?_)
      · exact (Depth.onSub_le_down ..).trans (bound i (Finset.mem_insert_self ..))
      · exact (Depth.onSub_le_down ..).trans (down_le_inf pair' L b)
    have mod := subdeg_modular (R ⊓ L i) (R ⊓ s.inf L)
    rw [span, show R ⊓ L i ⊓ (R ⊓ s.inf L) = R ⊓ (L i ⊓ s.inf L) from by ac_rfl] at mod
    rw [Finset.inf_insert,Finset.sum_insert hi, ← ih pair' b]
    linarith only [mod]

theorem credit_inf (r : ℝ) (x : Cut X) :
    credit r (s.inf L) x = cutDeg x + r * size x -
      ∑ i ∈ s, (cutDeg x - subdeg (wall (L i) x)) := by
  change _ = subdeg (sat x) + _ - ∑ i ∈ s, (subdeg (sat x) - _)
  unfold credit wall
  rw [← loss_inf pair L bound]
  ring

end CRT
end BSD.FullSha.Terminal.Deficit

/-!
## Lattice for a family of targets

Vary the spectator subobject on each event. This gives a full lattice,
and a supermodular payoff function. We compute it on invariant
cylinders, and show it includes the public payoff as a special case.
-/

namespace BSD.FullSha.Terminal.Deficit
open _root_.CategoryTheory CategoryTheory MonoidalCategory SharedCat P2 P2.H

variable {A : Arith} {X Y X' M : A.C} {ι : Type} [Fintype ι]

open Subobject

theorem down_pair (d : Depth A) (X Y : A.C) :
    d.down (X ⊗ Y) = (⊤ : Subobject X).tensor (d.down Y) := by
  have e : Limits.imageSubobject (𝟙 X) = ⊤ := image_eq_top_iff.mpr inferInstance
  rw [d.down_tensor,← e,Depth.down,tensor_image,id_tensorHom]

theorem down_pair' (d : Depth A) (X Y : A.C) :
    d.down (X ⊗ Y) = (d.down X).tensor (⊤ : Subobject Y) := by
  rw [← d.push_down_of_epi (β_ Y X).hom,down_pair,push_tensor_braiding]

theorem on_pair (d : Depth A) (X : A.C) (N : Subobject Y) :
    d.onSub ((⊤ : Subobject X).tensor N) = (d.down X).tensor N := by
  have e : push N.arrow ⊤ = N := by simp
  conv_lhs => rw [← e, ← push_tensor_whiskerLeft, d.onSub_push,
      tensor_top_top,d.onSub_top,down_pair', push_tensor_whiskerLeft,e]

section
variable (u : Gate X M)

/-- One constraint. -/
def arm (N : Subobject M) : Subobject (X ⊗ M) :=
  push u.hom ((⊤ : Subobject X).tensor N)

theorem arm_mono {N P : Subobject M} (h : N ≤ P) : arm u N ≤ arm u P :=
  push_mono _ (tensor_mono le_rfl h)

theorem arm_inf [Bundle X] (N P : Subobject M) : arm u (N ⊓ P) = arm u N ⊓ arm u P := by
  unfold arm
  have eq : (⊤ : Subobject X).tensor (N ⊓ P) =
      (⊤ : Subobject X).tensor N ⊓ (⊤ : Subobject X).tensor P := by
    simp only [top_tensor]
    exact fmap_inf (tensorLeft X) N P
  rw [eq,push_inf]

theorem arm_down (d : Depth A) : arm u (d.down M) = d.down (X ⊗ M) := by
  rw [arm,← down_pair,d.push_down_of_epi]

theorem arm_cyl [Bundle M] {s : Cut X} (hs : Rational s) (hu : u.Preserves s)
    (N : Subobject M) :
    wall (arm u N) (s ⊗ₖ ⊤) = push u.hom ((sat s).tensor N) := by
  rw [wall,arm,← hu.eq,(hs.tensor (rational_top M)).sat_push_iso,
    hs.sat_tensor_top,← push_inf, ← hs.saturated.tensor_eq_inf]

end

variable (e : Events A ι) (U : ι → Gate X M)

def pool (N : ι → Subobject M) : Subobject (X ⊗ M) :=
  Finset.univ.inf fun i => arm (U i) (N i)

def price (N : ι → Subobject M) := credit e.θ (pool U N)

def Valid (N : ι → Subobject M) : Prop := ∀ i, (e.depth i).down M ≤ N i

variable {e} {N P : ι → Subobject M} {z w : Cut (X ⊗ M)}

theorem pool_mono (h : N ≤ P) : pool U N ≤ pool U P :=
  Finset.inf_mono_fun fun i _ => arm_mono _ (h i)

theorem pool_inf [Bundle X] :
    pool U (N ⊓ P) = pool U N ⊓ pool U P := by
  apply le_antisymm (le_inf (pool_mono U inf_le_left) (pool_mono U inf_le_right))
  unfold pool
  refine Finset.le_inf fun i hi => ?_
  rw [Pi.inf_apply,arm_inf]
  exact inf_le_inf (Finset.inf_le hi) (Finset.inf_le hi)

namespace Valid

variable (hN : Valid e N)
include hN

theorem bound (i) : (e.depth i).down (X ⊗ M) ≤ arm (U i) (N i) :=
  (arm_down (U i) _).ge.trans (arm_mono _ (hN i))

theorem reserve : Reserve (pool U N) :=
  reserve_inf (e.coprm_on _) _ (fun i _ => hN.bound U i)

theorem up (h : N ≤ P) : Valid e P := fun i => (hN i).trans (h i)

theorem inf (hP : Valid e P) : Valid e (N ⊓ P) :=
  fun i => le_inf (hN i) (hP i)

theorem mass_one (hM : mass M = 1) (i) : mass (N i : A.C) = 1 := by
  rw [← size_liftCut,Reserve.of_down _ (hN i),size_top]
  exact hM

theorem expand (z : Cut (X ⊗ M)) :
    price e U N z = cutDeg z + e.θ * size z -
      ∑ i, (cutDeg z - subdeg (wall (arm (U i) (N i)) z)) :=
  credit_inf (e.coprm_on _) _ (fun i _ => hN.bound U i) _ z

theorem sort [Bundle X] (hP : Valid e P) (hz : Rational z) (hw : Rational w) :
    price e U N z + price e U P w ≤
      price e U (N ⊓ P) (z ⊓ w) + price e U (N ⊔ P) (z ⊔ w) :=
  (hN.reserve U).sort (hP.reserve U) _ (pool_inf U).ge
    (sup_le (pool_mono U le_sup_left) (pool_mono U le_sup_right)) hz hw

theorem cyl [Bundle X] [Neutral M] (hM : mass M = 1)
    {s : Cut X} (hs : Rational s) (hu : ∀ i, (U i).Preserves s) :
    price e U N (s ⊗ₖ ⊤) = cutDeg s + size s * (e.θ + ∑ i, subdeg (N i)) := by
  rw [hN.expand U]
  have st : size (⊤ : Cut M) = 1 := (size_top _).trans hM
  rw [hs.cutDeg_tensor_top,hM,deg_eq_zero M,mul_zero,mul_one,zero_add,size_tensorCut,st,mul_one]
  have eq (i) : cutDeg s - subdeg (wall (arm (U i) (N i)) (s ⊗ₖ ⊤)) =
      -(size s * subdeg (N i)) := by
    rw [arm_cyl _ hs (hu i),subdeg_push_mono,subdeg_tensor,hN.mass_one hM i,
      ← size_liftCut,hs.liftCut_sat,subdeg_sat]
    ring
  simp_rw [eq]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

end Valid

section Local

variable (d : Depth A)

/-- A spectator lattice saturated on y modulo a window. -/
def lamp (y : Cut M) : Subobject M := d.down M ⊔ sat y

theorem arm_lamp [Bundle X] (u : Gate X M) {y : Cut M} (hy : Rational y) :
    arm u (lamp d y) = d.down (X ⊗ M) ⊔ sat (u.target y) := by
  rw [arm,lamp,tensor_sup,push_sup,← down_pair,d.push_down_of_epi,Gate.target,
    ((rational_top X).tensor hy).sat_push_iso,hy.sat_top_tensor]

theorem lamp_pull (y : Cut M) : lamp d y = pull (d.π M) (d.spec y) := by
  rw [lamp,Depth.spec,pull_push,d.kernel_π]

theorem pull_deg [Neutral M] (hM : mass M = 1) (T : Subobject (d.red M)) :
    subdeg (pull (d.π M) T) = size T - d.cost := by
  have eq := d.size_push_π (pull (d.π M) T)
  have le : d.down M ≤ pull (d.π M) T := by rw [← d.kernel_π]; exact kernel_le_pull ..
  rw [push_pull_of_epi,inf_of_le_right le,d.subdeg_down,hM,deg_eq_zero M] at eq
  linarith only [eq]

theorem lamp_deg [Neutral M] (hM : mass M = 1) {y : Cut M} (hy : Rational y) :
    subdeg (lamp d y) = (size y - 1) * d.cost := by
  rw [lamp_pull,pull_deg d hM,d.size_spec hy]
  ring

end Local

variable (e)

/-- Constraints testing y on every event. -/
def lights (y : Cut M) := fun i => lamp (e.depth i) y

theorem valid (y : Cut M) : Valid e (lights e y) := fun _ => le_sup_left

variable [Bundle X] [Neutral M] {y : Cut M}

theorem payoff_eq (hy : Rational y) (hz : Rational z) :
    payoff e U y z = price e U (lights e y) z := by
  let s := size z - mass X * size y
  have eq (i) :
      dist ((e.depth i).spec z) ((e.depth i).spec ((U i).target y)) =
        2 * (cutDeg z - subdeg (wall (arm (U i) (lights e y i)) z)) -
        s * (e.depth i).cost := by
    have le :
        cutDeg z - subdeg (wall (arm (U i) (lights e y i)) z) =
          dirDist ((e.depth i).spec z) ((e.depth i).spec ((U i).target y)) := by
      rw [wall,lights,arm_lamp _ _ hy]
      exact ((e.depth i).gap_eq (sat z) (sat ((U i).target y))).symm
    rw [le,dist_eq_dirDist_add,dirDist,dirDist,(e.depth i).size_spec hz,
      (e.depth i).size_spec ((U i).rational_target hy),(U i).size_target,inf_comm]
    unfold s
    ring
  rw [payoff,(valid e y).expand U z]
  simp_rw [eq]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,e.sum_cost]
  unfold s
  ring

theorem payoff_super (hy : Rational y) (hz : Rational z) (hw : Rational w) :
    payoff e U y z + payoff e U y w ≤ payoff e U y (z ⊓ w) + payoff e U y (z ⊔ w) := by
  rw [payoff_eq e U hy hz,payoff_eq e U hy hw,
    payoff_eq e U hy (hz.inf hw),payoff_eq e U hy (hz.sup hw)]
  simpa only [sup_idem,inf_idem] using (valid e y).sort U (valid e y) hz hw

variable (hM : mass M = 1) (hy : Rational y)
include hM hy

theorem payoff_cyl {s : Cut X} (hs : Rational s) (hu : ∀ i, (U i).Preserves s) :
    payoff e U y (s ⊗ₖ ⊤) = cutDeg s + e.θ * (2 * size y - 1) * size s := by
  rw [payoff_eq e U hy (hs.tensor (rational_top M)),(valid e y).cyl U hM hs hu]
  simp only [lights,lamp_deg _ hM hy,← Finset.mul_sum,e.sum_cost]
  ring

theorem eligible_payoff {s : Cut X} (hs : Eligible U s) :
    payoff e U y (s ⊗ₖ ⊤) = e.θ * (2 * size y - 1) * size s := by
  rw [payoff_cyl e U hM hy hs.1.rational hs.2, hs.1.cutDeg_zero, zero_add]

theorem payoff_bot : payoff e U y ⊥ = 0 := by
  rw [← bot_tensorCut X (⊤ : Cut M), payoff_cyl e U hM hy (rational_bot X)
    (fun i => (U i).preserves_bot),size_bot,mul_zero,add_zero,cutDeg_bot]

theorem payoff_top : payoff e U y ⊤ = deg X + e.θ * (2 * size y - 1) * mass X := by
  rw [← tensorCut_top_top X M,payoff_cyl e U hM hy (rational_top X)
    (fun i => (U i).preserves_top),cutDeg_top,size_top]
  rfl

end BSD.FullSha.Terminal.Deficit

/-!
## The commutator bound

We bound the credit increments on eligible slabs, using either side's
constraints. Applying both bounds after sorting with a commutator
translate gives the estimate we need.
-/

namespace BSD.FullSha.Terminal.Deficit
open _root_.CategoryTheory CategoryTheory MonoidalCategory SharedCat P2 P2.H Subobject

variable {A : Arith} {ι : Type} [Fintype ι] {X M : A.C} [Neutral X] [Neutral M]
  {e : Events A ι} {U : ι → Gate X M} {N P : ι → Subobject M}
  {z : Cut (X ⊗ M)} {a b : Cut X} {y : Cut M}

-- Side truncation. The total depth on one side gives a lower
-- restriction there; its cost exactly cancels the rank term.
variable (e)

def total (s : Bool) : Depth A := ∑ i with e.side i = s, e.depth i

def half (s : Bool) (N : ι → Subobject M) : ι → Subobject M :=
  fun i => if e.side i = s then N i else ⊤

def rate (s : Bool) (N : ι → Subobject M) : ℝ :=
  e.θ + ∑ i with e.side i = s, subdeg (N i)

variable {e}

theorem total_cost (s : Bool) : (total e s).cost = e.θ := by
  rw [total,Depth.cost_sum,e.sum_side]

omit [Neutral M] in
theorem le_half (s : Bool) : N ≤ half e s N := by
  intro i; unfold half; split <;> simp

omit [Neutral X] [Neutral M] in
theorem total_half (hN : Valid e N) (s : Bool) :
    (total e s).down (X ⊗ M) ≤ pool U (half e s N) := by
  unfold pool
  refine Finset.le_inf fun i _ => ?_
  unfold half
  split
  · rename_i hi
    rw [total,Depth.down_finset_sum (e.coprm_on _)]
    exact Finset.inf_le_of_le (by simp [hi]) (hN.bound U i)
  · rw [arm,tensor_top_top,push_top,image_eq_top_iff.mpr inferInstance]
    exact le_top

theorem half_cyl (hM : mass M = 1) (hN : Valid e N) (s : Bool) (ha : Eligible U a) :
    price e U (half e s N) (a ⊗ₖ ⊤) = size a * rate e s N := by
  rw [(hN.up (le_half s)).cyl U hM ha.1.rational ha.2,ha.1.cutDeg_zero,zero_add,
    rate,Finset.sum_filter]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold half
  split
  · rfl
  · rw [subdeg_top,deg_eq_zero]

theorem cap (hM : mass M = 1) (hN : Valid e N) (s : Bool) (h : Slab U a b)
    (hz : Rational z) (ha : a ⊗ₖ ⊤ ≤ z) (hb : z ≤ b ⊗ₖ ⊤) :
    price e U N z - price e U N (a ⊗ₖ ⊤) ≤ (size b - size a) * rate e s N := by
  calc
    _ ≤ price e U (half e s N) z - price e U (half e s N) (a ⊗ₖ ⊤) :=
      (hN.reserve U).incr (pool_mono U (le_half s)) _
        (h.1.1.rational.tensor (rational_top M)) hz ha
    _ ≤ price e U (half e s N) (b ⊗ₖ ⊤) - price e U (half e s N) (a ⊗ₖ ⊤) := by
      have cb := h.2.1.1.tensor (clear_top M)
      refine sub_le_sub ?_ le_rfl
      rw [← sub_nonneg,price,← total_cost (e := e) s]
      apply le_trans _ ((Reserve.of_down _ le_rfl).incr (total_half hN s) _ hz cb.rational hb)
      rw [credit_down _ cb.rational, credit_down _ hz, cb.cutDeg_zero, sub_nonneg]
      exact cutDeg_nonpos _
    _ = _ := by rw [half_cyl hM hN s h.2.1,half_cyl hM hN s h.1,sub_mul]

theorem base_mod (hM : mass M = 1) (hN : Valid e N) (hP : Valid e P)
    (ha : Eligible U a) :
    price e U (N ⊓ P) (a ⊗ₖ ⊤) + price e U (N ⊔ P) (a ⊗ₖ ⊤) =
      price e U N (a ⊗ₖ ⊤) + price e U P (a ⊗ₖ ⊤) := by
  rw [(hN.inf hP).cyl U hM ha.1.rational ha.2,
    (hN.up le_sup_left).cyl U hM ha.1.rational ha.2,
    hN.cyl U hM ha.1.rational ha.2, hP.cyl U hM ha.1.rational ha.2,
    ha.1.cutDeg_zero, zero_add, zero_add, zero_add, zero_add, ← mul_add, ← mul_add]
  congr 1
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  conv_rhs => rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (add_comm ..).trans (subdeg_modular (N i) (P i))

variable {π : Gate X M}

omit [Neutral X] [Neutral M] in
theorem move (hN : Valid e N) (hP : Valid e P)
    (t : ∀ i, push π.hom (arm (U i) (N i)) = arm (U i) (P i))
    (hz : Rational z) :
    price e U P (pushCut π.hom z) = price e U N z := by
  rw [hP.expand U,hN.expand U,hz.cutDeg_push_iso,size_pushCut_mono]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wall,← t i,hz.sat_push_iso,← push_inf,subdeg_push_mono]
  rfl

theorem both (hM : mass M = 1) (hN : Valid e N) (hP : Valid e P)
    (t : ∀ i, push π.hom (arm (U i) (N i)) = arm (U i) (P i)) (h : Slab U a b)
    (fa : π.Preserves a) (fb : π.Preserves b)
    (hz : Rational z) (ha : a ⊗ₖ ⊤ ≤ z) (hb : z ≤ b ⊗ₖ ⊤) :
    2 * (price e U N z - price e U N (a ⊗ₖ ⊤)) ≤
      (size b - size a) * (rate e true (N ⊓ P) + rate e false (N ⊔ P)) := by
  have ma := pushCut_mono π.hom ha
  have mb := pushCut_mono π.hom hb
  rw [fa.eq] at ma
  rw [fb.eq] at mb
  have eq := move hN hP t (h.1.1.rational.tensor (rational_top M))
  rw [fa.eq] at eq
  have rp := hz.push π.hom
  have v : Valid e (N ⊔ P) := hN.up le_sup_left
  linarith only [eq, move hN hP t hz, base_mod hM hN hP h.1, hN.sort U hP hz rp,
    cap hM (hN.inf hP) true h (hz.inf rp) (le_inf ha ma) (inf_le_left.trans hb),
    cap hM v false h (hz.sup rp) (ha.trans le_sup_left) (sup_le hb mb)]

variable (hM : mass M = 1) (hy : Rational y)
include hM hy

theorem rate_base (s : Bool) (h : ∀ i, e.side i = s → N i = lights e y i) :
    rate e s N = e.θ * size y := by
  have k : rate e s N =
      e.θ + ∑ i with e.side i = s, (size y - 1) * (e.depth i).cost := by
    rw [rate]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      rw [h i (Finset.mem_filter.mp hi).2,lights,lamp_deg _ hM hy]
  rw [k,← Finset.mul_sum,e.sum_side]
  ring

theorem charge_nonneg (h : Slab U a b)
    (hz : Rational z) (ha : a ⊗ₖ ⊤ ≤ z) (hb : z ≤ b ⊗ₖ ⊤) :
    0 ≤ charge e U y a b z := by
  have c := cap hM (valid e y) true h hz ha hb
  rw [← payoff_eq e U hy hz,← payoff_eq e U hy (h.1.1.rational.tensor (rational_top M)),
    eligible_payoff e U hM hy h.1,rate_base hM hy true (fun _ _ => rfl)] at c
  unfold charge
  linarith only [c]

variable {σ : M ≅ M}

theorem rate_low
    (h : ∀ i, e.side i = true →
      N i = lights e y i ⊓ lights e (pushCut σ.hom y) i) :
    rate e true N ≤ e.θ * size (y ⊓ pushCut σ.hom y) - 2 * cutDeg y := by
  let w := pushCut σ.hom y
  have eq : rate e true N =
      ∑ i with e.side i = true, size ((e.depth i).spec y ⊓ (e.depth i).spec w) := by
    rw [rate, ← e.sum_side true, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h i (Finset.mem_filter.mp hi).2]
    unfold lights
    rw [lamp_pull,lamp_pull,← pull_inf,pull_deg _ hM,add_sub_cancel]
  rw [eq]
  have le := Depth.sum_intersection_loss (s := Finset.univ.filter (fun i => e.side i = true))
    hy (show Rational w from hy.push _) (e.coprm_on _)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, e.sum_side] at le
  change _ ≤ _ * size (y ⊓ w) - _
  linarith only [le,cutDeg_nonpos (y ⊓ w),cutDeg_nonpos (y ⊔ w),
    show cutDeg w = cutDeg y from hy.cutDeg_push_iso σ.hom]

theorem charge_lower (comm : e.Comm U π σ y) (h : Slab U a b)
    (fa : π.Preserves a) (fb : π.Preserves b)
    (hz : Rational z) (ha : a ⊗ₖ ⊤ ≤ z) (hb : z ≤ b ⊗ₖ ⊤) :
    (e.θ/4 * dist y (pushCut σ.hom y) + cutDeg y) * (size b - size a)
      ≤ charge e U y a b z := by
  let w i := if e.side i then pushCut σ.hom y else y
  let P i := lights e (w i) i
  have t (i) :
      push π.hom (arm (U i) (lights e y i)) = arm (U i) (P i) := by
    have rw' : Rational (w i) := by unfold w; split; exact hy.push _; exact hy
    unfold P lights
    rw [arm_lamp _ _ hy,arm_lamp _ _ rw',push_sup,Depth.push_down_of_epi,
      ← ((U i).rational_target hy).sat_push_iso,comm i]
  have low := rate_low (N := lights e y ⊓ P) (σ := σ) (e := e) hM hy
    (fun i hi => by simp only [Pi.inf_apply,P,w,hi,↓reduceIte])
  have base := rate_base (N := lights e y ⊔ P) (e := e) hM hy false
    (fun i hi => by simp [P,w,hi])
  have v : Valid e P := fun _ => le_sup_left
  have c := both hM (valid e y) v t h fa fb hz ha hb
  rw [base,← payoff_eq e U hy hz,← payoff_eq e U hy (h.1.1.rational.tensor (rational_top M)),
    eligible_payoff e U hM hy h.1] at c
  have le := sub_nonneg.mpr (size_mono h.2.2)
  rw [dist_eq_dirDist_add,dirDist,dirDist,size_pushCut_mono,inf_comm (pushCut _ _)]
  unfold charge
  linarith only [c, mul_le_mul_of_nonneg_left low le]

/-! ### Deficit bounds -/

omit hM hy [Neutral X] [Neutral M] in
theorem le_δ (h : Slab U a b) {t : ℝ}
    (k : ∀ z, Rational z → a ⊗ₖ ⊤ ≤ z → z ≤ b ⊗ₖ ⊤ → t ≤ charge e U y a b z) :
    t ≤ δ e U y a b := by
  apply le_csInf
  · exact ⟨_,_,h.1.1.rational.tensor (rational_top M),le_rfl,tensorCut_mono h.2.2 le_rfl,rfl⟩
  · rintro _ ⟨z,hz,i,j,rfl⟩
    exact k z hz i j

theorem δ_charge (h : Slab U a b) (hz : Rational z)
    (ha : a ⊗ₖ ⊤ ≤ z) (hb : z ≤ b ⊗ₖ ⊤) :
    δ e U y a b ≤ charge e U y a b z := by
  refine csInf_le ⟨0,?_⟩ ⟨z,hz,ha,hb,rfl⟩
  rintro _ ⟨w,hw,i,j,rfl⟩
  exact charge_nonneg hM hy h hw i j

theorem nonneg (h : Slab U a b) : 0 ≤ δ e U y a b :=
  le_δ h (fun _ => charge_nonneg hM hy h)

theorem lower (comm : e.Comm U π σ y) (h : Slab U a b)
    (fa : π.Preserves a) (fb : π.Preserves b) :
    (e.θ/4 * dist y (pushCut σ.hom y) + cutDeg y) * (size b - size a) ≤ δ e U y a b :=
  le_δ h (fun _ => charge_lower hM hy comm h fa fb)

theorem diag (ha : Eligible U a) : δ e U y a a = 0 := by
  have h : Slab U a a := ⟨ha,ha,le_rfl⟩
  apply le_antisymm _ (nonneg hM hy h)
  apply (δ_charge hM hy h (ha.1.rational.tensor (rational_top M)) le_rfl le_rfl).trans
  rw [charge,eligible_payoff e U hM hy ha]
  exact le_of_eq (by ring)

variable {c d : Cut X}

theorem submod (h : Slab U a b) (k : Slab U c d) :
    δ e U y (a ⊓ c) (b ⊓ d) + δ e U y (a ⊔ c) (b ⊔ d) ≤
      δ e U y a b + δ e U y c d := by
  rw [← sub_le_iff_le_add]
  refine le_δ h fun z hz ha hb => ?_
  rw [sub_le_comm]
  refine le_δ k fun w hw hc hd => ?_
  rw [sub_le_iff_le_add']
  apply (add_le_add
    (δ_charge hM hy
      ⟨h.1.inf k.1,h.2.1.inf k.2.1,inf_le_inf h.2.2 k.2.2⟩ (hz.inf hw)
      (by rw [inf_tensorCut]; exact inf_le_inf ha hc)
      (by rw [inf_tensorCut]; exact inf_le_inf hb hd))
    (δ_charge hM hy
      ⟨h.1.sup k.1,h.2.1.sup k.2.1,sup_le_sup h.2.2 k.2.2⟩ (hz.sup hw)
      (by rw [sup_tensorCut]; exact sup_le_sup ha hc)
      (by rw [sup_tensorCut]; exact sup_le_sup hb hd))).trans
  unfold charge
  linear_combination payoff_super e U hy hz hw +
    e.θ * size y * size_inf_add_size_sup b d -
    e.θ * (1-size y) * size_inf_add_size_sup a c

theorem join_le (h : Slab U a b) (k : Slab U b c) :
    δ e U y a b + δ e U y b c ≤ δ e U y a c := by
  have le := submod (e := e) hM hy
    (show Slab U a c from ⟨h.1,k.2.1,h.2.2.trans k.2.2⟩)
    (show Slab U b b from ⟨k.1,k.1,le_rfl⟩)
  rwa [diag hM hy k.1,add_zero,inf_of_le_left h.2.2,sup_of_le_right h.2.2,
    inf_of_le_right k.2.2,sup_of_le_left k.2.2] at le

theorem lip (h : Slab U a b) (k : Slab U c d) :
    δ e U y a b - δ e U y c d ≤ e.θ * (dist a c + dist b d) := by
  have l : Slab U (a ⊓ c) a := ⟨h.1.inf k.1,h.1,inf_le_left⟩
  have r : Slab U b (b ⊔ d) := ⟨h.2.1,h.2.1.sup k.2.1,le_sup_left⟩
  have m : Slab U a (b ⊔ d) := ⟨h.1,r.2.1,h.2.2.trans r.2.2⟩
  have le : δ e U y a b ≤ δ e U y (a ⊓ c) (b ⊔ d) := calc
    _ ≤ δ e U y a (b ⊔ d) :=
      (le_add_of_nonneg_right (nonneg hM hy r)).trans (join_le hM hy h r)
    _ ≤ _ := (le_add_of_nonneg_left (nonneg hM hy l)).trans (join_le hM hy l m)
  rw [sub_le_comm]
  refine le_δ k fun z hz hc hd => ?_
  rw [sub_le_iff_le_add]
  apply le.trans
  apply (δ_charge hM hy ⟨l.1,r.2.1,l.2.2.trans m.2.2⟩ hz
    ((tensorCut_mono inf_le_right le_rfl).trans hc)
    (hd.trans (tensorCut_mono le_sup_right le_rfl))).trans
  have hy1 := (size_le_len y).trans hM.le
  have A : (1-size y) * dirDist c a ≤ dist a c :=
    (mul_le_of_le_one_left (dirDist_nonneg ..) (sub_le_self _ (size_nonneg y))).trans
      ((dirDist_le_dist ..).trans (dist_comm ..).le)
  have B : size y * dirDist b d ≤ dist b d :=
    (mul_le_of_le_one_left (dirDist_nonneg ..) hy1).trans (dirDist_le_dist ..)
  rw [dirDist,inf_comm] at A
  rw [dirDist_eq_size_sup_sub] at B
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left (add_le_add A B) e.θ_pos.le]

end BSD.FullSha.Terminal.Deficit

/-!
## Transfer

Increments of payoff transfer along a generic-surjective landing of
coefficients. We need the landing bound on saturated lattices as
input. By equivariance, this restricts to the active lattices in
the horizontal cylinders, which lets us compare increments for the
payoff, crediting any depth in the landing.

This also proves invariance of deficit under neutral mono.
-/

namespace BSD.FullSha.Terminal.Deficit
open _root_.CategoryTheory CategoryTheory MonoidalCategory SharedCat P2 P2.H Subobject

variable {A : Arith} {ι : Type} [Fintype ι] {X Y Z M : A.C}
  {e : Events A ι} {U : ι → Gate X M} {V : ι → Gate Y M} {y : Cut M}
  {a b : Cut X} {c d : Cut Y}

theorem peel [Bundle Y] (L : ι → Subobject Y)
    (j : Y ⟶ Z) [Mono j] (D : Depth A)
    (S : Subobject Z) (base : S ≤ push j (D.down Y))
    (pieces : ∀ i, S ≤ push j (D.onSub (L i)))
    (hd : Rational d) (gen : liftCut S ≤ pushCut j d) :
    S ≤ push j (D.onSub (wall (Finset.univ.inf L) d)) := by
  obtain ⟨R,rfl⟩ : ∃ R, S = push j (D.onSub R) := by
    have p : push j (pull j S) = S := by
      rw [push_pull,← push_top]
      exact inf_of_le_right (base.trans (push_mono _ le_top))
    have le : pull j S ≤ D.down Y := by rwa [← push_le_push_iff j,p]
    obtain ⟨R,hR⟩ := D.exists_onSub_eq le
    exact ⟨R,by rw [hR,p]⟩
  simp only [push_le_push_iff,D.onSub_le_onSub_iff] at pieces
  rw [liftCut_push,D.liftCut_onSub,pushCut_le_pushCut_iff] at gen
  exact push_mono _ (D.onSub_mono (le_inf (hd.le_sat_iff.mpr gen)
    (Finset.le_inf fun i _ => pieces i)))

structure Landing (U : ι → Gate X M) (V : ι → Gate Y M)
    (W : ι → Gate Z M) (f : X ⟶ Z) (j : Y ⟶ Z) (D : Depth A)
    (a b : Cut X) (c d : Cut Y) : Prop where
  hf : ∀ i, Gate.Hom f (U i) (W i)
  hj : ∀ i, Gate.Hom j (V i) (W i)
  src : Slab U a b
  dst : Rational d
  onto : pushCut f b = pushCut j d
  into : pushCut f a ≤ pushCut j c
  land : push f (sat b) ≤ push j (D.down Y)

section
variable [Neutral M] [Neutral X] [Bundle Y]
  {W : ι → Gate Z M} {f : X ⟶ Z} {j : Y ⟶ Z} [Mono j] {D : Depth A}
  (l : Landing U V W f j D a b c d)
include l

omit [Fintype ι] [Neutral X] [Bundle Y] [Mono j] in
theorem piece (N : Subobject M) (i) :
    push (f ▷ M) (wall (arm (U i) N) (b ⊗ₖ ⊤)) ≤
      push (j ▷ M) (D.onSub (arm (V i) N)) := by
  have fcomm := l.hf i
  have jcomm := l.hj i
  unfold Gate.Hom at fcomm jcomm
  rw [arm_cyl _ l.src.2.1.1.rational (l.src.2.1.2 i),← push_comp,fcomm,push_comp,
    push_tensor_whiskerRight,arm,D.onSub_push,on_pair,← push_comp,jcomm,push_comp,
    push_tensor_whiskerRight]
  exact push_mono _ (tensor_mono l.land le_rfl)

omit [Neutral X] in
theorem meet (N) :
    push (f ▷ M) (wall (pool U N) (b ⊗ₖ ⊤)) ≤
      push (j ▷ M) (D.onSub (wall (pool V N) (d ⊗ₖ ⊤))) := by
  have hb := l.src.2.1.1.rational
  refine peel _ _ _ _ ?_ (fun i => ?_) (l.dst.tensor (rational_top M)) ?_
  · refine (push_mono _ (inf_le_left (a := sat (b ⊗ₖ ⊤)))).trans ?_
    rw [hb.sat_tensor_top,down_pair',push_tensor_whiskerRight,push_tensor_whiskerRight]
    exact tensor_mono l.land le_rfl
  · refine le_trans (push_mono _ ?_) (piece l (N i) i)
    exact inf_le_inf le_rfl (Finset.inf_le (Finset.mem_univ i))
  · rw [liftCut_push,pushCut_whiskerRight,← l.onto,← pushCut_whiskerRight,wall,
      liftCut_inf,(hb.tensor (rational_top M)).liftCut_sat]
    exact pushCut_mono _ inf_le_left

theorem lift_bound (hM : mass M = 1) (hy : Rational y) {w : Cut (Y ⊗ M)}
    (hw : Rational w) (lo : c ⊗ₖ ⊤ ≤ w) (hi : w ≤ d ⊗ₖ ⊤) :
    δ e U y a b ≤ e.θ * (1-size y) * (size b-size a) +
      (payoff e V y (d ⊗ₖ ⊤) - payoff e V y w) -
      (size d - size w) * D.cost := by
  let s : Cut (X ⊗ M) := b ⊗ₖ ⊤
  let t : Cut (Y ⊗ M) := d ⊗ₖ ⊤
  let z := s ⊓ pullCut (f ▷ M) (pushCut (j ▷ M) w)
  have hs : Rational s := l.src.2.1.1.rational.tensor (rational_top M)
  have ht : Rational t := l.dst.tensor (rational_top M)
  have hz : Rational z := hs.inf ((hw.push _).pull _)
  have i : a ⊗ₖ ⊤ ≤ z := by
    refine le_inf (tensorCut_mono l.src.2.2 le_rfl) (pushCut_le_iff.mp ?_)
    apply le_trans _ (pushCut_mono _ lo)
    rw [pushCut_whiskerRight,pushCut_whiskerRight]
    exact tensorCut_mono l.into le_rfl
  have g :
      payoff e U y s - payoff e U y z ≤ payoff e V y t - payoff e V y w -
        (size t - size w) * D.cost := by
    rw [payoff_eq _ _ hy hs,payoff_eq _ _ hy hz,payoff_eq _ _ hy ht,payoff_eq _ _ hy hw]
    refine ((valid e y).reserve U).transfer ((valid e y).reserve V) _ _ _ D hs ht
      ?_ (meet l _) hw hi
    unfold s t
    rw [pushCut_whiskerRight,pushCut_whiskerRight,l.onto]
  have rank : size (⊤ : Cut M) = 1 := (size_top _).trans hM
  unfold s t at g
  rw [eligible_payoff e U hM hy l.src.2.1,size_tensorCut,rank,mul_one] at g
  apply (δ_charge hM hy l.src hz i inf_le_left).trans
  unfold charge
  linarith only [g]

theorem cap_transfer (hM : mass M = 1) (hy : Rational y)
    (hc : Rational c) (h : c ≤ d)
    {J : Cut (Y ⊗ M)} (hJ : Rational J) {p : ℝ}
    (ic : size (c ⊗ₖ ⊤ ⊓ J) = p * size c)
    (id : size (d ⊗ₖ ⊤ ⊓ J) = p * size d) :
    δ e U y a b ≤ e.θ * (1-size y) * (size b-size a) +
      against e V y J d - against e V y J c - D.cost * (1-p) * (size d-size c) := by
  let s : Cut (Y ⊗ M) := c ⊗ₖ ⊤
  let t : Cut (Y ⊗ M) := d ⊗ₖ ⊤
  have hs : Rational s := hc.tensor (rational_top M)
  have ht : Rational t := l.dst.tensor (rational_top M)
  have i : s ≤ t := tensorCut_mono h le_rfl
  apply (lift_bound l hM hy (hs.sup (ht.inf hJ)) le_sup_left (sup_le i inf_le_left)).trans
  have inf : s ⊓ (t ⊓ J) = s ⊓ J := by rw [← inf_assoc, inf_of_le_left i]
  have g := payoff_super e V hy hs (ht.inf hJ)
  rw [inf] at g
  have k := size_inf_add_size_sup s (t ⊓ J)
  rw [inf, ic,id,size_tensorCut c,show size (⊤ : Cut M) = 1 from (size_top _).trans hM] at k
  unfold against
  linarith only [g, congrArg (· * D.cost) k]

theorem lift_le (hM : mass M = 1) (hy : Rational y)
    (hc : Slab V c d)
    (rank : size d - size c = size b - size a) (cost : D.cost = 0) :
    δ e U y a b ≤ δ e V y c d := by
  refine le_δ hc fun z hz i j => (lift_bound l hM hy hz i j).trans ?_
  rw [eligible_payoff e V hM hy hc.2.1,← rank,cost,charge]
  exact le_of_eq (by ring)

end

variable [Neutral M]

theorem push_ok [Neutral X] [Neutral Y] (hM : mass M = 1) (hy : Rational y)
    (f : X ⟶ Y) [Mono f] (hf : ∀ i, Gate.Hom f (U i) (V i)) (h : Slab U a b) :
    δ e V y (pushCut f a) (pushCut f b) = δ e U y a b := by
  have h' : Slab V (pushCut f a) (pushCut f b) :=
    ⟨h.1.push hf, h.2.1.push hf, pushCut_mono f h.2.2⟩
  have rank : size (pushCut f b) - size (pushCut f a) = size b - size a := by
    rw [size_pushCut_mono,size_pushCut_mono]
  have g := fun i => Gate.Hom.id (V i)
  apply le_antisymm
  · have l : Landing V U V (𝟙 Y) f 0 (pushCut f a) (pushCut f b) a b := by
      refine ⟨g,hf,h',h.2.1.1.rational,pushCut_id _,(pushCut_id _).le,?_⟩
      rw [push_id,h.2.1.1.sat_push, Depth.zero_down]
      exact push_mono _ le_top
    exact lift_le l hM hy h rank.symm Depth.cost_zero
  · have l : Landing U V V f (𝟙 Y) 0 a b (pushCut f a) (pushCut f b) := by
      refine ⟨hf,g,h,h'.2.1.1.rational,(pushCut_id _).symm,(pushCut_id _).ge,?_⟩
      rw [push_id,Depth.zero_down]
      exact le_top
    exact lift_le l hM hy h' rank Depth.cost_zero

theorem all_laws (hM : mass M = 1) (hy : Rational y) :
    Laws e y where
  payoff_top V := payoff_top e V hM hy
  payoff_bot V := payoff_bot e V hM hy
  nonneg := nonneg hM hy
  self := diag hM hy
  submod := submod hM hy
  lip := lip hM hy
  lower comm := lower hM hy comm
  push f _ hf _ _ h := push_ok hM hy f hf h
  transfer := by
    intro X Y Z n b U V W f j m D hf hj s t h p q hp hq pq onto into land J hJ r ip iq
    exact cap_transfer ⟨hf,hj,h,hq,onto,into,land⟩ hM hy hp pq hJ ip iq

end BSD.FullSha.Terminal.Deficit

public section

namespace BSD.FullSha.Terminal.Deficit
open P2.H

/-- Deficit laws under rank-one neutrality, for each rational spectator cut. -/
theorem laws {A : Arith} {ι : Type} [Fintype ι] {M : A.C} [Neutral M]
    (e : Events A ι) (hM : mass M = 1) {y : Cut M} (hy : Rational y) :
    Laws e y := by
  exact all_laws hM hy

end BSD.FullSha.Terminal.Deficit

end
end OAI.NumberTheory.BirchSwinnertonDyer
