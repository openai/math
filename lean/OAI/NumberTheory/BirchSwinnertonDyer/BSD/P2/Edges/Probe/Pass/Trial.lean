module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Probe.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Probe.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Good

/-!
# One testing pair
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology

namespace BSD.P2.Edges.Probe
open H SharedCat

variable {A : Arith}

open Film Tape.K10.Far

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good]
variable {F : Level} {z : TimeAxis} {a b : ℝ} {m : Mesh}
variable (r : Nat.Primes)

namespace Pass
variable (U V : Pass F m z a b)
variable (P : Block F 1) (Q : Block F z)

def cells := U.credit ⊓ V.credit

def fixed := min (U.radix r P Q) (V.radix r P Q)
def fee (i) := min (U.cross P Q i) (V.cross P Q i)

lemma fixed_nn : 0 ≤ U.fixed r V P Q := le_min (radix_nonneg ..) (radix_nonneg ..)
lemma fee_nn (i) : 0 ≤ U.fee V P Q i := le_min (cross_nonneg ..) (cross_nonneg ..)

def length (i : Index F) (δ : ℝ) := ((m.stripe i).len - 2*δ)/F.degree

def bill (δ : ℝ) :=
  U.fixed r V P Q +
    ∑ i ∈ (U.cells V).supp, U.fee V P Q i * length (m := m) i δ

def mark (δ : ℝ) :=
  min U.claim V.claim +
    ∑ i ∈ (U.cells V).supp, (U.cells V).h i * length (m := m) i δ

lemma limit (L : Block.Flight F 1) (R : Block.Flight F z) (δ) :
    Tendsto (fun j => U.bill r V (L.b j.2) (R.b j.1) δ) trials (𝓝 (U.mark V δ)) := by
  unfold bill mark
  refine Tendsto.add ((U.radix_limit r L R).min (V.radix_limit r L R)) ?_
  exact tendsto_finsetSum _ fun i _ =>
    ((U.cross_limit L R i).min (V.cross_limit L R i)).mul_const _

lemma final_mark :
    Tendsto (U.mark V) (𝓝[>] 0)
      (𝓝 (min U.claim V.claim + (U.cells V).prof.mu)) := by
  have c : Continuous (U.mark V) := by unfold mark length; fun_prop
  have h := c.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  unfold ContinuousWithinAt at h
  rwa [show U.mark V 0 = min U.claim V.claim + (U.cells V).prof.mu by
    simp [mark,length,Step.mu_prof,Stripe.κ]] at h

variable {δ : ℝ} (hd : 0 < δ) (hm : 2*δ < m.d)

variable (A) in
def depth (n : ℝ) :=
  A.shiftP r (U.fixed r V P Q) +
    ∑ i ∈ (U.cells V).supp, (inset hd hm i).depth A (U.fee V P Q i) n

omit [H.Good A] in
lemma cost :
    Tendsto (fun n => (U.depth A r V P Q hd hm n).cost) atTop (𝓝 (U.bill r V P Q δ)) := by
  simp only [depth,Depth.cost_add,Depth.cost_sum,Shift.cost_apply _ (U.fixed_nn ..),
    Arith.shiftP,Arith.weight_shiftBase,one_mul,bill]
  refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => ?_)
  have l := (inset hd hm i).tendsto_cost A (U.fee_nn V P Q i)
  rwa [Stripe.κ,inset_len] at l

variable
  (lp : ∀ i, (inset hd hm i).Sends (based m 1 i) P.stripe)
  (lq : ∀ i, (inset hd hm i).Sends (based m z i) Q.stripe)
include lp lq

lemma falls (X : Pass F m z a b) (f : U.fixed r V P Q ≤ X.radix r P Q)
    (g : ∀ i, U.fee V P Q i ≤ X.cross P Q i) :
    ∀ᶠ n in atTop, (X.S T r n).push (eval T a b P Q) ≤ (U.depth A r V P Q hd hm n).down _ := by
  let c := (U.cells V).supp
  filter_upwards [
    c.eventually_all.mpr (fun i _ => X.cross_fall T r P Q (lp i) (lq i) (g i)),
    c.eventually_all.mpr (fun i _ => (inset hd hm i).sectors_avoid r)] with n h avoid
  rw [depth,Depth.Coprm.down_inf,Depth.down_finset_sum]
  · exact le_inf (X.radix_fall T r P Q f n) (Finset.le_inf h)
  · intro i _ j _ h
    apply Stripe.depth_coprm A
    exact (lp i).disjoint (lp j) (by rw [based_one,based_one]; exact m.disjoint h)
  · exact Depth.coprm_sum_right fun i hi => (Stripe.depth_coprm_p _ A r (avoid i hi) _ _).symm

omit lp lq
def leak (D : Cut (T.obj a ⊗ T.obj b)) :=
  dirDist (U.cut T r 1 ⊔ V.cut T r 1) D

include lp lq
lemma trial (D : Cut (T.obj a ⊗ T.obj b)) (hD : Clear D)
    (price : ∀ Z, Rational Z → Z ≤ pullCut (eval T a b P Q) ⊥ →
      cutDeg Z + P.p.nu * dirDist Z D ≤ 0) :
    P.p.nu * U.leak T r V D ≤
      (P.m * Q.m) * (P.p.nu + (a + z.R*b - U.bill r V P Q δ)⁺ + P.error T a + Q.error T b) := by
  have rk (n) : dirDist (liftCut (U.S T r n) ⊔ liftCut (V.S T r n)) D = U.leak T r V D := by
    rw [U.lift T,V.lift T]
    exact ((U.orbit T r).sup (V.orbit T r)).dirDist (T.orbit_clear F hD) (low n)
  refine (charge_lim _ D P.nu_pos price (a+z.R*b) (U.cost r V P Q hd hm) rk
    (U.cheap T r) (V.cheap T r)
    (U.falls T r V P Q hd hm lp lq U (min_le_left ..) (fun _ => min_le_left ..))
    (U.falls T r V P Q hd hm lp lq V (min_le_right ..) (fun _ => min_le_right ..))).trans ?_
  have := tensorSlope_good A
  refine (add_le_add_right (deviation_tensor_le (P.M T a) (Q.M T b) ..) _).trans_eq ?_
  rw [mass_tensor,P.rank T,Q.rank T,Block.error,Block.error,TimeType.one_R,one_mul]
  field_simp [P.m_pos.ne',Q.m_pos.ne']
  ring

end Pass
end BSD.P2.Edges.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
