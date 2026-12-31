module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law.Budget
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Receipt
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.LowMain
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Factoring
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisCap
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarThread
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.WeightFacts
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.BillSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Full derivatives on the frame

We output a receipt including two full derivatives on the solder
component. Near infinity we get these by taking up to two threading
derivatives along with conormal derivatives. This works because
the first threading derivative there does not see curvature; taking
another brings in a source including curvature that we have already
estimated.

Write X for threading and J for Jacobian. Given bounds (including
conormal derivatives) on f and Xf we bound Jf, because X puts the
full transverse derivative at our disposal (`jac_thread`). We now
iterate: to bound JJf we need XJf; by commuting enough to bound JXf,
so a bound on XXf will do.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false
noncomputable section
open scoped SmoothBranching.Ultra.Grow

section
namespace LowOrder
open SmoothBranching

open SmoothBranching.Ultra Jet
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z : ∀ [UIdx], d.zone.Loc} {k : ℕ} {r : Hy ℝ}

/-! ## Twice threading -/

private lemma thread_bound (z : ∀ [UIdx], d.zone.Loc) (k : ℕ) :
    PCap z k false d.thread 1 :=
  (base_pCap z k).local_post (d.near_baseLim z)
    ((d.baseLim_eventually z).mono fun _ => Thread.contDiffAt_X)
    (.of_forall (.of_forall fun _ => Thread.X_stationary (sp_tx _ _).symm))

private lemma commute_jac {U : Zone} (X : Jet U (V 4)) (f : Jet U E) :
    D X f.jac = (D X f).jac -
      bilin (ContinuousLinearMap.compL ℝ _ _ _) f.jac X.jac := by
  rw [eq_sub_iff_add_eq]
  apply Jet.ext; intro i y
  ext v
  change f.jac.jac y (X y) v + _ = _
  rw [jac_symm]
  exact congrArg (fun g : Jet U E => g y) (D_ap (Jet.const U v) f.jac X).symm

private lemma twice {f : Jet d.zone E} {b : Hy ℝ} (hr : r ≲ b)
    (h : ZCap z (k+2) true f r)
    (hX : ZCap z (k+1) true (D d.thread f) r)
    (hXX : ZCap z k true (D d.thread (D d.thread f)) b) :
    ZCap z k true f.jac r ∧ ZCap z k true f.jac.jac b := by
  have hj := h.jac_thread hX
  refine ⟨hj.mono k.le_succ, (hj.trans hr).jac_thread ?_⟩
  rw [commute_jac]
  have hd := (thread_bound z (k+1)).jac.zcap
  exact ((hX.trans hr).jac_thread hXX).sub
    (((hj.mono k.le_succ).bilin _ hd).trans (by simpa only [mul_one] using hr))

private lemma thread_of_pcap {f : Jet d.zone E} (hf : PCap z (k+1) false f 1) :
    ZCap z k false (D d.thread f) 1 :=
  (hf.jac.zcap.ap (thread_bound z k).zcap).trans (by simp only [one_mul]; exact .rfl)

/-! ## Threading the transport source -/

private lemma Ticket.thread {ε : Hy ℝ} {f f' : Jet d.zone E}
    (h : Ticket z (k+1) ε true f f' r)
    (hf : f.Z .radial = 0) (hf' : f'.Z .radial = 0) :
    Ticket z k ε true (D d.thread f) (D d.thread f') r := by
  rw [D_thread, D_thread, hf, hf']
  simp only [smul_zero, add_zero]
  exact h.Z .time

private lemma here (z : ∀ [UIdx], d.zone.Loc) : Ev (z.val 0 ≤ d.last.val) :=
  .of_forall z.property.1.2

variable {P W A : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {N : ℕ} {ε : Hy ℝ}
  {L : Law P W A} {w w' : Wave d P W A}
  (h : L.Pair w w' N ε true d.last)

private lemma solder_eq (hf : L.Follows w d.last)
    (S : A →L[ℝ] E) (hS : ∀ u v, S (L.R u v) = 0)
    (hx : x z ≺ 1) :
    Around z (D d.thread (w.a.map S)) ((L.sourceA w).map S) := by
  rw [D_map]
  filter_upwards [(hf z (here z) hx).2] with i hi
  filter_upwards [hi] with y hy
  have he : S ((L.Rj w).ap w.u y) = 0 := hS _ _
  rw [run_map, hy, run_add, map_add, he, add_zero]
  rfl

section

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ A]
variable (p : Jet.Z .radial w.p = 0) (p' : Jet.Z .radial w'.p = 0)
include h p p'

private lemma hj_thread (z : ∀ [UIdx], d.zone.Loc) (k : ℕ) :
    Rate z k ε (D d.thread (L.hj w)) (D d.thread (L.hj w')) 1 := by
  let := FiniteDimensional.complete ℝ A
  have hp := (param_ticket h (k+1) (here z)).thread p p'
  have base := base_rate h k (here z)
  have db := (rate_self (thread_of_pcap (d.jang_pcap z (k+1)))).pair <|
    (rate_self (thread_of_pcap (d.jx_pcap z (k+1)))).pair <| hp.rate h.tiny.bound
  have dh := base.smooth .rfl (L.cdh.fderiv_right (m := ∞) (by simp))
  simp only [Law.hj, D_post, D_pair]
  exact (dh.ap db self_boost).trans (by simp only [one_mul]; exact .rfl)

variable (q : Jet.Z .radial w.q = 0) (q' : Jet.Z .radial w'.q = 0)
include q q'

private lemma solder (S : A →L[ℝ] E) (hS : ∀ u v, S (L.R u v) = 0)
    {b : Hy ℝ} (hr : r ≲ b) (hx : x z ≺ 1)
    (ha : Ticket z (k+2) ε true w.a w'.a r)
    (hq : Ticket z (k+1) ε true w.q w'.q r)
    (hX : Ticket z k ε true (D d.thread w.a) (D d.thread w'.a) b) :
    ZCap z k true ((w.a - w'.a).map S).jac (ε * r) ∧
    ZCap z k true ((w.a - w'.a).map S).jac.jac (ε * b) := by
  have aq := (ha.mono (Nat.le_succ _)).pair hq
  have f : Ticket z (k+1) ε true (L.sourceA w) (L.sourceA w') r :=
    aq.act_one (hj_rate h _ (here z))
  have df : Ticket z k ε true (D d.thread (L.sourceA w)) (D d.thread (L.sourceA w')) b := by
    simp only [Law.sourceA, D_ap, D_pair]
    exact (((aq.mono k.le_succ).trans hr).act_one (hj_thread h p p' z k)).add <|
      (hX.pair ((hq.thread q q').trans hr)).act_one (hj_rate h _ (here z))
  have eq := (solder_eq h.follows S hS hx).sub (solder_eq h.follows' S hS hx)
  have sub : (w.a - w'.a).map S = w.a.map S - w'.a.map S :=
    Jet.ext fun _ => map_sub ..
  rw [← D_sub, ← sub] at eq
  have deq := eq.D d.thread
  rw [D_sub, D_map d.thread S (L.sourceA w), D_map d.thread S (L.sourceA w')] at deq
  exact twice (Bound.rfl.mul hr) (ha.diff.map S)
    ((f.map S).diff.congr eq.symm) ((df.map S).diff.congr deq.symm)

/-! ## Combining regions -/

private lemma at_point [FiniteDimensional ℝ W]
    (S : A →L[ℝ] E) (hS : ∀ u v, S (L.R u v) = 0)
    (hk : k+2 ≤ N-15) (z : ∀ [UIdx], d.zone.Loc)
    (hc : 1 ≲ x z → PCap z (k+2) true (w - w').a
      (ε * 1 / ((2 : Level).weight (z.val 0)))) :
    ZCap z k true (w - w').a (ε * slow (z.val 0)) ∧
    ZCap z k true ((w - w').a.map S).jac (ε * slow (z.val 0)) ∧
    ZCap z k true ((w - w').a.map S).jac.jac
      (ε * slow (z.val 0) * x z ^ (-0.875 : ℝ)) := by
  by_cases hx : 1 ≲ x z
  · have ht : Ev (0 ≤ z.val 0) := .of_forall z.property.1.1
    have a : PCap z (k+2) true (w - w').a (ε * slow (z.val 0)) :=
      (hc hx).trans (by simp only [slow, Level.weight, Level.expo_two]; ugrow [ht])
    have j := PCap.jac (a.map S)
    exact ⟨a.zcap.mono (by omega), j.zcap.mono k.le_succ,
      j.jac.zcap.trans (by ugrow [weight_x z])⟩
  · change x z ≺ 1 at hx
    let s : d.Time := ⟨z.val 0, z.property.1⟩
    have hz : On s z := ⟨.of_forall rfl,by ugrow [hx]⟩
    have hs : s ≤ d.last := here z
    have c := decaying h hs
    have a := (better_a h le_rfl hs c hz).mono hk
    have jac := solder h p p' q q' S hS (by ugrow [weight_x z]) hx a
      ((c.param z hz).mono (by omega))
      ((thread_ticket h le_rfl hs c hz hx).mono (by omega))
    refine ⟨a.diff.mono (by omega),jac.1,jac.2.trans ?_⟩
    change ε * (slow (z.val 0) * x z ^ (-7/8 : ℝ)) ≲ _
    ugrow [weight_x z]

end

private lemma via_deep (c : ZCap z k true (L.deep w) r)
    (S : A →L[ℝ] E) (hS : ∀ n a, S (L.split n a) = S a) :
    ZCap z k true (w.a.map S) r := by
  have eq : (L.deep w).map S = w.a.map S := Jet.ext fun _ => hS _ _
  rw [← eq]
  exact c.map S

end LowOrder
end

namespace Law

open SmoothBranching.Ultra SmoothBranching.CEFE
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

public theorem Pair.receipt {d : Drum} {P W : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {s : Law P W (Frm TAlg)} {w w' : Wave d P W (Frm TAlg)}
    {N : ℕ} {ε : Hy ℝ} {e : Err d}
    (h : s.Pair w w' N ε true d.last)
    (ha : (w - w').a = e.a)
    (p : Jet.Z .radial w.p = 0) (p' : Jet.Z .radial w'.p = 0)
    (q : Jet.Z .radial w.q = 0) (q' : Jet.Z .radial w'.q = 0)
    (R : ∀ u v, legsL (s.R u v) = 0)
    (legs : ∀ n a, legsL (s.split n a) = legsL a)
    (lam : ∀ n a, lamL (s.split n a) = lamL a)
    (hc : e.Central (N / 3) ε) :
    e.Receipt (N / 3) ε := by
  unfold Err.Central at hc
  have hn := h.large
  constructor
  · intro z
    unfold Err.legs
    rw [← ha]
    refine LowOrder.at_point h p p' q q' legsL R (by omega) z ?_
    rw [ha]
    exact often_one hc (Gauge.current (z.val 0)) z
      (.of_forall (mem_slab_current z.property.1))
  · majorize [hc, h.low.1.deep] with n B central far
    intro z ht
    by_cases hx : 1 ≲ x z
    · have a := (central z ht hx).zcap.mono (show N/3 ≤ N/3+2 by omega)
      exact ⟨a.map legsL,a.map lamL⟩
    · change x z ≺ 1 at hx
      have c := (far z ht (by ugrow [hx])).mono (show N/3 ≤ N-15 by omega)
      unfold Err.legs Err.lam
      rw [← ha]
      exact ⟨LowOrder.via_deep c legsL legs,LowOrder.via_deep c lamL lam⟩

end Law

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far
