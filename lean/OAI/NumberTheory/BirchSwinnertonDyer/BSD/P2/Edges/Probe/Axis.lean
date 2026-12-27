module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Probe.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Opening
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeGrid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Arena
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.Cell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral

/-!
# Prescription on one axis

After translation to low frequency: vanishing on evaluation,
from the radix drop and from crossings.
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

/-- One axis; step heights indexed by mesh cells based at z. -/
structure Axis (F : Level) (m : Mesh) (z : TimeAxis) (a : ℝ) where
  step : Step F m
  x : ℝ
  le : x ≤ a
  room : step.prof.mu < x

def Block.stripe (P : Block F z) := Stripe.ofBox P.B (F.res z.g)
def based (m : Mesh) (z : TimeAxis) (i : Index F) := (m.stripe i).lshift (F.resTime z)

namespace Axis
variable (U : Axis F m z a)

def f := U.step.prof.left z
def drop := a - U.x

lemma phase : U.f.Phase F := by
  refine Profile.Phase.left
    ⟨U.step.prof_nonneg,U.step.prof_basic.compact,U.step.prof_level,?_⟩ z
  exact Profile.BV.sum fun i _ => (TimeCell.bv_profile _).smul _

lemma nonneg : 0 ≤ U.drop := sub_nonneg.mpr U.le

def cut (s : TimeAxis) : Cut (T.obj a) :=
  T.kernel a (U.f.right s) ⊓ pushCut (T.radix r U.x a) ⊤

omit [H.Good A] in
lemma clear : Clear (pushCut (T.radix r U.x a) ⊤) := (clear_top _).push _

include r in
private lemma rat : Rational (T.kernel a U.f) :=
  (Opp.stage T F r).rat_slot a U.phase

lemma rational (s) : Rational (U.cut T r s) :=
  ((T.orbit_kernel _ U.phase.nonneg U.phase.level).degree (U.rat T r) s).1.inf
    (U.clear T r).rational

lemma cheap : Tendsto (fun n => cutDeg (U.cut T r (low n))) atTop (𝓝 0) := by
  have l := tendsto_low.mul_const (cutDeg (T.kernel a U.f))
  rw [zero_mul] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
    (fun n => ?_) (fun n => cutDeg_nonpos _)
  obtain ⟨h,e⟩ := (T.orbit_kernel _ U.phase.nonneg U.phase.level).degree (U.rat T r) (low n)
  rw [← e]
  exact (U.clear T r).cutDeg_le_inf h

lemma orbit : T.Orbit F (U.cut T r 1) (U.cut T r) := by
  unfold cut
  rw [Profile.right_one]
  exact (T.orbit_kernel a U.phase.nonneg U.phase.level).inf
    (T.orbit_clear _ (U.clear T r))

variable (P : Block F z)

def radix_dur : ℝ := P.base r U.drop

def cross_dur (i : Index F) := P.cross (U.step.h i)

lemma radix_fall (s) :
    (sat (U.cut T r s)).push (P.evaluate T a) ≤
      (A.shiftP r (U.radix_dur r P)).down _ := by
  have h := (U.rational T r s).sat_mono (U.clear T r).rational inf_le_right
  rw [(clear_top _).sat_push] at h
  refine (Subobject.push_mono _ h).trans ?_
  unfold Block.evaluate Block.M
  rw [← Subobject.push_comp, ← (P.spoken T).eval_slotRadix r U.le,
    Subobject.push_comp]
  exact (Subobject.push_le_image ..).trans (P.radix_down T r U.le)

lemma cross_fall {i} {W : Stripe F}
    (send : W.Sends (based m z i) P.stripe) :
    ∀ᶠ n in atTop, (sat (U.cut T r (low n))).push (P.evaluate T a) ≤
      ((W.depth A (U.cross_dur P i) n)).down _ := by
  rcases le_total (U.step.h i) P.B.h with ht|ht
  · have : U.cross_dur P i = 0 :=
      posPart_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht))
    apply Eventually.of_forall
    intro n
    have e := W.depth_add A le_rfl le_rfl n
    simp only [add_zero] at e
    rw [this]
    rw [show W.depth A 0 n = 0 from ?_,Depth.zero_down]
    exact le_top
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  · have bound : U.cross_dur P i ≤ Real.exp P.stripe.x * (U.step.h i - P.B.h) :=
      sup_le le_rfl (mul_nonneg (by positivity) (sub_nonneg.mpr ht))
    filter_upwards [T.eval_down_eventually _ _ _ P.B.pos send ht bound a] with n hn
    have hh := U.step.nn i
    let J := (based m z i).shift (F.resTime (low n))
    have h : U.cut T r (low n) ≤ T.K a J (U.step.h i) := by
      rw [← T.kernel_packet _ _ hh]
      refine inf_le_left.trans (T.kernel_antitone _ (J.packet_nonneg hh) ?_)
      unfold J based f
      rw [← Stripe.right_packet, ← Stripe.left_packet]
      intro y
      simp only [Profile.right_apply,Profile.left_apply]
      exact U.step.packet_le i _
    exact (Subobject.push_mono _ ((U.rational ..).sat_mono (T.K_rat _ _ hh) h)).trans hn

end Axis

/-- Testing strip inside a mesh cell, in displacement (inverse) coordinates. -/
def inset {δ : ℝ} (hd : 0 < δ) (hm : 2*δ < m.d) (i : Index F) : Stripe F where
  x := -(m.stripe i).y + δ
  y := -(m.stripe i).x - δ
  g := (m.stripe i).g⁻¹
  xy := by
    have := m.stripe_len i
    unfold Stripe.len at this
    linarith
  len_le := by linarith only [(m.stripe i).len_le,hd]

lemma inset_len {δ : ℝ} (hd : 0 < δ) (hm : 2*δ < m.d) (i : Index F) :
    (inset hd hm i).len = (m.stripe i).len - 2*δ := by
  simp only [Stripe.len,inset]; ring

lemma Block.Flight.sends (L : Block.Flight F z)
    {δ : ℝ} (hd : 0 < δ) (hm : 2*δ < m.d) :
    ∀ᶠ n in atTop, ∀ i, (inset hd hm i).Sends (based m z i) (L.b n).stripe := by
  filter_upwards [L.thin.tendsto_x.eventually (le_mem_nhds (sub_lt_self _ hd)),
    L.thin.tendsto_y.eventually (ge_mem_nhds (lt_add_of_pos_right _ hd))]
    with n hx hy i θ hθ
  change ((-(m.stripe i).y + δ ≤ θ.t ∧ θ.t < -(m.stripe i).x - δ) ∧
    θ.g = (m.stripe i).g⁻¹) at hθ
  simp [Stripe.le_iff,Block.stripe,based,Stripe.ofBox,hθ.2]
  constructor <;> linarith only [hθ.1,hx,hy]

lemma based_one (i : Index F) : based m 1 i = m.stripe i := by
  ext <;> simp [based]

end BSD.P2.Edges.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
