module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Probe.Axis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI

/-!
# A fixed prescription

Translation makes its product cheap and gives simultaneous
depths of vanishing (shifts additive across tensor).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology

namespace BSD.P2.Edges.Probe
open H SharedCat

variable {A : Arith}

open Subobject

/-- Tensor adds shifts. Cf. also the one-sided identities in Incline. -/
lemma down_pair (X Y : A.C) (d e : Depth A) :
    (d.down X).tensor (e.down Y) = (d+e).down (X ⊗ Y) := by
  have right (x y : A.C) (k : Depth A) :
      k.down (x ⊗ y) = Subobject.tensor (⊤ : Subobject x) (k.down y) := by
    rw [k.down_tensor,← push_top,← tensor_top_top,push_tensor_whiskerLeft,push_top]
    rfl
  have left : d.down (X ⊗ Y) = Subobject.tensor (d.down X) ⊤ := by
    rw [← d.push_down_of_epi (β_ Y X).hom, right, push_tensor_braiding]
  rw [Depth.add_down, left, ← push_arrow_top (d.down X), ← push_tensor_whiskerRight,
    ← push_tensor_whiskerRight, tensor_top_top, Depth.onSub_push,Depth.onSub_top,right]

open Film Tape.K10.Far

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good]
variable {F : Level} {z : TimeAxis} {a b : ℝ} {m : Mesh}
variable (r : Nat.Primes)

structure Pass (F : Level) (m : Mesh) (z : TimeAxis) (a b : ℝ) where
  u : Axis F m 1 a
  v : Axis F m z b

def eval (a b : ℝ) (P : Block F 1) (Q : Block F z) :=
  (P.evaluate T a ⊗ₘ Q.evaluate T b)

namespace Pass
variable (U : Pass F m z a b)

def cut (s : TimeAxis) :=
  U.u.cut T r s ⊗ₖ U.v.cut T r s

def S (n : ℝ) := sat (U.cut T r (low n))

lemma orbit : T.Orbit F (U.cut T r 1) (U.cut T r) := (U.u.orbit T r).tensor (U.v.orbit T r)

lemma lift (n) : liftCut (U.S T r n) = U.cut T r (low n) :=
  ((U.u.rational ..).tensor (U.v.rational ..)).liftCut_sat

lemma cheap : Tendsto (fun n => subdeg (U.S T r n)) atTop (𝓝 0) := by
  simp only [S,subdeg_sat,cut,(U.u.rational ..).cutDeg_tensor (U.v.rational ..),
    (U.u.orbit T r).size,(U.v.orbit T r).size]
  simpa using ((U.v.cheap T r).const_mul (size (U.u.cut T r 1))).add
    ((U.u.cheap T r).mul_const (size (U.v.cut T r 1)))

variable (P : Block F 1) (Q : Block F z)

def radix := U.u.radix_dur r P + U.v.radix_dur r Q

lemma radix_nonneg : 0 ≤ U.radix r P Q := add_nonneg (posPart_nonneg _) (posPart_nonneg _)

lemma radix_fall {s} (hs : s ≤ U.radix r P Q) (n) :
    (U.S T r n).push (eval T a b P Q) ≤ (A.shiftP r s).down _ := by
  refine le_trans ?_ (Depth.down_mono ((A.shiftP r).monotone hs) _)
  rw [radix,Shift.map_add,← down_pair,S,cut,
    (U.u.rational ..).sat_tensor (U.v.rational ..),eval, push_tensor]
  · exact tensor_mono (U.u.radix_fall ..) (U.v.radix_fall ..)
  · exact posPart_nonneg _
  · exact posPart_nonneg _

def cross (i : Index F) := U.u.cross_dur P i + U.v.cross_dur Q i

lemma cross_nonneg (i) : 0 ≤ U.cross P Q i := add_nonneg (posPart_nonneg _) (posPart_nonneg _)

lemma cross_fall {i} {W : Stripe F}
    (sp : W.Sends (based m 1 i) P.stripe) (sq : W.Sends (based m z i) Q.stripe)
    {s} (hs : s ≤ U.cross P Q i) :
    ∀ᶠ n in atTop, (U.S T r n).push (eval T a b P Q) ≤ (W.depth A s n).down _ := by
  filter_upwards [U.u.cross_fall T r P sp,U.v.cross_fall T r Q sq] with n x y
  refine le_trans ?_ (Depth.down_mono (W.depth_mono A hs _) _)
  rw [cross,Stripe.depth_add,← down_pair,S,cut,
    (U.u.rational ..).sat_tensor (U.v.rational ..),eval,push_tensor]
  · exact tensor_mono x y
  · exact posPart_nonneg _
  · exact posPart_nonneg _

def credit : Step F m := U.u.step + U.v.step.scale z.R_pos.le
def claim : ℝ := U.u.drop + z.R * U.v.drop

lemma bound : U.credit.prof.mu + U.claim ≤ a + z.R * b := by
  simp only [credit,Step.add_prof,Step.scale_prof,Profile.mu_add,Profile.mu_smul,claim,Axis.drop]
  linarith only [U.u.room,mul_le_mul_of_nonneg_left U.v.room.le z.R_pos.le]

variable (L : Block.Flight F 1) (R : Block.Flight F z)

def trials : Filter (ℕ × ℕ) := atTop.curry atTop

lemma trials_fst : Tendsto Prod.fst trials atTop := tendsto_fst.mono_left curry_le_prod
lemma trials_snd : Tendsto Prod.snd trials atTop := tendsto_snd.mono_left curry_le_prod

lemma radix_limit :
    Tendsto (fun j => U.radix r (L.b j.2) (R.b j.1)) trials (𝓝 U.claim) := by
  have l := L.base r U.u.nonneg
  simp only [TimeType.one_R,one_mul] at l
  exact (l.comp trials_snd).add ((R.base r U.v.nonneg).comp trials_fst)

lemma cross_limit (i) :
    Tendsto (fun j => U.cross (L.b j.2) (R.b j.1) i) trials (𝓝 (U.credit.h i)) := by
  have l := L.cross (U.u.step.nn i)
  simp only [TimeType.one_R,one_mul] at l
  exact (l.comp trials_snd).add ((R.cross (U.v.step.nn i)).comp trials_fst)

end Pass
end BSD.P2.Edges.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
