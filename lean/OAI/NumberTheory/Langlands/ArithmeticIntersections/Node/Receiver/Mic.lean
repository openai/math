module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Receiver
public import OAI.NumberTheory.Langlands.LMS.LimitBasic

/-!
# Strong reception at one node sample
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open Filter LMS
open scoped Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

namespace Receiver

variable (H : Receiver R i) (e : P.Sample i)

abbrev Wire (e : P.Sample i) (a : P.Table) :=
  ∀ t : Tick, (seed e t).src (a t.2)

variable {a b : P.Table} {A B : Row L.cat}

/-- Strong reception along this sample. -/
def Hears (ha : R.Rep a A) (x : Wire e a) (u : H.site e A) : Prop :=
  (H.channel ha e).Strong (fun t => H.f (seed e t) (x t)) u

namespace Hears

variable {H e}
variable {ha : R.Rep a A} {x y : Wire e a} {u v : H.site e A} (hx : H.Hears e ha x u)
include hx

lemma congr' (h : ∀ᶠ t in P.V.f, x t = y t) : H.Hears e ha y u :=
  hx.congr (h.mono fun _ => congrArg _)

lemma sh (s) : H.Hears e ha (fun t => shift (x t) s) (shift u s) := by
  refine (hx.shift s).congr (.of_forall fun t => ?_)
  rw [Resize.map_shift,one_mul]

lemma meet (hy : H.Hears e ha y v) :
    H.Hears e ha (fun t => x t ⊓ y t) (u ⊓ v) :=
  (hx.inf hy).congr (.of_forall fun _ => (Resize.map_inf ..).symm)

lemma dist_lim (hy : H.Hears e ha y v) :
    Tendsto (fun t => dist (x t) (y t)) P.V.f (𝓝 (dist u v)) := by
  refine (hx.tendsto_dist hy).congr fun _ => ?_
  rw [Resize.dist_eq,one_mul]

lemma unique (hy : H.Hears e ha x v) : u = v :=
  dist_eq_zero.mp (tendsto_nhds_unique (hx.dist_lim hy) (by simp))

lemma gap_lim (hy : H.Hears e ha y v) :
    Tendsto (fun t => gap (x t) (y t)) P.V.f (𝓝 (gap u v)) := by
  refine (hx.rep.tendsto_gap hy.rep).congr fun _ => ?_
  rw [gap,gap,← Resize.map_inf,Resize.rk_eq,Resize.rk_eq]
  ring

variable {z : Wire e b}

lemma mul {hb : R.Rep b B} {w : H.site e B} (hz : H.Hears e hb z w) :
    H.Hears e (R.rep_mul ha hb) (fun t => (seed e t).src.mul (x t) (z t)) ((H.site e).mul u w) :=
  ((H.lim e).strong_mul hx hz).congr
    (.of_forall fun _ => (Resize.map_mul ..).symm)

lemma act (hb : R.Rep b B) (g : A.Iso B)
    (h : ∀ᶠ t in P.V.f, ∃ f, R.Mark g t.2 f ∧ (seed e t).src.act f (x t) = z t) :
    H.Hears e hb z ((H.site e).act g u) := by
  refine (H.lim e).strong_act_ae _ hx g ?_
  filter_upwards [h] with t ht
  obtain ⟨f,hf,eq⟩ := ht
  refine ⟨f,H.mark g t hf,?_⟩
  rw [← Resize.map_act,eq]

end Hears
end Receiver
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
