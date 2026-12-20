module

public import OAI.NumberTheory.BSD.C14.Signed.BinaryCut
public import OAI.NumberTheory.BSD.C14.Signed.Needle
public import OAI.NumberTheory.BSD.Cat.Qlen
import OAI.NumberTheory.BSD.C05.Flags.Dual
import OAI.NumberTheory.BSD.Cat.Scale

/-!
# Realizing a gauge from a binary system

We suppose dual cuts on each page are mapped to the bank, compatibly
with cylinder inclusions and gate action. This gives a Needle.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.Binary
open ShaFiniteness Stage BinaryData C14

variable {C : Stage} [C.Tensor] [C.Full] (b : Binary C)
variable {s t u : Finset ℕ} {g k : Gate}

/-- Gate action on a page. -/
abbrev gate (hg : g.On s) := b.act s (Recodes.of_on hg).cube

lemma gate_one (s : Finset ℕ) : b.gate (s := s) (Gate.on_one _) = .refl _ := by
  unfold gate
  refine Eq.trans ?_ (b.good.act_one s)
  refine congrArg _ (Equiv.ext fun x => ?_)
  obtain ⟨w, rfl⟩ := (Reg.raw s).surjective x
  rw [Recodes.cube_raw]
  rfl

lemma gate_mul (hg : g.On s) (hk : k.On s) :
    b.gate (hg.mul hk) = (b.gate hk).trans (b.gate hg) := by
  unfold gate
  rw [← b.good.act_mul]
  refine congrArg _ (Equiv.ext fun x => ?_)
  obtain ⟨w, rfl⟩ := (Reg.raw s).surjective x
  rw [Recodes.cube_raw, Equiv.Perm.mul_apply, Recodes.cube_raw, Recodes.cube_raw]
  rfl

lemma gate_addr (hg : g.On s) (e : Equiv.Perm s) (ha : ∀ x i, g x (e i) = x i) :
    b.gate hg = Obj.tensorEquiv e (fun _ => b.bit) := by
  refine b.good.act_addr _ _ _ fun x i => ?_
  obtain ⟨w, rfl⟩ := (Reg.raw s).surjective x
  rw [Recodes.cube_raw]
  exact ha _ _

lemma gate_union (d : Disjoint s t) (h : s ∪ t = u)
    (hs : g.On s) (hu : g.On u) :
    ((b.gate hs).tens (.refl _)).trans (b.merge d h) =
      (b.merge d h).trans (b.gate hu) := by
  refine b.good.act_union d h _ _ (fun x => ?_) (fun x => ?_)
  · obtain ⟨w, rfl⟩ := (Reg.raw u).surjective x
    rw [Recodes.cube_raw]
    exact (Recodes.cube_raw (Recodes.of_on hs) w).symm
  · obtain ⟨w, rfl⟩ := (Reg.raw u).surjective x
    rw [Recodes.cube_raw]
    exact funext fun i => hs.out w (Finset.disjoint_right.mp d i.2)

end OAI.NumberTheory.BSD.Binary

namespace OAI.NumberTheory.BSD.C14
open ShaFiniteness Stage BinaryData OrderDual
open scoped HeckeWeil.AR.DualLen

variable {C : Stage} [C.Tensor] [C.Full]
variable {σ : Type*}

structure Reel (b : Binary C) (B : Bank σ) where
  put (s) : (b.cuts s)ᵒᵈ → B.L
  embed (s) : Embed 1 (put s)
  here (s U) : B.Here (bits s) (put s U)
  neutral (s U) : put s U ∈ B.neutral
  gate {s : Finset ℕ} {g : Gate} (hg : g.On s) (U) :
    put s (toDual ((b.gate hg).hom.map U)) =
      B.gate g (put s (toDual U))
  left {s t u} (d : Disjoint s t) (h : s ∪ t = u) (U) :
    put u (toDual (b.leftCut d h U)) = put s (toDual U)
  right {s t u} (d : Disjoint s t) (h : s ∪ t = u) (V) :
    put u (toDual (b.rightCut d h V)) = put t (toDual V)

namespace Reel

open HeckeWeil.AR ProbabilityTheory

variable {b : Binary C} {B : Bank σ} (r : Reel b B)
variable {s t u : Finset ℕ} {g : Gate}

private def lift (s) (x : powFlag b.bit s) : B.X :=
  pushF (r.put s) (dualF x)

private lemma cut_lift (s x t) :
    cut (r.lift s x) t = r.put s (toDual (scut x (-t))) := by
  rw [lift, (r.embed s).toPush.cut_pushF, cut_dualF]

private lemma lift_on (s x) : B.On (bits s) (r.lift s x) := by
  intro t
  rw [cut_lift]
  exact r.here ..

private lemma lift_neutral (s x) : B.Neutral (r.lift s x) := by
  intro t
  rw [cut_lift]
  exact r.neutral ..

private lemma lift_zero (s) : r.lift s 0 = 0 := by
  rw [lift, dualF_zero, (r.embed s).toPush.pushF_zero]

private lemma lift_cadd (s x y) : r.lift s (cadd x y) = cadd (r.lift s x) (r.lift s y) := by
  rw [lift, dualF_cadd, (r.embed s).pushF_cadd]
  rfl

private lemma lift_gate (hg : g.On s) (x) :
    r.lift s (b.action s (Recodes.of_on hg).cube x) = B.act g (r.lift s x) := by
  apply cut_ext
  intro a
  rw [B.cut_act, cut_lift, cut_lift]
  change r.put s (toDual (scut (pushF (b.gate hg).hom.map x) _)) = _
  rw [(b.gate hg).embed.toPush.scut_pushF, r.gate]

private lemma lift_left [C.TensorVol] (d : Disjoint s t) (h : s ∪ t = u) (x) :
    r.lift u (b.left d h x) = r.lift s x := by
  apply cut_ext
  intro a
  rw [cut_lift, cut_lift]
  change r.put u (toDual (scut (pushF (b.leftCut d h) x) _)) = _
  rw [(b.embed_left d h).toPush.scut_pushF, r.left]

private lemma lift_right [C.TensorVol] (d : Disjoint s t) (h : s ∪ t = u) (x) :
    r.lift u (b.right d h x) = r.lift t x := by
  apply cut_ext
  intro a
  rw [cut_lift, cut_lift]
  change r.put u (toDual (scut (pushF (b.rightCut d h) x) _)) = _
  rw [(b.embed_right d h).toPush.scut_pushF, r.right]

private lemma lift_law {x y : powFlag b.bit s} {v}
    (h : displ x y = gaussianReal 0 v) :
    displ (r.lift s x) (r.lift s y) = gaussianReal 0 v := by
  rw [lift, lift, (r.embed s).displ_pushF, ENNReal.ofReal_one, one_smul, displ_dualF,
    ← displ_rev, h, gaussianReal_map_neg, neg_zero]

private lemma dist_lift (s x y) :
    dist (r.lift s x) (r.lift s y) ^ 2 = dist x y ^ 2 := by
  rw [lift, lift, (r.embed s).dist_pushF_sq, one_mul, dist_dualF]

def needle [C.TensorVol] (r : Reel b B) : Needle B where
  P s := r.lift s (b.P s)
  M s := r.lift s (b.M s)
  P_on s := r.lift_on _ _
  M_on s := r.lift_on _ _
  P_neutral s := r.lift_neutral _ _
  M_neutral s := r.lift_neutral _ _
  P_plus d := by
    rw [← r.lift_left d rfl, ← r.lift_right d rfl, ← r.lift_cadd, b.good.P_union]
  M_plus d := by
    rw [← r.lift_left d rfl, ← r.lift_right d rfl, ← r.lift_cadd, b.good.M_union]
  antipode s := by rw [← r.lift_cadd, b.good.antipode, r.lift_zero]
  P_law s := by
    rw [← r.lift_zero s]
    exact r.lift_law (b.good.P_law _)
  P_act hg := by rw [← r.lift_gate hg, b.good.P_act]
  M_act hg := by rw [← r.lift_gate hg, b.good.M_act]
  P_fix {s g} hfix := by
    obtain ⟨a, ha⟩ := g.finite
    let u := s ∪ a
    have hg : g.On u := ha.mono (show a ⊆ u from Finset.subset_union_right)
    have d : Disjoint s (u \ s) := Finset.disjoint_sdiff
    have h : s ∪ (u \ s) = u := Finset.union_sdiff_of_subset Finset.subset_union_left
    have e (x) : west d h ((Recodes.of_on hg).cube x) = west d h x := by
      obtain ⟨w, rfl⟩ := (Reg.raw u).surjective x
      rw [Recodes.cube_raw]
      exact funext fun i => hfix w i i.2
    rw [← r.lift_left d h, ← r.lift_gate hg, b.good.P_control d h _ e]
  P_displ s g := by
    obtain ⟨a, ha⟩ := g.finite
    let u := s ∪ a
    have hg : g.On u := ha.mono (show a ⊆ u from Finset.subset_union_right)
    have d : Disjoint s (u \ s) := Finset.disjoint_sdiff
    have h : s ∪ (u \ s) = u := Finset.union_sdiff_of_subset Finset.subset_union_left
    rw [← r.lift_left d h, ← r.lift_gate hg, dist_lift]
    exact r.lift_law (b.good.P_displ d h _)

end Reel
end OAI.NumberTheory.BSD.C14
