module

public import OAI.NumberTheory.Langlands.BlochKato.SalvageAPI
import OAI.NumberTheory.Langlands.BlochKato.Weave.Fusion
import OAI.NumberTheory.Langlands.BlochKato.World.Bare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutExact
import OAI.NumberTheory.Langlands.CutLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.MPZoom

/-!
# Pattern fusion and the coverage criterion for packet prices
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
namespace Weave

open Analysis.Langlands Langlands

open Descent World Langlands.ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s}

variable {ι : Type} {i : Bool}

/-- Cell piece of an activation. -/
def bead (x : W.Pattern ι) (j : ι) (u : x.I j) :=
  Square.atomUp W.fresh.emb ((x.frame j).other u)

lemma bead_support {x : W.Pattern ι} [Fintype ι] {v}
    (h : x.stitches.Based v) (j u) : Supports v (bead x j u) := by
  intro e he
  have q : e • (x.frame j).other u = (x.frame j).other u :=
    h j _ e he
  rw [bead, ← Square.atomUp_act, q]

lemma atom_anti : Antitone (Square.atomUp W.fresh.emb) := by
  intro a b le
  exact sup_eq_left.mp ((Square.atomUp_sup _ _ _).symm.trans
    (congrArg _ (inf_eq_left.mpr le)))

lemma bead_unit (x : W.Pattern ι) (j u) : bead x j u ≤ Cut.unit :=
  (atom_anti bot_le).trans_eq (Square.atomUp_bot _)

def notch (i : Bool) (x : W.Pattern ι) (j : ι) (u : x.I j) : MP (C.G k) ℝ :=
  .single 0 (depth i x j u).toProfile

variable [Fintype ι] {x y : W.Pattern ι}

lemma notch_mass (h : x.Valid) (j u) :
    (notch i x j u).mass ≤ Age.H (x.span i x.width) := by
  rw [notch, MP.mass_single, Age.mass_toProfile (depth_c h ..) (depth_nn h j u)]
  exact Age.H_mono (depth_le h j u)

lemma activate (x : W.Pattern ι) (Q : Chart (C.G k) ℝ) :
    W.activation i x Q = (W.stage.slots.obj Q).lo ⊔
      Finset.univ.sup (fun j : ι => (W.stage.slots.obj Q).lo ⊔
        Finset.univ.sup (fun u : x.I j =>
          W.stage.slots.slot Q (notch i x j u) ⊗ᵤ bead x j u)) := rfl

lemma activate_le (x : W.Pattern ι) (Q : Chart (C.G k) ℝ) (D : Cut W.mega.space) :
    W.activation i x Q ≤ D ↔
      (W.stage.slots.obj Q).lo ≤ D ∧
      ∀ j u, W.stage.slots.slot Q (notch i x j u) ⊗ᵤ bead x j u ≤ D := by
  rw [activate]
  simp only [sup_le_iff, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  exact ⟨fun h => ⟨h.1, fun j => (h.2 j).2⟩, fun h => ⟨h.1, fun j => ⟨h.1, h.2 j⟩⟩⟩

lemma mds (W : World C k B E r s) : W.stage.slots.MDS := W.stage.mds

lemma tensor_cont {v} (h : Local v) (Q : Chart (C.G k) ℝ) (hq : Q.wire ∉ v)
    (b : Cut W.mega.space) (sup : Supports v b) (unit : b ≤ Cut.unit)
    {α : Type} [TopologicalSpace α] {f : α → MP (C.G k) ℝ} (hf : Continuous f) :
    Continuous (fun a => W.stage.slots.slot Q (f a) ⊗ᵤ b) := by
  have mb : W.stage.slots.Mobile := fun e P t => (W.stage.slot_smul ..).symm
  let d a := W.stage.slots.slot Q (f a)
  have cd : Continuous d := ((mds W).slot_interp Q).continuous.comp hf
  have bare : b.Bare := Cut.bare_unit.of_le unit
  have ap a : Apart b (d a) :=
    ⟨_, _, h, .singleton _, sup, mb.supports_slot _ _, Set.disjoint_singleton_right.mpr hq⟩
  have dist_eq a a' :
      dist (d a ⊗ᵤ b) (d a' ⊗ᵤ b) = dist (d a) (d a') * b.rk := by
    rw [Cut.dist_eq_gap, Cut.gap_tensor bare (ap a) (ap a'), Cut.gap_tensor bare (ap a') (ap a),
      Cut.dist_eq_gap, add_mul]
  change Continuous (fun a => d a ⊗ᵤ b)
  refine continuous_iff_continuousAt.mpr fun a => tendsto_iff_dist_tendsto_zero.mpr ?_
  simpa only [dist_eq, zero_mul] using
    (tendsto_iff_dist_tendsto_zero.mp (cd.tendsto a)).mul_const b.rk

namespace Fusion

open Combinatorics.Langlands

variable (F : Fusion i x y) (g : TimeGroup (C.G k))

lemma based {v} (a : x.stitches.Based v) (b : y.stitches.Based v) :
    (F.cloth g).stitches.Based v := by
  intro j t e he
  let A := x.frame (F.l j)
  let D := y.frame (F.r j)
  let p u := D (Prod.mk u ⁻¹' t) ⊓ A.cell u
  change RankAction.iso W.Ext e (⨆ u, p u) = ⨆ u, p u
  rw [OrderIso.map_iSup]
  refine iSup_congr (fun u => ?_)
  have h₁ : e • A.cell u = A.cell u := a _ _ e he
  have h₂ z : e • D z = D z := b _ _ e he
  dsimp only [p]
  rw [RankAction.iso_apply, RankAction.inf, h₁, h₂]

lemma bead_le (j) (u : F.Cell j) :
    bead (F.cloth g) j u ≤ bead x (F.l j) u.1 ∧ bead (F.cloth g) j u ≤ bead y (F.r j) u.2 := by
  have h : ((F.cloth g).frame j).other u =
      (x.frame (F.l j)).other u.1 ⊔ (y.frame (F.r j)).other u.2 :=
    joint_other _ _ (F.framed _ _) u.1 u.2
  exact ⟨atom_anti (le_sup_left.trans_eq h.symm), atom_anti (le_sup_right.trans_eq h.symm)⟩

lemma notch_le (j) (u : F.Cell j) :
    notch i (F.cloth g) j u ≤ notch i x (F.l j) u.1 + (notch i y (F.r j) u.2).zoom g⁻¹ := by
  let s := depth i x (F.l j) u.1
  let t := depth i y (F.r j) u.2
  have sn : 0 ≤ s := depth_nn F.xV _ _
  have tn : 0 ≤ t := depth_nn F.yV _ _
  have sc : s.Compact := depth_c F.xV ..
  have tc : t.Compact := depth_c F.yV ..
  unfold notch
  change _ ≤ Finsupp.single 0 s.toProfile +
    (Finsupp.single (0:ℝ) t.toProfile).zoom g⁻¹
  rw [MP.zoom_single, ← swing_profile tn tc,
    ← Finsupp.single_add,
    ← Age.toProfile_add sc (swing_compact tc g) sn (swing_nn tn g), Finsupp.single_le_single]
  exact Age.toProfile_mono (depth_c (F.valid g) ..) (sc.add (swing_compact tc g))
    (F.depth_dom g j u)

lemma cover {v} (b : (F.cloth g).stitches.Based v) (P Q R : Chart (C.G k) ℝ)
    (xp : Age.H (x.span i x.width) < P.width)
    (yq : Age.H (y.span i y.width) < Q.width) :
    Convolution.Covered W.stage.slots v g P Q R
      (W.activation i x P) (W.activation i y Q)
      (W.activation i x R) (W.activation i (F.cloth g) R) := by
  intro D hd h
  refine (activate_le _ _ _).mpr ⟨((activate_le _ _ _).mp hd).1, ?_⟩
  intro j u
  change F.Cell j at u
  apply le_trans (Cut.tensor_mono ((mds W).slot_mono R (F.notch_le g j u)) le_rfl)
  apply h _ (bead_unit ..) (bead_support b _ _) _ _
    ((notch_mass F.xV _ _).trans_lt xp) ((notch_mass F.yV _ _).trans_lt yq)
  · exact (Cut.tensor_mono le_rfl (F.bead_le g j u).1).trans
      (((activate_le _ _ _).mp le_rfl).2 ..)
  · exact (Cut.tensor_mono le_rfl (F.bead_le g j u).2).trans
      (((activate_le _ _ _).mp le_rfl).2 ..)

lemma notch_cont (j) (u : F.Cell j) :
    Continuous (fun t => notch i (F.cloth t) j u) := by
  have e : Isometry (fun f : Profile (C.G k) => Finsupp.single (0:ℝ) f) :=
    Isometry.of_dist_eq (fun _ _ => MP.dist_single ..)
  exact e.continuous.comp (F.depth_gleams j u).cont

lemma active_cont {v} (h : Local v)
    (b : (F.cloth 1).stitches.Based v) (Q : Chart (C.G k) ℝ) (hq : Q.wire ∉ v) :
    Continuous (fun t => W.activation i (F.cloth t) Q) := by
  let e := (W.stage.slots.obj Q).lo
  let f j (u : F.Cell j) t := W.stage.slots.slot Q (notch i (F.cloth t) j u)
    ⊗ᵤ bead (F.cloth 1) j u
  let d j t := e ⊔ Finset.univ.sup (fun u => f j u t)
  have cf j u : Continuous (f j u) :=
    tensor_cont h Q hq _ (bead_support b j u) (bead_unit ..) (F.notch_cont j u)
  have cd j : Continuous (d j) := continuous_const.sup
    (Continuous.finset_sup_apply (fun u _ => cf j u))
  change Continuous (fun t => e ⊔ Finset.univ.sup (fun j => d j t))
  exact continuous_const.sup (Continuous.finset_sup_apply (fun j _ => cd j))

def beam : W.Beam ι where
  κ := F.S.κ
  z := F.cloth g
  l := ⟨F.l, fun j => F.S.L.w j g⟩
  r := ⟨F.r, fun j => F.S.R.w j g⟩

lemma ferry {v} (h : Local v) (a : x.stitches.Based v) (b : y.stitches.Based v) :
    W.Ferry i x y v F.beam where
  works t := {
    valid := F.valid t
    based := F.based t a b
    l_pos j := F.S.L.nn j t
    r_pos j := F.S.R.nn j t
    span := F.span t
    lift := rfl
    width := rfl
    temp j := congrArg Score2.toScore (F.tone t j)
    cover P Q R _ _ _ := F.cover t (F.based t a b) P Q R
  }
  continuous := F.active_cont h (F.based 1 a b)

end Fusion

public theorem makes_ferry {u v} (m : Local u) (n : Local v) (d : Disjoint u v)
    (a : x.Valid) (b : y.Valid) (l : x.stitches.Based u) (r' : y.stitches.Based v)
    (e : x.age = y.age) (fin : ∀ j, (Set.range (x.age j).sig).Finite) :
    ∃ S, W.Ferry i x y (u ∪ v) S := by
  have t : Nonempty (Fusion i x y) := by
    refine fusion a b (fun j j' s => ?_) e fin
    apply framed_independent _ W.bare.one
    exact fun t => W.bare.rk_inf ⟨_, _, n, m, r' j' s, l j t, d.symm⟩
  obtain ⟨F⟩ := t
  exact ⟨_, F.ferry (m.union n)
    (fun j t => (l j t).mono Set.subset_union_left)
    (fun j t => (r' j t).mono Set.subset_union_right)⟩

end Weave

end OAI.NumberTheory.Langlands.BlochKato
