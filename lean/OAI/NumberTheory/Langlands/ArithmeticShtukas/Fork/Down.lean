module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork.AJ
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SplitTune
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalSpecVisible
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.VisiblePP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic

/-!
# Turning separators into split tune data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {B E : Base} {r : Reversal B.R E.R}

private theorem sp_iso {v : B.R.Place} (s : Specialization v) [s.Good] (a b : ℝ)
    (C D : B.R.Bundle) (f : IsoA C.obj D.obj) (U : C.Cut) :
    s.sp a b D ((C.map D f.hom).push U) =
      ((v.reduce a b).map f.hom).push (s.sp a b C U) := by
  apply le_antisymm _ (s.push_sp_le _ _ _ _ _ le_rfl)
  have e := s.push_sp_le a b D C (X := (C.map D f.hom).push U) (Y := U) f.inv
    (by rw [← Mor.seq_push, ← Bundle.map_seq, f.hom_inv, Bundle.map_aid, Mor.aid_push])
  have := ((v.reduce a b).map f.hom).push_mono e
  rwa [← Mor.seq_push, ← AF.map_seq, f.inv_hom, AF.map_aid, Mor.aid_push] at this

private theorem transport (p : B.P.Valid) {C : B.R.Bundle} {U V : C.Cut}
    (k : Clean U V) (D : B.R.Bundle) (f : IsoA C.obj D.obj) :
    Clean (C := D) ((C.map D f.hom).push U) ((C.map D f.hom).push V) where
  left := k.left.push _ _
  right := k.right.push _ _
  both := by rw [← Mor.push_sup]; exact k.both.push _ _
  join q a b := by
    have := p.spec (Set.mem_univ q)
    unfold PrimePlaces.sp
    rw [← Mor.push_sup, sp_iso, sp_iso, sp_iso, ← Mor.push_sup]
    exact congrArg _ (k.join q a b)

variable (br : Bridge r)
include br

private theorem meets {C : B.R.Bundle} {U V : C.Cut}
    (k : Clean (C := r.bundle C) (r.cut U) (r.cut V)) (p a b) :
    B.P.sp p a b C (U ⊓ V) = B.P.sp p a b C U ⊓ B.P.sp p a b C V := by
  have := br.left.places.spec (Set.mem_univ p)
  have := br.right.places.spec (Set.mem_univ p)
  have h : r.Reflects (B.P.place p) (E.P.place p) := br.dual.prime p
  have hu := (r.visible_cut _ _).mp k.left
  have hv := (r.visible_cut _ _).mp k.right
  apply h.windowCut_injective (add_neg_cancel a) (add_neg_cancel b) C
  have g {X : C.Cut} := h.windowCut_sp_visible (B.P.spec p) (E.P.spec p) (A := C) (X := X)
    (add_neg_cancel a) (add_neg_cancel b)
  unfold PrimePlaces.sp
  rw [h.windowCut_inf, g (hu.inf hv), g hu, g hv, r.cut_inf]
  exact k.join p _ _

omit br in
theorem corank (r : Reversal B.R E.R) (D : B.R.Bundle) (t : D.Cut) :
    (r.bundle D).rank - rk (r.cut t) = rk t := by
  rw [r.rank_bundle, r.rk_cut, Sb.rk_top]
  exact sub_sub_cancel _ _

private theorem getDown {C D : B.R.Bundle} (n : (C.tensor D).Neutral)
    {x y : C.Cut} {f t : D.Cut} {ε Z}
    (h : Separator (C := r.bundle C) (D := r.bundle D)
      (r.cut x) (r.cut y) (r.cut f) (r.cut t) ε Z) :
    let CD := C.tensor D
    let cyl := (tLeft C.gen).sub t
    ∃ G : CD.Cut, CD.Clear G ∧ x.tensor f ≤ G ∧
      (∀ p a b, B.P.sp p a b CD (G ⊓ cyl) = B.P.sp p a b CD G ⊓ B.P.sp p a b CD cyl) ∧
      dist (G ⊓ cyl) (y.tensor t) ≤ ε * rk t := by
  intro CD cyl
  let prod := (r.bundle C).tensor (r.bundle D)
  let back := r.bundle CD
  let s := prod.map back (r.mulBundle C D).hom
  obtain ⟨G,hg⟩ := r.cut_surjective (P := CD.gen) (s.push Z)
  have rect (a : C.Cut) (b : D.Cut) :
      r.cut (a.tensor b) = s.push ((r.cut a).boxPlus (r.cut b)) := by
    have e : s = _ := r.map_mulBundle_hom C D
    rw [r.cut_tensor, Sb.top_tensor, Sb.tensor_top, e]
    rfl
  have cut : r.cut cyl = s.push ((tLeft (r.bundle C).gen).sub (r.cut t)) := by
    unfold cyl
    rw [← Sb.top_tensor, rect, r.cut_top, Sb.boxPlus, AF.sub_bot, bot_sup_eq]
    rfl
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · have e := r.d_cut CD G
    rw [hg, n.deg, EReal.coe_zero, sub_zero] at e
    exact e.symm.trans ((prod.d_map_iso back (r.mulBundle C D) Z).trans h.clear)
  · apply r.cut_le_cut.mp
    rw [hg, rect]
    exact s.push_mono h.le
  · apply meets br
    rw [hg, cut]
    exact transport br.right.places h.clean back (r.mulBundle C D)
  · rw [← r.isometry_cut.dist_eq, r.cut_inf, hg, cut, ← Mor.push_sup, rect, ← corank r D]
    exact (s.dist_push_le _ _).trans h.dist_le

theorem down [B.R.NeutralTensor] {C D : B.R.N} {x y : B.R.wires.pred C}
    {f t : B.R.wires.pred D} {ε Z}
    (h : Separator (C := r.bundle (B.R.ofN C)) (D := r.bundle (B.R.ofN D))
      (r.cut x) (r.cut y) (r.cut f) (r.cut t) ε Z) :
    let T := B.R.wires.ten
    ∃ G : B.R.wires.pred (C ⊗ₒ D), B.R.wireDeg G = 0 ∧
      T.rect x f ≤ G ∧ CleanMeet G (T.lcyl C t) ∧
      dist (G ⊓ T.lcyl C t) (T.rect y t) ≤ ε * rk t := by
  obtain ⟨G,hg,i,k,d⟩ := getDown br (B.R.neutral_ofN (C ⊗ₒ D)) h
  dsimp only
  rw [B.R.wires_rect, B.R.wires_lcyl, B.R.wires_rect]
  exact ⟨G,hg,i,fun p a b _ => k p a b,d⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork
