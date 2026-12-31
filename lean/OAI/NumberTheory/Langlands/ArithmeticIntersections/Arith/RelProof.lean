module

public import OAI.NumberTheory.Langlands.RecoverProof
public import OAI.NumberTheory.Langlands.RelDegree
import OAI.NumberTheory.Langlands.AF

/-!
# Proof of rank-limit rules on relations
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
variable {p : Passage U R S}
variable {A C E G : ∀ i, (R i).Bundle} {B D F H : S.Bundle}
variable {b : Bridge p A B} {d : Bridge p C D}
variable {e : Bridge p E F} {j : Bridge p G H}

namespace Bridge

section

variable (b d e j)

theorem GenMor_interleave :
    ((b.bip d).bip (e.bip j)).GenMor ((b.bip e).bip (d.bip j))
      (fun _ => (bip.interleave ..).hom) (bip.interleave ..).hom :=
  ((b.GenMor_fst d).bip_map (e.GenMor_fst j)).lift ((b.GenMor_snd d).bip_map (e.GenMor_snd j))

theorem GenMor_rightBip :
    ((b.bip d).tensor e).GenMor ((b.tensor e).bip (d.tensor e))
      (fun _ => ((tRight _).bipIso _ _).hom) ((tRight _).bipIso _ _).hom :=
  ((b.GenMor_fst d).tMap e.GenMor_aid).lift ((b.GenMor_snd d).tMap e.GenMor_aid)

theorem GenMor_leftBip :
    (e.tensor (b.bip d)).GenMor ((e.tensor b).bip (e.tensor d))
      (fun _ => ((tLeft _).bipIso _ _).hom) ((tLeft _).bipIso _ _).hom :=
  (e.GenMor_aid.tMap (b.GenMor_fst d)).lift (e.GenMor_aid.tMap (b.GenMor_snd d))

theorem Rel_refl : b.Rel b (fun _ => .refl _) (.refl _) := by
  simp only [← RelA.aid_asRel]
  exact ⟨b.GenMor_aid⟩

end

variable {r : ∀ i, RelA (A i).gen (C i).gen} {s : RelA B.gen D.gen}

private theorem push_aux (h : b.Rel d r s) {X Y} (hX : b.Cut X Y) :
    d.Cut (fun i => (r i).push (X i)) (s.push Y) := by
  simp only [RelA.push_eq]
  exact (b.GenMor_snd d).push (h.cut.inf ((b.GenMor_fst d).pull hX))

private theorem prod_aux (h : b.Rel d r s) {r' s'} (h' : e.Rel j r' s') :
    (b.bip e).Rel (d.bip j) (fun i => (r i).prod (r' i)) (s.prod s') := by
  constructor
  simp only [RelA.sb_prod]
  exact (b.GenMor_interleave d e j).push (h.cut.prod h'.cut)

end Bridge

theorem RelRules.proof : RelRules p where
  unique h k := RelA.sb_inj.mp (h.cut.unique k.cut)
  congr h _ e := ⟨h.cut.congr (e.mono fun _ hi => congrArg RelA.sb hi)⟩
  le h h' k := RelA.sb_le.mp (h.cut.mono h'.cut (k.mono fun _ hi => RelA.sb_le.mpr hi))
  flip {_ _ _ _ b d _ _} h := by
    constructor
    simp only [RelA.sb_flip]
    exact ((b.GenMor_snd d).lift (b.GenMor_fst d)).push h.cut
  seq {_ _ _ _ _ _ b _ _ _ _ _ _} h h' := by
    constructor
    simp only [RelA.sb_seq]
    exact Bridge.push_aux (Bridge.prod_aux b.Rel_refl h') h.cut
  prod h h' := Bridge.prod_aux h h'
  right {_ _ _ _ _ _ b d _ _} h e := by
    constructor
    simp only [AF.sb_relMap]
    exact (b.GenMor_rightBip d e).push (h.cut.right e)
  left {_ _ _ _ _ _ b d _ _} h e := by
    constructor
    simp only [AF.sb_relMap]
    exact (b.GenMor_leftBip d e).push (h.cut.left e)
  push h hX := Bridge.push_aux h hX

namespace Bridge.Rel

variable {r : ∀ i, RelA (A i).gen (C i).gen} {s : RelA B.gen D.gen}

theorem dom (h : b.Rel d r s) : b.Cut (fun i => (r i).dom) s.dom := by
  simp only [RelA.dom_eq]
  exact (b.GenMor_fst d).push h.cut

theorem range (h : b.Rel d r s) : d.Cut (fun i => (r i).range) s.range := by
  simp only [RelA.range_eq]
  exact (b.GenMor_snd d).push h.cut

theorem ker (h : b.Rel d r s) : b.Cut (fun i => (r i).ker) s.ker := by
  simp only [RelA.ker_eq]
  exact (b.GenMor_inl d).pull h.cut

theorem mulVal (h : b.Rel d r s) : d.Cut (fun i => (r i).mulVal) s.mulVal := by
  simp only [RelA.mulVal_eq]
  exact (b.GenMor_inr d).pull h.cut

end Bridge.Rel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
