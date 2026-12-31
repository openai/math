module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.API

/-! Monomial binary shutters. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L}
section
variable [Coherent B.R]

lemma twin {C : Ac} [Abel C] {X Y Z : C}
    {f : Mor X Y} {g : Mor X Z} {e : Mor X X}
    (m : (bip.lift f g).Monic) (a : e ≫ₐ f = f) (b : e ≫ₐ g = 0) :
    ∃ t : Shutter X, t.lit = g.ker ∧ t.dim = f.ker ∧ e = t.iris := by
  have ex (x) : e x ∈ g.ker := Mor.mem_ker.mpr (by
    rw [←Mor.seq_apply,b]; simp)
  have rx (x) : x - e x ∈ f.ker := Mor.mem_ker.mpr (by
    rw [Mor.map_sub, ← Mor.seq_apply,a, sub_self])
  have h : IsCompl g.ker f.ker := by
    constructor
    · rw [disjoint_iff, ← le_bot_iff]
      rintro x ⟨l,r⟩
      apply Sb.mem_bot.mpr
      apply m
      simp [Mor.mem_ker.mp l, Mor.mem_ker.mp r]
    · rw [codisjoint_iff, ← top_le_iff]
      exact fun x _ => Sb.mem_sup_iff.mpr ⟨_,ex x,rx x⟩
  refine ⟨⟨_,_,h⟩,rfl,rfl, Mor.ext fun x => ?_⟩
  exact ((Sb.project_eq_iff h).mpr ⟨ex x,rx x⟩).symm


lemma twin_int {R : Arith} (A B C : R.Bundle)
    {f : Mor A.obj B.obj} {g : Mor A.obj C.obj}
    (h : (bip.lift f g).IsIso) :
    ∃ t : Shutter A.gen, t.lit = (A.map C g).ker ∧ t.dim = (A.map B f).ker ∧
      A.Integral A t.iris := by
  have m := (A.map_isIso (B.bip C) h).monic
  rw [Bundle.map_lift] at m
  obtain ⟨r,_,e⟩ := h
  let u := bip.lift f 0 ≫ₐ r
  have ue : u ≫ₐ bip.lift f g = bip.lift f 0 := by simp [u,e]
  refine (twin (e := A.map A u) m ?_ ?_).imp (fun t ⟨a,b,k⟩ => ⟨a,b,u,k⟩)
  · have d := congrArg (· ≫ₐ bip.fst) ue
    simp at d
    rw [←Bundle.map_seq,d]
  · have d := congrArg (· ≫ₐ bip.snd) ue
    simp at d
    rw [←Bundle.map_seq,d, Bundle.map_zero]


lemma skewKer {R : Arith} (A B C D : R.Bundle) {f : Mor A.obj B.obj} {g : Mor A.obj C.obj}
    {v : Mor C.obj D.obj} {u : Mor B.obj D.obj}
    (h : f ≫ₐ u = g ≫ₐ v) :
    (A.map B f).Sends (A.map C g).ker (B.map D u).ker := by
  intro x hx
  rw [Mor.mem_ker,←Mor.seq_apply, ←Bundle.map_seq, h, Bundle.map_seq _ C,
    Mor.seq_apply, Mor.mem_ker.mp hx]
  simp

structure Zip where
  i : ℕ
  r : ℚ
  pos : 0 < r
  small : r < 1

namespace Zip
variable (z : Zip)

abbrev blade (Y : Yard B L) (I w) :=
  (Y.axis 1 I w z.i).flip (P := Site.origin) (Q := Site.infinity) (by simp) z.r

structure Arm (H : (w : ℝ) → Shutter (Y.bolt.T w).gen) : Prop where
  blade (I w) : (Y.bolt.S I w).Integral (Y.bolt.S I w) (z.blade Y I w).iris
  integral {w} : 0 ≤ w → (Y.bolt.T w).Integral (Y.bolt.T w) (H w).iris
  ev (I) {w} : 0 ≤ w →
    (z.blade Y I w).iris ≫ₐ Y.bolt.evG I w = Y.bolt.evG I w ≫ₐ (H w).iris
  radial (p) {u w} : 0 ≤ u → u ≤ w →
    (H w).iris ≫ₐ Y.bolt.radTG p u w = Y.bolt.radTG p u w ≫ₐ (H u).iris

lemma assemble (Y : Yard B L) : ∃ H, z.Arm (Y := Y) H := by
  obtain ⟨b,c,f,g,e,d⟩ := Slice.exists_split 1 z.i z.pos z.small
  have left I w : (z.blade Y I w).lit = (Y.jet.projSG g I w).ker := by
    simpa only [d] using! Y.laws.left I w e
  have right I w : (z.blade Y I w).dim = (Y.jet.projSG f I w).ker := by
    have a : (((1 : Shape) z.i : ℝ)) - z.r = c z.i := by
      exact_mod_cast (by rw [←e.sum,d]; ring : (1 : Shape) z.i - z.r = c z.i)
    rw [←Y.laws.right I w e, ←a]
    rfl
  choose H r l k using show ∀ w, ∃ s : Shutter (Y.bolt.T w).gen,
      (0 ≤ w → s.lit = ((Y.bolt.T w).map ((Y.tape c).T w) ((Y.jet.proj g).T w)).ker) ∧
      (0 ≤ w → s.dim = ((Y.bolt.T w).map ((Y.tape b).T w) ((Y.jet.proj f).T w)).ker) ∧
      (0 ≤ w → (Y.bolt.T w).Integral (Y.bolt.T w) s.iris) from by
    intro w
    by_cases p : 0 ≤ w
    · obtain ⟨s,r,l,k⟩ := twin_int _ _ _ (Y.laws.splitT e p)
      exact ⟨_,fun _ => r,fun _ => l,fun _ => k⟩
    · exact ⟨⊥,by simp [p]⟩
  refine ⟨H,?_,fun p => k _ p,?_,?_⟩
  · intro I w
    obtain ⟨s,x,y,i⟩ := twin_int _ _ _ (Y.laws.splitS I w e)
    rw [ext ((left I w).trans x.symm) ((right I w).trans y.symm)]
    exact i
  · intro I w p
    apply Sb.project_natural
    · rw [left, r w p]
      exact skewKer _ _ _ _ ((Y.laws.valid g).ev I p)
    · rw [right, l w p]
      exact skewKer _ _ _ _ ((Y.laws.valid f).ev I p)
  · intro q u w p a
    apply Sb.project_natural
    · rw [r w (p.trans a),r u p]
      exact skewKer _ _ _ _ ((Y.laws.valid g).radT q p a)
    · rw [l w (p.trans a),l u p]
      exact skewKer _ _ _ _ ((Y.laws.valid f).radT q p a)

def tooth (Y : Yard B L) := (z.assemble Y).choose

lemma arm (Y : Yard B L) : z.Arm (z.tooth Y) := (z.assemble Y).choose_spec

lemma compat (Y : Yard B L) (I w) (u : Zip) :
    (z.blade Y I w).Compat (u.blade Y I w) := by
  by_cases e : z.i = u.i
  · unfold blade
    rw [e]
    exact (MDS.line _ (by simp)).compat ..
  · exact ((Y.cross _ _ _ e).flip (by simp) _).flip (by simp) _

lemma keeps (Y : Yard B L) {w} (p : 0 ≤ w) (I) (U : (Y.bolt.S I w).Cut)
    (h : ∀ i, (Y.axis 1 I w i).Stable U) :
    (z.tooth Y w).Keeps ((Y.bolt.evG I w).push U) := by
  unfold Keeps castOn
  rw [←Mor.seq_push,←(z.arm Y).ev I p,Mor.seq_push]
  exact (Mor.push_mono _) ((h z.i).flip (by simp) _)

end Zip
end

lemma boxMass {L m : ℝ} (h : 0 < L) (p : 0 < m) :
    ∃ I : Box L, I.mass = m := by
  let I : FBand L := ⟨0,L,h,by simp⟩
  exact ⟨⟨I,m/I.len,div_pos p I.len_pos⟩, by simp [Box.mass,I.len_pos.ne']⟩

lemma Zip.comm [Full B.R] [ETape.RankAPI] (Y : Yard B L) {w} (p : 0 ≤ w)
    (z u : Zip) :
    (u.tooth Y w).iris ≫ₐ (z.tooth Y w).iris =
      (z.tooth Y w).iris ≫ₐ (u.tooth Y w).iris := by
  obtain ⟨I,m⟩ := boxMass (Y.valid 1).pos (show 0 < w+1 by linarith)
  apply ((Y.valid 1).rankLaws.eval_epic (B := I) p (by rw [m]; linarith)).cancel.mp
  have k := (z.compat Y I w u).comm
  have za := (z.arm Y).ev I p
  have ua := (u.arm Y).ev I p
  rw [←Mor.seq_assoc,←ua,Mor.seq_assoc,←za, ←Mor.seq_assoc,k,
    Mor.seq_assoc,ua,←Mor.seq_assoc,za,Mor.seq_assoc]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
