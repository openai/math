module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Theory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.ScaleSystem
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.ScaleValid
import OAI.NumberTheory.Langlands.SGBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.SeedPaste
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric

/-! # Persistence through scaling -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable
open Arith Selection Meters PhysSG

variable {B : Base} [HaveSun] [EvalSimplex] [Full B.R]
    (c : PosReal) [Full (B.scale c).R] {T : PlaceTower} (P : Portable B T)

local notation "gen" => B.R.genericResize c

lemma resizes : Nonempty (Resizes c P (P.rescale c)) := by
  let e : Reframe c P (P.rescale c) := SGNat.refl _
  have hg (w) {L} (x : B.R.generic (P.row (prior c w) L)) : e.gen w x = gen x :=
    (B.scale c).R.generic.act_refl _
  have hl (w p) {L} (x : (B.prime p).system (P.row (prior c w) L)) :
      e.loc w p x = (places B c p).resize x :=
    ((B.scale c).prime p).system.act_refl _
  exact ⟨⟨e,fun _ _ _ => hg .., fun _ _ => hg .., fun _ _ _ => hl ..,
    fun w p L x => by rw [hl]; exact Horizon.regular_rescale w (places B c p) _ x⟩⟩

lemma marking_resizes (h : Timber P) :
    Marking.Resizes B c P.marking (P.rescale c).marking := by
  intro p e e' len S U _ D y hy
  let s := places B c p
  obtain rfl : e = s.eval.symm e' := Arith.Place.Eval.ext fun X _ =>
    mul_left_cancel₀ c.prop.ne' ((len X).symm.trans (s.len_back e' X))
  simp only [marking,System.mark,iSup_apply,Set.iSup_eq_iUnion, Set.mem_iUnion] at hy
  obtain ⟨w,hy⟩ := hy
  cases hy with
  | @mk L x hx =>
    let F := P.slotRegs (prior c w)
    let z := fun j => (x j).eval (X := fun M => (s.eval.symm e').system (F.row M))
      ((P.run (prior c w)).eval (s.eval.symm e'))
    refine ⟨F.row L,z,P.marking.le_hull p _ S U _ ?_, .refl _, fun j _ => ?_⟩
    · simp only [marking,System.mark,iSup_apply,Set.iSup_eq_iUnion, Set.mem_iUnion]
      exact ⟨prior c w,.mk x hx⟩
    · erw [LMS.act_refl]
      unfold z
      beta_reduce
      generalize x j = k
      clear z hx x
      cases k with
      | mk i => exact (eval_sample c w h e' i).symm

theorem scale [B.Regular] [HaveGroupingKit] [EvalRank] (h : P.Correct) :
    ∃ Q : Portable (B.scale c) T, Q.Correct ∧ Nonempty (Resizes c P Q) ∧
      Marking.Resizes B c P.marking Q.marking :=
  ⟨_,h.rescale c,resizes c P,marking_resizes c P h.timber⟩


variable {c P} {Q : Portable (B.scale c) T}

theorem Resizes.patch (t : Resizes c P Q) (w : PosReal) (p)
    (hp : (P.states (prior c w) p).Valid) (hq : (Q.states w p).Valid)
    {J : Type} (u : (B.prime p).Eval → J)
    (h : (P.states (prior c w) p).Patch u) :
    (Q.states w p).Patch (fun ω => u ((places B c p).eval.symm ω)) := by
  intro L x hx
  choose a ha using fun j => (t.frame.bijective_loc w p L).2 ((Q.states w p).rep (x j))
  choose y hy eq using fun j => (t.regular w p L (a j)).mp
    ⟨_,hx j,(ha j).symm⟩
  obtain ⟨z,hz,he⟩ := h y hy
  obtain ⟨b,hb,hb'⟩ := (t.regular w p L _).mpr ⟨_,hz,rfl⟩
  refine ⟨b,hb,fun ω => (((Q.states w p).image ω).inj ..).mp ?_⟩
  let s := places B c p
  rw [← hq.eval _ _ hb, ← hq.eval _ _ (hx _), hb', ← ha, ← eq]
  unfold Reframe.loc
  have move (d : (B.prime p).system (P.row (prior c w) L))
      (hd : (B.prime p).sections.Good d) := (s.good_resize hd).rep_act (t.frame.iso w L) ω
  erw [move _ (hp.sections _ hz), move _ (hp.sections _ (hy _)),
    ← s.there_exact (hp.sections _ hz), ← s.there_exact (hp.sections _ (hy _))]
  rw [hp.eval _ _ hz, hp.eval _ _ (hy _), he]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable
