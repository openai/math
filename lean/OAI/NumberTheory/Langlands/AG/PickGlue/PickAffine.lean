module

public import OAI.NumberTheory.Langlands.AG.PickGlue
public import OAI.NumberTheory.Langlands.AG.IsEnvelope.Envelope
public import OAI.NumberTheory.Langlands.AG.BranchAPI
public import OAI.NumberTheory.Langlands.AG.AffineEtale
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Classifier
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.Diagonal

/-!
# Pick bijectivity by affine tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.PickGlue

open _root_.CategoryTheory Space

variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable {E : Space k} {f : Z ⟶ X} {i : Z ⟶ E} {p : E ⟶ X}
variable [ChowBM k] [Biv (Space k)] [Orientation k]
variable [FlatAPI k]

private lemma factor (w : i ≫ p = f) (hf : BRep f) (d : OpenImm (Space.diagonal p))
    {j : Z ⟶ Y} {b : Y ⟶ E} (wb : j ≫ b = i) (sm : BSmooth (b ≫ p) 0)
    (dg : OpenImm (Space.diagonal (b ≫ p))) :
    OK w := by
  have wg : j ≫ b ≫ p = f := by rw [← Category.assoc,wb,w]
  have db := Diag.of_comp OpenImm dg
  have one := Op.bijective_pick_smooth wb (Op.rep_pick w hf d) (sm.cancel_diag d) db
  have both := Op.bijective_pick_smooth wg hf sm dg
  constructor
  · constructor
    · intro α β e; apply both.1
      exact (α.pick_pick w hf d wb db wg).symm.trans ((congrArg (fun γ => Op.pick γ wb) e).trans
        (β.pick_pick w hf d wb db wg))
    · intro β
      obtain ⟨α,e⟩ := both.2 (β.pick wb)
      exact ⟨α,one.1 ((α.pick_pick w hf d wb db wg).trans e)⟩
  intro α n h
  have hn := h.pick wb db
  rw [Op.pick_pick _ w hf d wb db wg] at hn
  rw [← α.flat_then_pick wg hf sm.flat dg]
  simpa using (sm.flat.degree.thenAs hn wg)

variable [BranchAPI k] [AffineEtaleAPI k]
  {T U : Space k} {g : Y ⟶ X} {j : Y ⟶ E} {u : T ⟶ X} {v : U ⟶ Y} {q : U ⟶ T}

private lemma affine (h : IsEnvelope f i p) (w : j ≫ p = g) (hg : BRep g)
    (a : Y ⟶ Z) (e : a ≫ i = j)
    (s : IsPullback v q g u) (ht : IsAffine T) : OK (fac w s) := by
  obtain ⟨_,b,c,l,et,bc,lb,t⟩ := h.affine_test (pb.isPullback f u) ht
  let k' := pb.lift c b bc
  have kb : k' ≫ pb.snd .. = b := pb.lift_snd ..
  have r : (v ≫ a) ≫ f = q ≫ u := by
    rw [← h.w,Category.assoc,← Category.assoc a,e,w,s.w]
  let m := pb.lift _ _ r
  have mk : (m ≫ l) ≫ k' = mark w s := by
    apply (pb.isPullback ..).hom_ext
    · rw [Category.assoc,show k' ≫ pb.fst .. = c from pb.lift_fst ..,Category.assoc,← t.w,
        ← Category.assoc,show m ≫ pb.fst .. = _ from pb.lift_fst ..,Category.assoc,e]
      exact (pb.lift_fst ..).symm
    · rw [Category.assoc,kb,Category.assoc,lb,fac]
      exact pb.lift_snd ..
  refine factor (fac w s) (hg.base s) (Diag.base _ h.diagonal (pb.isPullback ..)) mk ?_ ?_
  · rw [kb]; exact (IsAffine.affine (.spec _) ht b).bsmooth_etale et
  · rw [kb]; exact et.etale_diag

variable [GradeLaw (Space k)] [AffineHomotopyAPI k]

lemma ok (n : ℕ) [Fact n.Prime] [ZeroCast k n] [PerfectRing k n]
    (h : IsEnvelope f i p) (w : j ≫ p = g) (hg : BRep g)
    (a : Y ⟶ Z) (e : a ≫ i = j) : OK w := by
  refine of_basis hg h.diagonal (affine_perfection_basis n) ?_
  rintro _ _ _ _ _ s ⟨_,_,ht,rfl⟩
  exact affine h w hg a e s (ht.perfection n)

end OAI.NumberTheory.Langlands.AG.PickGlue
