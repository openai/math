module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Glass
public import OAI.NumberTheory.Langlands.Post
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Square transfer and reflection

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter MeasureTheory
open scoped Ac

variable {R S : Arith} {X Y Z : R.B} {X' Y' Z' : S.B}
variable {J : Type} [MeasurableSpace J]

theorem cell_iso (m : Label X J) (i : IsoA X Y) (E) :
    (m.iso i).cell E = (R.gen.map i.hom).push (m.cell E) := by
  rw [Meter.iso, Meter.cell_push]
  rfl

theorem label_trans (m : Label X J) (i : IsoA X Y) (j : IsoA Y Z) :
    m.iso (i.trans j) = (m.iso i).iso j := by
  ext E
  rw [cell_iso, cell_iso, cell_iso, IsoA.trans_hom, AF.map_seq, Mor.seq_push]

theorem iso_meter {m : Label X J} {n : Label Y J} (i : IsoA X Y)
    (h : ∀ E, MeasurableSet E → ∃ f g,
      (R.gen.map f).range = m.cell E ∧
      (R.gen.map g).range = n.cell E ∧ f ≫ₐ i.hom = i.hom ≫ₐ g) :
    m.iso i = n := by
  refine Meter.ext fun E hE => ?_
  obtain ⟨f,g,hf,hg,hc⟩ := h E hE
  rw [cell_iso, ← hf, ← hg, ← Mor.range_seq, ← AF.map_seq, hc, AF.map_seq]
  exact (R.gen.iso i).hom_epic.range_seq _

def Pane (m : AddMap R S) (i : IsoA (m.bundleAF X) X') (j : IsoA (m.bundleAF Y) Y')
    (a : Mor X Y) (b : Mor X' Y') : Prop :=
  m.bundleAF.map a ≫ₐ j.hom = i.hom ≫ₐ b

namespace Pane
variable {m : AddMap R S} {i : IsoA (m.bundleAF X) X'} {j : IsoA (m.bundleAF Y) Y'}
    {k : IsoA (m.bundleAF Z) Z'}
variable {a a' : Mor X Y} {b b' : Mor X' Y'}

theorem seq {c : Mor Y Z} {d : Mor Y' Z'} (h : Pane m i j a b) (h' : Pane m j k c d) :
    Pane m i k (a ≫ₐ c) (b ≫ₐ d) := by
  unfold Pane
  rw [AF.map_seq, Mor.seq_assoc, h', ← Mor.seq_assoc, h, Mor.seq_assoc]

theorem zero : Pane m i j 0 0 := by simp [Pane]

theorem sub (h : Pane m i j a b) (h' : Pane m i j a' b') :
    Pane m i j (a - a') (b - b') := by
  unfold Pane
  rw [AF.map_sub, Mor.sub_seq, Mor.seq_sub, h, h']

theorem gen_m (m : AddMap R S) (a : Mor X Y) :
    S.gen.map (m.bundleAF.map a) = m.g.map (R.gen.map a) :=
  m.bundle_map _ _ _

theorem range_image (h : Pane m i j a b) :
    (S.gen.map j.hom).push (m.g.sub (R.gen.map a).range) = (S.gen.map b).range := by
  rw [m.exactG.sub_range, ← gen_m, ← Mor.range_seq, ← AF.map_seq, h, AF.map_seq]
  exact (S.gen.iso i).hom_epic.range_seq _

theorem rank (h : Pane m i j a b) (hm : m.PreservesRank) :
    imageRank a = imageRank b := by
  rw [imageRank, imageRank, ← h.range_image]
  change _ = rk ((Spec.wires S).rankIso j (m.cutRankHom hm Y _))
  rw [RankHom.rk_apply, RankPP.rankIso_scale, one_mul, RankHom.rk_apply,
    AddMap.cutRankHom_scale, one_mul]

theorem reflect (h : Pane m i j a b) (h' : Pane m i j a' b') (hm : m.PreservesRank)
    (he : b = b') : a = a' := by
  rw [← sub_eq_zero, ← imageRank_zero, (h.sub h').rank hm, imageRank_zero, he, sub_self]

theorem brank_eq (i : IsoA (m.bundleAF X) X') (hm : m.PreservesRank) :
    brank X = brank X' :=
  (hm (R.gen X)).symm.trans (S.rank_iso (S.gen.iso i))

theorem meter (hm : m.PreservesRank) (i : IsoA (m.bundleAF X) X')
    {x : Label X J} {y : Label X' J}
    (h : ∀ E, MeasurableSet E → ∃ f g,
      (R.gen.map f).range = x.cell E ∧
      (S.gen.map g).range = y.cell E ∧ Pane m i i f g) :
    (postLabel m hm x).iso i = y := by
  refine Meter.ext fun E hE => ?_
  obtain ⟨f,g,hf,hg,hc⟩ := h E hE
  rw [cell_iso, postLabel, Meter.cell_push, AddMap.cutRankHom_apply, ← hf, ← hg]
  exact hc.range_image
end Pane

section
variable [Division] {d : Type} [Fintype d]

theorem Glass.reflect
    {m : AddMap R S} (hm : m.PreservesRank)
    {A : Diagram d R.B} {B : Diagram d S.B}
    {p : ArrayProj A J} {q : ArrayProj B J} {μ : Measure J}
    (h : Glass B q μ)
    (i : ∀ W, IsoA (m.bundleAF (A W)) (B W))
    (nat : ∀ {W V} (a : Division.Arrow W V), Pane m (i W) (i V) (A.map a) (B.map a))
    (proj : ∀ {E}, MeasurableSet E → ∀ W, Pane m (i W) (i W) (p E W) (q E W)) :
    Glass A p μ where
  pos := by rw [Pane.brank_eq (i 0) hm]; exact h.pos
  probability := h.probability
  natural he := by
    intro W V hw hv a
    exact ((nat a).seq (proj he _)).reflect ((proj he _).seq (nat a)) hm
      (h.natural he hw hv a)
  idem he W := ((proj he W).seq (proj he W)).reflect (proj he W) hm (h.idem he W)
  disjoint he hf hd := ((proj he _).seq (proj hf _)).reflect Pane.zero hm
    (h.disjoint he hf hd)
  weight he := by rw [(proj he _).rank hm, Pane.brank_eq (i 0) hm, h.weight he]

end

theorem label_post_iso (m : AddMap R S) (hm : m.PreservesRank) (x : Label X J) (i : IsoA X Y) :
    postLabel m hm (x.iso i) = (postLabel m hm x).iso (m.bundleAF.iso i) := by
  refine Meter.ext fun E _ => ?_
  rw [cell_iso, postLabel, postLabel, Meter.cell_push, cell_iso, Meter.cell_push,
    AddMap.cutRankHom_apply, AddMap.cutRankHom_apply, m.exactG.sub_push, ← Pane.gen_m]
  rfl

variable {P : R.B} {Q : S.B}

theorem pane_right (m : TMap R S) {a : Mor X Y} {b : Mor X' Y'}
    {i : IsoA (m.bundleAF X) X'} {j : IsoA (m.bundleAF Y) Y'}
    (h : Pane m.toAddMap i j a b) (k : IsoA (m.bundleAF P) Q) :
    Pane m.toAddMap (postPairIso m i k) (postPairIso m j k) (a ⊗ₐ aid _) (b ⊗ₐ aid _) := by
  unfold Pane postPairIso
  simp only [IsoA.trans_hom, IsoA.tensor_hom, IsoA.symm_hom, Mor.seq_assoc]
  change m.bundleT.map _ ≫ₐ _ = _
  rw [← Mor.seq_assoc, STFun.mul_inv_nat, Mor.seq_assoc, tMap_seq_tMap, tMap_seq_tMap,
    AF.map_aid, Mor.aid_seq, Mor.seq_aid]
  rw [← h]
  rfl

private theorem postPairIso_after (m : TMap R S) (i : IsoA (m.bundleAF X) X')
    (k : IsoA (m.bundleAF P) Q) :
    (postPairIso m (.refl _) k).trans (i.tensor (.refl Q)) = postPairIso m i k := by
  apply IsoA.ext
  simp only [postPairIso, IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom, Mor.seq_assoc,
    tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]

variable [Division] {d : Type} [Fintype d]
variable {A : FramedList P d J} {B : FramedList Q d J}

theorem framed_post_iso
    (m : TMap R S) (hm : m.PreservesRank) (k : IsoA (m.bundleAF P) Q)
    (i : ∀ W, IsoA (m.bundleAF (A.A W)) (B.A W))
    (nat : (A.A.post m.bundleAF).Natural B.A Set.univ (fun W => (i W).hom))
    (lab : (postLabel m.toAddMap hm A.m).iso (postPairIso m (i 0) k) = B.m) :
    (A.post m hm k).IsIso B := by
  refine ⟨i,nat,?_⟩
  dsimp only [FramedList.post, postPair]
  rwa [← label_trans, postPairIso_after]

theorem framed_iso_trans {B C : FramedList P d J}
    (h : A.IsIso B) (h' : B.IsIso C) : A.IsIso C := by
  obtain ⟨i, hi, e⟩ := h
  obtain ⟨j, hj, e'⟩ := h'
  refine ⟨fun W => (i W).trans (j W), ?_, ?_⟩
  · intro W V hw hv a
    simp only [IsoA.trans_hom]
    rw [← Mor.seq_assoc, hi hw hv, Mor.seq_assoc, hj hw hv, Mor.seq_assoc]
  · rw [← e', ← e, ← label_trans, ← IsoA.tensor_trans, IsoA.trans_refl]

theorem framed_iso_post (m : TMap R S) (hm : m.PreservesRank) (k : IsoA (m.bundleAF P) Q)
    {A' : FramedList P d J} (h : A.IsIso A') :
    (A.post m hm k).IsIso (A'.post m hm k) := by
  obtain ⟨i, hi, e⟩ := h
  refine framed_post_iso m hm k (fun W => m.bundleAF.iso (i W)) ?_ ?_
  · intro W V hw hv a
    exact (m.bundleAF.map_seq _ _).symm.trans
      ((congrArg m.bundleAF.map (hi hw hv a)).trans (m.bundleAF.map_seq _ _))
  · dsimp only [FramedList.post, postPair]
    rw [← e, label_post_iso, ← label_trans, ← postPairIso_after]
    congr 1
    apply IsoA.ext
    symm
    exact pane_right m
      (show Pane m.toAddMap (.refl _) (.refl _) (i 0).hom (m.bundleAF.map (i 0).hom)
        from by simp [Pane]) k

/-- Comparison of the raw arrays of idempotents over a tensor functor,
also usable before giving any meter structures. -/
def ArrayTurn (m : TMap R S) (k : IsoA (m.bundleAF P) Q)
    (A : Diagram d R.B) (B : Diagram d S.B)
    (p : ArrayProj (A.post (tRight P)) J)
    (q : ArrayProj (B.post (tRight Q)) J) : Prop :=
  ∃ i : ∀ W, IsoA (m.bundleAF (A W)) (B W),
    (A.post m.bundleAF).Natural B Set.univ (fun W => (i W).hom) ∧
    ∀ E, MeasurableSet E → ∀ W,
      Pane m.toAddMap (postPairIso m (i W) k) (postPairIso m (i W) k) (p E W) (q E W)

variable {m : TMap R S} {k : IsoA (m.bundleAF P) Q} {μ ν : Measure J}

theorem ArrayTurn.glass (hm : m.PreservesRank)
    {A : Diagram d R.B} {B : Diagram d S.B}
    {p : ArrayProj (A.post (tRight P)) J}
    {q : ArrayProj (B.post (tRight Q)) J}
    (h : ArrayTurn m k A B p q) (h' : Glass (B.post (tRight Q)) q μ) :
    Glass (A.post (tRight P)) p μ := by
  obtain ⟨i,hi,hp⟩ := h
  refine h'.reflect hm (fun W => postPairIso m (i W) k) ?_ (fun he => hp _ he)
  intro W V a
  exact pane_right m
    (show Pane m.toAddMap (i W) (i V) (A.map a) (B.map a) from
      hi (Set.mem_univ W) (Set.mem_univ V) a)
    k

theorem ArrayTurn.iso (hm : m.PreservesRank)
    {p : ArrayProj A.full J} {q : ArrayProj B.full J}
    (h : ArrayTurn m k A.A B.A p q)
    (hx : Displays A.full p μ A.m) (hy : Displays B.full q ν B.m) :
    (A.post m hm k).IsIso B := by
  obtain ⟨i,hi,hp⟩ := h
  refine framed_post_iso m hm k i hi (Pane.meter hm _ ?_)
  exact fun _ he => ⟨_,_,(hx.projects he).range, (hy.projects he).range, hp _ he 0⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
