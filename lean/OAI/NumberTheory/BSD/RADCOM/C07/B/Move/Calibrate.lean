module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Move.Kernels
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.CalPair
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Operations
import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.SplitDP
import OAI.NumberTheory.BSD.RADCOM.Pencil.HomBox
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Submodule
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Extend
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Functor
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Image
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Transport
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Scale
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Transport of vertical markers: calibration

The natural splitting from Kernels gives a pen iso on generic slots on
pairs of DP widths, for both operations. This extends over the full pd
domain. On the latter the iso carries masked kernels by cofinality.
Hence the comparison on the event quotient (on the event tail),
reducing the calibration condition to general transport and scaling
of Gram.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseV.Move

open Sheet Cones Pen

section
variable {T : Tower} [T.Laws] {W U : Coh} [W.Coords] [U.Coords]
  {P : GoodSet} [W.RRegular P] [U.RRegular P] {G : QGroup}
  {L M : W.G.Map U.G} [L.PP] [M.PP] [L.Total] [M.Total]
  {φ : W.G.Ob → W.G.Ob → U.G.Arr}
  {y z : Finset ℕ}

/-- Box iso carrying specified cuts yields a quotient iso on the tail. -/
private lemma quotient_iso [Pen.Laws]
    {F : Pen T W.C} {H : Pen T U.C}
    (hf : F.PD (y ∪ z)) (hh : H.PD (y ∪ z)) (hd : Disjoint y z)
    {a} (ha : (F.gen.push L).IsoBox H.gen a (dpDom y) (dpDom z))
    {D E x h} (hx : F.PEC D x) (hy : H.PEC E h) (he : D = E)
    (carry : ∀ {A C : HMat ℕ}, A.DP y → C.DP z →
      (a A C).map (L.cut (x (A+C))) = h (A+C)) :
    ∃ b, (((F.over D).gen.quot x).push L).Iso ((H.over E).gen.quot h) b := by
  subst E
  let S := boxDom (dpDom y) (dpDom z)
  have hs : S ⊆ (F.gen.push L).dom ∩ H.gen.dom := by
    rw [push_dom, gen_dom, gen_dom, hf.dom, hh.dom, Set.inter_self]
    unfold S; rw [boxDom_dpDom hd]
    exact dpDom_subset_pdDom
  have co : Cofinal H.gen.supp S := by
    unfold S; rw [gen_supp, hh.supp, boxDom_dpDom hd]
    exact dp_cofinal _
  obtain ⟨iso, i⟩ := ha.extend (dp_grid y).toWidths (dp_grid z).toWidths hd
    (hf.lex.gen.pushT L) hh.lex.gen hs co
  have dom : H.gen.dom ⊆ (F.gen.push L).dom := (hh.dom.trans hf.dom.symm).subset
  have k := iso.right dom
  have eq := ((hx.lex.pushT L).map_iso dom k).eq_cofinal hy.lex hh.domain
    (hs.trans Set.inter_subset_right) co (by
      rintro _ ⟨A, hA, C, hC, rfl⟩
      dsimp only
      rw [i hA hC]
      exact carry hA hC)
  have r := (k.mono (show D ⊆ H.gen.dom from hy.subset)).over D D
  obtain ⟨_,j⟩ := (hx.flat.presents.pushT L).iso_quot
  exact ⟨_, (j.symm.trans (r.quot ((hx.flat.pushT L).toStable) hy.flat.toStable
    (fun _ e => eq (hy.subset e)))).iso Set.inter_subset_left⟩

variable [T.Levels] [T.Bridge] [VMark.JointTheory]
  {v : PhaseV T W P G} {u : PhaseV T U P G}
  {c c' K : ℝ} {B : Box}

private lemma split_obj (hv : v.Valid y c K) (hd : Disjoint y z)
    {A C : HMat ℕ} (ha : A ∈ dpDom y) (hc : C ∈ dpDom z) (B w) :
    (v.slot z B w).gen.obj (A+C) =
      (v.vertical B w).gen.obj A * hz W T C := by
  rw [gen_obj, ((hv.jointLaw hd).slot_product B w).obj
    (hv.pd.mem (dpDom_subset_pdDom ha)) (dpDom_subset_pdDom hc), W.η.ob_mulT]
  rfl

private lemma split_map (hv : v.Valid y c K) (hd : Disjoint y z)
    {A A' C C' : HMat ℕ} {s t} (ha : A ∈ dpDom y) (ha' : A' ∈ dpDom y)
    (hc : C ∈ dpDom z) (hc' : C' ∈ dpDom z) (hs : s ∈ T.H (A'-A)) (ht : t ∈ T.H (C'-C))
    (B w) :
    (v.slot z B w).gen.map (A+C) (A'+C') (s*t) =
      (v.vertical B w).gen.map A A' s * W.η.arr (W.mark T C C' t) := by
  rw [gen_map, ((hv.jointLaw hd).slot_product B w).map
    (hv.pd.mem (dpDom_subset_pdDom ha)) (hv.pd.mem (dpDom_subset_pdDom ha'))
    (dpDom_subset_pdDom hc) (dpDom_subset_pdDom hc') hs ht, W.η.arr_mulT]
  rfl

omit [L.Total] [M.Total] in
private lemma split_iso (hv : v.Valid y c K) (hu : u.Valid y c' K)
    (t : Tail T L M φ) (hd : Disjoint y z) (B w)
    (vert : (u.vertical B w).gen = (v.vertical B w).gen.push L) :
    ((v.slot z B w).gen.push L).IsoBox (u.slot z B w).gen
      (fun A C => φ ((v.vertical B w).gen.obj A) (hz W T C))
      (dpDom y) (dpDom z) := by
  refine ⟨.of_mul ?_ ?_, fun _ _ => t.iso ..⟩
  · intro A C ha hc
    rw [push_obj (L := L), split_obj hv hd ha hc, split_obj hu hd ha hc, vert, push_obj (L := L), ← t.hz_ob hc]
    exact t.on ..
  · intro A A' C C' s r ha ha' hc hc' hs hr
    rw [push_map (L := L), split_map hu hd ha ha' hc hc' hs hr, split_map hv hd ha ha' hc hc' hs hr,
      vert, push_map (L := L), ← t.hz_arr hc hc' hr]
    have h := (t.nat ((v.vertical B w).gen.map A A' s) (W.η.arr (W.mark T C C' r))).symm
    simpa using h

variable [Pen.Laws] [W.TorComplete] [U.TorComplete]
  [VMark.PECTheory] [MaskTheory] [Coh.HJetAPI]

private lemma gram_relation [L.Linear KB]
    (hv : v.Valid y c K) (hu : u.Valid y c' K) (hm : v.Masks y) (hm' : u.Masks y)
    (good : ∀ p ∈ P, T.E.Good p)
    (t : Tail T L M φ) (f : Fiber L v.q u.q)
    {Y : Tests T U.N} (hy : Y.Good)
    {i j e l A S} (p : CalPair y B i j e l A) (hs : MeasurableSet S) (w)
    (vert : (u.vertical B w).gen = (v.vertical B w).gen.push L)
    (proj : ∀ D, L.arr (v.proj D B w S) = u.proj D B w S) :
    u.calGram Y B w i j e l S A = ((v.calQ B w i j e l S).push L).gram Y.g Ob.rk A := by
  have h := (hv.jointLaw p.room.disjoint).slot_pd B w
  have h' := (hu.jointLaw p.room.disjoint).slot_pd B w
  obtain ⟨_,r⟩ := quotient_iso h h' p.room.disjoint
    (split_iso hv hu t p.room.disjoint B w vert)
    ((p.masked hv hm good hs).pec w) ((p.masked hu hm' good hs).pec w)
    (by rw [hv.y_eq, hu.y_eq]) (by
      intro D C hd hc
      rw [vertical_obj hv hd]
      exact t.masked f hv hu hm hm' good p.room p.pairing p.signed p.valid hd hc hs hs (proj D))
  exact (hy.good_g.valid.iso_gram_rank ((p.fine hv hm good hs w).pushT L)
    (p.fine hu hm' good hs w) (h.supp.trans h'.supp.symm) r _).symm

variable [PacketRF.Transport] [PhaseRF.MoveTheory] {Y : Tests T W.N}

private lemma calibration_right (hc : v.Calibration Y y c)
    (hv : v.Valid y c K) (hm : v.Masks y)
    (good : ∀ p ∈ P, T.E.Good p) (hy : Y.Good)
    {N : W.N.Ob} (hN : 0 < N.rk) :
    (v.right N).Calibration Y y (c * N.rk) where
  cross {B i j e l A S} p hs w := by
    have scale : Scaler (fun _ => True) Ob.rk (W.νη.ob N) N.rk :=
      .of_flat (Biexact.flat _) (by intros; trivial)
        (by intros; rw [Ob.rk_mul, W.νη.rk_ob (by wt)])
    rw [gram_relation hv (valid_right hv N) hm (masks_right hm hv hN) good
          (tail_right T _) (fiber_right N v) hy p hs w
          ((across_right v.toVMark N).vertical B w) (fun _ => rfl),
      ← tensR_eq, hy.tuned_g.gram_tensR (p.fine hv hm good hs w).sound_true scale]
    change N.rk • (v.calGram Y B w i j e l S A i j) = _
    rw [hc.cross p hs, smul_smul, mul_comm c N.rk, mul_assoc]
    rfl

private lemma calibration_push [Coh.MarkerAPI] [RFTransport] (hc : v.Calibration Y y c)
    (hv : v.Valid y c K) (hm : v.Masks y)
    (good : ∀ p ∈ P, T.E.Good p) (hy : Y.Good)
    (f : W.Strong U) [f.Coords] :
    (v.push f).Calibration (Y.push f.n) y c where
  cross {B i j e l A S} p hs w := by
    have g : (Y.push f.n).g = Y.g.push f.g :=
      congrArg Y.push f.νη_comp_n
    rw [gram_relation hv (valid_push hv f) hm (masks_push hm hv f) good
          (tail_push T f) (fiber_push f v) (hy.pushT f.n) p hs w
          ((across_push v.toVMark f).vertical B w) (fun _ => rfl),
      g, hy.good_g.valid.gram_rank_pushT f.g (p.fine hv hm good hs w)]
    exact hc.cross p hs w

end

lemma operation [Pen.Laws] [PacketRF.Transport] [PhaseRF.MoveTheory]
    [VMark.JointTheory] [VMark.PECTheory] [MaskTheory] [Coh.HJetAPI] [Coh.MarkerAPI] :
    OperationTheory where
  valid_right hv N := valid_right hv N
  valid_push hv f := valid_push hv f
  masks_right hm hv _ hN := masks_right hm hv hN
  masks_push hm hv f := masks_push hm hv f
  calibration_right hc hv hm good hy _ hN := calibration_right hc hv hm good hy hN
  calibration_push hc hv hm good hy f := calibration_push hc hv hm good hy f

end OAI.NumberTheory.BSD.RADCOM.PhaseV.Move
