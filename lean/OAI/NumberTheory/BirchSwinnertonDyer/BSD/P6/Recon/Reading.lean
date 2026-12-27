module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic

/-!
# Reading entries in the precision category

For a morphism between soft PM prefixes, choose a representative
that is literally fixed by idempotents on both sides. Read an entry
at a given row and arbitrary column (extend by zero).
When the depths increase and the square with transition projections
commutes, these readings agree up to small PM weight on the old rows.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6
open Motion

namespace Recon

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C] [CostCat C]
  {W : C}

abbrev Wt (A : PMBase W I) (B c : ℝ) (F : I → Series W W) : Prop :=
  PMWeight A.u (fun i => -B * A.neg i) (fun i => B * A.pos i)
    (fun i => -c * A.prec i) F

def Close (A : PMBase W I) (F G : I → Series W W) : Prop :=
  ∃ c, 0 < c ∧ ∃ B, 0 < B ∧ Wt A B c (fun i => F i - G i)

variable {A : PMBase W I} {F G H : I → Series W W}

lemma weaken {B B' c c' : ℝ} (hb : B ≤ B') (hc : c' ≤ c) (h : Wt A B c F) :
    Wt A B' c' F :=
  (h.relax
    (fun i => mul_le_mul_of_nonneg_right (neg_le_neg hb) (A.neg_nonneg i))
    (fun i => mul_le_mul_of_nonneg_right hb (A.pos_nonneg i))).of_le
    (fun i => mul_le_mul_of_nonneg_right (neg_le_neg hc) (A.prec_nonneg i))

lemma Close.symm (h : Close A F G) : Close A G F := by
  obtain ⟨c,hc,B,hB,k⟩ := h
  exact ⟨c,hc,B,hB,k.neg.congr (fun _ => neg_sub ..)⟩

lemma Close.trans (h : Close A F G) (k : Close A G H) : Close A F H := by
  obtain ⟨c,hc,B,hB,h⟩ := h
  obtain ⟨d,hd,E,hE,k⟩ := k
  exact ⟨_,lt_min hc hd,max B E,by positivity,
    ((weaken (le_max_left ..) (min_le_left ..) h).add
      (weaken (le_max_right ..) (min_le_right ..) k)).congr (fun _ => sub_add_sub_cancel ..)⟩


variable [CostLinear ℝ C]
  {b : PBase W I} {p : Precision b} {X Y : PCat b} {d k : PLevel b.u}

structure Card (p : Precision b) (X Y : PCat b) (d k : PLevel b.u) where
  rep : Proj.Rep (p.obj X d) (p.obj Y k)
  left : (p.obj Y k).e * rep.mat = rep.mat
  right : rep.mat * (p.obj X d).e = rep.mat

namespace Card

abbrev arrow (R : Card p X Y d k) := R.rep.arrow

private lemma idem : (p.obj X d).e * (p.obj X d).e = (p.obj X d).e :=
  Precision.cut_mat_left (𝟙 X) le_rfl d

def ofArrow (f : p.obj X d ⟶ p.obj Y k) : Card p X Y d k where
  rep := ((Proj.Rep.id _).comp f.rep).comp (Proj.Rep.id _)
  left := by
    rw [Proj.Rep.comp_mat, Proj.Rep.id_mat, ← MF.mul_assoc, idem]
  right := by simp only [Proj.Rep.comp_mat, Proj.Rep.id_mat, MF.mul_assoc, idem]

@[simp] lemma ofArrow_arrow (f : p.obj X d ⟶ p.obj Y k) : (ofArrow f).arrow = f := by
  change (𝟙 _ ≫ f.rep.arrow) ≫ 𝟙 _ = f
  rw [Proj.Hom.arrow_rep, Category.id_comp, Category.comp_id]

variable {c : PBase W J} {q : Precision c} {r : J → I}

def pull (R : Card p X Y d k) (hr : p.Change q r) :
    Card q ((PCat.reindex hr.can).obj X) ((PCat.reindex hr.can).obj Y)
      (d.reindex hr.can) (k.reindex hr.can) where
  rep := hr.re.mapRep R.rep
  left := congrArg (MF.pull r) R.left
  right := congrArg (MF.pull r) R.right

lemma pull_arrow (R : Card p X Y d k) (hr : p.Change q r) :
    (R.pull hr).arrow = hr.functor.map R.arrow := rfl

def read (R : Card p X Y d k) (i : I) (row : (Y.l i).cut (k i)) (col : X.l i) :=
  if h : (X.l i).d col ≤ d i then R.rep.mat i row ⟨col,h⟩ else 0

lemma pull_read (R : Card p X Y d k) (hr : p.Change q r) (j row col) :
    (R.pull hr).read j row col = R.read (r j) row col := rfl

lemma support (R : Card p X Y d k) (i row col) :
    R.read i row col ∈ Formal.support (b.S i) := by
  unfold read
  split
  · exact PMBase.GoodData.mem R.rep.good i row _
  · exact zero_mem _

lemma tame (R : Card p X Y d k)
    (row : ∀ i, (Y.l i).cut (k i)) (col : ∀ i, X.l i) :
    ∃ B, 0 < B ∧ Wt p.base B 0 (fun i => R.read i (row i) (col i)) := by
  obtain ⟨B,hB,h⟩ := PMBase.GoodData.wt R.rep.good
  refine ⟨B,hB,?_⟩
  simp only [Wt,neg_zero,zero_mul]
  apply PMWeight.cases (fun i => (X.l i).d (col i) ≤ d i)
  · exact (h.entryAt (fun i : {i // (X.l i).d (col i) ≤ d i} => i.1) (fun i => row i.1) (fun i => ⟨col i.1,i.2⟩)).congr
      (fun i => by rw [read, dite_eq_left i.2])
  · exact PMWeight.zero.congr (fun i => by rw [read, dite_eq_right i.2])


variable {d' k' : PLevel b.u}

private lemma pre (R : Card p X Y d k)
    (i : I) (row : (Y.l i).cut (k i)) (col : (X.l i).cut (d' i)) :
    (R.rep.mat * (p.cutRep d' d (𝟙 X) p.ok_id).mat) i row col = R.read i row col.val := by
  unfold read
  split
  · rename_i h
    exact congrArg (fun F => F i row ⟨col.val,h⟩) R.right
  · rename_i h
    rw [MF.mul_apply,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    apply mul_eq_zero_of_right
    change Formal.constRingHom W (X.e i j.val col.val) = 0
    rw [X.depth, map_zero]
    exact fun he => h (he.ge.trans j.property)

private lemma post (S : Card p X Y d' k') (hk : k ≤ k')
    (i : I) (row : (Y.l i).cut (k i)) (col : (X.l i).cut (d' i)) :
    ((p.cutRep k' k (𝟙 Y) p.ok_id).mat * S.rep.mat) i row col =
      S.read i ⟨row.val,row.property.trans (hk i)⟩ col.val := by
  rw [read,dite_eq_left col.property]
  exact congrArg (fun F => F i ⟨row.val,row.property.trans (hk i)⟩ col) S.left

lemma compare (R : Card p X Y d k) (S : Card p X Y d' k') (hd : d ≤ d') (hk : k ≤ k')
    (h : S.arrow ≫ p.π Y k' k = p.π X d' d ≫ R.arrow)
    (row : ∀ i, (Y.l i).cut (k i)) (col : ∀ i, X.l i) :
    Close p.base
      (fun i => S.read i ⟨(row i).val,(row i).property.trans (hk i)⟩ (col i))
      (fun i => R.read i (row i) (col i)) := by
  obtain ⟨c,hc,B,hB,hw⟩ := PMBase.Small.wt (((S.rep.comp (p.cutRep _ _ (𝟙 Y) p.ok_id)).arrow_eq_iff
    ((p.cutRep _ _ (𝟙 X) p.ok_id).comp R.rep)).mp h)
  rw [Proj.Rep.comp_mat, Proj.Rep.comp_mat] at hw
  refine ⟨c,hc,B,hB,PMWeight.cases (fun i => (X.l i).d (col i) ≤ d' i) ?_ ?_⟩
  · refine (hw.entryAt (fun i : {i // (X.l i).d (col i) ≤ d' i} => i.1)
      (fun i => row i.1) (fun i => ⟨col i.1,i.2⟩)).congr fun i =>
        congrArg₂ (· - ·) (S.post hk i (row i) ⟨_,i.2⟩) (R.pre i (row i) ⟨_,i.2⟩)
  · refine PMWeight.zero.congr fun i => ?_
    simp only [read, dite_eq_right i.2, dite_eq_right (mt (fun h => le_trans h (hd i)) i.2), sub_self]

end Card

/-! ## Projecting a candidate matrix -/

variable {F : PMatrix (End (Formal.of W)) Y.l X.l}

lemma project (hs : F.Supported b) (hd : F.Delay b 0) :
    ∃ f : X ⟶ Y, Del 0 f ∧ f.mat = Y.e.const * F * X.e.const := by
  have hx : X.e.const.Good b := PCat.Hom.good (𝟙 X)
  have hy : Y.e.const.Good b := PCat.Hom.good (𝟙 Y)
  have dx : X.e.const.Delay b 0 := Del.id X
  have dy : Y.e.const.Delay b 0 := Del.id Y
  have hf : F.Good b := ⟨X.format,Y.format,hs,_,hd⟩
  have hg := (hy.mul hf).mul hx
  have hm : PMatrix.Delay b 0 (Y.e.const * F * X.e.const) := by
    simpa only [add_zero] using (dy.mul hd Y.format).mul dx X.format
  refine ⟨⟨_,hg.supported,hg.bounded,?_,?_⟩,hm,rfl⟩
  · rw [(hy.mul hf).assoc hx hx, X.idem_const]
  · rw [← hy.assoc (hy.mul hf) hx, ← hy.assoc hy hf, Y.idem_const]

abbrev Entries (X Y : PCat b) (d k : PLevel b.u) :=
  Σ i, (Y.l i).cut (k i) × (X.l i).cut (d i)

omit [CostLinear ℝ C] in
private lemma depth (X : PCat b) (i r c) (h : (X.l i).d r ≠ (X.l i).d c) :
    X.e.const i r c = 0 := by
  rw [PMatrix.const_apply,X.depth i r c h,map_zero]

lemma Card.complete (R : Card p X Y d k)
    {f : X ⟶ Y} (hf : p.Ok f)
    (hs : F.Supported b) (hm : f.mat = Y.e.const * F * X.e.const)
    (hc : Close (p.base.pull (fun z : Entries X Y d k => z.1))
      (fun z => F z.1 z.2.1.val z.2.2.val)
      (fun z => R.read z.1 z.2.1 z.2.2.val)) :
    p.cut d k f hf = R.arrow := by
  obtain ⟨c,hc,B,hB,hw⟩ := hc
  let G : PMMF W (p.obj Y k).n (p.obj X d).n := F.cut d k
  have hr : p.base.ctrl.Rel G R.rep.mat := by
    refine p.base.mkSmall (p.obj Y k).size (p.obj X d).size (fun i r t =>
      (Formal.support (b.S i)).sub_mem (hs i r.val t.val) (PMBase.GoodData.mem R.rep.good i r t))
      ⟨c,hc,B,hB,hw.congr (fun z => ?_)⟩
    dsimp only
    rw [Card.read,dite_eq_left z.2.2.property]
    rfl
  have hv := (hr.mul_left (p.obj Y k).good).mul_right (p.obj X d).good
  rw [R.left,R.right] at hv
  refine ((p.cutRep d k f hf).arrow_eq_iff R.rep).mpr ?_
  have he : f.mat.cut d k = Y.e.const.cut k k * F.cut d k * X.e.const.cut d d := by
    rw [(Y.e.const.respects_of_depth (depth Y) le_rfl).cut_mul,
      PMatrix.cut_mul_right_of_depth _ _ (depth X) le_rfl,hm]
  change p.base.ctrl.Rel (f.mat.cut d k) R.rep.mat
  rw [he]
  exact hv

end Recon
end P6
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
