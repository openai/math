module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Walks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.FunnelTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.FMat.FMatAdditive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Molt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Tail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.Motion

open Log P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

section

variable {I : Type*} {R : I → Type*} [∀ i, Ring (R i)] {C : Control R}
variable {X Y : FMat C}

open FMat

/-- Put the diagonal mask and state action on unknowns. On errors,
state-error block gets same action; carrier error transforms by acting
by the mask as if it were an unknown, then taking full residual. -/
private theorem block_track (B : Bimod (FMat C))
    (p : X ⟶ X) (H : X ⟶ Y) (T : Y ⟶ Y)
    (a c : B.Hom X X) (b : B.Hom Y Y)
    (hac : B.pre p a = c) (hc : B.post c p = c)
    (hH : B.Equivar H c b) (hT : B.Equivar T b b) :
    ∃ u v, B.Equivar (desc (lift (𝟙 _ - p) H) (lift 0 T)) u v ∧
      B.Equivar (fst X Y) u a := by
  let d := lift (𝟙 _ - p) H
  refine ⟨descEdge B (B.post a (inl X Y)) (B.post b (inr X Y)),
    descEdge B (B.post a d) (B.post b (inr X Y)), ?_, ?_⟩
  · have van : B.post c (𝟙 _ - p) = 0 := by simp [hc]
    apply plus_edge_ext'
    · rw [← B.pre_post, inl_descEdge, B.post_post, ← B.comp_pre, inl_desc]
      have hh : B.post c d = B.pre H (B.post b (inr X Y)) := by
        dsimp only [d]
        rw [lift, B.post_add, ← B.post_post, van, hH.post, B.zero_post, zero_add]
      conv_rhs => rw [lift, B.add_pre, B.comp_pre, B.comp_pre, inl_descEdge, inr_descEdge,
        B.sub_pre, B.id_pre, ← B.pre_post, hac, hh, sub_add_cancel]
    · rw [← B.pre_post, inr_descEdge, B.post_post, ← B.comp_pre, inr_desc, lift,
        Limits.zero_comp, zero_add, B.comp_pre, inr_descEdge, hT.post]
  · apply plus_edge_ext'
    · rw [← B.pre_post, inl_descEdge, B.post_post, ← B.comp_pre]
      simp
    · rw [← B.pre_post, inr_descEdge, B.post_post, ← B.comp_pre]
      simp

end

section
variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C} {I J D : Type} {M : PMBase W I} {A : Base W J}

namespace Insert
variable {d : J → ℕ}
abbrev shape (d : J → ℕ) (j : J) : Log.Shape := .of (JetIx (d j))

variable (hs : A.Static (shape d)) (G : EdgeKit W D)

abbrev screenOne := A.copies hs (A.wire D)

/-- Insertion of constant term. -/
def constIn : A.wire D ⟶ (screenOne (D := D) hs) :=
  ⟨fun x => baseInc (d x.1), (A.arch D).ctrl.good_bit (screenOne (D := D) hs).size
    (A.wire D).size (by intro i x y; rw [baseInc, Matrix.of_apply]; split <;> simp)⟩

theorem constIn_wire :
    (G.raw A).Equivar (constIn hs) (G.wire A) (G.copies hs (G.wire A)) := by
  unfold EdgeKit.wire EdgeKit.copies
  erw [G.tensorMask]
  exact G.scalar _ _ _ _ fun i x y => ⟨if x.2.1.val = 0 ∧ x.2.2 = false then 1 else 0,
    fun d => by simp [constIn, baseInc]⟩

abbrev hmatrix (p : A.wire D ⟶ A.wire D) : (screenOne (D := D) hs) ⟶ (screenOne (D := D) hs) :=
  (A.scalarRight.kron D).fmap p (𝟙 (A.scalar.staticObj D hs))

private theorem times_in {R : Type*} [Ring R] {m : Type} [Fintype m] [DecidableEq m]
    (q : m → Prop) [DecidablePred q] (p : Matrix Unit Unit R) :
    let h : Matrix (Unit × m) Unit R := .of fun i _ => if q i.2 then 1 else 0
    let rep : Matrix (Unit × m) (Unit × m) R :=
      .of fun i j => p i.1 j.1 * (1 : Matrix m m R) i.2 j.2
    h * p = rep * h := by
  dsimp
  ext ⟨_, i⟩ j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single_of_mem i (by simp)]
  · rw [_root_.ite_eq_left rfl]
  · intro j _ h; simp [Ne.symm h]

theorem constIn_natural (p : A.wire D ⟶ A.wire D) :
    p ≫ constIn hs = constIn hs ≫ hmatrix hs p := by
  ext i ⟨u, x⟩ y
  exact Matrix.ext_iff.mpr (times_in (m := JetIx (d i.1))
    (fun j => j.1.val = 0 ∧ j.2 = false) (p.mat i)) (u, x) y

theorem repeatEdge_pre (p : A.wire D ⟶ A.wire D)
    (c : (G.raw A).Hom (A.wire D) (A.wire D)) :
    G.copies hs ((G.raw A).pre p c) =
      (G.raw A).pre (hmatrix hs p) (G.copies hs c) := by
  have h := (G.tensorRaw A.scalarRight).pre p c (𝟙 _) (G.mask A.scalar hs)
  rw [Bimod.id_pre] at h
  exact h

theorem constIn_square (p : A.wire D ⟶ A.wire D) {c : (G.raw A).Hom _ _}
    (hc : (G.raw A).pre p (G.wire A) = c) :
    (G.raw A).Equivar (constIn hs) c (G.copies hs c) := by
  rw [← hc, repeatEdge_pre]
  exact (constIn_wire hs G).precomp (constIn_natural hs p)

end Insert
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Insert

variable (G : EdgeKit W D)

private abbrev Intertwines {X Y : (testBase W).FCat D} (F : MF (fun _ => End W) Y.n X.n)
    (a : (G.raw (testBase W)).Hom X X) (b : (G.raw (testBase W)).Hom Y Y) : Prop :=
  ∃ h : ((testBase W).arch D).ctrl.Good F, (G.raw (testBase W)).Equivar (⟨F, h⟩ : X ⟶ Y) a b

private theorem substitute {X Y : (testBase W).FCat D} {F : MF (fun _ => End W) Y.n X.n}
    {a : (G.raw (testBase W)).Hom X X} {b : (G.raw (testBase W)).Hom Y Y}
    {g : X ⟶ Y} (hg : (G.raw (testBase W)).Equivar g a b)
    (hw : MWeight ((testBase W).arch D).u (fun p => - (p.1 : ℝ)) (F - g.mat)) :
    Intertwines G F a b := by
  have hg' : ((testBase W).arch D).ctrl.Good (F - g.mat) :=
    ⟨Y.size, X.size, fun _ _ _ => trivial, ScaledWeight.of_le hw
      (fun _ => neg_nonpos.mpr (Nat.cast_nonneg _))⟩
  let f : X ⟶ Y := ⟨F, by simpa using hg'.add g.good⟩
  have h : ((testBase W).arch D).ctrl.Rel f.mat g.mat := ⟨hg', hw, fun e => by cases e⟩
  refine ⟨f.good, ((G.precise _).post h a).trans ?_⟩
  rw [(G.precise _).pre h b]
  exact hg

variable [CostLinear ℝ C] {x z r : ℂ} {d : ℕ → ℕ} {f : ℕ × D → I}

private abbrev baseWire (F : Funnel M f (quadratic x) (testBase W)) {m} (hm : M.Size m) :=
  F.reindex.fmat.obj ⟨m, hm⟩
private abbrev Edge (X : (testBase W).FCat D) := (G.raw (testBase W)).Hom X X

private theorem recover (F : Funnel M f (quadratic x) (testBase W)) {m n} {Mtx : PMMF W m n}
    (h : M.Good Mtx)
    {a : Edge G (baseWire F h.col)} {b : Edge G (baseWire F h.row)}
    (he : (G.raw (testBase W)).Equivar (F.send h) (F.repeatEdge G a) (F.repeatEdge G b))
    (tail : FanTail W x z r d) (hs : (testBase W).Static (shape d)) :
    Intertwines G (fun p => jetMatrix (Mtx (f p)) z r (d p.1)) (G.copies hs a) (G.copies hs b) := by
  obtain ⟨g, hg, hmix⟩ := G.mix F.size hs tail.mix (Moderate.const _ _) tail.bound he
  refine substitute G hg ?_
  obtain ⟨v, hv, hw⟩ := h.wt
  let K := Σ p, ((testBase W).copies hs (baseWire F h.row)).n p ×
    ((testBase W).copies hs (baseWire F h.col)).n p
  have h' := (hw.entryAt (fun k : K => f k.1) (fun k => k.2.1.1) (fun k => k.2.2.1)).mono
    (F.poly.comp Sigma.fst)
  have ht := tail.tail (fun k : K => k.1.1)
    ((Poly.const _ (-v)).mul (F.neg.comp Sigma.fst))
    ((Poly.const _ v).mul (F.pos.comp Sigma.fst))
    (fun k => by rw [F.positive rfl k.1]; simp)
    h' (fun k => k.2.1.2) (fun k => k.2.2.2)
  simp only [zero_sub] at ht
  refine ScaledWeight.congr ht ?_
  rintro ⟨p, ⟨i, u⟩, j, w⟩
  exact congrArg (_ - ·) (hmix p i j u w).symm

private abbrev diskOrder (k n : ℕ) := k * n + 1

private theorem diskOrder_moderate (k : ℕ) :
    Moderate (fun n : ℕ => ell n) (fun n => diskOrder k n) := by
  simp only [diskOrder, Nat.cast_add, Nat.cast_mul]
  have hn : Moderate (fun n : ℕ => ell n) (fun n => (n : ℝ)) := Poly.refl _
  exact ((Moderate.const _ _).mul hn).add (.const _ _)

end
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Insert

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable [CostLinear ℝ C] {W : C} {I D : Type} {M : PMBase W I}
variable {f : ℕ × D → I}

/-- For disk tests within the translated chart, recover jet intertwining from the
chart jet intertwining, thus transport of the residual system. -/
public theorem Tracks.of_funnel (G : EdgeKit W D) {x : ℂ}
    (F : Funnel M f (quadratic x) (testBase W))
    {m : I → Log.Shape} {T : PMMF W m m} {h : PMMF W m 1}
    (hT : M.Good T) (hh : M.Good h)
    (p : (testBase W).wire D ⟶ (testBase W).wire D)
    (c : (G.raw (testBase W)).Hom ((testBase W).wire D) ((testBase W).wire D))
    (b : (G.raw (testBase W)).Hom (F.reindex.fmat.obj ⟨_, hT.row⟩) (F.reindex.fmat.obj ⟨_, hT.row⟩))
    (hpre : (G.raw (testBase W)).pre p (G.wire (testBase W)) = c)
    (hpost : (G.raw (testBase W)).post c p = c)
    (hTe : (G.raw (testBase W)).Equivar (F.send hT) (F.repeatEdge G b) (F.repeatEdge G b))
    (hhe : (G.raw (testBase W)).Equivar (F.send hh) (F.repeatEdge G c) (F.repeatEdge G b))
    {z r : ℂ} (disk : WithinPlot x z r) (k : ℕ) :
    Tracks G (testBase W) (m := fun i => m (f i) * .of (JetIx (k * i.1 + 1)))
      (fun i => residual (p.mat i () ()) (T (f i)) (h (f i)) z r (k * i.1 + 1)) := by
  have hm := diskOrder_moderate k
  obtain ⟨tail⟩ := disk.tail W _ hm
  have hs : (testBase W).Static (shape (diskOrder k)) := by
    apply mSize_iff.mpr
    change Moderate _ (fun n => (Fintype.card (Fin (diskOrder k n) × Bool) : ℝ))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact hm.mul (.const _ _)
  obtain ⟨tgood, teq⟩ := recover G F hT hTe tail hs
  obtain ⟨hgood, heq⟩ := recover G F hh hhe tail hs
  let Y := (testBase W).copies hs (baseWire F hT.row)
  let T' : Y ⟶ Y := ⟨_, tgood⟩
  let h' : screenOne hs ⟶ Y := ⟨_, hgood⟩
  let b := G.copies hs b
  let g := -(constIn hs ≫ h')
  have hg : (G.raw (testBase W)).Equivar g c b := ((constIn_square hs G p hpre).comp heq).neg
  have ht : (G.raw (testBase W)).Equivar (𝟙 _ - T') b b := by
    rw [sub_eq_add_neg]
    exact (Bimod.Square.id ..).add teq.neg
  let res := FMat.desc (FMat.lift (𝟙 _ - p) g) (FMat.lift 0 (𝟙 _ - T'))
  have H : Tracks G (testBase W) (m := Y.n) res.mat :=
    ⟨res.good, block_track _ p _ _ _ c b hpre hpost hg ht⟩
  apply Eq.mp _ H
  congr 1
  ext i (x | x) (y | y) <;> dsimp only [res]
  · erw [FMat.desc_mat_inl, FMat.lift_mat_inl]
    rfl
  · erw [FMat.desc_mat_inr, FMat.lift_mat_inl]
    rfl
  · erw [FMat.desc_mat_inl, FMat.lift_mat_inr]
    rfl
  · erw [FMat.desc_mat_inr, FMat.lift_mat_inr]
    rfl

end BSD.P6.Motion

end OAI.NumberTheory.BirchSwinnertonDyer
