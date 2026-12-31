module

public import OAI.NumberTheory.Langlands.ED.Model.Addition
public import OAI.NumberTheory.Langlands.ED.Model.Theta
public import OAI.NumberTheory.Langlands.ED.Square
import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts
import OAI.NumberTheory.Langlands.AG.QC.Spec

/-! # Parallelogram on the elliptic curve -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Model

open _root_.CategoryTheory AG Space QC Line

attribute [local instance] curve

namespace Pair

abbrev X := C ×ₛ C
abbrev a : X ⟶ C := prod.fst
abbrev b : X ⟶ C := prod.snd

def box (M : Line C) (u v : X ⟶ C) : Line X :=
  (M.pull u).mul (M.pull v)

def det : (box L a b).sheaf.Sec :=
  (xs.pull a).tensor (ts.pull b) - (ts.pull a).tensor (xs.pull b)

variable [GroupReady]

abbrev plus : X ⟶ C := eAdd
abbrev sub : X ⟶ C := eSub

variable (r : Root)

def pair : (box r.M sub plus).sheaf.Sec :=
  (r.s.pull sub).tensor (r.s.pull plus)

lemma defines {A} (p q : C A) (e : r.M.Frame (p-q)) :
    Defines (e.coeff (r.s.eval (p-q))) p q := by
  intro B φ
  rw [← e.coeff_eval_map r.s φ rfl, ZeroTest.coeff, r.zero]
  change E.map φ (p-q) = 0 ↔ _
  rw [e_map_sub, sub_eq_zero]
  exact Iff.rfl

variable {A : CommAlgCat.{0} K0} (p : X A)

lemma defines' (q p' : C A) (e : r.M.Frame (q+p')) :
    Defines (e.coeff (r.s.eval (q+p'))) q (-p') := by
  revert e
  rw [← sub_neg_eq_add]
  exact defines r q _

lemma pair_zero (e : r.M.Frame (sub.app p)) (d : r.M.Frame (plus.app p)) :
    (pair r).eval p = 0 ↔
      e.coeff (r.s.eval (p.1-p.2)) * d.coeff (r.s.eval (p.1+p.2)) = 0 := by
  erw [← ZeroTest.coeff (pair r) ((e.pull sub).mul (d.pull plus)),
    pair, Sec.eval_tensor, Frame.coeff_mul]
  rfl

omit [GroupReady] in
lemma det_zero (e : L.Frame (a.app p)) (d : L.Frame (b.app p)) :
    det.eval p = 0 ↔ e.coeff (xs.eval p.1)*d.coeff (ts.eval p.2) -
      d.coeff (xs.eval p.2)*e.coeff (ts.eval p.1) = 0 := by
  erw [← ZeroTest.coeff det ((e.pull a).mul (d.pull b)),
    det, Sec.eval_sub, Frame.coeff_sub, Sec.eval_tensor, Frame.coeff_mul,
    Sec.eval_tensor, Frame.coeff_mul, mul_comm (d.coeff (xs.eval p.2))]
  rfl

lemma zeros : (pair r).zeros = det.zeros := by
  apply ZeroTest.iff
  intro A _ x
  obtain ⟨e⟩ := Frame.nonempty r.M (sub.app x)
  obtain ⟨d⟩ := Frame.nonempty r.M (plus.app x)
  obtain ⟨u⟩ := Frame.nonempty L (a.app x)
  obtain ⟨v⟩ := Frame.nonempty L (b.app x)
  rw [pair_zero _ _ e d, det_zero _ u v]
  exact Defines.diag (defines r x.1 x.2 e) (defines' r x.1 x.2 d)
    ⟨u, rfl, rfl, rfl⟩ ⟨v, rfl, rfl, rfl⟩ (Rep.invol ⟨v, rfl, rfl, rfl⟩)

lemma nonzero (x y : C BaseAlg) (h : x ∉ ({y, -y} : Set _)) :
    ratPt (X := X) (x, y) ∈ (pair r).nonvanishing := by
  obtain ⟨e⟩ := Frame.nonempty r.M (sub.app (x, y))
  obtain ⟨d⟩ := Frame.nonempty r.M (plus.app (x, y))
  erw [ratPt, ZeroTest.closed (box ..), ne_eq, pair_zero _ _ e d, mul_eq_zero,
    ZeroTest.coeff, ZeroTest.coeff, r.zero, r.zero]
  exact fun h' => h (h'.imp (fun z => sub_eq_zero.mp z)
    (fun z => eq_neg_iff_add_eq_zero.mpr z))

/-- Dense nonvanishing: fixing the second coordinate, all but ≤2
first coordinates work. -/
lemma pair_dense [Basic] : Dense (pair r).nonvanishing := by
  let T := closure (pair r).nonvanishing
  have h := proper_pair.finiteType.locallyFiniteType.denseRange_ratPt
  intro p
  suffices Set.range ratPt ⊆ T from closure_minimal this isClosed_closure (h p)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  let u : C ⟶ Spec BaseAlg := toPt C ≫ (ptIso K0).hom
  let f : C ⟶ X := prod.lift (𝟙 _) (u ≫ ofPoint y)
  have eq (z) : ptMap f (ratPt z) = ratPt (z, y) := by
    refine congrArg ratPt (Prod.ext rfl ?_)
    change C.map (fromBase BaseAlg) y = _
    rw [show fromBase BaseAlg = 𝟙 _ from by ext, C.map_id]
  rw [← eq]
  have hD := dense ((Set.finite_singleton (-y)).insert y).infinite_compl
  change ratPt x ∈ ptMap f ⁻¹' T
  apply closure_minimal _ (isClosed_closure.preimage (continuous_ptMap f)) (hD (ratPt x))
  rintro _ ⟨z, hz, rfl⟩
  change ptMap f (ratPt z) ∈ T
  rw [eq]
  exact subset_closure (nonzero r z y hz)

lemma square [Basic] [SectionCartierAPI K0] :
    (box r.M sub plus).cls = (box L a b).cls := by
  obtain ⟨e, _⟩ := (box r.M sub plus).iso_of_zeros (pair r) (box L a b) det
    (reduced.prod reduced) (pair_dense r) (zeros r)
  exact cls_eq e

end Pair

lemma point_cls (M : Line (Spec BaseAlg)) : M.cls = 0 := by
  obtain ⟨e⟩ := Frame.nonempty M (𝟙 BaseAlg)
  exact cls_eq (M := Line.one _) ((specEv _).preimageIso e.coeffL.toModuleIso)

lemma zero_cls (M : Line C) {X : Space K0} (f : X ⟶ C)
    (h : ∀ {A} (x : X A), f.app x = origin _) :
    Pic.pull f M.cls = 0 := by
  let a := toPt X ≫ (ptIso K0).hom
  let b := ofPoint (origin BaseAlg)
  have ef : f = a ≫ b := Space.hom_ext fun _ x => (h x).trans (map_origin _).symm
  rw [ef, Pic.pull_comp, Pic.pull_cls, point_cls, map_zero]

namespace Root

variable [GroupReady] (r : Root)

@[expose, instance_reducible] public def orig : OriginData where
  theta := r.M
  thetaFrame := (Frame.nonempty _ _).some
  thetaSec := r.s.hom
  thetaS := (r.s.tensor r.s).hom
  thetaT := (xs.map r.iso.inv).hom

lemma zero_i {A} (x : C A) : (eMul gi).app x = 0 ↔ x = 0 := by
  have ii : gi*gi = -1 := by ext <;> simp [gi]
  change gi • x = 0 ↔ _
  constructor
  · intro h
    rw [← neg_eq_zero, ← neg_one_smul GaussianInt, ← ii, mul_smul, h, smul_zero]
  · rintro rfl
    exact smul_zero _

omit [GroupReady] in
public lemma cls : L.cls = r.M.cls + r.M.cls :=
  (cls_eq r.iso).symm

public lemma squareLaw [Basic] [SectionCartierAPI K0] : @CurveSquare _ r.orig :=
  letI := r.orig
  {
    zero := zero_cls _
    rotate := by
      obtain ⟨e, _⟩ := r.M.iso_of_zeros r.s (r.M.pull (eMul gi)) (r.s.pull (eMul gi))
        reduced r.dense (ZeroTest.iff fun A _ p => by
          change _ ↔ r.s.eval ((eMul gi).app p) = 0
          rw [r.zero, r.zero]
          exact (zero_i p).symm)
      exact (cls_eq e).symm
    square := by
      rw [add_comm]
      refine (Pair.square r).trans ?_
      change Pic.pull Pair.a L.cls + Pic.pull Pair.b L.cls = _
      rw [r.cls, map_add, map_add, ← add_assoc]
      rfl
  }

end Root

end OAI.NumberTheory.Langlands.ED.Model
