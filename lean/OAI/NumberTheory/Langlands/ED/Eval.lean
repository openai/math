module

public import OAI.NumberTheory.Langlands.ED.Shift
public import OAI.NumberTheory.Langlands.ED.Value
public import OAI.NumberTheory.Langlands.ED.Torsion

/-!
# Coherent evaluations from one walk
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG QC Line Walk

variable [Curve]

def column {d : Type} (x : d → GaussRat) : TE Unit ⟶ TE d :=
  TE.change (Matrix.of fun i _ => x i)

def vectorWalk (p : Seed) {d : Type} (x : d → GaussRat) : Walk (TE.origin d) :=
  p.map (column x) (TE.change_origin _)

namespace Eval

open Division LineData

variable {d e : Type}

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma column_app (x : d → GaussRat) {A} (z : TE Unit A) (i : d) (t : GaussRat) :
    (column x).app z i t = z () (x i * t) := by simp [column]

variable (p : Seed)

lemma vectorWalk_restrict (f : d → e) (x : e → GaussRat) :
    (vectorWalk p x).map (TE.restrict f) rfl = vectorWalk p (x ∘ f) := by
  unfold vectorWalk
  erw [Walk.map_map]
  exact map_congr _ (Space.hom_ext fun _ z => funext fun i => LinearMap.ext fun t => by simp)

open scoped Matrix

lemma vectorWalk_change [Fintype e] (T : Matrix d e GaussRat) (x : e → GaussRat) :
    (vectorWalk p x).map _ (TE.change_origin T) = vectorWalk p (T *ᵥ x) := by
  unfold vectorWalk
  erw [Walk.map_map]
  refine map_congr _ ?_
  unfold column
  rw [← TE.change_mul]
  rfl

variable [Fintype d] [Fintype e]

lemma vectorWalk_eval (x : d → GaussRat) (i : d) :
    (vectorWalk p x).map _ (TE.eval_origin (axisRow i)) = unaryWalk p (x i) := by
  classical
  unfold vectorWalk unaryWalk
  erw [Walk.map_map]
  refine map_congr _ (Space.hom_ext fun _ z => ?_)
  change (TE.eval _).app ((column x).app z) = z () _
  simp [axisRow, Pi.single_apply, apply_ite]

variable [OriginData] [LineData] [Division] [Realize]

/-- The walk-evaluation torsion data. -/
@[instance_reducible] def data (p : Seed) : TorsionData where
  thetaFn := evalFn (unaryWalk p) thetaFrame (QC.Sec.ofHom thetaSec)
  thetaX := evalFn (unaryWalk p) (thetaFrame.mul thetaFrame) (QC.Sec.ofHom thetaT)
  sectionSpace n := code (unaryWalk p) (n • theta.cls)
  arEval {d _ W V} := LinearMap.pi fun x => {
    toFun f := Frame.entry ((vectorWalk p x).go (frame W)) ((vectorWalk p x).go (frame V))
      (realize f)
    map_add' := fun _ _ => by rw [map_add, Frame.entry_add]
    map_smul' := fun _ _ => by rw [map_smul, Frame.entry_smul]; rfl }

variable {W V U Z : Width d}

lemma eval_id (W : Width d) : (data p).arEval (Division.id W) = 1 := by
  funext x
  change Frame.entry _ _ (realize _) = 1
  rw [realize_id, Frame.entry_id]

lemma eval_comp (f : Arrow W V) (g : Arrow V U) :
    (data p).arEval (Division.comp f g) = (data p).arEval f * (data p).arEval g := by
  funext x
  change Frame.entry _ _ (realize _) = _
  rw [realize_comp]; exact Frame.entry_comp ..

omit [Curve] [OriginData] [LineData] [Division] [Realize] in
private lemma go_conj {X : Space K0} {x : X (Base K0)} (q : Walk x)
    {L M L' M' : Line X} {e : L.Frame x} {d : M.Frame x} {e' : L'.Frame x} {d' : M'.Frame x}
    {i : L.sheaf ≅ L'.sheaf} {j : M.sheaf ≅ M'.sheaf}
    (h : e.To e' i.hom) (k : d.To d' j.hom) (f : L.sheaf ⟶ M.sheaf) :
    Frame.entry (q.go e') (q.go d') (i.inv ≫ f ≫ j.hom) =
      Frame.entry (q.go e) (q.go d) f := by
  rw [← (q.to_go i h).transport_eq, ← (q.to_go j k).transport_eq, Frame.entry_conj]

omit [Curve] [OriginData] [LineData] [Division] [Realize] in
private lemma go_tensor {X : Space K0} {x : X (Base K0)} (q : Walk x)
    {L M L' M' : Line X} (e : L.Frame x) (d : M.Frame x) (e' : L'.Frame x) (d' : M'.Frame x)
    (f : L.sheaf ⟶ M.sheaf) (g : L'.sheaf ⟶ M'.sheaf) :
    Frame.entry (q.go (e.mul e')) (q.go (d.mul d')) (tensorHom f g) =
      Frame.entry (q.go e) (q.go d) f * Frame.entry (q.go e') (q.go d') g := by
  rw [Frame.entry, q.go_mul, q.go_mul, Frame.vec_mul, tensorHom_app_tmul, Frame.coeff_mul]
  rfl

variable [Rigid]

lemma eval_tensor (f : Arrow W V) (g : Arrow U Z) :
    (data p).arEval (Division.tensor f g) = (data p).arEval f * (data p).arEval g := by
  funext x
  change Frame.entry _ _ (realize _) = _
  rw [realize_tensor, go_conj _ (Rigid.mul ..) (Rigid.mul ..), go_tensor]
  rfl

lemma eval_pull (T : Matrix d e GaussRat) (f : Arrow W V) (x) :
    (data p).arEval (Division.pull T f) x = (data p).arEval f (T *ᵥ x) := by
  change Frame.entry _ _ (realize _) = _
  erw [realize_pull, go_conj _ (Rigid.pull ..) (Rigid.pull ..), entry_pull, vectorWalk_change]
  rfl

lemma eval_box {U Z : Width e} (f : Arrow W V) (g : Arrow U Z) (x) :
    (data p).arEval (Division.box f g) x =
      (data p).arEval f (x ∘ Sum.inl) * (data p).arEval g (x ∘ Sum.inr) := by
  change Frame.entry _ _ (realize _) = _
  erw [realize_box, go_conj _ (Rigid.box ..) (Rigid.box ..), go_tensor, entry_pull, entry_pull,
    vectorWalk_restrict, vectorWalk_restrict]
  rfl

lemma eval_sec (f : Arrow 0 W) :
    (data p).arEval f = evalFn (vectorWalk p) (frame W) (realizeSec f) := by
  funext x
  let q := vectorWalk p x
  have h := (q.to_go (e := Frame.one _) (d := frame 0) (unitIso d) (Rigid.unit d)).vec
  rw [q.go_one, Frame.vec_one] at h
  change (q.go _).coeff ((realize f).app _ _) = _
  rw [← h]
  rfl

omit [Division] [Realize] [Rigid] in
private lemma cast_to (h : W = V) :
    (frame W).To (frame V) (eqToHom (congrArg (fun w => (L w).sheaf) h)) := by
  subst V; rfl

omit [Curve] [OriginData] [LineData] [Division] [Realize] [Rigid] in
private lemma pull_mul {X Y : Space K0} {x : X (Base K0)} {y : Y (Base K0)}
    (f : X ⟶ Y) (h : f.app x = y)
    {M N : Line Y} (e : M.Frame y) (d : N.Frame y) :
    framePull f h (e.mul d) = (framePull f h e).mul (framePull f h d) := by
  subst y; rfl

omit [Division] [Realize] in
lemma axis_to (i : d) :
    (framePull _ (TE.eval_origin (axisRow i)) (thetaFrame.mul thetaFrame)).To
      (frame _) (axisIso i).hom := by
  rw [pull_mul]
  have h := Rigid.eval (axisRow i)
  exact (h.mul h).comp ((Rigid.mul ..).comp (cast_to (axis_eq i).symm))

omit [Division] [Realize] in
private lemma eval_axis (w : QC.unit E ⟶ theta.sheaf.tensor theta.sheaf)
    (x : d → GaussRat) (i : d) :
    let q := vectorWalk p x
    (q.go (frame (axis i))).coeff ((axisSec i w).app _ 1) =
      (unaryWalk p (x i)).eval (thetaFrame.mul thetaFrame) (QC.Sec.ofHom w) := by
  intro q
  rw [← vectorWalk_eval p x i, ← Walk.eval_pull]
  unfold axisSec
  erw [comp_app]
  exact (q.to_go _ (axis_to i)).coeff _

omit [Division] [Realize] in
private lemma coeff_mul (q : Walk (TE.origin d)) (W V : Width d)
    (m : (L W).sheaf.obj q.pt) (n : (L V).sheaf.obj q.pt) :
    (q.go (frame _)).coeff ((mulIso W V).hom.app _ (QC.tmul m n)) =
      (q.go (frame W)).coeff m * (q.go (frame V)).coeff n := by
  rw [(q.to_go _ (Rigid.mul W V)).coeff, q.go_mul]
  exact Frame.coeff_mul ..

lemma eval_t (W : Width d) (i : d) (x) :
    (data p).arEval (t W i) x = (data p).thetaX (x i) := by
  change Frame.coeff _ ((realize _).app _ _) = _
  rw [realize_t, coeff_mul, Frame.coeff_vec, one_mul]
  exact eval_axis ..

lemma eval_s
    (h : QC.Sec.ofHom thetaS =
      (QC.Sec.ofHom thetaSec).tensor (QC.Sec.ofHom thetaSec))
    (W : Width d) (i : d) (x) :
    (data p).arEval (s W i) x = (data p).thetaFn (x i) ^ 2 := by
  change Frame.coeff _ ((realize _).app _ _) = _
  rw [realize_s, coeff_mul, Frame.coeff_vec, one_mul]
  exact (eval_axis ..).trans (by erw [h, Walk.eval_tensor, pow_two]; rfl)

end Eval

end OAI.NumberTheory.Langlands.ED
