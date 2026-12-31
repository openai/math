module

public import OAI.NumberTheory.Langlands.AG.VDivReal
public import OAI.NumberTheory.Langlands.AG.ValEnv

/-! Vertical evaluations on valued points -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory
open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

variable {t : Parameter G} {u : Parameter H} {f : X ⟶ Y}

variable (A : ValEnv k) {x : X A.R}

lemma Parameter.nonzero_of_unit {y} (h : X.map A.ι x = y) :
    IsUnit (t.val y) ↔ t.val x ≠ 0 := by
  rw [← h,← t.map, isUnit_iff_ne_zero, Ne, A.ι_eq_zero]

lemma Parameter.unit {y} (h : X.map A.ι x = y) (hx : t.val x ≠ 0) :
    IsUnit (t.val y) := (nonzero_of_unit A h).mpr hx

lemma Parameter.Away.ne (h : t.Away u f) (hx : t.val x ≠ 0) :
    u.val (f.app x) ≠ 0 :=
  (Parameter.nonzero_of_unit A (f.naturality _ _).symm).mp (h _ (t.unit A rfl hx))

namespace VLine

def height (x : X A.R) (hx : t.val x ≠ 0) (L : VLine t) : ℝ :=
  let e : L.line.val.Frame x := Classical.choice (QC.Line.Frame.nonempty _ _)
  A.val ((e.map A.ι rfl).coeff (L.frame _ (t.unit A rfl hx)).vec)

private lemma coeff_ne {L : QC.Line X} {y : X A.K} (e d : L.Frame y) :
    e.coeff d.vec ≠ 0 :=
  (e.ratio d).ne_zero

lemma height_eq (hx : t.val x ≠ 0) (L : VLine t) (e : L.line.val.Frame x)
    {y} (h : X.map A.ι x = y) :
    height A x hx L = A.val ((e.map A.ι h).coeff (L.frame _ (t.unit A h hx)).vec) := by
  subst y
  unfold height
  generalize L.frame _ _ = d
  suffices ∀ b : L.line.val.Frame x,
    A.val ((b.map A.ι rfl).coeff d.vec) = A.val ((e.map A.ι rfl).coeff d.vec) from this _
  intro b
  have p := congrArg (b.map A.ι rfl).coeff ((e.map A.ι rfl).coeff_smul_vec d.vec)
  rw [QC.Line.Frame.coeff_smul, QC.Line.Frame.vec_map, QC.Line.Frame.coeff_map] at p
  have hn : A.ι (b.coeff e.vec) ≠ 0 := by rw [Ne,A.ι_eq_zero]; exact (b.ratio e).ne_zero
  rw [← p,A.val_mul (coeff_ne A _ _) hn,
    A.val_isUnit (show IsUnit (b.coeff e.vec) from (b.ratio e).isUnit),add_zero]

lemma height_mul (hx : t.val x ≠ 0) (L M : VLine t) :
    height A x hx (L.mul M) = height A x hx L + height A x hx M := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.line.val x
  obtain ⟨d⟩ := QC.Line.Frame.nonempty M.line.val x
  rw [height_eq A hx (L.mul M) (e.mul d) rfl,height_eq A hx L e rfl,height_eq A hx M d rfl]
  erw [QC.Line.Frame.mul_map]
  exact A.val_mul (coeff_ne A (e.map A.ι rfl) (L.frame _ (t.unit A rfl hx)))
    (coeff_ne A (d.map A.ι rfl) (M.frame _ (t.unit A rfl hx)))


/-- Compare heights by transport -/
lemma height_transport (hx : t.val x ≠ 0) {y : Y A.R} (hy : u.val y ≠ 0)
    (L : VLine t) (M : VLine u)
    {x'} (p : X.map A.ι x = x') {y'} (q : Y.map A.ι y = y')
    (f : L.line.sheaf.val.obj x →ₗ[A.R] M.line.sheaf.val.obj y)
    (hf : Function.Surjective f)
    (g : L.line.sheaf.val.obj x' →ₗ[A.K] M.line.sheaf.val.obj y')
    (he : ∀ v, g (L.line.sheaf.val.map A.ι p v) = M.line.sheaf.val.map A.ι q (f v))
    (hd : g (L.frame _ (t.unit A p hx)).vec = (M.frame _ (u.unit A q hy)).vec) :
    height A x hx L = height A y hy M := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.line.val x
  have h : M.line.val.IsFrame (f e.vec) := by
    rw [QC.Line.isFrame_iff_smul]
    intro v
    obtain ⟨w,rfl⟩ := hf v
    exact ⟨e.coeff w, by rw [← map_smul,e.coeff_smul_vec]⟩
  obtain ⟨b,hb⟩ := h
  rw [height_eq A hx L e p,height_eq A hy M b q,← hd]
  generalize (L.frame _ _).vec = v
  rw [← (e.map A.ι p).coeff_smul_vec v,map_smul,QC.Line.Frame.coeff_smul,
    QC.Line.Frame.coeff_smul,QC.Line.Frame.coeff_vec,QC.Line.Frame.vec_map]
  erw [he,← hb, ← b.vec_map A.ι q,QC.Line.Frame.coeff_vec]

lemma Rel.height {L M : VLine t} (h : Rel L M) (hx : t.val x ≠ 0) :
    height A x hx L = height A x hx M := by
  obtain ⟨e,he⟩ := h
  exact height_transport A hx hx L M rfl rfl (e.hom.hom.appL x)
    (fun v => ⟨_,QC.hom_inv_app ((EQC.forget G).mapIso e) x v⟩)
    (e.hom.hom.appL _) (e.hom.hom.naturality _ _) (he _ _)

lemma height_pull (hx : t.val x ≠ 0) (a : GD.Map G H f) (h : t.Away u f) (L : VLine u) :
    height A x hx (L.pull a h) = height A (f.app x) (h.ne A hx) L :=
  height_transport A hx _ _ _ rfl (f.naturality _ _).symm .id Function.surjective_id .id
    (fun _ => rfl) rfl


lemma Extends.coeff_ne {L : VLine t} {s : L.Sec} (hs : L.Extends s)
    (hx : t.val x ≠ 0) (e : L.line.val.Frame x) :
    A.ι (e.coeff (s.eval x)) ≠ 0 := by
  erw [← e.coeff_map A.ι rfl,s.naturality,hs _ (t.unit A rfl hx)]
  exact VLine.coeff_ne A _ _

lemma Extends.height {L : VLine t} {s : L.Sec} (hs : L.Extends s)
    (hx : t.val x ≠ 0) (e : L.line.val.Frame x) :
    height A x hx L = A.val (A.ι (e.coeff (s.eval x))) := by
  erw [← e.coeff_map A.ι rfl,s.naturality,hs _ (t.unit A rfl hx)]
  exact height_eq A hx L e rfl

end VLine

namespace VDiv

lemma height_one (hx : t.val x ≠ 0) : VLine.height A x hx (.one t) = 0 := by
  let L := VLine.one t
  have h : VLine.height A x hx (L.mul L) = VLine.height A x hx L :=
    VLine.Rel.height A ((VLine.div_eq_iff (L.mul L) L).mp (by simp [L])) hx
  rw [VLine.height_mul] at h
  simpa using h

def eval (x : X A.R) (hx : t.val x ≠ 0) : VDiv t →+ ℝ where
  toFun := Quotient.lift (VLine.height A x hx) (fun _ _ h => VLine.Rel.height A h hx)
  map_zero' := height_one A hx
  map_add' d e := by induction d; induction e; exact VLine.height_mul A hx _ _


variable (hx : t.val x ≠ 0)

lemma eval_pull (a : GD.Map G H f) (h : t.Away u f) (d) :
    eval A x hx (pull a h d) = eval A (f.app x) (h.ne A hx) d := by
  induction d; exact VLine.height_pull A hx a h _

lemma eval_scalar : eval A x hx (scalar t) = A.val (A.ι (t.val x)) :=
  VLine.extends_scalar.height A hx (.one x)

lemma Effective.eval_nonneg {d : VDiv t} (hd : Effective d) : 0 ≤ eval A x hx d := by
  obtain ⟨L,rfl,s,hs⟩ := hd
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.line.val x
  exact (A.val_nonneg (hs.coeff_ne A hx e)).trans_eq (hs.height A hx e).symm

lemma eval_edge {y a} (h : G.Edge a x y) (hy : t.val y ≠ 0) (d : VDiv t) :
    eval A x hx d = eval A y hy d := by
  induction d with | div L =>
    let M := L.line.sheaf
    exact VLine.height_transport A hx hy L L rfl rfl (M.act h) (M.act_bij h).2
      (M.act (h.map A.ι)) (fun v => (M.map_act A.ι h (h.map A.ι) rfl rfl rfl v).symm)
      (L.act (h.map A.ι) _ _)

end VDiv

namespace VDivR

def eval (x : X A.R) (hx : t.val x ≠ 0) : VDivR t →ₗ[ℝ] ℝ :=
  RealCoeff.lift (VDiv.eval A x hx)

variable (hx : t.val x ≠ 0)

@[simp] lemma eval_of (d) : eval A x hx (RealCoeff.of d) = VDiv.eval A x hx d :=
  RealCoeff.lift_of _ _

lemma eval_scalar : eval A x hx (scalar t) = A.val (A.ι (t.val x)) := by
  rw [scalar,eval_of,VDiv.eval_scalar]

lemma eval_pull (a : GD.Map G H f) (h : t.Away u f) (d) :
    eval A x hx (pull a h d) = eval A (f.app x) (h.ne A hx) d :=
  DFunLike.congr_fun
    (show (eval A x hx).comp (pull a h) = eval A (f.app x) (h.ne A hx) from
      RealCoeff.ext (by simp [VDiv.eval_pull])) d

lemma eval_edge {y a} (h : G.Edge a x y) (hy : t.val y ≠ 0) :
    eval A x hx = eval A y hy :=
  RealCoeff.ext (fun d => by rw [eval_of,eval_of]; exact VDiv.eval_edge A hx h hy d)

lemma Effective.eval_nonneg {d : VDivR t} (hd : Effective d) : 0 ≤ eval A x hx d := by
  induction hd with
  | add _ _ i j => rw [map_add]; exact add_nonneg i j
  | smul _ h i => rw [map_smul]; exact mul_nonneg h i
  | eff h =>
    obtain ⟨n,hn,a,ha,e⟩ := h
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < n by exact_mod_cast hn)
    rw [← nsmul_eq_mul, ← map_nsmul,e,eval_of]
    exact ha.eval_nonneg A hx

end VDivR
end OAI.NumberTheory.Langlands.AG
