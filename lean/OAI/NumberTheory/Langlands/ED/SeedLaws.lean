module

public import OAI.NumberTheory.Langlands.ED.Eval
public import OAI.NumberTheory.Langlands.AG.QC.Restrict
import OAI.NumberTheory.Langlands.ED.Width.WidthBasic

/-!
# Laws of the seed evaluation
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG QC Walk _root_.OAI.NumberTheory.Langlands.ED.Torsion Division

lemma eval_res {k : Type} [Field k] {X Y Z : Space k} {x : X (Base k)} {y : Y (Base k)}
    {z : Z (Base k)} {a : Y ⟶ Z} {b : X ⟶ Z} (f : X ⟶ Y) (w : f ≫ a = b)
    (hf : f.app x = y) (ha : a.app y = z) (hb : b.app x = z)
    (p : Walk x) {M : Line Z} (e : M.Frame z)
    (s : ((QC.pull a).obj M.sheaf).Sec) :
    p.eval (framePull b hb e) (s.res f w) =
    (p.map f hf).eval (framePull a ha e) s := by
  subst y z b
  rfl

variable [Curve] [OriginData]

public structure SeedConditions (p : Seed) : Prop where
  periods (x) : p.pt () x = 0 ↔ Period x
  separates {d : Type} [Fintype d] {M N : Line (TE d)} (f g : M.sheaf ⟶ N.sheaf)
    (h : ∀ x m, f.app (vectorWalk p x).pt m = g.app (vectorWalk p x).pt m) : f = g

public structure EvalConditions : Prop where
  sq : QC.Sec.ofHom thetaS = (QC.Sec.ofHom thetaSec).tensor (QC.Sec.ofHom thetaSec)
  zero (x : E (Base K0)) : thetaSec.app x 1 = 0 ↔ x = 0
  ne_zero : thetaT.app (0 : E (Base K0)) 1 ≠ 0

  finite (n : ℤ) : Module.Finite K0 (theta.pow n).sheaf.Sec
  dim (n : ℤ) (hn : n ≠ 0) : Module.finrank K0 (theta.pow n).sheaf.Sec ≤ n.toNat
  constants : Constants E
  kun : H0Kun E (TE Unit)
  descend (M : Line E) (s : ((QC.pull (singleEval 1)).obj M.sheaf).Sec) :
    ∃ m : ℕ, 0 < m ∧ ∃ (t : ((QC.pull (eMul m)).obj M.sheaf).Sec),
      ∃ h, t.res (singleEval (m : GaussRat)⁻¹) h = s

omit [OriginData] in
lemma point_mul (a : GaussianInt) : (eMul a).app (0 : E (Base K0)) = 0 := smul_zero _

omit [OriginData] in
lemma unaryWalk_mul (p : Seed) (a : GaussianInt) (x : P) :
    (unaryWalk p x).map _ (point_mul a) = unaryWalk p (GaussRat.ofInt a * x) := by
  unfold unaryWalk
  erw [Walk.map_map]
  exact Walk.map_congr _ (Space.hom_ext fun _ z => (z ()).map_smul a x |>.symm)

omit [OriginData] in
lemma vectorWalk_single (p : Seed) (x : Unit → GaussRat) (a : GaussRat) :
    (vectorWalk p x).map (singleEval a) rfl = unaryWalk p (x () * a) := by
  unfold vectorWalk unaryWalk
  erw [Walk.map_map]
  exact Walk.map_congr _ (Space.hom_ext fun _ z => Eval.column_app ..)

namespace Eval

open LineData
variable [LineData] [Division] [Realize] (p : Seed)

omit [Division] [Realize] in
@[expose] public def clsWidth (d : Type) [Fintype d] : Width d →+ Pic (TE d) where
  toFun W := (L W).cls
  map_zero' := Line.cls_eq (unitIso d).symm
  map_add' W V := (Line.cls_eq (mulIso W V)).symm

omit [Division] [Realize] in
public lemma cls_one :
    (L (1 : Width Unit)).cls = Pic.pull (singleEval 1) theta.cls := by
  have h : Width.sq (fun _ : Unit => (1 : GaussRat)) = 1 := by
    apply Width.ext
    rintro ⟨⟩ ⟨⟩
    simp
  have eq : TE.eval (fun _ : Unit => 1) = singleEval 1 :=
    Space.hom_ext fun _ x => by simp [singleEval]
  rw [← h, ← eq]
  exact Line.cls_eq (evalIso _).symm

public lemma gamma_eq [Rigid] {d : Type} [Fintype d] (W : Width d) :
    letI := data p
    gamma W = code (vectorWalk p) (L W).cls := by
  let := data p
  rw [code_cls _ (frame W)]
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    exact ⟨_, (eval_sec p f).symm⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨f, rfl⟩ := realizeSec.surjective s
    exact ⟨_, eval_sec p f⟩

public lemma unary_mem [Rigid] (n : ℤ) (f : P → K0) :
    letI := data p
    f ∈ unary n ↔ (fun x => f (x ())) ∈
      code (vectorWalk p) (Pic.pull (singleEval 1) (n • theta.cls)) := by
  let := data p
  rw [mem_unary, gamma_eq p, Int.cast_smul_eq_zsmul, map_zsmul,
    ← cls_one, ← show clsWidth Unit 1 = (L _).cls from rfl, ← map_zsmul]
  rfl

lemma deg_range (n : ℤ) : (data p).sectionSpace n =
    (evalFn (unaryWalk p) (thetaFrame.pow n)).range := by
  rw [← code_cls, Line.cls_pow]; rfl

variable (h : EvalConditions)
include h

lemma desc [Rigid] [CurveSquare] (n : ℤ) (f : P → K0)
    (hf : letI := data p; f ∈ unary n) :
    ∃ m : ℕ, 0 < m ∧ (fun x => f (m * x)) ∈ (data p).sectionSpace ((m:ℤ)^2*n) := by
  rw [unary_mem, ← Line.cls_pow, Pic.pull_cls, code_cls _
    (framePull (singleEval 1) rfl (thetaFrame.pow n))] at hf
  obtain ⟨s, hs⟩ := hf
  obtain ⟨m, hm, t, w, ht⟩ := h.descend _ s
  refine ⟨m, hm, ?_⟩
  have hcls : Pic.pull (eMul m) (theta.pow n).cls = ((m:ℤ)^2*n) • theta.cls := by
    rw [Line.cls_pow, map_zsmul]
    change n • thetaClass _ = _
    rw [← Int.cast_natCast (R := GaussianInt) m, CurveSquare.int, smul_smul, mul_comm]

  change _ ∈ code _ _
  rw [← hcls, Pic.pull_cls, code_cls _ (framePull _ (point_mul m) (thetaFrame.pow n))]
  refine ⟨t, funext fun x => ?_⟩
  let q := vectorWalk p (fun _ : Unit => m * x)
  rw [← ht] at hs
  have h1 := congrFun hs (fun _ => m * x)
  change q.eval _ _ = f (m*x) at h1
  erw [eval_res _ _ rfl (point_mul m)] at h1
  unfold q at h1
  rw [vectorWalk_single, mul_right_comm, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_mul] at h1
  exact h1

lemma fin (n : ℤ) : FiniteDimensional K0 ((data p).sectionSpace n) := by
  have := h.finite n
  rw [deg_range]; infer_instance

lemma dim (n : ℤ) (hn : n ≠ 0) :
    Module.finrank K0 ((data p).sectionSpace n) ≤ n.toNat := by
  have := h.finite n
  rw [deg_range]
  exact le_trans (LinearMap.finrank_range_le _) (h.dim n hn)

omit h in
lemma theta_mem : (data p).thetaFn ∈ code (unaryWalk p) theta.cls := by
  rw [code_cls _ thetaFrame]
  exact ⟨_, rfl⟩

omit h in
lemma rotate_mem [CurveSquare] :
    (fun x => (data p).thetaFn (GaussRat.I * x)) ∈ code (unaryWalk p) theta.cls := by
  have hi : GaussRat.I = GaussRat.ofInt gi := by ext <;> simp [gi]
  rw [hi, ← CurveSquare.rotate]
  exact code_pull _ (point_mul _) (theta_mem p) _ (unaryWalk_mul p _)

lemma rotate [CurveSquare] : ∃ c : K0, c ≠ 0 ∧ ∀ x,
    (data p).thetaFn (GaussRat.I * x) = c * (data p).thetaFn x := by
  by_cases hz : (data p).thetaFn = 0
  · exact ⟨1, one_ne_zero, fun _ => by simp [hz]⟩
  have he : (data p).sectionSpace 1 = code (unaryWalk p) theta.cls := by
    change code _ (1 • _) = _
    rw [one_smul]
  have := fin p h 1
  have eq : K0 ∙ (data p).thetaFn = (data p).sectionSpace 1 :=
    Submodule.eq_of_le_of_finrank_le
      (Submodule.span_singleton_le_iff_mem .. |>.mpr (he ▸ theta_mem p))
      (by rw [finrank_span_singleton hz]; exact dim p h 1 one_ne_zero)
  have hu := rotate_mem p
  rw [← he, ← eq] at hu
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
  refine ⟨c, ?_, fun x => congrFun hc.symm x⟩
  rintro rfl
  rw [zero_smul] at hc
  apply hz
  funext x
  have ht := congrFun hc.symm (-GaussRat.I * x)
  change (data p).thetaFn (GaussRat.I * _) = 0 at ht
  rwa [← mul_assoc, mul_neg, GaussRat.I_mul_I, neg_neg, one_mul] at ht

lemma fn_zero (x : P) : (data p).thetaFn x = 0 ↔ p.pt () x = 0 := by
  change ((unaryWalk p x).go thetaFrame).coeff (thetaSec.app _ _) = 0 ↔ _
  rw [← ((unaryWalk p x).go thetaFrame).coeff_zero, Line.Frame.coeff_injective _ |>.eq_iff,
    h.zero]
  rfl

omit [LineData] [Division] [Realize] in
lemma code_zero : code (unaryWalk p) 0 =
    Submodule.span K0 ({1} : Set (P → K0)) := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem ..).mpr (one_mem _))
  rw [← Line.cls_one, code_cls _ (Line.Frame.one _)]
  rintro _ ⟨s, rfl⟩
  obtain ⟨a, rfl⟩ := h.constants s
  refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
  have he : evalFn (unaryWalk p) (Line.Frame.one _) (1 : (QC.unit E).Sec) = 1 :=
    funext fun _ => eval_one _
  rw [← he, ← map_smul]
  apply congrArg _
  change a • (1 : (QC.unit E).Sec) = algebraMap _ _ a
  rw [Algebra.smul_def, mul_one]

public theorem laws [CurveSquare] [Rigid] (hp : SeedConditions p) :
    letI := data p
    TorsionLaws := by
  let := data p
  refine {
    injective := ?_
    eval_id := eval_id p
    eval_comp := eval_comp p
    eval_tensor := eval_tensor p
    eval_pull := eval_pull p
    eval_box := eval_box p
    eval_s := eval_s p h.sq
    eval_t := eval_t p
    zero_iff := fun x => (fn_zero p h x).trans (hp.periods x)
    rotate := rotate p h
    nonvanishing := ?_
    theta_mem := ?_
    thetaX_mem := ?_
    shifts := ?_
    mul := ?_
    scale := ?_
    zero := ?_
    neg := ?_
    finite := fin p h
    dim_le := fun hn => dim p h _ hn.ne'
    tower := ?_
    descend := fun hf => desc p h _ _ hf }

  · intro d _ W V f g he
    apply realize.injective
    apply hp.separates (M := L W) (N := L V)
    intro x m
    apply ((vectorWalk p x).go (frame V)).coeff_injective
    rw [Line.Frame.coeff_app ((vectorWalk p x).go (frame W)),
      Line.Frame.coeff_app ((vectorWalk p x).go (frame W))]
    exact congrArg _ (congrFun he x)
  · intro x
    refine or_iff_not_imp_left.mpr (fun hx he => ?_)
    have hz : (unaryWalk p x).pt = 0 := (fn_zero p h x).mp (not_not.mp hx)
    change ((unaryWalk p x).go (thetaFrame.mul thetaFrame)).coeff
      (thetaT.app (unaryWalk p x).pt 1) = 0 at he
    have hh := Line.Frame.coeff_injective _ (he.trans (Line.Frame.coeff_zero _).symm)
    rw [hz] at hh
    exact h.ne_zero hh
  · change _ ∈ code _ (1 • _)
    rw [one_smul]
    exact theta_mem p
  · change _ ∈ code _ (2 • _)
    rw [two_smul, ← Line.cls_mul, code_cls _ (thetaFrame.mul thetaFrame)]
    exact ⟨_, rfl⟩
  · intro ι _ s hs
    change _ ∈ code _ ((Fintype.card ι : ℤ) • _)
    rw [natCast_zsmul]
    exact code_shift h.kun p (theta_mem p) s hs
  · intro _ _ m n hf hg
    change _ ∈ code _ ((m+n) • _)
    rw [add_smul]
    exact code_mul hf hg
  · intro f n hf m
    change _ ∈ code _ ((m^2*n) • _)
    rw [mul_comm, ← smul_smul, ← CurveSquare.int]
    change _ ∈ code _ (n • Pic.pull _ _)
    rw [← map_zsmul]
    simpa using code_pull _ (point_mul (m:GaussianInt)) hf _ (unaryWalk_mul p m)

  · change code _ (0 • _) = _
    rw [zero_smul, code_zero p h]
  · intro n hn
    have hd := dim p h _ hn.ne
    have := fin p h n
    exact Submodule.finrank_eq_zero.mp (by omega)
  · intro n f hf
    rw [unary_mem p]
    change f ∈ code (unaryWalk p) (n • theta.cls) at hf
    exact code_pull (x := TE.origin Unit) (y := 0) (q := unaryWalk p) (p := vectorWalk p)
      (singleEval 1) rfl hf (fun x => x ())
      (fun x => (vectorWalk_single p x 1).trans (congrArg _ (mul_one _)))

end Eval

end OAI.NumberTheory.Langlands.ED
