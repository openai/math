module

public import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.AG.Widths.ProjectPull

/-!
# Change of variables

For admissible real substitutions `A`, one may precompose on polynomials
(`pre A`) or push operators forward (`Op.subst A`):

* `pre_apply`: pull back the **projected** width
* `pre_real`: on real widths, just pull back
* `pre_star`: if also `star A` is admissible, pull back always
* `smul_pre`: `a • pre A P = pre A (Op.subst A a • P)`

For example a renaming uses `graphW`. Restriction (`cut`) uses `projW`.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.EP
public section

open FMat

variable {s t : Scope} {A B U V W : Width} {P : Poly}
variable {x y : MarkRow} {c : Color} {a b : Op}

/-! ## Precomposition -/

lemma sqRow_rf (ha : RealSubst A) (i : Axis) : SqRow (A.rf i) := by
  rcases ha.rf_cases i with h | ⟨j, _, _, h⟩
  · exact h.sqRow
  · exact .inr ⟨_, _, h⟩

private lemma exists_pull_outer (ha : RealSubst A) (hx : SqRow x) :
    ∃ (r : ℝ) (y : MarkRow), SqRow y ∧ pullW A (outer x) = r • outer y := by
  rcases hx with ⟨_, hx⟩ | ⟨i, z, rfl⟩
  · exact ⟨1, _, (hx.vecMul ha).sqRow, by rw [pullW_outer, one_smul]⟩
  · exact ⟨Complex.normSq z, _, sqRow_rf ha i, by
      rw [square_complex_smul, pullW_smul, pullW_outer, i.row_vecMul]⟩

private lemma pre_poly (ha : RealSubst A) (P : Poly) :
    IsPoly (fun W => P (pullW A (projectWidth W))) where
  project W := by rw [projectWidth_projectWidth]
  affine := by
    intro x hx W t
    obtain ⟨r, y, hy, e⟩ := exists_pull_outer ha hx
    simp only [map_add, map_smul, hx.realWidth.projectWidth_eq, pullW_add,
      pullW_smul, e, smul_smul, P.add_smul_outer hy]
    rw [add_sub_cancel_left, mul_assoc]

lemma isPre (ha : RealSubst A) : IsPre A (pre A) := by
  apply isPre_of_exists
  refine ⟨{
    toFun := fun P => Poly.mk _ (pre_poly ha P)
    map_add' := fun _ _ => Poly.ext (by simp)
    map_smul' := fun _ _ => Poly.ext (by simp)
  }, fun P W => Poly.mk_apply _ _⟩

lemma pre_apply (ha : RealSubst A) (P : Poly) (W : Width) :
    pre A P W = P (pullW A (projectWidth W)) := isPre ha P W

lemma pre_real (ha : RealSubst A) (hw : RealWidth W) (P : Poly) :
    pre A P W = P (pullW A W) := by
  rw [pre_apply ha, hw.projectWidth_eq]

lemma pre_star (ha : RealSubst A) (ha' : RealSubst (star A)) (P : Poly) (W : Width) :
    pre A P W = P (pullW A W) := by
  rw [pre_apply ha, ← projectWidth_pullW ha ha', P.project]

lemma pre_at_zero (ha : RealSubst A) (P : Poly) : pre A P 0 = P 0 := by
  rw [pre_apply ha, map_zero, pullW_zero]

lemma pre_mul (ha : RealSubst A) (hb : RealSubst B) (P : Poly) :
    pre (A * B) P = pre A (pre B P) := by
  ext W
  rw [pre_apply (ha.mul hb), pre_apply ha, pre_real hb ((realWidth_projectWidth W).pullW ha),
    pullW_mul]

lemma pre_one (ha : RealSubst A) : pre A 1 = 1 := by
  ext W
  rw [pre_apply ha, Poly.one_apply, Poly.one_apply]

lemma continuous_pre (ha : RealSubst A) : Continuous (pre A) := by
  refine Poly.continuous_iff.mpr ?_
  intro W
  simp only [pre_apply ha]
  exact Poly.continuous_eval _

lemma pre_apply_of_agree (ha : RealSubst A) (hb : RealSubst B) (hs : W.In s)
    (he : ∀ i ∈ s, ∀ j, A i j = B i j) (P : Poly) :
    pre A P W = pre B P W := by
  rw [pre_apply ha, pre_apply hb, hs.projectWidth.pullW_congr he]

lemma shift_pre (ha : RealSubst A) (W : Width) (P : Poly) :
    shift W • pre A P = pre A (shift (pullW A (projectWidth W)) • P) := by
  ext V
  rw [shift_apply, pre_apply ha, pre_apply ha, shift_apply, map_add, pullW_add]

lemma shift_pre_real (ha : RealSubst A) (hw : RealWidth W) (P : Poly) :
    shift W • pre A P = pre A (shift (pullW A W) • P) := by
  rw [shift_pre ha, hw.projectWidth_eq]

lemma shift_pre_star (ha : RealSubst A) (ha' : RealSubst (star A)) (W : Width) (P : Poly) :
    shift W • pre A P = pre A (shift (pullW A W) • P) := by
  rw [shift_pre ha, ← projectWidth_pullW ha ha', shift_project]

/-! ## Scope restriction -/

lemma pre_projW (s : Scope) : pre (projW s) = cut s := rfl

lemma cut_apply (s : Scope) (P : Poly) (W : Width) : cut s P W = P (W.restrict s s) := by
  rw [cut, pre_star .proj (by rw [star_proj]; exact .proj), pullW_proj]

lemma cut_apply_in (hw : W.In s) (P : Poly) : cut s P W = P W := by
  rw [cut_apply, hw.restrict_eq]

@[simp] lemma cut_at_zero (s : Scope) (P : Poly) : cut s P 0 = P 0 := cut_apply_in .zero P

@[simp] lemma cut_one (s : Scope) : cut s 1 = 1 := pre_one .proj

lemma continuous_cut (s : Scope) : Continuous (cut s) := continuous_pre .proj

lemma Poly.on_iff_cut : P.On s ↔ cut s P = P := by
  refine ⟨fun h => Poly.ext fun W => by rw [cut_apply, h], fun h W => ?_⟩
  rw [← cut_apply, h]

lemma Poly.On.cut (h : P.On s) : cut s P = P := Poly.on_iff_cut.mp h

lemma pre_on (ha : RealSubst A) (hs : A.Rows s) (P : Poly) : (pre A P).On s := by
  rw [Poly.on_iff_cut, cut, ← pre_mul .proj ha, hs.proj_mul]

lemma cut_on (s : Scope) (P : Poly) : (cut s P).On s :=
  pre_on .proj In.proj.1 P

@[simp] lemma cut_idem (s : Scope) (P : Poly) : cut s (cut s P) = cut s P :=
  (cut_on s P).cut

lemma pre_cut (ha : RealSubst A) (hs : A.Cols s) (P : Poly) :
    pre A (cut s P) = pre A P := by
  rw [cut, ← pre_mul ha .proj, hs.mul_proj]

lemma cut_cut (s t : Scope) (P : Poly) : cut s (cut t P) = cut (s ∩ t) P := by
  ext W
  rw [cut_apply, cut_apply, cut_apply]
  congr 1
  ext1 i j
  simp only [restrict_apply, Finset.mem_inter]
  split
  · rename_i h
    simp [h.1, h.2]
  · rename_i h
    rw [ite_eq_right (fun hh => h ⟨hh.1.2, hh.2.2⟩)]

lemma cut_cut_of_subset (h : s ⊆ t) (P : Poly) : cut s (cut t P) = cut s P := by
  rw [cut_cut, Finset.inter_eq_left.mpr h]

lemma pre_congr (ha : RealSubst A) (hs : A.Cols s)
    {Q : Poly} (he : ∀ ⦃W : Width⦄, W.In s → P W = Q W) :
    pre A P = pre A Q := by
  ext W
  rw [pre_apply ha, pre_apply ha, he hs.pullW]

lemma Poly.On.pre_eq (h : P.On s) (ha : RealSubst A) (hb : RealSubst B)
    (he : ∀ i, ∀ j ∈ s, A i j = B i j) :
    pre A P = pre B P := by
  have hm : A * projW s = B * projW s := by
    ext1 i j
    rw [mul_proj_apply, mul_proj_apply]
    split
    · exact he i j ‹_›
    · rfl
  rw [← h.cut, EP.cut, ← pre_mul ha .proj, ← pre_mul hb .proj, hm]

/-! ## Operator substitution -/

private def Maps (A : Width) (a b : Op) : Prop :=
  ∀ P, a • pre A P = pre A (b • P)

private lemma Maps.shift (ha : RealSubst A) (W : Width) :
    Maps A (shift W) (shift (pullW A (projectWidth W))) := shift_pre ha W

private lemma Maps.unique (ha : RealSubst A) {c : Op} (hb : Maps A a b) (hc : Maps A a c) :
    b = c := by
  apply Op.ext_zero
  intro P
  rw [← pre_at_zero ha (b • P), ← hb, hc, pre_at_zero ha]

private lemma Maps.add {c d : Op} (h : Maps A a b) (g : Maps A c d) :
    Maps A (a+c) (b+d) := by
  intro P
  rw [add_smul, h, g, add_smul, map_add]

private lemma Maps.mul {c d : Op} (h : Maps A a b) (g : Maps A c d) :
    Maps A (a*c) (b*d) := by
  intro P
  rw [mul_smul, g, h, mul_smul]

private lemma Maps.scalar (r : ℝ) : Maps A (algebraMap ℝ Op r) (algebraMap ℝ Op r) := by
  intro P
  rw [algebraMap_smul, algebraMap_smul, map_smul]

lemma isSubst (ha : RealSubst A) : IsSubst A (Op.subst A) := by
  have h : ∀ a : Op, ∃ b, Maps A a b := by
    intro a
    induction a using Op.induction with
    | mem W => exact ⟨_, .shift ha W⟩
    | algebraMap r => exact ⟨_, .scalar r⟩
    | add a b ha hb =>
      obtain ⟨_, h⟩ := ha
      obtain ⟨_, g⟩ := hb
      exact ⟨_, h.add g⟩
    | mul a b ha hb =>
      obtain ⟨_, h⟩ := ha
      obtain ⟨_, g⟩ := hb
      exact ⟨_, h.mul g⟩
  choose f hf using h
  apply isSubst_of_exists
  exact ⟨{
    toFun := f
    map_zero' := Maps.unique ha (hf _) (by intro P; rw [zero_smul, zero_smul, map_zero])
    map_one' := Maps.unique ha (hf _) (by intro P; rw [one_smul, one_smul])
    map_add' := fun a b => Maps.unique ha (hf _) ((hf a).add (hf b))
    map_mul' := fun a b => Maps.unique ha (hf _) ((hf a).mul (hf b))
    commutes' := fun r => Maps.unique ha (hf _) (.scalar r)
  }, fun W => Maps.unique ha (hf _) (.shift ha W)⟩

namespace Op

lemma subst_shift (ha : RealSubst A) (W : Width) :
    subst A (shift W) = shift (pullW A (projectWidth W)) := isSubst ha W

lemma subst_shift_real (ha : RealSubst A) (hw : RealWidth W) :
    subst A (shift W) = shift (pullW A W) := by
  rw [subst_shift ha, hw.projectWidth_eq]

lemma subst_shift_star (ha : RealSubst A) (ha' : RealSubst (star A)) (W : Width) :
    subst A (shift W) = shift (pullW A W) := by
  rw [subst_shift ha, ← projectWidth_pullW ha ha', shift_project]

end Op

lemma smul_pre (ha : RealSubst A) (a : Op) (P : Poly) :
    a • pre A P = pre A (Op.subst A a • P) := by
  suffices Maps A a (Op.subst A a) from this P
  induction a using Op.induction with
  | mem W =>
    rw [Op.subst_shift ha]
    exact .shift ha W
  | algebraMap r => rw [AlgHom.commutes]; exact .scalar r
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | mul a b ha hb => rw [map_mul]; exact ha.mul hb

namespace Op

lemma subst_apply_zero (ha : RealSubst A) (a : Op) (P : Poly) :
    (subst A a • P) 0 = (a • pre A P) 0 := by
  rw [smul_pre ha, pre_at_zero ha]

lemma subst_mul (ha : RealSubst A) (hb : RealSubst B) (a : Op) :
    subst (A * B) a = subst B (subst A a) := by
  apply ext_zero
  intro P
  rw [subst_apply_zero (ha.mul hb), pre_mul ha hb, subst_apply_zero hb, subst_apply_zero ha]

lemma subst_D (ha : RealSubst A) (W : Width) :
    subst A (D W) = D (pullW A (projectWidth W)) := by
  apply ext_zero
  intro P
  rw [subst_apply_zero ha]
  refine ((pre A P).hasDerivAt_zero 0 W).unique ?_
  simpa only [zero_add, pre_apply ha, map_smul, pullW_smul] using
    P.hasDerivAt_zero 0 (pullW A (projectWidth W))

lemma subst_D_real (ha : RealSubst A) (hw : RealWidth W) :
    subst A (D W) = D (pullW A W) := by
  rw [subst_D ha, hw.projectWidth_eq]

lemma subst_D_star (ha : RealSubst A) (ha' : RealSubst (star A)) (W : Width) :
    subst A (D W) = D (pullW A W) := by
  rw [subst_D ha, ← projectWidth_pullW ha ha', D_project]

lemma subst_u (ha : RealSubst A) (hx : SqRow x) :
    subst A (u x) = u (A.vecMul x) := by
  rw [u, subst_D_real ha hx.realWidth, pullW_outer]; rfl

lemma subst_e (ha : RealSubst A) (hx : RealRow c x) (hy : RealRow c y) :
    subst A (e x y) = e (A.vecMul x) (A.vecMul y) := by
  rw [e, map_neg, subst_D_real ha (hx.crossW hy), pullW_crossW]; rfl

lemma subst_u_star (ha : RealSubst A) (ha' : RealSubst (star A)) (x : MarkRow) :
    subst A (u x) = u (A.vecMul x) := by
  rw [u, subst_D_star ha ha', pullW_outer]; rfl

lemma subst_e_star (ha : RealSubst A) (ha' : RealSubst (star A)) (x y : MarkRow) :
    subst A (e x y) = e (A.vecMul x) (A.vecMul y) := by
  rw [e, map_neg, subst_D_star ha ha', pullW_crossW]; rfl

lemma subst_on (ha : RealSubst A) (hs : A.Cols s) (a : Op) : (subst A a).On s := by
  induction a using Op.induction with
  | mem W =>
    rw [subst_shift ha]
    exact .shift hs.pullW
  | algebraMap r => rw [AlgHom.commutes]; exact .algebraMap r
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | mul a b ha hb => rw [map_mul]; exact ha.mul hb

lemma On.subst_congr (h : a.On s) (ha : RealSubst A) (hb : RealSubst B)
    (he : ∀ i ∈ s, ∀ j, A i j = B i j) :
    subst A a = subst B a := by
  apply ext_zero
  intro P
  rw [subst_apply_zero ha, subst_apply_zero hb]
  exact h.congr_zero (fun _ hw => pre_apply_of_agree ha hb hw he P)

lemma On.subst_proj (h : a.On s) : subst (projW s) a = a := by
  apply ext_zero
  intro P
  rw [subst_apply_zero .proj, pre_projW]
  exact h.congr_zero (fun _ hw => cut_apply_in hw P)

lemma on_iff_subst : a.On s ↔ subst (projW s) a = a :=
  ⟨fun h => h.subst_proj, fun h => h ▸ subst_on .proj In.proj.2 a⟩

lemma On.subst_eq (h : a.On s) (ha : RealSubst A)
    (he : ∀ i ∈ s, ∀ j, A i j = projW s i j) :
    subst A a = a :=
  (h.subst_congr ha .proj he).trans h.subst_proj

lemma On.smul_cut (h : a.On s) (P : Poly) :
    a • cut s P = cut s (a • P) := by
  rw [cut, smul_pre .proj, h.subst_proj]

end Op

lemma Poly.On.subst_smul (h : P.On s) (a : Op) :
    Op.subst (projW s) a • P = a • P := by
  conv_rhs => rw [← h.cut, EP.cut, smul_pre .proj, pre_projW, (h.op _).cut]

lemma D_pre_real (ha : RealSubst A) (hw : RealWidth W) (P : Poly) :
    D W • pre A P = pre A (D (pullW A W) • P) := by
  rw [smul_pre ha, Op.subst_D_real ha hw]

lemma D_pre_star (ha : RealSubst A) (ha' : RealSubst (star A)) (W : Width) (P : Poly) :
    D W • pre A P = pre A (D (pullW A W) • P) := by
  rw [smul_pre ha, Op.subst_D_star ha ha']

lemma u_pre (ha : RealSubst A) (hx : SqRow x) (P : Poly) :
    u x • pre A P = pre A (u (A.vecMul x) • P) := by
  rw [smul_pre ha, Op.subst_u ha hx]

lemma e_pre (ha : RealSubst A) (hx : RealRow c x) (hy : RealRow c y) (P : Poly) :
    e x y • pre A P = pre A (e (A.vecMul x) (A.vecMul y) • P) := by
  rw [smul_pre ha, Op.subst_e ha hx hy]

/-! ## Block sums -/

lemma pullW_sum_left (d : Disjoint s t) (hb : B.Rows t) (hw : W.In s) (A : Width) :
    pullW (A+B) W = pullW A W := by
  apply hw.pullW_congr
  intro i hi j
  rw [FMat.add_apply, hb (Finset.disjoint_left.mp d hi), add_zero]

lemma pullW_sum_right (d : Disjoint s t) (ha : A.Rows s) (hw : W.In t) (B : Width) :
    pullW (A+B) W = pullW B W := by
  rw [add_comm, pullW_sum_left d.symm ha hw]

lemma pullW_sum_split (d : Disjoint s t) (ha : A.Rows s) (hb : B.Rows t)
    (hu : U.In s) (hv : V.In t) :
    pullW (A+B) (U+V) = pullW A U + pullW B V := by
  rw [pullW_add, pullW_sum_left d hb hu, pullW_sum_right d ha hv]

lemma Op.On.subst_left (h : a.On s) (ha : RealSubst A) (ht : B.Rows t) (d : Disjoint s t)
    (hab : RealSubst (A+B)) :
    subst (A+B) a = subst A a := by
  apply h.subst_congr hab ha
  intro i hi j
  rw [FMat.add_apply, ht (Finset.disjoint_left.mp d hi), add_zero]

lemma Op.On.subst_right (h : a.On t) (hb : RealSubst B) (hs : A.Rows s) (d : Disjoint s t)
    (hab : RealSubst (A+B)) :
    subst (A+B) a = subst B a := by
  apply h.subst_congr hab hb
  intro i hi j
  rw [FMat.add_apply, hs (Finset.disjoint_right.mp d hi), zero_add]

lemma pre_add_apply (ha : RealSubst A) (hb : RealSubst B)
    (hs : A.Rows s) (ht : B.Rows t) (d : Disjoint s t)
    (hu : U.In s) (hv : V.In t) (P : Poly) :
    pre (A+B) P (U+V) = P (pullW A (projectWidth U) + pullW B (projectWidth V)) := by
  rw [pre_apply (ha.add_disjoint hb hs ht d), map_add,
    pullW_sum_split d hs ht hu.projectWidth hv.projectWidth]

lemma Split.pre {s' t' : Scope} {L R : Poly}
    (h : Split s' t' P L R) (ha : RealSubst A) (hb : RealSubst B)
    (hs : A.On s s') (ht : B.On t t') (d : Disjoint s t) :
    Split s t (pre (A+B) P) (pre A L) (pre B R) := by
  intro U V hu hv
  rw [pre_add_apply ha hb hs.1 ht.1 d hu hv, pre_apply ha, pre_apply hb]
  exact h hs.2.pullW ht.2.pullW

lemma Split.cut_left {s' : Scope} {L R : Poly}
    (h : Split s' t P L R) (hs : s ⊆ s') :
    Split s t (cut (s ∪ t) P) (cut s L) R := by
  intro U V hu hv
  rw [cut_apply_in (In.add (hu.mono Finset.subset_union_left) (hv.mono Finset.subset_union_right)),
      cut_apply_in hu]
  exact h (hu.mono hs) hv

end
end OAI.NumberTheory.BSD.EP
