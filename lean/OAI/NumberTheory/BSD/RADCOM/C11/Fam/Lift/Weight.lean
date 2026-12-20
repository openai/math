module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Lift.Model
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.AmpleFacts
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymMat
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.SymSpan
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Square

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Lift

open AG CategoryTheory C11EC Energy Filter

variable {I : Type} [Fintype I] {ι : Type} [Fintype ι] [DecidableEq ι]

@[expose] def sq (v : I → ℤ) := SymMat.sq (fun i => (v i : ℝ))

abbrev L (n : ℕ) (v : I → ℤ) : Line (mp I) :=
  (curveL n).pull (row 0 v)

variable [DecidableEq I]

abbrev e (i : I) : I → ℤ := Pi.single i 1

structure Weight (I : Type) [Fintype I] [DecidableEq I] where
  D {ι : Type} [Fintype ι] [DecidableEq ι] {U : Bundle (mp I) ι} :
    Embed U → SymMat I
  dir : (I → ℤ) → Prop
  basis (i) : dir (e i)
  shear (i) : ∃ j, i ≠ j ∧ dir (e i + e j) ∧ dir (e i + Pi.single j 2)
  compare {ι : Type} [Fintype ι] [DecidableEq ι] {U V : Bundle (mp I) ι}
    (A : Embed U) (B : Embed V) {f : Matrix ι ι (mp I).Fn} :
    f ∈ U.hom V → IsUnit f →
    (∃ C : Matrix B.α A.α KB, B.j * f = scalar (mp I) C * A.j) → D A ≤ D B
  change {ι : Type} [Fintype ι] [DecidableEq ι] {U : Bundle (mp I) ι}
    (A : Embed U) {n : ℕ} (r : Powers n) {v : I → ℤ} :
    dir v → D A - D (r.twist (row 0 v) A) ∈ ℝ ∙ sq v

namespace Weight

variable (w : Weight I) {U V : Bundle (mp I) ι}

lemma D_conv (A : Embed U) (h : U = V) : w.D (A.conv h) = w.D A := by
  subst V
  rfl

section Iter
variable {n : ℕ} (r : Powers n) (d : I → I → ℤ) (hd : ∀ i, w.dir (d i))
  (m : SymMat I →ₗ[ℝ] ℝ) (hm : ∀ i, m (sq (d i)) = 0)

include r hd hm
private lemma iter (A : Embed U) (t : Finset I) :
    ∃ B : Embed (U.twist (-(∑ i ∈ t, L n (d i)))),
      m (w.D A) = m (w.D B) ∧
      ∀ s : I → (curveL n).sects, ∏ i ∈ t, (row 0 (d i)).comap (s i) ∈ gen A.j B.j := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, neg_zero, Bundle.twist_zero]
    simp only [Finset.prod_empty]
    exact ⟨A, rfl, fun _ => one_gen _⟩
  | @insert i t hi ih =>
    obtain ⟨B,hB,hgen⟩ := ih
    rw [Finset.sum_insert hi, neg_add_rev, ← Bundle.twist_twist]
    refine ⟨r.twist _ B, hB.trans ?_, fun s => ?_⟩
    · obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (w.change B r (hd i))
      rw [← sub_eq_zero, ← map_sub, ← hc, map_smul, hm, smul_zero]
    · rw [Finset.prod_insert hi]
      exact mul_gen (hgen s) (r.twist_gen _ B _)

variable [AmpleFacts] [IsIso (axes (fun i => row 0 (d i)))]

private lemma whole (A : Embed U) :
    let H := n • boxL (fun i => row 0 (d i))
    ∃ B : Embed (U.twist (-H)), m (w.D A) = m (w.D B) ∧
      ∀ s ∈ H.sects, s ∈ gen A.j B.j := by
  dsimp only
  have it := w.iter r d hd m hm A Finset.univ
  have he : ∑ i, L n (d i) = n • boxL (fun i => row 0 (d i)) := by
    rw [boxL, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L, curveL, Line.pull_nsmul]
  rw [he] at it
  obtain ⟨B,hB,hgen⟩ := it
  refine ⟨B,hB, ?_⟩
  change (n • boxL (fun i => row 0 (d i))).sects.restrictScalars KB ≤ gen A.j B.j
  rw [AmpleFacts.span, Submodule.span_le]
  rintro _ ⟨s,rfl⟩
  exact hgen s

omit r in
private lemma read_eq (A B : Embed U) :
    m (w.D A) = m (w.D B) := by
  obtain ⟨n,hA,hB⟩ := ((AmpleFacts.extend (fun i => row 0 (d i))
    (.free _ Unit) A.mem A.mono).and
    (AmpleFacts.extend (fun i => row 0 (d i)) (.free _ Unit) B.mem B.mono)).exists
  obtain ⟨r⟩ := powers_exists n
  obtain ⟨A',hA',gA⟩ := w.whole r d hd m hm A
  obtain ⟨B',hB',gB⟩ := w.whole r d hd m hm B
  have he : w.D A' = w.D B' := by
    apply le_antisymm
    · refine w.compare _ _ (Bundle.one_mem _) isUnit_one ?_
      rw [Matrix.mul_one]
      exact A.factor_high _ _ hA gA _ B'.mem
    · refine w.compare _ _ (Bundle.one_mem _) isUnit_one ?_
      rw [Matrix.mul_one]
      exact B.factor_high _ _ hB gB _ A'.mem
  rw [hA',he,hB']
end Iter

private def entry (i j : I) : SymMat I →ₗ[ℝ] ℝ where
  toFun D := D.mat i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] [DecidableEq I] in
private lemma entry_sq (v : I → ℤ) (i j : I) :
    entry i j (sq v) = (v i : ℝ) * v j := by
  change (SymMat.sq _).mat i j = _
  rw [SymMat.mat_sq]
  rfl

private lemma axes_e :
    IsIso (axes (fun i : I => row 0 (e i))) := by
  rw [show (fun i : I => row 0 (e i)) = axis from funext row_axis]
  infer_instance

private lemma axes_shear {i j : I} (h : i ≠ j) :
    IsIso (axes (fun k => row 0 (if k = i then e i + e j else e k))) := by
  have he : row 0 (e i + e j) = axis i + axis j := by
    simpa only [add_zero, row_axis] using row_add 0 (e i) 0 (e j)
  refine ⟨axes (fun k => if k = i then axis i - axis j else axis k), ?_, ?_⟩ <;>
    refine axes_ext fun k => ?_ <;> rw [Category.assoc, axes_axis, Category.id_comp]
  · split
    next hik =>
      subst k
      rw [Space.Hom.comp_sub, axes_axis, axes_axis, ite_eq_left rfl, ite_eq_right h.symm, he,
        row_axis, add_sub_cancel_right]
    next hki => rw [axes_axis, ite_eq_right hki, row_axis]
  · split
    next hik =>
      subst k
      rw [he, Space.Hom.comp_add, axes_axis, axes_axis, ite_eq_left rfl, ite_eq_right h.symm,
        sub_add_cancel]
    next hki => rw [row_axis, axes_axis, ite_eq_right hki]

variable [AmpleFacts]

theorem unique (A B : Embed U) : w.D A = w.D B := by
  have off {i j : I} (h : i ≠ j) : entry i j (w.D A) = entry i j (w.D B) := by
    have := axes_e (I := I)
    refine w.read_eq e w.basis _ (fun k => ?_) A B
    rw [entry_sq]
    by_cases hi : i = k
    · subst k
      simp [e, h.symm]
    · simp [e, hi]
  ext i j
  by_cases h : i = j
  · subst j
    change entry i i (w.D A) = entry i i (w.D B)
    obtain ⟨j,hij,hd,_⟩ := w.shear i
    have := axes_shear hij
    have h : (entry i i - entry i j) (w.D A) = (entry i i - entry i j) (w.D B) := by
      refine w.read_eq (fun k => if k = i then e i + e j else e k) ?_ _ ?_ A B
      · intro k; split; exact hd; exact w.basis k
      · intro k
        rw [LinearMap.sub_apply, entry_sq, entry_sq]
        split
        · simp [e, hij, hij.symm]
        next hki => simp [e, Ne.symm hki]
    rwa [LinearMap.sub_apply, LinearMap.sub_apply, off hij, sub_left_inj] at h
  · exact off h

def val (U : Bundle (mp I) ι) : SymMat I :=
  open scoped Classical in
  if h : Nonempty (Embed U) then w.D h.some else 0

lemma val_eq (A : Embed U) : w.val U = w.D A := by
  rw [val, dite_eq_left (show Nonempty (Embed U) from ⟨A⟩)]
  exact w.unique ..

lemma val_iso {f : Matrix ι ι (mp I).Fn} (hf : f ∈ U.hom V) (hu : IsUnit f) :
    w.val U = w.val V := by
  have hi := Bundle.inv_mem hf (Mat.inv_mul hu) (Mat.mul_inv hu)
  have iu : IsUnit f⁻¹ :=
    ⟨⟨_,_,Mat.inv_mul hu,Mat.mul_inv hu⟩,rfl⟩
  by_cases hv : Nonempty (Embed V)
  · obtain ⟨B⟩ := hv
    rw [w.val_eq B, w.val_eq (B.pre hf (.of_unit hu))]
    apply le_antisymm
    · refine w.compare _ _ hf hu ⟨(1 : Matrix B.α B.α KB), ?_⟩
      suffices B.j * f = scalar (mp I) (1 : Matrix B.α B.α KB) * (B.j * f) from this
      rw [scalar, Mat.map_one, Matrix.one_mul]
    · refine w.compare _ _ hi iu ⟨(1 : Matrix B.α B.α KB), ?_⟩
      suffices B.j * f * f⁻¹ = scalar (mp I) (1 : Matrix B.α B.α KB) * B.j from this
      rw [scalar, Mat.map_one, Matrix.one_mul]
      exact (Matrix.mul_assoc B.j f f⁻¹).trans (by rw [Mat.mul_inv hu, Matrix.mul_one])
  · have hn : ¬Nonempty (Embed U) := fun h =>
      hv ⟨h.some.pre hi (.of_unit iu)⟩
    rw [val, val, dite_eq_right hv, dite_eq_right hn]

def diff (U : Bundle (mp I) ι) (n : ℕ) (v : I → ℤ) :=
  w.val U - w.val (U.twist (-L n v))

lemma diff_iso {f : Matrix ι ι (mp I).Fn} (hf : f ∈ U.hom V) (hu : IsUnit f)
    (n : ℕ) (v : I → ℤ) :
    w.diff U n v = w.diff V n v := by
  unfold diff
  rw [w.val_iso hf hu, w.val_iso (Bundle.twist_mem _ hf) hu]

lemma diff_span (A : Embed U) (n : ℕ) {v : I → ℤ} (hv : w.dir v) :
    w.diff U n v ∈ ℝ ∙ sq v := by
  obtain ⟨r⟩ := powers_exists n
  rw [diff, w.val_eq A]
  change _ - w.val (U.twist (-((curveL n).pull (row 0 v)))) ∈ _
  rw [w.val_eq (r.twist (row 0 v) A)]
  exact w.change A r hv

/-- Mixed second difference vanishes. -/
lemma mixed (A : Embed U) (n : ℕ) (i : I) {u : I → ℤ}
    (hu : w.dir u) {j : I} (hij : i ≠ j) (hne : u j ≠ 0) :
    w.diff (U.twist (-L n u)) n (e i) = w.diff U n (e i) := by
  obtain ⟨r⟩ := powers_exists n
  have hcomm :
      w.diff (U.twist (-L n u)) n (e i) - w.diff U n (e i) =
      w.diff (U.twist (-L n (e i))) n u - w.diff U n u := by
    unfold diff
    rw [Bundle.twist_twist, Bundle.twist_twist, add_comm (-L n u)]
    abel
  rw [← sub_eq_zero]
  refine SymMat.eq_zero_of_mem_span_sq
    (w := fun k => (e i k : ℝ)) (v := fun k => (u k : ℝ)) ?_ ?_ ⟨i,j,?_⟩
  · exact Submodule.sub_mem _ (w.diff_span (r.twist _ A) n (w.basis i))
      (w.diff_span A n (w.basis i))
  · rw [hcomm]
    exact Submodule.sub_mem _ (w.diff_span (r.twist _ A) n hu) (w.diff_span A n hu)
  · simp [e, hij.symm, hne]

lemma diff_transport (H K : Line (mp I)) {s : (mp I).Fn} (hs : s ∈ (K-H).sects)
    (hu : IsUnit s) (n : ℕ) (v : I → ℤ) :
    w.diff (U.twist H) n v = w.diff (U.twist K) n v := by
  have hf := Bundle.smul_mem hs (U.twist H).one_mem
  rw [Bundle.twist_twist, add_sub_cancel] at hf
  refine w.diff_iso hf ?_ n v
  rw [Algebra.smul_def, mul_one]
  exact hu.map _

omit [AmpleFacts] in
private lemma square (n : ℕ) (i j : I) :
    let V := L n (e i)
    let W := L n (e i + Pi.single j 2)
    let P := -(L n (e i + e j))
    let Q := -(L n (e j))
    ∃ s ∈ ((-V + -W) - (P + P + Q + Q)).sects, IsUnit s := by
  dsimp only
  let x := row 0 (e i + e j)
  let y := row 0 (e j)
  refine ⟨Curve.sqFactor x y ^ n, ?_, (Curve.sqFactor_isUnit x y).pow n⟩
  have hx : x + y = row 0 (e i + Pi.single j 2) := by
    rw [show Pi.single j 2 = e j + e j by rw [e, ← Pi.single_add]; rfl, ← add_assoc]
    simpa only [add_zero] using (row_add 0 (e i + e j) 0 (e j)).symm
  have hy : x - y = row 0 (e i) := by
    rw [sub_eq_iff_eq_add]
    simpa only [add_zero] using row_add 0 (e i) 0 (e j)
  have ht : ∀ v : I → ℤ, L n v = n • (2 • theta.pull (row 0 v)) := by
    intro v
    rw [L, curveL, Line.pull_nsmul, Line.pull_nsmul]
  rw [ht, ht, ht, ht]
  simp only [← smul_neg n, ← smul_add n, ← smul_sub n]
  rw [← hy, ← hx]
  change _ ∈ (n •
    ((-(2 • theta.pull (x-y)) + -(2 • theta.pull (x+y))) -
     (-(2 • theta.pull x) + -(2 • theta.pull x) +
       -(2 • theta.pull y) + -(2 • theta.pull y)))).sects
  rw [show
    ((-(2 • theta.pull (x-y)) + -(2 • theta.pull (x+y))) -
     (-(2 • theta.pull x) + -(2 • theta.pull x) +
       -(2 • theta.pull y) + -(2 • theta.pull y)) : Line (mp I)) =
      4 • theta.pull x + 4 • theta.pull y -
        (2 • theta.pull (x+y) + 2 • theta.pull (x-y)) by abel]
  exact Line.pow_mem (Curve.sqFactor_mem x y) n

/-- Along a standard axis the second difference vanishes. -/
lemma second (A : Embed U) (n : ℕ) (i : I) :
    w.diff (U.twist (-L n (e i))) n (e i) = w.diff U n (e i) := by
  obtain ⟨j,hij,hu,hv⟩ := w.shear i
  have h₁ : (e i + e j) j ≠ 0 := by simp [e, hij.symm]
  have h₂ : (e i + Pi.single j 2 : I → ℤ) j ≠ 0 := by simp [e, hij.symm]
  have hj : e j j ≠ 0 := by simp [e]
  obtain ⟨s,hs,hsu⟩ := square n i j
  obtain ⟨r⟩ := powers_exists n
  rw [← w.mixed (r.twist (row 0 (e i)) A) n i hv hij h₂,
    Bundle.twist_twist, ← w.diff_transport _ _ hs hsu]
  let B := r.twist (row 0 (e i + e j)) A
  let C := r.twist (row 0 (e i + e j)) B
  let D := r.twist (row 0 (e j)) C
  rw [← Bundle.twist_twist, ← Bundle.twist_twist, ← Bundle.twist_twist]
  exact (w.mixed D n i (w.basis j) hij hj).trans <|
    (w.mixed C n i (w.basis j) hij hj).trans <|
    (w.mixed B n i hu hij h₁).trans <|
    w.mixed A n i hu hij h₁

theorem pencil (A : Embed U) (n : ℕ) (i : I) :
    let H := -L n (e i)
    w.val (U.twist H) + w.val (U.twist H) =
      w.val ((U.twist H).twist H) + w.val U := by
  have h := w.second A n i
  unfold diff at h
  rw [sub_eq_sub_iff_add_eq_add] at h
  exact h.trans (add_comm ..)

end Weight

end OAI.NumberTheory.BSD.RADCOM.C11.Lift
