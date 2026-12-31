module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Base
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.System

/-!
# The angular system and its calculus
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Ang

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.ADS
open scoped ContDiff

/-!
## Quaternion angular frame

Work on the cover S³ of oriented frames on S². This avoids spin line bundle
formalism: fields later have prescribed behavior under vertical differentiation.
Here we record conventions for n (base direction) and u,v (tangent vectors)
and the three standard derivatives ex, ey, ez: the horizontal lifts of u,v
and vertical rotation, respectively.
-/

section

open Matrix
open scoped Matrix.Norms.Elementwise

sb_fix_matrix

@[expose] section

def R (q : S3) : Mat 3 3 := S3.rotate q⁻¹

def u (q : S3) : V 3 := (R q).col 0

def v (q : S3) : V 3 := (R q).col 1

def n (q : S3) : V 3 := (R q).col 2

end

lemma R_neg (q : S3) : R (-q) = R q := by
  rw [R, R, S3.rotate_inv, S3.rotate_inv, S3.rotate_neg]

lemma u_neg (q : S3) : u (-q) = u q := by rw [u, u, R_neg]

lemma v_neg (q : S3) : v (-q) = v q := by rw [v, v, R_neg]

lemma n_neg (q : S3) : n (-q) = n q := by rw [n, n, R_neg]

variable {k : ℕ∞ω}

lemma cm_R : Cm S3 k R := S3.cm_rotate.comp S3.cd_inv

lemma cm_u : Cm S3 k u := cm_R.matrix_col _

lemma cm_v : Cm S3 k v := cm_R.matrix_col _

lemma cm_n : Cm S3 k n := cm_R.matrix_col _

abbrev Sky := S3 → ℂ

private theorem qgrad_exists (i : Fin 3) :
    ∃ l : Sky →ₗ[ℂ] Sky, ∀ f, Cm S3 1 f → l f = Qderiv i f := by
  let C : Submodule ℂ Sky :=
    { carrier := {f | Cm S3 1 f}
      add_mem' := Cm.add
      zero_mem' := cm_const
      smul_mem' := fun c _ hf => (cm_const (y := c)).smul hf }
  have ok (f : C) : Cm S3 1 f.val := f.property
  let d : C →ₗ[ℂ] Sky :=
    { toFun := fun f => Qderiv i f.val
      map_add' := fun f g => funext fun q => frD_add _ (ok f q) (ok g q) _
      map_smul' := fun c f => funext fun q => frD_const_smul _ (ok f q) c _ }
  obtain ⟨l, hl⟩ := d.exists_extend
  exact ⟨l, fun f hf => LinearMap.congr_fun hl ⟨f,hf⟩⟩

/-- Linear extension of Qderiv from C¹ functions. -/
def qgrad (i : Fin 3) : Sky →ₗ[ℂ] Sky := (qgrad_exists i).choose

lemma qgrad_eq (i : Fin 3) {f : Sky} (hf : Cm S3 1 f) : qgrad i f = Qderiv i f :=
  (qgrad_exists i).choose_spec _ hf

@[expose] section

def ex : Sky →ₗ[ℂ] Sky := (-1/2 : ℂ) • qgrad 1

def ey : Sky →ₗ[ℂ] Sky := (1/2 : ℂ) • qgrad 0

def ez : Sky →ₗ[ℂ] Sky := (-1/2 : ℂ) • qgrad 2

/-- Dyad normalization. -/
def rt : ℂ := (Real.sqrt 2 : ℂ)⁻¹

def eth : Sky →ₗ[ℂ] Sky := rt • (ex + Complex.I • ey)

def bareth : Sky →ₗ[ℂ] Sky := rt • (ex - Complex.I • ey)

/-- The frame rows as columns of complex functions. -/
def row (i j : Fin 3) : Sky := fun q => R q i j

end

lemma cm_row (i j : Fin 3) : Cm S3 k (row i j) :=
  (cm_R.matrix_elem i j).postcomp Complex.ofRealCLM.contDiff

lemma row_apply (i j : Fin 3) (p : S3) : row i j p = (S3.rotate p j i : ℂ) := by
  rw [row, R, S3.rotate_inv, transpose_apply]

private lemma qgrad_row (i j k : Fin 3) (q : S3) :
    qgrad k (row i j) q =
    Complex.ofReal (2 * cross3 (Pi.single k 1) ((S3.rotate q).col i) j) := by
  rw [qgrad_eq k (cm_row i j)]
  have row_eq : row i j = fun p => (S3.rotate p j i : ℂ) :=
    funext (row_apply _ _)
  rw [row_eq]
  exact (frD_clm _ (S3.cm_rotate.matrix_elem j i q) Complex.ofRealCLM k).trans
    (congrArg Complex.ofReal (Qderiv_rotate_entry q k j i))

lemma frame_laws (i : Fin 3) :
    (ex (row i 0) = -row i 2 ∧ ex (row i 1) = 0 ∧ ex (row i 2) = row i 0) ∧
    (ey (row i 0) = 0 ∧ ey (row i 1) = -row i 2 ∧ ey (row i 2) = row i 1) ∧
    (ez (row i 0) = row i 1 ∧ ez (row i 1) = -row i 0 ∧ ez (row i 2) = 0) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals
    funext q
    simp only [ex, ey, ez, LinearMap.smul_apply, Pi.smul_apply, qgrad_row,
      Pi.neg_apply, Pi.zero_apply]
  all_goals simp [cross3, row_apply, neg_div]

end

/-!
## Lifted angular fields

The Poincaré system on the angular frame bundle. Each slot of a field
is an even spin-weighted function on the frame cover S³, parameterized
by time and radius. We define the charge conditions for the Cartesian
bridge. We will prove existence of such a charge by
Casimir projection, reduction to the scalar systems and explicit
reconstruction of the gauge.
-/

@[expose] section

variable [Strip]

abbrev Point := Base × S3

abbrev space : Mfd 5 := baseMfd ×ᵐ S3

abbrev Y := Point → ℂ

abbrev Ck {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ∞ω) (f : Point → E) := Cm space k f

def sky (f : Y) (c : Base) : Sky := fun q => f (c,q)

def land (f : Y) (q : S3) : Base → ℂ := fun c => f (c,q)

def up (l : Sky →ₗ[ℂ] Sky) : Y →ₗ[ℂ] Y where
  toFun f p := l (sky f p.1) p.2
  map_add' f g := funext fun p => congrFun (map_add l (sky f p.1) (sky g p.1)) p.2
  map_smul' c f := funext fun p => congrFun (map_smul l c (sky f p.1)) p.2

def fromBase (l : (Base → ℂ) →ₗ[ℝ] (Base → ℂ)) : Y →ₗ[ℝ] Y where
  toFun f p := l (land f p.2) p.1
  map_add' f g := funext fun p => congrFun (map_add l (land f p.2) (land g p.2)) p.1
  map_smul' c f := funext fun p => congrFun (map_smul l c (land f p.2)) p.1

/-- Frame differentiations; `none` is the vertical ez. -/
def op : Option Dir → (Y →ₗ[ℝ] Y)
  | some .d => fromBase D
  | some .n => fromBase N
  | some .p => (up eth).restrictScalars ℝ
  | some .q => (up bareth).restrictScalars ℝ
  | none => (up ez).restrictScalars ℝ

def ops : Ops Y where
  diff i _ := op (some i)
  x := (fun p : Point => x p.1) • (LinearMap.id : Y →ₗ[ℝ] Y)

structure Spin (s : ℤ) (f : Y) : Prop where
  even (c : Base) (q : S3) : f (c,-q) = f (c,q)
  vert : op none f = (-Complex.I * s) • f

structure Good (a : A Y) : Prop where
  reg (i : Dir) (k : Slot) : Ck 6 (a i k)
  spin (i : Dir) (k : Slot) : Spin (i.spin + k.spin) (a i k)
  real : A.mirror a = star a
  weyl : IsWeyl (ops.curl a)

structure Gauged (a : A Y) (z : Z Y) : Prop where
  reg (k : Slot) : Ck 2 (z k)
  spin (k : Slot) : Spin k.spin (z k)
  real : Z.mirror z = star z
  eq : a = ops.gauge z

def Bound (f : Y) : Prop :=
  ∀ l u : ℝ, 0 < l → u < Strip.edge → ∃ C : ℝ,
    ∀ p : Point, x p.1 ∈ Set.Icc l u → ‖f p‖ ≤ C

def Decay (s : ℝ) (f : Y) : Prop :=
  ∃ x0 > (0:ℝ), ∃ C : ℝ,
    ∀ p : Point, x p.1 ≤ x0 → ‖f p‖ ≤ C * x p.1 ^ s

structure Estimates (a : A Y) : Prop where
  bdd (i : Dir) (k : Slot) : Bound (a i k)
  far : ∃ δ ∈ Set.Ioo (0:ℝ) 1, Decay δ (ops.curl a .dp Bi.dp)

structure IsCharge (obs : A Y →ₗ[ℝ] Base → V 4) : Prop where
  bounded (ξ : ℝ) : ∃ C ≥ (0:ℝ), ∀ (a : A Y), (∀ i k, Continuous (a i k)) →
    ∀ c, x c = ξ → ∀ M ≥ (0:ℝ), (∀ i k q, ‖a i k (c,q)‖ ≤ M) → ‖obs a c‖ ≤ C * M
  conserved {a : A Y} : Good a → ∀ c c', obs a c = obs a c'
  kernel {a : A Y} : Good a → Estimates a → obs a = 0 → ∃ z, Gauged a z

end

/-!
## Product frame calculus

Use the SB frame API on the frame cover × base product (with
base first); both factors have global analytic frames. Here we get
basic regularity and chain rules and prepare to compare with the
operators defined slicewise in `Angle`.
-/

@[expose] section

open scoped Matrix.Norms.Elementwise
sb_fix_matrix

variable [Strip]

def bf (_ : Base) : Mat 2 2 := 1

def frame : Point → Mat 5 5 := prodFrame bf S3.frame

def coframe : Point → Mat 5 5 := prodFrame bf S3.coframe

lemma isDFrame_base : IsDFrame baseMfd bf bf where
  regular := Reg.restrict strip_open (reg_line.prod reg_line)
  fr_co _ := one_mul _
  /- All base charts are definitionally equal. -/
  chart_fr _ := by
    refine (cmAt_const (y := (1 : Mat 2 2))).congr_of_eventuallyEq (.of_forall fun c => ?_)
    exact (Matrix.mul_one _).trans (jac_chart (M := baseMfd) (x := c))
  chart_co _ := by
    refine (cmAt_const (y := (1 : Mat 2 2))).congr_of_eventuallyEq (.of_forall fun c => ?_)
    exact (Matrix.one_mul _).trans (jac_chart_symm (M := baseMfd) (x := c))

lemma isDFrame : IsDFrame space frame coframe :=
  isDFrame_base.prod S3.isDFrame

variable {k : ℕ∞ω} {f : Y}

lemma reg : Reg space k := isDFrame.reg

lemma fst_cd : Cd space baseMfd k Prod.fst := cd_fst isDFrame_base.reg

lemma snd_cd : Cd space S3 k Prod.snd := cd_snd S3.reg

lemma Ck.sky (hf : Ck k f) (c : Base) : Cm S3 k (sky f c) :=
  hf.comp (Cd.prodMk cd_const S3.reg.id)

lemma Ck.land (hf : Ck k f) (q : S3) : Regular k (land f q) :=
  hf.comp (isDFrame_base.reg.id.prodMk cd_const)

/-- Plane directions of the two base frame elements: (1,0), (0,1). -/
def dir (i : Fin 2) : ℝ × ℝ :=
  (linChart (line ×ᵐ line)).symm ((1 : Mat 2 2).col i)

lemma frD_bf {f : Base → ℂ} (i : Fin 2) (c : Base)
    (hf : ContDiffAt ℝ 1 (out f) c) :
    frD baseMfd bf i f c = fderiv ℝ (out f) c (dir i) := by
  have hc : CmAt (line ×ᵐ line) 1 (out f) c :=
    (cmAt_iff_contDiffAt (line ×ᵐ line)).mpr hf
  have h := mderiv_comp (M := baseMfd) (N := line ×ᵐ line) (p := Subtype.val) c hc
    (cd_val strip_open (reg_line.prod reg_line) c) ((bf c).col i)
  have e : out f ∘ Subtype.val = f := funext fun x => by simp [out, x.prop]
  rw [e, jac_val, Matrix.one_mulVec, mderiv_eq_fderiv (line ×ᵐ line)] at h
  exact h

lemma up_qgrad (hf : Ck 1 f) (j : Fin 3) :
    up (qgrad j) f = frD space frame (j.natAdd 2) f :=
  funext fun p =>
    (congrFun (qgrad_eq j (hf.sky p.1)) p.2).trans
      (frD_prod_right (M := baseMfd) (N := S3) (f := f) (x := p.1) (y := p.2)
        bf S3.frame S3.reg (hf p) j).symm

/-- First-order operators obtained as smooth combinations of product
frame derivatives. As everywhere, extensions off C¹ are immaterial. -/
inductive First : (Y → Y) → Prop
  | gen {d} (i : Fin 5) (h : ∀ f, Ck 1 f → d f = frD space frame i f) : First d
  | add {d e} : First d → First e → First (fun f => d f + e f)
  | scale {a : Y} {d} : Ck ∞ a → First d → First (fun f => a * d f)

namespace First

variable {d e : Y → Y}

theorem regular (hd : First d) (hf : Ck (k+1) f) (hk : k ≤ ∞) :
    Ck k (d f) := by
  induction hd with
  | gen i h =>
    rw [h f (hf.of_le (le_add_self))]
    exact hf.frD isDFrame i le_rfl
  | add _ _ ihd ihe => exact ihd.add ihe
  | scale ha _ ih => exact (ha.of_le hk).mul ih

theorem const (hd : First d) (c : ℂ) : d (fun _ => c) = 0 := by
  induction hd with
  | gen i h =>
    rw [h _ cm_const]
    exact funext fun p => frD_const _ _ _ _
  | add _ _ ihd ihe => dsimp only; rw [ihd, ihe, add_zero]
  | scale _ _ ih => dsimp only; rw [ih, mul_zero]

theorem mul (hd : First d) {g : Y} (hf : Ck 1 f) (hg : Ck 1 g) :
    d (f * g) = d f * g + f * d g := by
  induction hd with
  | gen i h =>
    rw [h (f*g) (hf.mul hg), h _ hf, h _ hg]
    exact funext fun p => frD_mul frame (hf p) (hg p) i
  | add _ _ ihd ihe => dsimp only; rw [ihd, ihe, add_mul, mul_add, add_add_add_comm]
  | scale _ _ ih => dsimp only; rw [ih, mul_add, mul_assoc, mul_left_comm _ f]

omit [Strip] in
private lemma sum_dir {n : ℕ} (L : V n →L[ℝ] ℂ) (v : V n) :
    L v = ∑ j, (v j : ℂ) * L (Pi.single j 1) := by
  conv => lhs; rw [show v = ∑ j, (v j) • (Pi.single j 1 : V n) by
    ext; simp [Pi.single_apply]]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul L (v j) _).trans (Complex.real_smul ..)

theorem comp (hd : First d) {n : ℕ} {φ : Point → V n} (hφ : Ck 1 φ)
    {g : V n → ℂ} (hg : ∀ p, ContDiffAt ℝ 1 g (φ p)) (p : Point) :
    d (g ∘ φ) p = ∑ j, d (fun x => (φ x j : ℂ)) p *
      fderiv ℝ g (φ p) (Pi.single j 1) := by
  induction hd with
  | gen i h =>
    rw [h _ (fun x => (hφ x).postcomp (hg x))]
    refine (frD_postcomp frame (hφ p) ((hg p).differentiableAt one_ne_zero) i).trans ?_
    rw [sum_dir]
    apply Finset.sum_congr rfl
    intro j _
    have cj := cm_pi.mp hφ j
    rw [h (fun x => (φ x j : ℂ)) (cj.postcomp Complex.ofRealCLM.contDiff)]
    congr 1
    exact ((frD_clm frame (cj p) Complex.ofRealCLM i).trans
      (congrArg Complex.ofReal (frD_apply frame (hφ p) j i))).symm
  | add _ _ ihd ihe =>
    simp only [Pi.add_apply, add_mul, ihd, ihe, Finset.sum_add_distrib]
  | scale _ _ ih =>
    simp only [Pi.mul_apply, ih, Finset.mul_sum, mul_assoc]

lemma cmul (hd : First d) (c : ℂ) : First (fun f => c • d f) :=
  scale (a := fun _ => c) cm_const hd

lemma neg (hd : First d) : First (fun f => -d f) := by
  simpa only [neg_one_smul] using hd.cmul (-1)

lemma sub (hd : First d) (he : First e) : First (fun f => d f - e f) := by
  simpa only [← sub_eq_add_neg] using hd.add he.neg

end First

lemma first_up_qgrad (i : Fin 3) : First (up (qgrad i)) :=
  .gen (i.natAdd 2) fun _ hf => up_qgrad hf i

lemma first_ex : First (up ex) := (first_up_qgrad 1).cmul (-1/2)

lemma first_ey : First (up ey) := (first_up_qgrad 0).cmul (1/2)

lemma first_ez : First (up ez) := (first_up_qgrad 2).cmul (-1/2)

lemma first_eth : First (up eth) :=
  (first_ex.add (first_ey.cmul Complex.I)).cmul rt

lemma first_bareth : First (up bareth) :=
  (first_ex.sub (first_ey.cmul Complex.I)).cmul rt

end

/-!
## Differential identities on the frame cover
-/

@[expose] section

variable [Strip] {f : Y}

inductive BaseFirst : ((Base → ℂ) →ₗ[ℝ] (Base → ℂ)) → Prop
  | partials (i : Fin 2) : BaseFirst (baseDir (dir i))
  | sub {d e} : BaseFirst d → BaseFirst e → BaseFirst (d - e)
  | scale {a : Scalar} {d} : Regular ∞ a → BaseFirst d → BaseFirst (a • d)

lemma BaseFirst.T : BaseFirst T := .partials 0

lemma BaseFirst.X : BaseFirst X := .partials 1

lemma BaseFirst.D : BaseFirst D :=
  .sub (.scale (r_regular.mul ((cm_const (y := (1:ℝ))).sub
      (F_regular.mul (b_regular le_rfl)))) BaseFirst.T)
    (.scale (x_regular.mul F_regular) BaseFirst.X)

lemma BaseFirst.N : BaseFirst N :=
  .sub (.scale ((r_regular.mul (b_regular le_rfl)).neg) BaseFirst.T)
    (.scale x_regular BaseFirst.X)

lemma baseDir_eq (i : Fin 2) {g : Base → ℂ} (hg : Regular 1 g) :
    baseDir (dir i) g = frD baseMfd bf i g :=
  funext fun c => (baseDir_apply (dir i) hg c).trans
    (frD_bf i c (hg.contDiffAt_out c)).symm

lemma fromBase_baseDir (hf : Ck 1 f) (i : Fin 2) :
    fromBase (baseDir (dir i)) f = frD space frame (i.castAdd 3) f :=
  funext fun p =>
    (congrFun (baseDir_eq i (hf.land p.2)) p.1).trans
      (frD_prod_left (M := baseMfd) (N := S3) (f := f) (x := p.1) (y := p.2)
        bf S3.frame base_reg (hf p) i).symm

lemma fromBase_sub (d e : (Base → ℂ) →ₗ[ℝ] (Base → ℂ)) (f : Y) :
    fromBase (d - e) f = fromBase d f - fromBase e f := rfl

lemma fromBase_scale (a : Scalar) (d : (Base → ℂ) →ₗ[ℝ] (Base → ℂ)) :
    ⇑(fromBase (a • d)) = fun f => (fun p : Point => (a p.1 : ℂ)) * fromBase d f :=
  funext fun f => funext fun p => @Complex.real_smul (a p.1) (fromBase d f p)

lemma BaseFirst.first {d} (hd : BaseFirst d) : First (fromBase d) := by
  induction hd with
  | partials i => exact .gen (i.castAdd 3) fun _ hf => fromBase_baseDir hf i
  | sub _ _ ihd ihe => exact ihd.sub ihe
  | scale ha _ ih =>
    rw [fromBase_scale]
    exact .scale ((ha.comp fst_cd).postcomp Complex.ofRealCLM.contDiff) ih

lemma first_op (i : Option Dir) : First (op i) :=
  match i with
  | some .d => BaseFirst.D.first
  | some .n => BaseFirst.N.first
  | some .p => first_eth
  | some .q => first_bareth
  | none => first_ez

variable (i : Option Dir)

lemma op_const (c : ℂ) : op i (fun _ => c) = 0 :=
  (first_op i).const c

lemma op_mul {g : Y} (hf : Ck 1 f) (hg : Ck 1 g) :
    op i (f * g) = op i f * g + f * op i g :=
  (first_op i).mul hf hg

lemma op_comp {n : ℕ} {φ : Point → V n} (hφ : Ck 1 φ)
    {f : V n → ℂ} (hf : ∀ p, ContDiffAt ℝ 1 f (φ p)) (p : Point) :
    op i (f ∘ φ) p = ∑ j, op i (fun x => (φ x j : ℂ)) p *
      fderiv ℝ f (φ p) (Pi.single j 1) :=
  (first_op i).comp hφ hf p

lemma op_base (f : Base → ℂ) :
    op i (fun p => f p.1) =
      match i with
      | some .d => fun p => D f p.1
      | some .n => fun p => N f p.1
      | _ => 0 := by
  funext p
  have z := congrFun (op_const i (f p.1)) p
  match i with
  | some .d | some .n => rfl
  | some .p | some .q | none => exact z

lemma op_ang (f : Sky) :
    op i (fun p => f p.2) =
      match i with
      | some .p => fun p => eth f p.2
      | some .q => fun p => bareth f p.2
      | none => fun p => ez f p.2
      | _ => 0 := by
  funext p
  have z := congrFun (op_const i (f p.2)) p
  match i with
  | some .d | some .n => exact z
  | some .p | some .q | none => rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Ang
