module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Taylor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Play.RayBorel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# Polar blow-up calculus

For the polar solvers (V K3, K4). The functions of interest are smooth
after polar blow-up about the spatial origin, or of the same kind with
poles and logs. We set up some elementary calculus here, including
a filtration in which peeling off the leading homogeneous piece is the
same as taking a trace on an open subset of a hyperplane.

All constructions in these solvers use the same parameter space:
two auxiliary variables (one for time, one for a gluing argument).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Solve

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Asymptotics
open scoped Topology ContDiff FastInstances FastInstances.Normed

abbrev T := ℝ × ℝ
abbrev X := T × V 3
abbrev Cyl := ℝ × X

def Off (x : X) : Prop := x.2 ≠ 0
def r (x : X) : ℝ := rad x.2
def sc (s : ℝ) (x : X) : X := (x.1, s • x.2)
def ang (x : X) : X := sc (r x)⁻¹ x

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {s : ℝ} {n m : ℤ}

lemma Off.pos (hx : Off x) : 0 < r x := rad_pos_iff.mpr hx
lemma Off.ev (hx : Off x) : ∀ᶠ y in 𝓝 x, Off y := continuous_snd.continuousAt.eventually_ne hx

lemma Off.of_unit (hx : r x = 1) : Off x := rad_pos_iff.mp (hx.symm ▸ zero_lt_one : 0 < r x)

lemma sc_sc (a b : ℝ) (y : X) : sc a (sc b y) = sc (a*b) y := by simp [sc, smul_smul]

@[simp] lemma sc_one (y : X) : sc 1 y = y := by simp [sc]

lemma r_sc (hs : 0 < s) (y : X) : r (sc s y) = s * r y := by
  simp [r, sc, rad_smul, abs_of_pos hs]

lemma Off.sc (hx : Off x) (hs : 0 < s) : Off (sc s x) := smul_ne_zero hs.ne' hx

@[simp] lemma sc_ang (y : X) : sc (r y) (ang y) = y := by
  change (y.1, rad y.2 • dir y.2) = y
  simp

lemma ang_sc (hs : 0 < s) (y : X) : ang (sc s y) = ang y := by
  unfold ang
  rw [r_sc hs, sc_sc, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]

lemma Off.unit (hx : Off x) : r (ang x) = 1 := rad_dir hx
lemma Off.ang (hx : Off x) : Off (ang x) := Off.of_unit hx.unit

lemma continuous_r : Continuous r := continuous_rad.comp continuous_snd

lemma Off.cdr (hx : Off x) : ContDiffAt ℝ ∞ r x :=
  (contDiffAt_rad hx).comp x contDiffAt_snd

lemma Off.cdang (hx : Off x) : ContDiffAt ℝ ∞ Solve.ang x :=
  contDiffAt_fst.prodMk ((hx.cdr.inv hx.pos.ne').smul contDiffAt_snd)

lemma cd_sc : ContDiff ℝ ∞ (fun z : Cyl ↦ sc z.1 z.2) :=
  contDiff_snd.fst.prodMk (contDiff_fst.smul contDiff_snd.snd)

def scL (a : ℝ) : X →L[ℝ] X :=
  (ContinuousLinearMap.fst ℝ T (V 3)).prod (a • ContinuousLinearMap.snd ℝ T (V 3))

/-! ## The module of off-axis fields -/

def offModule (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (X → E) where
  carrier := {f | (∀ x, ¬ Off x → f x = 0) ∧ ∀ x, Off x → ContDiffAt ℝ ∞ f x}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ contDiffAt_const⟩
  add_mem' hf hg := ⟨fun x hx ↦ by rw [Pi.add_apply, hf.1 x hx, hg.1 x hx, add_zero],
    fun x hx ↦ (hf.2 x hx).add (hg.2 x hx)⟩
  smul_mem' c _ hf := ⟨fun x hx ↦ by rw [Pi.smul_apply, hf.1 x hx, smul_zero],
    fun x hx ↦ (hf.2 x hx).const_smul c⟩

/-- Smooth fields off axis (with value junked on axis). -/
def Fn (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ↥(offModule E)

namespace Fn

instance : AddCommGroup (Fn E) := inferInstanceAs (AddCommGroup (offModule E))

instance : Module ℝ (Fn E) := inferInstanceAs (Module ℝ (offModule E))

def run (f : Fn E) : X → E := f.1

instance : CoeFun (Fn E) (fun _ ↦ X → E) := ⟨run⟩

lemma cd (f : Fn E) (hx : Off x) : ContDiffAt ℝ ∞ f x := f.2.2 x hx

lemma diff (f : Fn E) (hx : Off x) : DifferentiableAt ℝ f x :=
  (f.cd hx).differentiableAt (by simp)

lemma axis (f : Fn E) (hx : ¬ Off x) : f x = 0 := f.2.1 x hx

@[ext] lemma ext {f g : Fn E} (h : ∀ x, Off x → f x = g x) : f = g := by
  refine Subtype.ext (funext fun x ↦ ?_)
  by_cases hx : Off x
  · exact h x hx
  · exact (f.axis hx).trans (g.axis hx).symm

variable (f g : Fn E) (x : X)

@[simp] lemma zero_apply : (0 : Fn E) x = 0 := rfl
@[simp] lemma add_apply : (f + g) x = f x + g x := rfl
@[simp] lemma neg_apply : (-f) x = -f x := rfl
@[simp] lemma sub_apply : (f - g) x = f x - g x := rfl
@[simp] lemma smul_apply (c : ℝ) : (c • f) x = c • f x := rfl

def eval (x : X) : Fn E →ₗ[ℝ] E := ⟨⟨fun f ↦ f x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp] lemma sum_apply {ι : Type*} (u : Finset ι) (h : ι → Fn E) :
    (∑ i ∈ u, h i) x = ∑ i ∈ u, h i x := map_sum (eval x) h u

end Fn

open Classical in
def field (f : X → E) (h : ∀ x, Off x → ContDiffAt ℝ ∞ f x) : Fn E :=
  ⟨fun x ↦ if Off x then f x else 0,
    fun _ hx ↦ ite_eq_right hx,
    fun x hx ↦ (h x hx).congr_of_eventuallyEq (hx.ev.mono fun _ hy ↦ ite_eq_left hy)⟩

lemma field_apply {f : X → E} {h} (hx : Off x) : field f h x = f x := ite_eq_left hx

def D (v : X) : Fn E →ₗ[ℝ] Fn E where
  toFun f := field (fun x ↦ fderiv ℝ f x v)
    (fun _ hx ↦ ((f.cd hx).fderiv_right (by simp)).clm_apply contDiffAt_const)
  map_add' f g := Fn.ext fun x hx ↦ by
    simp only [Fn.add_apply, field_apply hx]
    change fderiv ℝ ((f : X → E) + (g : X → E)) x v = _
    rw [fderiv_add (f.diff hx) (g.diff hx)]
    rfl
  map_smul' c f := Fn.ext fun x hx ↦ by
    simp only [Fn.smul_apply, RingHom.id_apply, field_apply hx]
    change fderiv ℝ (c • (f : X → E)) x v = _
    rw [fderiv_const_smul (f.diff hx)]
    rfl

lemma D_apply (v : X) (f : Fn E) (hx : Off x) :
    D v f x = fderiv ℝ f x v := by simp [D, field_apply hx]

def bilin (B : E →L[ℝ] F →L[ℝ] G) (f : Fn E) : Fn F →ₗ[ℝ] Fn G where
  toFun g := ⟨fun x ↦ B (f x) (g x),
    fun _ hx ↦ by simp [g.axis hx],
    fun x hx ↦ (B.contDiff.contDiffAt.comp x (f.cd hx)).clm_apply (g.cd hx)⟩
  map_add' _ _ := Fn.ext fun _ _ ↦ map_add _ _ _
  map_smul' _ _ := Fn.ext fun _ _ ↦ map_smul _ _ _

@[simp] lemma bilin_apply (B : E →L[ℝ] F →L[ℝ] G) (f : Fn E) (g : Fn F) (x : X) :
    bilin B f g x = B (f x) (g x) := rfl

def times (f : Fn ℝ) : Fn E →ₗ[ℝ] Fn E := bilin (ContinuousLinearMap.lsmul ℝ ℝ) f

@[simp] lemma times_apply (f : Fn ℝ) (g : Fn E) (x : X) :
    times f g x = f x • g x := rfl

lemma D_times (v : X) (f : Fn ℝ) (g : Fn E) :
    D v (times f g) = times f (D v g) + times (D v f) g :=
  Fn.ext fun x hx ↦ by
    simp only [Fn.add_apply, times_apply, D_apply _ _ hx]
    change fderiv ℝ (fun y ↦ f y • g y) x v = _
    rw [fderiv_fun_smul (f.diff hx) (g.diff hx)]
    rfl

def push (L : E →L[ℝ] F) : Fn E →ₗ[ℝ] Fn F where
  toFun f := ⟨fun x ↦ L (f x), fun _ hx ↦ by simp [f.axis hx],
    fun x hx ↦ L.contDiff.contDiffAt.comp x (f.cd hx)⟩
  map_add' _ _ := Fn.ext fun _ _ ↦ map_add L _ _
  map_smul' _ _ := Fn.ext fun _ _ ↦ map_smul L _ _

@[simp] lemma push_apply (L : E →L[ℝ] F) (f : Fn E) (x : X) :
    push L f x = L (f x) := rfl

variable {f g : Fn E}

/-! ## Cartesian smoothness -/

def Cart (f : Fn E) : Prop := ∃ a : X → E, ContDiff ℝ ∞ a ∧ ∀ x, Off x → f x = a x

lemma Cart.zero : Cart (0 : Fn E) := ⟨fun _ ↦ 0, contDiff_const, fun _ _ ↦ rfl⟩

lemma Cart.add (hf : Cart f) (hg : Cart g) : Cart (f+g) := by
  obtain ⟨a, ca, ha⟩ := hf
  obtain ⟨b, cb, hb⟩ := hg
  exact ⟨a + b, ca.add cb, fun _ hx ↦ congrArg₂ _ (ha _ hx) (hb _ hx)⟩

lemma Cart.neg (hf : Cart f) : Cart (-f) := by
  obtain ⟨a, ca, ha⟩ := hf
  exact ⟨-a, ca.neg, fun _ hx ↦ congrArg Neg.neg (ha _ hx)⟩

lemma Cart.sub (hf : Cart f) (hg : Cart g) : Cart (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

lemma Cart.bilin {g : Fn F} (hf : Cart f) (hg : Cart g)
    (B : E →L[ℝ] F →L[ℝ] G) : Cart (bilin B f g) := by
  obtain ⟨a, ca, ha⟩ := hf
  obtain ⟨b, cb, hb⟩ := hg
  exact ⟨fun x ↦ B (a x) (b x), (B.contDiff.comp ca).clm_apply cb,
    fun x hx ↦ by rw [bilin_apply, ha x hx, hb x hx]⟩

lemma Cart.times {a : Fn ℝ} (ha : Cart a) (hf : Cart f) : Cart (times a f) :=
  ha.bilin hf _

lemma Cart.push (hf : Cart f) (L : E →L[ℝ] F) : Cart (push L f) := by
  obtain ⟨a, ca, ha⟩ := hf
  exact ⟨fun x ↦ L (a x), L.contDiff.comp ca, fun _ hx ↦ congrArg L (ha _ hx)⟩

lemma Cart.der (hf : Cart f) (v : X) : Cart (D v f) := by
  obtain ⟨a, ca, ha⟩ := hf
  refine ⟨_, (ca.fderiv_right (by simp)).clm_apply (contDiff_const (c := v)), fun x hx ↦ ?_⟩
  have he : f.run =ᶠ[𝓝 x] a := hx.ev.mono fun _ ↦ ha _
  rw [D_apply _ _ hx, he.fderiv_eq]

lemma Cart.sum {ι : Type*} {u : Finset ι} {b : ι → Fn E}
    (h : ∀ i ∈ u, Cart (b i)) : Cart (∑ i ∈ u, b i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ Cart.add) Cart.zero h

/-! ## Filtration -/

/-- Smooth of weight `n` on the polar blow-up. -/
def Bl (n : ℤ) (f : Fn E) : Prop :=
  ∃ a : Cyl → E,
    (∀ z, Off z.2 → ContDiffAt ℝ ∞ a z) ∧
    ∀ s, 0 < s → ∀ x, Off x → f (sc s x) = s^n • a (s,x)

lemma Bl.zero : Bl n (0 : Fn E) :=
  ⟨fun _ ↦ 0, fun _ _ ↦ contDiffAt_const, fun _ _ _ _ ↦ (smul_zero _).symm⟩

lemma Bl.add (hf : Bl n f) (hg : Bl n g) : Bl n (f+g) := by
  obtain ⟨a, ca, ha⟩ := hf
  obtain ⟨b, cb, hb⟩ := hg
  exact ⟨fun z ↦ a z + b z, fun _ hz ↦ (ca _ hz).add (cb _ hz), fun s hs x hx ↦ by
    rw [Fn.add_apply, ha s hs x hx, hb s hs x hx, smul_add]⟩

lemma Bl.neg (hf : Bl n f) : Bl n (-f) := by
  obtain ⟨a, ca, ha⟩ := hf
  exact ⟨fun z ↦ -a z, fun _ hz ↦ (ca _ hz).neg, fun s hs x hx ↦ by
    rw [Fn.neg_apply, ha s hs x hx, smul_neg]⟩

lemma Bl.sub (hf : Bl n f) (hg : Bl n g) : Bl n (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

lemma Bl.bilin {g : Fn F} (hf : Bl n f) (hg : Bl m g)
    (B : E →L[ℝ] F →L[ℝ] G) : Bl (n+m) (bilin B f g) := by
  obtain ⟨a, ca, ha⟩ := hf
  obtain ⟨b, cb, hb⟩ := hg
  exact ⟨fun z ↦ B (a z) (b z),
    fun z hz ↦ (B.contDiff.contDiffAt.comp z (ca z hz)).clm_apply (cb z hz),
    fun s hs x hx ↦ by
      rw [bilin_apply, ha s hs x hx, hb s hs x hx, map_smul B, smul_apply,
        map_smul, smul_smul, zpow_add₀ hs.ne']⟩

lemma Bl.times {a : Fn ℝ} (ha : Bl n a) (hf : Bl m f) : Bl (n+m) (times a f) :=
  ha.bilin hf _

lemma Bl.push (hf : Bl n f) (L : E →L[ℝ] F) : Bl n (push L f) := by
  obtain ⟨a, ca, ha⟩ := hf
  exact ⟨fun z ↦ L (a z), fun z hz ↦ L.contDiff.contDiffAt.comp z (ca z hz),
    fun s hs x hx ↦ by rw [push_apply, ha s hs x hx, map_smul]⟩

lemma Bl.smul (hf : Bl n f) (c : ℝ) : Bl n (c • f) :=
  hf.push (c • ContinuousLinearMap.id ℝ E)

lemma Bl.sum {ι : Type*} {u : Finset ι} {b : ι → Fn E}
    (h : ∀ i ∈ u, Bl n (b i)) : Bl n (∑ i ∈ u, b i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ Bl.add) Bl.zero h

lemma Bl.mono (hf : Bl n f) (h : m ≤ n) : Bl m f := by
  obtain ⟨a, ca, ha⟩ := hf
  refine ⟨fun z ↦ z.1^(n-m).toNat • a z, fun _ hz ↦ (contDiffAt_fst.pow _).smul (ca _ hz),
    fun s hs x hx ↦ ?_⟩
  dsimp
  rw [ha s hs x hx, smul_smul, ← zpow_natCast, ← zpow_add₀ hs.ne']
  rw [show m + ((n-m).toNat : ℤ) = n by omega]

lemma Cart.bl (hf : Cart f) : Bl 0 f := by
  obtain ⟨a, ca, ha⟩ := hf
  exact ⟨_, fun _ _ ↦ (ca.comp cd_sc).contDiffAt, fun _ hs _ hx ↦ by
    rw [ha _ (hx.sc hs), zpow_zero, one_smul]; rfl⟩

/-- Homogeneous fields. -/
def Hom (n : ℤ) (f : Fn E) : Prop :=
  ∀ s, 0 < s → ∀ x, Off x → f (sc s x) = s^n • f x

lemma Hom.bl (hf : Hom n f) : Bl n f :=
  ⟨fun z ↦ f z.2, fun z hz ↦ (f.cd hz).comp z contDiffAt_snd, hf⟩

lemma Off.cdpow (hx : Off x) (j : ℤ) : ContDiffAt ℝ ∞ (fun y ↦ r y ^ j) x := by
  cases j with
  | ofNat k => exact hx.cdr.pow k
  | negSucc k => exact (hx.cdr.pow (k+1)).inv (pow_ne_zero _ hx.pos.ne')

def rp (n : ℤ) : Fn ℝ :=
  field (fun x ↦ r x ^ n) fun _ hx ↦ hx.cdpow n

lemma rp_apply (hx : Off x) : rp n x = r x ^ n := by simp [rp, field_apply hx]

lemma hom_rp : Hom n (rp n) :=
  fun s hs x hx ↦ by rw [rp_apply (hx.sc hs), rp_apply hx, r_sc hs, mul_zpow, smul_eq_mul]

/-! ## Differentiation -/

def Dir (m : ℤ) (v : X) : Prop := ∀ s : ℝ, 0 < s → sc s v = s^m • v
lemma Dir.spatial (v : V 3) : Dir 1 (0,v) := fun _ _ ↦ by simp [sc]
lemma Dir.param (v : T) : Dir 0 (v,0) := fun _ _ ↦ by simp [sc]

lemma der_sc {v : X} (hv : Dir m v) (hs : 0 < s) (hx : Off x)
    {a : X → E} (ha : DifferentiableAt ℝ a x) {c : E}
    (e : ∀ y, Off y → f (sc s y) = s^n • a y + c) :
    D v f (sc s x) = s^(n-m) • fderiv ℝ a x v := by
  have he : f.run ∘ scL s =ᶠ[𝓝 x] (fun y ↦ s^n • a y + c) := hx.ev.mono fun _ ↦ e _
  have hd : HasFDerivAt (fun y ↦ s^n • a y + c) (s^n • fderiv ℝ a x) x :=
    (ha.hasFDerivAt.const_smul _).add_const _
  have hf : DifferentiableAt ℝ f (scL s x) := f.diff (hx.sc hs)
  have d := congrArg (fun b : X →L[ℝ] E ↦ b v)
    ((hf.hasFDerivAt.comp x (scL s).hasFDerivAt).unique (hd.congr_of_eventuallyEq he))
  change fderiv ℝ f (sc s x) (sc s v) = s^n • fderiv ℝ a x v at d
  rw [hv s hs, map_smul] at d
  apply smul_right_injective E (zpow_ne_zero m hs.ne')
  dsimp only
  rw [D_apply _ _ (hx.sc hs), d, smul_smul, ← zpow_add₀ hs.ne', show m + (n-m) = n by omega]

lemma Hom.der (hf : Hom n f) {v : X} (hv : Dir m v) : Hom (n-m) (D v f) := by
  intro s hs x hx
  rw [D_apply _ _ hx]
  exact der_sc hv hs hx (f.diff hx) (c := 0)
    fun _ hy ↦ by rw [add_zero, hf s hs _ hy]

lemma cd_cylDer {a : Cyl → E} {z : Cyl} (ha : ContDiffAt ℝ ∞ a z) (v : X) :
    ContDiffAt ℝ ∞ (fun w ↦ fderiv ℝ (fun y ↦ a (w.1,y)) w.2 v) z := by
  refine (ContDiffAt.fderiv ?_ contDiffAt_snd (show ∞ + 1 ≤ ∞ by simp)).clm_apply
    contDiffAt_const
  exact ha.comp (z,z.2) (f := fun w : Cyl × X ↦ (w.1.1, w.2))
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

lemma Bl.der (hf : Bl n f) {v : X} (hv : Dir m v) : Bl (n-m) (D v f) := by
  obtain ⟨a, ca, ha⟩ := hf
  refine ⟨fun z ↦ fderiv ℝ (fun y ↦ a (z.1,y)) z.2 v, fun z hz ↦ ?_, fun s hs x hx ↦ ?_⟩
  · exact cd_cylDer (ca z hz) v
  · exact der_sc hv hs hx
      (((ca (s,x) hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
      (c := 0) fun _ hy ↦ by rw [add_zero, ha s hs _ hy]

lemma D_add (v w : X) : D (v+w) f = D v f + D w f :=
  Fn.ext fun _ hx ↦ by rw [Fn.add_apply, D_apply _ _ hx, D_apply _ _ hx, D_apply _ _ hx, map_add]

lemma Bl.der_any (hf : Bl n f) (v : X) : Bl (n-1) (D v f) := by
  rw [show v = (v.1,0) + (0,v.2) from by simp, D_add]
  exact ((hf.der (.param _)).mono (by omega)).add (hf.der (.spatial _))

lemma bl_radial {a : Cyl → E} (ca : ∀ z, Off z.2 → ContDiffAt ℝ ∞ a z)
    (h : ∀ x, Off x → f x = r x ^ n • a (r x, ang x)) :
    Bl n f := by
  refine ⟨fun z ↦ r z.2 ^ n • a (z.1 * r z.2, ang z.2), fun z hz ↦ ?_, ?_⟩
  · exact ((hz.cdpow n).comp z contDiffAt_snd).smul
      ((ca _ hz.ang).comp z ((contDiffAt_fst.mul (hz.cdr.comp z contDiffAt_snd)).prodMk
        (hz.cdang.comp z contDiffAt_snd)))
  · intro s hs x hx
    dsimp
    rw [h _ (hx.sc hs), r_sc hs, ang_sc hs, mul_zpow, smul_smul]

lemma mk_radial (j : ℤ) {a : Cyl → E} (ca : ∀ z, Off z.2 → ContDiffAt ℝ ∞ a z) :
    ∃ g : Fn E, Bl j g ∧ ∀ x, Off x → g x = r x ^ j • a (r x, ang x) := by
  let g := field (fun x ↦ r x ^ j • a (r x, ang x))
    (fun x hx ↦ (hx.cdpow j).smul ((ca _ hx.ang).comp x (hx.cdr.prodMk hx.cdang)))
  have h : ∀ x, Off x → g x = r x ^ j • a (r x, ang x) :=
    fun _ hx ↦ by simp [g, field_apply hx]
  exact ⟨g, bl_radial ca h, h⟩

lemma cart_cut {δ : ℝ} (hδ : 0 < δ) (hf : ∀ x, Off x → r x < δ → f x = 0) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : Off x
  · exact f.cd hx
  have hr : r x = 0 := rad_eq_zero.mpr (not_not.mp hx)
  refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_r.continuousAt.eventually (gt_mem_nhds (hr.trans_lt hδ))] with y hy
  by_cases ho : Off y
  · exact hf _ ho hy
  · exact f.axis ho

lemma Cart.of_smooth (hf : ContDiff ℝ ∞ f) : Cart f := ⟨f, hf, fun _ _ ↦ rfl⟩

/-! ## Rays -/

abbrev Rate (n : ℤ) (h : ℝ → E) : Prop := h =O[𝓝[>] 0] (· ^ n)

lemma rt : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

lemma rt_mul (hs : 0 < s) : Tendsto (fun t ↦ t*s) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using rt.mul_const s,
    mem_of_superset self_mem_nhdsWithin (fun _ ha ↦ mul_pos ha hs)⟩

namespace Rate

variable {h h' : ℝ → E}

omit [NormedSpace ℝ E] in
lemma congr (hh : Rate n h) (e : ∀ s, 0 < s → h s = h' s) : Rate n h' :=
  hh.congr' (mem_of_superset self_mem_nhdsWithin e) .rfl

omit [NormedSpace ℝ E] in
lemma mono (hh : Rate n h) (hle : m ≤ n) : Rate m h :=
  hh.trans (IsBigO.of_bound 1 (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with s (hs : 0 < s) (hs' : s < 1)
    rw [one_mul, Real.norm_of_nonneg (zpow_pos hs _).le, Real.norm_of_nonneg (zpow_pos hs _).le]
    exact zpow_le_zpow_right_of_le_one₀ hs hs'.le hle))

omit [NormedSpace ℝ E] in
lemma limit (hh : Rate n h) (hn : 0 < n) : Tendsto h (𝓝[>] 0) (𝓝 0) := by
  apply (hh.mono (show 1 ≤ n by omega)).trans_tendsto
  simp only [zpow_one]
  exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

lemma combine {k : ℝ → ℝ} (hk : Rate m k) (hh : Rate n h) :
    Rate (m+n) (fun s ↦ k s • h s) := by
  refine (hk.smul hh).congr' .rfl ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [smul_eq_mul, zpow_add₀ hs.ne']

lemma shift (hh : Rate n h) (m : ℤ) :
    Rate (m+n) (fun s ↦ s^m • h s) :=
  combine (isBigO_refl _ _) hh

omit [NormedSpace ℝ E] in
lemma of_limit {c : E} (hh : Tendsto h (𝓝[>] 0) (𝓝 c)) : Rate 0 h := by
  simpa only [Rate, zpow_zero] using hh.isBigO_one ℝ

omit [NormedSpace ℝ E] in
lemma comp_mul (hh : Rate n h) (hs : 0 < s) : Rate n (fun t ↦ h (t*s)) := by
  refine (hh.comp_tendsto (rt_mul hs)).trans (IsBigO.of_bound ‖s^n‖ (Eventually.of_forall ?_))
  intro t
  change ‖(t*s)^n‖ ≤ _
  rw [mul_zpow, norm_mul, mul_comm]

end Rate

lemma Bl.rate (hf : Bl n f) (hx : Off x) : Rate n (fun s ↦ f (sc s x)) := by
  obtain ⟨a, ca, ha⟩ := hf
  have hl : Tendsto (fun s ↦ a (s,x)) (𝓝[>] 0) (𝓝 (a (0,x))) :=
    (ca (0,x) hx).continuousAt.tendsto.comp (rt.prodMk_nhds tendsto_const_nhds)
  simpa using (((Rate.of_limit hl).shift n).congr (fun _ hs ↦ (ha _ hs x hx).symm))

lemma Hom.rate_zero (hf : Hom n f) (hx : Off x) (h : Rate (n+1) (fun s ↦ f (sc s x))) :
    f x = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    ((h.shift (-n)).limit (by omega))
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [hf s hs x hx, zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ hs.ne')]

lemma Hom.zero_of_bl (hf : Hom n f) (h : Bl (n+1) f) : f = 0 :=
  Fn.ext fun _ hx ↦ hf.rate_zero hx (h.rate hx)

/-! ## Peeling and improvement -/

-- Also handle charts smooth on the axis (flag `p`).

private structure Chart (p : Prop) (n : ℤ) (f : Fn E) (a : Cyl → E) : Prop where
  sm (z) : Off z.2 ∨ p → ContDiffAt ℝ ∞ a z
  rep : ∀ s, 0 < s → ∀ x, Off x → f (sc s x) = s^n • a (s,x)

variable {p : Prop} {a : Cyl → E}

private lemma Chart.bl (h : Chart p n f a) : Bl n f :=
  ⟨a, fun _ hz ↦ h.sm _ (.inl hz), h.rep⟩

private lemma Bl.chart (h : Bl n f) : ∃ a, Chart False n f a := by
  obtain ⟨b, cb, hb⟩ := h
  exact ⟨b, fun _ hz ↦ cb _ (hz.resolve_right id), hb⟩

private lemma Chart.limit (h : Chart p n f a) (hx : Off x) :
    Tendsto (fun s ↦ s^(-n) • f (sc s x)) (𝓝[>] 0) (𝓝 (a (0,x))) := by
  apply Tendsto.congr' _
    ((h.sm (0,x) (.inl hx)).continuousAt.tendsto.comp (rt.prodMk_nhds tendsto_const_nhds))
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [h.rep _ hs x hx, zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ hs.ne')]
  rfl

private lemma Chart.gain [CompleteSpace E] (h : Chart p n f a)
    (hz : ∀ x, Off x → a (0,x) = 0) :
    ∃ b, Chart p (n+1) f b := by
  have seg (z : Cyl) (ho : Off z.2 ∨ p) :
      ∀ w ∈ segment ℝ z (0,z.2), ContDiffAt ℝ ∞ a w := by
    rintro _ ⟨u,v,_,_,e,rfl⟩
    apply h.sm
    simpa [← add_smul, e]
  refine ⟨fun z ↦ chord a (z,(0,z.2)) (1,0), fun z ho ↦ ?_, fun s hs x hx ↦ ?_⟩
  · have hc : ContDiffAt ℝ ∞ (chord a) (z,(0,z.2)) :=
      contDiffAt_chord (by simpa using seg z ho) (by simp)
    exact (hc.comp z (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).clm_apply
      contDiffAt_const
  · have hc := chord_apply_sub fun w hw ↦
      (seg (s,x) (.inl hx) w hw).of_le (by simp)
    change chord a ((s,x),(0,x)) ((s,x)-(0,x)) = _ at hc
    rw [show (s,x)-(0,x) = s • ((1,0) : Cyl) by simp,
        map_smul, hz x hx, sub_zero] at hc
    rw [h.rep _ hs x hx, ← hc, smul_smul, zpow_add₀ hs.ne', zpow_one]

section

variable [CompleteSpace E]

private lemma Chart.improve (h : Chart p n f a) (hn : n ≤ m)
    (hr : ∀ x, Off x → Rate m (fun s ↦ f (sc s x))) : ∃ b, Chart p m f b := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = n+j := ⟨(m-n).toNat, by omega⟩
  induction j with
  | zero => simpa using (show ∃ b, Chart p n f b from ⟨a,h⟩)
  | succ j ih =>
    obtain ⟨_,hb⟩ := ih (by omega) (fun x hx ↦ (hr x hx).mono (by omega))
    rw [Nat.cast_succ, ← add_assoc]
    exact hb.gain fun x hx ↦ tendsto_nhds_unique (hb.limit hx)
      (((hr x hx).shift _).limit (by omega))

lemma Bl.improve (hf : Bl n f) (hr : ∀ x, Off x → Rate m (fun s ↦ f (sc s x))) :
    Bl m f := by
  rcases le_total m n with h | h
  · exact hf.mono h
  · obtain ⟨_,ha⟩ := hf.chart
    obtain ⟨_,hb⟩ := ha.improve h hr
    exact hb.bl

lemma Bl.improve_unit (hf : Bl n f) (hr : ∀ x, r x = 1 → Rate m (fun s ↦ f (sc s x))) :
    Bl m f :=
  hf.improve fun x hx ↦ ((hr _ hx.unit).comp_mul hx.pos).congr (by
    intro s _
    rw [← sc_sc, sc_ang])

private lemma Chart.peel (h : Chart p n f a) :
    ∃ g, Hom n g ∧ Bl (n+1) (f-g) ∧ (p → Cart g) := by
  let b := fun x ↦ a (0,x)
  have cb : ∀ x, Off x ∨ p → ContDiffAt ℝ ∞ b x :=
    fun x hx ↦ (h.sm (0,x) hx).comp x (contDiffAt_const.prodMk contDiffAt_id)
  let g := field b (fun x hx ↦ cb x (.inl hx))
  have hg : ∀ x, Off x → g x = a (0,x) := fun x hx ↦ by simp [g, b, field_apply hx]
  have hh : Hom n g := by
    intro s hs x hx
    rw [hg _ (hx.sc hs), hg x hx]
    apply tendsto_nhds_unique_of_eventuallyEq (h.limit (hx.sc hs))
      (((h.limit hx).comp (rt_mul hs)).const_smul (s^n))
    refine Eventually.of_forall fun t ↦ ?_
    dsimp
    rw [sc_sc, mul_zpow, smul_smul, mul_comm (t^(-n)), ← mul_assoc, zpow_neg s,
      mul_inv_cancel₀ (zpow_ne_zero _ hs.ne'), one_mul]
  refine ⟨g, hh, ?_, fun hp ↦ ⟨b, contDiff_iff_contDiffAt.mpr
    (fun x ↦ cb x (.inr hp)), hg⟩⟩
  have hc : Chart p n (f-g) (fun z ↦ a z - b z.2) :=
    ⟨fun z hz ↦ (h.sm z hz).sub ((cb _ hz).comp z contDiffAt_snd), fun s hs x hx ↦ by
      rw [Fn.sub_apply, h.rep s hs x hx, hh s hs x hx, hg x hx, ← smul_sub]⟩
  obtain ⟨_,hd⟩ := hc.gain fun _ _ ↦ sub_self _
  exact hd.bl

lemma Bl.peel (hf : Bl n f) : ∃ g, Hom n g ∧ Bl (n+1) (f-g) := by
  obtain ⟨_,h⟩ := hf.chart
  obtain ⟨g,hh,hb,_⟩ := h.peel
  exact ⟨g,hh,hb⟩

lemma Cart.peel (hc : Cart f) (hf : Bl n f) (hn : 0 ≤ n) :
    ∃ g, Hom n g ∧ Bl (n+1) (f-g) ∧ Cart g := by
  obtain ⟨b, cb, hb⟩ := hc
  have h : Chart True 0 f (fun z ↦ b (sc z.1 z.2)) :=
    ⟨fun _ _ ↦ (cb.comp cd_sc).contDiffAt,
      fun s hs x hx ↦ by rw [hb _ (hx.sc hs), zpow_zero, one_smul]⟩
  obtain ⟨_,hd⟩ := h.improve hn (fun _ ↦ hf.rate)
  simpa using hd.peel

end

/-! ## Rapidity (flatness at the axis) -/

def Rapid (f : Fn E) : Prop := ∀ n, Bl n f

lemma Rapid.zero : Rapid (0 : Fn E) := fun _ ↦ Bl.zero
lemma Rapid.add (hf : Rapid f) (hg : Rapid g) : Rapid (f+g) :=
  fun n ↦ (hf n).add (hg n)
lemma Rapid.neg (hf : Rapid f) : Rapid (-f) := fun n ↦ (hf n).neg
lemma Rapid.sub (hf : Rapid f) (hg : Rapid g) : Rapid (f-g) :=
  fun n ↦ (hf n).sub (hg n)
lemma Rapid.smul (hf : Rapid f) (c : ℝ) : Rapid (c • f) := fun n ↦ (hf n).smul c

lemma Rapid.sum {ι : Type*} {u : Finset ι} {b : ι → Fn E}
    (h : ∀ i ∈ u, Rapid (b i)) : Rapid (∑ i ∈ u, b i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ Rapid.add) Rapid.zero h

lemma Rapid.bilin {a : Fn E} {g : Fn F} (hg : Rapid g) (ha : Bl n a)
    (B : E →L[ℝ] F →L[ℝ] G) : Rapid (bilin B a g) :=
  fun j ↦ (ha.bilin (hg (j-n)) B).mono (by omega)

lemma Rapid.times (hf : Rapid f) {a : Fn ℝ} (ha : Bl n a) : Rapid (times a f) :=
  hf.bilin ha _

lemma Rapid.der (hf : Rapid f) (v : X) : Rapid (D v f) :=
  fun n ↦ ((hf (n+1)).der_any v).mono (by omega)

lemma Rapid.cut {δ : ℝ} [CompleteSpace E] (hδ : 0 < δ)
    (hf : ∀ x, Off x → r x < δ → f x = 0) : Rapid f := by
  refine fun n ↦ (Cart.of_smooth (cart_cut hδ hf)).bl.improve_unit fun x hx ↦
    IsBigO.of_bound 0 ?_
  filter_upwards [self_mem_nhdsWithin, rt.eventually (gt_mem_nhds hδ)] with s hs hs'
  rw [hf _ ((Off.of_unit hx).sc hs) (by rw [r_sc hs, hx, mul_one]; exact hs'),
    norm_zero, zero_mul]

def Decay (f : Fn E) : Prop :=
  ∀ x, ¬ Off x → ∀ n : ℤ, f.run =O[𝓝 x] (fun y ↦ r y ^ n)

lemma axis_r (hx : ¬ Off x) : r x = 0 := rad_eq_zero.mpr (not_not.mp hx)

lemma Rapid.decay (hf : Rapid f) : Decay f := by
  intro x hx n
  obtain ⟨a, ca, ha⟩ := hf (n+1)
  have hb : ∀ᶠ y in 𝓝 x, ∀ d, rad d = 1 → ‖r y • a (r y, y.1, d)‖ < 1 := by
    refine (isCompact_rad_eq 1).eventually_forall_of_forall_eventually fun d hd ↦ ?_
    have co : ContinuousAt (fun z : X × V 3 ↦ ‖r z.1 • a (r z.1, z.1.1, z.2)‖) (x,d) :=
      ((continuous_r.comp continuous_fst).continuousAt.smul
        ((ca (r x, x.1, d) (Off.of_unit hd)).continuousAt.comp
          (f := fun z : X × V 3 ↦ (r z.1, z.1.1, z.2))
          (((continuous_r.comp continuous_fst).prodMk
            (continuous_fst.fst.prodMk continuous_snd)).continuousAt))).norm
    exact co.eventually (gt_mem_nhds (by simp [axis_r hx]))
  apply IsBigO.of_bound 1
  filter_upwards [hb] with y hy
  rw [one_mul]
  by_cases ho : Off y
  · have ha' := ha (r y) ho.pos _ ho.ang
    rw [sc_ang, zpow_add₀ ho.pos.ne', zpow_one, mul_smul] at ha'
    rw [ha', norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hy _ ho.unit).le
  rw [f.axis ho, norm_zero]
  exact norm_nonneg _

lemma Decay.der (hf : Decay f) (hx : ¬ Off x) :
    HasFDerivAt f (0 : X →L[ℝ] E) x := by
  rw [hasFDerivAt_iff_isLittleO]
  simp only [f.axis hx, zero_apply, sub_zero]
  refine (hf _ hx 2).trans_isLittleO ?_
  simp only [zpow_ofNat]
  have hr : Tendsto r (𝓝 x) (𝓝 0) := axis_r hx ▸ continuous_r.tendsto x
  refine ((isLittleO_pow_id one_lt_two).comp_tendsto hr).trans_isBigO ?_
  refine IsBigO.of_bound (Real.sqrt ↑(3 : ℕ)) (Eventually.of_forall fun y ↦ ?_)
  change ‖rad y.2‖ ≤ _
  rw [Real.norm_of_nonneg (rad_nonneg _)]
  refine (rad_le _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  simpa [show x.2 = 0 from not_not.mp hx] using (norm_snd_le (y-x))

lemma Decay.rate_unit (hf : Decay f) (hx : r x = 1) (n : ℤ) :
    Rate n (fun s ↦ f (sc s x)) := by
  have ht : Tendsto (fun s ↦ sc s x) (𝓝[>] 0) (𝓝 (sc 0 x)) :=
    (cd_sc.continuous.tendsto (0,x)).comp (rt.prodMk_nhds tendsto_const_nhds)
  refine ((hf (sc 0 x) (by simp [sc, Off]) n).comp_tendsto ht).congr' .rfl ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply, r_sc hs, hx, mul_one]

private lemma decay_smooth {P : Fn E → Prop} (hp : ∀ f, P f → Decay f)
    (hd : ∀ f, P f → ∀ v, P (D v f)) (hf : P f) : ContDiff ℝ ∞ f := by
  classical
  have diff (g) (hg : P g) : Differentiable ℝ g.run :=
    fun x ↦ if hx : Off x then g.diff hx else ((hp g hg).der hx).differentiableAt
  rw [contDiff_infty]
  intro k
  induction k generalizing f with
  | zero => simpa using (diff _ hf).continuous
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨diff _ hf, by simp, fun v ↦ ?_⟩
    refine (congrArg (ContDiff ℝ (k : ℕ∞ω)) (funext ?_)).mpr (ih (hd f hf v))
    intro x
    change fderiv ℝ f x v = _
    by_cases hx : Off x
    · exact (D_apply v f hx).symm
    · rw [((hp _ hf).der hx).fderiv, (D v f).axis hx]
      rfl

theorem decay_rapid [CompleteSpace E] {P : Fn E → Prop} (hp : ∀ f, P f → Decay f)
    (hd : ∀ f, P f → ∀ v, P (D v f)) (hf : P f) : Rapid f :=
  fun n ↦ (Cart.of_smooth (decay_smooth hp hd hf)).bl.improve_unit
    (fun _ hx ↦ (hp _ hf).rate_unit hx n)

theorem Rapid.smooth (hf : Rapid f) : ContDiff ℝ ∞ f :=
  decay_smooth (fun _ ↦ Rapid.decay) (fun _ ↦ Rapid.der) hf

/-! ## Logarithm -/

def logR : Fn ℝ :=
  field (fun x ↦ Real.log (r x)) fun _ hx ↦ hx.cdr.log hx.pos.ne'

def L : Fn E →ₗ[ℝ] Fn E := times logR

lemma L_apply (f : Fn E) (x : X) : L f x = logR x • f x := rfl

lemma logR_apply (x : X) : logR x = Real.log (r x) := by
  by_cases hx : Off x
  · simp [logR, field_apply hx]
  · rw [logR.axis hx, axis_r hx, Real.log_zero]

lemma logR_sc (hs : 0 < s) (hx : Off x) :
    logR (sc s x) = logR x + Real.log s := by
  rw [logR_apply, logR_apply, r_sc hs, Real.log_mul hs.ne' hx.pos.ne', add_comm]

lemma hom_der_logR {v : X} (hv : Dir m v) : Hom (-m) (D v logR) := by
  rw [← zero_sub]
  intro s hs x hx
  rw [D_apply _ _ hx]
  exact der_sc hv hs hx (logR.diff hx) (c := Real.log s)
    fun _ hy ↦ by rw [logR_sc hs hy, zpow_zero, one_smul]

lemma bl_der_logR (v : X) : Bl (-1) (D v logR) := by
  rw [show v = (v.1,0) + (0,v.2) from by simp, D_add]
  exact ((hom_der_logR (.param _)).bl.mono (by omega)).add (hom_der_logR (.spatial _)).bl

lemma norm_log_le (hs : 0 < s) (hs' : s ≤ 1) : ‖Real.log s‖ ≤ s⁻¹ := by
  rw [Real.norm_of_nonpos (Real.log_nonpos hs.le hs'), ← Real.log_inv]
  exact Real.log_le_self (inv_pos.mpr hs).le

lemma Decay.log (hf : Decay f) : Decay (L f) := by
  intro x hx n
  obtain ⟨c,hc,hb⟩ := (hf x hx (n+1)).exists_pos
  refine IsBigO.of_bound c ?_
  have h : r x < 1 := by rw [axis_r hx]; exact zero_lt_one
  filter_upwards [continuous_r.continuousAt.eventually (gt_mem_nhds h), hb.bound]
    with y (hy : r y < 1) hy'
  by_cases ho : Off y
  · rw [L_apply, logR_apply, norm_smul]
    refine (mul_le_mul (norm_log_le ho.pos hy.le) hy' (norm_nonneg _)
      (inv_nonneg.mpr ho.pos.le)).trans ?_
    rw [zpow_add₀ ho.pos.ne', zpow_one, norm_mul, Real.norm_of_nonneg ho.pos.le, ← mul_assoc c,
      mul_left_comm, inv_mul_cancel₀ ho.pos.ne', mul_one]
  · rw [(L f).axis ho, norm_zero]
    exact mul_nonneg hc.le (norm_nonneg _)

lemma Rapid.log [CompleteSpace E] (hf : Rapid f) : Rapid (L f) := by
  refine decay_rapid (P := fun u ↦ ∃ g h, Rapid g ∧ Rapid h ∧ u = L g + h)
    ?_ ?_ ⟨f,0,hf,.zero,(add_zero _).symm⟩
  · rintro _ ⟨g,h,hg,hh,rfl⟩ x hx n
    exact (hg.decay.log x hx n).add (hh.decay x hx n)
  · rintro _ ⟨g,h,hg,hh,rfl⟩ v
    refine ⟨D v g, _, hg.der v, (hg.times (bl_der_logR v)).add (hh.der v), ?_⟩
    rw [map_add]
    unfold L
    rw [D_times, add_assoc]

/-! ## Borel summation -/

section

private lemma fin (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (ENat.natCast_lt_top j).le

private lemma rayTaylor {u : ℝ → E} (cu : ContDiff ℝ ∞ u) (j : ℕ)
    (hz : ∀ i < j, iteratedDeriv i u 0 = 0) :
    Tendsto (fun s ↦ s^(-(j : ℤ)) • u s) (𝓝[>] 0)
      (𝓝 ((j.factorial : ℝ)⁻¹ • iteratedDeriv j u 0)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have h := (isBigO_refl (fun s : ℝ ↦ (s^j)⁻¹) _).smul_isLittleO
    ((taylor_isLittleO_univ (x₀ := 0) (cu.of_le (fin j))).mono (nhdsWithin_le_nhds
      (s := Ioi 0)))
  refine (h.congr' ?_ ?_).tendsto_zero_of_tendsto
    (tendsto_const_nhds (x := (1 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
      iteratedDerivWithin_univ, sub_zero, smul_sub, smul_smul, zpow_neg, zpow_natCast,
      mul_left_comm, inv_mul_cancel₀ (pow_pos hs j).ne', mul_one]
    intro i hi
    rw [iteratedDerivWithin_univ, hz _ (Finset.mem_range.mp hi), smul_zero]
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [sub_zero, smul_eq_mul, inv_mul_cancel₀ (pow_pos hs j).ne']

private lemma rate_jet {u : ℝ → E} (cu : ContDiff ℝ ∞ u) (k : ℕ) :
    Rate k u ↔ ∀ j < k, iteratedDeriv j u 0 = 0 := by
  constructor
  · intro h j hj
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have e := tendsto_nhds_unique (rayTaylor cu j (fun i hi ↦ ih i hi (hi.trans hj)))
        ((h.shift _).limit (by omega))
      exact (smul_eq_zero.mp e).resolve_left
        (inv_ne_zero (by exact_mod_cast j.factorial_ne_zero))
  · intro h
    refine (((Rate.of_limit (rayTaylor cu k h)).shift k).mono (by omega)).congr ?_
    intro s hs
    rw [zpow_neg, smul_inv_smul₀ (zpow_ne_zero _ hs.ne')]

private lemma rate_sub_jet {u v : ℝ → E} (cu : ContDiff ℝ ∞ u)
    (cv : ContDiff ℝ ∞ v) (k : ℕ) :
    Rate k (u-v) ↔ ∀ j < k, iteratedDeriv j u 0 = iteratedDeriv j v 0 := by
  rw [rate_jet (u := u-v) (cu.sub cv)]
  refine forall_congr' (fun j ↦ forall_congr' fun _ ↦ ?_)
  rw [iteratedDeriv_sub (cu.contDiffAt.of_le (fin j)) (cv.contDiffAt.of_le (fin j)), sub_eq_zero]

def mask (s : ℝ) := Real.smoothTransition (2*s - 1)
lemma cd_mask : ContDiff ℝ ∞ mask :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
lemma mask_small (hs : s ≤ 1/2) : mask s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma mask_large (hs : 1 ≤ s) : mask s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cd_masked {a : F → E} {y : F → X} (cy : ContDiff ℝ ∞ y)
    (ca : ∀ z, Off (y z) → ContDiffAt ℝ ∞ a z) :
    ContDiff ℝ ∞ (fun z ↦ mask (r (y z)) • a z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases ho : Off (y z)
  · exact (cd_mask.contDiffAt.comp z (ho.cdr.comp z cy.contDiffAt)).smul (ca z ho)
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    have hr : r (y z) < 1/2 := by rw [axis_r ho]; norm_num
    exact ((continuous_r.comp cy.continuous).tendsto z).eventually (gt_mem_nhds hr) |>.mono
      (fun _ hz ↦ by dsimp at hz ⊢; rw [mask_small (le_of_lt hz), zero_smul])

lemma Bl.unitChart (hf : Bl n f) :
    ∃ a : X × ℝ → E, ContDiff ℝ ∞ a ∧
      ∀ x, r x = 1 → ∀ s, 0 < s → a (x,s) = s^(-n) • f (sc s x) := by
  obtain ⟨b, cb, hb⟩ := hf
  refine ⟨_, cd_masked contDiff_fst (a := fun z ↦ b (z.2,z.1)) (fun z hz ↦
    (cb _ hz).comp z (contDiffAt_snd.prodMk contDiffAt_fst)), fun x hx s hs ↦ ?_⟩
  dsimp
  rw [hx, mask_large le_rfl, hb _ hs x (.of_unit hx), zpow_neg,
    inv_smul_smul₀ (zpow_ne_zero _ hs.ne'), one_smul]

private lemma cd_jet {a : X × ℝ → E} (ca : ContDiff ℝ ∞ a) (i : ℕ) :
    ContDiff ℝ ∞ (fun x ↦ iteratedDeriv i (fun s ↦ a (x,s)) 0) := by
  induction i generalizing a with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact ca.comp (contDiff_id.prodMk contDiff_const)
  | succ i ih =>
    simp only [iteratedDeriv_succ']
    refine ih (a := fun z ↦ deriv (fun s ↦ a (z.1,s)) z.2) ?_
    unfold deriv
    refine (ContDiff.fderiv ?_ contDiff_snd (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiff_const
    exact ca.comp (contDiff_fst.fst.prodMk contDiff_snd)

variable [CompleteSpace E]

/-- Completeness with respect to the polar filtration. The sum retains a useful
vanishing property: it is zero on rays where the approximations already vanish
to the order of their promised accuracy. -/
theorem Bl.borel {u : ℕ → Fn E} (h : ∀ k : ℕ, Bl n (u k))
    (hs : ∀ k : ℕ, Bl (n+k) (u (k+1) - u k)) :
    ∃ g : Fn E, Bl n g ∧ (∀ k : ℕ, Bl (n+k) (g - u k)) ∧
      ∀ x, Off x → (∀ k : ℕ, Rate (n+k) (fun s ↦ u k (sc s x))) → g x = 0 := by
  have hle (i j : ℕ) (hij : i ≤ j) : Bl (n+i) (u j - u i) := by
    induction j, hij using Nat.le_induction with
    | base => rw [sub_self]; exact .zero
    | succ k hk ih =>
      rw [← sub_add_sub_cancel (u (k+1)) (u k) (u i)]
      exact ((hs k).mono (by omega)).add ih
  choose a ca ha using fun k ↦ (h k).unitChart
  have ca' k x : ContDiff ℝ ∞ (fun s ↦ a k (x,s)) :=
    (ca k).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨b, cb, jb, zb⟩ := Play.borel_axis fun i ↦ cd_jet (ca (i+1)) i
  have cb' x : ContDiff ℝ ∞ (fun s ↦ b (x,s)) :=
    cb.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨g,hg,eg⟩ := mk_radial n (a := fun z ↦ b (z.2,z.1))
    (fun z _ ↦ (cb.comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt)
  refine ⟨g,hg,?_,?_⟩
  · intro k
    refine (hg.sub (h k)).improve_unit (fun x hx ↦ ?_)
    have ho := Off.of_unit hx
    have hr : Rate k (fun s ↦ b (x,s) - a k (x,s)) := by
      refine (rate_sub_jet (cb' x) (ca' k x) k).mpr (fun j hj ↦ ?_)
      rw [jb]
      symm
      refine (rate_sub_jet (ca' k x) (ca' (j+1) x) (j+1)).mp ?_ j (Nat.lt_succ_self j)
      refine ((((hle _ _ hj).rate ho).shift (-n)).mono (by omega)).congr (fun s hs ↦ ?_)
      rw [Pi.sub_apply, Fn.sub_apply, ha k x hx _ hs, ha _ x hx _ hs, smul_sub]
    refine (hr.shift n).congr (fun s hs ↦ ?_)
    rw [smul_sub, ha _ x hx s hs, zpow_neg, smul_inv_smul₀ (zpow_ne_zero _ hs.ne'),
      Fn.sub_apply, eg _ (ho.sc hs), r_sc hs, ang_sc hs, ang, hx, inv_one, sc_one, mul_one]
  · intro x hx hz
    have hr (k : ℕ) : Rate k (fun s ↦ a k (ang x,s)) := by
      refine ((((hz k).comp_mul (inv_pos.mpr hx.pos)).shift (-n)).mono (by omega)).congr
        (fun s hs ↦ ?_)
      rw [ha _ _ hx.unit _ hs, ang, sc_sc]
    specialize zb (ang x) (ang x) 0 (fun i ↦
      ((rate_jet (ca' _ _) (i+1)).mp (hr _) i (Nat.lt_succ_self i)).symm) (r x)
    rw [eg _ hx, ← zb]
    simp

end

/-! ## Regions of exact vanishing -/

def Vanish (Z : Set X) (f : Fn E) : Prop := ∀ x ∈ Z, f x = 0

structure BlZ (Z : Set X) (n : ℤ) (f : Fn E) : Prop where
  bl : Bl n f
  zeroOn : Vanish Z f

def Cone (Z : Set X) : Prop := ∀ x ∈ Z, ∀ s, 0 < s → sc s x ∈ Z

def Tangent (Z : Set X) (v : X) : Prop :=
  ∀ x ∈ Z, Off x → ∀ᶠ s : ℝ in 𝓝 0, x + s • v ∈ Z

def Tube (Z : Set X) : Prop := ∀ x ∈ Z, ∀ y, (x.1, y) ∈ Z

variable {Z : Set X}

lemma Tube.cone (h : Tube Z) : Cone Z := fun _ hx _ _ ↦ h _ hx _

lemma Tube.spatial (h : Tube Z) (v : V 3) : Tangent Z (0,v) :=
  fun (t,x) hx _ ↦ Eventually.of_forall fun s ↦ by
    simpa using h (t,x) hx (x + s • v)

lemma Vanish.zero : Vanish Z (0 : Fn E) := fun _ _ ↦ rfl

lemma Vanish.add (hf : Vanish Z f) (hg : Vanish Z g) : Vanish Z (f+g) :=
  fun x hx ↦ by rw [Fn.add_apply, hf x hx, hg x hx, add_zero]

lemma Vanish.neg (hf : Vanish Z f) : Vanish Z (-f) :=
  fun x hx ↦ by rw [Fn.neg_apply, hf x hx, neg_zero]

lemma Vanish.sub (hf : Vanish Z f) (hg : Vanish Z g) : Vanish Z (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

lemma Vanish.bilin (hf : Vanish Z f) (g : Fn F)
    (B : F →L[ℝ] E →L[ℝ] G) : Vanish Z (bilin B g f) :=
  fun x hx ↦ by rw [bilin_apply, hf x hx, map_zero]

lemma Vanish.times (hf : Vanish Z f) (g : Fn ℝ) : Vanish Z (times g f) :=
  hf.bilin g _

lemma Vanish.log (hf : Vanish Z f) : Vanish Z (L f) := hf.times _

lemma Vanish.der {v : X} (hf : Vanish Z f) (hv : Tangent Z v) :
    Vanish Z (D v f) := by
  intro x hx
  by_cases ho : Off x
  · have d : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    rw [D_apply _ _ ho]
    have h : HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f x v) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq _ (f.diff ho).hasFDerivAt d (by simp)
    exact h.unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq
      ((hv x hx ho).mono fun _ hs ↦ hf _ hs))
  · exact Fn.axis _ ho

lemma Vanish.rate (hf : Vanish Z f) (hc : Cone Z) (hx : x ∈ Z) (n : ℤ) :
    Rate n (fun s ↦ f (sc s x)) :=
  IsBigO.of_bound 0 (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hf _ (hc x hx _ hs), norm_zero, zero_mul])

lemma Vanish.peel (hf : Vanish Z f) (hc : Cone Z)
    (hg : Hom n g) (hr : Bl (n+1) (f-g)) : Vanish Z g := by
  intro x hx
  by_cases ho : Off x
  · refine hg.rate_zero ho ?_
    simpa using (hf.rate hc hx (n+1)).sub (hr.rate ho)
  · exact Fn.axis _ ho

namespace BlZ

lemma zero : BlZ Z n (0 : Fn E) := ⟨.zero, .zero⟩

lemma add (hf : BlZ Z n f) (hg : BlZ Z n g) : BlZ Z n (f+g) :=
  ⟨hf.bl.add hg.bl, hf.zeroOn.add hg.zeroOn⟩

lemma neg (hf : BlZ Z n f) : BlZ Z n (-f) := ⟨hf.bl.neg, hf.zeroOn.neg⟩

lemma sub (hf : BlZ Z n f) (hg : BlZ Z n g) : BlZ Z n (f-g) :=
  ⟨hf.bl.sub hg.bl, hf.zeroOn.sub hg.zeroOn⟩

lemma mono (hf : BlZ Z n f) (h : m ≤ n) : BlZ Z m f := ⟨hf.bl.mono h, hf.zeroOn⟩

lemma bilin (hf : BlZ Z n f) {g : Fn F} (hg : Bl m g)
    (B : F →L[ℝ] E →L[ℝ] G) : BlZ Z (m+n) (bilin B g f) :=
  ⟨hg.bilin hf.bl B, hf.zeroOn.bilin g B⟩

lemma times (hf : BlZ Z n f) {g : Fn ℝ} (hg : Bl m g) : BlZ Z (m+n) (times g f) :=
  hf.bilin hg _

lemma push (hf : BlZ Z n f) (L : E →L[ℝ] F) : BlZ Z n (push L f) :=
  ⟨hf.bl.push L, fun x hx ↦ by rw [push_apply, hf.zeroOn x hx, map_zero]⟩

lemma smul (hf : BlZ Z n f) (c : ℝ) : BlZ Z n (c • f) :=
  hf.push (c • ContinuousLinearMap.id ℝ E)

lemma der (hf : BlZ Z n f) {v : X} (hv : Dir m v) (ht : Tangent Z v) :
    BlZ Z (n-m) (D v f) :=
  ⟨hf.bl.der hv, hf.zeroOn.der ht⟩

theorem complete [CompleteSpace E] (hc : Cone Z) {u : ℕ → Fn E} (h : ∀ k, BlZ Z n (u k))
    (hs : ∀ k : ℕ, Bl (n+k) (u (k+1) - u k)) :
    ∃ g, BlZ Z n g ∧ ∀ k : ℕ, BlZ Z (n+k) (g - u k) := by
  obtain ⟨g,hg,ha,hz⟩ := Bl.borel (fun k ↦ (h k).bl) hs
  have h0 : Vanish Z g := by
    intro x hx
    by_cases ho : Off x
    · exact hz _ ho (fun k ↦ (h k).zeroOn.rate hc hx _)
    · exact g.axis ho
  exact ⟨g, ⟨hg,h0⟩, fun k ↦ ⟨ha k, h0.sub (h k).zeroOn⟩⟩

end BlZ

theorem Bl.strip [CompleteSpace E] (hf : Bl n f)
    (hz : ∀ x ∈ Z, Off x → ∀ j, Rate j (fun s ↦ f (sc s x))) :
    ∃ g, BlZ Z n g ∧ Rapid (f-g) := by
  obtain ⟨g,hg,ha,h0⟩ := Bl.borel (fun _ ↦ hf) (fun k ↦ by rw [sub_self]; exact .zero)
  refine ⟨g, ⟨hg, fun x hx ↦ ?_⟩, fun j ↦ ?_⟩
  · by_cases ho : Off x
    · exact h0 x ho (fun _ ↦ hz x hx ho _)
    · exact g.axis ho
  · rw [← neg_sub]
    exact (ha (j-n).toNat).neg.mono (by omega)

/-! ## Laplacian -/

def ei (i : Fin 3) : X := (0, Pi.single i 1)

def lap : Fn E →ₗ[ℝ] Fn E := ∑ i, (D (ei i)).comp (D (ei i))

lemma lap_eq (f : Fn E) : lap f = ∑ i, D (ei i) (D (ei i) f) := by
  simp [lap, LinearMap.sum_apply]

lemma Bl.lap (hf : Bl n f) : Bl (n-2) (lap f) := by
  rw [lap_eq]
  exact .sum fun i _ ↦ ((hf.der_any _).der_any _).mono (by omega)

lemma Cart.lap (hf : Cart f) : Cart (lap f) := by
  rw [lap_eq]
  exact .sum fun i _ ↦ (hf.der _).der _

lemma D_sc (hs : 0 < s) (he : ∀ y, Off y → f (sc s y) = s^n • g y)
    {v : X} (hv : Dir m v) (x : X) (hx : Off x) :
    D v f (sc s x) = s^(n-m) • D v g x := by
  rw [D_apply v g hx]
  exact der_sc hv hs hx (g.diff hx) (c := 0)
    (fun y hy ↦ by rw [add_zero, he y hy])

lemma lap_sc (hs : 0 < s) (he : ∀ y, Off y → f (sc s y) = s^n • g y)
    (x : X) (hx : Off x) :
    lap f (sc s x) = s^(n-2) • lap g x := by
  simp only [lap_eq, Fn.sum_apply, Finset.smul_sum]
  rw [show n-2=n-1-1 by omega]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : Dir 1 (ei i) := .spatial _
  exact D_sc hs (D_sc hs he hd) hd x hx

lemma Hom.lap (hf : Hom n f) : Hom (n-2) (lap f) :=
  fun s hs ↦ lap_sc hs (hf s hs)

lemma D_push (v : X) (A : E →L[ℝ] F) (f : Fn E) :
    D v (push A f) = push A (D v f) :=
  Fn.ext fun x hx ↦ by
    rw [D_apply _ _ hx, push_apply, D_apply _ _ hx]
    change fderiv ℝ (A ∘ f.run) x v = _
    rw [fderiv_comp x (A.differentiableAt) (f.diff hx), A.fderiv]
    rfl

lemma lap_push (A : E →L[ℝ] F) (f : Fn E) :
    lap (push A f) = push A (lap f) := by simp only [lap_eq, map_sum, D_push]

lemma D_eq_pd (hx : Off x) {a : V 3 → E}
    (ha : (fun y ↦ f (x.1,y)) =ᶠ[𝓝 x.2] a) (i : Fin 3) :
    D (ei i) f x = pd i a x.2 := by
  rw [D_apply _ _ hx, pd, ← ha.fderiv_eq]
  change _ = fderiv ℝ (f.run ∘ (fun y ↦ (x.1,y))) x.2 _
  rw [((f.diff hx).hasFDerivAt.comp x.2 (f := fun y ↦ (x.1,y))
      ((hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2))).fderiv]
  rfl

lemma lap_eq_pd (hx : Off x) {a : V 3 → E}
    (ha : (fun y ↦ f (x.1,y)) =ᶠ[𝓝 x.2] a) :
    lap f x = ∑ i, pd i (pd i a) x.2 := by
  rw [lap_eq, Fn.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ D_eq_pd hx ?_ i
  have ho : ∀ᶠ y in 𝓝 x.2, y ≠ 0 := eventually_ne_nhds hx
  filter_upwards [ho, ha.eventuallyEq_nhds] with y hy he
  exact D_eq_pd (x := (x.1,y)) hy he i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Solve
