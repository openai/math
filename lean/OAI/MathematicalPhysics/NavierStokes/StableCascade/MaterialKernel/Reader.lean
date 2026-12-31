module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.AngularAndRadialCalculus
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Geometry

/-!
# Reading the order-zero system (IV §CO.f)

Uses `Gauge` (analytic least squares) from `Geometry`.

* `Code`: unknowns of the normalized order-zero conormal system.
* `Reader`: recovered code field on the **whole** aperture.
* `Finish` records the input from conormal descent.
  `Reader.correct`: given this input, the recovered fields satisfy
  the order-zero system throughout the aperture core, with tiny error
  (the derivative relation holds modulo the scalar freedom).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.MaterialKernel

open Analysis.AsymptoticField Set
open Real (exp)
open scoped FastCol Fast Matrix Matrix.Norms.Elementwise

variable [Scale]

/-!
## Order-zero conormal code

We package the order-zero conormal system without heat as four unknowns:
two matrices at the endpoints, a vector (degree-one scalar), and a
matrix (its derivative, column by column). We keep the response linear
in these. This is the system to be treated on the *whole* aperture
(error-controlled solution wanted on the core).
-/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

theorem md_single (i : Fin 3) (f : AsymptoticVector3 → E) (X) :
    md (i ::ₛ Sym.nil) f X = dirDerivWithin univ (asymptoticUnitVec i) f X := by
  rw [md, show (i ::ₛ Sym.nil).val = {i} by rfl, Multiset.toList_singleton]
  rfl

omit [Scale] [NormedSpace 𝓡 E]
theorem sum_multi_zero (f : Multi 0 → E) :
    ∑ s, f s = f Sym.nil := Fintype.sum_unique f

theorem sum_multi_one (f : Multi 1 → E) :
    ∑ s, f s = ∑ i, f (i ::ₛ Sym.nil) :=
  (Sym.oneEquiv.sum_comp f).symm
end

/-- Identify a degree-one scalar polynomial with its coefficient vector. -/
def vec (p : CScalar 1) : AsymptoticVector3 := fun i => p (i ::ₛ Sym.nil)

def colmat (c : Gradient 0) : AsymptoticMatrix3 := Matrix.of fun i j => vec (c j) i

/-- Strip the scalar part using the bottom-right entry.
This corresponds to the radial normalization of gradients (`trim`). -/
def strip (C : AsymptoticMatrix3) : AsymptoticMatrix3 := C - C 2 2 • 1

theorem colmat_trim (c : Gradient 0) :
    colmat (trim c) = strip (colmat c) := by
  ext i j
  by_cases h : j = i
  · subst j
    simp [colmat, vec, trim, strip, radial]
  · have hn : j ∉ (i ::ₛ Sym.nil) := by simp [h]
    simp [colmat, vec, trim, strip, pshift_of_notMem hn, Ne.symm h]

theorem vec_le (p : CScalar 1) : ‖vec p‖ ≤ ‖p‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    norm_le_pi_norm p (i ::ₛ Sym.nil)

theorem colmat_le (c : Gradient 0) : ‖colmat c‖ ≤ ‖c‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
  intro i j
  exact (norm_le_pi_norm (c j) (i ::ₛ Sym.nil)).trans (norm_le_pi_norm c j)

/-- Two endpoint matrices, vector, putative derivative matrix. -/
abbrev Code := AsymptoticMatrix3 × AsymptoticMatrix3 × AsymptoticVector3 × AsymptoticMatrix3

namespace Code

abbrev left (z : Code) := z.1
abbrev right (z : Code) := z.2.1
abbrev v (z : Code) := z.2.2.1
abbrev mat (z : Code) := z.2.2.2

theorem split (z : Code) :
    ‖z.left‖ ≤ ‖z‖ ∧ ‖z.right‖ ≤ ‖z‖ ∧ ‖z.v‖ ≤ ‖z‖ ∧ ‖z.mat‖ ≤ ‖z‖ := by
  rw [← max_le_iff, ← max_le_iff, ← max_le_iff]
  exact le_rfl

def ofTuple (a b : COp 0) (p : CScalar 1) (c : Gradient 0) : Code :=
  (a Sym.nil, b Sym.nil, vec p, colmat c)

theorem ofTuple_le (a b : COp 0) (T : Heat 0) (p : CScalar 1) (c : Gradient 0) :
    ‖ofTuple a b p c‖ ≤ ‖(a, b, T, p, c)‖ := by
  simp only [ofTuple, Prod.norm_def]
  trop [norm_le_pi_norm a Sym.nil, norm_le_pi_norm b Sym.nil, vec_le p, colmat_le c]

/-- Codes coming from a normalized tuple (`right` and `mat`
normalizations). -/
def space : Submodule 𝓡 Code where
  carrier := {z | ∃ a b p c, ofTuple a b p c = z ∧ b.first = 0 ∧ Irred c}
  zero_mem' := ⟨0, 0, 0, 0, rfl, rfl, irred_zero⟩
  add_mem' := by
    rintro _ _ ⟨a, b, p, c, rfl, hb, hc⟩ ⟨a', b', p', c', rfl, hb', hc'⟩
    exact ⟨a + a', b + b', p + p', c + c', rfl, by rw [Op.first_add, hb, hb', add_zero],
      fun _ hs => (congrArg₂ (· + ·) (hc _ hs) (hc' _ hs)).trans (add_zero _)⟩
  smul_mem' := by
    rintro r _ ⟨a, b, p, c, rfl, hb, hc⟩
    exact ⟨r • a, r • b, r • p, r • c, rfl,
      funext fun s => mul_eq_zero_of_right _ (congrFun hb s),
      fun _ hs => mul_eq_zero_of_right _ (hc _ hs)⟩

end Code

namespace Motion
variable (m : Motion)

def baseTerm (x v X : AsymptoticVector3) : AsymptoticMatrix3 :=
  ∑ i, v i • dirDerivWithin univ (asymptoticUnitVec i) (fun z => m.principal z X) x

def pushTerm (x : AsymptoticVector3) (C : AsymptoticMatrix3)
    (X : AsymptoticVector3) : AsymptoticMatrix3 :=
  ∑ i, (C *ᵥ X) i • dirDerivWithin univ (asymptoticUnitVec i) (m.principal x) X

/-- Response of the order-zero system to a code: endpoint actions,
angular push `(CX)·∇_X`, base action `v·∇_x`. -/
def beam (x : AsymptoticVector3) (z : Code) (X : AsymptoticVector3) : AsymptoticMatrix3 :=
  z.left * m.principal x X + (z.right * m.principal x X)ᵀ +
    m.pushTerm x z.mat X + m.baseTerm x z.v X

/-- Order-zero equation; we want it to hold up to angular blur. -/
def report (x : AsymptoticVector3) (z : Code) (X : AsymptoticVector3) : AsymptoticMatrix3 :=
  m.echo x X + m.beam x z X

theorem beam_add (x : AsymptoticVector3) (z w : Code) (X) :
    m.beam x (z + w) X = m.beam x z X + m.beam x w X := by
  simp only [beam, pushTerm, baseTerm, Code.left, Code.right, Code.v, Code.mat,
    Prod.fst_add, Prod.snd_add, Matrix.add_mulVec, add_mul, Matrix.transpose_add,
    Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

theorem beam_smul (x : AsymptoticVector3) (r : 𝓡) (z : Code) (X) :
    m.beam x (r • z) X = r • m.beam x z X := by
  simp [beam, pushTerm, baseTerm, Code.left, Code.right, Code.v, Code.mat,
    smul_add, Finset.smul_sum, smul_smul, Matrix.smul_mulVec]

theorem report_sub (x : AsymptoticVector3) (z w : Code) (X) :
    m.report x z X - m.report x w X = m.beam x (z - w) X := by
  rw [report, report, add_sub_add_left_eq_sub, sub_eq_iff_eq_add, ← beam_add, sub_add_cancel]

theorem push_colmat (x : AsymptoticVector3) (c : Gradient 0) (X) :
    m.pushTerm x (colmat c) X = ∑ i, X i • (c i).act (m.principal x) X := by
  simp only [pushTerm, Matrix.mulVec, dotProduct, colmat, vec, Matrix.of_apply,
    Finset.sum_smul, Scalar.act, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_comm _ (X _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_multi_one]
  simp only [md_single]

theorem beam_tuple (x : AsymptoticVector3) (a b : COp 0) (p : CScalar 1) (c : Gradient 0) :
    m.beam x (Code.ofTuple a b p c) = m.conormal x a b 0 p c := by
  funext X
  simp only [beam, Code.ofTuple, Code.left, Code.right, Code.mat, Code.v, push_colmat,
    conormal, Pi.zero_apply, Op.zero_actMat, Finset.sum_const_zero, add_zero]
  simp only [Op.actMat, sum_multi_zero, md_nil]
  congr 1
  unfold baseTerm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Scalar.act, sum_multi_zero, md_nil, pdiff, Multi.count_nil, zero_add, one_smul]
  rfl

end Motion

section
variable {A : Aperture} {m : Motion} {x : AsymptoticVector3} {n : ℕ}

/-- Conormal separation at order zero is coercivity on normalized code. -/
theorem SeparatesAt.code {s : Finset (Test n)} (h : SeparatesAt A m 0 n s)
    (hx : x ∈ A.domain) {z} (hz : z ∈ Code.space) :
    ∃ τ ∈ s, ‖z‖ ≤ ‖τ.apply (m.beam x z)‖ := by
  obtain ⟨a, b, p, c, rfl, hb, hc⟩ := hz
  obtain ⟨τ, hτ, he⟩ := h x hx a b 0 p c a.canon_zero_order b.canon_zero_order Heat.canon_zero
    hc hb
  rw [Motion.beam_tuple]
  exact ⟨τ, hτ, (Code.ofTuple_le ..).trans he⟩

/-- Turn a raw order-zero reading into a normalized code, preserving
the vector and identifying the matrix by the `strip` projection. -/
theorem Controls.find_code (H : Controls A m) (hx : x ∈ A.domain)
    {a b : COp 0} {p : CScalar 1} {c : Gradient 0} {ε}
    (h : Blur A n (fun X => m.echo x X + m.conormal x a b 0 p c X) ε) :
    ∃ z ∈ Code.space,
      Blur A n (m.report x z) ε ∧ z.v = vec p ∧ z.mat = strip (colmat c) := by
  let e := -b.first
  refine ⟨Code.ofTuple (a - e.proj + toll c) (b + e.proj) p (trim c),
    ⟨_, _, _, _, rfl, first_clear rfl, irred_trim _⟩, h.congr ?_, rfl, colmat_trim _⟩
  intro X hX
  rw [Motion.report, Motion.beam_tuple, H.normalize hx (A.cone_angles hX)]

end

/-!
## Global reader for the order-zero conormal system

For a fixed degree of angular blur, pick finitely many tests as in
dwell separation. We solve for normalized code to cancel the known
echo on these tests, by least squares. The answer has regularity and
bounds on the whole aperture, controlled by the response coefficients
of the system and by the echo only.
-/

section

variable {A : Aperture} {m : Motion}

namespace Aperture

/-- Test in these directions before shrinking in the solver. -/
def swath (A : Aperture) := box (-A.q - A.β) (-A.β)

lemma wide_swath : A.wide ⊆ A.swath :=
  fun _ h => ⟨by trop [h.1, A.budget], by trop [h.2, A.budget]⟩

lemma swath_base : A.swath ⊆ A.baseDirs :=
  fun _ h => ⟨by trop [h.1, A.budget], by trop [h.2, A.budget]⟩

lemma swath_domain : A.swath ⊆ A.domain :=
  fun _ h => ⟨by trop [h.1, A.budget], h.2⟩

lemma shrink_swath (v) (hv : v ∈ A.wide) : cpowN A.β • v ∈ A.swath := by
  constructor
  · trop [hv.1]
  · rw [Pi.smul_apply]
    trop [hv.2]

end Aperture

/-- Admissible test for our kernel ingredients, jointly in base and angle.
We will test both at fixed angle (now) and at fixed base (in divergence). -/
structure Sight (A : Aperture) (x X : 𝓡 → AsymptoticVector3) : Prop where
  paths : ∃ v ∈ A.baseDirs, ∃ V ∈ A.angleDirs, Drift x v ∧ Drift X V
  maps : ∀ t, ‖t‖ < 1 → (x t, X t) ∈ A.domain ×ˢ A.angles

theorem Sight.across {x X v} (hx : x ∈ A.domain) (hv : v ∈ A.swath) (hX : X ∈ A.angles) :
    Sight A (fun t => x + t • v) (fun _ => X) where
  paths := ⟨_, A.swath_base hv, _, A.angle_zero, Drift.line _ _, Drift.const _⟩
  maps _ ht := ⟨add_mem_box hx (smul_mem_box (A.swath_domain hv) ht.le), hX⟩

theorem Sight.still {x X} (hx : x ∈ A.domain) (hX : X ∈ A.angles) :
    Sight A (fun _ => x) (fun _ => X) :=
  ⟨⟨_, A.base_zero, _, A.angle_zero, Drift.const _, Drift.const _⟩, fun _ _ => ⟨hx, hX⟩⟩

theorem Sight.disc {x X} (h : Sight A x X)
    {f : AsymptoticVector3 × AsymptoticVector3 → AsymptoticMatrix3} {B}
    (hr : RegularOn f (A.domain ×ˢ A.angles))
    (hj : ∀ y ∈ A.domain, ∀ Y ∈ A.angles, JetBound (A.baseDirs ×ˢ A.angleDirs) f (y, Y) B) :
    BDisc (fun t => f (x t, X t)) B := by
  obtain ⟨v, hv, V, hV, hx, hX⟩ := h.paths
  exact (hx.pair hX).disc (A.isOpen_domain.prod A.isOpen_angles) hr h.maps
    (fun t ht => hj _ (h.maps t ht).1 _ (h.maps t ht).2) ⟨hv, hV⟩

namespace Controls

variable (H : Controls A m) {x X : 𝓡 → AsymptoticVector3}
include H

theorem reg_ang (i) :
    RegularOn (fun p => dirDerivWithin univ (asymptoticUnitVec i) (m.principal p.1) p.2)
      (A.domain ×ˢ A.angles) := by
  simpa only [md_single] using
    reg_md_right H.principal.reg H.principal.domain (i ::ₛ Sym.nil)

theorem reg_beam (z : Code) :
    RegularOn (fun p => m.beam p.1 z p.2) (A.domain ×ˢ A.angles) := by
  have hc : RegularOn (fun p => z.mat *ᵥ p.2) (A.domain ×ˢ A.angles) :=
    RegularOn.mulVec (.const _) (.snd .id)
  have hp := H.principal.reg
  exact .add (.add (.add (.matMul (.const _) hp) (.transpose (.matMul (.const _) hp)))
    (.sum fun i _ => (hc.apply i).smul (H.reg_ang i)))
    (.sum fun i _ => .smul (.const _) (H.reg_base i))

theorem reg_report (z : Code) :
    RegularOn (fun p => m.report p.1 z p.2) (A.domain ×ˢ A.angles) :=
  H.echo.reg.add (H.reg_beam z)

theorem disc_echo (h : Sight A x X) :
    BDisc (fun t => m.echo (x t) (X t)) (exp (A.d / 1000)) :=
  h.disc H.echo.reg fun _ hx _ hX => H.jet_echo hx hX

theorem disc_ang (h : Sight A x X) (i) :
    BDisc (fun t => dirDerivWithin univ (asymptoticUnitVec i)
      (m.principal (x t)) (X t)) (exp (400 * A.α)) :=
  h.disc (H.reg_ang i) fun _ hx _ hX => by
    simpa only [md_single] using H.jet_md_principal (by decide) hx hX (i ::ₛ Sym.nil)

theorem disc_base (h : Sight A x X) (i) :
    BDisc (fun t => dirDerivWithin univ (asymptoticUnitVec i)
      (fun z => m.principal z (X t)) (x t)) (exp (200 * A.α)) :=
  h.disc (H.reg_base i) fun _ hx _ hX => H.jet_base hx hX i

variable {z : 𝓡 → Code} {B : ℝ}

/-- Response estimate for varying code. Crucially even the base term,
which uses full spatial derivatives, has low cost on these discs. -/
theorem disc_beam (h : Sight A x X) (hz : BDisc z B) :
    BDisc (fun t => m.beam (x t) (z t) (X t)) (exp A.β * B) := by
  have hX : BDisc X (exp A.ω) := by
    obtain ⟨_, _, _, _, _, hd⟩ := h.paths
    exact hd.bound fun t ht => (h.maps t ht).2.1
  have hp := h.disc H.principal.reg fun _ hx _ hy => H.jet_principal hx hy
  have hn := mul_nonneg (Real.exp_nonneg A.β) hz.nonneg
  unfold Motion.beam Motion.pushTerm Motion.baseTerm
  refine .add_same (.add_same (.add_same ?_ ?_) (.sum hn ?_)) (.sum hn ?_)
  · exact (disc_mm hz.fst hp).weaken (by trop [A.budget, hz.nonneg])
  · exact (disc_trans (disc_mm hz.snd.fst hp)).weaken (by trop [A.budget, hz.nonneg])
  · intro i _
    exact (((disc_mv hz.snd.snd.snd hX).apply i).smul (H.disc_ang h i)).weaken
      (by trop [A.budget, hz.nonneg])
  · intro i _
    exact ((hz.snd.snd.fst.apply i).smul (H.disc_base h i)).weaken (by trop [A.budget, hz.nonneg])

theorem disc_report (h : Sight A x X) (hz : BDisc z B) :
    BDisc (fun t => m.report (x t) (z t) (X t)) (max (exp (A.d / 1000)) (exp A.β * B)) :=
  (H.disc_echo h).add (H.disc_beam h hz)

end Controls

variable {x X : AsymptoticVector3} {n : ℕ}

namespace Controls
variable (H : Controls A m)
include H

theorem beam_bound (hx : x ∈ A.domain) (hX : X ∈ A.angles) (z : Code) :
    ‖m.beam x z X‖ ≤ exp A.β * ‖z‖ :=
  (H.disc_beam (.still hx hX) (.const z)).norm_le (by simp : ‖(0 : 𝓡)‖ < 1)

/-- Stability under perturbing the code. -/
theorem report_close (hx : x ∈ A.domain) {z w} {ε}
    (h : Blur A n (m.report x z) ε) (hd : ‖w - z‖ ≤ ε) :
    Blur A n (m.report x w) (exp A.β * ε) := by
  refine (h.mono (by trop [A.budget, hd])).of_close ?_
  intro X hX
  rw [Motion.report_sub]
  exact (H.beam_bound hx (A.cone_angles hX) _).trans
    (mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _))

end Controls

namespace Test

variable (t : Test n)

theorem cone {q : 𝓡} (hq : ‖q‖ ≤ 1) :
    ![-t.b, 1, q] ∈ A.cone := by
  rw [← slit_shift]
  exact A.cone_shift (slit_base (t.small.trans (by trop [A.budget]))) hq

theorem angles {q : 𝓡} (hq : ‖q‖ ≤ 1) :
    ![-t.b, 1, q] ∈ A.angles := A.cone_angles (t.cone hq)

theorem apply_add (f g : AsymptoticVector3 → AsymptoticMatrix3) :
    t.apply (fun X => f X + g X) = t.apply f + t.apply g := by
  simp [apply, Moment.apply, smul_add, Finset.sum_add_distrib]

theorem regular {f : AsymptoticVector3 → AsymptoticVector3 → AsymptoticMatrix3}
    (h : RegularOn (fun p => f p.1 p.2) (A.domain ×ˢ A.angles)) :
    RegularOn (fun x => t.apply (f x)) A.domain := by
  unfold apply Moment.apply
  refine RegularOn.sum fun i _ => RegularOn.smul (.const _) ?_
  exact h.comp (.prod .id (.const ![-t.b, 1, t.moment.pt i])) fun _ hx =>
    ⟨hx, t.angles (t.moment.small i)⟩

theorem disc {B} {f : AsymptoticVector3 → AsymptoticVector3 → AsymptoticMatrix3}
    (h : ∀ x X, Sight A x X → BDisc (fun t => f (x t) (X t)) B) :
    DiscMap 𝓡 A.domain A.swath (fun x => t.apply (f x)) B :=
  fun _ hx _ hv => t.moment.disc fun _ hq => h _ _ (.across hx hv (t.angles hq))

end Test

/-- The measurement system: apply angular tests to the report. -/
def Motion.system (m : Motion) (s : Finset (Test n)) : Gauge Code.space s where
  response x i := {
    toFun := fun z => i.val.apply (m.beam x z)
    map_add' := by
      intro z w
      rw [show m.beam x (z + w) = _ from funext (m.beam_add x z w)]
      exact Test.apply_add ..
    map_smul' := by
      intro r z
      rw [show m.beam x (r • z) = _ from funext (m.beam_smul x r z)]
      exact Moment.apply_smul .. }
  datum x i := i.val.apply (m.echo x)

theorem SeparatesAt.detects {s} (h : SeparatesAt A m 0 n s) (hx : x ∈ A.domain) :
    (m.system s).Detects x := by
  intro z hz _ _ hi
  obtain ⟨τ, hτ, he⟩ := h.code hx hz
  exact he.trans (hi ⟨τ, hτ⟩)

/-- A global reader estimates any well-formed code that achieves
the desired cancellation at the given base point. -/
structure Reader (A : Aperture) (m : Motion) (n : ℕ) (r : AsymptoticVector3 → Code) : Prop where
  ni : NearlyInternalOn r A.domain
  wide : A.Wide r (exp (A.d / 1000))
  close : ∀ x ∈ A.domain, ∀ z ∈ Code.space, ∀ ε, 0 ≤ ε →
    Blur A n (m.report x z) ε → ‖r x - z‖ ≤ ε

/-- Existence of the global reader. -/
theorem Separates.reader (h : Separates A m) (H : Controls A m) (n : ℕ) :
    ∃ r, Reader A m n r := by
  obtain ⟨s, hs⟩ := h.tests 0 (by decide) n
  have hd : ∀ x ∈ A.domain, (m.system s).Detects x :=
    fun _ hx => hs.detects hx
  refine ⟨(m.system s).estimate, ?_, ?_, ?_⟩
  · exact (m.system s).ni hd (fun z i =>
      (i.val.regular (f := fun x => m.beam x z) (H.reg_beam z)).ni)
      (fun i => (i.val.regular (f := m.echo) H.echo.reg).ni)
  · refine (m.system s).disc hd ?_ (Real.exp_nonneg _) ?_ ?_ A.shrink_swath
    · trop [A.budget]
    · intro z hz i
      exact i.val.disc (f := fun x => m.beam x z) fun _ _ ha =>
        (H.disc_beam ha (.const z)).weaken (by trop [hz])
    · exact fun i => i.val.disc (f := m.echo) fun _ _ ha => H.disc_echo ha
  · intro x hx z hz ε he hb
    refine (m.system s).close (hd x hx) hz he fun i => ?_
    have := hb.test i
    unfold Motion.report at this
    rw [Test.apply_add] at this
    exact this

end

/-!
## Extending the fine-patch reading to the whole aperture core

The final input from conormal descent is the following: on fine
testing receiver grids the order-zero system is solved (up to tiny
errors and with the given blur), using coefficients with the vector
entry analytic on each window and the matrix of spatial derivatives
genuine (`Finish`).

We extend the reported equation for the global reader by two methods
of analytic interpolation: extrapolation from receiver grids to the
whole test box, and transfer from windows to global by near coverage
in the third direction. The same argument also extends the derivative
relation between the vector and the matrix entries, modulo scalar.
-/

section

variable {A : Aperture} {m : Motion} {R : Grid} {x : AsymptoticVector3} {n : ℕ}

def grad {j : ℕ} (p : AsymptoticVector3 → CScalar (j + 1)) (x : AsymptoticVector3) : Gradient j :=
  fun i => fderiv 𝓡 p x (asymptoticUnitVec i)

/-- Completion of the fine pass on a given window. -/
def Finish (m : Motion) (R : Grid) (n : ℕ) (w : Window A) : Prop :=
  ∃ p : AsymptoticVector3 → CScalar 1, (∃ B, w.Local p B) ∧
    ∀ x ∈ w.test, x ∈ R.sites → ∃ a b : COp 0,
      Blur A n (fun X => m.echo x X + m.conormal x a b 0 (p x) (grad p x) X)
        (exp (-1.21 * A.p))

theorem strip_norm (C : AsymptoticMatrix3) : ‖strip C‖ ≤ ‖C‖ := by
  have : ‖C 2 2‖ ≤ ‖C‖ := Matrix.norm_entry_le_entrywise_sup_norm _
  unfold strip
  trop [this]

theorem strip_close (C B : AsymptoticMatrix3) : ‖strip C - strip B‖ ≤ ‖C - B‖ := by
  convert strip_norm (C - B) using 2
  rw [strip, strip, strip, Matrix.sub_apply, sub_smul]
  abel

theorem disc_strip {M : 𝓡 → AsymptoticMatrix3} {B} (h : BDisc M B) :
    BDisc (fun t => strip (M t)) B :=
  h.sub_same (((h.entry 2 2).smul (.const (1 : AsymptoticMatrix3))).weaken (by simp))

/-- To recover a derivative, take the derivative of the difference,
using interpolated smallness on a box. -/
theorem grad_close (w : Window A) (hg : R.Valid A 1)
    {p : AsymptoticVector3 → CScalar 1} {v : AsymptoticVector3 → AsymptoticVector3} {Bp Bv ε}
    (hp : w.Local p Bp) (hv : w.Local v Bv) (he : 0 ≤ ε)
    (hb : ∀ y ∈ w.test, y ∈ R.sites → ‖v y - vec (p y)‖ ≤ ε)
    (hx : x ∈ w.test) :
    ‖jacobianWithin univ v x - colmat (grad p x)‖ ≤ exp (-w.s) * ε := by
  let L : CScalar 1 →L[𝓡] AsymptoticVector3 :=
    LinearMap.mkContinuous ⟨⟨vec, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1
      (fun z => (vec_le z).trans_eq (one_mul _).symm)
  have hd : w.Local (L ∘ p) Bp :=
    fun _ hy _ hu => (hp hy hu).contract L.toLinearMap vec_le
  have heq := ((hv.differentiableAt w.region (w.test_patch hx)).hasFDerivAt.sub
    (L.hasFDerivAt.comp x (hp.differentiableAt w.region (w.test_patch hx)).hasFDerivAt)).fderiv
  refine (Matrix.norm_le_iff (mul_nonneg (Real.exp_nonneg _) he)).mpr fun i j => ?_
  have hdif : w.Local (v - L ∘ p) _ := hv.sub hd
  have h := w.test_fd hdif (fun _ hy => w.test_bound hg (f := v - L ∘ p) hdif hb hy)
    hx (norm_asymptoticUnitVec j).le
  rw [heq] at h
  rw [Matrix.sub_apply, jacobianWithin_apply, dirDerivWithin_univ]
  exact (norm_le_pi_norm _ i).trans h

namespace Aperture

theorem wide_norm {v : AsymptoticVector3} (h : ‖v‖ ≤ exp (-A.q - 2 * A.β)) : v ∈ A.wide :=
  ⟨by trop [h, A.budget], (norm_le_pi_norm _ _).trans h⟩

variable {v : AsymptoticVector3 → AsymptoticVector3} {B : ℝ}

theorem wide_jac (hv : A.Wide v B) (hB : 0 ≤ B) :
    A.Wide (jacobianWithin univ v) (exp (-(-A.q - 2 * A.β)) * B) := by
  intro x hx d hd
  refine .of_entry (mul_nonneg (Real.exp_nonneg _) hB) fun i j => ?_
  simp only [jacobianWithin_apply, dirDerivWithin_univ]
  exact (fd_map A.region hv (wide_norm (by trop [norm_asymptoticUnitVec j])) hx hd).apply i

theorem wide_corner (hv : A.Wide v B) (hx : x ∈ A.domain) :
    ‖jacobianWithin univ v x 2 2‖ ≤ exp (-(-2 * A.β)) * B := by
  have hw : cpowN (-2 * A.β) • asymptoticUnitVec 2 ∈ A.wide :=
    ⟨by trop [norm_asymptoticUnitVec (2 : Fin 3)], by simp [asymptoticUnitVec, Real.exp_nonneg]⟩
  rw [jacobianWithin_apply, dirDerivWithin_univ]
  exact (norm_le_pi_norm _ 2).trans ((fd_map A.region hv hw).norm_le A.region hx)

end Aperture

abbrev field (r : AsymptoticVector3 → Code) (x) := (r x).v

/-- Recovered code satisfies the order-zero system and derivative
relation at this point to the required precision. -/
def Correct (A : Aperture) (m : Motion) (n : ℕ)
    (r : AsymptoticVector3 → Code) (x : AsymptoticVector3) : Prop :=
  Blur A n (m.report x (r x)) (exp (-1.20 * A.p)) ∧
  ‖strip (jacobianWithin univ (field r) x) - (r x).mat‖ ≤ exp (-1.20 * A.p)

namespace Reader
variable {r : AsymptoticVector3 → Code} (hr : Reader A m n r)
include hr

theorem wide_v : A.Wide (field r) (exp (A.d / 1000)) :=
  fun _ hx _ hd => (hr.wide hx hd).snd.snd.fst

/-- From correctness to a derivative bound: the bottom-right entry is
already controlled (tangential!), and the others recoverable. -/
theorem low (hx : x ∈ A.domain) (hc : Correct A m n r x) :
    ‖jacobianWithin univ (field r) x‖ ≤ exp A.d := by
  obtain ⟨-, h⟩ := hc
  unfold strip at h
  trop [hr.wide.norm_le A.region hx, (r x).split.2.2.2, Aperture.wide_corner hr.wide_v hx,
    h, A.budget]

variable (H : Controls A m) (hg : R.Valid A 1)
include H hg

theorem patch {w : Window A} (hw : Finish m R n w) (hx : x ∈ w.test) (hx' : x ∈ R.sites) :
    Correct A m n r x := by
  obtain ⟨p, ⟨B, hp⟩, hp'⟩ := hw
  -- Reader approximates the normalized code on the grid.
  have hay y (hy : y ∈ w.test) (hy' : y ∈ R.sites) :
      Blur A n (m.report y (r y)) (exp (-1.20 * A.p)) ∧
      ‖field r y - vec (p y)‖ ≤ exp (-1.21 * A.p) ∧
      ‖(r y).mat - strip (colmat (grad p y))‖ ≤ exp (-1.21 * A.p) := by
    obtain ⟨_, _, ha⟩ := hp' y hy hy'
    have hy₁ := w.near_domain (w.test_near hy)
    obtain ⟨z, hz, hb, hv, hc⟩ := H.find_code hy₁ ha
    have he := hr.close y hy₁ z hz _ (Real.exp_nonneg _) hb
    rw [← hv, ← hc]
    exact ⟨(H.report_close hy₁ hb he).mono (by trop [A.budget]),
      (Code.split (r y - z)).2.2.1.trans he,
      (Code.split (r y - z)).2.2.2.trans he⟩
  obtain ⟨hb, -, hc⟩ := hay x hx hx'
  refine ⟨hb, ?_⟩
  -- Thus also approximates the derivative (differentiate vector there).
  have hfd := grad_close w hg hp (A.wide_local hr.wide_v w) (Real.exp_nonneg _)
    (fun _ hy hy' => (hay _ hy hy').2.1) hx
  rw [← sub_sub_sub_cancel_right _ _ (strip (colmat (grad p x)))]
  trop [hc, (strip_close _ _).trans hfd, A.budget, w.scale]

/-- Propagate correctness to the whole core. -/
theorem correct (hc : A.Cover (Finish m R n)) (hx : x ∈ A.core) :
    Correct A m n r x := by
  have : CompleteSpace AsymptoticMatrix3 := ModelVectorSpace.complete
  constructor
  · intro X hX τ
    -- Interpolate the moment test using analytic bounds on the report.
    let f (y : AsymptoticVector3) := τ.apply (fun q => m.report y (r y) (X + q • asymptoticUnitVec 2))
    exact A.cover_bound hg hc (f := f)
      (fun _ hy _ hd => τ.disc fun _ hq =>
        H.disc_report
          (.across hy (A.wide_swath hd) (A.cone_angles (A.cone_shift hX hq)))
          (hr.wide hy hd))
      (fun _ hw _ hy hy' => (hr.patch H hg hw hy hy').1 X hX τ) hx
  · -- Similarly interpolate the derivative relation itself.
    have hw := Aperture.wide_jac hr.wide_v (Real.exp_nonneg _)
    exact A.cover_bound hg hc (f := fun y => strip (jacobianWithin univ (field r) y) - (r y).mat)
      (fun _ hy _ hd => (disc_strip (hw hy hd)).sub (hr.wide hy hd).snd.snd.snd)
      (fun _ hw _ hy hy' => (hr.patch H hg hw hy hy').2) hx

end Reader
end

end StableCascade.MaterialKernel

end

end OAI.MathematicalPhysics.NavierStokes
