module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Tail.Boyer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.CBall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Field
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Finite Taylor bookkeeping for the density construction

The ledger records smooth expansions at the scale parameter `t` zero,
with powers 0, 2, 3, 4, 5 and smooth remainder starting at 6 (`High`)
or only specifying coefficients through order 3 (`Low`). Coefficients
needn't be independent of `t`; this ledger is for estimates, not for
defining Taylor jets.

Also track smoothness in all parameters. Thus one may differentiate an
expansion spatially. This makes the argument with small errors in any
fixed number of derivatives the same algebra as the pointwise one.

Then implement that argument for the Kerr family with bent slices. Main
outputs `Book.Pass.h_exp`, `Book.Pass.k_exp` (order 5 with smooth
remainder, joint in parameters), and the conversion lemmas for estimates
(`Factor` and its lemmas below). In particular we
compute ALL terms needed at order 5 in the second form, including the
tilt-times-mass term that carries linear momentum. Cf. the exterior flux
calculation in Ig1; here we generate the full 10-parameter family of
charges on the exterior side in the gluing scale.

Discharges `TailAPI`. Gets the actual vacuum statement from Boyer
and the Gauss–Codazzi identities. Converts Ledger expansions into
uniform estimates by the smooth factors on compact shells.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Tail

open scoped VacuumCollapse.Extensions.Matrix RealArith

set_option autoImplicit false
sb_fix_matrix

set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions

open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
open _root_.Filter _root_.Set

structure Book (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  pt : P × V 3
  t : P → ℝ
  smooth : ContDiffAt ℝ ∞ t pt.1
  zero : t pt.1 = 0

namespace Book

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (B : Book P)

local notation "X" => P × V 3

structure High (f a b c d e : X → ℝ) : Prop where
  ca : ContDiffAt ℝ ∞ a B.pt
  cb : ContDiffAt ℝ ∞ b B.pt
  cc : ContDiffAt ℝ ∞ c B.pt
  cd : ContDiffAt ℝ ∞ d B.pt
  ce : ContDiffAt ℝ ∞ e B.pt
  error : ∃ r : X → ℝ, ContDiffAt ℝ ∞ r B.pt ∧
    f =ᶠ[𝓝 B.pt] fun x =>
      let t := B.t x.1
      a x + t^2 * b x + t^3 * c x + t^4 * d x + t^5 * e x + t^6 * r x

def Low (f a b c : X → ℝ) : Prop := ∃ d e, B.High f a b c d e

variable {f a b c d e g a' b' c' d' e' : P × V 3 → ℝ}

lemma ct : ContDiffAt ℝ ∞ (fun x => B.t x.1) B.pt := by
  have := B.smooth.comp B.pt contDiffAt_fst
  exact this

variable {B}

lemma High.low (h : B.High f a b c d e) : B.Low f a b c := ⟨_, _, h⟩

lemma High.smooth (h : B.High f a b c d e) : ContDiffAt ℝ ∞ f B.pt := by
  obtain ⟨_, cr, eq⟩ := h.error
  have t := B.ct
  apply ContDiffAt.congr_of_eventuallyEq _ eq
  exact ((((h.ca.add ((t.pow _).mul h.cb)).add ((t.pow _).mul h.cc)).add
    ((t.pow _).mul h.cd)).add ((t.pow _).mul h.ce)).add ((t.pow _).mul cr)

lemma High.atPt (h : B.High f a b c d e) : f B.pt = a B.pt := by
  obtain ⟨_, _, eq⟩ := h.error
  simpa [B.zero] using eq.self_of_nhds

lemma Low.smooth (h : B.Low f a b c) : ContDiffAt ℝ ∞ f B.pt :=
  let ⟨_, _, hh⟩ := h; hh.smooth

lemma Low.atPt (h : B.Low f a b c) : f B.pt = a B.pt :=
  let ⟨_, _, hh⟩ := h; hh.atPt

lemma Low.ca (h : B.Low f a b c) : ContDiffAt ℝ ∞ a B.pt :=
  let ⟨_, _, hh⟩ := h; hh.ca

lemma Low.cb (h : B.Low f a b c) : ContDiffAt ℝ ∞ b B.pt :=
  let ⟨_, _, hh⟩ := h; hh.cb

lemma Low.cc (h : B.Low f a b c) : ContDiffAt ℝ ∞ c B.pt :=
  let ⟨_, _, hh⟩ := h; hh.cc

lemma High.change (h : B.High f a b c d e)
    (he : ∀ᶠ x in 𝓝 B.pt, f x = g x ∧ a x = a' x ∧ b x = b' x ∧ c x = c' x ∧
      d x = d' x ∧ e x = e' x) :
    B.High g a' b' c' d' e' := by
  obtain ⟨_, cr, eq⟩ := h.error
  refine ⟨h.ca.congr_of_eventuallyEq (he.mono fun _ w => w.2.1.symm),
    h.cb.congr_of_eventuallyEq (he.mono fun _ w => w.2.2.1.symm),
    h.cc.congr_of_eventuallyEq (he.mono fun _ w => w.2.2.2.1.symm),
    h.cd.congr_of_eventuallyEq (he.mono fun _ w => w.2.2.2.2.1.symm),
    h.ce.congr_of_eventuallyEq (he.mono fun _ w => w.2.2.2.2.2.symm),
    _, cr, ?_⟩
  filter_upwards [he, eq] with x ⟨hf, ha, hb, hc, hd, he⟩ eq
  rwa [← hf, ← ha, ← hb, ← hc, ← hd, ← he]

lemma Low.change (h : B.Low f a b c)
    (he : ∀ᶠ x in 𝓝 B.pt, f x = g x ∧ a x = a' x ∧ b x = b' x ∧ c x = c' x) :
    B.Low g a' b' c' := by
  obtain ⟨d, e, h⟩ := h
  refine ⟨d, e, h.change ?_⟩
  filter_upwards [he] with x ⟨hf, ha, hb, hc⟩
  exact ⟨hf, ha, hb, hc, rfl, rfl⟩

lemma High.coeff (h : B.High f a b c d e)
    (he : ∀ᶠ x in 𝓝 B.pt, a x = a' x ∧ b x = b' x ∧ c x = c' x ∧ d x = d' x ∧ e x = e' x) :
    B.High f a' b' c' d' e' :=
  h.change (he.mono fun _ w => ⟨rfl, w⟩)

lemma Low.coeff (h : B.Low f a b c)
    (he : ∀ᶠ x in 𝓝 B.pt, a x = a' x ∧ b x = b' x ∧ c x = c' x) :
    B.Low f a' b' c' :=
  h.change (he.mono fun _ w => ⟨rfl, w⟩)

lemma High.congr (h : B.High f a b c d e) (he : f =ᶠ[𝓝 B.pt] g) :
    B.High g a b c d e :=
  h.change (he.mono fun _ w => ⟨w, rfl, rfl, rfl, rfl, rfl⟩)

lemma Low.congr (h : B.Low f a b c) (he : f =ᶠ[𝓝 B.pt] g) :
    B.Low g a b c :=
  h.change (he.mono fun _ w => ⟨w, rfl, rfl, rfl⟩)

/-! ### Ledger algebra -/

variable (B)

lemma atom (ha : ContDiffAt ℝ ∞ a B.pt) : B.High a a 0 0 0 0 :=
  ⟨ha, contDiffAt_const, contDiffAt_const, contDiffAt_const, contDiffAt_const,
   0, contDiffAt_const, .of_forall fun x => by simp⟩

lemma const (r : ℝ) : B.High (fun _ => r) (fun _ => r) 0 0 0 0 :=
  B.atom contDiffAt_const

lemma at2 (hb : ContDiffAt ℝ ∞ b B.pt) :
    B.High (fun x => B.t x.1 ^ 2 * b x) 0 b 0 0 0 :=
  ⟨contDiffAt_const, hb, contDiffAt_const, contDiffAt_const, contDiffAt_const,
   0, contDiffAt_const, .of_forall fun x => by simp⟩

lemma at3 (hc : ContDiffAt ℝ ∞ c B.pt) :
    B.High (fun x => B.t x.1 ^ 3 * c x) 0 0 c 0 0 :=
  ⟨contDiffAt_const, contDiffAt_const, hc, contDiffAt_const, contDiffAt_const,
   0, contDiffAt_const, .of_forall fun x => by simp⟩

lemma base (ha : ContDiffAt ℝ ∞ a B.pt) (hb : ContDiffAt ℝ ∞ b B.pt)
    (hc : ContDiffAt ℝ ∞ c B.pt) :
    B.Low (fun x => a x + B.t x.1 ^ 2 * b x + B.t x.1 ^ 3 * c x) a b c :=
  ⟨0, 0, ha, hb, hc, contDiffAt_const, contDiffAt_const,
   0, contDiffAt_const, .of_forall fun x => by simp⟩

variable {B}

lemma High.add (h : B.High f a b c d e) (k : B.High g a' b' c' d' e') :
    B.High (fun x => f x + g x) (a+a') (b+b') (c+c') (d+d') (e+e') := by
  obtain ⟨_, hr, er⟩ := h.error
  obtain ⟨_, hs, es⟩ := k.error
  refine ⟨h.ca.add k.ca, h.cb.add k.cb, h.cc.add k.cc, h.cd.add k.cd, h.ce.add k.ce,
    _, hr.add hs, ?_⟩
  filter_upwards [er, es] with x hx hy
  simp only [hx, hy, Pi.add_apply]
  rarith

lemma High.neg (h : B.High f a b c d e) :
    B.High (fun x => -f x) (-a) (-b) (-c) (-d) (-e) := by
  obtain ⟨_, hr, er⟩ := h.error
  refine ⟨h.ca.neg, h.cb.neg, h.cc.neg, h.cd.neg, h.ce.neg, _, hr.neg, ?_⟩
  filter_upwards [er] with x hx
  simp only [hx, Pi.neg_apply]
  rarith

lemma High.sub (h : B.High f a b c d e) (k : B.High g a' b' c' d' e') :
    B.High (fun x => f x - g x) (a-a') (b-b') (c-c') (d-d') (e-e') := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma High.mul (h : B.High f a b c d e) (k : B.High g a' b' c' d' e') :
    B.High (fun x => f x * g x) (a*a') (a*b'+b*a') (a*c'+c*a')
      (a*d'+b*b'+d*a') (a*e'+b*c'+c*b'+e*a') := by
  refine ⟨h.ca.mul k.ca, (h.ca.mul k.cb).add (h.cb.mul k.ca),
    (h.ca.mul k.cc).add (h.cc.mul k.ca),
    ((h.ca.mul k.cd).add (h.cb.mul k.cb)).add (h.cd.mul k.ca),
    (((h.ca.mul k.ce).add (h.cb.mul k.cc)).add (h.cc.mul k.cb)).add (h.ce.mul k.ca),
    ?_⟩
  obtain ⟨_, hr, er⟩ := h.error
  obtain ⟨_, hs, es⟩ := k.error
  -- Remainder by grouping the tail of each product row (r*g, a*s,
  -- b*tail4, c*tail3 and (d+te)*tail2).
  have t := B.ct
  have tail4 := k.cd.add (t.mul (k.ce.add (t.mul hs)))
  have tail3 := k.cc.add (t.mul tail4)
  have tail2 := k.cb.add (t.mul tail3)
  have rem := ((((hr.mul k.smooth).add (h.ca.mul hs)).add (h.cb.mul tail4)).add
    (h.cc.mul tail3)).add ((h.cd.add (t.mul h.ce)).mul tail2)
  refine ⟨_, rem, ?_⟩
  filter_upwards [er, es] with x hx hy
  simp only [hx, hy, Pi.add_apply, Pi.mul_apply]
  rarith

lemma Low.add (h : B.Low f a b c) (k : B.Low g a' b' c') :
    B.Low (fun x => f x + g x) (a+a') (b+b') (c+c') :=
  let ⟨_, _, hh⟩ := h; let ⟨_, _, kk⟩ := k; (hh.add kk).low

lemma Low.neg (h : B.Low f a b c) :
    B.Low (fun x => -f x) (-a) (-b) (-c) :=
  let ⟨_, _, hh⟩ := h; hh.neg.low

lemma Low.sub (h : B.Low f a b c) (k : B.Low g a' b' c') :
    B.Low (fun x => f x - g x) (a-a') (b-b') (c-c') :=
  let ⟨_, _, hh⟩ := h; let ⟨_, _, kk⟩ := k; (hh.sub kk).low

lemma Low.mul (h : B.Low f a b c) (k : B.Low g a' b' c') :
    B.Low (fun x => f x * g x) (a*a') (a*b'+b*a') (a*c'+c*a') :=
  let ⟨_, _, hh⟩ := h; let ⟨_, _, kk⟩ := k; (hh.mul kk).low

lemma Low.both (h : B.Low f 0 b c) (k : B.Low g 0 b' c') :
    B.High (fun x => f x * g x) 0 0 0 (b*b') (b*c'+c*b') := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, k⟩ := k
  simpa using h.mul k

lemma High.mulLow (h : B.High f 0 b c d e) (k : B.Low g a' b' c') :
    B.High (fun x => f x * g x) 0 (b*a') (c*a')
      (b*b'+d*a') (b*c'+c*b'+e*a') := by
  obtain ⟨_, _, k⟩ := k
  simpa using h.mul k

lemma Low.mulHigh (h : B.Low f a b c) (k : B.High g 0 b' c' d' e') :
    B.High (fun x => f x * g x) 0 (a*b') (a*c')
      (a*d'+b*b') (a*e'+b*c'+c*b') := by
  obtain ⟨_, _, h⟩ := h
  simpa using h.mul k

lemma High.sum {ι : Type*} {F A U C D E : ι → X → ℝ}
    (s : Finset ι)
    (h : ∀ i, B.High (F i) (A i) (U i) (C i) (D i) (E i)) :
    B.High (fun x => ∑ i ∈ s, F i x) (fun x => ∑ i ∈ s, A i x)
      (fun x => ∑ i ∈ s, U i x) (fun x => ∑ i ∈ s, C i x)
      (fun x => ∑ i ∈ s, D i x) (fun x => ∑ i ∈ s, E i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact B.const 0
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma Low.sum {ι : Type*} {F A U C : ι → X → ℝ}
    (s : Finset ι)
    (h : ∀ i, B.Low (F i) (A i) (U i) (C i)) :
    B.Low (fun x => ∑ i ∈ s, F i x) (fun x => ∑ i ∈ s, A i x)
      (fun x => ∑ i ∈ s, U i x) (fun x => ∑ i ∈ s, C i x) := by
  choose d e h using h
  exact (High.sum s h).low

/-! ### Two residual formulas -/

lemma Low.inv (h : B.Low f a b c) (ha : a B.pt ≠ 0) :
    B.Low (fun x => (f x)⁻¹) (fun x => (a x)⁻¹)
      (fun x => -b x / a x ^ 2) (fun x => -c x / a x ^ 2) := by
  -- Try the candidate and divide the residual by f.
  have hf : f B.pt ≠ 0 := h.atPt.trans_ne ha
  have den := h.ca.pow 2
  let g (x : X) :=
    (a x)⁻¹ + B.t x.1 ^ 2 * (-b x / a x ^ 2) + B.t x.1 ^ 3 * (-c x / a x ^ 2)
  have cand : B.Low g (fun x => (a x)⁻¹) (fun x => -b x / a x ^ 2)
      (fun x => -c x / a x ^ 2) :=
    B.base (h.ca.inv ha) (h.cb.neg.div den (pow_ne_zero 2 ha))
      (h.cc.neg.div den (pow_ne_zero 2 ha))
  have res : B.Low (fun x => f x * g x - 1) 0 0 0 := by
    apply ((h.mul cand).sub (B.const 1).low).coeff
    filter_upwards [h.ca.continuousAt.eventually_ne ha] with x hx
    simp
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> rarith
  apply (cand.sub (res.mul (B.atom (h.smooth.inv hf)).low)).change
  filter_upwards [h.smooth.continuousAt.eventually_ne hf] with x hx
  simp
  field_simp
  rarith

lemma Low.sqrt (h : B.Low f a b c) (ha : 0 < a B.pt) :
    B.Low (fun x => √(f x)) (fun x => √(a x))
      (fun x => b x / (2*√(a x))) (fun x => c x / (2*√(a x))) := by
  have hf : 0 < f B.pt := h.atPt.symm ▸ ha
  let g (x : X) :=
    √(a x) + B.t x.1 ^ 2 * (b x / (2*√(a x))) + B.t x.1 ^ 3 * (c x / (2*√(a x)))
  have den := (contDiffAt_const (c := (2:ℝ))).mul (h.ca.sqrt ha.ne')
  have dne : 2*√(a B.pt) ≠ 0 := by positivity
  have cand : B.Low g (fun x => √(a x)) (fun x => b x / (2*√(a x)))
      (fun x => c x / (2*√(a x))) :=
    B.base (h.ca.sqrt ha.ne') (h.cb.div den dne) (h.cc.div den dne)
  have res : B.Low (fun x => g x * g x - f x) 0 0 0 := by
    apply ((cand.mul cand).sub h).coeff
    filter_upwards [h.ca.continuousAt.eventually (lt_mem_nhds ha)] with x hx
    change 0 < a x at hx
    simp [Real.mul_self_sqrt hx.le]
    constructor <;> field_simp <;> rarith
  have dd := cand.smooth.add (h.smooth.sqrt hf.ne')
  have hn : g B.pt + √(f B.pt) ≠ 0 := by rw [cand.atPt]; positivity
  apply (cand.sub (res.mul (B.atom (dd.inv hn)).low)).change
  filter_upwards [dd.continuousAt.eventually_ne hn,
    h.smooth.continuousAt.eventually (lt_mem_nhds hf)] with x hx hp
  change 0 < f x at hp
  simp
  field_simp
  rarith [Real.sq_sqrt hp.le]

/-! ### Spatial differentiation -/

def partialSpace (f : X → ℝ) (i : Fin 3) (x : X) : ℝ := pd i (fun y => f (x.1, y)) x.2

lemma cd_partialSpace (hf : ContDiffAt ℝ ∞ f B.pt) (i : Fin 3) :
    ContDiffAt ℝ ∞ (partialSpace f i) B.pt :=
  cd_pd (f := fun x y => f (x, y)) hf (by simp) i

lemma space_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : X → F} {p : X} (h : ContDiffAt ℝ ∞ g p) :
    ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ (fun y => g (x.1, y)) x.2 := by
  filter_upwards [(h.of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)).eventually (by decide)] with x hx
  have := (hx.differentiableAt (by decide)).comp x.2 (f := fun y => (x.1, y))
    ((differentiableAt_const x.1).prodMk differentiableAt_id)
  exact this

lemma High.partialSpace (h : B.High f a b c d e) (i : Fin 3) :
    B.High (partialSpace f i) (partialSpace a i) (partialSpace b i)
      (partialSpace c i) (partialSpace d i) (partialSpace e i) := by
  obtain ⟨r, cr, er⟩ := h.error
  refine ⟨cd_partialSpace h.ca i, cd_partialSpace h.cb i, cd_partialSpace h.cc i,
    cd_partialSpace h.cd i, cd_partialSpace h.ce i, _, cd_partialSpace cr i, ?_⟩
  filter_upwards [space_diff h.ca, space_diff h.cb, space_diff h.cc, space_diff h.cd,
    space_diff h.ce, space_diff cr, er.eventuallyEq_nhds] with x da db dc dd de dr he
  have ht : Tendsto (fun y => (x.1, y)) (𝓝 x.2) (𝓝 x) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ((he.comp_tendsto ht).pd_eq (i := i)).trans ?_
  dsimp only [Function.comp_def, Book.partialSpace]
  simp (disch := repeat' first | assumption | apply DifferentiableAt.fun_add |
      apply DifferentiableAt.const_mul) only [pd_fun_add, pd_const_mul]

lemma Low.partialSpace (h : B.Low f a b c) (i : Fin 3) :
    B.Low (partialSpace f i) (partialSpace a i) (partialSpace b i)
      (partialSpace c i) :=
  let ⟨_, _, hh⟩ := h; (hh.partialSpace i).low

end Book

namespace Book

/-! ### Second fundamental form

Here we do the formal part of expanding the second fundamental form:
given the general shape of the expansion of the stationary metric, read
off the coefficients (still expressed in terms of spatial derivatives
of coefficients).
-/

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "X" => P × V 3
local notation "I" => (1 : Mat 3 3)

/-- Input expansion for the second fundamental form. Need the high order
terms only in the cross components. In the application `d` is the
gradient of the bend, `w` comes from the spin, and `q` is the leading
Schwarzschild coefficient. -/
structure Pattern (B : Book P) (g : X → Mat 4 4) (q : X → ℝ) (d w : X → V 3) : Prop where
  symm (x : X) : (g x).IsSymm
  time : B.Low (fun x => g x 0 0) (fun _ => -1) q 0
  cross (i : Fin 3) : B.High (fun x => g x i.succ 0) 0 0
    (fun x => -d x i) (fun x => w x i) (fun x => q x * d x i)
  space (i j : Fin 3) : B.Low (fun x => g x i.succ j.succ) (fun _ => I i j)
    (fun x => q x * I i j) 0

namespace Pattern

variable {B : Book P} {g : P × V 3 → Mat 4 4} {q : P × V 3 → ℝ}
  {d w : P × V 3 → V 3} (h : B.Pattern g q d w)
include h

lemma cross' (i : Fin 3) :
    B.Low (fun x => g x 0 i.succ) 0 0 (fun x => -d x i) :=
  (h.cross i).low.congr (.of_forall fun x => (h.symm x).apply ..)

lemma smooth : ContDiffAt ℝ ∞ g B.pt := by
  refine contDiffAt_matrix.2 fun i j => ?_
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact h.time.smooth
  · exact (h.cross' _).smooth
  · exact (h.cross _).smooth
  · exact (h.space _ _).smooth

lemma atPt : g B.pt = eta 4 := by
  ext i j
  rw [eta_apply]
  cases i using Fin.cases <;> cases j using Fin.cases
  · simpa using h.time.atPt
  · rename_i j
    simpa [(Fin.succ_ne_zero j).symm] using (h.cross' j).atPt
  · rename_i i
    simpa using (h.cross i).atPt
  · rename_i i j
    simpa [Matrix.one_apply] using (h.space i j).atPt

lemma sliced : ∀ᶠ x in 𝓝 B.pt, Sliced (g x) :=
  h.smooth.continuousAt.tendsto.eventually_sliced (h.atPt.symm ▸ sliced_eta _)
    (.of_forall h.symm)

lemma cd_d (i : Fin 3) : ContDiffAt ℝ ∞ (fun x => d x i) B.pt := by
  simpa using (h.cross i).cc.neg

lemma invRow :
    B.Low (fun x => (g x)⁻¹ 0 0) (fun _ => -1) (fun x => -q x) 0 ∧
    ∀ i : Fin 3, B.Low (fun x => (g x)⁻¹ 0 i.succ) 0 0 (fun x => -d x i) := by
  -- Again take a candidate and correct the residual.
  let c (x : X) : V 4 := tx (-2 - g x 0 0) (fun i => g x i.succ 0)
  let r (x : X) : V 4 := Pi.single 0 1 - c x ᵥ* g x
  have t : B.Low (fun x => c x 0) (fun _ => -1) (fun x => -q x) 0 := by
    apply ((B.const (-2)).low.sub h.time).coeff
    exact .of_forall fun _ => by norm_num
  have s (i : Fin 3) : B.Low (fun x => c x i.succ) 0 0 (fun x => -d x i) :=
    (h.cross i).low
  have res (j : Fin 4) : B.Low (fun x => r x j) 0 0 0 := by
    simp only [r, Pi.sub_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ (n := 3)]
    cases j using Fin.cases with
    | zero =>
      simp only [Pi.single_eq_same]
      apply ((B.const 1).low.sub ((t.mul h.time).add
        (Low.sum _ fun i => (s i).mul (h.cross i).low))).coeff
      exact .of_forall fun _ => by simp
    | succ j =>
      simp only [Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
      apply ((B.const 0).low.sub ((t.mul (h.cross' j)).add
        (Low.sum _ fun i => (s i).mul (h.space i j)))).coeff
      exact .of_forall fun _ => by simp [Matrix.one_apply]
  have adj (j : Fin 4) : B.Low (fun x => (r x ᵥ* (g x)⁻¹) j) 0 0 0 := by
    have cm := h.smooth.matrix_inv h.sliced.self_of_nhds.det_ne
    refine (Low.sum Finset.univ fun i => (res i).mul
      (B.atom (cm.matrix_elem i j)).low).coeff ?_
    exact .of_forall fun _ => by simp
  have lift {a b u : X → ℝ} (j : Fin 4) (hc : B.Low (fun x => c x j) a b u) :
      B.Low (fun x => (g x)⁻¹ 0 j) a b u := by
    apply (hc.add (adj j)).change
    filter_upwards [h.sliced] with x hx
    simp only [r, Matrix.sub_vecMul, Matrix.single_vecMul, one_smul,
      Matrix.vecMul_vecMul, mat_mul_inv hx.det_ne, Matrix.vecMul_one,
      Pi.sub_apply]
    simp
  exact ⟨lift _ t, fun i => lift _ (s i)⟩

lemma lapse :
    B.Low (fun x => sliceLapse (g x)) (fun _ => 1) (fun x => -q x / 2) 0 := by
  have l := (h.invRow.1.neg.sqrt (by simp)).inv (by simp)
  apply l.coeff
  exact .of_forall fun _ => by simp; rarith

end Pattern

def strain (d : X → V 3) (x : X) (i j : Fin 3) : ℝ :=
  (partialSpace (fun y => d y j) i x + partialSpace (fun y => d y i) j x) / 2

def slope (q : X → ℝ) (x : X) : V 3 := fun i => partialSpace q i x

def mix (q : X → ℝ) (d : X → V 3) (x : X) (i j : Fin 3) : ℝ :=
  slope q x i * d x j + slope q x j * d x i

namespace Pattern

variable {B : Book P} {g : P × V 3 → Mat 4 4} {q : P × V 3 → ℝ}
  {d w : P × V 3 → V 3} (h : B.Pattern g q d w)
include h

lemma W_exp (i j : Fin 3) :
    B.High (fun x => W (fun y => g (x.1, y)) x.2 i j) 0 0
      (fun x => -2 * strain d x i j) (fun x => 2 * strain w x i j)
      (fun x => 2 * q x * strain d x i j + mix q d x i j) := by
  apply (((h.cross j).partialSpace i).add ((h.cross i).partialSpace j)).coeff
  filter_upwards [space_diff h.time.cb, space_diff (h.cd_d i), space_diff (h.cd_d j)]
    with x dq di dj
  simp only [strain, mix, slope, Pi.add_apply, partialSpace, Pi.zero_apply,
    pd_const, pd_fun_neg, pd_fun_mul dq di, pd_fun_mul dq dj, Prod.mk.eta]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rarith

lemma H_exp (i j l : Fin 3) :
    B.Low (fun x => H (fun y => g (x.1, y)) x.2 i j l) 0
      (fun x => slope q x i * I j l + slope q x j * I i l - slope q x l * I i j) 0 := by
  apply ((((h.space j l).partialSpace i).add ((h.space i l).partialSpace j)).sub
    ((h.space i j).partialSpace l)).coeff
  filter_upwards [space_diff h.time.cb] with x dq
  simp only [slope, Pi.add_apply, Pi.sub_apply, partialSpace, Pi.zero_apply, pd_const,
    pd_fun_mul dq (differentiableAt_const _), mul_zero, add_zero, sub_zero, and_self]

lemma H_sum (i j : Fin 3) :
    B.High (fun x => ∑ l : Fin 3, (g x)⁻¹ 0 l.succ * H (fun y => g (x.1, y)) x.2 i j l)
      0 0 0 0 (fun x => -mix q d x i j + (d x ⬝ᵥ slope q x) * I i j) := by
  apply (High.sum Finset.univ fun l => (h.invRow.2 l).both (h.H_exp i j l)).coeff
  refine .of_forall fun x => ?_
  simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, true_and, dotProduct, mix]
  simp only [mul_sub, mul_add, ← mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
  simp [Matrix.one_apply]
  rarith

lemma timeTerm (i j : Fin 3) :
    B.High (fun x => (g x)⁻¹ 0 0 * W (fun y => g (x.1, y)) x.2 i j)
      0 0 (fun x => 2 * strain d x i j) (fun x => -2 * strain w x i j)
      (fun x => -mix q d x i j) := by
  apply (h.invRow.1.mulHigh (h.W_exp i j)).coeff
  exact .of_forall fun x => by simp; rarith

lemma cut_exp [SecondAPI] (i j : Fin 3) :
    B.High (fun x => (cut (fun y => g (x.1, y)) x.2).2 i j)
      0 0 (fun x => strain d x i j) (fun x => -strain w x i j)
      (fun x => -q x / 2 * strain d x i j - mix q d x i j + (d x ⬝ᵥ slope q x) / 2 * I i j) := by
  have hsum := ((h.timeTerm i j).add (h.H_sum i j))
  simp only [add_zero] at hsum
  apply (h.lapse.mulHigh ((B.const (2⁻¹)).low.mulHigh hsum)).change
  filter_upwards [h.sliced, space_diff h.smooth] with x hs dx
  refine ⟨(cut_snd dx hs i j).symm, ?_⟩
  simp only [Pi.add_apply, Pi.zero_apply, Pi.mul_apply, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rarith

end Pattern
end Book

/-! ## The Kerr expansion

Physical dyadic scale is `t^-2`; below, all coordinates and parameters
in the ledger are at unit scale unless otherwise specified. The
adjustable parameters `(u, v, z, a)` are mass offset (from given `m`),
tilt, center and spin; in physical coordinates the parameters are
`(m+t³u, t³v, z, a)` in the main gluing region. -/

def farSheet (t m u : ℝ) (v z a : V 3) : V 3 → Mat 4 4 :=
  sheet (t^2 * (m + t^3 * u)) (t^2 • z) (t^2 • a) t v

def far (t m u : ℝ) (v z a : V 3) : Data := cut (farSheet t m u v z a)

/-! ### Coefficients -/

local notation "I" => (1 : Mat 3 3)

def leading (m : ℝ) (x : V 3) := 2 * m / rad x

def h4 (m : ℝ) (z a x : V 3) (i j : Fin 3) : ℝ :=
  let n := dir x
  let b := a ⨯₃ n
  ((2*m*(z ⬝ᵥ n) + m^2 + (a ⬝ᵥ n)^2) * I i j +
    (m^2 - a ⬝ᵥ a) * n i * n j + b i * b j) / (rad x)^2

def k3 (v x : V 3) (i j : Fin 3) : ℝ :=
  (pd i (fun y => bank v y j) x + pd j (fun y => bank v y i) x) / 2

def k4 (m : ℝ) (a x : V 3) (i j : Fin 3) : ℝ :=
  let n := dir x
  let b := a ⨯₃ n
  (-3) * m / rad x^3 * (n i * b j + n j * b i)

def k5 (m : ℝ) (v x : V 3) (i j : Fin 3) : ℝ :=
  let n := dir x
  let d := bank v x
  (-m) / rad x * k3 v x i j +
    m / rad x^2 * (2 * (n i * d j + n j * d i) - (d ⬝ᵥ n) * I i j)

lemma k3_zero {v x : V 3} (h : v = 0 ∨ rad x < 6/5) (i j : Fin 3) :
    k3 v x i j = 0 := by
  have e : bank v =ᶠ[𝓝 x] fun _ => v := by
    rcases h with rfl|h
    · exact .of_forall fun _ => bank_zero (.inl rfl)
    · filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact bank_flat hy v
  have ee (l : Fin 3) : (fun y => bank v y l) =ᶠ[𝓝 x] fun _ => v l :=
    e.mono fun _ hy => congrFun hy l
  rw [k3, (ee j).pd_eq, (ee i).pd_eq, pd_const, pd_const, zero_add, zero_div]

/-- Order-4 cross coefficient. -/
def spinTerm (m : ℝ) (a x : V 3) : V 3 := (-2*m / rad x^3) • (a ⨯₃ x)

lemma fderiv_invrad {x : V 3} (hx : x ≠ 0) :
    fderiv ℝ (fun y => (rad y)⁻¹) x = (-(rad x^2)⁻¹) • fderiv ℝ rad x :=
  ((hasDerivAt_inv (rad_pos_iff.mpr hx).ne').comp_hasFDerivAt x
    (differentiableAt_rad hx).hasFDerivAt).fderiv

lemma pd_leading (m : ℝ) {x : V 3} (hx : x ≠ 0) (i : Fin 3) :
    pd i (leading m) x = (-2*m / rad x^2) * dir x i := by
  unfold leading
  simp only [div_eq_mul_inv]
  rw [pd_const_mul, pd, fderiv_invrad hx, smul_apply,
    fderiv_rad hx, dotProduct_single, mul_one, smul_eq_mul]
  rarith

lemma pd_spinTerm (m : ℝ) (a : V 3) {x : V 3} (hx : x ≠ 0) (i j : Fin 3) :
    pd i (fun y => spinTerm m a y j) x =
      (6*m / rad x^3) * dir x i * (a ⨯₃ dir x) j +
        (-2*m / rad x^3) * (a ⨯₃ (Pi.single i 1)) j := by
  have df : DifferentiableAt ℝ (fun y => (rad y)⁻¹) x :=
    (differentiableAt_rad hx).inv (rad_pos_iff.mpr hx).ne'
  have dg : DifferentiableAt ℝ (fun y => a ⨯₃ y) x := (crossL a).differentiableAt
  simp only [spinTerm, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, ← inv_pow]
  have dx : pd i (fun y => a ⨯₃ y) x = a ⨯₃ (Pi.single i 1) := by
    change fderiv ℝ (crossL a) x (Pi.single i 1) = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  rw [pd_fun_mul ((df.fun_pow 3).const_mul _) (differentiableAt_pi.1 dg j),
    pd_apply dg, dx, pd_const_mul, pd, fderiv_fun_pow _ df, fderiv_invrad hx,
    smul_apply, smul_apply, fderiv_rad hx, dotProduct_single, mul_one]
  simp only [dir, map_smul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ← inv_pow]
  norm_num only [Nat.reduceSubDiff, Nat.cast_ofNat]
  rarith

lemma cross_skew (a : V 3) (i j : Fin 3) :
    (a ⨯₃ Pi.single i 1) j = -(a ⨯₃ Pi.single j 1) i := by
  have h := triple_product_permutation (Pi.single i 1) (Pi.single j 1) a
  rw [single_dotProduct, single_dotProduct, ← cross_anticomm, Pi.neg_apply] at h
  rarith [h]

/-! ### Assemble the expansion -/

namespace Book

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "X" => P × V 3

structure Pass (B : Book P) where
  m : P → ℝ
  u : P → ℝ
  v : P → V 3
  z : P → V 3
  a : P → V 3
  off : B.pt.2 ≠ 0
  cm : ContDiffAt ℝ ∞ (fun x => m x.1) B.pt
  cu : ContDiffAt ℝ ∞ (fun x => u x.1) B.pt
  cv : ContDiffAt ℝ ∞ (fun x => v x.1) B.pt
  cz : ContDiffAt ℝ ∞ (fun x => z x.1) B.pt
  ca : ContDiffAt ℝ ∞ (fun x => a x.1) B.pt

namespace Pass

variable {B : Book P} (C : B.Pass)

def mass (x : X) := B.t x.1^2 * (C.m x.1 + B.t x.1^3 * C.u x.1)
def y (x : X) := x.2 - B.t x.1^2 • C.z x.1
def S (x : X) := shape (C.mass x) (B.t x.1^2 • C.a x.1) (C.y x)
def Q (x : X) := leading (C.m x.1) x.2
def g (x : X) := farSheet (B.t x.1) (C.m x.1) (C.u x.1) (C.v x.1) (C.z x.1) (C.a x.1) x.2
def d (x : X) := bank (C.v x.1) x.2
def w (x : X) := spinTerm (C.m x.1) (C.a x.1) x.2

include C in
lemma pos : 0 < rad B.pt.2 := rad_pos_iff.2 C.off

include C in
lemma ne : ∀ᶠ x in 𝓝 B.pt, x.2 ≠ 0 :=
  continuous_snd.continuousAt.eventually_ne C.off

lemma y_exp (i : Fin 3) :
    B.Low (fun x => C.y x i) (fun x => x.2 i) (fun x => -C.z x.1 i) 0 := by
  have hx : ContDiffAt ℝ ∞ (fun x => x.2 i) B.pt :=
    contDiffAt_pi.1 contDiffAt_snd i
  apply (((B.atom hx).sub (B.at2 (contDiffAt_pi.1 C.cz i))).low).change
  exact .of_forall fun _ => by simp [y]

lemma rad_exp :
    B.Low (fun x => rad (C.y x)) (fun x => rad x.2) (fun x => -(C.z x.1 ⬝ᵥ dir x.2)) 0 := by
  have h2 : B.Low (fun x => C.y x ⬝ᵥ C.y x) (fun x => x.2 ⬝ᵥ x.2)
      (fun x => -2 * (C.z x.1 ⬝ᵥ x.2)) 0 := by
    apply (Low.sum Finset.univ fun i => (C.y_exp i).mul (C.y_exp i)).coeff
    refine .of_forall fun _ => ?_
    simp [dotProduct, Finset.sum_add_distrib, mul_comm]
    rarith
  apply (h2.sqrt (by rw [← rad_sq]; exact sq_pos_of_pos C.pos)).coeff
  refine .of_forall fun x => ⟨rfl, ?_, by simp⟩
  rw [dir, dotProduct_smul, smul_eq_mul, rad]
  rw [div_mul_eq_div_div]
  rarith

lemma ir_exp :
    B.Low (fun x => (rad (C.y x))⁻¹) (fun x => (rad x.2)⁻¹)
      (fun x => (C.z x.1 ⬝ᵥ dir x.2) / rad x.2^2) 0 := by
  apply (C.rad_exp.inv C.pos.ne').coeff
  exact .of_forall fun _ => by simp

lemma mass_exp : B.High C.mass 0 (fun x => C.m x.1) 0 0 (fun x => C.u x.1) := by
  apply ((B.at2 (contDiffAt_const (c := (1:ℝ)))).mul
    ((B.atom C.cm).add (B.at3 C.cu))).change
  exact .of_forall fun _ => by simp [mass]

lemma q_exp :
    B.High (fun x => (C.S x).q) 0 (fun x => C.m x.1 / rad x.2) 0
      (fun x => C.m x.1 * (C.z x.1 ⬝ᵥ dir x.2) / rad x.2^2)
      (fun x => C.u x.1 / rad x.2) := by
  apply (C.mass_exp.mulLow C.ir_exp).change
  exact .of_forall fun _ => by simp [S, shape, div_eq_mul_inv, mul_assoc]

lemma β_exp (i : Fin 3) :
    B.Low (fun x => (C.S x).β i) 0 (fun x => (rad x.2)⁻¹ * C.a x.1 i) 0 := by
  apply (C.ir_exp.mul (B.at2 (contDiffAt_pi.1 C.ca i)).low).change
  exact .of_forall fun _ => by simp [S, shape]

lemma n_exp (i : Fin 3) :
    B.Low (fun x => (C.S x).n i) (fun x => dir x.2 i)
      (fun x => (rad x.2)⁻¹ * (-C.z x.1 i) + (C.z x.1 ⬝ᵥ dir x.2) / rad x.2^2 * x.2 i) 0 := by
  apply (C.ir_exp.mul (C.y_exp i)).change
  exact .of_forall fun _ => by simp [S, shape, dir]

lemma βn_exp :
    B.Low (fun x => (C.S x).β ⬝ᵥ (C.S x).n) 0
      (fun x => (rad x.2)⁻¹ * (C.a x.1 ⬝ᵥ dir x.2)) 0 := by
  apply (Low.sum Finset.univ fun i => (C.β_exp i).mul (C.n_exp i)).coeff
  exact .of_forall fun _ => by simp [dotProduct, mul_assoc, ← Finset.mul_sum]

lemma θ_exp (i : Fin 3) :
    B.Low (fun x => (C.S x).θ i) 0
      (fun x => (rad x.2)⁻¹ * (C.a x.1 ⨯₃ dir x.2) i) 0 := by
  have cyc (u v : V 3) : (u ⨯₃ v) i = u (i+1)*v (i+2) - u (i+2)*v (i+1) := by
    fin_cases i <;> rfl
  simp only [Shape.θ, cyc]
  apply (((C.β_exp _).mul (C.n_exp _)).sub ((C.β_exp _).mul (C.n_exp _))).coeff
  exact .of_forall fun _ => by simp [mul_sub, mul_assoc]

def anis (x : X) := (C.m x.1^2 - C.a x.1 ⬝ᵥ C.a x.1) / rad x.2^2

lemma σ_exp :
    B.High (fun x => (C.S x).σ) 1 C.Q 0
      (fun x => (2*C.m x.1*(C.z x.1 ⬝ᵥ dir x.2) + C.m x.1^2 +
        (C.a x.1 ⬝ᵥ dir x.2)^2) / rad x.2^2)
      (fun x => leading (C.u x.1) x.2) := by
  simp only [Shape.σ, pow_two]
  have h := (B.const 1).add C.q_exp
  apply ((h.mul h).add (C.βn_exp.both C.βn_exp)).coeff
  refine .of_forall fun _ => ?_
  simp [Q, leading, div_eq_mul_inv, pow_two]
  refine ⟨?_, ?_, ?_⟩ <;> rarith

lemma Δ_exp :
    B.High (fun x => (C.S x).Δ) 1 0 0 (-C.anis) 0 := by
  have h : B.High (fun x => (C.S x).β ⬝ᵥ (C.S x).β) 0 0 0
      (fun x => (rad x.2)⁻¹ * ((rad x.2)⁻¹ * (C.a x.1 ⬝ᵥ C.a x.1))) 0 := by
    apply (High.sum Finset.univ fun i => (C.β_exp i).both (C.β_exp i)).coeff
    refine .of_forall fun _ => ?_
    simp [dotProduct, Finset.mul_sum, mul_assoc]
    exact Finset.sum_congr rfl fun _ _ => by rarith
  simp only [Shape.Δ, pow_two]
  apply (((B.const 1).add h).sub (C.q_exp.low.both C.q_exp.low)).coeff
  exact .of_forall fun _ => by simp [anis, div_eq_mul_inv, pow_two]; rarith

lemma anis_exp :
    B.High (fun x => (C.S x).σ / (C.S x).Δ - (C.S x).σ) 0 0 0 C.anis 0 := by
  -- Factor out (1 - Δ).
  have h : B.High (fun x => 1 - (C.S x).Δ) 0 0 0 C.anis 0 :=
    ((B.const 1).sub C.Δ_exp).coeff (.of_forall fun _ => by simp)
  have hi := C.Δ_exp.low.inv (by simp)
  have hn : (C.S B.pt).Δ ≠ 0 := by simp [C.Δ_exp.atPt]
  apply (h.mulLow (C.σ_exp.low.mul hi)).change
  filter_upwards [C.Δ_exp.smooth.continuousAt.eventually_ne hn] with x hx
  simp
  field_simp

lemma drag_exp :
    B.Low (fun x => (C.S x).drag) 0 C.Q 0 := by
  simp only [Shape.drag, div_eq_mul_inv]
  have h := C.q_exp.low
  apply ((((B.const 2).low.mul h).mul ((B.const 1).low.add h)).mul
    (C.σ_exp.low.inv (by simp))).coeff
  exact .of_forall fun _ => by simp [Q, leading]; rarith

def leanBy (x : X) := B.t x.1^3 • C.d x

lemma g_eq (x : X) : C.g x = (C.S x).leaned (C.leanBy x) := sheet_leaned ..

lemma lean_exp (i : Fin 3) :
    B.High (fun x => C.leanBy x i) 0 0 (fun x => C.d x i) 0 0 :=
  B.at3 (contDiffAt_pi.1 (cd_bank C.cv contDiffAt_snd) i)

lemma diff_exp (i : Fin 3) :
    B.Low (fun x => C.leanBy x i - (C.S x).θ i) 0
      (fun x => -((rad x.2)⁻¹ * (C.a x.1 ⨯₃ dir x.2) i))
      (fun x => C.d x i) :=
  ((C.lean_exp i).low.sub (C.θ_exp i)).coeff (.of_forall fun _ => by simp)

lemma cross_exp (i : Fin 3) :
    B.High (fun x => C.g x i.succ 0) 0 0
      (fun x => -C.d x i) (fun x => C.w x i)
      (fun x => C.Q x * C.d x i) := by
  simp only [C.g_eq, Shape.leaned_cross]
  apply ((C.lean_exp i).neg.add (C.drag_exp.both (C.diff_exp i))).coeff
  refine .of_forall fun _ => ?_
  simp [w, spinTerm, Q, leading, dir]
  simp only [div_eq_mul_inv, ← inv_pow]
  rarith

lemma space_exp (i j : Fin 3) :
    B.High (fun x => C.g x i.succ j.succ) (fun _ => I i j)
      (fun x => C.Q x * I i j) 0
      (fun x => h4 (C.m x.1) (C.z x.1) (C.a x.1) x.2 i j)
      (fun x => leading (C.u x.1) x.2 * I i j) := by
  have h₁ := ((C.lean_exp i).low.both (C.lean_exp j).low).neg
  have h₂ := C.σ_exp.mul (B.const (I i j))
  have h₃ := (C.anis_exp.mulLow (C.n_exp i)).mulLow (C.n_exp j)
  have h₄ := (C.θ_exp i).both (C.θ_exp j)
  have h₅ := C.drag_exp.mulHigh ((C.diff_exp i).both (C.diff_exp j))
  simp only [C.g_eq, Shape.leaned_space]
  apply ((((h₁.add h₂).add h₃).add h₄).add h₅).coeff
  refine .of_forall fun _ => ?_
  simp [anis, h4, div_eq_mul_inv, pow_two]
  rarith

lemma pattern : B.Pattern C.g C.Q C.d C.w where
  symm x := sheet_symm ..
  time := by
    simp only [C.g_eq, Shape.leaned_time]
    apply ((B.const _).low.add C.drag_exp).coeff
    exact .of_forall fun _ => by simp
  cross := C.cross_exp
  space i j := (C.space_exp i j).low

def out (p : P) := far (B.t p) (C.m p) (C.u p) (C.v p) (C.z p) (C.a p)

lemma h_exp (i j : Fin 3) :
    B.High (fun x => (C.out x.1 x.2).1 i j) (fun _ => I i j)
      (fun x => leading (C.m x.1) x.2 * I i j) 0
      (fun x => h4 (C.m x.1) (C.z x.1) (C.a x.1) x.2 i j)
      (fun x => leading (C.u x.1) x.2 * I i j) :=
  (C.space_exp i j).congr (.of_forall fun _ => (cut_fst _ _ i j).symm)

lemma k_exp [SecondAPI] (i j : Fin 3) :
    B.High (fun x => (C.out x.1 x.2).2 i j) 0 0
      (fun x => k3 (C.v x.1) x.2 i j)
      (fun x => k4 (C.m x.1) (C.a x.1) x.2 i j)
      (fun x => k5 (C.m x.1) (C.v x.1) x.2 i j) := by
  apply (C.pattern.cut_exp i j).coeff
  filter_upwards [C.ne] with x hx
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simp only [strain, w, partialSpace, pd_spinTerm _ _ hx, k4]
    rw [cross_skew (C.a x.1) i j]
    rarith
  · have ds : slope C.Q x = (-2 * C.m x.1 / rad x.2^2) • dir x.2 := by
      ext l
      exact pd_leading (C.m x.1) hx l
    have e : strain C.d x i j = k3 (C.v x.1) x.2 i j := rfl
    rw [e, mix, ds, dotProduct_smul]
    simp only [d, Q, leading, Pi.smul_apply, smul_eq_mul, k5]
    rarith

end Pass
end Book

/-! ## Uniform estimates from the expansion -/

section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "X" => P × V 3

/-- Factoring out a scale on the parameter space, locally. If `vanish`,
require also that the smooth factor vanishes on the limiting slice.
This yields respectively big-O and little-o estimates in any fixed
number of spatial derivatives. -/
def Factor (vanish : Prop) (s : P → ℝ) (f : X → F) (p : X) : Prop :=
  ∃ g : X → F, ContDiffAt ℝ ∞ g p ∧
    (f =ᶠ[𝓝 p] fun x => s x.1 • g x) ∧
    (vanish → ∀ᶠ y in 𝓝 p.2, g (p.1, y) = 0)

namespace Factor

variable {vanish : Prop} {s : P → ℝ} {p : P × V 3}

lemma pair {f : X → F × F}
    (h : Factor vanish s (fun x => (f x).1) p)
    (k : Factor vanish s (fun x => (f x).2) p) :
    Factor vanish s f p := by
  obtain ⟨_, cg, eg, hg⟩ := h
  obtain ⟨_, cu, eu, hu⟩ := k
  exact ⟨_, cg.prodMk cu,
    (eg.and eu).mono fun _ ⟨a, b⟩ => Prod.ext a b,
    fun hv => ((hg hv).and (hu hv)).mono fun _ ⟨a, b⟩ => Prod.ext a b⟩

lemma matrix {f : X → Mat 3 3}
    (h : ∀ i j, Factor vanish s (fun x => f x i j) p) :
    Factor vanish s f p := by
  choose g c e l using h
  refine ⟨fun x => Matrix.of (fun i j => g i j x), contDiffAt_matrix.2 c, ?_, ?_⟩
  · filter_upwards [eventually_all.2 (fun i => eventually_all.2 (e i))] with x hx
    ext i j; exact hx i j
  · intro hv
    filter_upwards [eventually_all.2 (fun i => eventually_all.2 (fun j => l i j hv))] with x hx
    ext i j; exact hx i j

def Bound (s : P → ℝ) (f : X → F) (k : ℕ) (b : ℝ) (x : X) : Prop :=
  let u (y : V 3) := f (x.1, y)
  ContDiffAt ℝ k u x.2 ∧ jnorm k u x.2 ≤ b * |s x.1|

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma bound_mono (f : X → F) (k : ℕ) : Monotone (Bound s f k) :=
  fun _ _ h _ ⟨d, e⟩ => ⟨d, e.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩

lemma local_bound {f : X → F} (h : Factor vanish s f p) (k : ℕ) :
    ∃ a : ℝ, (vanish → a = 0) ∧ ∀ b > a,
      ∀ᶠ x in 𝓝 p.1 ×ˢ 𝓝 p.2, Bound s f k b x := by
  obtain ⟨g, c, e, l⟩ := h
  let u r y := g (r, y)
  refine ⟨jnorm k (u p.1) p.2, fun hv => ?_, fun b hb => ?_⟩
  · have : u p.1 =ᶠ[𝓝 p.2] 0 := l hv
    rw [jnorm_congr this, jnorm_zero_fun]
  have tg : TendsCAt ∞ (𝓝 p.1) u (u p.1) p.2 :=
    ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen c.tendsCAt
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have en := e.eventuallyEq_nhds
  rw [show 𝓝 p = 𝓝 p.1 ×ˢ 𝓝 p.2 by rw [← nhds_prod_eq]] at en
  filter_upwards [tg.eventually_contDiffAt hk (by simp),
    (tg.tendsto_jnorm hk).eventually_le_const hb, en] with x dx hx ex
  have ht : Tendsto (fun y => (x.1, y)) (𝓝 x.2) (𝓝 x) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have eq : (fun y => f (x.1, y)) =ᶠ[𝓝 x.2] s x.1 • u x.1 :=
    ex.comp_tendsto ht
  refine ⟨(contDiffAt_const.smul dx).congr_of_eventuallyEq eq, ?_⟩
  rw [jnorm_congr eq, jnorm_const_smul _ dx, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- Big-O on a compact. -/
lemma big {f : X → F} {p : P} {K : Set (V 3)}
    (hK : IsCompact K) (h : ∀ y ∈ K, Factor False s f (p, y)) (k : ℕ) :
    ∃ b > 0, ∀ᶠ r in 𝓝 p, PDE.CBall k K (fun y => f (r, y)) (b * |s r|) := by
  have H : ∃ b, ∀ᶠ x in 𝓝 p ×ˢ 𝓝ˢ K, Bound s f k b x := by
    refine hK.exists_uniform_bound (bound_mono f k) fun y hy => ?_
    obtain ⟨a, _, ha⟩ := (h y hy).local_bound k
    exact ⟨_, ha _ (lt_add_one a)⟩
  obtain ⟨b, hb⟩ := H
  have hp : 0 < max b 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨max b 1, hp, ?_⟩
  filter_upwards [hb.all_of_nhdsSet] with r hr
  exact ⟨mul_nonneg hp.le (abs_nonneg _), fun y hy => (hr y hy).1,
    fun y hy => (bound_mono f k (le_max_left b 1) _ (hr y hy)).2⟩

/-- Little-o on a compact. -/
lemma small {f : X → F} {p : P} {K : Set (V 3)}
    (hK : IsCompact K) (h : ∀ y ∈ K, Factor True s f (p, y))
    (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r in 𝓝 p, PDE.CBall k K (fun y => f (r, y)) (b * |s r|) := by
  have H : ∀ᶠ r in 𝓝 p, ∀ y ∈ K, Bound s f k b (r, y) := by
    refine hK.eventually_all fun y hy => ?_
    obtain ⟨a, ha, e⟩ := (h y hy).local_bound k
    exact e b (by rwa [ha trivial])
  filter_upwards [H] with r hr
  exact ⟨mul_nonneg hb.le (abs_nonneg _), fun y hy => (hr y hy).1,
    fun y hy => (hr y hy).2⟩

end Factor

namespace Book.High

variable {B : Book P} {f b c d e : P × V 3 → ℝ}

lemma big2 (h : B.High f 0 b c d e) : Factor False (fun p => B.t p ^ 2) f B.pt := by
  obtain ⟨_, cr, er⟩ := h.error
  have t := B.ct
  have tail := h.cb.add (t.mul (h.cc.add (t.mul (h.cd.add (t.mul (h.ce.add (t.mul cr)))))))
  refine ⟨_, tail, ?_, False.elim⟩
  filter_upwards [er] with x hx
  simp only [hx, Pi.zero_apply, smul_eq_mul]
  rarith

lemma big4 (h : B.High f 0 0 0 d e) : Factor False (fun p => B.t p ^ 4) f B.pt := by
  obtain ⟨_, cr, er⟩ := h.error
  refine ⟨_, h.cd.add (B.ct.mul (h.ce.add (B.ct.mul cr))), ?_, False.elim⟩
  filter_upwards [er] with x hx
  simp only [hx, Pi.zero_apply, smul_eq_mul]
  rarith

lemma small3 (h : B.High f 0 0 c d e)
    (hc : ∀ᶠ y in 𝓝 B.pt.2, c (B.pt.1, y) = 0) :
    Factor True (fun p => B.t p ^ 3) f B.pt := by
  obtain ⟨_, cr, er⟩ := h.error
  refine ⟨_, h.cc.add (B.ct.mul (h.cd.add (B.ct.mul (h.ce.add (B.ct.mul cr))))), ?_, fun _ => ?_⟩
  · filter_upwards [er] with x hx
    simp only [hx, Pi.zero_apply, smul_eq_mul]
    rarith
  · filter_upwards [hc] with y hy
    simp [B.zero, hy]

lemma small5 (h : B.High f 0 0 0 d e) :
    Factor True (fun p => B.t p ^ 5)
      (fun x => f x - B.t x.1 ^ 4 * d x - B.t x.1 ^ 5 * e x) B.pt := by
  obtain ⟨_, cr, er⟩ := h.error
  refine ⟨_, B.ct.mul cr, ?_, fun _ => .of_forall fun _ => by simp [B.zero]⟩
  filter_upwards [er] with x hx
  simp only [hx, Pi.zero_apply, smul_eq_mul]
  rarith

end Book.High

end

end
end

/-! ## Outgoing tail -/

noncomputable section
section

open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
open Filter Set

open Ultra

public section

namespace Factor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {q : Hy E}
  {K : Set (V 3)} {s : E → ℝ} {d : E → Data}

lemma bigC (hK : IsCompact K) (hp : Near (𝓝 p) q)
    (h : ∀ x ∈ K, Factor False s (Function.uncurry d) (p, x)) (j : ℕ) :
    BigC j K (d q) (s q) := by
  obtain ⟨b, _, hb⟩ := big hK h j
  exact ⟨_, Bound.rfl.abs.const_mul b, hp.ev hb⟩

lemma smallC (hK : IsCompact K) (hp : Near (𝓝 p) q)
    (h : ∀ x ∈ K, Factor True s (Function.uncurry d) (p, x))
    (hs : Ev (s q ≠ 0)) (j : ℕ) :
    SmallC j K (d q) (s q) := by
  obtain ⟨n, hn, hb⟩ := overspill (fun n => PDE.CBall j K (d q) (τ n * |s q|))
    (fun n => hp.ev (small hK h j (τ_pos n)))
  have hl := (Huge.τ_small hn).little
  exact ⟨_, (by simpa using hl.mul_bound (Bound.refl (s q)).abs : τ n * |s q| ≺₀ s q).strict hs, hb⟩

end Factor

@[expose] def compact (b : ℝ) := {x : V 3 | 0.25 ≤ rad x ∧ rad x ≤ b}

lemma isCompact_compact (b) : IsCompact (compact b) :=
  (isCompact_rad_le b).of_isClosed_subset
    ((isClosed_le continuous_const continuous_rad).inter
      (isClosed_le continuous_rad continuous_const)) (fun _ hx => hx.2)

lemma compact_off {b x} (hx : x ∈ compact b) : x ≠ 0 :=
  rad_pos_iff.mp ((by norm_num : (0 : ℝ) < 0.25).trans_le hx.1)

lemma shell_compact : shell ⊆ compact 2 := fun _ hx => ⟨(shell_exterior hx).le, hx.2.le⟩
lemma neck_compact : neck ⊆ compact 1.1 := fun _ hx => ⟨(neck_exterior hx).le, hx.2.le⟩

lemma near_τ {n : Hy ℕ} (hn : Huge n) : Near (𝓝 0) (τ n) := tends_τ.comp hn

lemma τ_pow_ne (n : Hy ℕ) (k : ℕ) : Ev (τ n ^ k ≠ 0) :=
  .of_forall (pow_ne_zero k (τ_pos n).ne')

lemma near_pt {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {p : Hy E} (hp : ‖p‖ ≲ 1) :
    ∃ x, Near (𝓝 x) p :=
  let ⟨_, h⟩ := bound_one_iff.mp hp
  exists_near_of_norm_le (h.mono fun a => (le_abs_self _).trans a)

/-! ## Scaling and rest vacuum -/

lemma clear {m : ℝ} {x z : V 3} (h : m + rad z < rad x) : m < rad (x - z) := by
  have e := rad_add_le (x-z) z
  rw [sub_add_cancel] at e
  rarith [h, e]

lemma zoom_rest [SecondAPI] (n : ℕ) (m : ℝ) (z a : V 3) :
    zoom (R n) (rest m z a) =
      rest (τ n^2 * m) (τ n^2 • z) (τ n^2 • a) := by
  have e : (fun y => kerr m z a (R n • y)) =
      kerr (τ n^2 * m) (τ n^2 • z) (τ n^2 • a) := by
    funext y
    rw [← kerr_smul (pow_pos (τ_pos n) 2), smul_smul, τ_sq,
      inv_mul_cancel₀ (R_pos n).ne', one_smul]
  have s := Coord.sliceData_comp_smul (kerr m z a) (R n) 0
  rw [e, mul_zero] at s
  exact s.symm

lemma base_eq [SecondAPI] (m : ℝ) (n : ℕ) :
    base m n = rest (τ n^2 * m) 0 0 := by
  simp only [base, zoom_rest, smul_zero]

lemma rest_vac [SecondAPI] [ADS.Kerr.BLTheory] [CurvatureAPI] {m : ℝ} {x z a : V 3}
    (hm : 0 < m) (hx : m < rad (x - z)) : (rest m z a).VacAt x := by
  have h : m < rad (sp (tx 0 x) - z) := by rwa [sp_tx]
  exact Coord.vacAt_sliceData (kerr_metric hm.le h) (kerr_sliced hm.le h) (kerr_ricci hm h)

end

/-! ## Parameters in the two expansions -/

abbrev P := ℝ × ℝ × Ten

def t (w : P) := w.1
def m (w : P) := w.2.1
def u (w : P) := w.2.2.1.1
def v (w : P) := w.2.2.1.2
def z (w : P) := w.2.2.2.1
def a (w : P) := w.2.2.2.2

def book (M : ℝ) (p : Ten) (x : V 3) : Book P :=
  ⟨((0, M, p), x), t, contDiffAt_fst, rfl⟩

def full (M : ℝ) (p : Ten) {x} (hx : x ≠ 0) : (book M p x).Pass :=
  ⟨m, u, v, z, a, hx, contDiffAt_fst.snd.fst,
    contDiffAt_fst.snd.snd.fst.fst, contDiffAt_fst.snd.snd.fst.snd,
    contDiffAt_fst.snd.snd.snd.fst, contDiffAt_fst.snd.snd.snd.snd⟩

def plain (M : ℝ) (p : Ten) {x} (hx : x ≠ 0) : (book M p x).Pass :=
  ⟨m, 0, 0, 0, 0, hx, contDiffAt_fst.snd.fst, contDiffAt_const,
    contDiffAt_const, contDiffAt_const, contDiffAt_const⟩

-- weak estimate uses dipoles but no tilt

def still (M : ℝ) (p : Ten) {x} (hx : x ≠ 0) : (book M p x).Pass :=
  { full M p hx with u := 0, v := 0, cu := contDiffAt_const, cv := contDiffAt_const }

def outgoing (w : P) := far (t w) (m w) (u w) (v w) (z w) (a w)
def static (w : P) := far (t w) (m w) 0 0 (z w) (a w)
def diff (w : P) := outgoing w - far (t w) (m w) 0 0 0 0

local notation "I" => (1 : Mat 3 3)

def model (w : P) : Data :=
  fun x => (Matrix.of (fun i j => I i j + t w^2 * (leading (m w) x * I i j)), 0)

lemma model_eq (n : ℕ) (M : ℝ) (p : Ten) :
    model (τ n, M, p) = first M n := by
  funext x
  refine Prod.ext ?_ rfl
  ext i j
  simp only [model, t, m, leading, Matrix.of_apply, first, Matrix.smul_apply,
    smul_eq_mul, τ_sq, div_eq_mul_inv, mul_inv_rev]
  rarith

lemma static_eq [SecondAPI] (n : ℕ) (M : ℝ) (p : Ten) :
    static (τ n, M, p) = zoom (R n) (rest M p.2.1 p.2.2) := by
  funext x
  rw [static, far, farSheet, cut_flat (.inr (.inl rfl)), mul_zero, add_zero, zoom_rest]
  rfl

lemma diff_eq [SecondAPI] (n : ℕ) (M : ℝ) (p : Ten) :
    diff (τ n, M, p) = outgoing (τ n, M, p) - base M n :=
  congrArg (_ - ·) (static_eq n M 0)

/-! ## Coarse estimates -/

section
variable [SecondAPI]

lemma coarse2 (M : ℝ) (p : Ten) {x} (hx : x ≠ 0) :
    Factor False (fun w => t w ^ 2) (Function.uncurry fun w => static w - Data.euclidean)
      ((0, M, p), x) := by
  let b := book M p x
  let C := still M p hx
  refine Factor.pair (Factor.matrix fun i j => ?_) (Factor.matrix fun i j => ?_)
  · have e := (C.h_exp i j).sub (b.const (I i j))
    rw [sub_self] at e
    exact e.big2
  · have e := (C.k_exp i j).sub (b.const 0)
    rw [show (fun _ : P × V 3 => (0 : ℝ)) = 0 from rfl, sub_self] at e
    exact e.big2

lemma coarse4 (M : ℝ) (p : Ten) {x} (hx : x ≠ 0) :
    Factor False (fun w => t w ^ 4) (Function.uncurry fun w => static w - model w)
      ((0, M, p), x) := by
  let b := book M p x
  let C := still M p hx
  refine Factor.pair (Factor.matrix fun i j => ?_) (Factor.matrix fun i j => ?_)
  · have h := C.h_exp i j
    have e := h.sub ((b.const (I i j)).add (b.at2 h.cb))
    simp only [add_zero, zero_add, sub_self] at e
    exact e.big4
  · have e := (C.k_exp i j).sub (b.const 0)
    have h0 : (fun y : P × V 3 => k3 (C.v y.1) y.2 i j) = 0 :=
      funext fun _ => k3_zero (.inl rfl) i j
    rw [show (fun _ : P × V 3 => (0 : ℝ)) = 0 from rfl, h0, sub_self] at e
    exact e.big4

lemma coarse (M : ℝ) (p : Ten) {n : Hy ℕ} (hn : Huge n)
    {M' : Hy ℝ} {p' : Hy Ten} (hm : Near (𝓝 M) M') (hp : Near (𝓝 p) p') (j : ℕ) :
    BigC j shell (zoom (R n) (rest M' p'.2.1 p'.2.2) - Data.euclidean) (τ n ^ 2) ∧
    BigC j shell (zoom (R n) (rest M' p'.2.1 p'.2.2) - first M' n) (τ n ^ 4) := by
  have h := (near_τ hn).prodMk (hm.prodMk hp)
  have h₂ := Factor.bigC (isCompact_compact 2) h
    (fun _ hx => coarse2 M p (compact_off hx)) j
  have h₄ := Factor.bigC (isCompact_compact 2) h
    (fun _ hx => coarse4 M p (compact_off hx)) j
  simp only [static_eq, model_eq] at h₂ h₄
  exact ⟨h₂.restrict shell_compact, h₄.restrict shell_compact⟩

end

/-! ## Fine estimates -/

def fourth (w : P) := A (m w) (z w, a w)
def fifth (w : P) := B (m w) (u w, v w)

section

variable (M : ℝ) (p : Ten) {x : V 3} (hx : x ≠ 0)
include hx

lemma diff_h (i j : Fin 3) :
    (book M p x).High (fun y => (diff y.1 y.2).1 i j) 0 0 0
      (fun y => (fourth y.1 y.2).1 i j)
      (fun y => (fifth y.1 y.2).1 i j) := by
  have e := ((full M p hx).h_exp i j).sub ((plain M p hx).h_exp i j)
  apply e.coeff
  refine .of_forall fun y => ?_
  simp only [Pi.sub_apply, Pi.zero_apply, full, plain, sub_self, true_and]
  constructor
  · simp [fourth, A, Matrix.vecMulVec, h4]
    rarith
  · simp [leading, fifth, B]

variable [SecondAPI]

lemma diff_k (i j : Fin 3) :
    (book M p x).High (fun y => (diff y.1 y.2).2 i j) 0 0
      (fun y => k3 (v y.1) y.2 i j)
      (fun y => (fourth y.1 y.2).2 i j)
      (fun y => k5 (m y.1) (v y.1) y.2 i j) := by
  have e := ((full M p hx).k_exp i j).sub ((plain M p hx).k_exp i j)
  apply e.coeff
  refine .of_forall fun y => ?_
  simp only [Pi.sub_apply, Pi.zero_apply, full, plain, sub_self, true_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [k3_zero (.inl rfl), sub_zero]
  · simp [k4, fourth, A, Matrix.vecMulVec]
    rarith
  · simp [k5, k3_zero (.inl rfl), bank_zero (.inl rfl)]

lemma diff3 (h : p.1.2 = 0 ∨ rad x < 6/5) :
    Factor True (fun w => t w ^ 3) (Function.uncurry diff) ((0, M, p), x) := by
  refine Factor.pair
    (Factor.matrix fun i j => (diff_h M p hx i j).small3 (.of_forall fun _ => rfl))
    (Factor.matrix fun i j => (diff_k M p hx i j).small3 ?_)
  change ∀ᶠ y in 𝓝 x, k3 p.1.2 y i j = 0
  rcases h with h|h
  · exact .of_forall fun _ => k3_zero (.inl h) i j
  · filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact k3_zero (.inr hy) i j

lemma diff5 (h : rad x < 6/5) :
    Factor True (fun w => t w ^ 5)
      (Function.uncurry fun w => diff w - t w ^ 4 • fourth w - t w ^ 5 • fifth w)
      ((0, M, p), x) := by
  refine Factor.pair
    (Factor.matrix fun i j => (diff_h M p hx i j).small5)
    (Factor.matrix fun i j => ?_)
  have e : (book M p x).High (fun y => (diff y.1 y.2).2 i j) 0 0 0
      (fun y => (fourth y.1 y.2).2 i j)
      (fun y => (fifth y.1 y.2).2 i j) := by
    apply (diff_k M p hx i j).coeff
    have hv : ∀ᶠ y in 𝓝 (book M p x).pt, rad y.2 < 6/5 :=
      (continuous_rad.comp continuous_snd).continuousAt.eventually (gt_mem_nhds h)
    filter_upwards [hv] with y hy
    refine ⟨rfl, rfl, k3_zero (.inr hy) i j, rfl, ?_⟩
    simp only [k5, bank_flat hy, k3_zero (.inr hy), fifth, B, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec, Matrix.of_apply, smul_eq_mul]
    rarith
  exact e.small5

end

/-! ## Geometry of the outgoing sheet on the entire exterior -/

def M₁ (w : P) := m w + t w ^ 3 * u w
def M₂ (w : P) := t w ^ 2 * M₁ w
def Z (w : P) := t w ^ 2 • z w
def spine (w : P) := t w ^ 2 • a w

def g (w : P) := sheet (M₂ w) (Z w) (spine w) (t w) (v w)

def Good (w : P) (x : V 3) :=
  0 < M₂ w ∧ M₂ w < rad (x - Z w) ∧ Sliced (g w x)

lemma cd_M₁ : ContDiff ℝ ∞ M₁ :=
  contDiff_snd.fst.add ((contDiff_fst.pow _).mul contDiff_snd.snd.fst.fst)
lemma cd_M₂ : ContDiff ℝ ∞ M₂ :=
  (contDiff_fst.pow _).mul cd_M₁
lemma cd_Z : ContDiff ℝ ∞ Z :=
  (contDiff_fst.pow _).smul contDiff_snd.snd.snd.fst
lemma cd_spine : ContDiff ℝ ∞ spine :=
  (contDiff_fst.pow _).smul contDiff_snd.snd.snd.snd

lemma cd_g {w x} (h : Good w x) :
    ContDiffAt ℝ ∞ (Function.uncurry g) (w, x) :=
  cd_sheet (cd_M₂.comp contDiff_fst).contDiffAt (cd_Z.comp contDiff_fst).contDiffAt
    (cd_spine.comp contDiff_fst).contDiffAt contDiffAt_fst.fst
    contDiffAt_fst.snd.snd.fst.snd contDiffAt_snd h.1.le h.2.1

lemma good {M : ℝ} (hm : 0 < M) {p : Ten} {w : Hy P} (hw : Near (𝓝 (0, M, p)) w)
    (ht : Ev (0 < t w)) :
    Ev (∀ x ∈ exterior, Good w x) := by
  have h₁ : Ev (0 < M₁ w) := (hw.map_nhds cd_M₁.continuous.continuousAt).ev_pos
    (by simpa [M₁, t, m])
  have hz := continuous_rad.comp cd_Z.continuous
  have h₂ : Ev (M₂ w + rad (Z w) < 0.25) := by
    refine (hw.map_nhds (cd_M₂.continuous.add hz).continuousAt).ev_lt (Near.const 0.25) ?_
    norm_num [Function.comp_def, M₂, Z, t]
  have h₃ : Ev (∀ x ∈ compact 2, Sliced (g w x)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨y, hy, hxy⟩ := near_of_isCompact (isCompact_compact 2) hx
    exact (hw.prodMk hxy).ev (full M p (compact_off hy)).pattern.sliced
  filter_upwards [ht, h₁, h₂, h₃] with _ ht h₁ h₂ h₃
  intro x hx
  have hm' : 0 < M₂ w := mul_pos (pow_pos ht _) h₁
  have hr := clear (h₂.trans hx)
  refine ⟨hm', hr, ?_⟩
  rcases le_or_gt (rad x) 2 with h|h
  · exact h₃ x ⟨hx.le, h⟩
  · have hf : 4/3 < rad x := (by norm_num : (4 : ℝ)/3 < 2).trans h
    rw [g, sheet_flat (.inr (.inr hf))]
    apply kerr_sliced hm'.le
    rwa [sp_tx]

section

variable [SecondAPI]

lemma cd_outgoing {w x} (h : Good w x) :
    ContDiffAt ℝ ∞ (Function.uncurry outgoing) (w, x) :=
  cd_cut (cd_g h) (fun _ _ => sheet_symm ..) h.2.2

lemma far_outgoing {M : ℝ} {n : ℕ} {p : Ten} {x : V 3}
    (h : p.1.2 = 0 ∨ 4/3 < rad x) :
    outgoing (τ n, M, p) x = outerRest M n p x := by
  rw [outerRest, zoom_rest]
  exact cut_flat (.inr h)

variable [ADS.Kerr.BLTheory] [CurvatureAPI]

lemma vac_outgoing {w} (h : ∀ x ∈ exterior, Good w x) :
    Vac exterior (outgoing w) := by
  intro x hx
  have H := h x hx
  have cd := (cd_outgoing H).comp x ((contDiffAt_const (c := w)).prodMk contDiffAt_id)
  have hg := sheet_geometry H.1 H.2.1 H.2.2
  refine ⟨cd, Coord.vacAt_sliceData hg.1 ?_ hg.2⟩
  rw [stationary_tx]
  exact H.2.2

/-! ## Assembly -/

omit [SecondAPI] [ADS.Kerr.BLTheory] [CurvatureAPI] in
lemma slope_neck {x : V 3} (hx : x ∈ compact 1.1) :
    rad x < 6/5 := hx.2.trans_lt (by norm_num)

theorem sends {M : ℝ} (hm : 0 < M) {n : Hy ℕ} (hn : Huge n)
    {p : Hy Ten} {p₀ : Ten} (hp : Near (𝓝 p₀) p) :
    Sends M n p (outgoing (τ n, M, p)) := by
  have hw := (near_τ hn).prodMk ((Near.const M).prodMk hp)
  constructor
  · exact (good hm hw (.of_forall (τ_pos n))).mono vac_outgoing
  · exact .of_forall fun x hx =>
      far_outgoing (.inr ((by norm_num : (4 : ℝ)/3 < 1.4).trans_le hx))
  · exact .of_forall fun h _ _ => far_outgoing (.inl (congrArg Prod.snd h))
  · have h := Factor.smallC (isCompact_compact 1.1) hw (fun x hx =>
      diff5 M p₀ (compact_off hx) (slope_neck hx)) (τ_pow_ne n 5) 2
    simp only [diff_eq] at h
    exact h.restrict neck_compact
  · intro j
    have h := Factor.smallC (isCompact_compact 1.1) hw (fun x hx =>
      diff3 M p₀ (compact_off hx) (.inr (slope_neck hx))) (τ_pow_ne n 3) j
    simp only [diff_eq] at h
    exact h.restrict neck_compact
  · intro j ht
    have h0 : p₀.1 = 0 := norm_eq_zero.mp (hp.fst.norm.unique (near_zero_iff.mpr ht))
    have hv : p₀.1.2 = 0 := congrArg Prod.snd h0
    have h := Factor.smallC (isCompact_compact 2) hw (fun x hx =>
      diff3 M p₀ (compact_off hx) (.inl hv)) (τ_pow_ne n 3) j
    simp only [diff_eq] at h
    exact h.restrict shell_compact

public theorem provider : TailAPI where
  family {M} hm := by
    refine ⟨fun n p => outgoing (τ n, M, p), ?_, ?_⟩
    · intro n hn p hp
      obtain ⟨_, h⟩ := near_pt hp
      exact sends hm hn h
    · intro n hn p hp
      obtain ⟨_, h⟩ := near_pt hp
      have hw := (near_τ hn).prodMk ((Near.const M).prodMk h)
      filter_upwards [good hm hw (.of_forall (τ_pos n))] with _ hg
      intro x hx
      have := (cd_outgoing (hg x hx)).comp (p, x)
        (((contDiffAt_const (c := τ n)).prodMk
          ((contDiffAt_const (c := M)).prodMk contDiffAt_fst)).prodMk contDiffAt_snd)
      exact this
  baseline {M} hm {n} hn := by
    have c := coarse M 0 hn (Near.const M) (Near.const 0)
    refine ⟨?_, fun j => (c j).1, fun j => (c j).2⟩
    filter_upwards [(sends hm hn (Near.const 0)).vac] with _ hg
    have e : outgoing (τ n, M, 0) = base M n := static_eq n M 0
    rwa [← e]
  weak {M} _ hm {n} hn {q} hq j := by
    obtain ⟨M₀, h⟩ := near_pt (p := M) hm.bound.abs
    obtain ⟨q₀, hq⟩ := near_pt hq
    exact (coarse M₀ (0, q₀) hn h ((Near.const 0).prodMk hq) j).2
  stable {M} hm q := by
    refine ⟨M + rad q.1 + 1, ?_⟩
    have c : ContinuousAt (fun l : ℝ × Dip => l.1 + rad l.2.1) (M, q) :=
      (continuous_fst.add (continuous_rad.comp continuous_snd.fst)).continuousAt
    filter_upwards [c.eventually (gt_mem_nhds (lt_add_one _)),
      (continuous_fst.tendsto (M, q)).eventually (lt_mem_nhds hm)] with l h hr
    intro x hx
    have e := clear (h.trans hx)
    exact ⟨rest_vac hr e, cd_rest hr.le e⟩

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Reseed.Tail.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Tail
