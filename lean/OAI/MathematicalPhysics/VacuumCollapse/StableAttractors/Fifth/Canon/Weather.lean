module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonRig
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonMode -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinDiffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice

-- internal

/-!
# Weather: computing the canonical force by conservation and a freeze

Proves `forecast`, in the algebraic setting of `Rig`. This is at the heart of
the canonical four-slot calculation.

The input includes a full metric with four nilpotent slot variables, two
per beam; we are working to quartic (multilinear) order. We have a
background, a corrected mean, fast waves, etc., with prices in terms of
frequency scales. We want to explicitly estimate the residual of the
reduced equation at top order, and control how this varies when the
incoming packets vary.

We proceed in three steps:

* **Mean** (`Coarse.balance`). Work with a coarse pricing scheme. Take
  the mean of Ricci over the fast phases; besides the mean metric result
  we pick up (minus) a sum of stresses. Contracted Bianchi gives a conservation
  law for each stress. And we get an effective equation on the mean metric.
  These are approximate equalities but accurate enough for all the
  refinements to follow. We obtain them via *exact* equalities in an
  auxiliary algebra (with configuration `Cloud`).
* **Rays** (`Day.ray_result`). Apply conservation at pair order:
  estimate the intensity and read off its variation using ray transport.
  This lets us move beyond the coarse pricing of variations.
* **Freeze** (`Day.frost`). Consider a second exact system with the
  geometry frozen and only slow phases retained. Determine pair and
  interaction terms explicitly from (i) the mean equation with top
  residual, (ii) conservation, and (iii) the stress structure. The
  solution (`Ice.Frozen.answer`) contains both the column formula
  and a rigidity result for bootstrapping sharper bounds. Finally
  `Day.answer` runs this bootstrap.

The passages to exact algebra use *cuts*: we choose a tolerance price and
use a quotient with graded maps killing errors at this relative price.
We can then use the very same Einstein algebra to work with the exact
leading-order equations. To navigate this aspect:

* `Mirror` links original to exact (`Cloud`) for the mean calculation;
  `Print` links to exact (`Ice`) for the freeze.
* `reckon` transfers expressions along such links. It also does pricing.
* Most operations are polymorphic over ℚ-algebras; many calculations
  can be concluded using `ein_tensor` or `ein_diff`, even in the exact systems.

Only the conclusion is public; the inputs and conclusion type are in
`Rig`. All names in the proof are in `Fifth.Canon.Weather` or its
subnamespaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Weather

noncomputable section
open scoped Price
set_option autoImplicit false

-- begin internal

section
open scoped ER.Tensor Reckon

open ER ER.Raw Finset
open Ring (inverse)
open scoped Reckon.DualCache

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
  {D : Diff (Fin 4) R} {E : Diff (Fin 4) S}

/-! ## Mean: equations in unrestricted algebras

We work over ℚ-algebras. Recall a `Sheet` holds a metric `g` and other data.
`Good` certifies inverse metric `u` and reciprocal `r` of its 00 component.
With a scale factor (`Scaled`), `christoffel` and `ric` describe the
physical metric (that factor times `g`). Divergence here uses the physical
connection, contracted against `u`.
-/

theorem sheet_C (m : Sheet R) :
    m.C D = C m.g m.u (d4 D m.g) m.a := rfl

/-- Connection trace written in terms of the constraint. -/
def advector (D : Diff (Fin 4) R) (m : Sheet R) := trConn m.u m.a (m.C D)

/-- Divergence of the trace reversal, in a form using metric derivatives
only through the constraint. Its vanishing on Ricci is contracted Bianchi. -/
def testDiv (D : Diff (Fin 4) R) (m : Sheet R) (x : Ten R) : Four R :=
  lorenz m.u (d4 D x) - mv x (advector D m)

def christoffel (D : Diff (Fin 4) R) (m : Sheet R) : Four (Ten R) :=
  gamma m.u (physD m.g (d4 D m.g) m.z)

/-- Differentiated part of Ricci. -/
def dConn (D : Diff (Fin 4) R) (x : Four (Ten R)) (i j : Fin 4) :=
  ∑ k, (D k (unpack (x k) j i) - D j (unpack (x k) k i))

/-- Product part of Ricci (ordered). -/
def pConn (x y : Four (Ten R)) (i j : Fin 4) :=
  ∑ k, ∑ l, (unpack (x k) k l * unpack (y l) j i -
    unpack (x k) j l * unpack (y l) k i)

section

variable {m : Sheet R} {z v : R}

theorem testDiv_ric (g : m.Good) (s : m.Scaled D z v) :
    testDiv D m (m.ric D) = 0 :=
  ((m.exact_inp D).divergence_rev g.inv _).symm.trans (g.div_ein s)

theorem testDiv_sub_add (m : Sheet R) (x y z : Ten R) :
    testDiv D m (x - (y + z)) =
      testDiv D m x - (testDiv D m y + testDiv D m z) := by
  ein_diff [testDiv, lorenz, mv, d4]

theorem ric_conn (g : m.Good) (s : m.Scaled D z v) (i j : Fin 4) :
    unpack (m.ric D) i j =
      dConn D (christoffel D m) i j + pConn (christoffel D m) (christoffel D m) i j := by
  have hc k : unpack (christoffel D m k) = _ := (m.exact_inp D).Gamma_eq g.inv s.inp k
  have hr : unpack (m.ric D) = _ := (m.exact_inp D).ric_eq g.inv s.inp
  simp only [hr, Diff.ric, Diff.curvature, ← hc, sum_add_distrib]
  rfl

/-- Reduced equation residual, isolating Ricci. -/
theorem F_split (D : Diff (Fin 4) R) (g : m.Good) :
    m.F D = m.acc (m.lam • m.g + m.B D (m.C D) - m.f)
      - (2 * m.r) • m.ric D := by
  rw [← g.acc_unacc (m.F D), g.unacc_F]
  have : rev m.g m.u (m.ein D) = m.ric D := g.inv.rev_rev _
  ein_tensor [Sheet.acc, stressToF, rev, tr] with [← this]

end

/-- Effective stress of two amplitudes at a common beam covector. -/
def dust (u : Ten R) (p : Four R) (x y : Ten R) : Ten R :=
  (half * deWitt u x y) • symMul p p

def pd (p : Four R) (x : Ten R) : Four (Ten R) := fun i => p i • x

/-- Two-wave identity, given Lorenz constraints. The covector `p`
only has to be null as seen by one of the waves. -/
theorem pConn_wave {u : Ten R} {p : Four R} {x y : Ten R}
    (h : lorenz u (pd p x) = 0) (k : lorenz u (pd p y) = 0)
    (e : quad u p • x = 0) (i j : Fin 4) :
    pConn (gamma u (pd p x)) (gamma u (pd p y)) i j =
      -half * unpack (dust u p x y) i j := by
  ein_tensor [lorenz, quad, bil, pd, pConn, gamma_pair, dust, deWitt, symMul, tr, pair,
    raiseBoth_pair] with [e, h, k]

theorem dust_comm (u : Ten R) (p : Four R) (x y : Ten R) :
    dust u p x y = dust u p y x := by
  ein_tensor [dust, deWitt, pair, tr, raiseBoth_pair]

lemma dust_smul (u : Ten R) (p : Four R) (x y : Ten R) (a b : R) :
    dust u p (a • x) (b • y) = (a*b) • dust u p x y := by
  ein_tensor [dust, deWitt, pair, tr, raiseBoth_pair]

/-- Stress passes the conservation test modulo the beam direction.
Again only weak null assumptions needed. -/
theorem testDiv_dust (m : Sheet R) (p : Four R) (x y : Ten R)
    (a : quad m.u p • x = 0) (b : ∀ i, D i (quad m.u p) • x = 0)
    (h : D.CurlFree p) :
    ∃ z : R, testDiv D m (dust m.u p x y) = z • p ∧ quad m.u p * z = 0 := by
  let r := half * deWitt m.u x y
  have aux t (ht : t • x = 0) : t * r = 0 := by
    ein_tensor [r, deWitt, tr, pair, raiseBoth_pair] with [ht]
  have hr := aux _ a
  have hdr i : quad m.u p * D i r = 0 := by
    have this := D.mul i (quad m.u p) r
    rw [hr, D.zero, aux _ (b i), zero_add] at this
    exact this.symm
  refine ⟨(∑ i, ∑ j, unpack m.u i j * (D i r * p j + r * D i (p j))) -
    ∑ i, r * p i * advector D m i, ?_, ?_⟩
  · change testDiv D m (r • _) = _
    ein_diff [testDiv, lorenz, d4, mv, symMul, quad, bil] with [h, hdr]
  · ein_tensor with [hr, hdr]

theorem tr_dust {u : Ten R} {p : Four R} {x y : Ten R} (a : quad u p • x = 0) :
    tr u (dust u p x y) = 0 := by
  ein_tensor [tr, dust, deWitt, pair, raiseBoth_pair, symMul, quad, bil] with [a]

/-- Reduced residual with stress correction. -/
def drive (D : Diff (Fin 4) R) (m : Sheet R) (s : Bool → Ten R) :=
  m.F D + (2 * m.r) • (s false + s true)

attribute [local reckon_unfold] testDiv dust pd dConn pConn christoffel advector drive

/-! ## Mean: exact centering calculation -/

section
omit [Algebra ℚ R]

theorem select_sum {τ : Type} (s : Finset τ) (x : τ → Band R) (a : ℝ) :
    select a (∑ i ∈ s, x i) = ∑ i ∈ s, select a (x i) := by
  ext t
  by_cases h : grade t = a <;> simp [Nil.coeff_sum, coeff_select, h]

/-- Splitting into neutral part and single-slot modes (the latter refer to
fast phase charges, so can include triple terms). -/
structure Packet (z x : Band R) (f : Slot → Band R) : Prop where
  only : Only 0 x
  pieces (j) : Only (mode j) (f j)
  eq : z = x + ∑ j, f j

variable {x y z w : Band R} {f g : Slot → Band R}

theorem Packet.center (h : Packet z x f) : select 0 z = x := by
  rw [h.eq, select_add, select_sum, h.only.self,
    sum_eq_zero (fun j _ => (h.pieces j).other (mode_ne j)), add_zero]

theorem Packet.gone (h : Packet z x f) (h₀ : select 0 z = z) (j : Slot) : f j = 0 := by
  have : (∑ k, f k) = 0 := left_eq_add.mp (h.center.symm.trans (h₀.trans h.eq))
  rw [← (h.pieces j).self,
      ← sum_eq_single_of_mem j (mem_univ _)
        (fun k _ hk => (h.pieces k).other ((mode_inj k j).not.mpr hk)),
      ← select_sum, this, select_zero]

def opp (j : Slot) : Slot := (j.1, !j.2)

theorem Packet.center_mul (h : Packet z x f) (k : Packet w y g) :
    select 0 (z * w) = x*y + ∑ j, f j * g (opp j) := by
  rw [h.eq, add_mul, select_add, h.only.select_mul, k.center, sum_mul, select_sum]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  have hn : -mode j = mode (opp j) := neg_mode _ _
  rw [k.eq, mul_add, select_add, ((h.pieces j).mul k.only).other (by simp), zero_add,
    mul_sum, select_sum, sum_eq_single_of_mem (opp j) (mem_univ _)]
  · apply Only.self
    simpa [← hn] using (h.pieces j).mul (k.pieces (opp j))
  · intro i _ hi
    apply ((h.pieces j).mul (k.pieces i)).other
    rwa [add_comm, Ne, ← eq_neg_iff_add_eq_zero, hn, mode_inj]

end

/-- Configuration of a neutral mean and four signed wave amplitudes
(thus includes the imaginary phase factor from differentiating). -/
structure Cloud (R : Type) where
  m : Sheet (Band R)
  axis : Bool → Four (Band R)
  pulse : Slot → Ten (Band R)

namespace Cloud

variable {t : D.Twist Slot} (c : Cloud R)

/-- Effective stress, one per beam. -/
def stress (j : Bool) := dust c.m.u (c.axis j) (c.pulse (j, true)) (c.pulse (j, false))

/-- Fast correction to metric derivatives
(i.e., contribution at this single-slot mode). -/
def fast (j : Slot) := pd (c.axis j.1) (c.pulse j)
def corrC (j : Slot) := lorenz c.m.u (c.fast j)
def corrConn (j : Slot) := gamma c.m.u (c.fast j)

/-- Combined constraint: mean plus slot corrections. -/
def combC (t : D.Twist Slot) := c.m.C t.diff + ∑ j, c.corrC j

/-- Likewise for connection. -/
def combConn (t : D.Twist Slot) := christoffel t.diff c.m + ∑ j, c.corrConn j

/-- Mode and eikonal conditions (besides `Good`). -/
structure Law (t : D.Twist Slot) : Prop where
  good : c.m.Good
  only : OnlyV 0 c.m
  axis (j) : OnlyV 0 (c.axis j)
  pulse (j) : OnlyV (mode j) (c.pulse j)
  curl (j) : t.diff.CurlFree (c.axis j)
  null (j) : Nil.cut (both (!j)) (quad c.m.u (c.axis j)) = 0

attribute [local reckon_unfold] stress fast corrC corrConn

theorem combC_eq (t : D.Twist Slot) :
    c.combC t = C c.m.g c.m.u (d4 t.diff c.m.g + ∑ j, c.fast j) c.m.a := by
  rw [combC, sheet_C]
  ein_tensor [C, corrC, physD, lorenz]

theorem combConn_eq (t : D.Twist Slot) :
    c.combConn t =
      gamma c.m.u (physD c.m.g (d4 t.diff c.m.g + ∑ j, c.fast j) c.m.z) := by
  ein_tensor [combConn, christoffel, corrConn, gamma_pair, physD]

namespace Law

variable {c} (h : c.Law t)

include h

/-! Here `reckon` also serves as mode arithmetic:
`t.stable.link.rel a x x` says `x` has pure mode `a`. -/

theorem fields : t.stable.link.Fields c.m c.m := t.stable.fields h.only h.good

/-- The axis-square vanishes after killing the beam's slots (`Law.null`),
which suffices for annihilating the beam's wave and thus the weak null hypotheses. -/
theorem weak_null (j : Slot) :
    quad c.m.u (c.axis j.1) • c.pulse j = 0 ∧
    ∀ i, t.diff i (quad c.m.u (c.axis j.1)) • c.pulse j = 0 := by
  have aux (x : Band R) (hx : Only 0 x) (e : Nil.cut (both (!j.1)) x = 0) : x • c.pulse j = 0 := by
    funext l
    change x * _ = 0
    rw [mul_comm, ← (h.pulse j l).mode_cut hx, e, mul_zero]
  have q : t.stable.link.rel 0 (quad c.m.u (c.axis j.1)) (quad c.m.u (c.axis j.1)) := by
    reckon only [h.fields, (h.axis j.1).links t.stable]
  exact ⟨aux _ q (h.null _), fun i =>
    aux _ (t.stable q i) (by rw [← t.diff_cut, h.null, t.diff.zero])⟩

theorem trace_free (j : Bool) : tr c.m.u (c.stress j) = 0 :=
  tr_dust (h.weak_null (j, true)).1

theorem pure_stress (j : Bool) : OnlyV 0 (c.stress j) := by
  show t.stable.link.vec 0 (c.stress j) (c.stress j)
  have e : -mode (j, true) = mode (j, false) := neg_mode _ _
  reckon only [h.fields, (h.axis j).links t.stable,
    fun i => (h.pulse i).links t.stable, e]

/-- If total stress passes the test and the axes are transverse, each passes. -/
theorem separate
    (cross : ∀ j, IsUnit (bil c.m.u (c.axis j) (c.axis (!j))))
    (zero : testDiv t.diff c.m (c.stress false) + testDiv t.diff c.m (c.stress true) = 0)
    (j : Bool) : testDiv t.diff c.m (c.stress j) = 0 := by
  have aux i : ∃ z, testDiv t.diff c.m (c.stress i) = z • c.axis i ∧
      quad c.m.u (c.axis i) * z = 0 :=
    testDiv_dust _ _ _ _ (h.weak_null (i, true)).1 (h.weak_null (i, true)).2 (h.curl i)
  obtain ⟨x, hx, _⟩ := aux j
  obtain ⟨y, hy, q⟩ := aux (!j)
  have e : x • c.axis j = -(y • c.axis (!j)) := by
    rw [← hx, ← hy, eq_neg_iff_add_eq_zero]
    cases j <;> simp only [Bool.not_false, Bool.not_true]
    · exact zero
    · rw [add_comm]; exact zero
  have : x = 0 := by
    apply (cross j).mul_left_cancel
    ein_tensor [bil, quad] with [e, q]
  rw [hx, this, zero_smul]

theorem packetC (i) :
    Packet (c.combC t i) (c.m.C t.diff i) (fun j => c.corrC j i) where
  only := h.fields.C i
  pieces j := by
    show t.stable.link.rel _ _ (c.corrC j i)
    reckon only [h.fields, (h.axis j.1).links t.stable, (h.pulse j).links t.stable]
  eq := by simp [combC, Finset.sum_apply]

theorem packetConn (i j) :
    Packet (c.combConn t i j) (christoffel t.diff c.m i j) (fun k => c.corrConn k i j) where
  only := by
    show t.stable.link.rel _ _ (christoffel t.diff c.m i j)
    reckon only [h.fields]
  pieces k := by
    show t.stable.link.rel _ _ (c.corrConn k i j)
    reckon only [h.fields, (h.axis k.1).links t.stable, (h.pulse k).links t.stable]
  eq := by simp [combConn, Finset.sum_apply]

/-- Centered connection-product calculation: assuming the combined constraint
is neutral, the packet splitting gives Lorenz constraints for the waves, so
we can evaluate all surviving pairs of oscillatory contributions by `pConn_wave`. -/
theorem mean_pConn (i j : Fin 4) (hz : ∀ l, select 0 (c.combC t l) = c.combC t l) :
    select 0 (pConn (c.combConn t) (c.combConn t) i j) =
      pConn (christoffel t.diff c.m) (christoffel t.diff c.m) i j -
        unpack (c.stress false + c.stress true) i j := by
  have lor k : lorenz c.m.u (pd (c.axis k.1) (c.pulse k)) = 0 :=
    funext fun l => (h.packetC l).gone (hz l) k
  have term (k : Slot) : pConn (c.corrConn k) (c.corrConn (opp k)) i j =
      -half * unpack (c.stress k.1) i j := by
    have sym : c.stress k.1 = dust c.m.u (c.axis k.1) (c.pulse k) (c.pulse (opp k)) := by
      rcases k with ⟨_, _ | _⟩
      · exact dust_comm ..
      · rfl
    rw [sym]
    exact pConn_wave (lor k) (lor (opp k)) (h.weak_null k).1 i j
  calc
    _ = pConn (christoffel t.diff c.m) (christoffel t.diff c.m) i j +
        ∑ k, pConn (c.corrConn k) (c.corrConn (opp k)) i j := by
      ein_tensor [pConn, select_sum, select_sub,
        show ∀ i j k l, _ from fun i j k l => (h.packetConn i j).center_mul (h.packetConn k l)]
    _ = _ := by ein_tensor [term, Fintype.sum_prod_type, Fintype.sum_bool]

end Law
end Cloud

/-! ## Link utilities -/

theorem cng {X Y : Type} {f : X → Y → Prop} {x a y b} (h : f x y) (p : a = x) (q : b = y) :
    f a b := p ▸ q ▸ h

section

variable {P : RateLink 0 D E} {W : Worth R} {q : ℝ} (C : W.Cut q P) {ι : Type}

theorem sheet_vec {x : Sheet R} {y : Sheet S} (h : P.Fields x y) : P.vec 0 x y := by
  rintro (_ | _ | _ | _)
  · exact h.metric _
  · exact h.aux _
  · simpa only [mul_zero] using! h.lam
  · simpa only [mul_zero] using! h.f _

theorem unitRel (u : P.Unique) {x y} (h : P.rel 0 x y) (hx : IsUnit x)
    (dom : ∃ b, P.rel 0 (inverse x) b) :
    IsUnit y ∧ P.rel 0 (inverse x) (inverse y) := by
  obtain ⟨b, hb⟩ := dom
  have e : y * b = 1 :=
    u (h.mul hb) (by rw [Ring.mul_inverse_cancel _ hx, zero_add]; exact .one)
  have hy := isUnit_iff_exists_inv.mpr ⟨_, e⟩
  exact ⟨hy, hy.mul_left_cancel (e.trans (Ring.mul_inverse_cancel _ hy).symm) ▸ hb⟩

include C

theorem kernel0 {x} : W.pay q x ↔ P.rel 0 x 0 := by rw [← C.kernel, zero_add]
theorem kernelV {x : ι → R} : W.vec q x ↔ P.vec 0 x 0 :=
  forall_congr' (fun _ => kernel0 C)

theorem perturb {x y z} (h : P.rel 0 x z) (e : W.pay q (y-x)) : P.rel 0 y z := by
  simpa using ((kernel0 C).mp e).add h

theorem perturbV {x y : ι → R} {z} (h : P.vec 0 x z) (e : W.vec q (y-x)) :
    P.vec 0 y z := fun i => perturb C (h i) (e i)

theorem fill {x y} (h : x.Funded W 0) (g : P.Increment 0 x y) : P.Fields x y :=
  (C.single.fill h.toGood g (fun i => C.domain.mp (h.u i)) (C.domain.mp h.r)).1

theorem onlyCut {p : Slot → ℝ} {x : ι → Band R} {y} {a}
    (h : (P.nil p).vec 0 x y) (hx : OnlyV a x) :
    OnlyV a y := by
  intro i s hs
  apply C.single (h i s)
  rw [hx i s hs]
  exact .zero

end

/-! ## Mean: working with the full rephased system -/

section Rephased

variable {r : Rig D} (w : Rephased r)

def pulse (j : Slot) : Ten (Band R) :=
  (Nil.C (r.imag j) : Band R) • w.wave j

/-- `Cloud` in the original algebra. So we have a notion of stress even
before cutting and can later estimate it in different pricing schemes. -/
abbrev cloud : Cloud R := ⟨w.mean, w.axis, pulse w⟩

abbrev stress := (cloud w).stress
abbrev fast := (cloud w).fast

theorem pulse_only (j) : OnlyV (mode j) (pulse w j) := by
  intro i
  unfold pulse
  rw [Pi.smul_apply, smul_eq_mul, ← zero_add (mode j)]
  exact Only.C.mul (w.wave_only j i)

theorem law (g : w.Ok) : (cloud w).Law r.low := by
  constructor <;> simp only
  exacts [g.mean_good, w.mean_only, g.only, pulse_only w, g.curl, g.null]

theorem stress_eq (j : Bool) :
    stress w j = dust w.mean.u (w.axis j) (w.wave (j, true)) (w.wave (j, false)) := by
  have pairI : (Nil.C (r.imag (j, true)) : Band R) * Nil.C (r.imag (j, false)) = 1 := by
    rw [← map_mul]
    simp [Rig.imag, r.I_sq]
  simp only [stress, Cloud.stress, pulse, dust_smul, pairI, one_smul]

/-- Access empty coefficient through its homomorphism property. -/
abbrev baseline (t : D.Twist Slot) := RateLink.graph Nil.base t.base_diff

variable {w}

theorem fieldsBase (h : w.Ok) : (baseline r.low).Fields w.mean r.base := by
  rw [← h.mean_lineup.base]
  exact h.mean_good.graph _ _

theorem axisBase (g : w.Ok) (j) : (baseline r.low).vec 0 (w.axis j) (r.P j) := by
  intro i
  have := congrArg (fun x => (x i).coeff ∅) (g.axis j)
  simpa [vecMap] using! this

theorem crossBase (g : w.Ok) (j) :
    (bil w.mean.u (w.axis j) (w.axis (!j))).coeff ∅ =
      bil r.base.u (r.P j) (r.P (!j)) := by
  change (baseline r.low).rel 0 (bil w.mean.u (w.axis j) (w.axis (!j))) _
  reckon only [fieldsBase g, axisBase g]

end Rephased

section coarse

variable {r : Rig D} {w : Rephased r} {W : Worth R} {e d : ℝ} {p : Slot → ℝ}

/-- Fast part of differentiation: annihilates neutral terms; sends
`h` times a wave to exactly the corresponding fast correction. -/
def burst (w : Rephased r) (i : Fin 4) (x : Band R) :=
  w.diff i x - r.low.diff i x

theorem burst_eq (g : w.Ok) (i) (x) : burst w i x =
    ∑ j, Nil.C (inverse r.h * r.I j) * w.axis j i * spin j x := by
  rw [burst, g.twist, add_sub_cancel_left]

theorem burst_pulse (g : w.Ok) (j i l) :
    burst w i (Nil.C r.h * w.wave j l) = fast w j i l := by
  have hm := w.wave_only j l
  have hc : Only 0 (Nil.C r.h : Band R) := Only.C
  have e : Nil.C (inverse r.h) * Nil.C r.h = (1 : Band R) := by
    rw [← map_mul, Ring.inverse_mul_cancel _ r.unit_h, map_one]
  rw [burst_eq g]
  simp only [spin_mul, hc.spin_zero, zero_mul, zero_add, hm.spin_mode, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, ite_true, map_mul]
  have im : (Nil.C (r.imag j) : Band R) = (slotSign j : Band R) * Nil.C (r.I j.1) := by
    unfold Rig.imag slotSign; split <;> simp
  ein_tensor [fast, Cloud.fast, pd, pulse, im] with [e]

theorem burst_mean (g : w.Ok) (i l) : burst w i (w.mean.g l) = 0 := by
  have h : Only 0 (w.mean.g l) := w.mean_only _
  simp [burst_eq g, h.spin_zero]

theorem burst_chop (g : w.Ok) (i x) : burst w i x.chop = burst w i x := by
  have h j : spin j x.chop = spin j x := by
    ext s
    simp only [coeff_spin, Nil.coeff_chop]
    split
    · subst s; simp
    · rfl
  simp [burst_eq g, h]

/-- Hypotheses for mean estimates: general worth `W` and anisotropic pricing
of slots `p`. Later applied with three choices. -/
structure Coarse (w : Rephased r) (W : Worth R) (p : Slot → ℝ) (e d : ℝ) : Prop where
  ok : w.Ok
  size : w.Sized e W p
  rig : r.Sized e d W
  deluxe : W.Deluxe 0 D
  gap : d ≤ e
  lo : 0 ≤ e
  hi : e ≤ 1

namespace Coarse

variable (h : Coarse w W p e d)

include h

theorem freq (j) : W.vec 0 (r.low.freq j) := by
  change W.vec 0 (if _ then r.i • r.a j.1 else 0)
  split <;> reckon only [h.rig.i, h.rig.a]

theorem slope : (W.nil p).Slope 0 r.low.diff := h.deluxe.slope.twist h.freq p

theorem base : r.base.Funded W 0 := h.rig.base.mono (sub_nonpos.mpr h.gap)

theorem mean : w.mean.Funded (W.nil p) 0 :=
  h.ok.mean_lineup.funded h.base h.size.mean

theorem perturb_g : (W.nil p).vec (e-1) (w.full.g - w.mean.g) := by
  rw [← sub_add_cancel (w.full.g - w.mean.g)
    ((Nil.C r.h : Band R) • ∑ j, w.wave j)]
  reckon only [h.hi, h.size.mixed, h.rig.h, h.size.wave]

theorem full : w.full.Funded (W.nil p) 0 := by
  refine h.ok.lineup.funded h.base ?_
  rw [← sub_add_cancel w.full.g w.mean.g]
  reckon only [h.perturb_g, h.size.mean, h.hi]

theorem burst_pay {a x} (hx : (W.nil p).pay a x) (i) :
    (W.nil p).pay (a + 1-e) (burst w i x) := by
  rw [burst_eq h.ok]
  reckon only [hx, h.size.axis, h.rig.inv_h, h.rig.I]

/-- Along with `perturb_g`, the approximation we'll transfer to a cut.
The mixed remainder `z` gains two powers of `h`; `burst` loses one of these. -/
theorem perturb_dg (i) :
    (W.nil p).vec (e-1) (d4 w.diff w.full.g i -
      (d4 r.low.diff w.mean.g + ∑ j, fast w j) i) := by
  let z := w.full.g - w.mean.g - (Nil.C r.h : Band R) • ∑ j, w.wave j
  intro l
  have b := h.burst_pay (x := z l) (h.size.mixed l) i
  have hz : burst w i (z l) = burst w i (w.full.g l) - (∑ j, fast w j) i l := by
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_sum,
      ← burst_pulse h.ok]
    have a := burst_mean h.ok i l
    simp only [burst, Diff.sub, Diff.sum, sum_sub_distrib] at a ⊢
    rw [sub_eq_zero.mp a]
    abel
  have : (W.nil p).pay (e-1) (r.low.diff i ((w.full.g - w.mean.g) l) + burst w i (z l)) := by
    reckon only [b, h.slope, h.perturb_g]
  convert this using 1
  rw [hz, burst]; ein_diff [d4]

/-- Tiny away from the top ⇒ little to lose by ignoring fast phases. -/
theorem perturb_diff {x} (hx : (W.nil p).pay (-100) (Nil.chop x)) (i) :
    (W.nil p).pay (e-1) (w.diff i x - r.low.diff i x) := by
  change (W.nil p).pay _ (burst w i x)
  rw [← burst_chop h.ok]
  exact (h.burst_pay hx i).mono (by price only [h.lo])

theorem perturb_center {x} (hx : (W.nil p).pay (-100) (Nil.chop x)) :
    (W.nil p).pay (e-1) (x - select 0 x) := by
  rw [show x - select 0 x = x.chop - select 0 x.chop by
    ext s; by_cases a : s = univ
    · subst s; simp [coeff_select]
    · simp [coeff_select, a]]
  reckon only [hx, h.lo]

end Coarse

/-! ## Mean: passing through a coarse cut -/

variable {P : RateLink 0 D E} {t : E.Twist Slot}

/-- A representation of the cloud over another coefficient algebra `S`:
`P` relates objects in `R` to their images in `S`, killing errors sufficiently
small, and `tw.link p` does this coefficientwise, including slot costs.
This link knows how to transfer *low* derivatives. -/
structure Mirror (w : Rephased r) (W : Worth R) (p : Slot → ℝ) (e d : ℝ)
    (tw : P.Twists r.low t) (c : Cloud S) : Prop extends Coarse w W p e d where
  cut : W.Cut (e-1) P
  fields : (tw.link p).Fields w.mean c.m
  axis (j) : (tw.link p).vec 0 (w.axis j) (c.axis j)
  wave (j) : (tw.link p).vec 0 (pulse w j) (c.pulse j)

attribute [local reckon_unfold] pulse Rig.imag

theorem Coarse.mirror (h : Coarse w W p e d) (tw : P.Twists r.low t) (k : W.Cut (e-1) P) :
    ∃ c, Mirror w W p e d tw c := by
  have l := k.twists tw p
  obtain ⟨m, hm, _⟩ := l.fields h.mean
  choose a ha using fun j => l.repr (h.size.axis j)
  have b j : (W.nil p).vec 0 (pulse w j) := by reckon only [h.size.wave, h.rig.I]
  choose u hu using fun j => l.repr (b j)
  exact ⟨⟨m, a, u⟩, h, k, hm, ha, hu⟩

namespace Mirror

variable {c : Cloud S} {tw : P.Twists r.low t} (h : Mirror w W p e d tw c)

local notation "L" => (tw.link p)

include h

theorem cuts : (W.nil p).Cut (e-1) L := h.cut.twists tw p

theorem good : c.m.Good := h.cuts.single.good h.fields h.ok.mean_good

/-- The laws descend to the image cloud. -/
theorem law : c.Law t where
  good := h.good
  only := onlyCut h.cut (sheet_vec (P := L) h.fields) w.mean_only
  axis j := onlyCut h.cut (h.axis j) (h.ok.only j)
  pulse j := onlyCut h.cut (h.wave j) (pulse_only w j)
  curl j i k := by
    apply h.cuts.single ((h.axis j k).diff i)
    rw [h.ok.curl j i k]
    exact (h.axis j i).diff k
  null j := by
    apply h.cuts.unique (a := 0) (x := Nil.cut (both (!j)) (quad w.mean.u (w.axis j)))
    · reckon only [h.fields, h.axis]
    · rw [h.ok.null]; exact .zero

theorem scaled : ∃ z v, c.m.Scaled t.diff z v := by
  have a := h.ok.mean_lineup.scaled h.ok.scaled r.low.diff_C
  obtain ⟨z, hz⟩ := h.cuts.domain.mp (h.size.factor.embed p)
  obtain ⟨v, hv⟩ := h.cuts.domain.mp (h.size.inv.embed p)
  exact ⟨_, _, h.cuts.single.scaled h.fields a hz hv⟩

theorem cross (j) : IsUnit (bil c.m.u (c.axis j) (c.axis (!j))) := by
  have a : (L).rel 0 (bil w.mean.u (w.axis j) (w.axis (!j)))
      (bil c.m.u (c.axis j) (c.axis (!j))) := by
    reckon only [h.fields, h.axis]
  have b := a ∅
  rw [crossBase h.ok, sum_empty, add_zero] at b
  apply (Nil.isUnit_iff _).mpr
  exact (unitRel h.cut.single b (r.cross j) (h.cut.domain.mp (h.rig.cross j))).1

/-- Because the waves are small in the undifferentiated fields, even
full fields have image `c.m`. -/
theorem fullFields : (L).Fields w.full c.m := by
  have a := h.fields.increment
  apply fill h.cuts h.full
  refine ⟨perturbV h.cuts a.metric h.perturb_g, ?_, ?_, ?_⟩
  · rw [h.ok.lineup.aux, ← h.ok.mean_lineup.aux]; exact a.aux
  · rw [h.ok.lineup.lam, ← h.ok.mean_lineup.lam]; exact a.lam
  · rw [h.ok.lineup.f, ← h.ok.mean_lineup.f]; exact a.f

theorem fastLink (j i) : (L).vec 0 (fast w j i) (c.fast j i) := by
  simp only [fast, Cloud.fast]
  reckon only [h.axis, h.wave]

theorem stressLink (j) : (L).vec 0 (stress w j) (c.stress j) := by
  simp only [stress, Cloud.stress]
  reckon only [h.fields, h.axis, h.wave]

/-- But with a derivative the fast corrections also show up.
This governs the images of the connection and constraint. -/
theorem dg (i) : (L).vec 0 (d4 w.diff w.full.g i) ((d4 t.diff c.m.g + ∑ j, c.fast j) i) := by
  refine perturbV h.cuts ?_ (h.perturb_dg i)
  reckon only [h.fields, h.fastLink]

theorem connLink (i) :
    (L).vec 0 (christoffel w.diff w.full i) (c.combConn t i) := by
  rw [Cloud.combConn_eq]
  reckon only [h.dg, h.fullFields]

theorem packetLink : (L).vec 0 (w.full.C w.diff) (c.combC t) := by
  rw [Cloud.combC_eq, sheet_C]
  reckon only [h.dg, h.fullFields]

/-- The full constraint being tiny away from the top, its image
is neutral. Therefore in fact it matches the mean constraint (`cLink`). -/
theorem centerC (i) : select 0 (c.combC t i) = c.combC t i := by
  refine h.cuts.unique (perturb h.cuts ?_ (h.perturb_center (h.size.C i))) (h.packetLink i)
  reckon only [h.packetLink]

theorem cLink : (L).vec 0 (w.full.C w.diff) (c.m.C t.diff) := by
  intro i
  rw [← (h.law.packetC i).center, h.centerC]
  exact h.packetLink i

theorem centerConnLink (i j k) :
    (L).rel 0 (select 0 (unpack (christoffel w.diff w.full i) j k))
      (unpack (christoffel t.diff c.m i) j k) := by
  unfold unpack
  rw [← (h.law.packetConn _ _).center]
  reckon only [h.connLink]

/-- Centered, the differentiated term of Ricci goes to its mean analogue:
under centering we can switch to slow derivatives and pass them through. -/
theorem dConnLink (i j) :
    (L).rel 0 (select 0 (dConn w.diff (christoffel w.diff w.full) i j))
      (dConn t.diff (christoffel t.diff c.m) i j) := by
  simp only [dConn, select_sum, select_sub, h.ok.center_diff]
  reckon only [h.centerConnLink]

theorem pConnLink (i j) :
    (L).rel 0 (select 0 (pConn (christoffel w.diff w.full) (christoffel w.diff w.full) i j))
      (select 0 (pConn (c.combConn t) (c.combConn t) i j)) := by
  reckon only [h.connLink]

/-- Full Ricci goes to the mean Ricci minus the stress defect.
Apply `mean_pConn` in the image. -/
theorem ricLink : (L).vec 0 (w.full.ric w.diff)
    (c.m.ric t.diff - (c.stress false + c.stress true)) := by
  -- It suffices to relate the centers; the noncentral part is tiny.
  have lift {x : Ten (Band R)} {y z : Ten (Band S)}
      (a : (W.nil p).vec (-100) (vecMap Nil.chop x))
      (l : ∀ i j, (L).rel 0 (select 0 (unpack x i j)) (unpack y i j - unpack z i j)) :
      (L).vec 0 x (y-z) := by
    rintro ⟨i, j⟩
    exact perturb h.cuts (l i j) (h.perturb_center (a _))
  refine lift h.size.ric fun i j => ?_
  have sc := h.ok.lineup.scaled h.ok.scaled h.ok.diff_C
  obtain ⟨_, _, sy⟩ := h.scaled
  exact cng ((h.dConnLink i j).add (h.pConnLink i j))
    ((congrArg (select 0) (ric_conn h.ok.good sc i j)).trans (select_add ..))
    (by rw [ric_conn h.good sy, add_sub_assoc, h.law.mean_pConn i j h.centerC])

/-- If tiny away from top (e.g. constraint or Ricci),
we can transfer even full derivatives. -/
theorem dLink {ι : Type} {x : ι → Band R} {y}
    (hx : (W.nil p).vec (-100) (vecMap Nil.chop x)) (l : (L).vec 0 x y) (i) :
    (L).vec 0 (d4 w.diff x i) (d4 t.diff y i) :=
  fun j => perturb h.cuts (by unfold d4; reckon only [l]) (h.perturb_diff (hx j) i)

theorem testLink :
    (L).vec 0 (testDiv w.diff w.full (w.full.ric w.diff))
      (testDiv t.diff c.m (c.m.ric t.diff - (c.stress false + c.stress true))) := by
  reckon only [h.fullFields, h.cLink, h.ricLink, h.dLink h.size.ric h.ricLink]

/-- Passing contracted Bianchi through the cut, subtracting contracted
Bianchi for the image mean, and separating contributions, we get the
conservation law for each image stress. -/
theorem test (j : Bool) : testDiv t.diff c.m (c.stress j) = 0 := by
  obtain ⟨_, _, sy⟩ := h.scaled
  have sc := h.ok.lineup.scaled h.ok.scaled h.ok.diff_C
  have b := h.cuts.single.vec h.testLink
    (cng (RateLink.vec.zero (P := L) (a := 0)) (testDiv_ric h.ok.good sc) rfl)
  rw [testDiv_sub_add, sub_eq_zero, testDiv_ric h.good sy] at b
  exact h.law.separate h.cross b.symm j

theorem bLink :
    (L).vec 0 (w.full.B w.diff (w.full.C w.diff)) (c.m.B t.diff (c.m.C t.diff)) := by
  change (L).vec 0
    (B w.full.g w.full.u w.full.a (w.full.C w.diff) (d4 w.diff (w.full.C w.diff)))
    (B c.m.g c.m.u c.m.a (c.m.C t.diff) (d4 t.diff (c.m.C t.diff)))
  reckon only [h.fullFields, h.cLink, h.dLink h.size.C h.cLink]

/-- The image of the full reduced residual is the effective drive of
the image cloud. -/
theorem forceLink : (L).vec 0 (w.full.F w.diff)
    (drive t.diff c.m c.stress) := by
  unfold drive
  rw [F_split _ h.ok.good, F_split _ h.good, sub_add, ← smul_sub]
  reckon only [h.fullFields, h.bLink, h.ricLink]

end Mirror

/-- Bring back both effective equations to the original algebra:
stress conservation and matching of full and mean (stress-corrected)
residual, up to errors at relative frequency price. -/
theorem Coarse.balance (h : Coarse w W p e d) :
    (∀ j, (W.nil p).vec (e-1) (testDiv r.low.diff w.mean (stress w j))) ∧
    (W.nil p).vec (e-1) (w.full.F w.diff - drive r.low.diff w.mean (stress w)) := by
  obtain ⟨S, _, _, E, P, k⟩ := Worth.exists_cut h.deluxe.slope h.deluxe.coins.some
    (sub_nonpos.mpr h.hi)
  obtain ⟨t, tw⟩ := k.twist h.freq
  obtain ⟨c, g⟩ := h.mirror tw k
  constructor
  · intro j
    apply (kernelV g.cuts).mpr
    rw [← g.test j]
    reckon only [g.fields, g.stressLink]
  · apply (kernelV g.cuts).mpr
    have a : (tw.link p).vec 0 (drive r.low.diff w.mean (stress w))
        (drive t.diff c.m c.stress) := by reckon only [g.fields, g.stressLink]
    exact cng (g.forceLink.sub a) rfl (sub_self _).symm

end coarse

/-! ## Coefficient calculus in the neutral band -/

section coeff
omit [Algebra ℚ R]

variable {x : Band R}

lemma neutral_mul (y : Band R) (s : Chord) (hx : Only 0 x) :
    (x*y).coeff s = ∑ t ∈ s.powerset.filter
      (fun t => t = ∅ ∨ (∃ j, t = both j) ∨ t = univ), x.coeff t * y.coeff (s \ t) := by
  rw [Nil.coeff_mul]
  symm
  apply sum_filter_of_ne
  rintro t _ h
  exact grade_zero t |>.mp <| by_contra fun ht => h (by rw [hx t ht, zero_mul])

lemma coeff_base_mul (x y : Band R) :
    (x*y).coeff ∅ = x.coeff ∅ * y.coeff ∅ :=
  map_mul (Nil.base : Band R →+* R) x y

lemma coeff_pair_mul (y : Band R) (j) (hx : Only 0 x) :
    (x*y).coeff (both j) = x.coeff ∅ * y.coeff (both j) + x.coeff (both j) * y.coeff ∅ := by
  rw [neutral_mul y _ hx,
    show (both j).powerset.filter _ = {∅, both j} by cases j <;> decide]
  cases j <;> simp +decide

lemma coeff_top_mul (j) (y : Band R) (hx : Only 0 x) :
    (x*y).coeff univ =
      x.coeff ∅ * y.coeff univ +
        (x.coeff univ * y.coeff ∅ +
          (x.coeff (both j) * y.coeff (both (!j)) + x.coeff (both (!j)) * y.coeff (both j))) := by
  rw [neutral_mul y _ hx,
    show univ.powerset.filter _ = {∅, univ, both j, both (!j)} by cases j <;> decide]
  have swap (k) : univ \ both k = both (!k) := by cases k <;> decide
  cases j <;> simp +decide [swap]

lemma base_C (x : R) : (Nil.C x : Band R).coeff ∅ = x := by simp

end coeff

-- Extract coefficients in `ein_tensor`. For products, need neutrality evidence for
-- first factor as a simp lemma. Use `j, !j` as beam order in the top coefficient.

open Lean in
local syntax "ein_band " term:max " [" Parser.Tactic.simpLemma,* "]"
    (" with " "[" Parser.Tactic.rwRule,* "]")? : tactic
local macro_rules
| `(tactic| ein_band $j [$args,*] $[with [$hs,*]]?) => do
  `(tactic| ein_tensor [smul_eq_mul, coeffV, Nil.coeff_add, Nil.coeff_sub, Nil.coeff_zero,
      Nil.coeff_neg, Nil.coeff_sum, Nil.algebraMap_apply, Nil.coeff_C_mul, base_C, two_mul,
      coeff_base_mul, coeff_pair_mul, coeff_top_mul $j,
      add_zero, zero_add, neg_zero, mul_zero, zero_mul,
      $args,*] $[with [$hs,*]]?)

/-! ## Stress structure -/

section

/-- Monomial with support `s`. -/
def eps (s : Chord) : Band R := Nil.single s 1

/-- Divisible by monomial `s`. -/
def DivBy (s : Chord) (x : Band R) : Prop :=
  ∀ t, ¬s ⊆ t → x.coeff t = 0

variable {s : Chord} {x : Band R}

omit [Algebra ℚ R]

theorem coeff_eps_mul (s t) (x : Band R) :
    (eps s * x).coeff t = if s ⊆ t then x.coeff (t \ s) else 0 := by
  rw [eps, Nil.coeff_single_mul, one_mul]

theorem DivBy.factor (h : DivBy s x) : ∃ y, x = eps s * y := by
  refine ⟨⟨fun t => x.coeff (t ∪ s)⟩, ?_⟩
  ext t
  rw [coeff_eps_mul]
  split
  · rename_i k
    exact congrArg x.coeff (sdiff_union_of_subset k).symm
  · exact h t ‹_›

theorem eps_union (s t) (h : Disjoint s t) :
    eps s * eps t = (eps (s ∪ t) : Band R) := by
  ext u
  rw [coeff_eps_mul]
  simp only [eps, Nil.coeff_single]
  rw [Finset.disjoint_left] at h
  split_ifs <;> first | rfl | exfalso; grind

theorem DivBy.mul_zero {y} (a : DivBy s x) (b : DivBy s y) (h : s.Nonempty) :
    x * y = 0 := by
  have z : eps s * x = 0 := by
    ext t
    simp [coeff_eps_mul, a (t \ s) (by grind)]
  obtain ⟨_, rfl⟩ := b.factor
  rw [← mul_assoc, mul_comm x, z, zero_mul]

end

section
variable {r : Rig D} {w : Rephased r}

lemma marked {s} {t : D.Twist Slot} {x : Ten (Band R)} {y}
    (h : (baseline t).vec 0 x y) :
    (∀ i, DivBy s (((eps s : Band R) • x) i)) ∧ coeffV ((eps s : Band R) • x) s = y := by
  constructor
  · intro i z hz
    simp [coeff_eps_mul, hz]
  · funext i
    simpa [coeffV, coeff_eps_mul] using (show (x i).coeff ∅ = y i from h i)

/-- Factor out the single-slot variable; then the leading coefficient is
the empty one, for which we have a link. -/
lemma extract (w : Rephased r) (j : Slot) :
    ∃ x, w.wave j = (eps {j} : Band R) • x ∧
      (baseline r.low).vec 0 x (w.amp j) := by
  have h i : DivBy {j} (w.wave j i) := fun _ ht =>
    (w.wave_only j i).mode_support (by simpa using ht)
  choose x e using fun i => (h i).factor
  refine ⟨x, funext e, fun i => ?_⟩
  change (x i).coeff ∅ = (w.wave j i).coeff {j}
  rw [e, coeff_eps_mul, ite_eq_left Subset.rfl, sdiff_self]
  rfl

/-- Leading part of the stress. All nonzero coefficients contain the pair
(so: pair or top, by neutrality). -/
lemma leading (h : w.Ok) (j) :
    (∀ i, DivBy (both j) (stress w j i)) ∧
    coeffV (stress w j) (both j) =
      dust r.base.u (r.P j) (w.amp (j, true)) (w.amp (j, false)) := by
  obtain ⟨x, ex, hx⟩ := extract w (j, true)
  obtain ⟨y, ey, hy⟩ := extract w (j, false)
  rw [stress_eq, ex, ey, dust_smul, eps_union _ _ (by simp),
    show {(j, true)} ∪ {(j, false)} = both j by simp [both]]
  apply marked (t := r.low)
  reckon only [fieldsBase h, axisBase h, hx, hy]

/-- Consequently this is also where the conservation test starts: it acts
there with the base geometry and the indicated frequency twist. -/
theorem testPair (h : w.Ok) (j : Bool) (s : Ten R)
    (ls : coeffV (stress w j) (both j) = s) :
    coeffV (testDiv r.low.diff w.mean (stress w j)) (both j) =
      lorenz r.base.u (d4 D s + pd (r.low.freqAt (both j)) s) - mv s (advector D r.base) := by
  have u i : Only 0 (w.mean.u i) := (law w h).fields.u i
  have t i : Only 0 (stress w j i) := (law w h).pure_stress j i
  have u₀ i : (w.mean.u i).coeff ∅ = r.base.u i := (fieldsBase h).u i
  have t₀ i : (stress w j i).coeff ∅ = 0 := (leading h j).1 i ∅ (by simp [both])
  have t₁ i : (stress w j i).coeff (both j) = s i := congrFun ls i
  have a : (baseline r.low).vec 0
      (advector r.low.diff w.mean) (advector D r.base) := by reckon only [fieldsBase h]
  have adv i : (advector r.low.diff w.mean i).coeff ∅ = advector D r.base i := a i
  unfold testDiv
  ein_band j [lorenz, pd, d4, mv, Diff.Twist.coeff_diff, t₀, D.zero, u, t, u₀, t₁, adv]

/-- Recover a second factor for `s` given a first factor `n`
(and `k` pairing to one with `n`). -/
def polar (n k : Four R) (s : Ten R) : Four R :=
  (2 : R) • mv s k - bil s k k • n

theorem rank_bent (p n k z : Four R) (a c : R) (hk : n ⬝ᵥ k = 1)
    (e : p = c • n + z) (hz : ∀ i j, z i * z j = 0) :
    a • symMul p p = symMul n (polar n k (a • symMul p p)) := by
  rw [e]
  ein_tensor [symMul, polar, mv, bil, dotProduct] with [hz, hk]

omit [Algebra ℚ R] in
theorem delta_divisible {x : Band R} {y : R} {j : Bool}
    (hx : Only 0 x) (e : Nil.cut (both j) x = Nil.C y) :
    DivBy (both (!j)) (x - Nil.C y) := by
  intro s hs
  by_cases g : grade s = 0
  · have sub : s ⊆ both j := by
      rcases (grade_zero s).mp g with rfl | ⟨k, rfl⟩ | rfl
      · simp
      · cases k <;> cases j <;> simp_all
      · simp at hs
    have h := congrArg (fun z => z.coeff s) e
    rw [Nil.coeff_cut, ite_eq_left sub] at h
    rw [Nil.coeff_sub, h, sub_self]
  · rw [Nil.coeff_sub, hx s g, Only.C s g, sub_zero]

/-- Factorization through a base normal. Indeed, the axis correction `z`
comes with the opposite pair so is square-zero. The explicit `polar`
formula will allow transfer even without sharp bounds on that correction
or the fast waves. -/
theorem stress_rank (g : w.Ok) (j) (n k : Four R) (c : R)
    (hk : n ⬝ᵥ k = 1) (hn : c • n = r.P j) :
    stress w j = symMul (vecMap Nil.C n)
      (polar (vecMap Nil.C n) (vecMap Nil.C k) (stress w j)) := by
  let z := w.axis j - vecMap Nil.C (r.P j)
  have f i := delta_divisible (g.only j i)
    (show Nil.cut (both j) (w.axis j i) = Nil.C (r.P j i) from congrFun (g.axis j) i)
  apply rank_bent (w.axis j) _ _ z _ (Nil.C c)
  · simpa [vecMap, dotProduct, map_sum] using congrArg (Nil.C : R →+* Band R) hk
  · unfold z
    rw [← hn, show vecMap Nil.C (c • n) = (Nil.C c : Band R) • vecMap Nil.C n from
      funext fun _ => map_mul .., add_sub_cancel]
  · intro a b
    exact (f a).mul_zero (f b) (by simp [both])

end

/-! ## Rays: full hypotheses and transport equation -/

open DualNumber

section

variable {e d : ℝ}
variable {o : Outlook D}
  {w : Rephased o.rig}

def partner (o : Outlook D) (j : Bool) := vecMap still (o.n j)

/-- Intensity: scalar multiplying the normalized null square at pair order. -/
def light (o : Outlook D) (w : Rephased o.rig) (j : Bool) :=
  o.intensity j (w.amp (j, true)) (w.amp (j, false))

/-- Direction multiplying D in the ray derivative (for both value and variation). -/
def tangent (o : Outlook D) (j : Bool) :=
  mv o.rig.base.u (o.N j)

/-- Lower-order ray transport coefficient. -/
def drift (o : Outlook D) (j : Bool) :=
  testDiv D.onDual o.rig.base (symMul (o.N j) (o.N j)) ⬝ᵥ partner o j

/-- Ray transport operator. -/
def resid (o : Outlook D) (j : Bool) (x : R[ε]) :=
  (∑ i, tangent o j i * D.onDual i x) + drift o j * x

variable [Epoch]

/-- Hypotheses for the weather estimate. -/
structure Day (o : Outlook D) (w : Rephased o.rig) (e d : ℝ) (b s : Bool → R) : Prop
    extends o.Ok e d where
  num : 0 < Ep.z ∧ 100 * Ep.z ≤ Ep.l ∧ Ep.l ≤ d ∧ 100*d ≤ e ∧ e ≤ 0.001
  wave : w.Ok
  sized (loc) : w.Sized e (o.coarse loc) (Outlook.fare loc)
  face (j) : o.Face e j (b j) (s j) (light o w j)

/-- Very sensitive pricing of variations, accessible on normalized geometry.
`o.sunny` itself has variation price shift `o.r`; here we ask for a further
gain of `e-2*d`. -/
abbrev sharp (o : Outlook D) (e d : ℝ) (l : Option Bool) :=
  (o.cost l).dual (o.r-e+2*d)

namespace Day

variable {b s : Bool → R} (h : Day o w e d b s)

include h

theorem k_mul (j) : o.k j * inverse (o.k j) = 1 := by
  apply Ring.mul_inverse_cancel
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, h.k_fst]
  exact isUnit_one

theorem kN (j) : (o.k j) • o.N j = o.rig.P j := by
  rw [Outlook.N, smul_smul, h.k_mul, one_smul]

theorem partner_N (j) : o.N j ⬝ᵥ partner o j = 1 := by
  calc
    _ = o.k j * inverse (o.k j) := by ein_tensor [Outlook.N, partner, Outlook.k, dotProduct]
    _ = 1 := h.k_mul j

theorem null_N (j) : quad o.rig.base.u (o.N j) = 0 := by
  ein_tensor [Outlook.N, quad, bil] with [h.null j]

theorem orth_N (j) :
    bil o.rig.base.u (o.rig.low.freqAt (both j)) (o.N j) = 0 := by
  have low : o.rig.low.freqAt (both j) = o.rig.i • o.rig.a j := by
    funext i; simp [Diff.Twist.freqAt, both, Rig.low]
  rw [low]
  ein_tensor [Outlook.N, bil] with [h.ortho j]

theorem fst_N (j) : fstV (o.N j) = fstV (o.rig.P j) := by
  rw [← h.kN]
  ein_dual [fstV] with [h.k_fst j]

theorem fst_tangent (j) : fstV (tangent o j) = o.V j := by
  suffices a : (RateLink.atFst D).vec 0 (tangent o j) (o.V j) from funext a
  unfold tangent Outlook.V
  rw [← h.fst_N]
  reckon only [o.rig.good.fst_link D, RateLink.vec_fst (D := D) (o.N j)]

theorem stress_divisible (j i) : DivBy (both j) (stress w j i) :=
  (leading h.wave j).1 i

theorem stress_pair (j) :
    coeffV (stress w j) (both j) = (light o w j) • symMul (o.N j) (o.N j) := by
  rw [(leading h.wave j).2, ← h.kN]
  ein_tensor [light, Outlook.intensity, dust, symMul]

/-- At pair order the test, contracted with partner, reads off transport.
Nullity and modulation orthogonality kill the phase term and simplify
terms differentiating intensity. -/
theorem ray_eq (j) :
    coeffV (testDiv o.rig.low.diff w.mean (stress w j)) (both j) ⬝ᵥ partner o j =
      resid o j (light o w j) := by
  rw [testPair h.wave j _ (h.stress_pair j)]
  ein_diff [resid, dotProduct, lorenz, d4, symMul, mv, pd, drift, testDiv, tangent, quad, bil]
    with [h.null_N j, h.orth_N j, h.partner_N j]

/-! ## Rays: estimates -/

theorem dayCoarse (l) : Coarse w (o.coarse l) (Outlook.fare l) e d :=
  ⟨h.wave, h.sized l, h.coarse l, ((h.budget l).dual _).mono (by price only [h.num]),
    by price only [h.num], by price only [h.num], by price only [h.num]⟩

theorem partner_pay (l j k) :
    ((o.cost l).dual k).vec 0 (partner o j) := by
  intro i
  exact ⟨h.n l j i, .zero⟩

theorem base_sharp (l) : o.rig.base.Funded (sharp o e d l) (Ep.z-e) := by
  rw [sharp, Sheet.funded_dual]
  refine ⟨h.base l, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals reckon only [h.num, h.dBase l]

theorem dg_sharp (l i) :
    (sharp o e d l).vec (Ep.z-e) (d4 D.onDual o.rig.base.g i) := by
  intro j
  refine ⟨h.Dg l i j, ?_⟩
  change (o.cost l).pay _ (D i (o.rig.base.snd.g j))
  reckon only [h.num, h.dBase l, (h.budget l).slope]

theorem N_sharp (j) : (sharp o e d (some j)).vec 0 (o.N j) := by
  have a : (o.ray j).vec 0 (fstV (o.N j)) := by
    rw [h.fst_N]
    reckon only [(h.coarse (some j)).P]
  intro i
  exact ⟨a i, (h.dN j i).mono (by price only [h.num])⟩

theorem dN_sharp (j i) : (sharp o e d (some j)).vec (Ep.z-e) (d4 D.onDual (o.N j) i) := by
  intro k
  constructor
  · change (o.ray j).pay _ (D i (fstV (o.N j) k))
    rw [h.fst_N]
    exact h.DP _ _ _ _
  · change (o.ray j).pay _ (D i (sndV (o.N j) k))
    reckon only [h.num, h.dN, (h.budget (some j)).slope]

theorem tangent_sharp (j) : (sharp o e d (some j)).vec 0 (tangent o j) := by
  unfold tangent
  reckon only [h.N_sharp, h.base_sharp]

theorem drift_sharp (j) : (sharp o e d (some j)).pay (Ep.z-e) (drift o j) := by
  have dc : (sharp o e d (some j)).vec (Ep.z-e) (o.rig.base.C D.onDual) := by
    rw [sheet_C]
    reckon only [h.base_sharp, h.dg_sharp]
  have dp (i) : (sharp o e d (some j)).vec (Ep.z-e)
      (d4 D.onDual (symMul (o.N j) (o.N j)) i) := by
    rw [show d4 D.onDual (symMul (o.N j) (o.N j)) i =
        (2 : R[ε]) • symMul (d4 D.onDual (o.N j) i) (o.N j) by ein_diff [d4, symMul]]
    reckon only [h.N_sharp, h.dN_sharp]
  unfold drift testDiv
  reckon only [h.N_sharp, h.base_sharp, dc, dp, h.partner_pay]

/-- Mean errors are cheap even in sunny pricing: we can afford to switch
the price of variations for all coefficients at the observation point,
and on each ray for coefficients involving only that ray's slots. -/
theorem sunny_coeff {l x} (hx : ((o.coarse l).nil (Outlook.fare l)).pay (e-1) x)
    (t) (cheap : ∀ j ∈ t, Outlook.fare l j = 0.008) :
    (o.sunny l).pay (-0.08) (x.coeff t) := by
  have lim : (t.card : ℝ) ≤ 4 := by
    exact_mod_cast card_slot_univ ▸ card_le_card (subset_univ t)
  have sum : ∑ j ∈ t, Outlook.fare l j = (t.card : ℝ) * 0.008 := by
    rw [sum_congr rfl cheap, sum_const, nsmul_eq_mul]
  refine ⟨(hx t).1.mono ?_, (hx t).2.mono ?_⟩
  · price only [lim, sum, h.num]
  · unfold Outlook.cap; price only [lim, sum, h.num, h.floor]

/-- Hence effective transport is very accurate, even for variations. -/
theorem light_residual (j) :
    (o.sunny (some j)).pay (-0.08) (resid o j (light o w j)) := by
  have a : (o.sunny (some j)).vec (-0.08)
      (coeffV (testDiv o.rig.low.diff w.mean (stress w j)) (both j)) := by
    intro i
    apply h.sunny_coeff ((h.dayCoarse _).balance.1 j i)
    intro k hk
    simp [Outlook.fare, (mem_both _ _).mp hk]
  rw [← h.ray_eq]
  reckon only [a, h.partner_pay]

/-- Bootstrap estimate for scalar transport. Treat nominal drift as
a perturbation on this short ray; the change from trace gains
`.7 * Ep.l` on current bounds. -/
theorem scalar {j a x} (hx : (o.ray j).pay a (o.trace j x))
    (err : (o.ray j).pay (a-e+Ep.z) (o.along j x + (drift o j).fst * x)) :
    (o.ray j).pay a x ∧ (o.ray j).pay (a - 0.7*Ep.l) (x - o.trace j x) := by
  have step {u} (hu : a ≤ u) (p : (o.ray j).pay u x) :
      (o.ray j).pay (u - 0.7*Ep.l) (x - o.trace j x) := by
    apply h.along
    rw [← add_sub_cancel_right (o.along j x) ((drift o j).fst * x)]
    reckon only [h.num, h.drift_sharp j, err, hu, p]
  have r : (o.ray j).pay a x := by
    refine Worth.bootstrap (P := fun u => (o.ray j).pay u x)
      (show 0 < 0.7*Ep.l by price only [h.num]) ?_ ?_
    · obtain ⟨u, p⟩ := (h.budget (some j)).priced x
      exact ⟨_, le_max_left .., p.mono (le_max_right ..)⟩
    · intro u hu p
      rw [← sub_add_cancel x (o.trace j x)]
      reckon only [hx, step hu p]
  exact ⟨r, step le_rfl r⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem resid_fst (j x) :
    o.along j x.fst + (drift o j).fst * x.fst = (resid o j x).fst := by
  ein_diff [Outlook.along, resid, fstV, Diff.onDual] with [h.fst_tangent j]

set_option backward.isDefEq.respectTransparency.types false in
/-- Applying the nominal operator to variation minus proposed variation
(`s` times nominal) gives the mismatch in the residual, less terms from
varying the normalized geometry. -/
theorem resid_var (j) (x : R[ε]) :
    o.along j (x.snd - s j * x.fst) + (drift o j).fst * (x.snd - s j * x.fst) =
      (resid o j x).snd - s j * (resid o j x).fst -
      ((∑ i, (tangent o j i).snd * D i x.fst) + (drift o j).snd * x.fst) := by
  ein_diff [Outlook.along, resid, fstV, Diff.onDual] with [h.fst_tangent j, (h.face j).along]

/-- Propagate first nominal intensity, then the more stringent estimate
on its variation. Indeed the latter uses sharp variation estimates on the
transport operator, with only base-price bounds on nominal intensity. -/
theorem ray_result (j) :
    let x := light o w j
    (o.sunny none).pay 0 x ∧
    (o.cost none).pay (-0.7*Ep.l) (x.fst - half * b j) ∧
    (o.cost none).pay (o.r - 0.9*e) (x.snd - s j * x.fst) := by
  intro x
  have f : o.Face e j (b j) (s j) x := h.face j
  have err : (o.sunny (some j)).pay (-0.08) (resid o j x) := h.light_residual j
  obtain ⟨p, g⟩ := h.scalar (j := j) (x := x.fst) (a := 0)
    (by
      rw [← sub_add_cancel (o.trace j x.fst) (half * b j)]
      reckon only [f.lead, f.nominal, h.num])
    (by rw [h.resid_fst]; reckon only [err, h.num])
  have v : (o.ray j).pay (o.r - 0.9*e) (x.snd - s j * x.fst) := by
    refine (h.scalar ?_ ?_).1
    · rw [map_sub, map_mul, f.trace]
      exact f.variation
    · rw [h.resid_var]
      reckon only [p, err, f.shift, h.num, h.tangent_sharp j, h.drift_sharp j,
        (h.budget (some j)).slope]
  refine ⟨⟨h.localize j p, h.localize j ?_⟩, h.localize j ?_, h.localize j v⟩
  · rw [← sub_add_cancel x.snd (s j * x.fst)]
    reckon only [p, v, f.shift, h.num]
  · rw [← sub_add_sub_cancel x.fst (o.trace j x.fst)]
    reckon only [g, f.nominal]

theorem light_pay (j) : (o.sunny none).pay 0 (light o w j) := (h.ray_result j).1

end Day
end

/-! ## The exact frozen problem -/

/-- Geometry entering the column formula. -/
structure Frame (u : Ten R) (n a : Bool → Four R) : Prop where
  null (j) : bil u (n j) (n j) = 0
  orth (j) : bil u (a j) (n j) = 0
  self (j) : IsUnit (bil u (a j) (a j))
  across (j) : IsUnit (bil u (a j) (n (!j)))
  time : IsUnit (unpack u 0 0)

def target (u : Ten R) (n a : Bool → Four R) : Ten R :=
  column u (n false) (n true) (a false) (a true)

/-- Data entering the exact frozen problem:

* mean metric and auxiliary fields (`m`),
* pair stresses `s` (including their top-order responses),
* intensities `l`,
* normalized beam covectors `n`, modulation covectors `a`, imaginary unit `i`.
-/
structure Ice (R : Type) where
  m : Sheet (Band R)
  n : Bool → Four R
  a : Bool → Four R
  i : R
  s : Bool → Ten (Band R)
  l : Bool → R

/-- The remaining differential operator, seeing only the LF phases. -/
def cold (i : R) (a : Bool → Four R) : (Diff.silent (Fin 4) R).Twist Slot where
  freq j := if j.2 then i • a j.1 else 0
  closed _ _ _ := rfl

namespace Ice

variable (r : Ice R)

def twist := cold r.i r.a
def u := coeffV r.m.u ∅
def rhs := drive r.twist.diff r.m r.s

/-- The frozen equations (no estimates!):

* neutral extensions, no top metric, flat auxiliary fields;
* rank-one pair stress, polarized with at least one beam factor even through top degree;
* trace and divergence vanish with respect to the mean metric;
* mean drive (`rhs`) zero except at the top.

This last residual at top degree is minus the force of interest. -/
structure Frozen : Prop where
  good : r.m.Good
  only : OnlyV 0 r.m
  no_top : coeffV r.m.g univ = 0
  aux : r.m.a = 0
  lam : r.m.lam = 0
  f : r.m.f = 0
  frame : Frame r.u r.n r.a
  imag : r.i * r.i = -1
  only_s (j) : OnlyV 0 (r.s j)
  support (j h) : DivBy (both j) (r.s j h)
  pair (j) : coeffV (r.s j) (both j) = r.l j • symMul (r.n j) (r.n j)
  rank (j) : ∃ z, r.s j = symMul (vecMap Nil.C (r.n j)) z
  trace (j) : tr r.m.u (r.s j) = 0
  test (j) : testDiv r.twist.diff r.m (r.s j) = 0
  eqn : vecMap Nil.chop r.rhs = 0

/-- Computation of the force. The proof yields useful rigidity as well: if there is
no pair intensity, there is no metric correction or stress. -/
structure Answer : Prop where
  formula : -coeffV r.rhs univ = (4 * r.l false * r.l true) • target r.u r.n r.a
  rigidity : (∀ j, r.l j = 0) →
    (∀ t, t ≠ ∅ → coeffV r.m.g t = 0) ∧ (∀ j, r.s j = 0)

end Ice

/-! ## Computing with two waves -/

/-- Half-polarization (ordered, not symmetrized). -/
def quadMix (u : Ten R) (p q : Four (Ten R)) : Ten R :=
  pack fun i j =>
    (∑ k, ∑ l, unpack (raiseBoth u (p i)) k l * unpack (q k) l j) -
    (∑ k, lorenz u p k * unpack (gamma u q k) i j) -
    (∑ k, ∑ l, unpack (gamma u p k) i l * unpack (gamma u q l) k j)

/-- Crossing formula for a purely positive-degree derivative.
`a` and `v` split its leading coefficient as scalar times shape. -/
theorem quadratic_coeff (j : Bool) (u : Ten (Band R)) (p : Four (Ten (Band R)))
    (U : Ten R) (a : Bool → R) (v : Bool → Four (Ten R))
    (hu : ∀ i, Only 0 (u i)) (hp : ∀ i k, Only 0 (p i k))
    (hu₀ : ∀ i, (u i).coeff ∅ = U i)
    (hp₀ : ∀ i k, (p i k).coeff ∅ = 0)
    (hp₁ : ∀ i k b, (p i k).coeff (both b) = a b * v b i k) :
    coeffV (quadratic u p) (both j) = 0 ∧
    coeffV (quadratic u p) univ = (a j * a (!j)) •
      (quadMix U (v j) (v (!j)) + quadMix U (v (!j)) (v j)) := by
  -- The three first-order tensors.
  have l₀ k : (lorenz u p k).coeff ∅ = 0 := by ein_band j [lorenz, hp₀]
  have g₀ k i h : (gamma u p k s(i, h)).coeff ∅ = 0 := by ein_band j [gamma_pair, hp₀]
  have r₀ k i h : (raiseBoth u (p k) s(i, h)).coeff ∅ = 0 := by ein_band j [raiseBoth_pair, hp₀]
  have l₁ k b : (lorenz u p k).coeff (both b) = a b * lorenz U (v b) k := by
    ein_band j [lorenz, hu, hu₀, hp₀, hp₁]
  have g₁ k i h b : (gamma u p k s(i, h)).coeff (both b) = a b * gamma U (v b) k s(i, h) := by
    ein_band j [gamma_pair, hu, hu₀, hp₀, hp₁]
  have r₁ k i h b : (raiseBoth u (p k) s(i, h)).coeff (both b) =
      a b * raiseBoth U (v b k) s(i, h) := by
    ein_band j [raiseBoth_pair, mul_assoc, hu, hu₀, hp₀, hp₁]
  let L := (cold (R := R) 0 0).stable.link
  have uL : L.vec 0 u u := hu
  have pL k : L.vec 0 (p k) (p k) := hp k
  have l k : Only 0 (lorenz u p k) := by
    change L.rel 0 _ (lorenz u p k)
    reckon only [uL, pL]
  have g k i : Only 0 (gamma u p k i) := by
    change L.rel 0 _ (gamma u p k i)
    reckon only [uL, pL]
  have r k i : Only 0 (raiseBoth u (p k) i) := by
    change L.rel 0 _ (raiseBoth u (p k) i)
    reckon only [uL, pL]
  constructor
  · ein_band j [quadratic, hp₀, l₀, g₀, r₀, l, g, r]
  · ein_band j [quadratic, hp₀, l₀, g₀, r₀, l, g, r, hp₁, l₁, g₁, r₁, quadMix]

section
variable {u : Ten R} {a b n p : Four R}

/-- One ordering in the mixed term of `raw` below, on metric waves `x, y` at frequencies
`a, b`, respectively. The two terms correspond to the wave operator (changed through the
inverse metric), and the quadratic (factor `2 = -2 * i²`). -/
def mix (u : Ten R) (a b : Four R) (x y : Ten R) :=
  bil (raiseBoth u y) a a • x + (2 : R) • quadMix u (pd a x) (pd b y)

theorem lorenz_nn (hn : bil u n n = 0) (ha : bil u a n = 0) :
    lorenz u (pd a (symMul n n)) = 0 := by
  ein_tensor [lorenz, pd, symMul, bil] with [hn, ha]

/-- Explicit form of `mix` in our application (null rank-one waves). -/
def impact (u : Ten R) (a b n p : Four R) : Ten R :=
  let d := bil u a p
  let e := bil u b n
  let c := bil u n p
  let j := bil u a b
  d^2 • symMul n n + (2*e*c) • symMul a p -
    (half*c^2) • symMul a b - (d*e - c*j) • symMul n p

theorem nn_entry (n : Four R) (i j : Fin 4) : symMul n n s(i, j) = n i * n j := by
  ein_tensor [symMul]

theorem mix_nn (hn : bil u n n = 0) (ha : bil u a n = 0) :
    mix u a b (symMul n n) (symMul p p) = impact u a b n p := by
  -- Simplify the diagonal case separately to keep the expansion small.
  have entry (r s : Four R) (i j) :
      symMul r s s(i, j) = half * (r i * s j + r j * s i) := by ein_tensor [symMul]
  unfold mix quadMix
  rw [lorenz_nn hn ha]
  ein_tensor [raiseBoth_pair, gamma_pair, pd, nn_entry, impact, bil,
    entry a p, entry a b, entry n p]

theorem rank_recover {t : Ten R} (rank : ∃ z, t = symMul n z)
    (v : Four R) (E : R) (he : (n ⬝ᵥ v) * E = 1) :
    t = (2*E) • symMul n (mv t v) - (E^2 * (mv t v ⬝ᵥ v)) • symMul n n := by
  obtain ⟨_, rfl⟩ := rank
  ein_tensor [mv, symMul, dotProduct] with [he]

theorem rank_solve {t : Ten R} (rank : ∃ z, t = symMul n z)
    (v : Four R) (E : R) (he : (n ⬝ᵥ v) * E = 1)
    {k d c : R} (eq : mv t v = k • (d • n + c • b)) :
    t = k • ((E * (d - c * E * (b ⬝ᵥ v))) • symMul n n +
             (2 * c * E) • symMul b n) := by
  rw [rank_recover rank v E he, eq]
  ein_tensor [symMul, dotProduct] with [he]

/-- Contribution of twice the top stress in the same amplitude conventions as
`impact`. See `spill_eq`. -/
def spill (u : Ten R) (a b n p : Four R) : Ten R :=
  let c := bil u n p
  let d := bil u a p
  let U := bil u a a
  let E := inverse (bil u b n)
  (U * E * (d*c - half*c^2*(bil u b b + bil u a b)*E)) • symMul n n +
  (U*c^2*E) • symMul b n

def splash (u : Ten R) (a b n p : Four R) : Ten R :=
  impact u a b n p + impact u b a p n + spill u a b n p + spill u b a p n

theorem column_eq (u : Ten R) (n p a b : Four R) :
    column u n p a b =
      (-(inverse (unpack u 0 0) * inverse (bil u a a) * inverse (bil u b b))) •
        splash u a b n p := by
  have sb x y : bil u x y = bil u y x := by ein_tensor [bil]
  have sm (x y : Four R) : symMul x y = symMul y x := by ein_tensor [symMul]
  simp only [column, splash, impact, spill, sb p n, sb b a, sm b a, sm p n]
  ein_tensor

end

/-! ## Solution of the frozen problem -/

/-- Reduced residual (before acceleration factor) in a flat auxiliary configuration. -/
def raw (D : Diff (Fin 4) R) (m : Sheet R) :=
  wave m.u (dd4 D m.g) - (2 : R) • quadratic m.u (d4 D m.g)

theorem drive_eq (m : Sheet R) (s : Bool → Ten R) (aux : m.a = 0)
    (lam : m.lam = 0) (f : m.f = 0) :
    drive D m s = m.r • (raw D m + (2 : R) • (s false + s true)) := by
  unfold drive
  change m.r • reduced m.g m.u (d4 D m.g) (dd4 D m.g) m.a (d4 D m.a) m.lam m.f + _ = _
  rw [aux, lam, f]
  have phys : physD m.g (d4 D m.g) (z 0) = d4 D m.g := by ein_tensor [physD, z]
  unfold reduced low
  rw [phys]
  ein_diff [raw, Raw.wave, physDDlow, z, dGSource, gSource, b, gSourceUpper,
    mv, conn, T, symMul, rev, tr, d4]

theorem flat_advector (m : Sheet R) (aux : m.a = 0) :
    advector D m = mv m.u (lorenz m.u (d4 D m.g)) := by
  rw [advector, sheet_C, aux, C,
    show physD m.g (d4 D m.g) (z 0) = d4 D m.g by ein_tensor [physD, z]]
  ein_tensor [trConn, gSource, gSourceUpper, mv, tr, T, b, conn]

namespace Ice

variable (r : Ice R)

/-- Pair metric correction. -/
def M (j : Bool) := coeffV r.m.g (both j)
def H (j) := bil r.u (r.a j) (r.a j)
/-- Pair metric amplitude (as shown in `metric`). -/
def amp (j) := 2 * r.l j * inverse (r.H j)
def nn (j) := symMul (r.n j) (r.n j)
/-- Top stress. -/
def top (j) := coeffV (r.s j) univ

lemma u_base (l) : (r.m.u l).coeff ∅ = r.u l := rfl
omit [CommRing R] [Algebra ℚ R] in
lemma g_pair (l j) : (r.m.g l).coeff (both j) = r.M j l := rfl

section
omit [Algebra ℚ R]
lemma freq_pair (k j) : r.twist.freqAt (both j) k = r.i * r.a j k := by
  simp [twist, cold, Diff.Twist.freqAt, both]

set_option backward.isDefEq.respectTransparency.types false in
lemma diff_base (k x) : (r.twist.diff k x).coeff ∅ = 0 := by
  simp [Diff.Twist.coeff_diff, Diff.silent]

lemma diff_pair (k x j) : (r.twist.diff k x).coeff (both j) =
    r.i * r.a j k * x.coeff (both j) := by
  rw [Diff.Twist.coeff_diff, freq_pair]
  exact zero_add _

lemma diff_top (j) (k x) : (r.twist.diff k x).coeff univ =
    r.i * (r.a j k + r.a (!j) k) * x.coeff univ := by
  have a : r.twist.freqAt univ k = _ := calc
    _ = r.twist.freqAt (both j) k + r.twist.freqAt (both (!j)) k := by
      unfold Diff.Twist.freqAt
      rw [show univ = both j ∪ both (!j) by cases j <;> decide,
          sum_union (by cases j <;> decide)]
    _ = _ := by rw [freq_pair, freq_pair, ← mul_add]
  rw [Diff.Twist.coeff_diff, a]
  exact zero_add _
end

namespace Frozen
variable {r} (h : r.Frozen)
include h

/-- Use `key` twice: at pair order, this solves the forced metric equation;
at top order, it determines the residual given that solution and the stress. -/
theorem key (j) :
    unpack r.m.u 0 0 • r.rhs = raw r.twist.diff r.m + (2 : Band R) • (r.s j + r.s (!j)) := by
  rw [rhs, drive_eq _ _ h.aux h.lam h.f, smul_smul, h.good.mul, one_smul]
  cases j <;> simp only [Bool.not_false, Bool.not_true, add_comm]

lemma u_only (l) : Only 0 (r.m.u l) :=
  (r.twist.stable.fields h.only h.good).u l

lemma p_only (k l) : Only 0 (d4 r.twist.diff r.m.g k l) := r.twist.stable (h.only _) k

lemma proper (k t) (ht : t ≠ univ) : (r.rhs k).coeff t = 0 := by
  simpa [vecMap, ht] using congrArg (fun x => (x k).coeff t) h.eqn

lemma rhs₀ (k) : (r.rhs k).coeff ∅ = 0 := h.proper _ _ (by decide)
lemma rhs₁ (k j) : (r.rhs k).coeff (both j) = 0 := h.proper _ _ (by cases j <;> decide)

lemma s₀ (j k) : (r.s j k).coeff ∅ = 0 := h.support _ _ _ (by cases j <;> decide)
lemma s_cross (j k) : (r.s j k).coeff (both (!j)) = 0 := h.support _ _ _ (by cases j <;> decide)

lemma Hcancel (j) : inverse (r.H j) * r.H j = 1 :=
  Ring.inverse_mul_cancel _ (h.frame.self j)

/-- A metric correction is a multiple of the corresponding null square:
at pair order the wave term balances twice the pair stress. -/
theorem metric (j) : r.M j = r.amp j • r.nn j := by
  have q := (quadratic_coeff j _ _ _ (fun _ => r.i) (fun k => pd (r.a k) (r.M k)) h.u_only h.p_only
    r.u_base (fun _ _ => r.diff_base ..) (by ein_tensor [d4, diff_pair, g_pair, pd])).1
  have z : coeffV (r.s (!j)) (both j) = 0 :=
    funext fun _ => h.support _ _ _ (by cases j <;> decide)
  have rel : r.H j • r.M j = (2 * r.l j) • r.nn j := by
    ein_band j [H, nn, raw, Raw.wave, dd4, diff_base, diff_pair, g_pair, u_base, bil,
      h.u_only, h.rhs₀, h.rhs₁]
      with [← congrArg (fun x => coeffV x (both j)) (h.key j), q, z, ← h.pair j, h.imag]
  have inv := congrArg ((inverse (r.H j)) • ·) rel
  ein_tensor [amp] with [← inv, h.Hcancel j]

lemma g₁ (k j) : (r.m.g k).coeff (both j) = r.amp j * r.nn j k := congrFun (h.metric j) k
lemma g₂ (k) : (r.m.g k).coeff univ = 0 := congrFun h.no_top k

/-- Resulting pair correction of inverse (extract pair term of inverse identity). -/
lemma u₁ (k j) : (r.m.u k).coeff (both j) = -r.amp j * raiseBoth r.u (r.nn j) k := by
  have g (l) : Only 0 (r.m.g l) := h.only _
  have b (s i k) := congrArg (fun x => x.coeff s) (h.good.inv i k)
  have ne : both j ≠ ∅ := by cases j <;> decide
  rcases k with ⟨_, _⟩
  have c s (i k : Fin 4) : ((if i = k then 1 else 0) : Band R).coeff s =
      (if i = k then (1 : Band R).coeff s else 0) := by split <;> rfl
  ein_band j [g, h.g₁, u_base, c,
    Nil.coeff_one, ne, ite_false, ite_true, ite_self, raiseBoth_pair]
    with [b ∅, b (both j)]

/-- Now read the top correction to the reduced equation. -/
lemma raw_top (j) :
    coeffV (raw r.twist.diff r.m) univ = (r.amp j * r.amp (!j)) •
      (impact r.u (r.a j) (r.a (!j)) (r.n j) (r.n (!j)) +
       impact r.u (r.a (!j)) (r.a j) (r.n (!j)) (r.n j)) := by
  have q := (quadratic_coeff j _ _ _ (fun k => r.i * r.amp k) (fun k => pd (r.a k) (r.nn k))
    h.u_only h.p_only r.u_base (fun _ _ => r.diff_base ..)
    (by ein_tensor [d4, diff_pair, h.g₁, pd])).2
  rw [← mix_nn (h.frame.null j) (h.frame.orth j), ← mix_nn (h.frame.null _) (h.frame.orth _)]
  ein_band j [nn, mix, raw, Raw.wave, dd4, diff_top r j, diff_pair, diff_base, h.g₁, h.g₂,
    u_base, h.u₁, h.u_only, bil] with [q, h.imag]

/-! We recover each top stress from the rank structure and its contraction with
`a₀+a₁`. For that contraction:

* The pair metric waves just found satisfy the harmonic symbol. Thus the
  constraint vanishes through pair order, simplifying the divergence test
  to Lorenz (`lor_top`).
* `trace_top`: the top stress has nonzero trace in general in the background
  metric, from compensating the metric correction contracting with the pair stress.
* `along`: using both facts (and cancelling `i`), we have determined the desired
  contraction. This gives the stress via `rank_solve` in `spill_eq`.
-/

lemma top_rank (j) : ∃ z, r.top j = symMul (r.n j) z := by
  obtain ⟨z, e⟩ := h.rank j
  refine ⟨coeffV z univ, ?_⟩
  rw [top, e]
  ein_band j [symMul, vecMap]

lemma stress_only (j k) : Only 0 (r.s j k) := h.only_s _ _

theorem lor_top (j) :
    coeffV (lorenz r.m.u (d4 r.twist.diff (r.s j))) univ = 0 := by
  let v := mv r.m.u (lorenz r.m.u (d4 r.twist.diff r.m.g))
  have v₀ i : (v i).coeff ∅ = 0 := by
    ein_band j [v, mv, lorenz, d4, diff_base]
  have v₁ i k : (v i).coeff (both k) = 0 := by
    ein_band j [v, mv, lorenz, d4, diff_base, diff_pair, h.g₁, u_base, h.u_only, nn, nn_entry, bil]
      with [h.frame.null k, h.frame.orth k]
  have t := h.test j
  rw [testDiv, flat_advector (D := r.twist.diff) _ h.aux, sub_eq_zero] at t
  rw [t]
  change coeffV (mv _ v) _ = _
  ein_band j [mv, v₀, v₁, h.s₀, h.stress_only]

lemma s₁ (j k) : (r.s j k).coeff (both j) = r.l j * r.nn j k := congrFun (h.pair j) k

theorem trace_top (j) :
    tr r.u (r.top j) = r.l j * r.amp (!j) * (bil r.u (r.n j) (r.n (!j)))^2 := by
  ein_band j [tr, h.u_only, u_base, h.u₁, h.s₀, h.s₁, h.s_cross, top, raiseBoth_pair, nn,
    nn_entry, bil] with [congrArg (fun x => x.coeff univ) (h.trace j)]

theorem along (j) :
    mv (r.top j) (mv r.u (r.a j + r.a (!j))) =
      (r.l j * r.amp (!j)) •
        ((bil r.u (r.a j) (r.n (!j)) * bil r.u (r.n j) (r.n (!j))) • r.n j +
         (half * (bil r.u (r.n j) (r.n (!j)))^2) • r.a (!j)) := by
  funext i
  have u : IsUnit r.i := isUnit_iff_exists_inv.mpr ⟨-r.i, by rw [mul_neg, h.imag, neg_neg]⟩
  apply u.mul_left_cancel
  ein_band j [lorenz, d4, diff_base, diff_pair, diff_top r j, h.u_only, u_base, h.u₁,
    h.s₁, h.s_cross, top, mv, tr, raiseBoth_pair, nn, nn_entry, bil]
    with [h.lor_top j, h.trace_top j]

theorem spill_eq (j) :
    (2 : R) • r.top j =
      (r.amp j * r.amp (!j)) • spill r.u (r.a j) (r.a (!j)) (r.n j) (r.n (!j)) := by
  let v := mv r.u (r.a j + r.a (!j))
  have e : r.n j ⬝ᵥ v = bil r.u (r.a (!j)) (r.n j) := by
    ein_tensor [dotProduct, v, mv, bil] with [h.frame.orth j]
  have e' : r.a (!j) ⬝ᵥ v = bil r.u (r.a (!j)) (r.a (!j)) + bil r.u (r.a j) (r.a (!j)) := by
    ein_tensor [dotProduct, v, mv, bil]
  rw [rank_solve (h.top_rank j) v (inverse (bil r.u (r.a (!j)) (r.n j))) ?_ (h.along j), e']
  · ein_tensor [spill, amp, H] with [h.Hcancel j]
  · rw [e]
    exact Ring.mul_inverse_cancel _ (by simpa only [Bool.not_not] using h.frame.across (!j))

theorem splash_eq (j) :
    unpack r.u 0 0 • coeffV r.rhs univ =
      (r.amp j * r.amp (!j)) • splash r.u (r.a j) (r.a (!j)) (r.n j) (r.n (!j)) := by
  ein_band j [splash, h.u_only, u_base, h.rhs₀, h.rhs₁, top, Bool.not_not]
    with [congrArg (fun x => coeffV x univ) (h.key j), h.raw_top j, h.spill_eq j, h.spill_eq (!j)]

theorem answer : r.Answer where
  formula := by
    funext i
    apply h.frame.time.mul_left_cancel
    rw [target, column_eq]
    ein_tensor [Bool.not_false, amp, H] with [congrFun (h.splash_eq false) i,
      Ring.mul_inverse_cancel _ h.frame.time]
  rigidity quiet := by
    have z j : r.amp j = 0 := by simp [amp, quiet]
    constructor
    · intro t ht
      funext k
      by_cases g : grade t = 0
      · rcases (grade_zero t).mp g with rfl | ⟨j, rfl⟩ | rfl
        · contradiction
        · simp [coeffV, h.g₁, z]
        · exact h.g₂ k
      · exact h.only _ t g
    · intro j
      have st : r.top j = 0 := by
        ein_tensor [z] with [h.spill_eq j]
      funext k
      ext t
      by_cases g : grade t = 0
      · rcases (grade_zero t).mp g with rfl | ⟨i, rfl⟩ | rfl
        · exact h.s₀ _ _
        · have : i = j ∨ i = !j := by cases i <;> cases j <;> decide
          rcases this with rfl | rfl
          · simp [h.s₁, quiet]
          · exact h.s_cross _ _
        · exact congrFun st k
      · exact h.only_s j k t g

end Frozen
end Ice

/-! ## Applying the exact problem: preparation -/

/-- When each derivative pays the full relative gain `q`, the derivative on
representatives may be taken zero away from the LF twist. -/
theorem cut_freeze {W : Worth R} {q : ℝ} (h : W.Deluxe q D) (hq : q ≤ 0) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra ℚ S)
      (P : RateLink 0 D (Diff.silent (Fin 4) S)), W.Cut q P := by
  obtain ⟨S, _, _, E, P, k⟩ := Worth.exists_cut (h.mono hq).slope h.coins.some hq
  refine ⟨S, _, _, P.redirect D _ ?_, k.redirect⟩
  intro _ _ _ l i
  rw [add_zero]
  exact k.kernel.mp (h.slope (k.cost l) i)

attribute [local reckon_unfold] polar

/-- Target includes no variation in the column geometry itself. -/
def goalColumn (o : Outlook D) := vecMap still (expected o)

/-- Unknowns (mean metric and both stresses) of the next bootstrap. -/
def probes {r : Rig D} (w : Rephased r) (i : Option Bool) : Ten (Band R) :=
  match i with
  | none => w.mean.g
  | some j => stress w j

/-- Pay for all nonempty coefficients, with per-slot cost `c`.
`q = 0` is the estimate to bootstrap; negative `q` asks for additional gain. -/
def Control (o : Outlook D) (w : Rephased o.rig) (c q : ℝ) : Prop :=
  ∀ i t, t ≠ ∅ →
    (o.sunny none).vec (q+∑ _j ∈ t, c) (coeffV (probes w i) t)

/-- Unfrozen version of `Ice.Answer`, also giving the size of the reference column.
Derived below (`Day.frost`) from `Control` at no gain and for suitable `q`. -/
structure Frost (o : Outlook D) (w : Rephased o.rig) (c q : ℝ) : Prop where
  scale : (o.cost none).vec 0 (expected o)
  formula : (o.sunny none).vec (4*c + q)
    (w.force - (4 * light o w false * light o w true) • goalColumn o)
  rigidity : (∀ j, (o.sunny none).pay (2*c + q) (light o w j)) → Control o w c q

/-- Sunny worth shifted equally per slot. -/
abbrev sky (o : Outlook D) (c : ℝ) := (o.sunny none).nil (fun _ : Slot => c)

variable [Epoch] {o : Outlook D} {w : Rephased o.rig}
  {b s : Bool → R} {e d c q : ℝ}
namespace Day

variable (h : Day o w e d b s)

include h

theorem N_here (j) : (sharp o e d none).vec 0 (o.N j) :=
  fun i => ⟨h.localize j (h.N_sharp j i).1, h.localize j (h.N_sharp j i).2⟩

theorem a_here (j) : (sharp o e d none).vec 0 (o.rig.a j) :=
  fun i => ⟨((h.coarse none).a j i).1, (h.localize j (h.da j i)).mono (by price only [h.num])⟩

/-- Transfer the un-normalized geometry, including the column formula, to any
system receiving the coarse-bounded data. The applications are to (1) nominal
projection and (2) nominal projection followed by the frozen cut (`frameL`). -/
theorem frame {Q : RateLink 0 D.onDual E}
    (z : Q.Unique) (dom : ∀ ⦃x⦄, (o.coarse none).pay 0 x → ∃ y, Q.rel 0 x y)
    {u : Ten S} {n a : Bool → Four S}
    (hu : Q.vec 0 o.rig.base.u u)
    (hn : ∀ j, Q.vec 0 (o.rig.P j) (n j))
    (ha : ∀ j, Q.vec 0 (o.rig.a j) (a j)) :
    Frame u n a ∧ Q.vec 0 (target o.rig.base.u o.rig.P o.rig.a) (target u n a) := by
  have c := h.coarse none
  have s j := unitRel z (y := bil u (a j) (a j)) (by unfold quad; reckon only [hu, ha])
    (o.rig.self j) (dom (c.self j))
  have v j := unitRel z (y := bil u (a j) (n (!j))) (by reckon only [hu, ha, hn])
    (o.rig.across j) (dom (c.across j))
  have t := unitRel z (hu _) o.rig.good.u00 (dom c.base.r)
  constructor
  · refine ⟨fun j => ?_, fun j => ?_, fun j => (s j).1, fun j => (v j).1, t.1⟩
    · exact z (by unfold quad; reckon only [hu, hn]) (cng (RateLink.rel.zero (a := 0)) (h.null j) rfl)
    · exact z (by reckon only [hu, ha, hn]) (cng (RateLink.rel.zero (a := 0)) (h.ortho j) rfl)
  · have v₀ := (v false).2
    have v₁ := (v true).2
    have d j := (s j).2
    unfold quad at d
    simp only [Bool.not_false, Bool.not_true] at v₀ v₁
    simp only [target, column, unpack]
    reckon only [hu, hn, ha, d, v₀, v₁, t.2]

theorem expected_eq :
    fstV (target o.rig.base.u o.rig.P o.rig.a) = expected o :=
  funext (h.frame (Q := RateLink.atFst D) (fun _ _ _ _ a b => Eq.trans (Eq.symm a) b)
    (fun _ _ => ⟨_, rfl⟩) (o.rig.good.fst_link D).u (fun j => RateLink.vec_fst D (o.rig.P j))
    (fun j => RateLink.vec_fst D (o.rig.a j))).2

theorem deluxe : (o.sunny none).Deluxe (d-e) D.onDual :=
  (h.budget none).dual _

theorem of_sharp {a x} (hx : (sharp o e d none).pay a x) : (o.sunny none).pay a x :=
  ⟨hx.1, hx.2.mono (by price only [h.num])⟩

theorem base_here : o.rig.base.Funded (o.sunny none) (Ep.z-e) := by
  have g := h.base_sharp none
  exact ⟨g.toGood, fun i => h.of_sharp (g.metric i), fun i => h.of_sharp (g.aux i),
    h.of_sharp g.lam, fun i => h.of_sharp (g.f i), fun i => h.of_sharp (g.u i), h.of_sharp g.r⟩

theorem probes_sky (bnd : Control o w c 0) (k) : (sky o c).vec 0 (probes w k) := by
  intro i t
  by_cases ht : t = ∅
  · subst t
    rw [sum_empty, zero_add]
    cases k with
    | none =>
      change (o.sunny none).pay 0 (Sheet.g (coeffV w.mean ∅) i)
      rw [h.wave.mean_lineup.base]; exact h.base_here.metric i
    | some j =>
      rw [probes, h.stress_divisible j i _ (by simp [both])]
      exact .zero
  · exact bnd k t ht i

theorem mean_sky (bnd : Control o w c 0) : w.mean.Funded (sky o c) (Ep.z-e) :=
  h.wave.mean_lineup.funded h.base_here (h.probes_sky bnd none)

end Day

variable {P : RateLink 0 D.onDual (Diff.silent (Fin 4) S)}

/-! ## The freezing step -/

/-- A choice of `Ice` data representing the lead orders, via the graded cut `P`.
The link fields into `r` extend to the equations themselves below, so we solve
the frozen problem and transfer the result back (`back`).

Note we represent intensities as price `2*c` objects here, so that they serve as
coefficients after extracting a pair mode. -/
structure Print (o : Outlook D) (w : Rephased o.rig) (e d : ℝ) (b s : Bool → R)
    (P : RateLink 0 D.onDual (Diff.silent (Fin 4) S)) (c q : ℝ) (r : Ice S) : Prop
    extends Day o w e d b s where
  k : (o.sunny none).Cut q P
  pos : 0 ≤ c
  lo : -0.84*e ≤ q
  bound : Control o w c 0
  nL (j) : P.vec 0 (o.N j) (r.n j)
  aL (j) : P.vec 0 (o.rig.a j) (r.a j)
  iL : P.rel 0 o.rig.i r.i
  tunes : P.Twists o.rig.low r.twist
  geom : (tunes.link (fun _ => c)).Fields w.mean r.m
  stressL (j) : (tunes.link (fun _ => c)).vec 0 (stress w j) (r.s j)
  lightL (j) : P.rel (2*c) (light o w j) (r.l j)

theorem Day.make (h : Day o w e d b s) (k : (o.sunny none).Cut q P)
    (hc : 0 ≤ c) (hq : -0.84*e ≤ q) (hb : Control o w c 0) :
    ∃ r, Print o w e d b s P c q r := by
  choose n hn using fun j => k.repr (fun i => h.of_sharp (h.N_here j i))
  choose a ha using fun j => k.repr (fun i => h.of_sharp (h.a_here j i))
  have z : (o.sunny none).pay 0 o.rig.i :=
    ⟨(h.coarse none).i.1, by rw [h.i_snd]; exact .zero⟩
  obtain ⟨i, hi⟩ := k.domain.mp z
  have tw : P.Twists o.rig.low (cold i a) := by
    intro j
    show P.vec 0 (if j.2 then o.rig.i • o.rig.a j.1 else 0) (if j.2 then i • a j.1 else 0)
    split <;> reckon only [ha, hi]
  have ky := k.twists tw (fun _ => c)
  obtain ⟨m, hm, _⟩ := ky.fields ((h.mean_sky hb).mono (by price only [h.num]))
  choose t ht using fun j => ky.repr (h.probes_sky hb (some j))
  choose l hl using fun j =>
    k.domain.mp ((h.light_pay j).mono (show 0 ≤ 2*c by price only [hc]))
  exact ⟨⟨m, n, a, i, t, l⟩, h, k, hc, hq, hb, hn, ha, hi, tw, hm, ht, hl⟩

namespace Print

variable {r : Ice S} (h : Print o w e d b s P c q r)

include h

local notation "L" => (h.tunes.link (fun _ => c))

theorem k' : (sky o c).Cut q L := h.k.twists h.tunes _

theorem readCoeff {x y} (l : (L).vec (ι := IdS) 0 x y) (t) :
    P.vec (∑ _j ∈ t, c) (coeffV x t) (coeffV y t) := by
  rw [← zero_add (∑ _j ∈ t, c)]
  exact fun i => l i t

theorem uL : P.vec 0 o.rig.base.u r.u := by
  have xu : coeffV w.mean.u ∅ = o.rig.base.u := funext (fieldsBase h.wave).u
  simpa only [sum_empty, xu, Ice.u] using h.readCoeff h.geom.u ∅

set_option backward.isDefEq.respectTransparency.types false in
/-- Using `Day.frame`, compute the frozen column from `expected`: even though `P`
sees fine variations, it is insensitive to those of the normalized geometry.
`Q` factors out variations explicitly. -/
theorem frameL :
    Frame r.u r.n r.a ∧ P.vec 0 (goalColumn o) (target r.u r.n r.a) := by
  let Q : RateLink 0 D.onDual (Diff.silent (Fin 4) S) := {
    rel n x := P.rel n (still x.fst)
    zero' := .zero
    rat' := fun _ => .rat _
    add' h k := cng (h.add k) (by ext <;> simp [still]) rfl
    mul' h k := cng (h.mul k) (by ext <;> simp [still]) rfl
    diff' i h := cng (h.diff i) (by ext <;> simp [still, Diff.onDual]) rfl
  }
  have step {x x' y} (a : P.rel 0 x y) (b : (sharp o e d none).pay 0 x) (t : x.fst = x'.fst) :
      Q.rel 0 x' y := by
    apply perturb h.k a
    rw [← t]
    constructor
    · change Worth.pay _ _ (x.fst - x.fst)
      rw [sub_self]
      exact .zero
    · change Worth.pay _ _ (0 - x.snd)
      rw [zero_sub]
      exact b.2.neg.mono (by price only [h.num, h.lo])
  unfold goalColumn
  rw [← h.expected_eq]
  exact h.frame (Q := Q) (fun _ _ _ _ => h.k.unique)
    (fun _ a => h.k.domain.mp ⟨a.1, .zero⟩)
    (fun i => step (h.uL i) ((h.base_sharp none).u i) rfl)
    (fun j i => step (h.nL j i) (h.N_here j i) (congrFun (h.fst_N j) i))
    (fun j i => step (h.aL j i) (h.a_here j i) rfl)

/-- All coarse errors map to zero here, even with the greater sensitivity
to variations (cf. `sunny_coeff`). -/
theorem fade {ι : Type} {x : ι → _}
    (hx : ((o.coarse none).nil (Outlook.fare none)).vec (e-1) x) : (L).vec 0 x 0 := by
  apply (kernelV h.k').mp
  intro i t
  apply (h.sunny_coeff (hx i) t (by simp [Outlook.fare])).mono
  exact le_add_of_le_of_nonneg (by price only [h.num, h.lo]) (sum_nonneg (fun _ _ => h.pos))

theorem law_test (j) : testDiv r.twist.diff r.m (r.s j) = 0 := by
  have x : (L).vec 0 (testDiv o.rig.low.diff w.mean (stress w j))
      (testDiv r.twist.diff r.m (r.s j)) := by
    reckon only [h.geom, h.stressL]
  exact h.k'.single.vec x (h.fade ((h.dayCoarse none).balance.1 j))

/-- The full reduced residual becomes the frozen mean drive. -/
theorem rhsL : (L).vec 0 (w.full.F w.diff) r.rhs := by
  have x : (L).vec 0 (drive o.rig.low.diff w.mean (stress w)) r.rhs := by
    unfold Ice.rhs
    reckon only [h.geom, h.stressL]
  have y := (h.dayCoarse none).balance.2
  generalize drive o.rig.low.diff w.mean (stress w) = a,
    w.full.F w.diff = b' at x y ⊢
  exact cng ((h.fade y).add x) (sub_add_cancel ..).symm (zero_add _).symm

theorem law_rhs : vecMap Nil.chop r.rhs = 0 := by
  have x : (L).vec 0 (vecMap Nil.chop (w.full.F w.diff)) (vecMap Nil.chop r.rhs) :=
    fun i => Nil.chop_rel (h.rhsL i)
  exact h.k'.single.vec x (h.fade ((h.sized none).F.mono (by price only [h.num])))

/-- Stress structure persists thanks to the bounded polar formula.
We didn't assume the fast amplitudes themselves could be frozen. -/
theorem law_rank (j) : ∃ z, r.s j = symMul (vecMap Nil.C (r.n j)) z := by
  obtain ⟨v, hv⟩ := h.k.repr (h.partner_pay none j o.r)
  refine ⟨polar (vecMap Nil.C (r.n j)) (vecMap Nil.C v) (r.s j), h.k'.single.vec (h.stressL j) ?_⟩
  nth_rw 1 [stress_rank h.wave j _ _ _ (h.partner_N j) (h.kN j)]
  reckon only [h.nL, hv, h.stressL]

theorem law_pair (j) : coeffV (r.s j) (both j) = r.l j • symMul (r.n j) (r.n j) := by
  have x := h.readCoeff (h.stressL j) (both j)
  rw [sum_const, card_both, nsmul_eq_mul, Nat.cast_ofNat] at x
  apply h.k.single.vec x
  rw [h.stress_pair]
  reckon only [h.nL, h.lightL]

theorem geom_top : coeffV r.m.g univ = 0 := by
  apply h.k.single.vec (h.readCoeff h.geom.metric univ)
  rw [h.wave.mean_lineup.top]
  exact .zero

/-- These data indeed solve the frozen problem. -/
theorem frozen : r.Frozen := by
  have m := h.mean_sky h.bound
  have k := h.k'
  exact {
    good := k.single.good h.geom h.wave.mean_good
    only := onlyCut h.k (sheet_vec (P := L) h.geom) w.mean_only
    no_top := h.geom_top
    aux := (k.small_vec h.geom.aux).mp (fun i => (m.aux i).mono (by price only [h.num, h.lo]))
    lam := (k.small h.geom.lam).mp (m.lam.mono (by price only [h.num, h.lo]))
    f := (k.small_vec h.geom.f).mp (fun i => (m.f i).mono (by price only [h.num, h.lo]))
    frame := h.frameL.1
    imag := h.k.single (h.iL.mul h.iL) (by rw [o.rig.i_sq]; reckon)
    only_s j := onlyCut h.k (h.stressL j) ((law w h.wave).pure_stress j)
    support j i t pt := h.k.single (h.stressL j i t) (by
      rw [h.stress_divisible j i _ pt]; exact .zero)
    pair := h.law_pair
    rank := h.law_rank
    trace j := k.unique (a := 0) (x := tr w.mean.u (stress w j))
      (by reckon only [h.geom, h.stressL])
      (cng (RateLink.rel.zero (a := 0)) ((law w h.wave).trace_free j) rfl)
    test := h.law_test
    eqn := h.law_rhs
  }

theorem forceL : P.vec (4*c) w.force (-coeffV r.rhs univ) := by
  have x := h.readCoeff h.rhsL univ
  rw [sum_const, card_slot_univ, nsmul_eq_mul, Nat.cast_ofNat] at x
  unfold Rephased.force
  reckon only [x]

theorem back (a : r.Answer) : Frost o w c q where
  scale i := (h.k.cost (h.frameL.2 i)).1
  formula := by
    have x : P.vec (4*c)
        (w.force - (4 * light o w false * light o w true) • goalColumn o)
        (-coeffV r.rhs univ - (4 * r.l false * r.l true) • target r.u r.n r.a) := by
      reckon only [h.forceL, h.lightL, h.frameL.2]
    exact (h.k.small_vec x).mpr (sub_eq_zero.mpr a.formula)
  rigidity cheap := by
    obtain ⟨quiet, dead⟩ := a.rigidity (fun j => (h.k.small (h.lightL j)).mp (cheap j))
    intro i t ht
    rw [add_comm]
    cases i with
    | none => exact (h.k.small_vec (h.readCoeff h.geom.metric t)).mpr (quiet _ ht)
    | some j => exact (h.k.small_vec (h.readCoeff (h.stressL j) t)).mpr (by rw [dead]; rfl)

end Print

namespace Day
variable (h : Day o w e d b s)
include h

/-- Apply the exact calculation. -/
theorem frost (hc : 0 ≤ c) (hq : -0.84*e ≤ q) (q0 : q ≤ 0)
    (hb : Control o w c 0) : Frost o w c q := by
  obtain ⟨S, _, _, P, k⟩ := cut_freeze (h.deluxe.mono (by price only [h.num, hq])) q0
  obtain ⟨r, hr⟩ := h.make k hc hq hb
  exact hr.back hr.frozen.answer

/-! ## Bootstrapping to finish -/

set_option backward.isDefEq.respectTransparency.types false in
/-- It suffices to get an accurate column formula in terms of local intensities:
we already know the model result for those intensities (`ray_result`). -/
theorem finish (f : Ten R[ε]) (C : (o.cost none).vec 0 (expected o))
    (hf : (o.sunny none).vec (-0.8*e)
      (f - (4 * light o w false * light o w true) • goalColumn o)) :
    Report e o b s f := by
  let x := light o w
  let g := f - (4 * x false * x true) • goalColumn o
  have X (j) : (o.cost none).pay 0 (x j).fst := (h.light_pay j).1
  have G : (o.sunny none).vec (-0.8*e) g := hf
  have nom : fstV f = fstV g + (4 * (x false).fst * (x true).fst) • expected o := by
    ein_dual [fstV, g, goalColumn, vecMap, still]
  constructor
  · rw [nom]
    reckon only [G, X, C, h.num]
  · let y j := (x j).fst - half * b j
    have err j : (o.cost none).pay (-0.7*Ep.l) (y j) := (h.ray_result j).2.1
    have eq : fstV f - (b false * b true) • expected o =
        fstV g + (4 * y false * (x true).fst + 2 * b false * y true) • expected o := by
      rw [nom]
      ein_tensor [y]
    rw [eq]
    reckon only [G, X, C, err, h.localize false (h.face false).lead, h.num]
  · let y j := (x j).snd - s j * (x j).fst
    have err j : (o.cost none).pay (o.r - 0.9*e) (y j) := (h.ray_result j).2.2
    have eq : sndV f - (s false + s true) • fstV f =
        sndV g - (s false + s true) • fstV g +
          (4 * (y false * (x true).fst + (x false).fst * y true)) • expected o := by
      ein_dual [y, fstV, sndV, g, goalColumn, vecMap, still]
    rw [eq]
    reckon only [G, X, C, err, fun j => h.localize j (h.face j).shift, h.num]

/-- First freeze coarsely to improve the slot weight `c` in `Control`. Since actual
intensities cost zero, in the frozen system they vanish as long as twice the slot
weight covers the gain. Thus so do all the probes' nonempty coefficients, and we
bootstrap down to weight `.01 * e` per slot.

Then use the most sensitive freeze. For this we don't expect any rigidity, but the
force formula at top degree has accuracy `.84 * e`, minus four slot weights. -/
theorem answer : Report e o b s w.force := by
  have small : Control o w (0.01*e) 0 := by
    apply Worth.bootstrap (P := fun c => Control o w c 0)
      (show 0 < 0.002*e by price only [h.num])
    · obtain ⟨a, ha⟩ := h.deluxe.vector (fun i : Option Bool × Chord × IdS =>
        coeffV (probes w i.1) i.2.1 i.2.2)
      refine ⟨_, le_max_right a _, fun i t ht k => (ha (i, t, k)).mono ?_⟩
      rw [sum_const, nsmul_eq_mul, zero_add]
      exact (le_max_left a (0.01*e)).trans (le_mul_of_one_le_left
        (by apply le_max_of_le_right; price only [h.num])
        (by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr ht)))
    · intro c hc bnd i t ht
      have f := h.frost (q := -0.01*e) (by price only [h.num, hc])
        (by price only [h.num]) (by price only [h.num]) bnd
      apply (f.rigidity (fun j => (h.light_pay j).mono (by price only [hc, h.num])) i t ht).mono
      have le : t.card ≤ 4 := card_slot_univ ▸ card_le_card (subset_univ t)
      simp only [sum_const, nsmul_eq_mul]
      interval_cases t.card <;> price only [h.num]
  have f := h.frost (by price only [h.num]) le_rfl (by price only [h.num]) small
  exact h.finish _ f.scale (f.formula.mono (by price))

end Day

end

-- end internal

variable {R : Type} [CommRing R] [Algebra ℚ R] [Epoch] [ladder : Ladder]
variable {D : Diff (Fin 4) R} {e d : ℝ} {o : Outlook D}
variable {w : Rephased o.rig} {b s : Bool → R}

include ladder

/-- Canonical force for the rephased system: the incoming readings
at the two beam faces and the geometry give the leading force
and predict its variation, as quantified by `Report`. -/
public theorem forecast (speeds : Speeds e d) (view : o.Ok e d) (good : w.Ok)
    (sized : ∀ loc, w.Sized e (o.coarse loc) (Outlook.fare loc))
    (face : ∀ j, o.Face e j (b j) (s j) (o.intensity j (w.amp (j, true)) (w.amp (j, false)))) :
    Report e o b s w.force := /-impl-/ by
  apply Day.answer (d := d)
  refine ⟨view, ?_, good, sized, face⟩
  price only [speeds.slow, speeds.gap, speeds.hi]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Weather
