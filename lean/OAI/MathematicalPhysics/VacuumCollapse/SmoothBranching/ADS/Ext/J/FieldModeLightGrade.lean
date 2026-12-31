module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldCharacter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeLight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Grades and widths in the plane wave calculations

Following F E2. The operations build fields from other fields using
geometric multipliers and derivatives. Here we prove an abstract
stability lemma. This can serve for qualitative regularity, energy
scales, spectral provenance and analytic dependence alike.

We also work out the regularity of the geometric quantities used
in spectral analysis, in particular of the plane phase on the
relevant radial and angular scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped ZoomCalc.KRing

section
namespace Mode.Lit
open ZoomCalc Cal

variable [Zoom]

/-- Angular multiplier of price zero. -/
structure Coef (w : ℝ) (a : K → K) : Prop where
  unif : UniformZ w a
  per : Plane.Wraps a
  price (s : K) : Price 0 (a s)

namespace Coef

variable {w : ℝ} {a b : K → K}

theorem const {c : K} (h : Price 0 c) : Coef w (fun _ => c) :=
  ⟨.const _, fun _ _ _ => rfl, fun _ => h⟩

theorem mul (ha : Coef w a) (hb : Coef w b) : Coef w (fun s => a s * b s) :=
  ⟨ha.unif.mul' hb.unif,
    fun s i hi => congrArg₂ _ (ha.per s i hi) (hb.per s i hi),
    fun s => add_zero (0 : ℝ) ▸ (ha.price s).mul (hb.price s)⟩

theorem pow (ha : Coef w a) (n : ℕ) : Coef w (fun s => a s ^ n) :=
  ⟨ha.unif.pow n, fun s i hi => congrArg (· ^ n) (ha.per s i hi),
    fun s => by simpa only [mul_zero] using (ha.price s).pow n⟩

theorem inv [ArcTheory] (ha : Coef w a) (h : ∀ s, ExactPrice 0 (a s)) :
    Coef w (fun s => (a s)⁻¹) :=
  ⟨ha.unif.inv h, fun s i hi => congrArg Inv.inv (ha.per s i hi),
    fun s => neg_zero (G := ℝ) ▸ (h s).inv.price⟩

theorem sqrt [ArcTheory] [ElemTheory] (ha : Coef w a) (h : ∀ s, ExactPrice 0 (a s)) :
    Coef w (fun s => (a s).sqrt) :=
  ⟨ha.unif.sqrt h, fun s i hi => congrArg K.sqrt (ha.per s i hi),
    fun s => by simpa only [zero_div] using (ha.price s).sqrt⟩

theorem angle (ha : Coef w a) : UniformZ w (fun X : K4 => (a (X 3) : KC)) :=
  (ha.unif.comp (.apply .id 3) fun _ _ ht => High.apply ht 3).ofK

theorem still (ha : Coef w a) : Still (fun X => (a (X 3) : KC)) := by
  intro X y u i hi
  apply congrArg (fun x : K => (x : KC))
  change a (X 3 + 2 * K.pi * i) = _
  rw [mul_comm, ha.per (X 3) i hi]

theorem of_reg (ha : Plane.Reg a w) (la : Plane.LimitedSix a) : Coef w a :=
  ⟨ha.uniform, ha.wraps, fun s => (la.value s).price⟩

theorem dif_reg [ArcTheory] [TransferTheory] [FilterTheory]
    (ha : Plane.Reg a w) (la : Plane.LimitedSix a) :
    Coef w (fun s => difZ a s 1) :=
  ⟨ha.uniform.difZ_dir 1, ha.wraps.dif, fun s => (la.dif s).price⟩

end Coef
end Mode.Lit
end

section
namespace Plane.Valid
open ZoomCalc Mode.Lit

variable [Zoom] [PlaneTheory] {p : Plane} {w : ℝ} (hp : p.Valid w)
include hp

theorem coefA : Coef w p.A := .of_reg hp.A_reg hp.bounds.A

theorem coefB : Coef w p.B := .of_reg hp.B_reg hp.bounds.B

theorem coefC : Coef w p.C := .of_reg hp.C_reg hp.bounds.C

theorem coefρ : Coef w p.ρ := .of_reg hp.ρ_reg hp.bounds.ρ

theorem coefξ : Coef w p.ξ := .of_reg hp.ξ_reg hp.bounds.ξ

theorem coefDA [ArcTheory] [TransferTheory] [FilterTheory] :
    Coef w (fun s => difZ p.A s 1) := .dif_reg hp.A_reg hp.bounds.A

theorem unitClock (s) : Plane.Appreciable (p.clockRate s) := by
  rw [clockRate, one_div]
  exact (hp.bounds.Φ.mul ((hp.bounds.ρ_unit s).pow 2)).inv

theorem posClock (s) : 0 < p.clockRate s :=
  one_div_pos.mpr (mul_pos hp.bounds.Φ_pos (pow_pos (hp.ρ_pos s) 2))

variable [ArcTheory]

theorem coefIA : Coef w (fun s => (p.A s)⁻¹) :=
  hp.coefA.inv fun s => (hp.bounds.A_unit s).exactPrice

theorem coefClock : Coef w p.clockRate := by
  unfold clockRate
  simp only [one_div]
  exact ((Coef.const hp.bounds.Φ.price).mul (hp.coefρ.pow 2)).inv
    fun s => (hp.bounds.Φ.mul ((hp.bounds.ρ_unit s).pow 2)).exactPrice

theorem coefIClock : Coef w (fun s => (p.clockRate s)⁻¹) :=
  hp.coefClock.inv fun s => (hp.unitClock s).exactPrice

end Plane.Valid
end

section
namespace Mode.Lit
open ZoomCalc Cal

variable [Zoom]

/-! ## Field grades

A filtration of parameter-dependent fields, by a price. A derivative costs
`R`. Angular multipliers have width `w`.
-/

abbrev Beam := K → K4 → KC

def Acts (ok : ℝ → Beam → Prop) (s : ℝ) (a : Beam) : Prop :=
  ∀ ⦃r f⦄, ok r f → ok (r+s) (fun z X => a z X * f z X)

structure Grade (w R : ℝ) (l : K → Label) where
  nn : 0 ≤ R
  ok : ℝ → Beam → Prop
  mono {r s f} : ok r f → s ≤ r → ok s f
  zero {r} : ok r (fun _ _ => 0)
  add {r f g} : ok r f → ok r g → ok r (fun z X => f z X + g z X)
  const {c} : Price 0 c → Acts ok 0 (fun _ _ => c)
  angle {a} : Coef w a → Acts ok 0 (fun _ X => a (X 3))

  x : Acts ok 0 (fun _ X => X 2)
  b : Acts ok (-R) (fun z _ => (l z).b)
  q : Acts ok (-R) (fun z _ => (l z).q)
  iq : Acts ok R (fun z _ => ((l z).q : KC)⁻¹)
  d {r f} : ok r f → ∀ i, ok (r-R) (fun z => Cal.D i (f z))

variable {w R : ℝ} {l : K → Label} {r s : ℝ} {a b f : Beam}

namespace Grade
variable (g : Grade w R l)

theorem cong {u : Beam} (hf : g.ok r f) (e : ∀ z X, f z X = u z X) :
    g.ok r u := (funext fun z => funext (e z)) ▸ hf

end Grade

namespace Acts
variable {g : Grade w R l}

theorem keep (h : Acts g.ok 0 a) (hf : g.ok r f) :
    g.ok r (fun z X => a z X * f z X) :=
  add_zero r ▸ h hf

theorem low (h : Acts g.ok r a) (le : s ≤ r) : Acts g.ok s a :=
  fun _ _ hf => g.mono (h hf) (by gcongr)

theorem cong (h : Acts g.ok r a) (e : ∀ z X, a z X = b z X) :
    Acts g.ok r b := (funext fun z => funext (e z)) ▸ h

theorem mul (ha : Acts g.ok r a) (hb : Acts g.ok s b) :
    Acts g.ok (r+s) (fun z X => a z X * b z X) := by
  intro p f hf
  rw [add_comm r s, ← add_assoc]
  exact g.cong (ha (hb hf)) (fun _ _ => (mul_assoc ..).symm)

theorem pre (ha : Acts g.ok 0 a) (hb : Acts g.ok r b) :
    Acts g.ok r (fun z X => a z X * b z X) :=
  zero_add r ▸ ha.mul hb

theorem neg (ha : Acts g.ok r a) : Acts g.ok r (fun z X => -a z X) :=
  ((g.const (Price.one.neg)).pre ha).cong (fun _ _ => neg_one_mul _)

theorem add (ha : Acts g.ok r a) (hb : Acts g.ok r b) :
    Acts g.ok r (fun z X => a z X + b z X) :=
  fun _ _ hf => g.cong (g.add (ha hf) (hb hf)) (fun _ _ => (add_mul ..).symm)

theorem sub (ha : Acts g.ok r a) (hb : Acts g.ok r b) :
    Acts g.ok r (fun z X => a z X - b z X) :=
  (ha.add hb.neg).cong (fun _ _ => (sub_eq_add_neg ..).symm)

end Acts

namespace Grade
variable (g : Grade w R l)

theorem i : Acts g.ok 0 (fun _ _ => KC.I) := g.const .I

theorem half : Acts g.ok 0 (fun _ _ => (2 : KC)⁻¹) := g.const (by zprice [])
theorem quarter : Acts g.ok 0 (fun _ _ => (4 : KC)⁻¹) := g.const (by zprice [])

theorem neg (hf : g.ok r f) : g.ok r (fun z X => -f z X) :=
  g.cong ((g.const .one).neg.keep hf) (fun _ _ => neg_one_mul _)

theorem sub {u : Beam} (hf : g.ok r f) (hu : g.ok r u) :
    g.ok r (fun z X => f z X - u z X) :=
  g.cong (g.add hf (g.neg hu)) (fun _ _ => (sub_eq_add_neg ..).symm)

theorem sum {ι : Type} (s : Finset ι) {u : K → K4 → ι → KC}
    (h : ∀ i, g.ok r (fun z X => u z X i)) :
    g.ok r (fun z X => ∑ i ∈ s, u z X i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using g.zero (r := r)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact g.add (h i) ih

def okM (r : ℝ) (u : K → MF) : Prop :=
  ∀ i j, g.ok r (fun z X => u z X i j)

theorem addM {u v : K → MF} (hu : g.okM r u) (hv : g.okM r v) :
    g.okM r (fun z => u z + v z) :=
  fun i j => g.add (hu i j) (hv i j)

def Spin (σ : K → K) : Prop :=
  Acts g.ok 0 (fun z _ => σ z)

variable {σ : K → K}

theorem negSpin (hs : g.Spin σ) : g.Spin (fun z => -σ z) :=
  (Acts.neg hs).cong (fun _ _ => (KC.ofK_neg _).symm)

theorem ordinary {t : K} (ht : Price 0 t) : g.Spin (fun _ => t) :=
  g.const ht.ofK

theorem pol (hs : g.Spin σ) {c} (hc : Coef w c) :
    ∀ i, Acts g.ok 0 (fun z X => Plane.pol (σ z) (c (X 3)) i) := by
  apply Plane.byFour
  · exact ((Acts.pre hs (g.angle hc)).pre g.i).cong
      (by simp only [Plane.pol, Plane.getFour]; intros; kring)
  · exact g.const .zero
  · exact g.const .one
  · exact g.const .zero

theorem circ (hs : g.Spin σ) {c} (hc : Coef w c) (i j) :
    Acts g.ok 0 (fun z X => Plane.circ (σ z) (c (X 3)) i j) :=
  (((g.pol hs hc i).pre (g.pol hs hc j)).pre g.half).cong
    (fun _ _ => (div_eq_mul_inv ..).symm)

theorem pair (hs : g.Spin σ) {c} (hc : Coef w c)
    {u : K → MF} (hu : g.okM r u) :
    g.ok r (fun z X => EE.pair (Plane.circ (-(σ z)) (c (X 3))) (u z X)) := by
  unfold EE.pair
  refine g.sum _ fun i => g.sum _ fun j => ?_
  exact (g.circ (g.negSpin hs) hc i j).keep (hu i j)

variable [PlaneTheory] [ArcTheory] {u : K → MF} {p : Plane} (hp : p.Valid w)
include hp

theorem component (hs : g.Spin σ) (hu : g.okM r u) :
    g.ok r (fun z => p.component (σ z) (u z)) :=
  g.pair hs hp.coefIA hu

theorem toneGet (hs : g.Spin σ) (hu : g.okM r u) :
    g.ok r (fun z => p.toneGet (σ z) (u z)) := by
  refine g.cong ((g.angle (hp.coefIA.mul hp.coefIClock)).keep
    (g.pair hs hp.coefA hu)) ?_
  intro z X
  unfold Plane.toneGet
  kring +merge

theorem toneDen (hs : g.Spin σ) (hf : g.ok r f) :
    g.okM r (fun z => p.toneDen (σ z) (f z)) := by
  intro i j
  refine g.cong ((g.angle (hp.coefA.mul hp.coefClock)).keep
    ((g.circ hs hp.coefIA i j).keep hf)) ?_
  intro z X
  simp only [Plane.toneDen, Matrix.smul_apply]
  kring +merge

theorem y :
    Acts g.ok (-R)
      (fun z X => (((l z).b - p.B (X 3) * X 2 * (l z).q) / p.A (X 3) : K)) :=
  ((g.angle hp.coefIA).pre (g.b.sub (((g.angle hp.coefB).pre g.x).pre g.q))).cong
    (by intros; kring +merge)

theorem circD (hs : g.Spin σ) (hf : g.ok r f) :
    g.ok (r - R) (fun z => p.circD (l z) (σ z) (f z)) := by
  unfold Plane.circD
  refine g.sub (g.d hf 2) ?_
  rw [sub_eq_add_neg]
  exact g.cong ((Acts.pre hs (g.y hp)) hf) (by intros; kring +merge)

omit [PlaneTheory] [ArcTheory] hp in
theorem overQ (hf : g.ok (r - R) f) :
    g.ok r (fun z X => KC.I * f z X / (l z).q) :=
  sub_add_cancel r R ▸
    g.cong (g.iq (g.i.keep hf)) (by intros; kring +merge)

section
variable [TransferTheory] [FilterTheory]

theorem dil (hf : g.ok r f) :
    g.ok (r - R) (fun z X => (difZ p.A (X 3) 1 / p.A (X 3)) • f z X) := by
  have := (g.angle (hp.coefDA.mul hp.coefIA)).keep hf
  exact g.mono (g.cong this (by intros; kring +merge)) (sub_le_self r g.nn)

theorem extend (hs : g.Spin σ) (hf : g.ok r f) :
    g.okM r (fun z => p.extend (l z) (σ z) (f z)) := by
  have he : ∀ i, Acts g.ok 0 (fun _ _ => ![0, 0, 0, (1 : KC)] i) :=
    Plane.byFour (g.const .zero) (g.const .zero) (g.const .zero) (g.const .one)
  have hv := g.overQ (g.circD hp hs hf)
  have hw := g.overQ (g.add (g.circD hp hs hv) (g.dil hp hf))
  have ha := g.pol hs hp.coefA
  intro i j
  have t1 := (g.circ hs hp.coefA i j).keep hf
  have t2 := (((ha i).pre (he j)).add ((he i).pre (ha j))).keep (g.half.keep hv)
  have te := (he i).pre (he j)
  have t3 := (te.add te).keep (g.quarter.keep hw)
  simp only [Plane.extend, EE.sym, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply]
  refine g.add (g.add (g.cong t1 ?_) (g.cong t2 ?_)) (g.cong t3 ?_)
    <;> intros <;> kring +merge

end

/-- Spin-dependent potential in the scalar oscillator. -/
def V (p : Plane) (j : Label) (t : K) (X : K4) : K :=
  (((j.b - p.B (X 3) * X 2 * j.q) / p.A (X 3)) ^ 2 -
     p.C (X 3) * X 2 ^ 2 * j.q ^ 2 - 2 * t * j.q * p.B (X 3) / p.A (X 3))

theorem potential (hs : g.Spin σ) :
    Acts g.ok (-R + -R) (fun z X => V p (l z) (σ z) X) := by
  have a := g.y hp
  have c := (((g.angle hp.coefC).pre g.x).pre g.x).pre (g.q.mul g.q)
  have two := g.const (show Price 0 (2 : KC) by zprice [])
  have t := ((two.pre hs).pre (g.angle (hp.coefB.mul hp.coefIA))).pre g.q
  refine (((a.mul a).sub c).sub (t.low ?_)).cong ?_
  · exact add_le_of_nonpos_right (neg_nonpos.mpr g.nn)
  · unfold V; intros; kring +merge

theorem osc [TransferTheory] [FilterTheory] (hs : g.Spin σ) (hf : g.ok r f) :
    g.ok (r - R - R) (fun z => p.osc (l z) (σ z) (f z)) := by
  have two := g.const (show Price 0 (2 : KC) by zprice [])
  have a := g.potential hp hs hf
  rw [← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg] at a
  have b := g.q (g.i.keep (g.add (two.keep (g.d hf 3)) (g.dil hp hf)))
  rw [← sub_eq_add_neg] at b

  have c := g.sub (g.sub a (g.d (g.d hf 2) 2)) b
  refine g.cong ((g.angle hp.coefIClock).keep c) ?_
  intro z X
  simp only [Plane.osc, V, KC.smul_def]

omit [ArcTheory] in
theorem A2 (hf : g.ok r f) :
    g.ok r (fun z X => p.A (X 3) ^ 2 • f z X) :=
  g.cong ((g.angle (hp.coefA.pow 2)).keep hf) (by intros; kring +merge)

omit [PlaneTheory] [ArcTheory] hp in
theorem gain :
    Acts g.ok (2*R) (fun z _ => (((l z).q : KC)⁻¹)^2) :=
  (two_mul R).symm ▸ (g.iq.mul g.iq).cong (by intros; kring)

theorem tracePivot (hf : g.ok r f) :
    g.ok (r + 2*R)
      (fun z X => (-(2 * p.A (X 3) * (l z).q ^ 2)⁻¹) • f z X) :=
  g.cong (((g.half.neg.pre (g.angle hp.coefIA)).pre g.gain) hf) (by intros; kring +merge)

theorem traceFix (hu : g.okM r u) :
    g.okM (r + 2*R) (fun z => p.traceFix (l z) (u z)) := by
  have a := g.tracePivot hp (hu 3 3)
  have b := g.A2 hp a
  unfold okM Plane.traceFix
  apply Plane.byFour <;> apply Plane.byFour <;>
    simp only [Matrix.of_apply, Plane.getFour] <;> first | exact g.zero | assumption

theorem lastFix (hu : g.okM r u) :
    g.okM (r + 2*R) (fun z => p.lastFix (l z) (u z)) := by
  have a := g.tracePivot hp (g.add (g.A2 hp (hu 0 0)) (hu 2 2))
  unfold okM Plane.lastFix
  apply Plane.byFour <;> apply Plane.byFour <;>
    simp only [Matrix.of_apply, Plane.getFour] <;> first | exact g.zero | exact a

theorem mixFix (hu : g.okM r u) :
    g.okM (r + 2*R) (fun z => p.mixFix (l z) (u z)) := by
  have a : g.ok (r + 2*R) (fun z X => (p.A (X 3) / (l z).q ^ 2) • u z X 0 3) :=
    g.cong (((g.angle hp.coefA).pre g.gain) (hu 0 3)) (by intros; kring +merge)
  have b : g.ok (r + 2*R) (fun z X => (p.A (X 3) * (l z).q ^ 2)⁻¹ • u z X 2 3) :=
    g.cong (((g.angle hp.coefIA).pre g.gain) (hu 2 3)) (by intros; kring +merge)
  unfold okM Plane.mixFix
  apply Plane.byFour <;> apply Plane.byFour <;>
    simp only [Matrix.of_apply, Plane.getFour] <;> first | exact g.zero | assumption

def stable (p : Plane) : Prop :=
  ∀ ⦃r u⦄, g.okM (r + 2*R) u → g.okM r (fun z => p.rest.L (u z))

theorem aux (L : g.stable p) (hu : g.okM r u) :
    g.okM (r + 2*R) (fun z => p.aux (l z) (u z)) := by
  have a := g.traceFix hp hu
  have b := g.addM a (g.mixFix hp (g.addM (L a) hu))
  exact g.addM b (g.lastFix hp (g.addM (L b) hu))

theorem forcing (L : g.stable p) (hs : g.Spin σ) (hu : g.okM r u) :
    g.ok r (fun z => p.forcing (l z) (σ z) (u z)) :=
  g.toneGet hp hs (g.addM (L (g.aux hp L hu)) hu)

end Grade

/-! ## Qualitative regularity -/

theorem xStill : Still (fun X => (X 2 : KC)) := by
  intro X y u i hi
  change ((X 2 + 0 : K) : KC) = _
  rw [add_zero]

theorem xReg : Reg (fun X : K4 => (X 2 : KC)) :=
  (Reg.id.apply 2).ofK

variable [ArcTheory] [TransferTheory] [FilterTheory]

/-- No price condition; closure of profiles. -/
def basicGrade (w : ℝ) (j : Label) : Grade w 0 (fun _ => j) where
  nn := le_rfl
  ok _ f := Profile j (f 0)
  mono h _ := h
  zero := Profile.zero
  add := Profile.fun_add
  const {c} _ := fun _ _ hf => Profile.const_smul hf c
  angle ha := fun _ _ hf => Profile.still_smul hf ha.still (.of_uniform ha.angle)
  x := fun _ _ hf => Profile.still_smul hf xStill xReg
  b := fun _ _ hf => Profile.const_smul hf (j.b : KC)
  q := fun _ _ hf => Profile.const_smul hf (j.q : KC)
  iq := fun _ _ hf => Profile.const_smul hf ((j.q : KC)⁻¹)
  d h i := Profile.D h i

variable {j : Label} {v : K4 → KC} {u : MF}

theorem basic (w : ℝ) (hv : Profile j v) :
    (basicGrade w j).ok 0 (fun _ => v) := hv

theorem basicM (w : ℝ) (hu : Profile j u) :
    (basicGrade w j).okM 0 (fun _ => u) := hu.entry

theorem basicSpin (w : ℝ) (j : Label) (σ : K) :
    (basicGrade w j).Spin (fun _ => σ) :=
  fun _ _ hf => Profile.const_smul hf (σ : KC)

end Mode.Lit
end

section
namespace Plane.Valid
open ZoomCalc Mode.Lit

variable [Zoom] [ArcTheory] [TransferTheory] [FilterTheory] [PlaneTheory]
  {p : Plane} {w : ℝ} (hp : p.Valid w) {l : Label} {v : K4 → KC} {u : MF}

include hp

theorem profile_component (σ : K) (hu : Profile l u) :
    Profile l (p.component σ u) :=
  have h := (basicGrade w l).component hp (basicSpin w l σ) (basicM w hu)
  h

theorem profile_toneGet (σ : K) (hu : Profile l u) :
    Profile l (p.toneGet σ u) :=
  have h := (basicGrade w l).toneGet hp (basicSpin w l σ) (basicM w hu)
  h

theorem profile_toneDen (σ : K) (hv : Profile l v) :
    Profile l (p.toneDen σ v) :=
  have h := (basicGrade w l).toneDen hp (basicSpin w l σ) (basic w hv)
  Profile.matrix h

theorem profile_extend (σ : K) (hv : Profile l v) :
    Profile l (p.extend l σ v) :=
  have h := (basicGrade w l).extend hp (basicSpin w l σ) (basic w hv)
  Profile.matrix h

theorem profile_osc (σ : K) (hv : Profile l v) :
    Profile l (p.osc l σ v) :=
  have h := (basicGrade w l).osc hp (basicSpin w l σ) (basic w hv)
  h

theorem profile_traceFix (hu : Profile l u) :
    Profile l (p.traceFix l u) :=
  have h := (basicGrade w l).traceFix hp (basicM w hu)
  Profile.matrix h

theorem profile_mixFix (hu : Profile l u) :
    Profile l (p.mixFix l u) :=
  have h := (basicGrade w l).mixFix hp (basicM w hu)
  Profile.matrix h

theorem profile_lastFix (hu : Profile l u) :
    Profile l (p.lastFix l u) :=
  have h := (basicGrade w l).lastFix hp (basicM w hu)
  Profile.matrix h

end Plane.Valid
end

section
namespace Mode.Lit
open ZoomCalc

/-! ## Arc tests

Some bookkeeping for expressions combining a wide range of scales.
An expression of price `v` will be considered on arcs whose movements
gain `P` prices over `v`.
-/

variable [Zoom] {P v w r : ℝ} {f g : K → K}

structure Step (r : ℝ) (f : K → K) : Prop where
  arc : Arc f
  small : ∀ t ∈ delta, High r (f t - f 0)

structure Flex (P v : ℝ) (f : K → K) : Prop extends Step (v+P) f where
  price : ∀ t ∈ delta, Price v (f t)

namespace Step

theorem mono (h : Step r f) (le : w ≤ r) : Step w f :=
  ⟨h.arc, fun t ht => (h.small t ht).mono le⟩

theorem const (c : K) : Step r (fun _ => c) :=
  ⟨.const _, fun _ _ => (sub_self c).symm ▸ High.zero⟩

theorem add (hf : Step r f) (hg : Step r g) :
    Step r (fun t => f t + g t) :=
  ⟨hf.arc.add hg.arc, fun t ht => by
    rw [add_sub_add_comm]
    exact (hf.small t ht).add (hg.small t ht)⟩

theorem sub (hf : Step r f) (hg : Step r g) :
    Step r (fun t => f t - g t) :=
  ⟨hf.arc.sub hg.arc, fun t ht => by
    rw [sub_sub_sub_comm]
    exact (hf.small t ht).sub (hg.small t ht)⟩

theorem scale (hf : Step r f) {c : K} (hc : Price v c) :
    Step (v+r) (fun t => c * f t) := by
  refine ⟨(Arc.const c).mul hf.arc, fun t ht => ?_⟩
  rw [← mul_sub]
  exact hc.mul_high (hf.small t ht)

theorem scale0 (hf : Step r f) {c : K} (hc : Price 0 c) :
    Step r (fun t => c * f t) := zero_add r ▸ hf.scale hc

theorem phase [ElemTheory] (hf : Step 0 f) :
    Arc (fun t => KC.phase (f t)) :=
  hf.arc.phase fun t ht => (hf.small t ht).price

theorem stays (hf : Step r f) : Set.MapsTo f delta (disc r (f 0)) :=
  fun _ ht => hf.small _ ht

theorem of_maps (hf : Arc f) {x} (h : Set.MapsTo f delta (disc r x)) :
    Step r f :=
  ⟨hf, fun _ ht => mem_disc.mp ((disc_eq (h zero_mem_delta)).symm ▸ h ht)⟩

theorem flex (hf : Step (v+P) f) (hP : 0 ≤ P) {t} (ht : t ∈ delta)
    (h : Price v (f t)) : Flex P v f := by
  refine ⟨hf, fun u hu => ?_⟩
  have d := hf.mono (le_add_of_nonneg_right hP)
  have z : Price v (f 0) := sub_sub_cancel (f t) (f 0) ▸ h.sub (d.small _ ht).price
  exact sub_add_cancel (f u) (f 0) ▸ (d.small _ hu).price.add z

theorem test {A S : Type} [Arcs A] [Reps A S]
    (hf : Step r f) {g : K → A} (hg : UniformZ w g) (hw : w ≤ r) :
    Arc (fun t => g (f t)) :=
  hg.hol (f 0) hf.arc (hf.mono hw).stays

theorem through [ArcTheory] (hf : Step r f)
    (hg : UniformZ w g) (gd : ∀ s, Price 0 (difZ g s 1)) (hw : w ≤ r) :
    Step r (fun t => g (f t)) := by
  refine ⟨hf.test hg hw, fun t ht => ?_⟩
  rw [← zero_add r]
  refine (hg.hol (f 0)).high_sub_of_difZ ?_
    ((hf.mono hw).stays ht) mem_disc_self (hf.small t ht)
  intro s hs x hx
  rw [((hg.hol (f 0)).at_disc hs).difZ_eq_smul]
  simpa only [add_zero] using hx.smul (gd s)

end Step

namespace Flex

theorem const {c : K} (hc : Price v c) : Flex P v (fun _ => c) :=
  ⟨.const c, fun _ _ => hc⟩

theorem coarse (hf : Flex P v f) (le : r ≤ P) : Flex r v f :=
  ⟨hf.toStep.mono (by gcongr), hf.price⟩

theorem add (hf : Flex P v f) (hg : Flex P v g) :
    Flex P v (fun t => f t + g t) :=
  ⟨hf.toStep.add hg.toStep, fun t ht => (hf.price t ht).add (hg.price t ht)⟩

theorem sub (hf : Flex P v f) (hg : Flex P v g) :
    Flex P v (fun t => f t - g t) :=
  ⟨hf.toStep.sub hg.toStep, fun t ht => (hf.price t ht).sub (hg.price t ht)⟩

theorem mul (hf : Flex P v f) (hg : Flex P w g) :
    Flex P (v+w) (fun t => f t * g t) := by
  refine ⟨⟨hf.arc.mul hg.arc, fun t ht => ?_⟩,
    fun t ht => (hf.price t ht).mul (hg.price t ht)⟩
  rw [show f t * g t - f 0 * g 0 =
     f t * (g t - g 0) + (f t - f 0) * g 0 by kring]
  exact ((hf.price t ht).mul_high (hg.small t ht) |>.mono (add_assoc ..).le).add
    (((hf.small t ht).mul_price (hg.price _ zero_mem_delta)).mono
      (add_right_comm v w P).le)

theorem pre (hf : Flex P 0 f) (hg : Flex P v g) :
    Flex P v (fun t => f t * g t) :=
  zero_add v ▸ hf.mul hg

theorem post (hf : Flex P v f) (hg : Flex P 0 g) :
    Flex P v (fun t => f t * g t) :=
  add_zero v ▸ hf.mul hg

theorem inverse [ArcTheory] (hf : Flex P 0 f)
    (h : ∀ t, ExactPrice 0 (f t)) :
    Flex P 0 (fun t => (f t)⁻¹) := by
  have hi t := (h t).inv.price
  simp only [neg_zero] at hi
  refine ⟨⟨hf.arc.inv hf.price (h 0).low, fun t ht => ?_⟩, fun t _ => hi t⟩
  rw [show (f t)⁻¹ - (f 0)⁻¹ = -((f t - f 0)*(f t)⁻¹*(f 0)⁻¹) by
    kring [(h 0).ne_zero, (h t).ne_zero]]
  simpa only [add_zero] using (((hf.small t ht).mul_price (hi t)).mul_price (hi 0)).neg

end Flex

/-! ## Width of the geometric operations -/

/-- A radial price window, with `v` denoting the extent of support:
valuation of x at least v. Thus derivatives are at width v+P. -/
structure Rail (w P R v : ℝ) (l : Label) (σ : K) : Prop extends FitsWindow w P R l where
  axial : ExactPrice (-P - 2*v) l.q
  key : Price (-R) l.ell
  spin : Price (-R) σ

namespace Rail
variable {R : ℝ} {p : Plane} {l : Label} {σ : K} (b : Rail w P R v l σ)
include b

theorem pitch : Price v l.pitch := by
  zprice [b.axial, b.offset]

theorem nn : 0 ≤ R := b.nonneg.trans b.radial

theorem within_iff (x : K) :
    Price (-P) (l.q * x ^ 2) ↔ Price v x := by
  zprice [b.axial]

theorem width_iff (x : K) :
    High P (l.q * x ^ 2) ↔ High (v+P) x := by
  zprice [b.axial]

theorem tune [PlaneTheory] (hp : p.Valid w) :
    Price (-R) (p.tune l σ) := by
  unfold Plane.tune
  rw [mul_div_assoc]
  zprice [b.key, b.offset, b.spin, b.radial, hp.bounds.c.price, hp.bounds.Ω.price]

end Rail

/-! ### Angular data -/

namespace Step
variable [ArcTheory] {s : K → K} {R : ℝ} (hs : Step R s)
include hs

theorem geom (hw : w ≤ R)
    (hf : Plane.Reg f w) (lf : Plane.LimitedSix f) :
    Flex R 0 (fun t => f (s t)) :=
  ⟨by
    rw [zero_add]
    exact hs.through hf.uniform (fun t => (lf.dif t).price) hw,
   fun t _ => (lf.value _).price⟩

theorem dgeom [TransferTheory] [FilterTheory] (hw : w ≤ R)
    (hf : Plane.Reg f w) (lf : Plane.LimitedSix f) :
    Flex R 0 (fun t => difZ f (s t) 1) := by
  refine ⟨?_, fun t _ => (lf.dif _).price⟩
  rw [zero_add]
  refine hs.through (hf.uniform.difZ_dir 1) ?_ hw
  intro x
  simpa only [iterZ_succ, iterZ_zero] using (lf.iter 2 (by decide) x).price

variable [PlaneTheory] {p : Plane}

theorem W (hp : p.Valid w) (hw : w ≤ R) :
    Step R (fun t => p.W (s t)) := by
  refine hs.through hp.calculus.W_uniform (fun x => ?_) hw
  rw [hp.calculus.W_dif x]
  zprice [(hp.bounds.A_unit x).exactPrice,
    (hp.bounds.f.value x).price, (hp.bounds.ξ.value x).price]

theorem S (hp : p.Valid w) (hw : w ≤ R) :
    Step R (fun t => p.S (s t)) := by
  refine hs.through hp.calculus.S_uniform (fun x => ?_) hw
  rw [hp.calculus.S_dif x]
  zprice [(hp.bounds.A_unit x).exactPrice, (hp.bounds.B.value x).price]

theorem θ (hp : p.Valid w) (hw : w ≤ R) :
    Step R (fun t => p.θ (s t)) := by
  refine hs.through hp.calculus.θ_uniform (fun x => ?_) hw
  rw [hp.calculus.θ_dif x]
  zprice [(hp.bounds.ρ_unit x).exactPrice, hp.bounds.Φ.exactPrice]

theorem iθ (hp : p.Valid w) (hw : w ≤ R) :
    Step R (fun t => p.iθ (s t)) := by
  refine hs.through hp.calculus.iθ_uniform (fun x => ?_) hw
  rw [hp.calculus.iθ_dif x]
  zprice [(hp.bounds.ρ_unit (p.iθ x)).price, hp.bounds.Φ.price]

end Step

/-! ### Radial coordinates -/

/-- Physical x from oscillator x. -/
def pad (p : Plane) (l : Label) (x s : K) :=
  p.ρ s * x + l.pitch * p.ξ s

def xi (p : Plane) (l : Label) (x s : K) :=
  (x - l.pitch * p.ξ s) / p.ρ s

variable {R : ℝ} {p : Plane} {l : Label} {σ : K}

theorem xi_pad (hp : p.Valid w) (l) (x s) :
    xi p l (pad p l x s) s = x := by
  unfold xi pad
  kring [(hp.ρ_pos s).ne']

theorem pad_xi (hp : p.Valid w) (l) (x s) :
    pad p l (xi p l x s) s = x := by
  unfold pad xi
  kring [(hp.ρ_pos s).ne']

namespace Rail

variable [ArcTheory] [PlaneTheory]
  (b : Rail w P R v l σ) (hp : p.Valid w) {x s : K → K}
include b hp

theorem ρ (hs : Step R s) : Flex P 0 (fun t => p.ρ (s t)) :=
  (hs.geom b.geometry hp.ρ_reg hp.bounds.ρ).coarse b.radial

theorem iρ (hs : Step R s) : Flex P 0 (fun t => (p.ρ (s t))⁻¹) :=
  (b.ρ hp hs).inverse fun _ => (hp.bounds.ρ_unit _).exactPrice

theorem center (hs : Step R s) : Flex P v (fun t => l.pitch * p.ξ (s t)) :=
  (Flex.const b.pitch).post
    ((hs.geom b.geometry hp.ξ_reg hp.bounds.ξ).coarse b.radial)

theorem flex_pad (hx : Flex P v x) (hs : Step R s) :
    Flex P v (fun t => pad p l (x t) (s t)) :=
  ((b.ρ hp hs).pre hx).add (b.center hp hs)

theorem flex_xi (hx : Flex P v x) (hs : Step R s) :
    Flex P v (fun t => xi p l (x t) (s t)) := by
  simp only [xi, div_eq_mul_inv _ (p.ρ _)]
  exact (hx.sub (b.center hp hs)).post (b.iρ hp hs)

theorem price_pad {x : K} (hx : Price v x) (s) : Price v (pad p l x s) :=
  (b.flex_pad hp (.const hx) (.const s)).price 0 zero_mem_delta

theorem price_xi {x : K} (hx : Price v x) (s) : Price v (xi p l x s) :=
  (b.flex_xi hp (.const hx) (.const s)).price 0 zero_mem_delta

variable [TransferTheory] [FilterTheory]

/-- The phase varies analytically with positive valuation increments
on supported windows. The radial quadratic part has price `-P`;
W, S and θ need not be bounded, but we control their increments. -/
theorem phase (hx : Flex P v x) (hs : Step R s) :
    Step 0 (fun t => p.phase l σ (section4 (x t) (s t))) := by
  have dx := (hs.dgeom b.geometry hp.ξ_reg hp.bounds.ξ).coarse b.radial
  have dr := (hs.dgeom b.geometry hp.ρ_reg hp.bounds.ρ).coarse b.radial
  have d := b.center hp hs
  have pitch : Flex P v (fun _ => l.pitch) := .const b.pitch
  have half : Flex P 0 (fun _ => (2 : K)⁻¹) := .const (by zprice [])
  have qd := (pitch.mul (dx.pre (hx.sub (half.pre d)))).add
    (((half.pre dr).pre (b.iρ hp hs)).pre ((hx.sub d).mul (hx.sub d)))
  have lead := qd.toStep.scale b.axial.price
  rw [show -P - 2*v + (v+v+P) = 0 by ring] at lead

  have wa : Price (-R) (-(l.q * l.pitch^2 / 2)) := by
    zprice [b.axial, b.pitch, b.radial]
  have tail := (((hs.W hp b.geometry).scale wa).add
    ((hs.S hp b.geometry).scale b.spin)).add ((hs.θ hp b.geometry).scale (b.tune hp))
  rw [neg_add_cancel] at tail
  convert lead.add tail using 1
  funext t
  simp only [Plane.phase, section4, Plane.site, Plane.getFour]
  kring +merge

end Rail

/-! ## Oscillator coordinates

We regard a field as a periodic function in oscillator position
and angle, having taken out the geometric factors of a basis wave.
-/

def amp (p : Plane) (s : K) : K := K.sqrt (p.A s * p.ρ s)

/-- In oscillator coordinates. Meridional part of the field times
amplitude and inverse phase. -/
def envelope (p : Plane) (l : Label) (σ : K) (f : K4 → KC) (x s : K) : KC :=
  let X := section4 (pad p l x s) s
  amp p s • (KC.phase (-p.phase l σ X) * f X)

/-- Back to a field. -/
def play (p : Plane) (l : Label) (σ : K) (u : K → K → KC) (X : K4) : KC :=
  (amp p (X 3))⁻¹ • (KC.phase (p.phase l σ X) * u (xi p l (X 2) (X 3)) (X 3))

theorem basis_play (p : Plane) (n : Note) :
    p.basis n = play p n.lab n.spin (fun x _ => Hermite.scaled n.q n.level x) := by
  funext X
  simp only [Plane.basis, play, amp, xi]
  rw [show n.pitch = n.lab.pitch from rfl]
  kring +merge

end Mode.Lit
end

section
namespace Plane.Valid
open ZoomCalc Mode.Lit

variable [Zoom] {p : Plane} {w : ℝ} (hp : p.Valid w)
include hp

theorem amp_sq (s) : amp p s ^ 2 = p.A s * p.ρ s :=
  K.sq_sqrt (mul_pos (hp.A_pos s) (hp.ρ_pos s)).le

theorem amp_pos (s) : 0 < amp p s :=
  K.sqrt_pos.mpr (mul_pos (hp.A_pos s) (hp.ρ_pos s))

theorem amp_per : Wraps (amp p) := by
  intro s i hi
  rw [amp, hp.A_reg.periodic s i hi, hp.ρ_reg.periodic s i hi]
  rfl

theorem amp_even : Function.Even (amp p) := by
  intro s
  rw [amp, hp.A_reg.even, hp.ρ_reg.even]
  rfl

theorem envelope_play (l σ u) :
    envelope p l σ (play p l σ u) = u := by
  funext x s
  unfold envelope play
  dsimp only
  let X := section4 (pad p l x s) s
  change amp p s • (KC.phase _ *
    ((amp p s)⁻¹ • (KC.phase (p.phase l σ X) * u (xi p l (pad p l x s) s) s))) = _
  rw [xi_pad hp, KC.phase_neg]
  kring +merge [(hp.amp_pos s).ne', KC.phase_ne_zero (p.phase l σ X)]

variable [PlaneTheory] {l : Label} {f : K4 → KC}

theorem amp_unit (s) : ExactPrice 0 (amp p s) := by
  rw [amp]
  simpa only [zero_div] using
    ((hp.bounds.A_unit s).mul (hp.bounds.ρ_unit s)).exactPrice.sqrt
      (mul_pos (hp.A_pos s) (hp.ρ_pos s)).le

theorem coefAmp [ArcTheory] [ElemTheory] : Coef w (amp p) :=
  (hp.coefA.mul hp.coefρ).sqrt fun s =>
    ((hp.bounds.A_unit s).mul (hp.bounds.ρ_unit s)).exactPrice

theorem coefIAmp [ArcTheory] [ElemTheory] :
    Coef w (fun s => (amp p s)⁻¹) :=
  hp.coefAmp.inv hp.amp_unit

theorem still_phased (hq : l.q ≠ 0) (hf : Flo l f) (σ) :
    Still (fun X => KC.phase (-p.phase l σ X) * f X) := by
  intro X y u i hi
  dsimp only
  rw [hf _ _ _ _ hi, smul_eq_mul, hp.geometry.phase_shift hq _ _ _ _ _ hi,
    ph, ← mul_assoc, ← KC.phase_add]
  congr 2
  kring

theorem envelope_eval (hq : l.q ≠ 0) (hf : Flo l f) (σ) (X : K4) :
    envelope p l σ f (xi p l (X 2) (X 3)) (X 3) =
      amp p (X 3) • (KC.phase (-p.phase l σ X) * f X) := by
  unfold envelope
  dsimp only
  rw [pad_xi hp]
  exact congrArg (amp p (X 3) • ·) ((hp.still_phased hq hf σ).section_eq X)

theorem play_envelope (hq : l.q ≠ 0) (hf : Flo l f) (σ) :
    play p l σ (envelope p l σ f) = f := by
  funext X
  rw [play, hp.envelope_eval hq hf, KC.phase_neg]
  kring +merge [(hp.amp_pos (X 3)).ne', KC.phase_ne_zero (p.phase l σ X)]

omit [PlaneTheory] in
theorem xi_per (l x) : Wraps (xi p l x) := by
  intro s i hi
  rw [xi, hp.ξ_reg.periodic s i hi, hp.ρ_reg.periodic s i hi]
  rfl

omit [PlaneTheory] in
theorem pad_per (l x) : Wraps (pad p l x) := by
  intro s i hi
  rw [pad, hp.ξ_reg.periodic s i hi, hp.ρ_reg.periodic s i hi]
  rfl

theorem envelope_per (hq : l.q ≠ 0) (hf : Flo l f) (σ x) :
    Wraps (envelope p l σ f x) := by
  intro s i hi
  simp only [envelope, hp.amp_per s i hi, hp.pad_per _ _ s i hi]
  have E y : section4 y (s + i * (2*K.pi)) = section4 y s + shift4 0 0 i := by
    funext j
    revert j; apply byFour <;> simp only [section4, shift4, Pi.add_apply, getFour, add_zero]
    kring
  rw [E]
  exact congrArg (amp p s • ·) (hp.still_phased hq hf σ _ 0 0 _ hi)

theorem play_flo (hq : l.q ≠ 0) (σ) {u : K → K → KC} (hu : ∀ x, Wraps (u x)) :
    Flo l (play p l σ u) := by
  intro X y t i hi
  have E : (X + shift4 y t i) 2 = X 2 := add_zero _
  have D : (X + shift4 y t i) 3 = X 3 + i * (2 * K.pi) :=
    congrArg (X 3 + ·) (mul_comm _ i)
  unfold play ph
  rw [E, D, hp.amp_per _ _ hi, hp.xi_per _ _ _ _ hi, hu _ _ _ hi,
    hp.geometry.phase_shift hq _ _ _ _ _ hi, KC.phase_add]
  kring +merge

end Plane.Valid
end

namespace Mode.Lit
open ZoomCalc
open scoped ComplexConjugate

/-! ### Angular multipliers -/

variable [Zoom] {w W : ℝ} {p : Plane}

structure Angular (w : ℝ) (a : K → KC) : Prop where
  unif : UniformZ w a
  per : Plane.Wraps a

namespace Angular
variable {a b : K → KC}

theorem mono (ha : Angular w a) (hw : w ≤ W) : Angular W a :=
  ⟨ha.unif.mono' hw, ha.per⟩

theorem const (c : KC) : Angular w (fun _ => c) :=
  ⟨.const _, fun _ _ _ => rfl⟩

theorem mul (ha : Angular w a) (hb : Angular w b) :
    Angular w (fun s => a s * b s) :=
  ⟨ha.unif.mul' hb.unif,
    fun s i hi => congrArg₂ _ (ha.per s i hi) (hb.per s i hi)⟩

theorem bar (ha : Angular w a) : Angular w (fun s => conj (a s)) :=
  ⟨ha.unif.conjKC, fun s i hi => congrArg _ (ha.per s i hi)⟩

theorem angle (ha : Angular w a) : UniformZ w (fun X : K4 => a (X 3)) :=
  ha.unif.comp (.apply .id 3) fun _ _ ht => High.apply ht 3

theorem still (ha : Angular w a) : Still (fun X => a (X 3)) := by
  intro X y u i hi
  change a (X 3 + 2 * K.pi * i) = _
  rw [mul_comm, ha.per (X 3) i hi]

theorem profile_mul (ha : Angular w a) {l} {f : K4 → KC} (hf : Profile l f) :
    Profile l (fun X => a (X 3) * f X) :=
  hf.still_smul ha.still (.of_uniform ha.angle)

end Angular

theorem Coef.angular {a} (ha : Coef w a) : Angular w (fun s => (a s : KC)) :=
  ⟨ha.unif.ofK, fun s i hi => congrArg _ (ha.per s i hi)⟩

/-- Rotation in a change of spin. -/
def rotation (p : Plane) (σ s : K) : KC :=
  KC.phase (σ * (p.S s + p.Ω * p.θ s))

theorem rotation_angular [PlaneTheory] [ArcTheory] [ElemTheory]
    (hp : p.Valid w) (hw : w ≤ W) {σ : K} (hs : Price (-W) σ) :
    Angular W (rotation p σ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ((LiftsOn.const _).mul (hp.calculus.S_uniform.lifts.add
      ((LiftsOn.const _).mul hp.calculus.θ_uniform.lifts))).phase
  · intro s f ha h
    have v := Step.of_maps ha h
    have a := (v.S hp hw).add ((v.θ hp hw).scale0 hp.bounds.Ω.price)
    have b := a.scale hs
    rw [neg_add_cancel] at b
    exact b.phase
  · intro s i hi
    simp only [rotation, hp.calculus.S_quasi s i hi, hp.calculus.θ_quasi s i hi]
    congr 1; kring

theorem phase_pitch (p : Plane) (l : Label) (σ τ k : K) (X : K4) :
    p.phase (l.1, k) σ X = p.phase l τ X +
      (k - l.ell)*p.θ (X 3) + (σ - τ)*(p.S (X 3) + p.Ω*p.θ (X 3)) := by
  simp only [Plane.phase, Plane.tune, Label.pitch, Label.b, Label.q, Label.ell]
  kring +merge

theorem envelope_angle (p : Plane) (l : Label) (σ τ k : K) (a : K → KC)
    (f : K4 → KC) (x s : K) :
    envelope p (l.1, k) τ (fun X => a (X 3) * f X) x s =
      KC.phase (-((k - l.ell) * p.θ s)) *
      (a s * rotation p (σ - τ) s) *
      envelope p l σ f x s := by
  unfold envelope rotation
  let X := section4 (pad p l x s) s
  change amp p s • (KC.phase (-p.phase (l.1, k) τ X) * (a s * f X)) = _
  have e : -p.phase (l.1, k) τ X = -((k - l.ell)*p.θ s) +
      (σ - τ)*(p.S s + p.Ω*p.θ s) + -p.phase l σ X := by
    rw [phase_pitch p l τ σ, show X 3 = s by rfl]
    kring +merge
  rw [e, KC.phase_add, KC.phase_add]
  dsimp only
  kring +merge

theorem envelope_shift (p : Plane) (l : Label) (σ k : K) (f : K4 → KC) (x s : K) :
    envelope p (l.1, k) σ f x s =
      KC.phase (-((k - l.ell) * p.θ s)) * envelope p l σ f x s := by
  simpa only [one_mul, rotation, sub_self, zero_mul, KC.phase_zero, mul_one]
    using envelope_angle p l σ σ k (fun _ => 1) f x s

/-! ## Two-variable widths

The analytic widths used for oscillator windows are the same in physical
or oscillator coordinates. They cover all position space (compact
support in the radial variable).
-/

variable {P R v : ℝ} {l : Label} {σ : K}

/-- Analytic widths `v+P, R` in x and s, radial extent `v`. -/
structure Quilt (P R v : ℝ) (u : K → K → KC) : Prop where
  support (x s) : u x s ≠ 0 → Price v x
  test {x s} : Step (v+P) x → Step R s → Arc (fun t => u (x t) (s t))

namespace Quilt
variable {u : K → K → KC}

theorem build (hP : 0 ≤ P)
    (h : ∀ x s, u x s ≠ 0 → Price v x)
    (a : ∀ x s, Flex P v x → Step R s → Arc (fun t => u (x t) (s t))) :
    Quilt P R v u := by
  refine ⟨h, fun {x s} hx hs => ?_⟩
  by_cases e : ∃ t ∈ delta, u (x t) (s t) ≠ 0
  · obtain ⟨t, ht, hn⟩ := e
    exact a x s (hx.flex hP ht (h _ _ hn)) hs
  exact (Arc.const (0 : KC)).congr fun t ht => (not_ne_iff.mp (fun n => e ⟨_, ht, n⟩)).symm

theorem hol_angle (h : Quilt P R v u) (x s) : Hol (u x) (disc R s) :=
  fun _ ha hm => h.test (.const x) (.of_maps ha hm)

theorem hol_radial (h : Quilt P R v u) (x s) :
    Hol (fun y => u y s) (disc (v+P) x) :=
  fun _ ha hm => h.test (.of_maps ha hm) (.const s)

theorem reg (h : Quilt P R v u) (lifts : Lifts (Function.uncurry u)) :
    Reg (Function.uncurry u) := by
  refine ⟨max (v+P) R, lifts, fun z g ha hm => ?_⟩
  apply h.test
  · exact Step.of_maps ha.fst (x := z.1)
      (fun t ht => (mem_disc.mp (hm ht)).fst.mono (le_max_left ..))
  · exact Step.of_maps ha.snd (x := z.2)
      (fun t ht => (mem_disc.mp (hm ht)).snd.mono (le_max_right ..))

end Quilt

def sliced (f : K4 → KC) (x s : K) := f (section4 x s)

namespace Rail
variable {f : K4 → KC} (b : Rail w P R v l σ)
include b

theorem slicedQuilt (hf : Window P R l f) : Quilt P R v (sliced f) := by
  refine ⟨fun x s h => (b.within_iff x).mp (hf.within (section4 x s) h), ?_⟩
  intro x s hx hs
  have h := hf.hol (x 0) (s 0) (hx.arc.pair hs.arc)
    fun t ht => ⟨(b.width_iff _).mpr (hx.small _ ht), hs.small _ ht⟩
  exact h

theorem withinQuilt (hf : Flo l f) (h : Quilt P R v (sliced f)) :
    Within P l.q f := by
  intro X hne
  apply (b.within_iff _).mpr
  apply h.support _ (X 3)
  intro e
  apply hne
  unfold sliced at e; rw [hf.from_section X, e, smul_zero]

theorem widthQuilt (h : Quilt P R v (sliced f)) (x s) :
    Hol (onSlice f) ({t | High P (l.q * (t - x) ^ 2)} ×ˢ disc R s) := by
  intro g ha hm
  have h1 := Step.of_maps ha.fst (x := x)
    fun _ ht => mem_disc.mpr ((b.width_iff _).mp (hm ht).1)
  have h2 := Step.of_maps ha.snd fun _ ht => (hm ht).2
  have r := h.test h1 h2
  exact r

variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]

theorem envelopeQuilt (hp : p.Valid w) (hf : Window P R l f) :
    Quilt P R v (envelope p l σ f) := by
  have h := b.slicedQuilt hf
  apply Quilt.build b.nonneg
  · intro x s hn
    have he : sliced f (pad p l x s) s ≠ 0 := by
      intro e
      unfold sliced at e
      apply hn
      simp only [envelope, e, mul_zero, smul_zero]
    rw [← xi_pad hp l x s]
    exact b.price_xi hp (h.support _ _ he) _
  · intro x s hx hs
    have a := b.flex_pad hp hx hs
    have ph := ((Step.const 0).sub (b.phase hp a hs)).phase
    simp only [zero_sub] at ph
    have v := (hs.test hp.coefAmp.unif b.geometry).smul'
      (ph.mul (h.test a.toStep hs))
    exact v

theorem playQuilt (hp : p.Valid w) {u} (h : Quilt P R v u) :
    Quilt P R v (sliced (play p l σ u)) := by
  apply Quilt.build b.nonneg
  · intro x s hn
    have he : u (xi p l x s) s ≠ 0 := by
      intro e
      apply hn
      simp only [sliced, play, section4, Plane.getFour, e, mul_zero, smul_zero]
    rw [← pad_xi hp l x s]
    exact b.price_pad hp (h.support _ _ he) _
  · intro x s hx hs
    have a := b.flex_xi hp hx hs
    have ph := (b.phase hp hx hs).phase
    have v := (hs.test hp.coefIAmp.unif b.geometry).smul'
      (ph.mul (h.test a.toStep hs))
    exact v

end Rail

end Mode.Lit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
