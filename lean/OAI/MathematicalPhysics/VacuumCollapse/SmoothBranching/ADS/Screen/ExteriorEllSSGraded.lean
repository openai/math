module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllAFTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.SafeJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Stationary operators are homogeneous differential polynomials

To organize estimates and closure properties, we check here the common
algebraic structure of each operator. We use abstract grading tests, with
a degree counting differentiations and another degree counting occurrences
of the unknown.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace SS.Grades

open ZoomCalc Ext
variable [Zoom]

/-- Grading test for differential polynomials in their fields and the
metric. The first degree counts differentiations, the second counts
copies of the input field. Metric and inverse have degrees (0,0).
Predicates may simply be vacuous above a cutoff. We allow a parameter
set `I`, for instance to compare two values. -/
structure OpGrade (I : Type) where
  ok (d m : ℕ) (f : I → KV 4 → K) : Prop
  zero {d m} : ok d m 0
  one : ok 0 0 (fun _ _ => 1)
  half : ok 0 0 (fun _ _ => EE.half)
  add {d m f g} : ok d m f → ok d m g → ok d m (fun t x => f t x + g t x)
  neg {d m f} : ok d m f → ok d m (fun t x => -f t x)
  mul {d m e n f g} : ok d m f → ok e n g → ok (d+e) (m+n) (fun t x => f t x * g t x)
  D {d m f} : ok d m f → ∀ i, ok (d+1) m (fun t => Cal.D i (f t))

namespace OpGrade

variable {I : Type} (P : OpGrade I)
variable {d m e n : ℕ}

abbrev cart {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    (d m : ℕ) (f : I → KV 4 → E) :=
  ∀ j, P.ok d m (fun t x => Cart.coord (f t x) j)

abbrev vec (d m : ℕ) (v : I → Vec) :=
  ∀ i, P.ok d m (fun t x => v t x i)

abbrev mat (d m : ℕ) (h : I → Ten) :=
  ∀ i j, P.ok d m (fun t x => h t x i j)

lemma vec_iff {v} : P.vec d m v ↔ P.cart d m v := by
  constructor
  · rintro h ⟨i, _⟩
    exact h i
  · intro h i
    exact h ⟨i,()⟩

lemma mat_iff {h} : P.mat d m h ↔ P.cart d m h := by
  constructor
  · rintro h ⟨i,j,_⟩
    exact h i j
  · intro h i j
    exact h ⟨i,j,()⟩

structure Holds (p : I → Pilot) : Prop where
  g : P.mat 0 0 (fun t => (p t).g)
  inv : P.mat 0 0 (fun t x => ((p t).g x)⁻¹)

lemma sub {f g} (hf : P.ok d m f) (hg : P.ok d m g) :
    P.ok d m (fun t x => f t x - g t x) := by
  simpa only [sub_eq_add_neg] using P.add hf (P.neg hg)

lemma two : P.ok 0 0 (fun _ _ => 2) := by
  simpa only [one_add_one_eq_two] using P.add P.one P.one

lemma mul_left {f g} (hf : P.ok 0 0 f) (hg : P.ok d m g) :
    P.ok d m (fun t x => f t x * g t x) := by
  simpa only [zero_add] using P.mul hf hg

lemma sum {ι : Type} [Fintype ι] {f : ι → I → KV 4 → K}
    (hf : ∀ i, P.ok d m (f i)) :
    P.ok d m (fun t x => ∑ i, f i t x) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact P.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact P.add (hf i) ih

lemma add_mat {f g} (hf : P.mat d m f) (hg : P.mat d m g) :
    P.mat d m (fun t x => f t x + g t x) :=
  fun i j => P.add (hf i j) (hg i j)

lemma sub_mat {f g} (hf : P.mat d m f) (hg : P.mat d m g) :
    P.mat d m (fun t x => f t x - g t x) :=
  fun i j => P.sub (hf i j) (hg i j)

lemma neg_mat {f} (hf : P.mat d m f) : P.mat d m (fun t x => -f t x) :=
  fun i j => P.neg (hf i j)

lemma smul {f g} (hf : P.ok d m f) (hg : P.mat e n g) :
    P.mat (d+e) (m+n) (fun t x => f t x • g t x) :=
  fun i j => P.mul hf (hg i j)

lemma mul_mat {f g} (hf : P.mat d m f) (hg : P.mat e n g) :
    P.mat (d+e) (m+n) (fun t x => f t x * g t x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact P.sum (fun k => P.mul (hf i k) (hg k j))

lemma pair {f g} (hf : P.mat d m f) (hg : P.mat e n g) :
    P.ok (d+e) (m+n) (fun t x => EE.pair (f t x) (g t x)) :=
  P.sum (fun i => P.sum (fun j => P.mul (hf i j) (hg i j)))

lemma pair_left {f g} (hf : P.mat 0 0 f) (hg : P.mat d m g) :
    P.ok d m (fun t x => EE.pair (f t x) (g t x)) := by
  simpa only [zero_add] using P.pair hf hg

lemma raise {u h} (hu : P.mat 0 0 u) (hh : P.mat d m h) :
    P.mat d m (fun t x => EE.raise (u t x) (h t x)) := by
  have a := P.mul_mat (P.mul_mat hu hh) hu
  simp only [zero_add, add_zero] at a
  exact a

lemma linInv {u h} (hu : P.mat 0 0 u) (hh : P.mat d m h) :
    P.mat d m (fun t x => EE.linInv (u t x) (h t x)) :=
  P.neg_mat (P.raise hu hh)

private abbrev conn (d m : ℕ) (f : I → KV 4 → Fin 4 → Fin 4 → Fin 4 → K) :=
  ∀ i j k, P.ok d m (fun t x => f t x i j k)

private abbrev mats (d m : ℕ) (f : I → KV 4 → Fin 4 → KMat 4 4) :=
  ∀ i, P.mat d m (fun t x => f t x i)

private lemma conn_add {f g} (hf : P.conn d m f) (hg : P.conn d m g) :
    P.conn d m (fun t x => f t x + g t x) :=
  fun i j k => P.add (hf i j k) (hg i j k)

private lemma dm {h} (hh : P.mat d m h) :
    P.mats (d+1) m (fun t => EE.Spot.dm (h t)) :=
  fun i j k => P.D (hh j k) i

private lemma ddm {h} (hh : P.mat d m h) (i) :
    P.mats (d+2) m (fun t x => EE.Spot.ddm (h t) x i) :=
  fun j k l => P.D (P.dm hh j k l) i

private lemma christ {u g} (hu : P.mat d m u) (hg : P.mats e n g) :
    P.conn (d+e) (m+n) (fun t x => EE.christ (u t x) (g t x)) :=
  fun i j k => P.mul_left P.half (P.sum (fun a => P.mul (hu i a)
    (P.sub (P.add (hg j k a) (hg k j a)) (hg a j k))))

private lemma linChrist {u g h r} (hu : P.mat 0 0 u) (hg : P.mats e n g)
    (hh : P.mat d m h) (hr : P.mats (d+e) (m+n) r) :
    P.conn (d+e) (m+n) (fun t x => EE.linChrist (u t x) (g t x) (h t x) (r t x)) := by
  have a := P.christ hu hr
  simp only [zero_add] at a
  exact P.conn_add a (P.christ (P.linInv hu hh) hg)

private lemma wedge {f g} (hf : P.conn d m f) (hg : P.conn e n g) (i j k l) :
    P.ok (d+e) (m+n) (fun t x => EE.wedge (f t x) (g t x) i j k l) :=
  P.sum (fun a => P.sub (P.mul (hf i k a) (hg a l j)) (P.mul (hf i l a) (hg a k j)))

private lemma linRaise {u h g r} (hu : P.mat 0 0 u) (hh : P.mat 0 1 h)
    (hg : P.mat 1 0 g) (hr : P.mat 1 1 r) :
    P.mat 1 1 (fun t x => EE.linRaise (u t x) (h t x) (g t x) (r t x)) :=
  P.add_mat (P.add_mat (P.raise hu hr)
    (P.mul_mat (P.mul_mat (P.linInv hu hh) hg) hu))
    (P.mul_mat (P.mul_mat hu hg) (P.linInv hu hh))

namespace Holds
variable {P} {p : I → Pilot} (hp : P.Holds p)
include hp

private lemma gamma : P.conn 1 0 (fun t => EE.Spot.christ (p t).g) :=
  P.christ hp.inv (P.dm hp.g)

private lemma dGamma (i) : P.conn 2 0 (fun t x => EE.Spot.dChrist (p t).g x i) :=
  P.linChrist hp.inv (P.dm hp.g) (P.dm hp.g i) (P.ddm hp.g i)

private lemma ricci : P.mat 2 0 (fun t => EE.Spot.ricci (p t).g) :=
  fun j l => P.sum (fun i =>
    P.add (P.sub (hp.dGamma i i l j) (hp.dGamma l i i j))
      (P.wedge hp.gamma hp.gamma i j i l))

private lemma scalar : P.ok 2 0 (fun t => EE.Spot.scalar (p t).g) :=
  P.pair hp.inv hp.ricci

private lemma linGamma {h} (hh : P.mat 0 1 h) :
    P.conn 1 1 (fun t => EE.Spot.linChrist (p t).g (h t)) :=
  P.linChrist hp.inv (P.dm hp.g) hh (P.dm hh)

private lemma linDGamma {h} (hh : P.mat 0 1 h) (i) :
    P.conn 2 1 (fun t x => EE.Spot.linDChrist (p t).g (h t) x i) :=
  P.conn_add (P.conn_add
    (P.linChrist hp.inv (P.ddm hp.g i) hh (P.ddm hh i))
    (P.christ (P.linInv hp.inv (P.dm hp.g i)) (P.dm hh)))
    (P.christ (P.neg_mat (P.linRaise hp.inv hh (P.dm hp.g i) (P.dm hh i))) (P.dm hp.g))

private lemma linRicci {h} (hh : P.mat 0 1 h) :
    P.mat 2 1 (fun t => EE.Spot.linRicci (p t).g (h t)) :=
  fun j l => P.sum (fun i =>
    P.add (P.add (P.sub (hp.linDGamma hh i i l j) (hp.linDGamma hh l i i j))
      (P.wedge (hp.linGamma hh) hp.gamma i j i l))
      (P.wedge hp.gamma (hp.linGamma hh) i j i l))

private lemma linScalar {h} (hh : P.mat 0 1 h) :
    P.ok 2 1 (fun t => EE.Spot.linScalar (p t).g (h t)) :=
  P.add (P.pair hp.inv (hp.linRicci hh)) (P.pair (P.linInv hp.inv hh) hp.ricci)

theorem A {h} (hh : P.mat 0 1 h) : P.mat 2 1 (fun t => A (p t) (h t)) :=
  P.sub_mat (P.add_mat (hp.linRicci hh)
    (P.smul (P.sub P.zero (P.mul P.half hp.scalar)) hh))
    (P.smul (P.mul P.half (hp.linScalar hh)) hp.g)

theorem L {v} (hv : P.vec 0 1 v) : P.mat 1 1 (fun t => L (p t) (v t)) :=
  fun i j => P.sum (fun a =>
    P.add (P.add (P.mul (hv a) (P.dm hp.g a i j))
      (P.mul (d := 1) (e := 0) (P.D (hv a) i) (hp.g a j)))
      (P.mul (d := 1) (e := 0) (P.D (hv a) j) (hp.g i a)))

theorem reverse {h} (hh : P.mat d m h) : P.mat d m (fun t => reverse (p t) (h t)) :=
  P.sub_mat hh (P.smul (P.mul_left P.half (P.pair_left hp.inv hh)) hp.g)

private lemma gamma_mul {f} (hf : P.ok d m f) (i j k) :
    P.ok (d+1) m (fun t x => EE.Spot.christ (p t).g x i j k * f t x) := by
  have h := P.mul (hp.gamma i j k) hf
  rwa [add_comm 1, zero_add] at h

theorem D {h} (hh : P.mat d m h) : P.vec (d+1) m (fun t => SS.D (p t) (h t)) :=
  fun i => P.sum (fun a => P.sum (fun b =>
    P.mul_left (hp.inv a b)
      (P.sub (P.dm hh a b i) (P.sum (fun c =>
        P.add (hp.gamma_mul (hh c i) c a b) (hp.gamma_mul (hh b c) c a i))))))

theorem B {h} (hh : P.mat d m h) : P.vec (d+1) m (fun t => B (p t) (h t)) :=
  hp.D (hp.reverse hh)

private lemma nablaCov {v} (hv : P.vec d m v) (i j) :
    P.ok (d+1) m (fun t x => EE.Spot.nablaCov (p t).g (v t) x i j) :=
  P.sub (P.D (hv j) i) (P.sum (fun a => hp.gamma_mul (hv a) a i j))

private lemma symD {v} (hv : P.vec d m v) :
    P.mat (d+1) m (fun t => DeT.symD (p t).g (v t)) :=
  fun i j => P.mul_left P.half (P.add (hp.nablaCov hv i j) (hp.nablaCov hv j i))

theorem Bstar {v} (hv : P.vec d m v) :
    P.mat (d+1) m (fun t => Bstar (p t) (v t)) :=
  P.neg_mat (hp.reverse (hp.symD hv))

theorem App {h} (hh : P.mat 0 1 h) : P.mat 2 1 (fun t => App (p t) (h t)) :=
  P.add_mat (hp.A hh) (hp.Bstar (hp.B hh))

theorem rough {v} (hv : P.vec d m v) :
    P.vec (d+2) m (fun t => rough (p t) (v t)) :=
  fun i => P.mul_left (P.neg P.two) (hp.D (hp.Bstar hv) i)

end Holds
end OpGrade

/-- A homogeneity test on differential operators. Degree `(k,1)`. -/
def Graded {E F : Type}
    [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
    (k : ℕ) (L : Pilot → (KV 4 → E) → KV 4 → F) : Prop :=
  ∀ {I : Type} (P : OpGrade I) {p h}, P.Holds p → P.cart 0 1 h →
    P.cart k 1 (fun i => L (p i) (h i))

theorem graded_A : Graded 2 A :=
  fun {_} P {_ _} hp hh => P.mat_iff.mp (hp.A (P.mat_iff.mpr hh))

theorem graded_D : Graded 1 D :=
  fun {_} P {_ _} hp hh => P.vec_iff.mp (hp.D (P.mat_iff.mpr hh))

theorem graded_L : Graded 1 L :=
  fun {_} P {_ _} hp hh => P.mat_iff.mp (hp.L (P.vec_iff.mpr hh))

theorem graded_App : Graded 2 App :=
  fun {_} P {_ _} hp hh => P.mat_iff.mp (hp.App (P.mat_iff.mpr hh))

theorem graded_rough : Graded 2 rough :=
  fun {_} P {_ _} hp hh => P.vec_iff.mp (hp.rough (P.vec_iff.mpr hh))

theorem graded_reverse : Graded 0 reverse :=
  fun {_} P {_ _} hp hh => P.mat_iff.mp (hp.reverse (P.mat_iff.mpr hh))

theorem graded_B : Graded 1 B :=
  fun {_} P {_ _} hp hh => P.vec_iff.mp (hp.B (P.mat_iff.mpr hh))

theorem graded_Bstar : Graded 1 Bstar :=
  fun {_} P {_ _} hp hh => P.mat_iff.mp (hp.Bstar (P.vec_iff.mpr hh))

end SS.Grades
end

/-!
## Regularity and estimates for homogeneous operators

Here we test the abstract algebra on several concrete gradings.
-/

section
open ZoomCalc SS SS.Grades Filter
open scoped FastAdd

variable [Zoom]
variable {E F : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
variable {w : ℝ} {f : KV 4 → E} {p : Pilot}
variable {k : ℕ} {L : Pilot → (KV 4 → E) → KV 4 → F}

section Congruence

private def congrGrade (x : KV 4) : OpGrade Bool where
  ok _ _ u := u false =ᶠ[nhdsZ x] u true
  zero := .rfl
  one := .rfl
  half := .rfl
  add := EventuallyEq.add
  neg := EventuallyEq.neg
  mul := EventuallyEq.mul
  D hf _ := by
    filter_upwards [eventually_eventually_nhdsZ hf] with y hy
    exact difZ_congr hy _

/-- Locality, requiring no regularity. -/
theorem SS.Grades.Graded.congr {p' : Pilot} {f' : KV 4 → E} (h : Graded k L)
    {x : KV 4} (hp : p.g =ᶠ[nhdsZ x] p'.g) (hf : f =ᶠ[nhdsZ x] f') :
    L p f x = L p' f' x := by
  let P := congrGrade x
  let ps := fun b : Bool => if b then p' else p
  let fs := fun b : Bool => if b then f' else f
  have hp' : P.Holds ps := by
    constructor
    · intro i j
      exact hp.mono fun _ hy => congrArg (fun g => g i j) hy
    · intro i j
      exact hp.mono fun _ hy => congrArg (fun g => g⁻¹ i j) hy
  have hf' : P.cart 0 1 fs :=
    fun i => hf.mono (fun _ hy => congrArg (fun z => Cart.coord z i) hy)
  exact Cart.coord.injective (funext fun i => by
    have ht := eq_of_eventuallyEq_nhdsZ (h P hp' hf' i)
    exact ht)

end Congruence

section Regularity

variable {R S : Type}
  [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]
  [AddCommGroup S] [Module ℝ S] [Reps F S] [RepsCart F S]

theorem RegAF.coord_iff : RegAF w f ↔ ∀ i, RegAF w (fun x => Cart.coord (f x) i) := by
  constructor
  · intro hf i
    exact ⟨LiftsOn.coord_iff.mp hf.lifts i, fun _ hx _ ha hd =>
      Cart.arc_iff.mp (hf.hol _ hx ha hd) i⟩
  · intro h
    exact ⟨LiftsOn.coord_iff.mpr (fun i => (h i).lifts), fun _ hx _ ha hd =>
      Cart.arc_iff.mpr fun i => (h i).hol _ hx ha hd⟩

omit [AddCommGroup E] [Module K E] [Prices E] [Cart E]
  [AddCommGroup R] [Module ℝ R] [RepsCart E R] in
theorem RegAF.fixed (e : E) : RegAF w (fun _ => e) :=
  ⟨.const _, fun _ _ => .const _⟩

namespace SS.Grades
structure RegularPair (p : Pilot) (w : ℝ) : Prop where
  width : 0 ≤ w
  metric : RegAF w p.g
  inv : RegAF w (fun x => (p.g x)⁻¹)

variable [AFTheory]

private def regGrade (hw : 0 ≤ w) : OpGrade Unit where
  ok _ _ f := RegAF w (f ())
  zero := .fixed _
  one := .fixed _
  half := .fixed _
  add := RegAF.add
  neg := RegAF.neg
  mul := RegAF.smul
  D hf _ := hf.dif hw _

theorem Graded.reg (h : Graded k L) (hp : RegularPair p w) (hf : RegAF w f) :
    RegAF w (L p f) := by
  let P := regGrade hp.width
  have hp' : P.Holds (fun _ => p) :=
    ⟨P.mat_iff.mpr (RegAF.coord_iff.mp hp.metric), P.mat_iff.mpr (RegAF.coord_iff.mp hp.inv)⟩
  have hf' : P.cart 0 1 (fun _ => f) := RegAF.coord_iff.mp hf
  exact RegAF.coord_iff.mpr (h P hp' hf')

variable [ArcTheory]

theorem reg_arc_dif (hw : 0 ≤ w) {f : K → KV 4 → E}
    (hf : ∀ t ∈ delta, RegAF w (f t))
    (ha : ∀ x ∈ extAF w, Arc fun t => f t x)
    {x} (hx : x ∈ extAF w) (v : KV 4) :
    Arc fun t => difZ (f t) x v := by
  apply arc_of_hasDifZ (fun t ht => ((hf t ht).holAt hx).hasDifZ v)
  have a : HolAt (fun s => x + s • v) (0 : K) :=
    (HolAt.const x).add (HolAt.id.smul (.const v))
  have tend := a.contAtZ.tendsto
  rw [zero_smul, add_zero] at tend
  filter_upwards [tend (extAF_mem hw hx)] with s hs
  exact ha _ hs

private def arcGrade (hw : 0 ≤ w) : OpGrade K where
  ok _ _ f := (∀ t ∈ delta, RegAF w (f t)) ∧ (∀ x ∈ extAF w, Arc fun t => f t x)
  zero := ⟨fun _ _ => .fixed _, fun _ _ => .const _⟩
  one := ⟨fun _ _ => .fixed _, fun _ _ => .const _⟩
  half := ⟨fun _ _ => .fixed _, fun _ _ => .const _⟩
  add a b := ⟨fun _ h => (a.1 _ h).add (b.1 _ h), fun _ h => (a.2 _ h).add (b.2 _ h)⟩
  neg a := ⟨fun _ h => (a.1 _ h).neg, fun _ h => (a.2 _ h).neg⟩
  mul a b := ⟨fun _ h => (a.1 _ h).smul (b.1 _ h), fun _ h => (a.2 _ h).smul (b.2 _ h)⟩
  D a _ := ⟨fun _ h => (a.1 _ h).dif hw _, fun _ h => reg_arc_dif hw a.1 a.2 h _⟩

theorem Graded.arc (h : Graded k L) (hp : RegularPair p w) {f : K → KV 4 → E}
    (hf : ∀ t ∈ delta, RegAF w (f t))
    (ha : ∀ x ∈ extAF w, Arc fun t => f t x) :
    ∀ x ∈ extAF w, Arc fun t => L p (f t) x := by
  let P := arcGrade hp.width
  have hp' : P.Holds (fun _ => p) :=
    ⟨P.mat_iff.mpr fun i =>
       ⟨fun _ _ => RegAF.coord_iff.mp hp.metric i, fun _ _ => .const _⟩,
     P.mat_iff.mpr fun i =>
       ⟨fun _ _ => RegAF.coord_iff.mp hp.inv i, fun _ _ => .const _⟩⟩
  have hf' : P.cart 0 1 f := fun i =>
    ⟨fun _ ht => RegAF.coord_iff.mp (hf _ ht) i, fun _ hx => Cart.arc_iff.mp (ha _ hx) i⟩
  exact fun _ hx => Cart.arc_iff.mpr fun i => (h P hp' hf' i).2 _ hx

section
omit [ArcTheory]

variable [FilterTheory] [TransferTheory]
variable {I T : Type} [Reps I T] {s : Set I}

omit [FilterTheory] [TransferTheory] in
private lemma disc_sub (hw : 0 ≤ w) {x : KV 4} (hx : x ∈ extAF w) :
    disc w x ⊆ discAF w x := by
  obtain ⟨s, hs, hx⟩ := exists_cost hw hx
  rw [discAF_eq hx]
  exact fun _ h => mem_disc.mpr ((mem_disc.mp h).mono (sub_le_self w hs))

private theorem reg_lifts_dif (hw : 0 ≤ w) {f : I → KV 4 → K}
    (hf : ∀ t ∈ s, RegAF w (f t))
    (ha : LiftsOn (Function.uncurry f) (s ×ˢ extAF w)) (v : KV 4) :
    LiftsOn (fun x => difZ (f x.1) x.2 v) (s ×ˢ extAF w) := by
  refine LiftsOn.difZ_family (f := fun x : I × KV 4 => f x.1) (r := w) ?_ ?_
    LiftsOn.id.snd (LiftsOn.const v)
  · refine ha.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) ?_
    exact fun _ hx => ⟨hx.1.1, discAF_subset hw hx.1.2 (disc_sub hw hx.1.2 hx.2)⟩
  · exact fun x hx => ((hf _ hx.1).hol _ hx.2).mono (disc_sub hw hx.2)

private def liftGrade (hw : 0 ≤ w) (s : Set I) : OpGrade I where
  ok _ _ f := (∀ t ∈ s, RegAF w (f t)) ∧ LiftsOn (Function.uncurry f) (s ×ˢ extAF w)
  zero := ⟨fun _ _ => .fixed _, .const _⟩
  one := ⟨fun _ _ => .fixed _, .const _⟩
  half := ⟨fun _ _ => .fixed _, .const _⟩
  add a b := ⟨fun _ h => (a.1 _ h).add (b.1 _ h), a.2.add b.2⟩
  neg a := ⟨fun _ h => (a.1 _ h).neg, a.2.neg⟩
  mul a b := ⟨fun _ h => (a.1 _ h).smul (b.1 _ h), a.2.smul b.2⟩
  D a _ := ⟨fun _ h => (a.1 _ h).dif hw _, reg_lifts_dif hw a.1 a.2 _⟩

theorem Graded.lifts (h : Graded k L) (hp : RegularPair p w) {f : I → KV 4 → E}
    (hf : ∀ t ∈ s, RegAF w (f t))
    (ha : LiftsOn (Function.uncurry f) (s ×ˢ extAF w)) :
    LiftsOn (fun t => L p (f t.1) t.2) (s ×ˢ extAF w) := by
  let P := liftGrade hp.width s
  have fixed {g : Ten} (hg : RegAF w g) : P.mat 0 0 (fun _ => g) :=
    P.mat_iff.mpr fun i =>
      let h := RegAF.coord_iff.mp hg i
      ⟨fun _ _ => h, h.lifts.comp LiftsOn.id.snd (fun _ hx => hx.2)⟩
  have hp' : P.Holds (fun _ => p) := ⟨fixed hp.metric, fixed hp.inv⟩
  have hf' : P.cart 0 1 f := fun i =>
    ⟨fun _ ht => RegAF.coord_iff.mp (hf _ ht) i, LiftsOn.coord_iff.mp ha i⟩
  exact LiftsOn.coord_iff.mpr fun i => (h P hp' hf' i).2

end

/-- Test grade for linearity. At degree zero all three fields are the
same; at degree one the last is a given linear combination. -/
private def linearGrade (hw : 0 ≤ w) (a b : K) : OpGrade (Fin 3) where
  ok _ m f :=
    (∀ i, RegAF w (f i)) ∧
    (m = 0 → ∀ i, f i = f 2) ∧
    (m = 1 → ∀ x ∈ extAF w, f 2 x = a * f 0 x + b * f 1 x)
  zero := ⟨fun _ => .fixed _, fun _ _ => rfl, fun _ _ _ => by simp⟩
  one := ⟨fun _ => .fixed _, fun _ _ => rfl, by simp⟩
  half := ⟨fun _ => .fixed _, fun _ _ => rfl, by simp⟩
  add h g := ⟨fun i => (h.1 i).add (g.1 i),
    fun e i => by dsimp only; rw [h.2.1 e i, g.2.1 e i],
    fun e x hx => by dsimp only; rw [h.2.2 e x hx, g.2.2 e x hx]; ring⟩
  neg h := ⟨fun i => (h.1 i).neg, fun e i => by dsimp only; rw [h.2.1 e i],
    fun e x hx => by dsimp only; rw [h.2.2 e x hx]; ring⟩
  mul {d m d' n f g} h g' := by
    refine ⟨fun i => (h.1 i).smul (g'.1 i), ?_, ?_⟩
    · intro e i
      dsimp only
      rw [h.2.1 (by omega) i, g'.2.1 (by omega) i]
    · intro e x hx
      dsimp only
      by_cases hm : m = 0
      · rw [h.2.1 hm 0, h.2.1 hm 1, g'.2.2 (by omega) x hx]
        ring
      · have hn : n = 0 := by omega
        rw [g'.2.1 hn 0, g'.2.1 hn 1, h.2.2 (by omega) x hx]
        ring
  D {d m f} h i := by
    refine ⟨fun j => (h.1 j).dif hw _, fun e j => by dsimp only; rw [h.2.1 e j], ?_⟩
    intro e x hx
    have hf : f 2 =ᶠ[nhdsZ x] (fun x => a • f 0 x + b • f 1 x) :=
      mem_of_superset (extAF_mem hw hx) (fun y hy => h.2.2 e y hy)
    have h0 := (h.1 0).holAt hx
    have h1 := (h.1 1).holAt hx
    refine (difZ_congr hf _).trans ?_
    rw [((HolAt.const a).smul h0).difZ_add ((HolAt.const b).smul h1),
      h0.difZ_const_smul, h1.difZ_const_smul]
    rfl

private theorem Graded.combine (h : Graded k L) (hp : RegularPair p w)
    {g} (hf : RegAF w f) (hg : RegAF w g) (a b : K) :
    Set.EqOn (L p (a • f + b • g)) (a • L p f + b • L p g) (extAF w) := by
  let P := linearGrade hp.width a b
  have fixed {u : Ten} (hu : RegAF w u) : P.mat 0 0 (fun _ => u) :=
    P.mat_iff.mpr fun i => ⟨fun _ => RegAF.coord_iff.mp hu i, fun _ _ => rfl, by simp⟩
  have hp' : P.Holds (fun _ => p) := ⟨fixed hp.metric, fixed hp.inv⟩
  let fs := ![f, g, a • f + b • g]
  have hf' : P.cart 0 1 fs := by
    intro i
    refine ⟨fun j => RegAF.coord_iff.mp ?_ i, by simp, ?_⟩
    · fin_cases j
      · exact hf
      · exact hg
      · exact (hf.const_smul a).add (hg.const_smul b)
    · intro _ x _
      change Cart.coord (a • f x + b • g x) i = _
      rw [map_add, map_smul, map_smul]
      rfl
  intro x hx
  apply Cart.coord.injective
  funext i
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, map_add, map_smul, map_smul]
  exact (h P hp' hf' i).2.2 rfl x hx

theorem Graded.linear [FilterTheory] [TransferTheory] (h : Graded k L)
    (hp : RegularPair p w) : AFLinear w (L p) where
  reg := h.reg hp
  congr e _ hx := h.congr .rfl (mem_of_superset (extAF_mem hp.width hx) (fun _ hy => e hy))
  add hf hg := by simpa using h.combine hp hf hg 1 1
  sub hf hg := by simpa [sub_eq_add_neg] using h.combine hp hf hg 1 (-1)
  zero := by simpa using h.combine hp .zero .zero 0 0
  smul hf a := by simpa using h.combine hp hf hf a 0
  neg hf := by simpa using h.combine hp hf hf (-1) 0
  lifts := h.lifts hp
  arc := h.arc hp

end SS.Grades
end Regularity

namespace SS.Grades
variable [ArcTheory]
variable {x : KV 4} {s q : ℝ}

/-! ## Jet differences -/

structure TwinJet (k : ℕ) (s q gain : ℝ) (f f' : KV 4 → E) (x : KV 4) : Prop where
  here : SafeJet k s q f x
  there : SafeJet k s q f' x
  diff : SafeJet k s (q+gain) (fun y => f y - f' y) x

namespace TwinJet
variable {f' g g' : KV 4 → E} {r gain : ℝ}

omit [ArcTheory] [Cart E] in
theorem order (h : TwinJet k s q gain f f' x) {j} (hj : j ≤ k) :
    TwinJet j s q gain f f' x :=
  ⟨h.here.order hj, h.there.order hj, h.diff.order hj⟩

omit [ArcTheory] in
theorem same (h : SafeJet k s q f x) : TwinJet k s q gain f f x :=
  ⟨h, h, by simp only [sub_self]; exact .zero⟩

theorem add (h : TwinJet k s q gain f f' x) (i : TwinJet k s q gain g g' x) :
    TwinJet k s q gain (f + g) (f' + g') x :=
  ⟨h.here.add i.here, h.there.add i.there, by
    simp only [Pi.add_apply, add_sub_add_comm]
    exact h.diff.add i.diff⟩

theorem neg (h : TwinJet k s q gain f f' x) :
    TwinJet k s q gain (-f) (-f') x :=
  ⟨h.here.neg, h.there.neg, by
    simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using h.diff.neg⟩

theorem mul {f f' g g' : KV 4 → K} (h : TwinJet k s q gain f f' x)
    (i : TwinJet k s r gain g g' x) :
    TwinJet k s (q+r) gain (fun y => f y * g y) (fun y => f' y * g' y) x := by
  refine ⟨h.here.mul i.here, h.there.mul i.there, ?_⟩
  have a := h.diff.mul i.here
  have b := h.there.mul i.diff
  rw [add_right_comm q] at a
  rw [← add_assoc] at b
  simpa only [sub_mul, mul_sub, sub_add_sub_cancel] using a.add b

theorem dif (h : TwinJet (k+1) s q gain f f' x) {v} (hv : Price 0 v) :
    TwinJet k s (q+s) gain (fun y => difZ f y v) (fun y => difZ f' y v) x := by
  refine ⟨h.here.dif0 hv, h.there.dif0 hv, ?_⟩
  rw [add_right_comm]
  apply (h.diff.dif0 hv).congr
  filter_upwards [h.here.hol.eventually, h.there.hol.eventually] with y hy hy'
  exact hy.difZ_sub hy' v

private theorem of_coord (h : ∀ i, SafeJet k s q (fun y => Cart.coord (f y) i) x) :
    SafeJet k s q f x := by
  have t := (SafeJet.pi h).linear Cart.coord.symm.toLinearMap (fun _ ht => by
    apply Cart.price_coord.mp
    simpa)
  simpa using t

theorem coord_iff : TwinJet k s q gain f f' x ↔
    ∀ i, TwinJet k s q gain (fun y => Cart.coord (f y) i) (fun y => Cart.coord (f' y) i) x := by
  constructor
  · intro h i
    exact ⟨h.here.coord i, h.there.coord i, by
      simpa only [map_sub, Pi.sub_apply] using h.diff.coord i⟩
  · intro h
    exact ⟨of_coord (fun i => (h i).here), of_coord (fun i => (h i).there),
      of_coord (fun i => by simp only [map_sub, Pi.sub_apply]; exact (h i).diff)⟩

end TwinJet

private def jetGrade (k : ℕ) (s q gain : ℝ) (x : KV 4) : OpGrade Bool where
  ok d m f := ∀ j, j+d ≤ k → TwinJet j s (m*q + d*s) gain (f false) (f true) x
  zero _ _ := .same .zero
  one _ _ := .same (.const (by simpa using Price.one (A := K)))
  half _ _ := .same (.const (by
    simp only [Nat.cast_zero, zero_mul, add_zero, Ext.EE.half, eq_ratCast]
    simpa only [map_ratCast] using Price.real ((2⁻¹ : ℚ) : ℝ)))
  add a b j h := (a j h).add (b j h)
  neg a j h := (a j h).neg
  mul a b j h := by
    rw [Nat.cast_add, Nat.cast_add, add_mul, add_mul, add_add_add_comm]
    exact (a j (by omega)).mul (b j (by omega))
  D a i j h := by
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (a (j+1) (by omega)).dif (v := Pi.single i 1) (fun l => by
      rw [Pi.single_apply]
      split
      · exact Price.one
      · exact Price.zero)

abbrev invG (p : Pilot) : Ten := fun x => (p.g x)⁻¹

theorem Graded.twin (h : Graded k L) {j} {gain : ℝ} {p' : Pilot} {f'}
    (hg : TwinJet (j+k) s 0 gain p.g p'.g x)
    (hi : TwinJet (j+k) s 0 gain (invG p) (invG p') x)
    (hf : TwinJet (j+k) s q gain f f' x) :
    TwinJet j s (q+k*s) gain (L p f) (L p' f') x := by
  let P := jetGrade (j+k) s q gain x
  let ps := fun b : Bool => if b then p' else p
  let fs := fun b : Bool => if b then f' else f
  have mat {u : Bool → Ten} (hu : TwinJet (j+k) s 0 gain (u false) (u true) x) :
      P.mat 0 0 u := P.mat_iff.mpr (fun i _ hj => by
        simp only [Nat.cast_zero, zero_mul, add_zero]
        exact TwinJet.coord_iff.mp (hu.order hj) i)
  have hp : P.Holds ps := ⟨mat hg, mat hi⟩
  have hf' : P.cart 0 1 fs := fun i _ hj => by
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, one_mul]
    exact TwinJet.coord_iff.mp (hf.order hj) i
  exact TwinJet.coord_iff.mpr (fun i => by
    have t := h P hp hf' i j le_rfl
    rw [Nat.cast_one, one_mul] at t
    exact t)

namespace TwinJet

variable {gain : ℝ}

omit [ArcTheory] in
private theorem int {n : ℤ} :
    TwinJet k s 0 gain (fun _ => (n : K)) (fun _ => (n : K)) x :=
  same (.const (Price.intCast _))

private theorem sum {ι : Type} {t : Finset ι} {f g : ι → KV 4 → K}
    (h : ∀ i, TwinJet k s q gain (f i) (g i) x) :
    TwinJet k s q gain (fun y => ∑ i ∈ t, f i y) (fun y => ∑ i ∈ t, g i y) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact same .zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private theorem mul_zero {f g f' g' : KV 4 → K} (h : TwinJet k s 0 gain f f' x)
    (i : TwinJet k s 0 gain g g' x) :
    TwinJet k s 0 gain (fun y => f y * g y) (fun y => f' y * g' y) x := by
  simpa only [zero_add] using h.mul i

private theorem prod {ι : Type} {t : Finset ι} {f g : ι → KV 4 → K}
    (h : ∀ i, TwinJet k s 0 gain (f i) (g i) x) :
    TwinJet k s 0 gain (fun y => ∏ i ∈ t, f i y) (fun y => ∏ i ∈ t, g i y) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact same (.const Price.one)
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul_zero ih

private theorem entry {f g : Ten} (h : TwinJet k s q gain f g x) (i j) :
    TwinJet k s q gain (fun y => f y i j) (fun y => g y i j) x := by
  have a := (coord_iff (E := KMat 4 4)).mp h (⟨i,j,()⟩ : Cart.Index (KMat 4 4))
  exact a

theorem det {f g : Ten} (h : TwinJet k s 0 gain f g x) :
    TwinJet k s 0 gain (fun y => (f y).det) (fun y => (g y).det) x := by
  simp only [Matrix.det_apply']
  exact sum (fun σ => int.mul_zero (prod fun i => h.entry (σ i) i))

theorem inv {f g : Ten} (h : TwinJet k s 0 gain f g x)
    (hf : Low 0 (f x).det) (hg : Low 0 (g x).det) :
    TwinJet k s 0 gain (fun y => (f y)⁻¹) (fun y => (g y)⁻¹) x := by
  have u := h.here.matrix_inv_zero hf
  have v := h.there.matrix_inv_zero hg
  refine ⟨u, v, ?_⟩
  have d := ((u.matrix_mul h.diff).matrix_mul v).neg
  rw [add_zero, zero_add] at d
  apply d.congr
  filter_upwards [(contAtZ_iff_limZ.mp h.det.here.hol.contAtZ).eventually_low hf,
    (contAtZ_iff_limZ.mp h.det.there.hol.contAtZ).eventually_low hg] with y hy hy'
  rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy.ne_zero), one_mul,
    mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy'.ne_zero), mul_one, neg_sub]

theorem vol [ElemTheory] {f g : Ten} (h : TwinJet k s 0 gain f g x)
    (hf : Low 0 (f x).det) (hg : Low 0 (g x).det)
    (en : ∀ᶠ y in nhdsZ x, (f y).det < 0 ∧ (g y).det < 0) :
    TwinJet k s 0 gain (Ext.EE.Spot.vol f) (Ext.EE.Spot.vol g) x := by
  have h := h.det.neg
  have u := h.here.sqrt hf.neg
  have v := h.there.sqrt hg.neg
  rw [zero_div] at u v
  change TwinJet k s 0 gain (fun y => K.sqrt |(f y).det|) (fun y => K.sqrt |(g y).det|) x
  refine ⟨u.congr ?_, v.congr ?_, ?_⟩
  · exact en.mono (fun y hy => by simp only [abs_of_neg hy.1, Pi.neg_apply])
  · exact en.mono (fun y hy => by simp only [abs_of_neg hy.2, Pi.neg_apply])
  · have hp := K.sqrt_pos.mpr (neg_pos.mpr (of_eventually_nhdsZ en).1)
    have hs : Low 0 (K.sqrt (-(f x).det) + K.sqrt (-(g x).det)) := by
      have a := hf.neg.sqrt (neg_nonneg.mpr (of_eventually_nhdsZ en).1.le)
      rw [zero_div] at a
      apply a.of_abs_le
      rw [abs_of_pos hp]
      exact (le_add_of_nonneg_right (K.sqrt_nonneg _)).trans (le_abs_self _)
    have d := h.diff.div (u.add v) hs
    rw [sub_zero] at d
    apply d.congr
    filter_upwards [en] with y hy
    have pf := neg_pos.mpr hy.1
    have pg := neg_pos.mpr hy.2
    rw [abs_of_neg hy.1, abs_of_neg hy.2]
    simp only [Pi.neg_apply]
    rw [div_eq_iff (add_pos (K.sqrt_pos.mpr pf) (K.sqrt_pos.mpr pg)).ne',
      mul_comm, ← sq_sub_sq, K.sq_sqrt pf.le, K.sq_sqrt pg.le]

end TwinJet

/-! ## Consequences for two regular metrics -/

structure Background (p : Pilot) (w : ℝ) : Prop extends RegularPair p w where
  det {x : KV 4} : x ∈ extAF w → (p.g x).det < 0 ∧ ExactPrice 0 (p.g x).det
  bound : BoundAF w 2 0 0 p.g

variable [AFTheory]

omit [ArcTheory] in
lemma Background.jet (hp : Background p w) (hx : x ∈ extAF w)
    (hs : ExactPrice (-s) (AxK.srad x)) : SafeJet 2 s 0 p.g x :=
  ⟨hp.metric.holAt hx, by simpa [AFJet] using hp.bound.jet hx hs⟩

structure Pairing (p p' : Pilot) (w gain fee : ℝ) : Prop where
  here : Background p w
  there : Background p' w
  diff : BoundAF w 2 gain fee (p.g - p'.g)

variable {gain fee : ℝ} {p' : Pilot}

omit [ArcTheory] in
theorem Background.self (hp : Background p w) : Pairing p p w gain fee :=
  ⟨hp, hp, by rw [sub_self]; exact .zero⟩

omit [ArcTheory] in
theorem Pairing.jet (h : Pairing p p' w gain fee) (hx : x ∈ extAF w)
    (hs : ExactPrice (-s) (AxK.srad x)) :
    TwinJet 2 s 0 (fee+gain*s) p.g p'.g x :=
  ⟨h.here.jet hx hs, h.there.jet hx hs,
   (by rw [zero_add]
       exact ⟨(h.here.metric.sub h.there.metric).holAt hx, h.diff.jet hx hs⟩)⟩

/-- Pointwise bounds, assuming only a metric-difference jet bound
at this point. -/
theorem Graded.jet (h : Graded k L) (hp : Background p w) (hp' : Background p' w)
    {j} (hjk : j+k ≤ 2) (hx : x ∈ extAF w)
    (hs : ExactPrice (-s) (AxK.srad x)) (hd : AFJet 2 s fee (p.g-p'.g) x)
    (hf : SafeJet (j+k) s q f x) :
    TwinJet j s (q+k*s) fee (L p f) (L p' f) x := by
  have hg : TwinJet 2 s 0 fee p.g p'.g x :=
    ⟨hp.jet hx hs, hp'.jet hx hs, (by
      rw [zero_add]
      exact ⟨(hp.metric.sub hp'.metric).holAt hx, hd⟩)⟩
  have hi := hg.inv (hp.det hx).2.low (hp'.det hx).2.low
  exact h.twin (hg.order hjk) (hi.order hjk) (.same hf)

theorem Graded.pairing (h : Graded k L) (hp : Pairing p p' w gain fee)
    {j} (hjk : j+k ≤ 2) (hx : x ∈ extAF w)
    (hs : ExactPrice (-s) (AxK.srad x))
    (hf : SafeJet (j+k) s q f x) :
    TwinJet j s (q+k*s) (fee+gain*s) (L p f) (L p' f) x :=
  h.jet hp.here hp.there hjk hx hs (hp.diff.jet hx hs) hf

section
variable {R : Type} [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]
  {j : ℕ} {d : ℝ}

theorem Graded.bound (h : Graded k L) (hp : Background p w)
    (hr : RegAF w f) (hf : BoundAF w (j+k) d q f)
    (hjk : j+k ≤ 2) : BoundAF w j (d+k) q (L p f) := by
  intro x hx s hs n hn v hv
  have a := h.pairing (hp.self (gain := 0) (fee := 0)) hjk hx hs
    (q := q+d*s) ⟨hr.holAt hx, hf.jet hx hs⟩
  rw [add_mul, add_mul, ← add_assoc, ← add_assoc]
  exact a.here.bound n hn v hv

theorem Graded.diff (h : Graded k L) (hp : Pairing p p' w gain fee)
    (hr : RegAF w f) (hf : BoundAF w (j+k) d q f)
    (hjk : j+k ≤ 2) :
    BoundAF w j (d+k+gain) (q+fee) (L p f - L p' f) := by
  intro x hx s hs n hn v hv
  have a := h.pairing hp hjk hx hs (q := q+d*s) ⟨hr.holAt hx, hf.jet hx hs⟩
  rw [show q+fee+(d+k+gain+n)*s = q+d*s+k*s+(fee+gain*s)+n*s by ring]
  exact a.diff.bound n hn v hv

end

omit [Cart E] [ArcTheory] [AFTheory] in
private theorem of_base {f f' : KV 4 → E}
    (h : ∀ x ∈ extAF w, ∀ s, ExactPrice (-s) (AxK.srad x) →
      TwinJet k s 0 (fee+gain*s) f f' x) :
    BoundAF w k 0 0 f ∧ BoundAF w k gain fee (f - f') := by
  constructor
  · intro x hx s hs n hn v hv
    rw [zero_add (n : ℝ)]
    exact (h x hx s hs).here.bound n hn v hv
  · intro x hx s hs n hn v hv
    have b := (h x hx s hs).diff.bound n hn v hv
    rw [zero_add] at b
    rw [add_mul, ← add_assoc]
    exact b

theorem Pairing.inv (hp : Pairing p p' w gain fee) :
    BoundAF w 2 0 0 (invG p) ∧ BoundAF w 2 gain fee (invG p - invG p') :=
  of_base fun _ hx _ hs =>
    (hp.jet hx hs).inv (hp.here.det hx).2.low (hp.there.det hx).2.low

open Ext.EE.Spot (vol) in
theorem Pairing.vol [ElemTheory] (hp : Pairing p p' w gain fee) :
    BoundAF w 2 0 0 (vol p.g) ∧ BoundAF w 2 gain fee (vol p.g - vol p'.g) :=
  of_base fun _ hx _ hs =>
    (hp.jet hx hs).vol (hp.here.det hx).2.low (hp.there.det hx).2.low
      (mem_of_superset (extAF_mem hp.here.width hx)
        (fun _ hy => ⟨(hp.here.det hy).1, (hp.there.det hy).1⟩))

end SS.Grades
end

/-!
## AF backgrounds

Bounded metric and volume with bounded inverses on all AF discs, from
closeness to Schwarzschild. Verification of the reference pilot.
-/

namespace SS.Grades
open ZoomCalc AxK Filter
open Ext.EE.Spot
open scoped Matrix FastAdd

variable [Zoom] {x : KV 4} {w s : ℝ}

/-! ## Minkowski -/

def flat : Pilot := ⟨fun _ => keta 4, 0, 0, 0⟩

lemma det_eta : (keta 4).det = -1 := by
  simp [keta, Matrix.det_diagonal]

lemma price_eta : Price 0 (keta 4) := by
  intro i j
  simp only [keta, Matrix.diagonal_apply]
  split
  · split
    · exact Price.one.neg
    · exact Price.one
  · exact Price.zero

lemma inv_flat : invG flat = flat.g :=
  funext fun _ => Matrix.inv_eq_left_inv (keta_mul_self _)

lemma vol_flat : vol flat.g = 1 := by
  funext x
  change K.sqrt |(keta 4).det| = 1
  simp [det_eta]

theorem flat_background (hw : 0 ≤ w) : Background flat w where
  width := hw
  metric := .fixed _
  inv := .fixed (keta 4)⁻¹
  det := by
    intro x _
    change (keta 4).det < 0 ∧ ExactPrice 0 (keta 4).det
    rw [det_eta]
    exact ⟨by norm_num, ExactPrice.one.neg⟩
  bound := by
    intro x hx s hs n hn v hv
    rw [zero_add (n : ℝ)]
    exact (SafeJet.const price_eta (x := x)).bound n hn v hv

/-! ## Schwarzschild -/

namespace Reference
private lemma radius (hx : x ∈ extAF 0) : 5 / 2 < srad x := by
  rcases hx with h | h
  · exact (by norm_num : (5 : K) / 2 < 3).trans_le h
  · have d := ExactPrice.one (A := K)
    have half := d.low.div (Price.ofNat 2) (by norm_num)
    rw [sub_zero] at half
    have a := h.abs_lt half
    rw [abs_of_pos (by norm_num : (0:K) < 1/2)] at a
    linarith [(abs_lt.mp a).1]

private lemma radius' (hx : x ∈ extAF 0) : 2 < srad x :=
  (by norm_num : (2:K) < 5/2).trans (radius hx)

private lemma denom (hx : x ∈ extAF 0) (hs : ExactPrice (-s) (srad x)) :
    ExactPrice (-s) (srad x - 2) := by
  have h := radius hx
  refine ⟨hs.price.of_abs_le ?_, ?_⟩
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  · have a := hs.low.div (Price.ofNat 5) (by norm_num)
    rw [sub_zero] at a
    apply a.of_abs_le
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith

private lemma price_square {v : KV 4} (h : Price 0 v) : Price 0 (KerrK.square v) := by
  intro i j
  change Price 0 (v i * v j)
  simpa using (h i).mul (h j)

private lemma hol_square {f : Vec} {U} (h : Hol f U) :
    Hol (fun y => KerrK.square (f y)) U :=
  fun _ ha hd i j => (h.apply i).mul (h.apply j) ha hd

private lemma formula (hx : 2 < srad x) :
    schwarzPilot.g x = keta 4 + (2 / srad x) • KerrK.square dt +
      (2 / (srad x - 2)) • KerrK.square (dr x) := by
  change keta 4 + (2*1*_) • _ + _ • KerrK.square (dr x) = _
  have hx₀ : 0 < srad x := by linarith
  have hx₁ := sub_pos.mpr hx
  have e : 2 / (srad x - 2) = (2 / srad x) / (1 - 2 / srad x) := by
    field_simp
  rw [mul_one, e, div_eq_mul_inv 2 (srad x)]

variable [KerrK.Theory]

theorem eq_bl (hx : 2 < srad x) : schwarzPilot.g x = KerrK.bl 0 x := by
  rw [formula hx, KerrK.bl_zero hx]

private lemma outer (hx : x ∈ extAF 0) : (0,x) ∈ KerrK.outer :=
  ⟨show |(0 : K)| < 1 by simp, show _ < srad x by rw [KerrK.rplus_zero]; exact radius' hx⟩

theorem det (hx : x ∈ extAF 0) : (schwarzPilot.g x).det = -1 := by
  have hr : 0 < srad x := by linarith [radius' hx]
  rw [eq_bl (radius' hx), KerrK.det_bl (outer hx)]
  simp [KerrK.sigma, hr.ne']

variable [AxK.Theory] [AFTheory] [ArcTheory]

theorem reg : RegAF 0 schwarzPilot.g where
  lifts := (KerrK.model_bl.lifts.comp ((LiftsOn.const 0).pair .id)
    (fun _ hx => outer hx)).congr (fun _ hx => (eq_bl (radius' hx)).symm)
  hol x hx := by
    obtain ⟨s,-,hs⟩ := exists_cost le_rfl hx
    have e : discAF 0 x = disc (-s) x := by rw [discAF_eq hs, zero_sub]
    have r : Hol srad (discAF 0 x) := e.symm ▸ hol_srad hs.low
    have d : Hol dr (discAF 0 x) := e.symm ▸ hol_dr hs.low
    have f := (Hol.const 2).div r (fun _ => cost_discAF hs le_rfl)
    have j := discAF_subset le_rfl hx
    have g := (Hol.const 2).div (r.sub (Hol.const 2))
      (fun _ hy => denom (j hy) (cost_discAF hs le_rfl hy))
    exact (((Hol.const (keta 4)).add (f.smul (Hol.const _))).add
      (g.smul (hol_square d))).congr (fun _ hy => (formula (radius' (j hy))).symm)

theorem bound : BoundAF 0 2 1 0 (schwarzPilot.g - flat.g) := by
  have h : BoundAF 0 0 1 0 (schwarzPilot.g - flat.g) := by
    apply BoundAF.of_val
    intro x hx s hs
    have a := ((Price.ofNat 2).div hs.low).smul (price_square price_dt)
    have b := ((Price.ofNat 2).div (denom hx hs).low).smul (price_square (price_dr x))
    rw [Pi.sub_apply, formula (radius' hx)]
    change Price _ (_ - keta 4)
    rw [add_assoc, add_sub_cancel_left]
    simpa using a.add b
  simpa using h.more (reg.sub (.fixed _)) le_rfl 2

variable [Cal.ZoomTheory]

private theorem good : schwarzPilot.Good where
  width := le_rfl
  mass := by change High 0 (1 - (1:K)); rw [sub_self]; exact High.zero
  spin := High.zero
  symm x hx := by rw [eq_bl (radius' hx)]; exact (KerrK.metric_bl (outer hx)).isSymm
  toric x hx := by
    have hr := radius' hx
    have t := KerrK.toric_bl (outer hx)
    constructor
    · intro s
      rw [eq_bl hr, eq_bl (by rwa [srad_shiftT])]
      exact t.time s
    · intro z
      rw [eq_bl hr, eq_bl (by rwa [srad_rot])]
      exact t.axial z
  even x hx := by
    have hr := radius' hx
    rw [EvenAt, eq_bl hr, eq_bl (by rwa [srad_parity])]
    exact KerrK.even_bl (outer hx)
  reg := reg
  far _ hx := reg.hol _ (Or.inl (le_trans (by norm_num) hx))
  close := ⟨1, one_pos, by rw [show schwarzPilot.g = schwarz 1 from rfl, sub_self]; exact .zero⟩
  tail := by
    refine ⟨fun _ => 0, .const _, fun _ _ => ⟨.const _, Price.zero⟩, ?_⟩
    simp [schwarzPilot]
  ricci x hx := by
    have e : KerrK.bl 0 =ᶠ[nhdsZ x] schwarzPilot.g :=
      mem_of_superset (extAF_mem le_rfl hx) (fun _ hy => (eq_bl (radius' hy)).symm)
    have hn := (KerrK.metric_bl (outer hx)).nice
    rw [ricci, eq_bl (radius' hx), ← dm_congr hn e, ← ddm_congr hn e]
    exact KerrK.ricci_bl (outer hx)

theorem okay (hw : 0 ≤ w) : Okay schwarzPilot w := ⟨good, hw⟩

end Reference

/-! ## Determinant and volume -/

section Lift
variable {X R : Type} [Reps X R] {U : Set X}

private lemma lift_prod {ι : Type} {t : Finset ι} {f : ι → X → K}
    (h : ∀ i, LiftsOn (f i) U) : LiftsOn (fun x => ∏ i ∈ t, f i x) U := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

variable {f : X → KMat 4 4}

theorem lift_det (h : LiftsOn f U) : LiftsOn (fun x => (f x).det) U := by
  simp only [Matrix.det_apply']
  exact .sum (fun σ _ => (LiftsOn.const _).mul (lift_prod (fun i => h.entry (σ i) i)))

theorem lift_inv (h : LiftsOn f U) (hne : ∀ x ∈ U, (f x).det ≠ 0) :
    LiftsOn (fun x => (f x)⁻¹) U := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  refine ((lift_det h).inv hne).smul (.matrix (fun i j => ?_))
  simp only [Matrix.adjugate_apply]
  refine lift_det (.matrix (fun k l => ?_))
  by_cases hk : k = j
  · simp only [hk, Matrix.updateRow_self]
    exact .const _
  · simp only [Matrix.updateRow_ne hk]
    exact h.entry k l

end Lift

variable {p : Pilot}

namespace Background

theorem exactPrice_vol (h : Background p w) (hx : x ∈ extAF w) :
    ExactPrice 0 (vol p.g x) := by
  obtain ⟨hn, hp⟩ := h.det hx
  change ExactPrice 0 (K.sqrt |(p.g x).det|)
  rw [abs_of_neg hn]
  simpa using hp.neg.sqrt (neg_nonneg.mpr hn.le)

variable [AFTheory] [ElemTheory]

theorem vol_reg (h : Background p w) : RegAF w (vol p.g) where
  lifts := (lift_det h.metric.lifts).abs.sqrt
  hol x hx := by
    have j := discAF_subset h.width hx
    have hg := (h.metric.hol x hx).detZ.neg
    have hs : Hol (fun y => K.sqrt (-(p.g y).det)) (discAF w x) := by
      intro γ ha hd
      have he t ht := (h.det (j (hd (show t ∈ delta from ht)))).2.neg
      have h0 := he 0 zero_mem_delta
      exact (hg ha hd).sqrt h0.low (fun t ht => (he t ht).price.sub h0.price)
    exact hs.congr (fun y hy => by
      change _ = K.sqrt |(p.g y).det|
      rw [abs_of_neg (h.det (j hy)).1])

theorem vol_inv [ArcTheory] (h : Background p w) :
    RegAF w (fun x => (vol p.g x)⁻¹) ∧ BoundAF w 2 0 0 (fun x => (vol p.g x)⁻¹) := by
  have hr := h.vol_reg
  constructor
  · exact ⟨hr.lifts.inv (fun _ hy => (h.exactPrice_vol hy).low.ne_zero), fun _ hx =>
      (hr.hol _ hx).inv (fun _ hy => h.exactPrice_vol (discAF_subset h.width hx hy))⟩
  · intro x hx s hs n hn v hv
    have b := (h.self (gain := 0) (fee := 0)).vol.1.jet hx hs
    rw [zero_mul, zero_add] at b
    have f : SafeJet 2 s 0 (vol p.g) x := ⟨hr.holAt hx, b⟩
    simpa using (f.inv (h.exactPrice_vol hx).low).bound n hn v hv

end Background

/-! ## Perturbation -/

variable [KerrK.Theory] [AxK.Theory] [AFTheory] [ArcTheory]

private theorem det_close (hw : 0 ≤ w) (hr : RegAF w p.g)
    (hb : BoundAF w 2 0 0 p.g) (bs : BoundAF w 2 0 0 schwarzPilot.g)
    {q : ℝ} (hq : 0 < q) (dc : BoundAF w 2 0 q (p.g - schwarzPilot.g))
    (hx : x ∈ extAF w) :
    (p.g x).det < 0 ∧ ExactPrice 0 (p.g x).det := by
  obtain ⟨s, -, hs⟩ := exists_cost hw hx
  have rs := Reference.reg.mono hw
  have a := hb.jet hx hs
  have b := bs.jet hx hs
  have c := dc.jet hx hs
  rw [zero_mul, add_zero] at a b c
  have g : TwinJet 2 s 0 q p.g schwarzPilot.g x :=
    ⟨⟨hr.holAt hx, a⟩, ⟨rs.holAt hx, b⟩, by
      rw [zero_add]
      exact ⟨(hr.sub rs).holAt hx, c⟩⟩
  have e := g.det.diff.val
  rw [Reference.det (extAF_mono hw hx), zero_add] at e
  have h := e.high hq
  have hn := (ExactPrice.one (A := K)).neg
  constructor
  · have a := h.abs_lt hn.low
    rw [abs_neg, abs_one] at a
    exact sub_lt_iff_lt_add.mp (abs_lt.mp a).2 |>.trans_le (by simp)
  · simpa using hn.add h

theorem pair_flat (hp : Okay p w) : Pairing p flat w 1 0 := by
  have hw := hp.good.width.trans hp.width
  have hr := hp.good.reg.mono hp.width
  have rs := Reference.reg.mono hw
  obtain ⟨q,hq,dc⟩ := hp.good.close
  have dc : BoundAF w 2 1 q (p.g - schwarzPilot.g) := dc.width hp.width
  have b := Reference.bound.width hw
  have f := flat_background hw
  have b' := (dc.mono hq.le).add b (hr.sub rs) (rs.sub f.metric)
  rw [sub_add_sub_cancel] at b'
  have base {g : Ten} (r : RegAF w g) (d : BoundAF w 2 1 0 (g - flat.g)) :
      BoundAF w 2 0 0 g := by
    have h := (d.decay hw zero_le_one).add f.bound (r.sub f.metric) f.metric
    rwa [sub_add_cancel] at h
  have hb := base hr b'
  have hd x := det_close (x := x) hw hr hb (base rs b) hq (dc.decay hw zero_le_one)
  refine ⟨⟨⟨hw, hr, ⟨?_, ?_⟩⟩, hd _, hb⟩, f, b'⟩
  · exact lift_inv hr.lifts fun _ hx => (hd _ hx).1.ne
  · exact fun _ hx => (hr.hol _ hx).matrix_invZ
      fun _ hy => (hd _ (discAF_subset hw hx hy)).2

theorem background (hp : Okay p w) : Background p w := (pair_flat hp).here

end SS.Grades

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
