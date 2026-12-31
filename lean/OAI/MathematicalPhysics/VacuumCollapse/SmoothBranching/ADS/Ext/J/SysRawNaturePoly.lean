module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Cold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Shared
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Ribbon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Sheet

/-!
# Polynomiality for the unloaded junction solve

Auxiliary result used e.g. for getting estimates by extrapolation.
Since we just need polynomiality on lines, we induct through the
recursion for a one-parameter family of inputs, using `LowDegree`.
Polynomiality is preserved not only by linear maps (readouts such as
integrals), but by partially defined linear operations too (derivatives,
slot solves, ...): can interpolate before passing through.

Includes checking that the class of allowed inputs is closed
under the natural transforms (in particular the linearity needed
for this argument).

ADS jbelt.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom]

namespace Det.LowDegree

variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem pod_pair {f : K → V} {g : K → W} (hf : LowDegree n f) (hg : LowDegree n g) :
    LowDegree n (fun x => (f x, g x)) := by
  simpa using (hf.map (LinearMap.inl K V W)).add (hg.map (LinearMap.inr K V W))

variable [Module KC V] [Module KC W] [IsScalarTower K KC V] [IsScalarTower K KC W]

theorem pod_partial (P : V → Prop) (T : V → W)
    (zero : P 0 ∧ T 0 = 0)
    (add : ∀ {a b}, P a → P b → P (a+b) ∧ T (a+b) = T a + T b)
    (smul : ∀ {a} (z : KC), P a → P (z • a) ∧ T (z • a) = z • T a)
    {f : K → V} (pf : ∀ x, P (f x))
    (h : LowDegree n f) : LowDegree n (fun x => T (f x)) := by
  have aux (x : K) (t : Finset (Fin (n+1))) :
      P (∑ i ∈ t, lid (mesh n) i x • f (mesh n i)) ∧
      T (∑ i ∈ t, lid (mesh n) i x • f (mesh n i)) =
        ∑ i ∈ t, lid (mesh n) i x • T (f (mesh n i)) := by
    induction t using Finset.induction_on with
    | empty => simpa
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have e := smul (lid (mesh n) i x • (1 : KC)) (pf (mesh n i))
      rw [smul_assoc, smul_assoc, one_smul, one_smul] at e
      rw [← e.2, ← ih.2]
      exact add e.1 ih.1
  rw [funext fun x => (congrArg T (h.interpolate mesh_inj x)).trans (aux x _).2]
  exact .sum fun _ _ => (lid_low mesh_inj _).smul_const _

omit [Module KC V] [IsScalarTower K KC V]

theorem pod_integral {I : Type} [Prices V] [Arcs V] [Cart V]
    (μ : MeasureZ I) {g : K → I → V}
    (h : ∀ i, LowDegree n (fun x => g x i)) :
    LowDegree n (fun x => integralZ μ (g x)) :=
  (pi h).map' _ (integralZ_add μ) (integralZ_smul μ)

attribute [local irreducible] Pod.spool

theorem pod_spool [Request] [Design] [Forecast] (s : Stage) {b : Book}
    {f : K → Pod.Cellar b} (h : LowDegree n f) :
    LowDegree n (fun x => Pod.spool s b (f x)) := by
  refine h.map' _ (Pod.spool_add s b) ?_
  intro z a
  simp only [← IsScalarTower.algebraMap_smul KC z]
  exact Pod.spool_mul_left s b (fun _ => z) a

theorem pod_monitor [Request] [Design] [Forecast] (s : Stage) (b : Book)
    {f : K → Pod.Coil} (h : LowDegree n f) :
    LowDegree n (fun x => Pod.monitor s b (f x)) :=
  .pi fun m => .pi fun i => .pi fun X =>
    (LowDegree.pi fun a => (h.apply a).apply X).map ((Pod.listenLinear s b m i).restrictScalars K)

end Det.LowDegree

namespace Pod.Nature

open Det

variable {σ : Type} [Finite σ]

/-! ## Density preserves polynomiality

Bundle as a single calculation over a product ring.
-/

namespace Plural

section Bundle

open Series

variable {A R : Type} [CommRing R]

def roll (x : A → Series σ R) : Series σ (A → R) :=
  ⟨fun d a => x a d⟩

def mj (x : A → MJ (Series σ R)) : MJ (Series σ (A → R)) where
  g := Matrix.of fun i j => roll (fun a => (x a).g i j)
  dg k := Matrix.of fun i j => roll (fun a => (x a).dg k i j)
  ddg k l := Matrix.of fun i j => roll (fun a => (x a).ddg k l i j)

def sheet (x : A → Sheet (Series σ R)) : Sheet (Series σ (A → R)) where
  toMJ := mj (fun a => (x a).toMJ)
  di := roll (fun a => (x a).di)
  base := roll (fun a => (x a).base)
  lam := roll (fun a => (x a).lam)

variable (x : A → Sheet (Series σ R))

abbrev eval (a : A) : (A → R) →+* R := Pi.evalRingHom _ a

omit [Zoom]

theorem recode (a : A) : (sheet x).recode (eval a) = x a := rfl

theorem good (h : ∀ a, (x a).Good) : (sheet x).Good := by
  funext a
  change mapRing (eval a) (sheet x).di 0 * mapRing (eval a) (sheet x).g.det 0 = 1
  rw [RingHom.map_det]
  exact h a

variable [Algebra ℚ R]

omit [Algebra ℚ R] in
private theorem moveM (m : Matrix (Fin 4) (Fin 4) (Series σ (A → R)))
    (a) (n) (h : m.map (mapRing (eval a)) = n) (i j d) : m i j d a = n i j d := by
  subst n; rfl

omit [Algebra ℚ R] in
private theorem moveR (m : Series σ (A → R))
    (a) (n) (h : mapRing (eval a) m = n) (d) : m d a = n d := by
  subst n; rfl

theorem den (i j d) : (sheet x).den i j d = fun a => (x a).den i j d := by
  funext a
  have h := (sheet x).recode_den (eval a)
  rw [recode] at h
  exact moveM _ _ _ h i j d

theorem theta (v : A → MJ (Series σ R)) (i d) :
    (sheet x).theta (mj v) i d = fun a => (x a).theta (v a) i d := by
  funext a
  have h := (sheet x).recode_theta (eval a) (mj v) i
  rw [recode, show (mj v).map (mapRing (eval a)) = v a from rfl] at h
  exact moveR _ _ _ h d

end Bundle

end Plural

def ByDegree (N : ℕ) (x : K → Roll σ) : Prop :=
  ∀ d, d.size ≤ N → LowDegree d.size (fun a => x a d)

structure Organic (N : ℕ) (x : K → Sheet (Roll σ)) : Prop where
  good (a) : (x a).Good
  di : ByDegree N (fun a => (x a).di)
  base : ByDegree N (fun a => (x a).base)
  lam : ByDegree N (fun a => (x a).lam)
  g (i j) : ByDegree N (fun a => (x a).g i j)
  dg (k i j) : ByDegree N (fun a => (x a).dg k i j)
  ddg (k l i j) : ByDegree N (fun a => (x a).ddg k l i j)

namespace Organic

private theorem circuit (N : ℕ) :
    Circuit (fun _ (d : MI σ) (f _ : K → Coil) => d.size ≤ N → LowDegree d.size f) where
  zero _ := .const 0
  add hf hg le := (hf le).add (hg le)
  neg hf le := (hf le).neg
  mono hf _ := hf
  one _ := .const 1
  half _ := .const EE.half
  mul hf hg le := by
    rw [MI.size_add] at le ⊢
    exact (hf (by omega)).mul (hg (by omega))

variable {N : ℕ} {x : K → Sheet (Roll σ)} (hx : Organic N x)

include hx

private theorem book :
    Trench.Booklet ((circuit N).rel (Face.refl σ)) 0 (Plural.sheet x) (Plural.sheet x) where
  ga := Plural.good x hx.good
  gb := Plural.good x hx.good
  di := hx.di
  base := hx.base
  lam := hx.lam
  g := hx.g
  dg := hx.dg
  ddg := hx.ddg

theorem density (i j) : ByDegree N (fun a => (x a).den i j) := by
  intro d le
  rw [← Plural.den x i j d]
  exact Trench.den (p := 0) ((circuit N).trench (.refl _))
    (rebate_zero _) hx.book i j d le

theorem theta (v : K → MJ (Roll σ))
    (hg : ∀ i j, ByDegree N (fun a => (v a).g i j))
    (hd : ∀ k i j, ByDegree N (fun a => (v a).dg k i j))
    (i) : ByDegree N (fun a => (x a).theta (v a) i) := by
  intro d le
  rw [← Plural.theta x v i d]
  exact Trench.theta (p := 0) ((circuit N).trench (.refl _))
    (v := Plural.mj v) (w := Plural.mj v)
    (rebate_zero _) hx.book hg hd i d le

end Organic

variable [Request] [Design] [Forecast]
variable {s : Stage} {b : Book}

/-- Each coefficient (through the shelf cap) in a family of tables
is polynomial of degree at most its total grade. -/
def Mix (s : Stage) {F : Type} [AddCommGroup F] [Module K F]
    (f : K → Degree σ → F) : Prop :=
  ∀ d, d.size ≤ s.shelves → LowDegree d.size (fun t => f t d)

theorem Mix.send {f : K → Wick σ b} (h : Mix s f) :
    ByDegree s.shelves (fun t => Pod.send s (f t)) :=
  fun d hd => (h d hd).pod_spool s

theorem Mix.roll {f : K → Wick σ b} (h : Mix s f) (l) :
    Mix s (fun t => Pod.roll l (f t)) :=
  fun d hd => .pi fun m => ((h d hd).apply m).const_smul _

private theorem receive {x : K → Wire σ} (h : ByDegree s.shelves x) (b : Book) :
    Mix s (fun t => unspool s b (x t)) :=
  fun d hd => (h d hd).pod_monitor s b

/-- A family of inputs, for testing the polynomial claim. -/
structure Ray (s : Stage) (b : Book) where
  w : ℝ
  prism : Prism s b
  start : Row b
  step : Row b
  valid : prism.Valid
  first : start.Valid s w
  second : step.Valid s w
  action : Cold.Actions s b

namespace Ray

variable (r : Ray s b)

def drive (t : K) : Drive s b := ⟨r.prism, r.start + t • r.step⟩

theorem ok (t : K) : (r.drive t).Valid r.w :=
  ⟨r.valid, r.action.add r.first (r.action.smulK r.second t)⟩

/-! ## Inputs and derivative -/

omit [Request] [Design] [Forecast] in
private theorem line {F : Type} [AddCommGroup F] [Module K F] (x y : F) :
    LowDegree 1 (fun t => x + t • y) :=
  .add (.const _) (.smul_const .X _)

theorem velocity (e m i) : LowDegree 1 (fun t => (r.drive t).velocity e m i) := by
  simp only [Drive.velocity, Word.dot_def]
  exact .sum fun _ _ => .const_smul (by
    split
    · exact line _ _
    · exact .const _) _

omit [Zoom] [Request] [Design] [Forecast] in
theorem fee (a : Token) (d : Degree σ) (h : Degree.ofToken a ≤ d) :
    1 + (d - Degree.ofToken a).size = d.size := by
  have size := congrArg MI.size (add_tsub_cancel_of_le h)
  simpa [MI.size_add, Degree.ofToken] using size

theorem fringe {f : K → Wick σ b} (hf : Mix s f) :
    Mix s (fun t => (r.drive t).fringe (f t)) := by
  intro d hd
  have sub (a : Token) := hf (d - Degree.ofToken a) ((MI.size_mono tsub_le_self).trans hd)
  simp only [Drive.fringe, tag, Pi.add_apply, Finset.sum_apply]
  apply LowDegree.add
  · split
    · exact .pi fun m => .pi fun i => ((((sub .shift).apply m).apply i).mono
        (MI.size_mono tsub_le_self)).const_smul
        (r.prism.tail (lens s (d - Degree.ofToken .shift)) m i : KC)
    · exact .const _
  · apply LowDegree.sum
    intro e _
    split
    · next h =>
      refine .pi fun m => .pi fun i => .pi fun X => .pod_integral _ fun k => ?_
      rw [← fee _ _ h]
      exact ((velocity r e m k).mul_const _).mul ((((sub _).apply m).apply _).apply X)
    · exact .const _

section

variable [ArcTheory]

omit [Request] [Design] [Forecast] in
private theorem poly_der {n} (f : K → K4 → KC) (hf : LowDegree n f)
    (X) (hh : ∀ t, HolAt (f t) X) (j) :
    LowDegree n (fun t => Cal.D j (f t) X) := by
  apply hf.pod_partial (fun f => HolAt f X) (fun f => Cal.D j f X) _ _ _ hh
  · exact ⟨.const _, difZ_const ..⟩
  · exact fun ha hb => ⟨ha.add hb, ha.difZ_add hb _⟩
  · intro a z ha
    refine ⟨(HolAt.const z).mul ha, ?_⟩
    simp only [Cal.D_zoom]
    exact ((HolAt.const z).difZ_mul ha _).trans (by rw [difZ_const, zero_mul, zero_add]; rfl)

theorem D {f : K → Wick σ b} (hf : Mix s f)
    {e} (hp : ∀ t, Paint s (r.drive t).row r.w e (f t)) (j) :
    Mix s (fun t => (r.drive t).D j (f t)) := by
  intro d hd
  refine .add (.pi fun m => .pi fun i => .pi fun X => ?_)
    ((r.fringe hf d hd).const_smul (dt s j * KC.I))
  have h := ((hf d hd).apply m).apply i
  exact .add (poly_der _ h X (fun t => ((hp t d hd).uniform m i).holAt X) j)
    (((h.apply X).const_mul (r.prism.damp (lens s d) m i : KC)).const_mul _)

/-! ### Mixing metric data -/

variable {g : K → Shelf σ b MF} {e : ℤˣ}
variable (h : Mix s g) (hg : ∀ t, (r.drive t).Manifest r.w e (g t))

include h

omit [ArcTheory] in
theorem coeff (i j) : Mix s (fun t => cord (g t) i j) :=
  fun d hd => .pi fun m => .pi fun u => .pi fun X =>
    ((((h d hd).apply m).apply u).apply X).entry i j

include hg

theorem firstDer (k i j) : Mix s (fun t => (r.drive t).D k (cord (g t) i j)) :=
  r.D (coeff h i j) (fun t => (hg t).paint.g i j) k

theorem secondDer (k l i j) : Mix s (fun t => (r.drive t).DD k l (cord (g t) i j)) := by
  have two (k l) := r.D (firstDer r h hg l i j) (fun t => (hg t).paint.dg l i j) k
  exact fun d hd => ((two k l d hd).add (two l k d hd)).const_smul (EE.half : KC)

theorem organic :
    Organic s.shelves (fun t => (r.drive t).station (g t)) where
  good t := (hg t).good
  di d _ := .const (((r.drive 0).station (g 0)).di d)
  base d _ := .const (((r.drive 0).station (g 0)).base d)
  lam d _ := .const (((r.drive 0).station (g 0)).lam d)
  g i j := (coeff h i j).send
  dg k i j := (r.firstDer h hg k i j).send
  ddg k l i j := (r.secondDer h hg k l i j).send

theorem den : Mix s (fun t => (r.drive t).den (g t)) := by
  have den (i j) : ByDegree s.shelves (fun t => ((r.drive t).station (g t)).density i j) := by
    simp only [Sheet.density_eq]
    exact (organic r h hg).density i j
  exact fun d hd => .pi fun m => .pi fun u => .pi fun X =>
    LowDegree.matrix_iff.mpr fun i j => (((receive (den i j) b d hd).apply m).apply u).apply X

theorem current (l) (i) :
    Mix s (fun t => ((r.drive t).slate (g t)).decodeTheta s ((r.drive t).turn l (g t)) i) := by
  refine receive (x := fun t => ((r.drive t).station (g t)).current
    (((r.drive t).turn l (g t)).map (send s)) i) ?_ b
  simp only [Sheet.current_eq]
  exact (organic r h hg).theta _
    (fun j k => ((coeff h j k).roll l).send)
    (fun j k q => ((r.firstDer h hg j k q).roll l).send) i

end

theorem strike (a i) : LowDegree 1 (fun t => (r.drive t).row.strike a i) :=
  line (r.start.strike a i) (r.step.strike a i)

theorem goal (e) : Mix s (fun t => (r.drive t).goal e (σ := σ)) := by
  intro d _
  refine .pi fun m => .pi fun i => ?_
  simp only [Drive.goal]
  cases eq : prescriber b e d m
  · exact .const _
  · next a =>
    rw [(prescriber_some.mp eq).2.1]
    exact (r.strike a i).mono (by simp [toll, Degree.ofToken])

theorem exterior (e) : Mix s (fun t => (r.drive t).exterior e (σ := σ)) := by
  intro d _
  refine .pi fun m => ?_
  simp only [Drive.exterior]
  split
  · next h =>
    exact (line (r.start.thru e) (r.step.thru e)).mono (by simp [h.1, Degree.ofToken])
  · exact .const _

theorem through (e) : Mix s (fun t => (r.drive t).through e (σ := σ)) := by
  intro d hd
  refine .add (.add (.const ((r.drive 0).constant e d)) ?_) (r.exterior e d hd)
  refine .pi fun m => .pi fun i => ?_
  simp only [Drive.active_def]
  split
  · next h =>
    exact (line r.start.reset r.step.reset).mono (by simp [h.2.1, Degree.ofToken])
  · exact .const _

theorem stub (e) : Mix s (fun t => (r.drive t).stub e (σ := σ)) :=
  fun d hd => .sub (r.through e d hd)
    (.pi fun m => .pi fun i => .pi fun X =>
      ((((r.exterior e d hd).apply m).apply i).apply X).const_smul (collar s X))

/-! ## Cell operators -/

variable [PrismTheory]

theorem needle (e i) : LowDegree 1 (fun t => r.prism.needle e i ((r.drive t).row.needle i)) := by
  refine (line (r.prism.needle e i (r.start.needle i))
    (r.prism.needle e i (r.step.needle i))).congr fun t => ?_
  have h := r.valid.laws.needle_smul e (t • (1:KC)) (r.second.thread i)
  rw [smul_assoc, smul_assoc, one_smul, one_smul] at h
  rw [← h]
  exact (r.valid.laws.needle_add e (r.first.thread i) ((r.action.smulK r.second t).thread i)).symm

theorem stitch (e) : Mix s (fun t => (r.drive t).stitch e (σ := σ)) := by
  intro d _
  refine .pi fun m => .pi fun i => ?_
  simp only [Drive.stitch]
  split
  · next h => exact (r.needle e i).mono (by simp [h.1, Degree.ofToken])
  · exact .const _

variable [BarkTheory]

attribute [local irreducible] Prism.cast

theorem cast {n} {L} (hL : Lens.Valid s L) (e m i) {f a}
    (hf : LowDegree n f) (ha : LowDegree n a)
    (he : ∀ t, Entry s b L m i (f t) (a t)) :
    LowDegree n (fun t => r.prism.cast L e m i (f t) (a t)) :=
  let C := r.valid.laws.casting hL
  let B := r.valid.bark
  (hf.pod_pair ha).pod_partial (fun x => Entry s b L m i x.1 x.2)
    (fun x => r.prism.cast L e m i x.1 x.2)
    ⟨.zero B, C.cast_zero ..⟩
    (fun h k => ⟨h.add B k, C.cast_add e h k⟩)
    (fun z h => ⟨h.smul B z, C.cast_smul e z h⟩) he

theorem bind {n} (L m i) {f} (hf : LowDegree n f) (ht : ∀ t, Tine s b m i (f t)) :
    LowDegree n (fun t => r.prism.bind L m i (f t)) :=
  let C := r.valid.laws
  let B := r.valid.bark
  hf.pod_partial _ _ ⟨.zero B, C.bind_zero ..⟩
    (fun h k => ⟨h.add B k, C.bind_add L h k⟩)
    (fun z h => ⟨h.smul B z, C.bind_smul L z h⟩) ht

theorem mark {n} (m i) {f} (hf : LowDegree n f) (ht : ∀ t, Tine s b m i (f t)) :
    LowDegree n (fun t => r.prism.mark m i (f t)) :=
  let C := r.valid.laws
  let B := r.valid.bark
  hf.pod_partial _ _ ⟨.zero B, C.mark_zero ..⟩
    (fun h k => ⟨h.add B k, C.mark_add h k⟩)
    (fun z h => ⟨h.smul B z, C.mark_smul z h⟩) ht

/-! ## Induction through the recurrence -/

abbrev kiln (t : K) := (r.drive t).kiln

variable [VaultTheory]

omit [BarkTheory] [PrismTheory] in
theorem built (t) : (r.kiln t).Built r.w s.shelves :=
  VaultTheory.built (r.ok t)

variable [ArcTheory] [CargoTheory]

variable {d : Degree Empty}

section step

variable (e : ℤˣ) (hd : d.size ≤ s.shelves)
variable (h : Mix s (fun t => (r.kiln t).prior d e))

include hd h

omit [PrismTheory] [BarkTheory] in
theorem source :
    LowDegree d.size (fun t => (r.kiln t).source e d) :=
  let den := r.den h (fun t =>
    ((r.built t).cut (d.size-1) ((Nat.sub_le ..).trans hd)).manifest (r.ok t) e)
  let sub := r.den (σ := Empty) (r.through e) (fun t => (r.ok t).through_manifest e)
  (den d hd).sub (sub d hd) |>.add (.const 0)

theorem casted (m i) :
    LowDegree d.size (fun t => (r.kiln t).casted e d m i) :=
  r.cast (lens_valid s d) e m i
    (((source r e hd h).apply m).apply i)
    (((r.goal e d hd).apply m).apply i)
    (fun t => ((r.built t).barrel d hd).entry e m i)

theorem draft (m i) :
    LowDegree d.size (fun t => (r.kiln t).draft ((r.kiln t).prior d) e d m i) :=
  ((casted r e hd h m i).map (LinearMap.fst K _ _)).congr fun t => by
    rw [((r.built t).barrel d hd).dry e (by simp)]
    rfl

theorem fill :
    LowDegree d.size (fun t => (r.kiln t).fill ((r.kiln t).prior d) e d) :=
  .pi fun m => .pi fun i =>
    .add (((r.stub e d hd).apply m).apply i) (.add
      (r.bind (lens s d) m i (r.draft e hd h m i)
        (fun t => (((r.built t).barrel d hd).draft e).tine (r.ok t).row.width hd m i))
      (((r.stitch e d hd).apply m).apply i))

end step

theorem run (e) (n : ℕ) : Mix s (fun t => (r.kiln t).run n e) := by
  induction n with
  | zero => simp only [Engine.run]; exact r.stub e
  | succ n ih =>
    intro d hd
    simp only [Engine.run_step]
    split
    · next h =>
      have h' : Mix s (fun t => (r.kiln t).prior d e) := by simpa [Engine.prior, h]
      simpa only [Engine.prior, h, Nat.add_sub_cancel] using r.fill e hd h'
    · exact ih d hd

theorem slot (hd : d.size ≤ s.shelves) (m i) :
    LowDegree d.size (fun t => (r.kiln t).wardSlot d m i) :=
  (r.casted (reader s b m i) hd (r.run _ _) m i).map (LinearMap.snd K _ _)

abbrev tree (t) := (r.kiln t).solve s.shelves

/-! ## Outputs -/

theorem jump (hd : d.size ≤ s.shelves) (m i) :
    LowDegree d.size (fun t => (r.tree t).jump d m i) := by
  simp only [tree, Engine.solve_jump]
  split
  · exact r.mark m i
      ((((r.run 1 _ d hd).apply m).apply i).sub (((r.run (-1) _ d hd).apply m).apply i))
      (fun t => ((r.built t).cut _ le_rfl).diff_tine (r.ok t) hd m i)
  · exact .const _

theorem pay (hd : d.size ≤ s.shelves) (m i a) :
    LowDegree d.size (fun t => (r.tree t).pay d m i a) := by
  change LowDegree d.size (fun t => (r.drive t).pay (r.kiln t).wardSlot a d m i)
  unfold Drive.pay
  split
  · next h =>
    apply LowDegree.pod_integral
    intro j
    rw [← fee _ _ h.2.1]
    exact (r.strike _ _).mul (r.slot ((MI.size_mono tsub_le_self).trans hd) _ _)
  · exact .const _

theorem theta (hd : d.size ≤ s.shelves) (l e m i) :
    LowDegree d.size (fun t => (r.tree t).theta l e d m i) :=
  let h := r.current (r.run e s.shelves)
    (fun t => ((r.built t).cut _ le_rfl).manifest (r.ok t) e) l
  .add (.pi fun X => .pi fun j => (((h j d hd).apply m).apply i).apply X) (.const 0)

theorem ww (hd : d.size ≤ s.shelves) (m i l) :
    LowDegree d.size (fun t => (r.tree t).ww d m i l) :=
  (LowDegree.pi (fun e => r.theta hd l e m i)).map
    ((Drive.meterLin s b m i).restrictScalars K)

end Ray

/-- Along a pencil of inputs, all the measurements are polynomials
of the expected degree. -/
public theorem polynomial [ArcTheory] [CargoTheory] [VaultTheory]
    [PrismTheory] [BarkTheory] {π : Prism s b} {r r' : Row b} {w}
    (ac : Cold.Actions s b) (hp : π.Valid) (hr : r.Valid s w) (hr' : r'.Valid s w)
    {d : Degree Empty} (hd : d.size ≤ s.shelves) (m i x) :
    Det.LowDegree d.size (fun t : K => (π.brew (r + t • r')).read d m i x) := by
  let line : Ray s b := ⟨w, π, r, r', hp, hr, hr', ac⟩
  cases x with
  | jump a => exact (line.jump hd m i).apply a
  | pay a => exact line.pay hd m i a
  | ww l => exact line.ww hd m i l

end Pod.Nature
end

namespace Pod.Nature

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {w : ℝ} {r : Row b}

/-! ## Closure of row inputs -/

section
variable (B : b.Bark s)
include B

omit [Zoom] [Request] [Design] [Forecast] B in
private theorem addNZ {A : Type} [AddMonoid A] {P : Prop} {a b : A}
    (h : a ≠ 0 → P) (k : b ≠ 0 → P) (hne : a + b ≠ 0) : P := by
  by_cases z : a = 0
  · exact k (by rwa [z, zero_add] at hne)
  exact h z

theorem validZero (hw : Width s w) : (0 : Row b).Valid s w where
  width := hw
  lifts_strike := .const 0
  lifts_pace := .const 0
  lifts_thru _ := .const 0
  lifts_needle := .const 0
  strike _ _ h := (h rfl).elim
  pace _ _ h := (h rfl).elim
  reset := .zero B
  normal := .zero
  thru _ _ h := (h rfl).elim
  tine _ _ := .zero B
  needle _ h := (h rfl).elim
  high _ := .zero

theorem validAdd {r' : Row b} (h : r.Valid s w) (g : r'.Valid s w) : (r+r').Valid s w where
  width := h.width
  lifts_strike := h.lifts_strike.add g.lifts_strike
  lifts_pace := h.lifts_pace.add g.lifts_pace
  lifts_thru e := (h.lifts_thru e).add (g.lifts_thru e)
  lifts_needle := h.lifts_needle.add g.lifts_needle
  strike _ _ := addNZ (h.strike _ _) (g.strike _ _)
  pace _ _ := addNZ (h.pace _ _) (g.pace _ _)
  reset := h.reset.add B g.reset
  normal := h.normal.add g.normal
  thru _ _ := addNZ (h.thru _ _) (g.thru _ _)
  tine _ _ := (h.tine ..).add B (g.tine ..)
  needle _ := addNZ (h.needle _) (g.needle _)
  high _ := (h.high _).add (g.high _)

omit [Request] [Design] [Forecast] B in
private theorem smulNZ {A : Type} [AddCommGroup A] [Module KC A] {P : Prop}
    (z : KC) {a : A} (h : a ≠ 0 → P) (hne : z • a ≠ 0) : P :=
  h (fun eq => hne (by rw [eq, smul_zero]))

theorem validScale (hb : b.Valid s) (h : r.Valid s w) (k : Scale b) (hl : Lifts k.strike) :
    (k.act r).Valid s w where
  width := h.width
  lifts_strike := (.post (.fst .id) hl : Lifts _).smul h.lifts_strike
  lifts_pace := .smul ((LiftsOn.id.fst.post hb.lifts_side).standard k.pace) h.lifts_pace
  lifts_thru e := .smul (.const k.thru) (h.lifts_thru e)
  lifts_needle := .smul (.const k.needle) h.lifts_needle
  strike a _ := smulNZ (k.strike a) (h.strike a _)
  pace a _ := smulNZ (k.pace (b.side a)) (h.pace a _)
  reset := h.reset.smul B k.reset
  normal := h.normal.const_smul k.reset
  thru e _ := smulNZ k.thru (h.thru e _)
  tine e i := (h.tine e i).smul B k.thru
  needle i := smulNZ k.needle (h.needle i)
  high i := (h.high i).smul k.needle

theorem validSmul (hb : b.Valid s) (h : r.Valid s w) (z : KC) : (z • r).Valid s w :=
  validScale B hb h ⟨fun _ => z, fun _ => z, z, z, z⟩ (.const z)

theorem validSmulK (hb : b.Valid s) (h : r.Valid s w) (z : K) : (z • r).Valid s w := by
  have e : algebraMap K KC z • r = z • r := by
    apply Row.ext
    · exact IsScalarTower.algebraMap_smul KC z r.strike
    · exact IsScalarTower.algebraMap_smul KC z r.pace
    · exact IsScalarTower.algebraMap_smul KC z r.reset
    · exact IsScalarTower.algebraMap_smul KC z r.thru
    · exact IsScalarTower.algebraMap_smul KC z r.needle
  exact e ▸ validSmul B hb h (algebraMap K KC z)

theorem validSub (hb : b.Valid s) {r' : Row b} (h : r.Valid s w) (g : r'.Valid s w) :
    (r-r').Valid s w := by
  have u {A : Type} [AddCommGroup A] [Module KC A] (x y : A) :
      x + (-1:KC) • y = x-y := by rw [neg_one_smul, sub_eq_add_neg]
  have e : r + (-1:KC) • r' = r-r' :=
    Row.ext (u r.strike _) (u r.pace _) (u r.reset _) (u r.thru _) (u r.needle _)
  exact e ▸ validAdd B h (validSmul B hb g (-1))

omit B in
private theorem reflect {i} (h : s.Allows w (-i)) : s.Allows w i := by simpa using h.neg

omit B in
private theorem reflect' {i} (h : s.Allows w (-i) ∧ (-i).1 = 0) : s.Allows w i ∧ i.1 = 0 :=
  ⟨reflect h.1, by simpa using h.2⟩

omit B in
private theorem rows (h : r.Valid s w) : Soft.Rows (fun i => r.needle (-i)) Set.univ := by
  unfold Soft.Rows Function.uncurry
  exact (.post (.pair (.neg (.fst .id)) (.snd .id)) h.lifts_needle)

omit B [Request] [Design] [Forecast] in
private theorem ofRows {v : Beat → Soft.Ribbon} (h : Soft.Rows v Set.univ) :
    Lifts (Function.uncurry v) :=
  h.mono fun _ _ => ⟨trivial, trivial⟩

variable (M : Prism.MapLaw s b)
include M

theorem validRev (h : r.Valid s w) : r.rev.Valid s w where
  width := h.width
  lifts_strike := by
    unfold Function.uncurry
    simp only [Row.rev]
    exact .post (.pair (.pair (.standard (.fst (.fst .id)) (-·)) (.snd (.fst .id)))
      (.neg (.snd .id))) h.lifts_strike
  lifts_pace := by
    unfold Function.uncurry
    simp only [Row.rev]
    exact .post (.pair (.fst .id) (.neg (.snd .id))) h.lifts_pace
  lifts_thru e := by
    have l : Lifts (fun z : Beat × K4 => r.thru e (-z.1) (rev z.2)) :=
      .post (.pair (.neg (.fst .id)) (.linear (.snd .id) revLin)) (h.lifts_thru e)
    exact .matrix (fun j k => .smul (.const (revWeight j * revWeight k)) (l.entry j k))
  lifts_needle := ofRows (rows h).revR
  strike _ _ hn := reflect' (h.strike _ _ hn)
  pace _ _ hn := reflect' (h.pace _ _ hn)
  reset := by simpa [Row.rev] using h.reset.rev B M
  normal := h.normal.revF
  thru e _ hn := reflect (h.thru e _ (fun g => hn (by simp [Row.rev, g, revF_zero])))
  tine e i := by simpa [Row.rev] using (h.tine e (-i)).rev B M
  needle _ hn := reflect (h.needle _ (fun g => hn (by simp [Row.rev, g])))
  high i := by simpa [Row.rev] using (h.high (-i)).revR

theorem validConj (h : r.Valid s w) : r.conjugate.Valid s w where
  width := h.width
  lifts_strike := (validRev B M h).lifts_strike.conj
  lifts_pace := (validRev B M h).lifts_pace.conj
  lifts_thru e := by
    have l : Lifts (fun z : Beat × K4 => r.thru e (-z.1) z.2) :=
      .post (.pair (.neg (.fst .id)) (.snd .id)) (h.lifts_thru e)
    exact .matrix (fun j k => (l.entry j k).conj)
  lifts_needle := ofRows (rows h).conjR
  strike _ _ hn := (validRev B M h).strike _ _ (fun g => hn ((congrArg conj g).trans (map_zero _)))
  pace _ _ hn := (validRev B M h).pace _ _ (fun g => hn ((congrArg conj g).trans (map_zero _)))
  reset := by simpa [Row.conjugate] using h.reset.conj B M
  normal := h.normal.bar
  thru e _ hn := reflect (h.thru e _ (fun g => hn (by simp [Row.conjugate, g, bar_zero])))
  tine e i := by simpa [Row.conjugate] using (h.tine e (-i)).conj B M
  needle _ hn := reflect (h.needle _ (fun g => hn (by simp [Row.conjugate, g])))
  high i := by simpa [Row.conjugate] using (h.high (-i)).conjR

end

/-! ## Holding a phase -/

public section

theorem zero_mem_beats (s : Stage) : 0 ∈ s.beats.set :=
  Stage.Allows.zero.mem_beats le_rfl

section

omit [Request] [Design] [Forecast]

/-- Slow-phase character. -/
@[expose] def spin (t : K) (i : Beat) : KC := KC.phase (i.2.val * t)

theorem lifts_spin (t : K) : Lifts (spin t) :=
  .phase (.mul (.snd (Beat.lifts_pair_iff.mpr .id)) (.const t))

theorem spin_zero (t : K) : spin t 0 = 1 := by simp [spin]

theorem spin_add (t : K) (i j : Beat) : spin t (i+j) = spin t i * spin t j := by
  simp [spin, add_mul, KC.phase_add]

end

variable {f : Beat → KC} (t : K)

/-- Holding the phase in slow data yields data concentrated at DC. -/
theorem hold_dc (hs : ∀ i, f i ≠ 0 → i.1 = 0) {i}
    (hne : hold s t f i ≠ 0) : i = 0 := by
  unfold hold at hne
  split at hne
  · exact (hne rfl).elim
  next h =>
    refine Prod.ext ?_ (not_not.mp h)
    by_contra hz
    have z (j) : f (i.1, j) = 0 := of_not_not fun g => hz (hs (i.1, j) g)
    simp [z] at hne

theorem hold_of_dc [GenericTheory] (h : ∀ i, f i ≠ 0 → i = 0) : hold s t f = f := by
  funext i
  by_cases g : i = 0
  · subst i
    let a : s.topBeat.set := ⟨0, (zero_mem_beats s).2⟩
    rw [hold, ite_eq_right (show ¬ (0:Beat).2 ≠ 0 from fun h => h rfl), tabInt_single a]
    · exact (congrArg (· * f 0) (spin_zero t)).trans (one_mul _)
    · intro j hj
      have hz : f (0, j.val) = 0 := of_not_not fun hn =>
        hj (Subtype.ext (congrArg Prod.snd (h (0, j.val) hn)))
      exact mul_eq_zero_of_right _ hz
  exact (show hold s t f i = 0 from of_not_not fun ne =>
    g (hold_dc t (fun i hn => by rw [h i hn]; rfl) ne)).trans
    (show f i = 0 from of_not_not fun ne => g (h _ ne)).symm

variable [GenericTheory]

theorem hold_zero (hf : Lifts f) (hs : ∀ i, f i ≠ 0 → i.1 = 0) :
    hold s t f 0 = ∫ᶻ i, spin t i * f i ∂s.beats := by
  let e : s.topBeat.set → Beat := fun j => (0, j)
  have he : Lifts e := .pair (.const 0) (.val .id)
  rw [hold, ite_eq_right (show ¬ (0:Beat).2 ≠ 0 from fun h => h rfl)]
  change (∫ᶻ j, spin t (e j) * f (e j) ∂tabZ _) = _
  refine counts_tabZ.reindex s.counts_beats
    ((he.post ((lifts_spin t).mul hf)).mono (Set.subset_univ _))
    (he.mono (Set.subset_univ _)) ?_ (fun _ _ _ => rfl) ?_ ?_
  · exact fun _ _ _ _ g => Subtype.ext (congrArg Prod.snd g)
  · exact fun a _ ha => (ha ⟨(zero_mem_beats s).1, a.2⟩).elim
  · intro j hj out
    exact mul_eq_zero_of_right _ (of_not_not fun hn =>
      out ⟨⟨j.2, hj.2⟩, trivial, Prod.ext (hs j hn).symm rfl⟩)

theorem needle_freeze (hf : Cold.Freezable r) : (r.freeze s t).needle = r.needle := by
  funext i a
  exact congrFun (hold_of_dc (s := s) (f := fun j => r.needle j a) t
    (fun i h => hf.2 i (fun e => h (congrFun e a)))) i

theorem frozen_dc (h : r.Valid s w) (hf : Cold.Freezable r) :
    (r.freeze s t).DC where
  strike a _ := hold_dc t (fun i ne => (h.strike a i ne).2)
  pace k _ := hold_dc t (fun i ne => (h.pace k i ne).2)
  thru _ _ hn := (hn rfl).elim
  needle := by rw [needle_freeze t hf]; exact hf.2

omit [Request] [Design] [Forecast] [GenericTheory] in
theorem slow (hf : Cold.Freezable r) : r.Slow where
  thru _ _ hn := (hn (by rw [hf.1]; rfl)).elim
  needle i hn := by rw [hf.2 i hn]; rfl

private theorem lifts_hold {A T : Type} [Reps A T] {f : A → Beat → KC}
    (hl : Lifts (Function.uncurry f)) (hs : ∀ a i, f a i ≠ 0 → i.1 = 0) :
    Lifts (Function.uncurry (fun a => hold s t (f a))) := by
  classical
  have h : Lifts (fun z : A × Beat =>
      if z.2 = 0 then ∫ᶻ i, spin t i * f z.1 i ∂s.beats else 0) :=
    .if_then_else (.eq (.snd .id) (.const 0))
      (.integralZ_finite (.mul (.post (.snd .id) (lifts_spin t))
        (.post (.pair (.fst (.fst .id)) (.snd .id)) hl))) (.const 0)
  apply h.congr
  intro z _
  simp only [Function.uncurry]
  split
  · next g =>
    rw [g]
    exact (hold_zero t (.post (.pair (.const z.1) .id) hl) (hs _)).symm
  · next g =>
    exact (of_not_not fun hn => g (hold_dc t (hs _) hn)).symm

theorem validFreeze (B : b.Bark s) (h : r.Valid s w) (hf : Cold.Freezable r) :
    (r.freeze s t).Valid s w where
  width := h.width
  lifts_strike := lifts_hold t h.lifts_strike fun a i hn => (h.strike a i hn).2
  lifts_pace := lifts_hold t h.lifts_pace fun k i hn => (h.pace k i hn).2
  lifts_thru _ := .const 0
  lifts_needle := by rw [needle_freeze t hf]; exact h.lifts_needle
  strike a i hn := by rw [(frozen_dc t h hf).strike a i hn]; exact ⟨.zero, rfl⟩
  pace k i hn := by rw [(frozen_dc t h hf).pace k i hn]; exact ⟨.zero, rfl⟩
  reset := h.reset
  normal := h.normal
  thru _ _ hn := (hn rfl).elim
  tine _ _ := .zero B
  needle := by rw [needle_freeze t hf]; exact h.needle
  high := by rw [needle_freeze t hf]; exact h.high

theorem actions [BarkTheory] [PrismTheory] (hs : s.Valid) (hb : b.Valid s) : Cold.Actions s b :=
  let B := BarkTheory.cane hs hb
  let M := PrismTheory.mapLaw hs hb
  { zero := validZero B
    add := validAdd B
    sub := validSub B hb
    smul := validSmul B hb
    smulK := validSmulK B hb
    reverse := validRev B M
    conjugate := validConj B M
    scale := validScale B hb
    freeze := fun h f t => validFreeze t B h f }

end
end Pod.Nature

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
