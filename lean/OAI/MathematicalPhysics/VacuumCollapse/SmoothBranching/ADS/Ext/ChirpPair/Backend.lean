module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair.KPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KSep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean

/-!
# A kernel algebra

We prove the theorem of `K.Pair`. This and `K.Pair.Thread` are
implementation files. See ADS bchirp.

We'll reduce the forests in the averaging argument to paths.
Here we begin by setting up as a matrix algebra. Vectors and
matrices are the profiles of one or two points, respectively,
and there are operations like matrix multiplication by line
integration. We give elementary identities. We also check
compatibility with hull closure: we want to be able to synthesize
profiles through operations like matrix multiplication.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair.Backend

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Throughout these internals we work in the same fixed context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
open ZoomCalc Hull

variable [Zoom]

/-- Bundle the problem parameters through the argument. -/
class Context where
  σ : Type
  β : Type
  X : Type
  RawX : Type
  [group : AddCommGroup X]
  [vector : Module K X]
  [price : Prices X]
  [arc : Arcs X]
  [cart : Cart X]
  [reps : Reps X RawX]
  [rawGroup : AddCommGroup RawX]
  [rawVector : Module ℝ RawX]
  [repsCart : RepsCart X RawX]
  q : Request σ β X
  h : ℝ
  c : ℝ
  r : ℝ
  b : ℝ
  setup : q.Setup h c r b

attribute [instance_reducible] Context.group Context.vector Context.price Context.arc
  Context.cart Context.reps Context.rawGroup Context.rawVector Context.repsCart
attribute [scoped instance] Context.group Context.vector Context.price Context.arc
  Context.cart Context.reps Context.rawGroup Context.rawVector Context.repsCart

open Context
variable [Context]

-- Instance shortcuts (reducible aliases).

@[reducible] scoped instance : AddCommGroup K := inferInstance
@[reducible] scoped instance : AddCommMonoid K := inferInstance
@[reducible] scoped instance : Semiring K := inferInstance
@[reducible] scoped instance : Module K K := inferInstance
@[reducible] scoped instance : AddCommGroup KC := inferInstance
@[reducible] scoped instance : AddCommMonoid KC := inferInstance
@[reducible] scoped instance : Semiring KC := inferInstance
@[reducible] scoped instance : Module K KC := inferInstance
@[reducible] scoped instance : AddCommMonoid X := inferInstance
@[reducible] scoped instance : AddCommMonoid RawX := inferInstance

abbrev Point := OnePt X
abbrev PairPt := TwoPt X
abbrev Vec := FieldOn β Point
abbrev Mat := FieldOn β PairPt

def L (f : Vec) : Mat := Request.atW f
def R (f : Vec) : Mat := Request.atV f

def rev (M : Mat) : Mat := fun i p => M i ((p.1.1, p.2), p.1.2)

def row (M : Mat) : Vec := Request.averageV M

def chain (M N : Mat) : Mat :=
  fun i p => ∫ᶻ y, M i (p.1, y) * N i ((p.1.1, y), p.2)

scoped infixr:68 " ⋄ " => chain

/-- Integral of two paths like `(M ⋄ T) * (N ⋄ S)`, with a kernel `P`
crossing from the first integration point to the second. -/
def weave (M T N S P : Mat) : Mat := fun i p =>
  ∫ᶻ y, ∫ᶻ z, (M i (p.1, y) * T i ((p.1.1, y), p.2)) *
    (N i (p.1, z) * S i ((p.1.1, z), p.2)) * P i ((p.1.1, y), z)

variable (M N P T S : Mat) (f g : Vec)

theorem mat_ext {M N : Mat} (e : ∀ i p, M i p = N i p) : M = N :=
  funext fun i => funext (e i)

theorem vec_ext {f g : Vec} (e : ∀ i z, f i z = g i z) : f = g :=
  funext fun i => funext (e i)

theorem L_mul : L (f * g) = L f * L g := rfl
theorem R_mul : R (f * g) = R f * R g := rfl
theorem L_one : L 1 = 1 := rfl
theorem R_one : R 1 = 1 := rfl

theorem rev_L : rev (L f) = R f := rfl
theorem rev_R : rev (R f) = L f := rfl
theorem rev_mul : rev (M * N) = rev M * rev N := rfl
theorem rev_rev : rev (rev M) = M := rfl
theorem rev_one : rev 1 = 1 := rfl

theorem chain_apply (i p) : (M ⋄ N) i p =
    ∫ᶻ y, M i (p.1, y) * N i ((p.1.1, y), p.2) := rfl

theorem row_apply (i z) : row M i z = ∫ᶻ y, M i (z, y) := rfl

theorem mul_vol {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (z : KC) (u : A → KC) : z * integralZ volumeZ u = ∫ᶻ x, z * u x :=
  map_integralZ _ u (LinearMap.mul K KC z)

theorem vol_mul (u : K → KC) (z : KC) : integralZ volumeZ u * z = ∫ᶻ x, u x * z :=
  map_integralZ _ u ((LinearMap.mul K KC).flip z)

theorem row_L_mul : row (L f * M) = f * row M :=
  vec_ext fun i z => (mul_vol (f i z) (fun y => M i (z, y))).symm

theorem rev_chain : rev (M ⋄ N) = rev N ⋄ rev M :=
  mat_ext fun _ _ => integralZ_congr' fun _ _ => mul_comm ..

theorem chain_one : M ⋄ 1 = L (row M) :=
  mat_ext fun _ _ => integralZ_congr' fun _ _ => mul_one _

theorem R_chain : M * R f ⋄ N = M ⋄ L f * N :=
  mat_ext fun _ _ => integralZ_congr' fun _ _ => mul_assoc ..

theorem L_chain : L f * M ⋄ N = L f * (M ⋄ N) := by
  apply mat_ext; intro i p
  simp only [chain_apply, Pi.mul_apply, mul_vol]
  exact integralZ_congr' fun _ _ => mul_assoc ..

theorem chain_R : M ⋄ N * R f = (M ⋄ N) * R f := by
  apply mat_ext; intro i p
  simp only [chain_apply, Pi.mul_apply, vol_mul]
  exact integralZ_congr' fun _ _ => (mul_assoc ..).symm

theorem weave_one : weave M T N S 1 = (M ⋄ T) * (N ⋄ S) := by
  apply mat_ext; intro i p
  simp only [weave, Pi.one_apply, mul_one, Pi.mul_apply, chain_apply]
  rw [vol_mul]
  exact integralZ_congr' fun _ _ => (mul_vol ..).symm

/-- A matrix multiplicative across paths (for use e.g. when
separating variables). -/
def Character (J : Mat) : Prop :=
  ∀ i z y v, J i (z, v) = J i (z, y) * J i ((z.1, y), v)

variable {J : Mat}

theorem Character.chain (h : Character J) :
    (M ⋄ N) * J = M * J ⋄ N * J := by
  apply mat_ext; intro i p
  simp only [Pi.mul_apply, chain_apply, vol_mul]
  exact integralZ_congr' fun y _ => by
    rw [h i p.1 y p.2, mul_mul_mul_comm]

theorem Character.chain_self (h : Character J) :
    M ⋄ J = L (row (M * rev J)) * J := by
  apply mat_ext
  intro i p
  change (M ⋄ J) i p = row (M * rev J) i p.1 * J i p
  simp only [row_apply, Pi.mul_apply, vol_mul, chain_apply]
  exact integralZ_congr' fun y _ => by
    rw [h i (p.1.1, y) p.1.2 p.2, mul_assoc]; rfl

theorem Character.weave (h : Character J) :
    weave M T J S P =
      M * J ⋄ T * (P * J ⋄ S) := by
  apply mat_ext; intro i p
  dsimp only [Backend.weave, chain_apply, Pi.mul_apply]
  refine integralZ_congr' fun y _ => ?_
  rw [mul_vol, mul_vol]
  refine integralZ_congr' fun z _ => ?_
  rw [h i p.1 y z]
  ac_rfl

/-! ## Normality and support -/

section
variable [HullTheory] [IntegrationTheory] [GenericTheory]

variable {A A₀ : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
variable {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
variable {Y Y₀ : Type} [Prices Y] [Reps Y Y₀]

theorem price_box (p : ℝ) : ∃ s : Set B, CompactZ s ∧ ∀ y, Price p y → y ∈ s := by
  refine ⟨_, (boxZ (Cart.const (-(mon (p-1)))) (Cart.const (mon (p-1)))).compact_set,
    fun y hy j => ?_⟩
  rw [Cart.coord_const, Cart.coord_const]
  exact Set.Icc_subset_uIcc (abs_le.mp
    (((Cart.price_iff.mp hy j).high (sub_lt_self p one_pos)).abs_lt_mon.le))

theorem normal_volume {F : FieldOn β Y → Prop}
    {T : FieldOn β Y → FieldOn β (A × B)}
    (h : NormalOn F T)
    (hs : ∀ p, ∃ q, ∀ f, F f → ∀ i x, Price p x →
      ∀ y, T f i (x, y) ≠ 0 → Price q y) :
    NormalOn F (fun f i x => ∫ᶻ y, T f i (x, y)) := by
  refine NormalOn.comp
    (normalOn_localIntegral (P := fun g => ∃ f, F f ∧ g = T f) volumeZ
      (by rintro _ ⟨f, hf, rfl⟩; exact h.good hf) ?_)
    h (fun f hf => ⟨_, hf, rfl⟩)
  intro i p
  obtain ⟨q, hq⟩ := hs p
  obtain ⟨s, hc, he⟩ := price_box (B := B) q
  refine ⟨s, hc, Set.subset_univ _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩ x hx y _ hn
  exact he _ (hq _ hf i x hx y hn)

theorem swap {f : K → K → KC} (hl : Lifts (Function.uncurry f))
    (d : ℝ) (hs : ∀ x y, f x y ≠ 0 → Price d x ∧ Price d y) :
    ∫ᶻ x, (∫ᶻ y, f x y) = ∫ᶻ y, (∫ᶻ x, f x y) := by
  refine integralZ_swap (hl.mono (Set.subset_univ _)) ?_
  rw [volumeZ_set, Set.univ_prod_univ]
  obtain ⟨s, hc, he⟩ := price_box (B := K × K) d
  exact ⟨s, hc, Set.subset_univ _, fun z _ hn => he _ (hs _ _ hn)⟩

end

/-- Banded matrix. -/
structure Band (p : ℝ) (M : Mat) : Prop where
  good : Good M
  bound {i z v} : M i (z, v) ≠ 0 → Price p (v-z.2)

variable [HullTheory] [IntegrationTheory] [GenericTheory]
variable {M N P S T f g} {p d : ℝ}

theorem normal_L : IsNormal L := normal_pull id fun _ => .fst .id

theorem normal_R : IsNormal R := normal_pull id fun _ =>
  .pair (.fst (.fst .id)) (.snd .id)

theorem normal_rev : IsNormal rev := normal_pull id fun _ =>
  .pair (.pair (.fst (.fst .id)) (.snd .id)) (.snd (.fst .id))

theorem good_L (hf : Good f) : Good (L f) := normal_L.good hf
theorem good_R (hf : Good f) : Good (R f) := normal_R.good hf
theorem good_rev (h : Good M) : Good (rev M) := normal_rev.good h

theorem Band.mono (h : Band p M) (l : d ≤ p) : Band d M :=
  ⟨h.good, fun hn => (h.bound hn).mono l⟩

theorem Band.rev (h : Band p M) : Band p (rev M) where
  good := good_rev h.good
  bound hn := (h.bound hn).sub_symm

theorem Band.target (h : Band p M) {i z v} (hz : Price d z.2)
    (hp : d ≤ p) (hn : M i (z, v) ≠ 0) : Price d v := by
  simpa only [sub_add_cancel] using ((h.bound hn).mono hp).add hz

theorem Band.source (h : Band p M) {i z v} (hv : Price d v)
    (hp : d ≤ p) (hn : M i (z, v) ≠ 0) : Price d z.2 :=
  h.rev.target (i := i) (z := (z.1, v)) hv hp hn

theorem Band.mul (h : Band p M) (g : Good N) : Band p (M * N) :=
  ⟨(normal_mul h.good).good g, fun hn => h.bound (left_ne_zero_of_mul hn)⟩

theorem Band.mul' (h : Band p M) (g : Good N) : Band p (N * M) :=
  mul_comm M N ▸ h.mul g

theorem stable_band (p : ℝ) : Stable (Band p) := by
  let I := {z : β × PairPt // ¬Price p (z.2.2-z.2.1.2)}
  refine (stable_good.forall_of_and (fun z : I => stable_zeroAt z.1.1 z.1.2)).congr fun M =>
    ⟨fun ⟨h, k⟩ => ⟨h, ?_⟩, fun h => ⟨h.good, fun z => ?_⟩⟩
  · intro i z v hn; by_contra he; exact hn (k ⟨(i, (z, v)), he⟩)
  · by_contra hn; exact z.2 (h.bound hn)

theorem normal_row (p : ℝ) : NormalOn (Band p) row :=
  normal_volume (isNormal_id.on (stable_band p))
    fun _ => ⟨_, fun _ h _ _ hz _ => h.target (hz.snd.mono (min_le_right ..)) (min_le_left ..)⟩

theorem Band.chain_left (h : Band p M) : IsNormal (chain M) := by
  have g : Good (fun i (z : PairPt × K) => M i (z.1.1, z.2)) :=
    fun i => .post (.pair (.fst (.fst .id)) (.snd .id)) (h.good i)
  exact normal_volume (IsNormal.seq (normal_mul g)
    (normal_pull id fun _ => .pair (.pair (.fst (.fst (.fst .id))) (.snd .id)) (.snd (.fst .id))))
    fun r => ⟨min p r, fun _ _ _ _ hz _ hn =>
      h.target (hz.fst.snd.mono (min_le_right ..)) (min_le_left ..) (left_ne_zero_of_mul hn)⟩

theorem Band.chain_right (h : Band p N) : IsNormal (fun M => M ⋄ N) :=
  (normal_rev.seq (IsNormal.seq h.rev.chain_left normal_rev)).congr fun _ _ =>
    (rev_chain ..)

theorem witness {u : K → KC} (h : integralZ volumeZ u ≠ 0) :
    ∃ x, u x ≠ 0 := by
  by_contra! h'
  exact h ((integralZ_congr' fun _ _ => h' _).trans (integralZ_zero _))

theorem chain_witness {i z v} (h : (M ⋄ N) i (z, v) ≠ 0) :
    ∃ x, M i (z, x) ≠ 0 ∧ N i ((z.1, x), v) ≠ 0 := by
  obtain ⟨x, hx⟩ := witness h
  exact ⟨x, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩

theorem chain_assoc (m : Band p M) (n : Good N) (a : Band d P) :
    (M ⋄ N) ⋄ P = M ⋄ (N ⋄ P) := by
  apply mat_ext; intro i z
  simp only [chain_apply, vol_mul, mul_vol, mul_assoc]
  obtain ⟨t, ht⟩ := exists_price z
  refine swap (.mul (.post (.pair (.const _) (.snd .id)) (m.good i))
    (.mul (.post (.pair (.pair (.const _) (.snd .id)) (.fst .id)) (n i))
      (.post (.pair (.pair (.const _) (.fst .id)) (.const _)) (a.good i))))
    (min (min p d) t) fun x y hn => ?_
  have h := ht.mono (min_le_right (min p d) _)
  exact ⟨a.source h.snd ((min_le_left ..).trans (min_le_right ..))
    (right_ne_zero_of_mul (right_ne_zero_of_mul hn)),
    m.target h.fst.snd ((min_le_left ..).trans (min_le_left ..)) (left_ne_zero_of_mul hn)⟩

/-! ## Weaving -/

namespace Weave

abbrev Entry := PairPt × K × K
abbrev W := FieldOn β Entry

def m (M : Mat) : W := fun i z => M i (z.1.1, z.2.1)
def t (T : Mat) : W := fun i z => T i ((z.1.1.1, z.2.1), z.1.2)
def n (N : Mat) : W := fun i z => N i (z.1.1, z.2.2)
def s (S : Mat) : W := fun i z => S i ((z.1.1.1, z.2.2), z.1.2)
def cross (P : Mat) : W := fun i z => P i ((z.1.1.1, z.2.1), z.2.2)
def cloth (M T N S P : Mat) : W := (m M * t T) * (n N * s S) * cross P

theorem good_m (h : Good M) : Good (m M) :=
  by
    unfold m
    exact fun i => .post (.pair (.fst (.fst .id)) (.fst (.snd .id))) (h i)

theorem good_t (h : Good T) : Good (t T) :=
  by
    unfold t
    exact fun i => .post (.pair (.pair (.fst (.fst (.fst .id))) (.fst (.snd .id)))
      (.snd (.fst .id))) (h i)

theorem normal_n : IsNormal n :=
  normal_pull id fun _ => .pair (.fst (.fst .id)) (.snd (.snd .id))

theorem good_s (h : Good S) : Good (s S) :=
  by
    unfold s
    exact fun i => .post (.pair (.pair (.fst (.fst (.fst .id))) (.snd (.snd .id)))
      (.snd (.fst .id))) (h i)

theorem normal_cross : IsNormal cross :=
  normal_pull id fun _ => .pair (.pair (.fst (.fst (.fst .id))) (.fst (.snd .id))) (.snd (.snd .id))

theorem cloth_p (a : Good M) (b : Good T) (c : Good N) (d : Good S) :
    IsNormal (cloth M T N S) :=
  normal_cross.then (normal_mul fun i =>
    ((good_m a i).mul (good_t b i)).mul ((normal_n.good c i).mul (good_s d i)))

theorem cloth_n (a : Good M) (b : Good T) (d : Good S) (e : Good P) :
    IsNormal (fun N => cloth M T N S P) :=
  ((normal_n.then (normal_mul' (good_s d))).then
    (normal_mul fun i => (good_m a i).mul (good_t b i))).then
    (normal_mul' (normal_cross.good e))

theorem bound (a : Band p M) (b : Band d S)
    {i z xy} {q} (hz : Price q z) (hn : cloth M T N S P i (z, xy) ≠ 0) :
    Price (min (min p d) q) xy := by
  have h := hz.mono (min_le_right (min p d) _)
  have hM : M i (z.1, xy.1) ≠ 0 := left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have hS : S i ((z.1.1, xy.2), z.2) ≠ 0 := right_ne_zero_of_mul
    (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
  exact ⟨a.target h.fst.snd ((min_le_left ..).trans (min_le_left ..)) hM,
    b.source h.snd ((min_le_left ..).trans (min_le_right ..)) hS⟩

theorem normal (a : Band p M) (b : Band d S)
    (n c : Mat → Mat)
    (h : IsNormal (fun F => cloth M T (n F) S (c F))) :
    IsNormal (fun F => weave M T (n F) S (c F)) := by
  refine (normal_volume h (fun _ => ⟨_, fun _ _ _ _ hz _ => bound a b hz⟩)).congr
    fun F hf => mat_ext fun i z => volumeZ_prod ?_
  obtain ⟨q, hq⟩ := exists_price z
  exact LiftsOn.integrable_volumeZ (.post (.pair (.const _) .id) (h.good hf i))
    ⟨_, fun _ => bound a b hq⟩

end Weave

theorem normal_weave (m : Band p M) (t : Good T) (n : Good N) (s : Band d S) :
    IsNormal (weave M T N S) :=
  Weave.normal m s (fun _ => N) id (Weave.cloth_p m.good t n s.good)

theorem normal_weave_right (m : Band p M) (t : Good T) (s : Band d S) (c : Good P) :
    IsNormal (fun N => weave M T N S P) :=
  Weave.normal m s id (fun _ => P) (Weave.cloth_n m.good t s.good c)

theorem weave_flip (m : Band p M) (t : Good T) (n : Good N) (s : Band d S) (c : Good P) :
    weave M T N S P = weave N S M T (rev P) := by
  apply mat_ext; intro i z
  let F := Weave.cloth M T N S P
  have hl := (Weave.cloth_p m.good t n s.good).good c i
  obtain ⟨q, hq⟩ := exists_price z
  refine (swap (f := fun x y => F i (z, x, y))
    (.post (f := fun w => (z, w)) (.pair (.const z) .id) hl) _
    (fun x y hn => Weave.bound m s hq hn)).trans ?_
  exact integralZ_congr' fun _ _ => integralZ_congr' fun _ _ =>
    by rw [mul_comm (N _ _ * _)]; rfl

end

/-! ## Elementary kernels

The rest of this file is about the basic matrix factors we'll
use: conormal kernels as in ADS bchirp. There's a saturation
scale. Above that length our paths will track signed annuli
(shells), while inside we're prepared to use Taylor expansions
pretty freely. We'll work with *logarithmic* shells (defined by
price), and let the synthesis theorem `Hull.SepTheory` be a
black box for the actual partitioning. We do it using literal
dyadic scales for the real movements in the problem.
-/

section
open ZoomCalc Hull Context

variable [Zoom] [Context]

/-- Price of a saturated gap. -/
def A : ℝ := b - (h+c)/2

/-- Width as a function of price of a gap.

For unsaturated (`p < A`) gaps, this is the width allowed by
the outgoing edges in the problem, while for smaller gaps
we'll be able to pay for more using regularity and speed tests.
-/
def w (p : ℝ) := p + if p < A then h else h+c

variable {p t : ℝ}

theorem hc : c ≤ h :=
  (le_add_of_nonneg_left setup.u_nonneg).trans setup.ub

theorem h_nn : 0 ≤ h := setup.c_nonneg.trans hc
theorem U_le : q.U ≤ h :=
  (le_add_of_nonneg_right setup.c_nonneg).trans setup.ub

theorem w_lo (p : ℝ) : p + h ≤ w p :=
  add_le_add le_rfl (by split; exact le_rfl; exact le_add_of_nonneg_right setup.c_nonneg)

theorem self_le_w (p : ℝ) : p ≤ w p :=
  (le_add_of_nonneg_right h_nn).trans (w_lo p)

theorem w_hi (p : ℝ) : w p ≤ p + (h+c) :=
  add_le_add le_rfl (by split; exact le_add_of_nonneg_right setup.c_nonneg; exact le_rfl)

theorem w_far (hp : p < A) : w p = p+h := by rw [w, ite_eq_left hp]
theorem w_tiny (hp : A ≤ p) : w p = p+(h+c) := by rw [w, ite_eq_right hp.not_gt]

theorem w_mono : Monotone w := by
  intro p t le
  rcases lt_or_ge t A with ht|ht
  · rw [w_far ht, w_far (le.trans_lt ht)]
    exact add_le_add le le_rfl
  · rw [w_tiny ht]
    exact (w_hi _).trans (add_le_add le le_rfl)

/-- Arrow for a movement. -/
structure Lane where
  p : ℝ
  s : Side

variable {D E : Lane} {x y : K}

def Lane.rev (D : Lane) : Lane := ⟨D.p, -D.s⟩

/-- Gap falls in the shell of a lane. Below the saturation length
we just use a disc and ignore the sign. -/
structure Fits (D : Lane) (y : K) : Prop where
  price : Price D.p y
  low : D.p < A → Low D.p y
  sign : D.p < A → 0 < D.s.sign * y

theorem Fits.rev (hy : Fits D y) : Fits D.rev (-y) :=
  ⟨hy.price.neg, fun far => (hy.low far).neg, fun far => by
    simp only [Lane.rev, Side.sign_neg, neg_mul_neg]
    exact hy.sign far⟩

theorem side_eq {s u : Side} (a : 0 < s.sign * y) (b : 0 < u.sign * y) : s = u := by
  cases s <;> cases u
  · rfl
  · rw [Side.sign_plus, one_mul] at a
    rw [Side.sign_minus, neg_one_mul, neg_pos] at b
    exact (a.not_ge b.le).elim
  · rw [Side.sign_minus, neg_one_mul, neg_pos] at a
    rw [Side.sign_plus, one_mul] at b
    exact (a.not_ge b.le).elim
  · rfl

theorem side_opp {s u : Side} (h : s ≠ u) : -s = u := by
  cases s <;> cases u
  · exact (h rfl).elim
  · rfl
  · rfl
  · exact (h rfl).elim

theorem Fits.add (a : Fits D x) (b : High D.p y) : Fits D (x+y) :=
  ⟨a.price.add b.price, fun far => (a.low far).add b, fun far => by
    have e : |D.s.sign * y| < |D.s.sign * x| :=
      by simpa only [abs_mul, Side.abs_sign, one_mul] using b.abs_lt (a.low far)
    rw [abs_of_pos (a.sign far)] at e
    rw [mul_add, add_comm]
    exact neg_lt_iff_pos_add.mp (abs_lt.mp e).1⟩

theorem fits_tiny (hp : A ≤ D.p) (hx : Price D.p x) : Fits D x :=
  ⟨hx, fun a => (hp.not_gt a).elim, fun a => (hp.not_gt a).elim⟩

/-- If a gap is bounded by price `t`, its lane can't be any wider. -/
theorem Fits.le (a : Fits D x) (hx : Price t x) (ht : t ≤ A) : t ≤ D.p :=
  le_of_not_gt fun bad => (hx.le (a.low (bad.trans_le ht))).not_gt bad

/-! ### Signature gap -/

/-- Soft kernels use only slope. -/
inductive Mode | soft | hard

open Mode

abbrev Gap := K × K

def loc (m : Mode) (i : β) (z : Point) : Gap :=
  (z.2, match m with | soft => 0 | hard => q.g i z)

def deltaG (m : Mode) (i : β) (z : PairPt) : Gap :=
  loc m i (z.1.1, z.2) - loc m i z.1

def kernelG (m : Mode) (χ : Gap → KC) : Mat :=
  fun i z => χ (deltaG m i z)

variable {m : Mode} {M N J : Mat} {χ : Gap → KC}

theorem deltaG_fst : ∀ (m : Mode) i z, (deltaG m i z).1 = z.2 - z.1.2 :=
  fun _ _ _ => rfl

theorem deltaG_soft (i z) : deltaG soft i z = (z.2-z.1.2, 0) :=
  Prod.ext rfl (sub_self _)

def FromKernel (m : Mode) (p : ℝ) (fits : K → Prop) (M : Mat) : Prop :=
  ∃ χ, UniformZ (w p) χ ∧ (∀ z : Gap, χ z ≠ 0 → fits z.1) ∧ M = kernelG m χ

abbrev Shaped (m : Mode) (p : ℝ) := FromKernel m p (fun _ => True)

/-- Kernel supported in a given shell, represented by a shape with that support. -/
abbrev Shell (m : Mode) (D : Lane) := FromKernel m D.p (Fits D)

/-- Kernel supported in a given disc, represented by a shape with that support. -/
abbrev Ball (m : Mode) (p : ℝ) := FromKernel m p (Price p)

theorem uniform_g (i) : UniformZ r (q.g i) :=
  by simpa only [KC.ofK_re] using (setup.width setup.down.zero setup.ret_g i).re

theorem uniform_loc (m i) : UniformZ r (loc m i) := by
  cases m
  · exact .pair (.snd .id) (.const 0)
  · exact .pair (.snd .id) (uniform_g i)

theorem lifts_deltaG (m i) : Lifts (deltaG m i) :=
  (show Lifts (fun z : PairPt => loc m i (z.1.1, z.2) - loc m i z.1) from
    .sub (.post (.pair (.fst (.fst .id)) (.snd .id)) (uniform_loc m i).lifts)
      (.post (.fst .id) (uniform_loc m i).lifts))

namespace FromKernel

variable {F G : K → Prop}

theorem good (h : FromKernel m p F M) : Good M := by
  obtain ⟨χ, a, _, rfl⟩ := h
  exact fun i => (lifts_deltaG _ _).post a.lifts

theorem support (h : FromKernel m p F M) {i z v} (hn : M i (z, v) ≠ 0) : F (v-z.2) := by
  obtain ⟨χ, _, s, rfl⟩ := h
  exact s (deltaG m i (z, v)) hn

theorem enlarge (h : FromKernel m p F M) (hs : ∀ y, F y → G y) : FromKernel m p G M := by
  obtain ⟨χ, a, b, e⟩ := h
  exact ⟨χ, a, fun z hn => hs _ (b z hn), e⟩

theorem shaped (h : FromKernel m p F M) : Shaped m p M :=
  h.enlarge (fun _ _ => trivial)

theorem mono (h : FromKernel m p F M) (le : p ≤ t) : FromKernel m t F M := by
  obtain ⟨χ, a, b, e⟩ := h
  exact ⟨χ, a.mono' (w_mono le), b, e⟩

theorem fold (h : FromKernel m p F M) (g : Shaped m p N) :
    FromKernel m p F (M * N) := by
  obtain ⟨χ, a, b, rfl⟩ := h
  obtain ⟨ψ, c, _, rfl⟩ := g
  exact ⟨_, a.mul' c, fun z hn => b _ (left_ne_zero_of_mul hn), rfl⟩

theorem reverse (h : FromKernel m p F M) (hs : ∀ y, F (-y) → G y) :
    FromKernel m p G (rev M) := by
  obtain ⟨χ, a, b, rfl⟩ := h
  refine ⟨fun z => χ (-z), a.comp (.neg' .id) ?_, fun z hn => hs _ (b (-z) hn), ?_⟩
  · intro x y hy
    rw [mem_disc, neg_sub_neg, ← neg_sub]
    exact (mem_disc.mp hy).neg
  · exact mat_ext fun i z => congrArg χ (neg_sub ..).symm

theorem castMode (m : Mode) (h : FromKernel soft p F M) : FromKernel m p F M := by
  obtain ⟨χ, a, b, rfl⟩ := h
  refine ⟨fun z => χ (z.1, 0), a.comp (.pair (.fst .id) (.const _)) ?_,
    fun z hn => b (_, 0) hn, ?_⟩
  · intro x y hy
    exact High.pair (mem_disc.mp hy).fst (by rw [sub_self]; exact .zero)
  · exact mat_ext fun i z => congrArg χ (deltaG_soft i z)

theorem promote (h : FromKernel m p F M) : FromKernel hard p F M := by
  cases m
  · exact h.castMode _
  · exact h

end FromKernel

theorem Ball.band (h : Ball m p M) : Band p M := ⟨h.good, fun hn => h.support hn⟩

theorem Ball.rev (h : Ball m p M) : Ball m p (rev M) :=
  h.reverse fun _ g => by simpa only [neg_neg] using g.neg

theorem Ball.shell (h : Ball m D.p M) (hp : A ≤ D.p) : Shell m D M :=
  h.enlarge fun _ hy => fits_tiny hp hy

theorem Shell.ball (h : Shell m D M) : Ball m D.p M :=
  h.enlarge fun _ g => g.price

theorem Shell.band (h : Shell m D M) : Band D.p M := h.ball.band

theorem Shell.rev (h : Shell m D M) : Shell m D.rev (rev M) :=
  h.reverse fun _ g => by simpa only [neg_neg] using g.rev

structure Modulation (m : Mode) (p : ℝ) (J : Mat) : Prop where
  shaped : Shaped m p J
  char : Character J

theorem Modulation.rev (j : Modulation m p J) : Modulation m p (rev J) where
  shaped := j.shaped.reverse (fun _ _ => trivial)
  char i z y v := (j.char i (z.1, v) y z.2).trans (mul_comm ..)

theorem Modulation.promote (j : Modulation m p J) : Modulation hard p J :=
  ⟨j.shaped.promote, j.char⟩

theorem Modulation.mono (j : Modulation m p J) (le : p ≤ t) : Modulation m t J :=
  ⟨j.shaped.mono le, j.char⟩

/-! ### Filling an extra edge

We repeat the dyadic partition argument many times. We put it
in the form "the matrix of ones lies in a certain hull":
one may insert an extra edge, at the cost of a proof of normality
to then go into that hull.
-/

theorem of_mat_eq {P : Mat → Prop} (h : P M)
    (e : ∀ i z, M i z = N i z) : P N := mat_ext e ▸ h

theorem of_vec_eq {P : Vec → Prop} {f g} (h : P f)
    (e : ∀ i z, f i z = g i z) : P g := vec_ext e ▸ h

theorem dyad_scale {e : K} (he : ExactPrice p e)
    {χ : K → KC} (hc : UniformZ 0 χ) :
    UniformZ (w p) (fun z : Gap => χ (z.1 / e)) := by
  apply UniformZ.mono' _ (self_le_w p)
  simp only [div_eq_mul_inv]
  refine hc.comp (.mul' (.fst .id) (.const _)) ?_
  intro x y hy
  rw [mem_disc, ← sub_mul]
  exact (((mem_disc.mp hy).fst.mul_price he.inv.price).mono (by rw [add_neg_cancel]))

theorem exact_ring {e y : K} (he : ExactPrice p e)
    (lo : 1/2 ≤ |y/e|) (hi : |y/e| ≤ 2) : ExactPrice p y := by
  have h1 : Price 0 (y/e) := (Price.ofNat 2).of_abs_le (hi.trans (le_abs_self _))
  have h2 : Low 0 (y/e) := by
    intro hv
    have v := (Price.ofNat 2).mul_high hv.abs
    rw [zero_add] at v
    have z : 2 * |y/e| < 1 := (le_abs_self _).trans_lt
      ((v.abs_lt ExactPrice.one.low).trans_eq abs_one)
    exact z.not_ge ((div_le_iff₀' zero_lt_two).mp lo)
  simpa only [zero_add, div_mul_cancel₀ _ he.ne_zero] using
    (show ExactPrice 0 (y/e) from ⟨h1, h2⟩).mul he

variable [HullTheory] [SepTheory] [ElemTheory]

/-- Use literal dyadic caps. -/
def cap (χ : K → KC) (e : K) : Mat := fun _ z => χ ((z.2-z.1.2)/e)

theorem cap_ring {χ} (hc : Ringlet χ) {e} (he : ExactPrice p e) :
    ∃ s, Shell soft ⟨p, s⟩ (cap χ e) ∧
      ∀ i z v, cap χ e i (z, v) ≠ 0 → ExactPrice p (v-z.2) := by
  obtain ⟨s, hs⟩ : ∃ s : Side, 0 < s.sign * e := by
    rcases lt_or_gt_of_ne he.ne_zero with g|g
    · exact ⟨.minus, by rwa [Side.sign_minus, neg_one_mul, neg_pos]⟩
    · exact ⟨.plus, by rwa [Side.sign_plus, one_mul]⟩
  have h (y) (hy : χ (y/e) ≠ 0) : ExactPrice p y ∧ 0 < s.sign * y := by
    obtain ⟨lo, hi⟩ := hc.support hy
    have pos : 0 < y/e := (by positivity : (0:K) < 1/2).trans_le lo
    refine ⟨exact_ring he (lo.trans (le_abs_self _)) (by
      rw [abs_of_pos pos]; exact hi.trans one_le_two), ?_⟩
    have z := mul_pos hs pos
    rw [mul_assoc, mul_comm e, div_mul_cancel₀ _ he.ne_zero] at z
    exact z
  exact ⟨s, ⟨_, dyad_scale he hc.uniform,
    fun z hz => ⟨(h _ hz).1.price, fun _ => (h _ hz).1.low, fun _ => (h _ hz).2⟩, rfl⟩,
    fun _ _ _ hn => (h _ hn).1⟩

theorem cap_disk {e} (he : ExactPrice p e) : Ball soft p (cap Hull.disk e) := by
  refine ⟨_, dyad_scale he Hull.uniform_disk, fun z hn => he.price.of_abs_le ?_, rfl⟩
  by_contra! hlo
  apply hn
  exact disk_zero (by
    rw [abs_div, le_div_iff₀ (abs_pos.mpr he.ne_zero), one_mul]
    exact hlo.le)

/-- Exact dyadic filling criterion. -/
theorem fill_disk {P} (s : Stable P) (p : ℝ)
    (h1 : P (cap Hull.disk (mon p)))
    (h2 : ∀ {χ e t}, Ringlet χ → ExactPrice t e → t ≤ p → P (cap χ e)) :
    P (1 : Mat) := by
  let g (_ : β) (z : PairPt) := z.2-z.1.2
  have h := s.dyad_disk (f := fun _ _ => 1) (g := g)
    (fun _ => .const _) (fun _ => .sub (.snd .id) (.snd (.fst .id))) (mon_pos p)
  simp only [one_mul] at h
  refine of_mat_eq (s.add (h (fun e he χ hc => ?_)) h1)
    (fun _ _ => sub_add_cancel ..)
  have l : Low p e := fun z => z.abs_lt_mon.not_ge he
  obtain ⟨t, et⟩ := exists_exact l.ne_zero
  exact h2 hc et (et.price.le l)

theorem fill : Hull (fun M => ∃ D : Lane, D.p ≤ A ∧ Shell soft D M) 1 := by
  apply fill_disk Hull.stable A
  · have d := cap_disk (ExactPrice.mon A)
    exact Hull.mem ⟨⟨A, .plus⟩, le_rfl, d.shell le_rfl⟩ d.good
  · intro χ e t hc he le
    obtain ⟨s, S, _⟩ := cap_ring hc he
    exact Hull.mem ⟨_, le, S⟩ S.good

variable [IntegrationTheory] [GenericTheory]

/-- A banded matrix is compatible with inserting
a kernel as narrow as that band at no cost. -/
theorem Band.fill (b : Band p M) :
    Hull (fun W => ∃ N, Ball soft p N ∧ W = M * N) M := by
  let P W := ∃ N, Ball soft p N ∧ W = M * N
  have aux {N} (B : Ball soft p N) : Hull P (M*N) :=
    Hull.mem ⟨_, B, rfl⟩ (b.mul B.good).good
  suffices Good (1 : Mat) ∧ Hull P (M * 1) by rw [mul_one] at this; exact this.2
  refine fill_disk (stable_good.comap Hull.stable (normal_mul b.good)) p
    ⟨(cap_disk (ExactPrice.mon p)).good, aux (cap_disk (ExactPrice.mon p))⟩ ?_
  intro χ e t hc he le
  obtain ⟨s, S, h⟩ := cap_ring hc he
  refine ⟨S.good, ?_⟩
  rcases le.eq_or_lt with rfl|lt
  · exact aux S.ball
  refine of_mat_eq Hull.zero fun i z => Eq.symm ?_
  by_contra hn
  exact (b.bound (left_ne_zero_of_mul hn) |>.le
    (h i _ _ (right_ne_zero_of_mul hn)).low).not_gt lt

/-! ### Separating a kernel -/

theorem separate (sh : Shaped m p M) : Hull (Modulation m p) M := by
  obtain ⟨χ, a, _, rfl⟩ := sh
  refine Hull.stable.separate_one (lifts_deltaG m) a fun ξ hξ => ?_
  let J := kernelG m (fun z => KC.phase (pairZ ξ z))
  have d : Shaped m p J := by
    refine ⟨_, UniformZ.phase.comp (.linear' .id (pairZLinear ξ)) ?_, fun _ _ => trivial, rfl⟩
    intro x y hy
    rw [mem_disc, ← map_sub]
    exact (hξ.pairZ_high (mem_disc.mp hy)).mono (by rw [neg_add_cancel])
  refine Hull.mem ⟨d, fun i z y v => ?_⟩ d.good
  simp only [deltaG]
  rw [← KC.phase_add, ← pairZ_add_right, add_comm, sub_add_sub_cancel]

/-! ### Rotating a kernel in a matrix product

Consider `M ⋄ N`, with `N` a kernel, wider or comparable.
Rotate that kernel into the shape of an outside edge by
splitting it by separation of variables. A modulation attaches
to `M` and we just need to integrate that against it.
-/

/-- Condition for adding a decoration on the right when in a given shell:
it should be one everywhere it could matter. -/
def Covers (M N : Mat) (f : Vec) (D : Lane) (g : Vec) : Prop :=
  ∀ i z x v, M i (z, x) ≠ 0 → N i ((z.1, x), v) ≠ 0 → f i (z.1, v) ≠ 0 →
    Fits D (v-z.2) → g i (z.1, v) = 1

/-- Rotation (with an optional covering on the right).
To get `(M ⋄ N) * R f`, it suffices to have:

* `M` modulated (at the width of `N`) and integrated out,
* times a new shell kernel (same mode, at least as narrow),
* times `f` at the right, with optional covering.
-/
theorem rotate {P} (s : Stable P)
    (mM : Band p M) (mN : Ball m p N) (hp : p ≤ A)
    {f} (hf : Good f)
    (h : ∀ D : Lane, p ≤ D.p → D.p ≤ A →
      ∀ i z x v, M i (z, x) ≠ 0 → N i ((z.1, x), v) ≠ 0 → Fits D (v-z.2) →
      ∃ g, Covers M N f D g ∧ Good g ∧
      ∀ J K, Modulation m p J → Shell m D K →
        P (L (row (M * J)) * K * R (g * f))) :
    P ((M ⋄ N) * R f) := by
  have mn := mM.chain_left.good mN.good
  rw [← mul_one (M ⋄ N)]
  refine fill.mapElim s ((normal_mul mn).then (normal_mul' (good_R hf))) ?_
  rintro K ⟨D, small, sh⟩ good
  by_cases nz : (M ⋄ N) * K * R f = 0
  · rw [nz]; exact s.zero
  obtain ⟨i, z, v, non⟩ : ∃ i z v, ((M ⋄ N) * K * R f) i (z, v) ≠ 0 := by
    by_contra! hn; exact nz (mat_ext fun _ _ => hn _ _ _)
  have a := left_ne_zero_of_mul non
  obtain ⟨x, h1, h2⟩ := chain_witness (left_ne_zero_of_mul a)
  have fit := sh.support (right_ne_zero_of_mul a)
  have le : p ≤ D.p := by
    have b := (mN.support h2).add (mM.bound h1)
    change Price p (v-x + (x-z.2)) at b
    rw [sub_add_sub_cancel] at b
    exact fit.le b hp
  obtain ⟨g, c, hg, get⟩ := h D le small _ _ _ _ h1 h2 fit
  have e : (M ⋄ N) * K * R f = (M ⋄ N) * K * R (g*f) := by
    apply mat_ext
    rintro i ⟨z, v⟩
    rw [mul_comm g, R_mul, ← mul_assoc]
    dsimp only [Pi.mul_apply]
    by_cases non : (M ⋄ N) i (z, v) * K i (z, v) * R f i (z, v) = 0
    · rw [non, zero_mul]
    have a := left_ne_zero_of_mul non
    obtain ⟨x, h1, h2⟩ := chain_witness (left_ne_zero_of_mul a)
    rw [show R g i (z, v) = 1 from c i z x v h1 h2 (right_ne_zero_of_mul non)
      (sh.support (right_ne_zero_of_mul a)), mul_one]
  rw [e]
  have t := good_R ((normal_mul hg).good hf)
  refine (separate mN.shaped).mapElim s
    ((mM.chain_left.then (normal_mul' good)).then (normal_mul' t)) fun J j _ => ?_
  rw [j.char.chain_self, mul_assoc _ J K, mul_comm J K]
  exact get _ _ j.rev ((sh.castMode m).fold (j.shaped.mono le))

theorem rotate_plain {P} (s : Stable P)
    (mM : Band p M) (mN : Ball m p N) (hp : p ≤ A)
    (h : ∀ D : Lane, p ≤ D.p → D.p ≤ A →
      ∀ J K, Modulation m p J → Shell m D K → P (L (row (M * J)) * K)) :
    P (M ⋄ N) := by
  rw [← mul_one (M ⋄ N), ← R_one]
  refine rotate s mM mN hp (fun _ => .const _) fun D le small _ _ _ _ _ _ _ =>
    ⟨1, fun _ _ _ _ _ _ _ _ => rfl, fun _ => .const _, ?_⟩
  simpa only [mul_one, R_one] using h D le small

/-- Crossing two edges going out in the same direction.
We'll fill all shells for the edge between their endpoints.
Whichever way *that* edge points, we can order the endpoints
so it points the same way as the original edges.
-/

def Aligned (m : Mode) (D : Lane) (T S : Mat) (P : Mat → Prop) :=
  ∀ E : Lane, E.s = D.s → ∀ M K,
    Shell m D M → Shell m E K → P (M ⋄ T * (K ⋄ S))

variable {T S : Mat}

theorem weave_aligned {P} (s : Stable P) (hD : D.p ≤ A)
    (sM : Shell m D M) (sN : Shell m D N)
    (tT : Good T) (tS : Band p S)
    (a : Aligned m D T S P)
    (side : E.s = D.s) {K} (k : Shell m E K) :
    P (weave M T N S K) := by
  by_cases le : D.p ≤ E.p
  · refine (separate sN.shaped).mapElim s
      (normal_weave_right sM.band tT tS k.good) fun J j _ => ?_
    rw [j.char.weave]
    exact a E side _ _ (sM.fold j.shaped) (k.fold (j.shaped.mono le))
  refine of_mat_eq s.zero ?_
  intro i z
  symm
  by_contra non
  obtain ⟨x, q⟩ := witness non
  obtain ⟨y, w⟩ := witness q
  have r := left_ne_zero_of_mul w
  have hx := (sM.support (left_ne_zero_of_mul (left_ne_zero_of_mul r))).price
  have hy := (sN.support (left_ne_zero_of_mul (right_ne_zero_of_mul r))).price
  have b := hy.add hx.sub_symm
  rw [sub_add_sub_cancel] at b
  exact le ((k.support (right_ne_zero_of_mul w)).le b hD)

theorem cross {P} (s : Stable P) (hD : D.p ≤ A)
    (sM : Shell m D M) (sN : Shell m D N)
    (tT : Band t T) (tS : Band p S)
    (a : Aligned m D T S P)
    (a' : Aligned m D S T P) :
    P ((M ⋄ T) * (N ⋄ S)) := by
  rw [← weave_one]
  refine fill.mapElim s (normal_weave sM.band tT.good sN.good tS) ?_
  rintro K ⟨E, _, k⟩ good
  by_cases side : E.s = D.s
  · exact weave_aligned s hD sM sN tT.good tS a side (k.castMode m)
  rw [weave_flip sM.band tT.good sN.good tS good]
  exact weave_aligned s hD sN sM tS.good tT a'
    (show E.rev.s = _ from side_opp side) (k.rev.castMode m)

end

/-!
# Kernel matrix regularity

Internal to the proof of the theorem of `K.Pair`.

* We give the analyticity properties of elementary kernels.
* The one-point class in the problem is conveniently extended
  to be graded over the whole degree monoid.
* This class absorbs certain kernel actions; we use dyadics
  to switch formulations.
* The speed tests let us use kernel edges freely around the
  saturation scale. We do calculations there via Taylor
  expansion (`Cusp`).
-/

open ZoomCalc Hull

variable [Zoom]
open Context
variable [Context]
variable [HullTheory] [SepTheory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]
open Mode

variable {p t : ℝ} {M N : Mat} {m : Mode} {D : Lane}

/-- Width used e.g. for the totalization of the one-point class. -/
def P := r + (h+c)

/-- The width of a saturated path. -/
def Sat := w A

/-- The width of a path whose first edge is unsaturated. -/
def Far := A+h

theorem r_le : r ≤ P :=
  le_add_of_nonneg_right (add_nonneg h_nn setup.c_nonneg)

theorem P_lt : P < A := by
  unfold P A
  linarith only [setup.sep, h_nn, setup.c_nonneg]

theorem P_far : P ≤ Far :=
  P_lt.le.trans (le_add_of_nonneg_right h_nn)

theorem far_sat : Far ≤ Sat := w_lo _

theorem sat_eq : Sat = A+(h+c) := w_tiny le_rfl

/-! ## Moving both ends of a kernel

A kernel has two costs. There's a common width `P` for when
both ends move; in addition we need that the *gap* in slope
move with width appropriate for the shape.

We use arcs to express these conditions. Then in a path, moving
the two endpoints, we can shift the intermediate variables so as
to put the extra cost at just one edge.
-/

def gapS (z : PairPt) := z.2-z.1.2

def Smooth (t : ℝ) (M : Mat) : Prop :=
  ∀ i ⦃z⦄ {a : K → PairPt}, Arc a → Set.MapsTo a delta (disc P z) →
    (∀ τ ∈ delta, High t (gapS (a τ) - gapS z)) →
    Arc (fun τ => M i (a τ))

theorem Smooth.mul (hm : Smooth t M) (hn : Smooth t N) :
    Smooth t (M * N) :=
  fun i _ _ a d g => (hm i a d g).mul (hn i a d g)

theorem Smooth.hol (hm : Smooth t M) (pw : P ≤ p) (tw : t ≤ p) (i z) :
    Hol (M i) (disc p z) := by
  intro a ha hd
  refine hm i (z := z) ha (fun τ hτ => (mem_disc.mp (hd hτ)).mono pw) ?_
  intro τ hτ
  have high := (mem_disc.mp (hd hτ)).mono tw
  rw [gapS, gapS, sub_sub_sub_comm]
  exact high.snd.sub high.fst.snd

theorem deltaG_price (m i) {z} (hg : Price p (gapS z)) :
    Price p (deltaG m i z) := by
  cases m with
  | soft =>
    rw [deltaG_soft]
    exact ⟨hg, .zero⟩
  | hard =>
    rcases z with ⟨⟨x, y⟩, v⟩
    refine ⟨hg, show Price _ (q.ray i x v - q.ray i x y) from ?_⟩
    by_cases h : v = y
    · rw [h, sub_self]; exact .zero
    have e := (setup.secant i x v y).mul (show Price p (v-y) from hg)
    rwa [zero_add, div_mul_cancel₀ _ (sub_ne_zero.mpr h)] at e

theorem arc_deltaG (m i) {z} {a : K → PairPt}
    (ha : Arc a) (hd : Set.MapsTo a delta (disc r z)) :
    Arc (fun τ => deltaG m i (a τ)) := by
  unfold deltaG
  refine ((uniform_loc m i).hol (z.1.1, z.2) (ha.fst.fst.pair ha.snd) ?_).sub
    ((uniform_loc m i).hol z.1 ha.fst (fun τ hτ => (mem_disc.mp (hd hτ)).fst))
  intro τ hτ
  have g := mem_disc.mp (hd hτ)
  exact g.fst.fst.pair g.snd

/-- Variation of signature gap under a motion. -/
theorem high_deltaG (m i) {y z : PairPt} (hi : t ≤ w p) (hp : Price p (gapS z))
    (hd : High P (y-z)) (hg : High t (gapS y - gapS z)) :
    High t (deltaG m i y - deltaG m i z) := by
  let v (x : Point) := gapS z + x.2
  have vz : v z.1 = z.2 := sub_add_cancel ..
  let F (x : Point) := deltaG m i (x, v x)
  have price (x : Point) : Price p (F x) := deltaG_price m i
    (by change Price p (gapS z + x.2 - x.2); rwa [add_sub_cancel_right])
  have hol : Hol F (disc r z.1) := by
    intro a ha ha'
    refine arc_deltaG _ _ (z := (z.1, v z.1))
      (ha.pair ((Arc.const _).add ha.snd)) ?_
    intro τ hτ
    have h := mem_disc.mp (ha' hτ)
    exact h.pair (by rw [add_sub_add_left_eq_sub]; exact h.snd)
  have e := hol.high_sub_disc (fun x _ => price x)
    (mem_disc.mpr (hd.fst.mono r_le)) mem_disc_self hd.fst
  have h : High t (F y.1 - F z.1) :=
    e.mono ((hi.trans (w_hi p)).trans_eq (by unfold P; abel))
  rw [show F z.1 = deltaG m i z from by unfold F; rw [vz]] at h
  rw [← sub_add_sub_cancel (deltaG m i y) (F y.1)]
  refine High.add ?_ h
  dsimp only [F, deltaG]
  rw [sub_sub_sub_cancel_right]
  have e1 : High t (y.2-v y.1) := by
    rw [show y.2-v y.1 = gapS y - gapS z from by unfold v gapS; abel]
    exact hg
  obtain ⟨j, jgt, jp⟩ := e1
  exact (deltaG_price m i (z := ((y.1.1, v y.1), y.2)) jp).high jgt

theorem smooth_kernel {χ : Gap → KC} (u : UniformZ t χ)
    (supp : ∀ z, χ z ≠ 0 → Price p z.1)
    (lo : p ≤ t) (hi : t ≤ w p) : Smooth t (kernelG m χ) := by
  intro i z a ha hd hg
  by_cases hp : Price p (gapS z)
  · refine u.hol (deltaG m i z) (arc_deltaG m i (z := z) ha
      (fun τ hτ => (mem_disc.mp (hd hτ)).mono r_le)) ?_
    exact fun τ hτ => high_deltaG _ _ hi hp (mem_disc.mp (hd hτ)) (hg τ hτ)
  · refine (Arc.const 0).congr (fun τ hτ => Eq.symm ?_)
    by_contra hn
    have g : Price p (gapS (a τ)) := supp (deltaG m i (a τ)) hn
    have h := g.sub ((hg τ hτ).price.mono lo)
    rw [sub_sub_cancel] at h
    exact hp h

theorem Ball.smooth (b : Ball m p M) : Smooth (w p) M := by
  obtain ⟨χ, u, s, rfl⟩ := b
  exact smooth_kernel u s (self_le_w p) le_rfl

/-! ### Shifting a variable -/

theorem translate {F : K → KC} (hi : IntegrableZ F volumeZ) (v : K) :
    IntegrableZ (fun x => F (x+v)) volumeZ := by
  rw [integrableZ_volumeZ] at hi ⊢
  obtain ⟨p, hp⟩ := hi.2
  obtain ⟨t, ht⟩ := exists_price v
  refine ⟨.post (.add .id (.const _)) hi.1, min p t, fun x hx => ?_⟩
  simpa only [add_sub_cancel_right] using
    ((hp _ hx).mono (min_le_left ..)).sub (ht.mono (min_le_right ..))

theorem arc_shift {F : K → K → KC} (hi : ∀ t, IntegrableZ (F t) volumeZ)
    (v : K → K) (ha : ∀ x, Arc (fun t => F t (x + v t))) :
    Arc (fun t => ∫ᶻ x, F t x) :=
  (arc_integralZ (fun x _ => ha x)
    (fun t _ => translate (hi t) (v t))).congr (fun t _ => volumeZ_translate _ (hi t))

theorem Band.int_mul (b : Band p M) (i z) {F : K → KC} (hf : Lifts F) :
    IntegrableZ (fun x => M i (z, x) * F x) volumeZ := by
  obtain ⟨t, ht⟩ := exists_price z.2
  exact integrableZ_volumeZ.mpr ⟨.mul (.post (.pair (.const _) .id) (b.good i)) hf, _,
    fun x hn => b.target (ht.mono (min_le_right ..)) (min_le_left ..) (left_ne_zero_of_mul hn)⟩

theorem Band.int_chain (b : Band p M) (g : Good N) (i) (z : PairPt) :
    IntegrableZ (fun x => M i (z.1, x) * N i ((z.1.1, x), z.2)) volumeZ :=
  b.int_mul _ _ (.post (.pair (.pair (.const _) .id) (.const _)) (g i))

theorem Band.int_row (b : Band p M) (i z) :
    IntegrableZ (fun x => M i (z, x)) volumeZ := by
  simpa only [mul_one] using b.int_mul i z (.const 1)

theorem Smooth.chain {t'} (hm : Smooth t M) (hn : Smooth t' N)
    (b : Band p M) (g : Good N) :
    Smooth t (M ⋄ N) := by
  intro i z a ha hd hg
  simp only [chain_apply]
  refine arc_shift (fun τ => b.int_chain g i (a τ)) (fun τ => (a τ).2) (fun x => ?_)
  have hx := (Arc.const x).add ha.snd
  have hxd (τ) (hτ : τ ∈ delta) : High P (x+(a τ).2 - (x+z.2)) := by
    rw [add_sub_add_left_eq_sub]
    exact (mem_disc.mp (hd hτ)).snd
  refine Arc.mul (hm i (z := (z.1, x+z.2)) (ha.fst.pair hx)
    (fun τ hτ => (mem_disc.mp (hd hτ)).fst.pair (hxd τ hτ)) ?_)
    (hn i (z := ((z.1.1, x+z.2), z.2)) ((ha.fst.fst.pair hx).pair ha.snd) ?_ ?_)
  · intro τ hτ
    dsimp only [gapS]
    rw [add_sub_assoc, add_sub_assoc x z.2, add_sub_add_left_eq_sub]
    exact hg τ hτ
  · intro τ hτ
    have e := mem_disc.mp (hd hτ)
    exact (e.fst.fst.pair (hxd τ hτ)).pair e.snd
  · intro τ _
    have aux (y : K) : y - (x+y) = -x := by abel
    simp only [gapS, aux, sub_self]
    exact .zero

theorem Smooth.row (hm : Smooth t M) (b : Band p M) (i) :
    UniformZ P (row M i) := by
  refine ⟨(normal_row p).good b i, fun z a ha hd => ?_⟩
  simp only [row_apply]
  refine arc_shift (fun _ => b.int_row _ _) (fun τ => (a τ).2) fun x =>
    hm i (z := (z, x+z.2)) (ha.pair ((Arc.const x).add ha.snd)) ?_ ?_
  · intro τ hτ
    have e := mem_disc.mp (hd hτ)
    exact e.pair (by rw [add_sub_add_left_eq_sub]; exact e.snd)
  · intro τ _
    simp only [gapS, add_sub_cancel_right, sub_self]
    exact .zero

/-! ## One-point classes -/

abbrev Deg := MI σ

/-- Totalized one-point class; the action outside `D` is
irrelevant except to have good operations. -/
structure Petal (d : Deg) (f : Vec) : Prop where
  uniform (i) : UniformZ P (f i)
  ret : d ∈ q.D → q.Ret d f

def slo (u : K → KC) : Vec := fun _ z => u z.2

/-- Class at the tip of a path. There are two modes.
Hard: same one-point class. Soft: a more restricted class,
of shapes with width `q.U`. -/
structure Tip (m : Mode) (d : Deg) (f : Vec) : Prop where
  petal : Petal d f
  shape : m = soft → d = 0 ∧ ∃ u : K → KC, UniformZ q.U u ∧ f = slo u

def diff (v : Point) (f : Vec) : Vec := fun i z => difZ (f i) z v

variable {d e : Deg} {f g : Vec}

theorem down_left (h : d+e ∈ q.D) : d ∈ q.D :=
  setup.down.mem h (fun _ => Nat.le_add_right ..)

theorem down_right (h : d+e ∈ q.D) : e ∈ q.D :=
  setup.down.mem h (fun _ => Nat.le_add_left ..)

namespace Petal

theorem of_ret (hd : d ∈ q.D) (hf : q.Ret d f) : Petal d f :=
  ⟨fun i => (setup.width hd hf i).mono' r_le, fun _ => hf⟩

theorem of_zero (hf : q.Ret 0 f) : Petal 0 f := of_ret setup.down.zero hf

theorem good (hf : Petal d f) : Good f :=
  fun i => (hf.uniform i).lifts

theorem toHard (hf : Petal d f) : Tip hard d f :=
  ⟨hf, fun h => by cases h⟩

theorem smooth_l (hf : Petal d f) : Smooth t (L f) :=
  fun i z _ ha hd _ => (hf.uniform i).hol z.1 ha.fst (fun _ h => (mem_disc.mp (hd h)).fst)

theorem smooth_r (hf : Petal d f) : Smooth t (R f) :=
  fun i z _ ha hd _ => (hf.uniform i).hol (z.1.1, z.2) (ha.fst.fst.pair ha.snd)
    (fun _ h => let e := mem_disc.mp (hd h); e.fst.fst.pair e.snd)

theorem stable : Stable (Petal d) := by
  by_cases hd : d ∈ q.D
  · exact (setup.stable hd).congr fun _ => ⟨of_ret hd, fun h => h.ret hd⟩
  · exact (stable_uniform P).congr fun _ =>
      ⟨fun h => ⟨h, fun e => (hd e).elim⟩, uniform⟩

theorem mul (hf : Petal d f) (hg : Petal e g) : Petal (d+e) (f*g) where
  uniform i := (hf.uniform i).mul' (hg.uniform i)
  ret h := setup.mul h (hf.ret (down_left h)) (hg.ret (down_right h))

theorem one : Petal 0 1 := of_zero setup.one

theorem const (c : KC) : Petal 0 (fun _ _ => c) :=
  of_zero (setup.coeffs.const c)

theorem coeff (hf : Petal 0 f) (hg : Petal d g) : Petal d (f*g) :=
  zero_add d ▸ hf.mul hg

theorem mul_coeff (hf : Petal d f) (hg : Petal 0 g) : Petal d (f*g) :=
  add_zero d ▸ hf.mul hg

theorem guard {s} (hg : q.Guard s g) : Petal 0 g := of_zero (setup.guard hg)

end Petal

namespace Tip

theorem good (hf : Tip m d f) : Good f := hf.petal.good

theorem of_slo {u : K → KC} (hu : UniformZ q.U u) : Tip m 0 (slo u) :=
  ⟨Petal.of_zero (setup.shape hu), fun _ => ⟨rfl, u, hu, rfl⟩⟩

theorem const (c : KC) : Tip m 0 (fun _ _ => c) := of_slo (.const _)
theorem one : Tip m 0 1 := const _

theorem mul (hf : Tip m d f) (hg : Tip m e g) : Tip m (d+e) (f*g) where
  petal := hf.petal.mul hg.petal
  shape hm := by
    obtain ⟨rfl, u, hu, rfl⟩ := hf.shape hm
    obtain ⟨rfl, v, hv, rfl⟩ := hg.shape hm
    exact ⟨zero_add _, _, hu.mul' hv, rfl⟩

theorem toHard (hf : Tip m d f) : Tip hard d f := hf.petal.toHard

end Tip

/-! ### Derivatives -/

theorem uniform_diff {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
    {F : Y → KC} (hf : UniformZ p F) (v : Y) :
    UniformZ p (fun x => difZ F x v) where
  lifts := ((stable_uniform (β := Unit) p).normalOn_difZ v (fun _ h => h)).good
    (f := fun _ => F) (fun _ => hf) ()
  hol x := (hf.hol x).hol_difZ_const (.disc ..) _

theorem Petal.diff (hf : Petal d f) {v : Point} (hv : v.1 ∈ q.dirs) :
    Petal d (diff v f) where
  uniform i := uniform_diff (hf.uniform i) _
  ret hd := setup.dif hd (hf.ret hd) hv

theorem Tip.diff (hf : Tip m d f) {v : Point} (hv : v.1 ∈ q.dirs) :
    Tip m d (diff v f) where
  petal := hf.petal.diff hv
  shape hm := by
    obtain ⟨rfl, u, hu, rfl⟩ := hf.shape hm
    exact ⟨rfl, _, uniform_diff hu v.2, vec_ext fun _ _ => by rfl⟩

/-! ## The soft case: convolution -/

def softK (u : K → KC) : Mat := fun _ z => u (gapS z)

theorem shaped_softK {u : K → KC} (hu : UniformZ (w p) u) :
    Shaped soft p (softK u) :=
  ⟨fun z => u z.1, hu.comp (.fst .id) (fun _ _ h => (mem_disc.mp h).fst), fun _ _ => trivial, rfl⟩

theorem ball_softK {u : K → KC} (hu : UniformZ (w p) u)
    (hs : ∀ x, u x ≠ 0 → Price p x) : Ball soft p (softK u) :=
  ⟨fun z => u z.1, hu.comp (.fst .id) (fun _ _ h => (mem_disc.mp h).fst), fun _ => hs _, rfl⟩

theorem Ball.softK (b : Ball soft p M) : ∃ u, M = softK u := by
  obtain ⟨χ, _, _, rfl⟩ := b
  exact ⟨fun x => χ (x, 0), mat_ext fun i z => congrArg χ (deltaG_soft i z)⟩

theorem row_softK {u} (b : Ball soft p (softK u)) :
    row (softK u) = fun _ _ => ∫ᶻ x, u x :=
  vec_ext fun i z => (volumeZ_translate z.2 (b.band.int_row i z)).symm.trans
    (integralZ_congr' fun _ _ => congrArg u (add_sub_cancel_right ..))

theorem Ball.petal_row (b : Ball soft p M) : Petal 0 (row M) := by
  obtain ⟨u, rfl⟩ := b.softK
  rw [row_softK b]
  exact .const _

theorem Tip.soft_row (hf : Tip soft d f) (b : Ball soft p M) :
    Tip soft d (row (M * R f)) := by
  obtain ⟨rfl, u, hu, rfl⟩ := hf.shape rfl
  obtain ⟨k, rfl⟩ := b.softK
  cases isEmpty_or_nonempty β with
  | inl _ => exact of_vec_eq hf (fun i => isEmptyElim i)
  | inr h =>
    obtain ⟨i⟩ := h
    have bd := b.band.mul (good_R hf.good)
    let v (x : K) := ∫ᶻ y, k (y-x) * u y
    suffices UniformZ q.U v from of_slo this
    constructor
    · change Lifts (fun x => row (softK k * R (slo u)) i (0, x))
      exact LiftsOn.post (.pair (.const 0) .id) ((normal_row p).good bd i)
    · intro z a ha hd
      dsimp only [v]
      refine arc_shift (fun τ => bd.int_row i (0, a τ)) a (fun x => ?_)
      change Arc (fun τ => k (x+a τ-a τ) * u (x+a τ))
      simp only [add_sub_cancel_right]
      refine (Arc.const _).mul (hu.hol (x+z) ((Arc.const _).add ha) ?_)
      intro τ hτ
      rw [mem_disc, add_sub_add_left_eq_sub]
      exact hd hτ

/-! ## Signed movements on the real side

Absorbing an edge for which we have a guard.
For unsaturated shells this relies on the problem hypothesis about
actual annular shapes, by dyadic decomposition and a rescaling.
-/

theorem rescale_unif {χ : Gap → KC} {y : K} {t' : ℝ}
    (u : UniformZ t χ) (hy : Price p y) (le : t ≤ p+t') :
    UniformZ t' (fun z => χ (y • z)) := by
  refine u.comp (UniformZ.ksmul (.const _) .id) ?_
  intro x z hz
  rw [mem_disc, ← smul_sub]
  exact (hy.smul_high (mem_disc.mp hz)).mono le

def rawK (m : Mode) (y : K) (χ : Gap → KC) : Mat :=
  kernelG m (fun z => χ (y⁻¹ • z))

theorem cap_ann (k : Shell m D M) (far : D.p < A) {ψ} (b : Ringlet ψ)
    {y} (hy : ExactPrice D.p y) :
    ∃ φ, Ann h D.s φ ∧ M * cap ψ y = rawK m |y| φ := by
  obtain ⟨χ, u, s, rfl⟩ := k
  let F (z : Gap) := χ z * ψ (z.1 / y)
  have v : UniformZ (w D.p) F := u.mul' (dyad_scale hy b.uniform)
  have yp := abs_pos.mpr hy.ne_zero
  have supp (z : Gap) (hn : F (|y| • z) ≠ 0) :
      |z.1| ≤ 2 ∧ 1/2 ≤ D.s.sign * z.1 := by
    have a := (s _ (left_ne_zero_of_mul hn)).sign far
    change 0 < _ * (|y| * z.1) at a
    rw [mul_left_comm, mul_pos_iff_of_pos_left yp] at a
    have c : |y| * z.1 / y ∈ Set.Icc (1/2) 1 := b.support (right_ne_zero_of_mul hn)
    have e : |y| * z.1 / y = |z.1| := by
      rw [← abs_of_pos ((by positivity : (0:K) < 1/2).trans_le c.1),
        abs_div, abs_mul, abs_abs, mul_div_cancel_left₀ _ yp.ne']
    rw [e] at c
    exact ⟨c.2.trans one_le_two, by
      rw [← abs_of_pos a, abs_mul, Side.abs_sign, one_mul]; exact c.1⟩
  refine ⟨_, ⟨⟨rescale_unif v hy.price.abs (w_far far).le, fun hn => (supp _ hn).1⟩,
    fun hn => (supp _ hn).2⟩, mat_ext fun i z => ?_⟩
  dsimp only [rawK, kernelG]
  rw [smul_inv_smul₀ yp.ne']; rfl

theorem Petal.edge_far (hf : Petal d f) (k : Shell hard D M)
    (far : D.p < A) (hg : q.Guard D.s g) :
    Petal d (row (M * R (g*f))) := by
  have tip := (guard hg).coeff hf
  have bd := k.band.mul (good_R tip.good)
  refine ⟨(k.ball.smooth.mul tip.smooth_r).row bd, fun hd => ?_⟩
  suffices Band D.p (M * R (g*f)) ∧ q.Ret d (row (M * R (g*f))) from this.2
  refine ((stable_band D.p).comap (setup.stable hd) (normal_row _)).dyad
    (g := fun _ z => z.2-z.1.2) bd.good
    (fun _ => .sub (.snd .id) (.snd (.fst .id)))
    (fun _ _ hn => ((k.support (left_ne_zero_of_mul hn)).low far).ne_zero)
    (fun y yn ψ b => ?_)
  obtain ⟨p, hp⟩ := exists_exact yn
  obtain ⟨_, sh, ex⟩ := cap_ring b hp
  refine ⟨bd.mul sh.good, ?_⟩
  change q.Ret d (row (M * R (g*f) * cap ψ y))
  rw [mul_right_comm]
  by_cases he : p = D.p
  · subst p
    obtain ⟨φ, a, eqn⟩ := cap_ann k far b hp
    rw [eqn]
    exact setup.edge hd (hf.ret hd) a (abs_pos.mpr yn) hg
  · refine of_vec_eq ((setup.stable hd).zero) fun i z => Eq.symm ?_
    rw [row_apply]
    refine (integralZ_congr' fun v _ => ?_).trans (integralZ_zero _)
    by_contra hn
    have nz := left_ne_zero_of_mul hn
    have g := k.support (left_ne_zero_of_mul nz)
    have e := ex i z v (right_ne_zero_of_mul nz)
    exact he (le_antisymm (e.price.le (g.low far)) (g.price.le e.low))

structure Gate (D : Lane) (g : Vec) : Prop where
  petal : Petal 0 g
  guard : D.p < A → q.Guard D.s g

variable {E I : Lane}

namespace Gate

theorem tiny (h : A ≤ D.p) : Gate D 1 :=
  ⟨Petal.one, fun e => (h.not_gt e).elim⟩

theorem of_guard (h : q.Guard D.s g) : Gate D g :=
  ⟨.guard h, fun _ => h⟩

theorem good (h : Gate D g) : Good g := h.petal.good

theorem move (h : Gate D g) (far : D.p < A) (eqn : E.s = D.s) : Gate E g :=
  of_guard (eqn.symm ▸ h.guard far)

theorem refill (h : Gate D g) :
    ∃ f, Gate D f ∧ ∀ i z, g i z ≠ 0 → f i z = 1 := by
  rcases lt_or_ge D.p A with far|small
  · obtain ⟨f, a, b⟩ := setup.switch (h.guard far) (h.guard far)
    exact ⟨f, of_guard a, fun i z hn =>
      b i z.1 z.2 z.2 hn hn (by rw [sub_self, mul_zero])⟩
  · exact ⟨1, tiny small, fun _ _ _ => rfl⟩

theorem refill_near (h : Gate D g) :
    ∃ f, Gate D f ∧ ∀ i z, g i z ≠ 0 → ∀ y ∈ disc P z, f i y = 1 := by
  obtain ⟨f, a, b⟩ := h.refill
  refine ⟨f, a, fun i z hn y hy =>
    ((a.petal.uniform i).hol z).eqOn_disc_of_eventuallyEq (.const 1) ?_ hy⟩
  obtain ⟨p, hp⟩ := exists_exact hn
  have lim := contAtZ_iff_limZ.mp
    (((h.petal.uniform i).hol z).at_disc mem_disc_self).contAtZ
  exact (lim.eventually_low hp.low).mono (fun x hx => b i x hx.ne_zero)

theorem refill_diff (h : Gate D g) (v : Point) :
    ∃ f, Gate D f ∧ f * diff v g = diff v g := by
  obtain ⟨f, a, b⟩ := h.refill_near
  refine ⟨f, a, vec_ext fun i z => ?_⟩
  dsimp only [Pi.mul_apply, diff]
  by_cases hz : f i z = 1
  · rw [hz, one_mul]
  have zero : difZ (g i) z v = 0 := by
    refine ((HasDifZ.const 0).congr ?_).difZ
    filter_upwards [disc_mem_nhdsZ P] with y hy
    exact Eq.symm (not_ne_iff.mp fun hn => hz (b i y hn z (mem_disc.mp hy).sub_symm))
  rw [zero, mul_zero]

/-- Upon rotating from successive lanes `D E` to lane `I`. -/
theorem covers
    {x y v} (d : Fits D (x-y)) (e : Fits E (v-x)) (i : Fits I (v-y))
    (far : E.p < A)
    (a : Gate D f) (b : Gate E g) :
    ∃ u, Gate I u ∧ ∀ j z x' v', f j (z,x') ≠ 0 → g j (z,v') ≠ 0 →
      Fits E (v'-x') → u j (z,v') = 1 := by
  rcases le_or_gt A I.p with small|fi
  · exact ⟨1, tiny small, fun _ _ _ _ _ _ _ => rfl⟩
  by_cases same : I.s = E.s
  · obtain ⟨u, m, n⟩ := b.refill
    exact ⟨u, m.move far same, fun j _ _ _ _ hn _ => n j _ hn⟩
  have opp := side_opp same
  have fd : D.p < A := by
    by_contra! tiny
    have h := (e.add (d.price.high (far.trans_le tiny))).sign far
    rw [sub_add_sub_cancel] at h
    exact same (side_eq (i.sign fi) h)
  have left (t) (ht : Fits E t) : I.s.sign * t < 0 := by
    have h := ht.sign far
    rwa [← opp, Side.sign_neg, neg_mul, neg_pos] at h
  have si : I.s = D.s := by
    refine side_eq ?_ (d.sign fd)
    have h := sub_pos.mpr ((left _ e).trans (i.sign fi))
    rwa [← mul_sub, sub_sub_sub_cancel_left] at h
  obtain ⟨u, m, n⟩ := setup.switch (show q.Guard I.s f from si.symm ▸ a.guard fd) (b.guard far)
  exact ⟨u, of_guard m, fun j z x' v' hx hv t => n j z x' v' hx hv (left _ t).le⟩

end Gate

/-! ## Estimates for the underlying geometry

For later phase analysis we record the properties of `H` in each variable:
price upper *and* lower bounds for its derivative in terms of the gap,
and a variation estimate. For very small gaps we also use Taylor
estimates to one further order.
-/

variable (i : β) (x : X) {y z : K}

theorem uniform_L (i) : UniformZ r (q.L i) :=
  by simpa only [KC.ofK_re] using (setup.width setup.down.zero setup.ret_L i).re

theorem uniform_ray : UniformZ r (q.ray i x) := (uniform_g i).fix_fst x

theorem uniform_H : UniformZ r (q.H i) := by
  have e : UniformZ r (fun z : PairPt => q.L i (z.1.1, z.2)) :=
    (uniform_L i).comp (.pair (.fst (.fst .id)) (.snd .id))
      (fun _ _ h => (mem_disc.mp h).fst.fst.pair (mem_disc.mp h).snd)
  unfold Request.H Request.P
  exact (((UniformZ.sub' (.snd (.fst .id)) (.snd .id)).mul'
    ((uniform_g i).comp (.fst .id) (fun _ _ h => (mem_disc.mp h).fst))).sub'
      ((uniform_L i).comp (.fst .id) (fun _ _ h => (mem_disc.mp h).fst))).add' e

theorem price_ray (hp : Price p (y-z)) : Price p (q.ray i x y - q.ray i x z) :=
  (deltaG_price hard i (z := ((x,z), y)) hp).2

theorem low_secant (hn : y-z ≠ 0) :
    Low c ((q.ray i x y - q.ray i x z) / (y-z)) := by
  have a := sub_ne_zero.mpr ((setup.ray_mono i x).injective.ne (sub_ne_zero.mp hn))
  simpa only [neg_neg, inv_div] using
    (setup.invSecant i x y z).inv (div_ne_zero hn a)

theorem low_ray (hp : Low p (y-z)) : Low (p+c) (q.ray i x y - q.ray i x z) := by
  rw [add_comm]
  simpa only [div_mul_cancel₀ _ hp.ne_zero] using (low_secant i x hp.ne_zero).mul hp

theorem has_dif_ray (y) : HasDifZ (q.ray i x) y 1 (q.g' i (x,y)) :=
  ((uniform_ray i x).holAt y).hasDifZ _

theorem g'_rate (y) : Price 0 (q.g' i (x,y)) ∧ Low c (q.g' i (x,y)) := by
  have h := (has_dif_ray i x y).limZ
  simp only [smul_eq_mul, mul_one, ← div_eq_inv_mul] at h
  constructor
  · exact h.price (Filter.Eventually.of_forall fun t => by
      simpa only [add_sub_cancel_left] using setup.secant i x (y+t) y)
  · obtain ⟨t, ht, high⟩ := (eventually_ne_puncturedZ.and (h.high c)).exists
    have a := low_secant i x (y := y+t) (z := y) (by rwa [add_sub_cancel_left])
    rw [add_sub_cancel_left] at a
    simpa only [sub_sub_cancel] using a.sub high

structure Chirps (F : K → K) (z : K) : Prop where
  uniform : UniformZ r F
  price {p : ℝ} {y : K} : Price p (y-z) → Price p (difZ F y 1)
  low {p : ℝ} {y : K} : Low p (y-z) → Low (p+c) (difZ F y 1)

theorem Chirps.var {F} (a : Chirps F z) (hy : Price p (y-z))
    {v} (hv : v ∈ disc r y) : Price (min p r + r) (F v - F y) := by
  have hr := (mem_disc.mp hv).price
  refine (a.uniform.hol y).price_sub_disc_of_dir (fun u hu => ?_) hv mem_disc_self
  rw [(a.uniform.holAt u).difZ_eq_smul, smul_eq_mul, mul_comm]
  exact (a.price (((mem_disc.mp hu).price.mono (min_le_right ..)).sub_trans
    (hy.mono (min_le_left ..)))).mul hr

theorem H_self (y) : q.H i ((x,y), y) = 0 := by
  unfold Request.H Request.P
  simp

theorem dif_H_left (z y : K) :
    difZ (fun y => q.H i ((x,y), z)) y 1 = (y-z) * q.g' i (x,y) := by
  have h := (((HasDifZ.id.sub (.const z)).mul (has_dif_ray i x y)).sub
    (setup.legendre i x y)).add (.const (q.L i (x,z)))
  exact h.difZ.trans (by ring)

theorem dif_H_right (z y : K) :
    difZ (fun y => q.H i ((x,z), y)) y 1 = q.ray i x y - q.ray i x z := by
  have h := ((((HasDifZ.const z).sub .id).mul (.const (q.ray i x z))).sub
    (.const (q.L i (x,z)))).add (setup.legendre i x y)
  exact h.difZ.trans (by ring)

theorem chirps_left (z : K) : Chirps (fun y => q.H i ((x,y), z)) z where
  uniform := ((uniform_H i).fix_snd z).fix_fst x
  price h := by
    rw [dif_H_left]
    simpa only [add_zero] using h.mul (g'_rate i x _).1
  low h := by rw [dif_H_left]; exact h.mul (g'_rate i x _).2

theorem chirps_right (z : K) : Chirps (fun y => q.H i ((x,z), y)) z where
  uniform := (uniform_H i).fix_fst _
  price h := by rw [dif_H_right]; exact price_ray i x h
  low h := by rw [dif_H_right]; exact low_ray i x h

theorem g_error (hy : Price p (y-z)) (hp : r < p) :
    Price (2*p-r)
      (q.ray i x y - q.ray i x z - (y-z)*q.g' i (x,z)) := by
  have u := (uniform_ray i x).sub' (UniformZ.const (q.ray i x z))
  have h := (u.hol z).price_sub_difZ_disc (fun t ht => price_ray i x (mem_disc.mp ht).price)
    (mem_disc.mpr (hy.high hp)) hy
  rw [(u.holAt z).difZ_eq_smul, ((has_dif_ray i x z).sub (.const _)).difZ] at h
  simpa only [smul_eq_mul, sub_self, sub_zero, show r+2*(p-r) = 2*p-r by ring] using h

theorem H_error (hy : Price p (y-z)) (hp : r < p) :
    Price (3*p-r) (q.H i ((x,z), y) - ((y-z)^2 / 2) * q.g' i (x,z)) := by
  let F (t : K) := q.H i ((x,z), t)
  have a : Chirps F z := chirps_right i x z
  have hz : F z = 0 := H_self ..
  have h := (a.uniform.hol z).price_sub_difZ2_disc (p := r+r)
    (fun t ht => by
      simpa only [min_self, hz, sub_zero] using a.var
        (show Price r (z-z) from by rw [sub_self]; exact .zero) ht)
    (mem_disc.mpr (hy.high hp)) hy
  have d (t) : difZ F t (y-z) = (y-z) • (q.ray i x t - q.ray i x z) :=
    (a.uniform.holAt t).difZ_eq_smul _ |>.trans (congrArg _ (dif_H_right ..))
  rw [(a.uniform.holAt z).holAt_difZ_const _ |>.difZ_eq_smul (y-z)] at h
  simp only [d, (((has_dif_ray i x z).sub (.const (q.ray i x z))).const_smul
    (y-z)).difZ, hz, sub_zero, sub_self, smul_zero] at h
  dsimp only [smul_eq_mul] at h
  rwa [show r+r+3*(p-r) = 3*p-r by ring, ← mul_assoc, ← mul_assoc,
    show 2⁻¹*(y-z)*(y-z) = (y-z)^2 / 2 by ring] at h

/-! ## Tiny edges

We come to the *saturated* part of the kernel analysis. When
a gap has price `p ≥ A`, one can simply Taylor expand in the
gap. The resulting cusp class consists of sums (hull sense)
of left attachments times soft ball kernels. In particular
there's no problem doing a move along such an edge.

For the hard signature kernels and chirp phases, we'll also
use the leading form in terms of the slope gap and `g'`;
we can take it apart by separation of variables. This uses
the speed tests of the hypothesis.

Here are two helpers:

* Taylor test for a tiny move, with a prefactor.
* Separation of a phase monomial on the natural scales.
-/

theorem taylor_tiny
    {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
    {S} (s : Stable S) (g : Good M)
    {F : β → Y → KC} (hf : ∀ i, UniformZ t (F i))
    {base : β → PairPt → Y} (hb : ∀ i, Lifts (base i))
    {a : β → PairPt → K} (ha : ∀ i, Lifts (a i))
    {v : Y} (hv : Price 0 v) (lt : t < p)
    (hp : ∀ i z, M i z ≠ 0 → Price p (a i z))
    (get : ∀ n, S (fun i z => M i z *
      (a i z ^ n : K) * iterZ n (F i) (base i z) (fun _ => v))) :
    S (fun i z => M i z * F i (base i z + a i z • v)) := by
  let field i z (r : K) := M i z * F i (base i z + r • (a i z • v))
  suffices S (fun i z => field i z 1) by simpa only [field, one_smul]
  refine s.taylor (F := field) (sub_neg.mpr lt)
    (fun i => .mul (.post (.fst .id) (g i)) (.post (.add (.post (.fst .id) (hb i))
      (.smul (.snd .id) (.smul (.post (.fst .id) (ha i)) (.const v)))) (hf i).lifts)) ?_ ?_
  · intro i z
    by_cases hz : M i z = 0
    · simpa only [field, hz, zero_mul] using
        (Hol.const (U := disc (t-p) 0) (0 : KC))
    dsimp only [field]
    refine Hol.mul (.const _) ?_
    intro u hu hd
    refine (hf i).hol (base i z) ((Arc.const _).add (hu.smul (.const _))) ?_
    intro τ hτ
    rw [mem_disc, add_sub_cancel_left]
    have high := mem_disc.mp (hd hτ)
    rw [sub_zero] at high
    simpa only [add_zero, sub_add_cancel] using high.smul_price ((hp i z hz).smul hv)
  · intro n
    refine of_mat_eq (get n) fun i z => Eq.symm ?_
    rw [iterZ_line n (fun y => M i z * F i y)]
    rw [show iterZ n (fun y => M i z * F i y) _ (fun _ => a i z • v) =
        M i z * iterZ n (F i) _ (fun _ => a i z • v) from
      ((hf i).holAt _).iterZ_linear (LinearMap.mul K KC (M i z)) n _,
      ((hf i).holAt _).iterZ_dir_const_smul, mul_assoc, KC.smul_def]

theorem separate_monomial
    {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
    {S} (s : Stable S)
    {a b : β → Y → K} (ha : ∀ i, Lifts (a i)) (hb : ∀ i, Lifts (b i))
    {F : β → Y → KC}
    (hp : ∀ i y, F i y ≠ 0 → Price p (a i y) ∧ Price t (b i y))
    (n : ℕ) {w d : ℝ} {C : K} (pn : 0 ≤ w)
    (hc : Price d C) (le : -w ≤ d + n*p + t)
    (get : ∀ ξ η : K, Price (-(p+w)) ξ → Price (-(t+w)) η →
      S (fun i y => F i y * KC.phase (ξ*a i y) * KC.phase (η*b i y))) :
    S (fun i y => F i y * KC.phase (C*(a i y)^n*b i y)) := by
  let u i y : Gap := (a i y * (mon p)⁻¹, b i y * (mon t)⁻¹)
  let G (z : Gap) := C*(z.1*mon p)^n*(z.2*mon t)
  have un : UniformZ 0 G :=
    .mul' (.mul' (.const _) (.pow (.mul' (.fst .id) (.const _)) n))
      (.mul' (.snd .id) (.const _))
  suffices S (fun i y => F i y * KC.phase (G (u i y))) by
    simpa only [G, u, inv_mul_cancel_right₀ (mon_pos _).ne'] using this
  refine s.separate_unit (u := u) (χ := fun z => KC.phase (G z))
    (fun i => .pair (.mul (ha i) (.const _)) (.mul (hb i) (.const _))) ?_
    pn (un.lifts.post UniformZ.phase.lifts) ?_ ?_
  · intro i y hn
    obtain ⟨l, r⟩ := hp i y hn
    exact ⟨(l.mul (ExactPrice.mon _).inv.price).mono (by rw [add_neg_cancel]),
      (r.mul (ExactPrice.mon _).inv.price).mono (by rw [add_neg_cancel])⟩
  · intro z hz
    have pg (y) (hy : y ∈ disc 0 z) : Price (-w) (G y) := by
      have g := (mem_disc.mp hy).price.add hz
      rw [sub_add_cancel] at g
      exact ((hc.mul ((g.fst.mul (.mon p)).pow n)).mul
        (g.snd.mul (.mon t))).mono (by rwa [zero_add, zero_add])
    refine (UniformZ.phase.hol (G z)).comp ((un.mono' pn).hol z) ?_
    intro y hy
    simpa only [mem_disc, neg_add_cancel, sub_zero] using (un.hol z).high_sub_disc pg
      ((mem_disc.mp hy).mono pn) mem_disc_self (mem_disc.mp hy)
  · intro ξ hξ
    have h := get _ _
      ((hξ.fst.mul (ExactPrice.mon p).inv.price).mono (by rw [neg_add_rev]))
      ((hξ.snd.mul (ExactPrice.mon t).inv.price).mono (by rw [neg_add_rev]))
    rw [show (fun i y => F i y * KC.phase (pairZ ξ (u i y))) = _ from ?_]
    · exact h
    · funext i y
      simp only [pairZ_prod, pairZ_k, u, mul_assoc, ← KC.phase_add]
      rw [mul_comm (a i y), mul_comm (b i y)]

abbrev Cusp (p : ℝ) (d : Deg) :=
  Hull (fun M => ∃ f K, Petal d f ∧ Ball soft p K ∧ M = L f * K)

namespace Cusp

theorem basic (hf : Petal d f) (b : Ball soft p M) : Cusp p d (L f * M) :=
  Hull.mem ⟨_, _, hf, b, rfl⟩ (b.band.mul' (good_L hf.good)).good

theorem of_soft (b : Ball soft p M) : Cusp p 0 M := by
  simpa only [L_one, one_mul] using basic Petal.one b

theorem band (a : Cusp p d M) : Band p M := by
  refine a.elim (stable_band p) ?_
  rintro _ ⟨_, _, hf, b, rfl⟩ _
  exact b.band.mul' (good_L hf.good)

theorem petal (a : Cusp p d M) : Petal d (row M) := by
  refine a.mapElimOn Petal.stable ((normal_row p).mono (fun _ => band)) ?_
  rintro _ ⟨_, _, hf, b, rfl⟩ _
  rw [row_L_mul]
  exact hf.mul_coeff b.petal_row

theorem left (a : Cusp p d M) (hf : Petal e f) : Cusp p (d+e) (M * L f) := by
  refine a.map (normal_mul' (good_L hf.good)) ?_
  rintro _ ⟨_, _, hg, b, rfl⟩ _
  rw [mul_right_comm, ← L_mul]
  exact basic (hg.mul hf) b

theorem coeff (a : Cusp p d M) (hf : Petal 0 f) : Cusp p d (M * L f) :=
  add_zero d ▸ a.left hf

theorem fold (a : Cusp p d M) (k : Shaped soft p N) : Cusp p d (M*N) := by
  refine a.map (normal_mul' k.good) ?_
  rintro _ ⟨_, _, hf, b, rfl⟩ _
  rw [mul_assoc]
  exact basic hf (b.fold k)

theorem lifts_gapS : Lifts gapS :=
  .sub (.snd .id) (.snd (.fst .id))

theorem right (a : Cusp p d M) (hp : A ≤ p) (hf : Petal e f) :
    Cusp p (d+e) (M * R f) := by
  let v : Point := (0, 1)
  have diff (n) : Petal e (fun i z => iterZ n (f i) z (fun _ => v)) := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      simp only [iterZ_succ]
      exact ih.diff setup.dirs
  refine of_mat_eq (taylor_tiny Hull.stable a.good hf.uniform (fun _ => .fst .id)
    (fun _ => lifts_gapS) (show Price 0 v from ⟨.zero, .one⟩) (P_lt.trans_le hp)
    (fun _ _ hn => a.band.bound hn) ?_) ?_
  · intro n
    exact (a.fold (shaped_softK ((UniformZ.id.pow n).ofK))).left (diff n)
  · intro i z
    rw [show z.1 + gapS z • v = (z.1.1, z.2) from by
      ext <;> simp [v, gapS]]
    rfl

abbrev KMat := β → PairPt → K

structure Op (p : ℝ) (u : KMat) : Prop where
  lifts (i : β) : Lifts (u i)
  map {d : Deg} {M : Mat} : Cusp p d M → Cusp p d (fun i z => M i z * u i z)

namespace Op

variable {u v : KMat}

theorem const (k : K) : Op p (fun _ _ => k) where
  lifts _ := .const _
  map a := a.coeff (.const _)

theorem add (l : Op p u) (r : Op p v) : Op p (fun i z => u i z + v i z) where
  lifts i := (l.lifts i).add (r.lifts i)
  map a := of_mat_eq (Hull.add (l.map a) (r.map a)) (fun _ _ => by
    rw [KC.ofK_add, mul_add]; rfl)

theorem sub (l : Op p u) (r : Op p v) : Op p (fun i z => u i z - v i z) where
  lifts i := (l.lifts i).sub (r.lifts i)
  map a := of_mat_eq (Hull.sub (l.map a) (r.map a)) (fun _ _ => by
    rw [KC.ofK_sub, mul_sub]; rfl)

theorem mul (l : Op p u) (r : Op p v) : Op p (fun i z => u i z * v i z) where
  lifts i := (l.lifts i).mul (r.lifts i)
  map a := of_mat_eq (r.map (l.map a)) (fun _ _ => by rw [KC.ofK_mul, mul_assoc])

theorem pow (l : Op p u) (n : ℕ) : Op p (fun i z => (u i z)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul l

theorem slope : Op p (fun _ z => gapS z) where
  lifts _ := lifts_gapS
  map a := a.fold (shaped_softK (.ofK .id))

theorem via {g : β → Point → K} (hp : A ≤ p)
    (hg : q.Ret 0 (fun i z => g i z)) :
    Op p (fun i z => g i z.1) ∧ Op p (fun i z => g i (z.1.1, z.2)) := by
  have lifts (i) : Lifts (g i) := by
    simpa only [KC.ofK_re] using (setup.width setup.down.zero hg i).re.lifts
  exact ⟨⟨fun i => .post (.fst .id) (lifts i), fun a => a.coeff (.of_zero hg)⟩,
    ⟨fun i => .post (.pair (.fst (.fst .id)) (.snd .id)) (lifts i),
    fun {d} {_} a => add_zero d ▸ a.right hp (.of_zero hg)⟩⟩

theorem speed (hp : A ≤ p) : Op p (fun i z => q.g' i z.1) :=
  (via hp (setup.speed (.ofK .id))).1

theorem gap (hp : A ≤ p) : Op p (fun i z => (deltaG hard i z).2) :=
  let g := via hp setup.ret_g
  g.2.sub g.1

theorem H (hp : A ≤ p) : Op p q.H := by
  have l := via hp setup.ret_L
  have y := via hp (setup.shape (.ofK .id)) (g := fun _ z => z.2)
  exact (((y.1.sub y.2).mul (via hp setup.ret_g).1).sub l.1).add l.2

theorem error (l : Op p u) (a : Cusp p d M) (ht : 0 < t)
    (err : ∀ i z, Price p (gapS z) → Price t (u i z)) :
    Cusp p d (fun i z => M i z * KC.phase (u i z)) := by
  refine of_mat_eq (taylor_tiny Hull.stable a.good (fun _ => UniformZ.phase)
    (fun _ => .const 0) l.lifts (Price.one (A := K)) ht
    (fun i z hn => err i z (a.band.bound hn)) ?_) ?_
  · intro n
    exact coeff ((l.pow n).map a) (.const _)
  · intro i z; rw [zero_add, smul_eq_mul, mul_one]

end Op
end Cusp

theorem un_phase {k : K} (hk : Price (-t) k) :
    UniformZ t (fun y => KC.phase (k*y)) := by
  refine UniformZ.phase.comp (.mul' (.const _) .id) ?_
  intro x y hy
  rw [mem_disc, ← mul_sub]
  exact (hk.mul_high (mem_disc.mp hy)).mono (neg_add_cancel t).ge

namespace Cusp

/-- Handle a phase with bilinear or quadratic leading form. -/
theorem lead (a : Cusp p d M) (hp : A ≤ p) {u} (l : Op p u) (n : ℕ)
    {k : K} {r : ℝ} (hk : Price r k) (le : -(h+c) ≤ r+n*p) (ht : 0 < t)
    (err : ∀ i z, Price p (gapS z) →
      Price t (u i z - k * gapS z ^ n * q.g' i z.1)) :
    Cusp p d (fun i z => M i z * KC.phase (u i z)) := by
  have lead : Cusp p d (fun i z => M i z * KC.phase (k * gapS z ^ n * q.g' i z.1)) := by
    refine separate_monomial Hull.stable (fun _ => lifts_gapS) (Op.speed hp).lifts
      (fun i z hn => ⟨a.band.bound hn, (g'_rate i z.1.1 z.1.2).1⟩) n
      (add_nonneg h_nn setup.c_nonneg) hk (by rwa [add_zero]) ?_
    intro ξ η hξ hη
    rw [← w_tiny hp] at hξ
    rw [zero_add] at hη
    exact coeff (a.fold (shaped_softK (un_phase hξ)))
      (Petal.of_zero (setup.speed (un_phase hη)))
  have op := l.sub (((Op.const k).mul (Op.slope.pow n)).mul (Op.speed hp))
  exact of_mat_eq (op.error lead ht err)
    (fun _ _ => by rw [mul_assoc, ← KC.phase_add, add_sub_cancel])

theorem phase_gap (a : Cusp p d M) (hp : A ≤ p) {k : K}
    (hk : Price (-(w p)) k) :
    Cusp p d (fun i z => M i z * KC.phase (k * (deltaG hard i z).2)) := by
  rw [w_tiny hp] at hk
  refine a.lead hp ((Op.const _).mul (Op.gap hp)) 1 hk
    (by rw [Nat.cast_one, one_mul]; exact le_of_eq (by abel))
    (show 0 < -(p+(h+c)) + (2*p-r) by
      have e := P_lt.trans_le hp
      unfold P at e
      linarith only [e]) ?_
  intro i z hz
  rw [pow_one, mul_assoc, ← mul_sub]
  exact hk.mul (g_error _ _ hz (r_le.trans_lt (P_lt.trans_le hp)))

theorem phase_H (a : Cusp p d M) (hp : A ≤ p) {k : K}
    (hk : Price (-2*b) k) :
    Cusp p d (fun i z => M i z * KC.phase (k * q.H i z)) := by
  have half : Price 0 (2 : K)⁻¹ := by
    exact Price.one.of_abs_le (by rw [abs_of_pos (by positivity), abs_one]; norm_num)
  have hk' : Price (-2*b) (k*2⁻¹) := (hk.mul half).mono (by rw [add_zero])
  refine a.lead hp ((Op.const _).mul (Op.H hp)) 2 hk' ?_
    (t := -2*b + (3*p-r)) ?_ ?_
  · rw [Nat.cast_ofNat]
    unfold A at hp
    linarith only [hp]
  · have e := P_lt.trans_le hp
    unfold P at e
    unfold A at hp
    linarith only [e, hp]
  · intro i z hz
    rw [mul_assoc k, ← div_eq_inv_mul, mul_assoc, ← mul_sub]
    exact hk.mul (H_error _ _ hz (r_le.trans_lt (P_lt.trans_le hp)))

theorem kernel (a : Cusp p d M) (hp : A ≤ p) (k : Shaped m p N) :
    Cusp p d (M*N) := by
  obtain ⟨χ, u, _, rfl⟩ := k.promote
  refine Hull.stable.separate (f := M) (lifts_deltaG hard) u (fun ξ hξ => ?_)
  refine of_mat_eq ((a.fold (shaped_softK (un_phase hξ.fst))).phase_gap hp hξ.snd)
    fun i z => ?_
  rw [pairZ_prod, pairZ_k, pairZ_k, KC.phase_add, ← mul_assoc]
  rfl

end Cusp

theorem Ball.cusp (k : Ball m p M) (hp : A ≤ p) : Cusp p 0 M := by
  refine k.band.fill.bind ?_
  rintro _ ⟨_, s, rfl⟩ _
  rw [mul_comm]
  exact (Cusp.of_soft s).kernel hp k.shaped

theorem Petal.tiny (hf : Petal d f) (hp : A ≤ p) (k : Ball m p M) :
    Petal d (row (M * R f)) :=
  zero_add d ▸ ((k.cusp hp).right hp hf).petal

/-- Absorb a move with gate. -/
theorem Petal.edge (hf : Petal d f) (k : Shell m D M) (hg : Gate D g) :
    Petal d (row (M * R (g*f))) := by
  rcases lt_or_ge D.p A with l|l
  · exact hf.edge_far k.promote l (hg.guard l)
  · exact (hg.petal.coeff hf).tiny l k.ball

theorem Tip.ball (hf : Tip m d f) (k : Ball m p M) (hp : m = hard → A ≤ p) :
    Tip m d (row (M * R f)) := by
  cases m
  · exact hf.soft_row k
  · exact (hf.petal.tiny (hp rfl) k).toHard

/-! ## Relating the problem kernels

The original operations use kernels at width `q.U`, and
this tighter width is useful in estimating the oscillations.
-/

theorem raw_lo (p : ℝ) : p ≤ p+q.U :=
  le_add_of_nonneg_right setup.u_nonneg

theorem raw_hi (p : ℝ) : p+q.U ≤ w p :=
  (add_le_add le_rfl U_le).trans (w_lo p)

variable {d₀ : K} {χ : Gap → KC} {s : Side}

theorem raw_unif (u : Disk q.U χ) (he : ExactPrice p d₀) :
    UniformZ (p+q.U) (fun z => χ (d₀⁻¹ • z)) :=
  rescale_unif u.uniform he.inv.price (by rw [neg_add_cancel_left])

theorem raw_bound (u : Disk q.U χ) (he : ExactPrice p d₀)
    (z) (hn : χ (d₀⁻¹ • z) ≠ 0) : Price p z.1 := by
  have hi : |z.1/d₀| ≤ 2 := by
    rw [div_eq_inv_mul]
    exact u.support hn
  have h := (Price.ofNat 2).of_abs_le (hi.trans (le_abs_self _))
  simpa only [zero_add, div_mul_cancel₀ _ he.ne_zero] using h.mul he.price

theorem raw_ball (u : Disk q.U χ) (he : ExactPrice p d₀) :
    Ball m p (rawK m d₀ χ) :=
  ⟨_, (raw_unif u he).mono' (raw_hi _), raw_bound u he, rfl⟩

theorem raw_smooth (u : Disk q.U χ) (he : ExactPrice p d₀) :
    Smooth (p+q.U) (rawK m d₀ χ) :=
  smooth_kernel (raw_unif u he) (raw_bound u he) (raw_lo _) (raw_hi _)

theorem raw_shell (u : Ann q.U s χ) (he : ExactPrice p d₀) (hd : 0 < d₀) :
    Shell m ⟨p, s⟩ (rawK m d₀ χ) := by
  refine ⟨_, (raw_unif u.toDisk he).mono' (raw_hi _), fun z hn => ?_, rfl⟩
  have lo : 1/2 ≤ s.sign * (z.1/d₀) := by
    rw [div_eq_inv_mul z.1]
    exact u.separation hn
  have hi : |z.1/d₀| ≤ 2 := by rw [div_eq_inv_mul]; exact u.support hn
  have e := lo.trans (le_abs_self _)
  rw [abs_mul, Side.abs_sign, one_mul] at e
  have fit := exact_ring he e hi
  rw [← mul_div_assoc, le_div_iff₀ hd] at lo
  exact ⟨fit.price, fun _ => fit.low, fun _ => (mul_pos (by positivity) hd).trans_le lo⟩

theorem edgeW_mat (g : Vec) (M : Mat) :
    Request.edgeW q.g χ d₀ (Request.atW g * M) = rawK hard d₀ χ ⋄ L g * M := rfl

theorem edgeV_mat (M : Mat) :
    Request.edgeV 0 χ d₀ M = M ⋄ rev (rawK soft d₀ χ) :=
  mat_ext fun _ _ => integralZ_congr' fun _ _ => mul_comm ..

theorem mass (p : ℝ) : ∃ M, Ball soft p M ∧ row M = 1 := by
  let u (x : K) := Hull.disk (x / mon p)
  have hu := (dyad_scale (ExactPrice.mon p) uniform_disk).fix_snd 0
  have supp (x) (hx : u x ≠ 0) : Price p x := by
    refine (Price.mon p).of_abs_le ?_
    by_contra! lt
    apply hx
    exact disk_zero (by
      rw [abs_div, le_div_iff₀ (abs_pos.mpr (mon_pos p).ne'), one_mul]
      exact lt.le)
  have pos : 0 < (∫ᶻ x, (u x).re) := by
    refine volumeZ_pos (x := 0) (integrableZ_volumeZ.mpr
      ⟨hu.re.lifts, p, fun x hx => supp x (fun h => hx (by simp only [h, KC.zero_re]))⟩) ?_ ?_
    · intro x
      unfold u
      rw [Hull.disk, KC.ofK_re]
      exact mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _)
    · unfold u
      rw [zero_div, disk_one, KC.one_re]
      · exact one_pos
      · rw [abs_zero]; positivity
  let c := ∫ᶻ x, u x
  have cn : c ≠ 0 := fun h => pos.ne'
    ((map_integralZ volumeZ u KC.reₗ).symm.trans (show c.re = 0 from h ▸ KC.zero_re))
  let v (x : K) := c⁻¹ * u x
  have b : Ball soft p (softK v) := ball_softK (.mul' (.const _) hu)
    (fun x hx => supp x (right_ne_zero_of_mul hx))
  refine ⟨_, b, (row_softK b).trans (vec_ext fun _ _ => ?_)⟩
  exact (mul_vol c⁻¹ u).symm.trans (inv_mul_cancel₀ cn)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair.Backend
