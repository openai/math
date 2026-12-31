module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Tunes.Echo
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Selection of outer widths and weights

Widths will be standard real numbers satisfying auxiliary separation conditions.
We need to avoid

* rational relations in the four frequencies;
* point spectrum resonance when both outer carriers on a ruling are combined;
* vanishing diagonal entries in the ground-source coefficient of the
  matrix pencil for single-mark harmonics.

We will use Baire on the space of four widths, varying one at a time.

including ADS locators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Tunes

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow KArith
open Pack ZoomCalc
open Point hiding residual
open scoped ComplexConjugate

open scoped Truss Static.Backing Point.Stage

namespace Clef

open Filter Topology

abbrev X := Outer → ℝ

/-- Frequency sum at an integer label. -/
def key (n : Outer → ℤ) (x : X) : ℝ := ∑ i, n i * x i

def pitch (a : Spoke) (f : ℝ) := a.e - Real.log f / 2

def Fresh (x : X) :=
  (∀ n, key n x = 0 → n = 0) ∧
  (∀ n (a : Spoke) (b : Outer → Spoke), 0 < key n x →
    key n x * pitch a (key n x) = ∑ i, n i * x i * pitch (b i) (x i) →
      Set.Subsingleton {i | n i ≠ 0})

/-! ## Baire argument -/

local notation "B" => _root_.residual X

section

theorem generic (p : X → Prop) :
    ∀ᶠ x in B, p x → ∀ᶠ y in 𝓝 x, y ∈ closure {x | p x} := by
  let s := closure {x | p x}
  have : sᶜ ∪ interior s ∈ B := by
    refine residual_of_dense_open
      ((isClosed_closure (s := {x | p x})).isOpen_compl.union isOpen_interior) ?_
    refine dense_iff_inter_open.mpr fun U hu ne => ?_
    by_cases h : U ⊆ s
    · exact ne.mono fun x m => ⟨m, .inr (interior_maximal h hu m)⟩
    obtain ⟨x, m, j⟩ := Set.not_subset.mp h
    exact ⟨x, m, .inl j⟩
  exact mem_of_superset this fun x e p => mem_interior_iff_mem_nhds.mp
    (e.resolve_left (not_not.mpr (subset_closure p)))

theorem generic_eq (f g : X → ℝ) :
    ∀ᶠ x in B, f x = g x →
      ∀ᶠ y in 𝓝 x, ContinuousAt f y → ContinuousAt g y → f y = g y := by
  refine (generic fun x => f x = g x).mono fun x p h => (p h).mono fun y m a b => ?_
  by_contra n
  exact mem_closure_iff_frequently.mp m (((a.sub b).eventually_ne (sub_ne_zero.mpr n)).mono
    fun _ h => sub_ne_zero.mp h)

variable {x : X}

theorem vary (x : X) (i : Outer) :
    Tendsto (Function.update x i) (𝓝 (x i)) (𝓝 x) := by
  have c : Continuous (Function.update x i) :=
    (continuous_update (A := fun _ => ℝ) i).comp
      ((continuous_const (y := x)).prodMk continuous_id)
  simpa using c.tendsto (x i)

theorem partial_sum {f : Outer → ℝ → ℝ} {i e} (d : HasDerivAt (f i) e (x i)) :
    HasDerivAt (fun t => ∑ j, f j (Function.update x i t j)) e (x i) := by
  let s := ∑ j ∈ Finset.univ.erase i, f j (x j)
  refine (d.add_const s).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun j h => by rw [Function.update_of_ne (Finset.mem_erase.mp h).1]

variable (n : Outer → ℤ)

theorem key_cont : Continuous (key n) := by unfold key; fun_prop

theorem key_partial (i : Outer) :
    HasDerivAt (fun t => key n (Function.update x i t)) (n i) (x i) :=
  partial_sum (f := fun j t => n j * t)
    (by simpa using (hasDerivAt_id' (x i)).const_mul (n i : ℝ))

theorem key_generic : ∀ᶠ x in B, key n x = 0 → n = 0 := by
  filter_upwards [generic_eq (key n) (fun _ => 0)] with x p h
  have j := (p h).mono fun _ e => e (key_cont n).continuousAt continuousAt_const
  funext i
  exact_mod_cast (key_partial (x := x) n i).unique
    ((hasDerivAt_const (x i) (0 : ℝ)).congr_of_eventuallyEq ((vary x i).eventually j))

def Pos (x : X) := ∀ i, 0 < x i

theorem Pos.eventually (p : Pos x) : ∀ᶠ y in 𝓝 x, Pos y :=
  eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (p i))

end

section
variable (n : Outer → ℤ) (a : Spoke) (b : Outer → Spoke)

theorem slope {f} (p : 0 < f) :
    HasDerivAt (fun t => t * pitch a t) (pitch a f - 1/2) f := by
  convert! (hasDerivAt_id' f).mul
    (((Real.hasDerivAt_log p.ne').div_const 2).const_sub a.e) using 1
  rw [one_mul, show f * -(f⁻¹ / 2) = -(1/2) by rw [mul_neg, ← mul_div_assoc, mul_inv_cancel₀ p.ne']]
  rfl

def left (x : X) := key n x * pitch a (key n x)

def right (x : X) := ∑ i, n i * x i * pitch (b i) (x i)

variable {n a b} {x : X}

theorem derivative (p : Pos x) (q : 0 < key n x) (e : left n a =ᶠ[𝓝 x] right n b)
    {i} (h : n i ≠ 0) :
    pitch (b i) (x i) = pitch a (key n x) := by
  have r : HasDerivAt (fun t => right n b (Function.update x i t))
      (n i * (pitch (b i) (x i) - 1/2)) (x i) := by
    unfold right
    simp only [mul_assoc]
    exact partial_sum (f := fun j t => n j * (t * pitch (b j) t))
      ((slope _ (p i)).const_mul _)
  have j := key_partial (x := x) n i
  have m : key n (Function.update x i (x i)) = key n x := by simp
  have l := (slope a (m.symm ▸ q)).comp _ j
  have d := l.unique (r.congr_of_eventuallyEq ((vary x i).eventually e))
  rw [mul_comm, m] at d
  exact sub_left_inj.mp (mul_left_cancel₀ (by exact_mod_cast h) d.symm)

variable (n a b)

theorem gap_generic :
    ∀ᶠ x in B, Pos x → 0 < key n x → left n a x = right n b x →
      Set.Subsingleton {i | n i ≠ 0} := by
  filter_upwards [generic_eq (left n a) (right n b)] with x h p q e
  have k := key_cont n
  have u := p.eventually.and (k.continuousAt.eventually (lt_mem_nhds q))
  have f : left n a =ᶠ[𝓝 x] right n b := by
    filter_upwards [u, h e] with y hy j
    refine j ((slope a hy.2).continuousAt.comp k.continuousAt) ?_
    unfold right
    simp only [mul_assoc]
    exact tendsto_finsetSum _ fun i _ => continuousAt_const.mul
      ((slope (b i) (hy.1 i)).continuousAt.comp
        (x := y) (f := fun x : X => x i) (continuous_apply i).continuousAt)
  intro i hi j hj
  by_contra ne
  have g : ∀ᶠ y in 𝓝 x, Pos y ∧ pitch (b i) (y i) = pitch (b j) (y j) := by
    filter_upwards [u, eventually_eventually_nhds.mpr f] with y m ef
    exact ⟨m.1, (derivative m.1 m.2 ef hi).trans (derivative m.1 m.2 ef hj).symm⟩
  obtain ⟨_, z, ⟨l, k⟩, v⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((vary x i).eventually g)
  obtain ⟨t, r, s⟩ := exists_between k
  obtain ⟨_, m⟩ := v ⟨l.trans r, s⟩
  rw [Function.update_self, Function.update_of_ne (Ne.symm ne), ← g.self_of_nhds.2] at m
  exact (sub_lt_sub_left (div_lt_div_of_pos_right
    (Real.log_lt_log (p i) r) (by norm_num : (0 : ℝ)<2)) _).ne m
end

def freq (z : ℝ) := (z^2)⁻¹

def wide (x : X) (i : Outer) := (Real.sqrt (x i))⁻¹

variable {x : X}

theorem wide_freq {z} (p : 0 < z) : (Real.sqrt (freq z))⁻¹ = z := by
  rw [freq, Real.sqrt_inv, Real.sqrt_sq p.le, inv_inv]

theorem Pos.z (p : Pos x) (i) : 0 < wide x i :=
  inv_pos.mpr (Real.sqrt_pos.mpr (p i))

theorem Pos.freq (p : Pos x) (i) : freq (wide x i) = x i := by
  rw [Clef.freq, Clef.wide, inv_pow, inv_inv, Real.sq_sqrt (p i).le]

theorem Pos.cont (p : Pos x) (i) : ContinuousAt (wide · i) x :=
  (continuous_apply i).continuousAt.sqrt.inv₀ (Real.sqrt_pos.mpr (p i)).ne'

def Spaced (D : ℝ) (x : X) :=
  ∀ i j : Outer, i.rank < j.rank → D * wide x i < wide x j

theorem spaced {D} (h : 1 < D) :
    ∃ x, ∀ᶠ y in 𝓝 x, Pos y ∧ Spaced D y := by
  let z i := (D+1)^Outer.rank i
  have a : 1 < D+1 := by karith [h]
  have b i : 0 < z i := pow_pos (zero_lt_one.trans a) _
  let x i := freq (z i)
  have p : Pos x := fun i => inv_pos.mpr (pow_pos (b i) _)
  refine ⟨x, p.eventually.and ?_⟩
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  refine (continuousAt_const.mul (p.cont i)).eventually_lt (p.cont j) ?_
  have r i : wide x i = z i := wide_freq (b i)
  simp only [Pi.mul_apply, r]
  calc
    _ < (D+1) * z i := mul_lt_mul_of_pos_right (by karith) (b i)
    _ ≤ _ := by
      unfold z
      rw [← pow_succ']
      exact pow_le_pow_right₀ a.le k

variable [Zoom]

def Dry (x : X) := ∀ (i j : Outer), i ≠ j → ∀ (n : ℕ), 2 ≤ n → ∀ a d,
  wide x j / wide x i ∈ Echo.goodSet a d 1 (Real.sqrt n)⁻¹

variable [Truss]

theorem dry_generic {i j : Outer} (h : i ≠ j) {r} (u : 0 < r) (v : r < 1) (a d : Spoke) :
    ∀ᶠ x in B, Pos x → wide x j / wide x i ∈ Echo.goodSet a d 1 r := by
  let f y := wide y j / wide y i
  let G := Echo.goodSet a d 1 r
  have g : IsOpen G := Echo.goodOpen _ _ one_pos u
  filter_upwards [generic (fun y => f y ∉ G)] with x m p
  by_contra bad
  have k : ∀ᶠ y in 𝓝 x, f y ∉ G := by
    filter_upwards [m bad, p.eventually] with y l q a
    have c : ContinuousAt f y := (q.cont j).div (q.cont i) (q.z i).ne'
    exact (mem_closure_iff_frequently.mp l) (by
      filter_upwards [c (g.mem_nhds a)] with _ b using not_not.mpr b)
  have z := p.z i
  have L := div_pos (p.z j) z
  let w t := freq (t * wide x i)
  have c : ContinuousAt w (f x) :=
    ((continuousAt_id.mul continuousAt_const).pow _).inv₀ (pow_pos (mul_pos L z) 2).ne'
  have wf : w (f x) = x j := by unfold w f; rw [div_mul_cancel₀ _ z.ne', p.freq]
  have T : Tendsto w (𝓝 (f x)) (𝓝 (x j)) := wf ▸ c
  obtain ⟨_, _, ⟨l, R⟩, s⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (T.eventually ((vary x j).eventually k))
  obtain ⟨_, e, E⟩ := exists_between R
  obtain ⟨t, ⟨t1, t2⟩, b⟩ := Echo.find a d u v L e
  have A : f (Function.update x j (w t)) = t := by
    unfold f wide
    rw [Function.update_self, Function.update_of_ne h,
      wide_freq (mul_pos (L.trans_le t1) z)]
    exact mul_div_cancel_right₀ _ z.ne'
  exact s ⟨l.trans_le t1, t2.trans_lt E⟩ (A.symm ▸ b)

theorem choose {D} (h : 1 < D) :
    ∃ x, Pos x ∧ Spaced D x ∧ Fresh x ∧ Dry x := by
  have := countable_spoke
  have g :=
    eventually_countable_forall.mpr fun n =>
    eventually_countable_forall.mpr fun a =>
    eventually_countable_forall.mpr fun b => gap_generic n a b
  have d : ∀ᶠ x in B, ∀ i j, i ≠ j → ∀ n : ℕ, 2 ≤ n → ∀ a b, Pos x →
      wide x j / wide x i ∈ Echo.goodSet a b 1 (Real.sqrt n)⁻¹ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun e => eventually_countable_forall.mpr fun n =>
      eventually_all.mpr fun m => eventually_countable_forall.mpr fun a =>
      eventually_countable_forall.mpr fun b => ?_
    have l : (1 : ℝ) < n := by exact_mod_cast m
    have k : 1 < Real.sqrt n := (Real.lt_sqrt zero_le_one).mpr (by simpa using l)
    exact dry_generic e (inv_pos.mpr (one_pos.trans k)) (inv_lt_one_of_one_lt₀ k) a b
  obtain ⟨x, s⟩ := spaced h
  have u := eventually_countable_forall.mpr key_generic
  obtain ⟨y, ⟨G, K, U⟩, p, j⟩ := ((mem_closure_iff_frequently.mp
    (dense_of_mem_residual (g.and (d.and u)) x)).and_eventually s).exists
  exact ⟨y, p, j, ⟨U, fun n a b => G n a b p⟩, fun i j e n m a b => K i j e n m a b p⟩

end Clef

/-! ## A countability lemma for the pencil -/

namespace Pitchfork

variable {ι : Type} [Fintype ι]

def spectralMap (D : ι → ℂ) (A : ℂ) (M : ι → ι → ℂ) : Module.End ℂ (ι → ℂ) where
  toFun v i := ((∑ j, M i j * v j) - A * v i) / D i
  map_add' u v := by
    ext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [add_sub_add_comm, add_div]
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← mul_div_assoc, mul_sub, Finset.mul_sum]
    simp only [mul_left_comm c]

theorem uncommon (D : ι → ℂ) (A : ℂ) (M : ι → ι → ℂ) (h : ∀ i, D i ≠ 0) :
    Set.Countable {r : ℝ | ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ i,
      r * D i * v i + (A * v i - ∑ j, M i j * v j) = 0} := by
  apply ((spectralMap D A M).finite_hasEigenvalue.countable.preimage Complex.ofReal_injective).mono
  rintro r ⟨v, n, p⟩
  open Module.End in
    refine hasEigenvalue_of_hasEigenvector
      (hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr ?_, n⟩)
  ext i
  apply (div_eq_iff (h i)).mpr
  rw [Pi.smul_apply, smul_eq_mul, mul_right_comm]
  linear_combination -(p i)

variable [Zoom] (D : ι → KC) (A : KC) (M : ι → ι → KC)

def blind : Set ℝ := {r | ∃ c : ι → KC,
  (∀ i, (c i).abs ≲ₖ 1) ∧ (¬ ∀ i, (c i).abs ≺ₖ 1) ∧ ∀ i,
    (↑(K.real r) * D i * c i + (A * c i - ∑ j, M i j * c j)).abs ≺ₖ 1}

theorem rare (h : ∀ i, (D i).abs ≐ₖ 1) (a : A.abs ≲ₖ 1) (m : ∀ i j, (M i j).abs ≲ₖ 1) :
    (blind D A M).Countable := by
  have lift {z : KC} (p : z.abs ≲ₖ 1) : ∃ r, Shadows z r :=
    limited_norm_iff.mp (limited_iff.mpr p)
  choose d hd using fun i => lift (h i).1
  obtain ⟨b, hb⟩ := lift a
  choose p hp using fun i j => lift (m i j)
  apply (uncommon d b p (fun i e => small_of_zero (e ▸ hd i) (h i).2)).mono
  rintro r ⟨c, f, k, t⟩
  choose v hv using fun i => lift (f i)
  refine ⟨v, fun e => k fun i => small_of_zero ((show v i = 0 from congrFun e i) ▸ hv i),
    fun i => ?_⟩
  refine Shadows.uniq ?_ (zero_of_small (t i))
  exact ((((Shadows.real r).ofK.mul (hd i)).mul (hv i)).add
    ((hb.mul (hv i)).sub (.sum fun j _ => (hp i j).mul (hv j))))

end Pitchfork

variable [Zoom]

namespace Size
variable {x y} (a : Size x)
include a

theorem ne : x ≠ 0 := a.pos.ne'

theorem mul (b : Size y) : Size (x*y) :=
  ⟨mul_pos a.pos b.pos, by kgrow [a.unit, b.unit]⟩

theorem sq : Size (x^2) := by simpa [pow_two] using a.mul a

theorem add_lim (p : 0 < y) (l : y ≲ₖ 1) : Size (x+y) :=
  ⟨add_pos a.pos p, by kgrow [a.pos, p, a.unit, l]⟩
end Size

namespace Clef

def scale (x : X) (i : Outer) := K.real (wide x i)

variable {x : X} (p : Pos x)

theorem Pos.size (p : Pos x) (i) : Size (scale x i) :=
  Echo.size_real (p.z i)

/-! ## Balancing stress and anisotropy

Cart weights are chosen at the requisite ratio from `parting`.
Then split a compensating pressure contribution between both radial weights.
We still have one real parameter — how that split is performed.
-/

def split : Bool → ℝ → ℝ
  | false, r => r
  | true, r => 1-r

variable (x) (E : K)

def knob (E : K) : Bool → K
  | false => 1
  | true => 1+E

def cartB (b) := knob E b * scale x (b, true)^2
def heat (b) := scale x (b, true) * cartB x E b * -chi true
def total := heat x E false + heat x E true
def radial (b) := total x E / (scale x (b, false) * chi false)

def kit (r : ℝ) : Kit where
  α := scale x
  b
    | (b, false) => K.real (split b r) * radial x E b
    | (b, true) => cartB x E b

section
variable {x E} {r : ℝ}
include p

theorem anis (b) : anisWeight (kit x E r) b = knob E b :=
  mul_div_cancel_right₀ _ (p.size (b, true)).sq.ne

theorem anis_le :
    E * anisWeight (kit x E r) false ≤ anisWeight (kit x E r) true := by
  rw [anis p, anis p, knob, knob, mul_one]
  karith

variable (q : 0 < E) (l : E ≲ₖ 1)
include q l

theorem cart_size (b) : Size (cartB x E b) := by
  refine Size.mul (x := knob E b) ?_ (p.size _).sq
  have one : Size 1 := ⟨one_pos, by kgrow []⟩
  cases b
  · exact one
  · exact one.add_lim q l

variable [Truss]

theorem heat_size (b) : Size (heat x E b) :=
  ((p.size _).mul (cart_size p q l _)).mul
    ⟨neg_pos.mpr chi_neg, by kgrow [chi_bound true]⟩

theorem radial_size (b) : Size (radial x E b) :=
  let h := heat_size p q l
  ((h false).add_lim (h true).pos (h true).unit.1).div
    ((p.size _).mul ⟨chi_pos, chi_bound false⟩)

theorem plain (g : r ∈ Set.Ioo (0 : ℝ) 1) : (kit x E r).Plain :=
  have m (i : Outer) : Size ((kit x E r).b i) := by
    rcases i with ⟨b, _|_⟩
    · refine (Echo.size_real (show 0 < split b r from ?_)).mul (radial_size p q l b)
      cases b
      · exact g.1
      · exact sub_pos.mpr g.2
    · exact cart_size p q l _
  ⟨fun i => (p.size i).pos, fun i => (p.size i).unit, fun i => (m i).pos, fun i => (m i).unit⟩

omit q l in
theorem pressure : Static.pressure (kit x E r) = 0 := by
  have A b :
      scale x (b, false) * (kit x E r).b (b, false) * chi false =
      K.real (split b r) * total x E := by
    have n := mul_ne_zero (p.size (b, false)).ne chi_pos.ne'
    dsimp only [kit, radial]
    rw [mul_left_comm (scale x _) (K.real _), mul_assoc, mul_right_comm (scale x _),
      mul_div_cancel₀ _ n]
  have B b :
      scale x (b, true) * (kit x E r).b (b, true) * chi true = -heat x E b := by
    rw [heat, mul_neg, neg_neg]
    rfl
  rw [Static.pressure, Fintype.sum_prod_type]
  change 2 * ∑ b, ∑ o, scale x (b, o) * _ * _ = 0
  simp only [Fintype.sum_bool, A, B, split, map_sub, map_one, total]
  ring
end

/-! ## Radial entries for an accidental resonance -/

variable [Truss]

omit [Truss] in
theorem size_root {n : ℕ} (m : 2 ≤ n) : Size (K.sqrt n) := by
  have h : 0 < (n : ℝ) := one_pos.trans (by exact_mod_cast m)
  simpa only [← K.sqrt_real, map_natCast] using Echo.size_real (Real.sqrt_pos.mpr h)

theorem rescale (a : Spoke) {s t z : K} (u : Size s) (v : Size t) (w : Size z) :
    Echo.bat a (s/z) (t/z) = Echo.bat a s t := by
  have h := (seed_tuned false).soft
  rw [Echo.bat, Echo.bat, splash, splash,
    haze_ratio h h a.soft (u.div w).pos (v.div w).pos,
    haze_ratio h h a.soft u.pos v.pos, div_div_div_cancel_right₀ w.ne]

include p in
theorem radial_entry (dry : Dry x) {i j} (h : i ≠ j)
    {n : ℕ} (m : 2 ≤ n) (a d : Spoke) :
    (Echo.bat a (scale x i) (scale x j) -
     Echo.bat d (scale x i / K.sqrt n) (scale x j)).abs ≐ₖ 1 := by
  have u := p.size i
  have v := p.size j
  have z := u.div (size_root m)
  constructor
  · unfold Echo.bat
    kgrow [splash_lim u v false a a, splash_lim z v false d d]
  · rw [← rescale a u v u, ← rescale d z v u, div_right_comm (scale x i) (K.sqrt _),
      div_self u.ne, one_div]
    have e := (dry _ _ h n m a d).2
    rw [map_one, map_div₀, map_inv₀, ← K.sqrt_real, map_natCast] at e
    exact e

variable (o : Outer)

def lin (z : K) (i j : Spoke) :=
  ↑(radial x E (!o.1)) * splash z (scale x (!o.1, false)) false j.state i.state

def con (z : K) (i j : Spoke) :=
  ↑(cartB x E (!o.1)) * splash z (scale x (!o.1, true)) true j.state i.state

omit [Truss] in
theorem sum_split (r : ℝ) (z : K) (i j : Spoke) :
    sheet (kit x E r) o.1 z j.state i.state =
      ↑(K.real (split (!o.1) r)) * lin x E o z i j + con x E o z i j := by
  rw [sheet, Fintype.sum_bool, KC.smul_def, KC.smul_def, lin, ← mul_assoc, ← KC.ofK_mul, add_comm]
  rfl

variable (a : Spoke) (n : ℕ)
local notation "S" => scale x o
local notation "T" => scale x o / K.sqrt n

def D (i) := lin x E o S a a - lin x E o (T) i i
def A := con x E o S a a
def M := con x E o (T)

def hazards : Set ℝ :=
  (split (!o.1)) ⁻¹' Pitchfork.blind
    (fun i : pile a n => D x E o a n i) (A x E o a)
    (fun i j => M x E o n i j)

section
variable {x E} {n} (m : 2 ≤ n) (dry : Dry x) (q : 0 < E) (l : E ≲ₖ 1)
include p q l

theorem con_lim {z} (h : Size z) (i j) : (con x E o z i j).abs ≲ₖ 1 := by
  unfold con
  kgrow [splash_lim h (p.size (!o.1, true)) true j i, (cart_size p q l (!o.1)).unit]

include m dry

theorem D_size (i) : (D x E o a n i).abs ≐ₖ 1 := by
  have ne : o ≠ (!o.1, false) := by rcases o with ⟨_|_, b⟩ <;> simp
  rw [D, lin, lin, ← mul_sub, ← Echo.bat, ← Echo.bat]
  kgrow [(radial_size p q l (!o.1)).unit, radial_entry x p dry ne m a i]

theorem hazards_countable : (hazards x E o a n).Countable := by
  refine (Pitchfork.rare _ _ _ (fun i => D_size p o a m dry q l _)
    (con_lim p o q l (p.size o) _ _)
    (fun i j => con_lim p o q l ((p.size o).div (size_root m)) _ _)).preimage ?_
  cases !o.1
  · exact fun _ _ => id
  · exact fun _ _ => sub_right_inj.mp

end

section
variable {x} {a} {n} (m : 2 ≤ n) (r : ℝ)
include p m

theorem fork (c : Spoke → KC) {i} (hi : i ∈ pile a n) :
    pencil (kit x E r) o a n c i =
      ↑(K.real (split (!o.1) r)) * D x E o a n i * c i +
      (A x E o a * c i - ∑ j ∈ pile a n, M x E o n i j * c j) := by
  simp only [pencil, sum_split, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem i hi]
  · change (_ + _) - (_ + ∑ j ∈ pile a n, M x E o n i j * c j) = _
    rw [add_sub_add_comm, ← sub_mul, ← mul_sub]
    rfl
  intro j hj ne
  rw [lin, splash_diagonal, mul_zero, mul_zero, zero_mul]
  · exact ((p.size o).div (size_root m)).pos
  · exact (p.size _).pos
  · exact (mem_cluster.mp hi).trans (mem_cluster.mp hj).symm
  · exact ne.symm
end

omit [Zoom] [Truss] in
theorem avoid {s : Set ℝ} (h : s.Countable) : ∀ᶠ x in residual ℝ, x ∉ s := by
  have g : ∀ᶠ x in residual ℝ, ∀ y ∈ s, x ≠ y :=
    (eventually_countable_ball h).mpr fun y _ =>
      residual_of_dense_open isClosed_singleton.isOpen_compl (dense_compl_singleton y)
  exact g.mono fun x n m => n x m rfl

variable {x E}
include p

theorem intact (dry : Dry x) (q : 0 < E) (l : E ≲ₖ 1) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, Intact (kit x E r) := by
  have := countable_spoke
  have g : ∀ᶠ r in residual ℝ, ∀ o a n, 2 ≤ n → r ∉ hazards x E o a n :=
    eventually_countable_forall.mpr fun o => eventually_countable_forall.mpr fun a =>
    eventually_countable_forall.mpr fun n => Filter.eventually_all.mpr fun m =>
      avoid (hazards_countable p o a m dry q l)
  obtain ⟨r, v, h⟩ := dense_iff_inter_open.mp (dense_of_mem_residual g)
    _ isOpen_Ioo (Set.nonempty_Ioo.mpr zero_lt_one)
  refine ⟨r, v, fun o a n m c b eq i j => ?_⟩
  by_contra d
  refine h o a n m ⟨fun i => c i, fun i => b i, fun tiny => d (tiny ⟨i, j⟩), fun u => ?_⟩
  have t := eq _ u.property
  rw [fork p E o m r c u.property, ← Finset.sum_attach] at t
  exact t

end Clef

/-- The fixed kit conditions used in harmonic detuning. -/
structure Played (k : Kit) : Prop where
  parted : Parted k
  intact : Intact k
  fresh : ∃ x : Clef.X, Clef.Pos x ∧ Clef.Fresh x ∧ k.α = Clef.scale x

open Clef in
theorem choose_kit [Truss] {D} (h : 1 < D) :
    ∃ k : Kit, k.Plain ∧ Played k ∧ Static.pressure k = 0 ∧
      ∀ i j : Outer, i.rank < j.rank → K.real D * k.α i < k.α j := by
  obtain ⟨x, p, d, f, c⟩ := Clef.choose h
  obtain ⟨E, q, l, t⟩ := parting
  obtain ⟨r, v, j⟩ := intact p c q l
  refine ⟨kit x E r, plain p q l v,
    ⟨t _ (anis_le p), j, x, p, f, rfl⟩, pressure p, fun a b e => ?_⟩
  have g := K.real_strictMono (d _ _ e)
  rw [map_mul] at g
  exact g

theorem separated {k : Kit} (p : k.Plain) {D} (h : 2 ≤ D)
    (s : ∀ i j : Outer, i.rank < j.rank → D * k.α i < k.α j)
    {i j} (n : i ≠ j) : k.α i - k.α j ≐ₖ 1 := by
  have g {i j : Outer} (e : j.rank < i.rank) : k.α i - k.α j ≐ₖ 1 := by
    have u := (mul_le_mul_of_nonneg_right h (p.scale_pos j).le).trans_lt (s _ _ e)
    have z : k.α j ≤ k.α i - k.α j := by karith [u]
    kgrow [p.scale i, p.scale j, p.scale_pos j, z]
  have inj : ∀ i j : Outer, i.rank = j.rank → i = j := by decide
  rcases lt_or_gt_of_ne (show j.rank ≠ i.rank from fun e => n (inj _ _ e.symm)) with e|e
  · exact g e
  rw [← neg_sub]
  kgrow [g e]

/-! ## Consequences for the outer terms in a label

A harmonic gets a sum of frequencies (each width converted to
frequency in broad screen units), and similarly a sum of frequency
times energy (relative to any chosen center). Call these frequency
and charge; `tail` refers here to all the outer species contributions.

Crucial features (for the standard integer labels):

* Tail frequency cannot cancel if any outer coefficient is nonzero.
* Thus relative to the outer cost center log(halo), the tail charge
  is controlled by tail frequency.
* Thus relative to any bounded cost center, tail charge *also*
  cannot cancel — at log(halo) times the scale.
* A return with only tail contributions must have singleton support,
  by choice of widths. For a return other than the carrier itself we
  would now have a multiple, ruled out by choice of weights.
-/

abbrev Tail := Outer → ℤ

/-- Outer charge scale. -/
def mistune : K := eta^2 * K.log halo

theorem appreciable {x r} (h : Shadows x r) (n : r ≠ (0 : ℝ)) : x ≐ₖ 1 :=
  ⟨limited_iff.mp h.limited, by kgrow [h.ne_zero n, limited_iff.mp (h.inv n).limited]⟩

theorem int_unit {n : ℤ} (e : n ≠ 0) : (n : K) ≐ₖ 1 :=
  appreciable (.intCast n) (by exact_mod_cast e)

theorem int_lim (n : ℤ) : (n : K) ≲ₖ 1 :=
  limited_iff.mp (Shadows.intCast n).limited

theorem hum : 1 ≺ₖ K.log halo := by
  rintro e
  obtain ⟨r, h⟩ := kbound_one_iff.mp e
  exact (log_large halo_large r).not_ge (le_of_abs_le h)

namespace Scene

variable (S : Scene)

def v (i : Species) := S.ν (S.W i)

def chime (m : Tail) := ∑ i, m i * S.v (.outer i)

def charge (m : Tail) (z : K) := ∑ i, m i * S.v (.outer i) * (S.cost (.outer i) - z)

structure May (m : Tail) : Prop where
  played : Played S.k
  ord : m ≠ 0 → S.P = false

theorem v_pos {i} (p : i ∈ present S.P) : 0 < S.v i := S.ν_pos (S.W_pos p)

theorem charge_move (m : Tail) (z y : K) :
    S.charge m z = S.charge m y + S.chime m * (y - z) := by
  rw [charge, charge, chime, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [← mul_add, sub_add_sub_cancel]

theorem charge_zero (z) : S.charge 0 z = 0 := by simp [charge]

theorem chime_zero : S.chime 0 = 0 := by simp [chime]

theorem ν_rel {s t} : S.ν s / S.ν t = ((s/t)^2)⁻¹ := by
  rw [ν, ν, ← inv_div', ← div_pow, d, d, div_div_div_cancel_right₀ S.screen_pos.ne']

theorem ν_root {t} (n : ℕ) : S.ν (t/K.sqrt n) = n * S.ν t := by
  rw [ν, d, div_right_comm, div_pow, K.sq_sqrt (by positivity), inv_div,
    div_eq_mul_inv, ν, d]

theorem v_outer (o : S.P = false) (i) : S.v (.outer i) ≐ₖ eta^2 := by
  unfold eta v ν d
  kgrow [S.screen_unit o, (S.outer o i).size]

theorem ν_sync {s t} (p : 0 < s) (q : 0 < t) (h : S.ν s ≐ₖ S.ν t) : s ≐ₖ t := by
  unfold ν d at h
  kgrow [h, p, q, S.screen_pos]

theorem ν_dif {s t} (p : 0 < s) (q : 0 < t) (h : S.ν s ≐ₖ S.ν t) :
    (s - t) / t ≲ₖ (S.ν s - S.ν t) / S.ν t := by
  rw [sub_div (S.ν _), div_self (S.ν_pos q).ne', S.ν_rel, ← inv_pow, inv_div,
    div_pow, div_sub_one (pow_pos p 2).ne', sq_sub_sq, ← neg_sub s t]
  kgrow [S.ν_sync p q h, p, q]

def baseNote := K.log halo + offset

open Clef

theorem outer_pitch {s e r} (p : 0 < s)
    (k : Shadows (S.ν s / S.ν halo) r) (n : r ≠ 0)
    {a : Spoke} (h : Shadows (level s e) a.e) :
    Shadows (e-baseNote) (pitch a r) := by
  have d := h.sub ((k.log n).div (show Shadows (2 : K) (2 : ℝ) from Shadows.ofNat 2) two_ne_zero)
  rw [S.ν_rel, K.log_inv, K.log_pow, K.log_div p.ne' halo_pos.ne', level] at d
  push_cast at d
  unfold baseNote
  convert! d using 1
  karith

section
variable (o : S.P = false) {x} (p : Clef.Pos x) (r : S.k.α = scale x)
include o p r

theorem mark (i) : Shadows (S.v (.outer i) / S.ν halo) (x i) := by
  have w := S.outer_scale o i
  rw [r] at w
  rw [v, S.ν_rel, ← p.freq]
  exact ((shadow_like (Shadows.real _) w.like.diff).pow 2).inv (pow_pos (p.z i) _).ne'

theorem key (m) : Shadows (S.chime m / S.ν halo) (Clef.key m x) := by
  rw [chime, Finset.sum_div]
  exact Shadows.sum fun i _ => by rw [mul_div_assoc]; exact (Shadows.intCast _).mul (S.mark o p r i)

theorem mass_pitch [Truss] (m) : Shadows (S.charge m baseNote / S.ν halo)
    (∑ i, m i * x i * pitch (pick i.2) (x i)) := by
  rw [charge, Finset.sum_div]
  refine Shadows.sum fun i _ => ?_
  have g := S.mark o p r i
  rw [mul_div_right_comm, mul_div_assoc]
  exact ((Shadows.intCast _).mul g).mul
    (S.outer_pitch (S.outer o i).pos g (p i).ne' (S.sail_outer o i).sees)
end

theorem ν_halo (o : S.P = false) : S.ν halo ≐ₖ eta^2 := by
  unfold ν d eta; kgrow [S.screen_unit o]

namespace May
open scoped Static.OTame
variable {S} {m} (f : S.May m)
include f

theorem full (n : m ≠ 0) : S.chime m ≐ₖ eta^2 := by
  obtain ⟨_, p, j, r⟩ := f.played.fresh
  have o := f.ord n
  kgrow [appreciable (S.key o p r m) (mt (j.1 m) n), S.ν_halo o, S.ν_pos halo_pos]

theorem small : S.chime m ≲ₖ eta^2 := by
  by_cases n : m = 0
  · rw [n, S.chime_zero]; exact KBound.zero
  · exact (f.full n).1

theorem tone (i) : m i * S.v (.outer i) ≲ₖ S.chime m := by
  by_cases n : m = 0
  · simp [n, KBound.zero]
  kgrow [f.full n, S.v_outer (f.ord n) i, int_lim (m i)]

variable [Truss]

theorem low (n : m ≠ 0) : S.charge m baseNote ≲ₖ S.chime m := by
  obtain ⟨_, p, _, r⟩ := f.played.fresh
  have o := f.ord n
  otame [S.ν_halo o, f.full n, S.ν_pos halo_pos,
    limited_iff.mp (S.mass_pitch o p r m).limited]

theorem loud {z} (n : m ≠ 0) (h : z ≲ₖ 1) :
    S.charge m z ≐ₖ mistune := by
  rw [S.charge_move m z baseNote, mistune]
  unfold baseNote at *
  have l : S.charge m (K.log halo + offset) ≲ₖ S.chime m := f.low n
  otame [l, f.full n, h, hum, offset_bound]

theorem volume {z} (h : S.P = false → z ≲ₖ 1) : S.charge m z ≲ₖ mistune := by
  by_cases n : m = 0
  · rw [n, S.charge_zero]; exact KBound.zero
  · exact (f.loud n (h (f.ord n))).1

section
variable {s e} (pos : 0 < s) (v : S.ν s = S.chime m) (balance : S.charge m e = 0)
include pos v

omit f [Truss] in
theorem nonzero : m ≠ 0 :=
  fun n => (S.ν_pos pos).ne' (v.trans (by rw [n, S.chime_zero]))

omit [Truss] in
theorem width : S.OuterWidth s :=
  let n := nonzero pos v
  let o := f.ord n
  ⟨o, pos, S.ν_sync pos halo_pos (v ▸ (f.full n).trans (S.ν_halo o).symm)⟩

include balance

omit f pos [Truss] in
theorem note : S.charge m baseNote = S.ν s * (e-baseNote) := by
  rw [S.charge_move m baseNote e, balance, zero_add, v]

theorem lim : e - K.log s ≲ₖ 1 := by
  have w := f.width pos v
  have l := f.low (nonzero pos v)
  rw [note v balance, ← v] at l
  rw [← sub_add_sub_cancel e baseNote _, ← sub_add_sub_cancel baseNote (K.log halo) _,
    ← K.log_div halo_pos.ne' pos.ne']
  have t : baseNote - K.log halo = offset := add_sub_cancel_left ..
  otame [t, l, S.ν_pos pos, offset_bound,
    log_lim (div_pos halo_pos pos) (by otame [w.size, pos])]

variable {b : Bool}

theorem support {e' y} (px : S.Probe b s e' y) (near : e' - e ≺ₖ 1) :
    Set.Subsingleton {i | m i ≠ 0} := by
  obtain ⟨x, p, h, r⟩ := f.played.fresh
  have w := f.width pos v
  have o := w.ord
  have n := mt (h.1 m) (nonzero pos v)
  have k := S.key o p r m
  rw [← v] at k
  have g := lt_of_le_of_ne (k.nonneg (div_pos (S.ν_pos pos) (S.ν_pos halo_pos)).le) (Ne.symm n)
  obtain ⟨a, t, _⟩ := px.find (w.wide b) (by
    rw [← sub_add_sub_cancel e' e]
    exact near.bound.add (f.lim pos v balance))
  refine h.2 m a (fun i => pick i.2) g ?_
  have P := S.outer_pitch pos k n t
  refine Shadows.uniq ?_ (S.mass_pitch o p r m)
  rw [note v balance, mul_div_right_comm]
  refine k.mul (shadow_like P ?_)
  rw [sub_sub_sub_cancel_right, ← neg_sub]
  otame [near]

theorem single (side : ∀ i, m i ≠ 0 → i.1 = b)
    (fail : ¬ S.Pass b s e 1) :
    ∃ i, m i = 1 ∧ ∀ j ≠ i, m j = 0 := by
  have w := f.width pos v
  obtain ⟨e', y, px, d⟩ := S.extract (S.wing_wide (w.wide b) (f.lim pos v balance))
    one_pos (by otame [halo_mist]) fail
  obtain ⟨i, h⟩ := Function.ne_iff.mp (nonzero pos v)
  have g := f.support pos v balance px (by otame [d, eta_tiny])
  have off (j) (n : j ≠ i) : m j = 0 := by_contra fun l => n (g l h)
  refine ⟨i, ?_, off⟩
  rw [chime, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro j _ n; simp [off j n])] at v
  rw [charge, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro j _ n; simp [off j n]), ← v] at balance
  have a := S.ν_pos pos
  have c := sub_eq_zero.mp ((mul_eq_zero.mp balance).resolve_left a.ne')
  have wt := (S.outer w.ord i).pos
  have z : 0 < m i := by
    have : 0 < (m i : K) :=
      pos_of_mul_pos_left (v ▸ a) (S.ν_pos wt).le
    exact_mod_cast this
  by_contra n
  let u := (m i).toNat
  have U : 2 ≤ u := by omega
  rw [← side i h] at px
  refine px.no_outer w ⟨U, ?_, ?_⟩ f.played.intact
  · have eq : S.ν (S.W (.outer i) / K.sqrt u) = S.ν s := by
      rw [S.ν_root, v, show (u : K) = m i from by exact_mod_cast Int.toNat_of_nonneg z.le]
      rfl
    have root := Clef.size_root U
    have p := div_pos wt root.pos
    have l := S.ν_dif pos p (by rw [eq])
    rw [eq, sub_self, zero_div] at l
    otame [wt, p, mu_pos, l]
  · rw [c]
    otame [d, show mu^2 = eta from mu_sq, eta_tiny]
end

end May
end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Tunes
