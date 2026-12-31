module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Score.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Fiber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Square-free jets for variations

The physical plane uses variations of Einstein defined via
directions in the space of fields, and complexification of real
multilinear expressions. Here we connect this with our square-free
jet calculation.

* `Leafset`: take six variations, regarded as coefficients
  of three parameters and their pairwise products (square-free).
  Bundle all their jets, and that of the real background, in a patch.
* `Leafset.Good.leaf`, `.pair`, `.tip`: Einstein of this patch, read
  at a nonempty slot, gives exactly the corresponding sum of
  complexified variations. Proof by taking twelve real affine
  parameters and Taylor expanding the ring of regular parameter-germs
  at zero into our slot ring. Leibniz on this ring homomorphism
  includes the mixed terms.
* Specialize to Rosen perturbations, where derivatives away from
  the radial variable act by frequency multipliers; sparse physical
  jets (`Lit`, `osc_metric`).
* `Session`: group our variation data; constraints and stress now
  stated with slots. `session_leaf`, `session_played`: reduction
  to Sessions for the zero and kernel theorems.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Score

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped Matrix

open ZoomCalc

@[expose] public section

variable [Zoom]

structure Leafset where
  metric : Col 4 K → Sq 4 K
  sound : Row → Sound

namespace Leafset

variable (q : Leafset) (x : Col 4 K)

structure Good : Prop where
  metric : HolAt q.metric x
  sound (r) : HolAt (q.sound r) x
  det : (q.metric x).det ≠ 0

open EE.Spot

def root : RJet KC :=
  (⟨q.metric x, dm q.metric x, ddm q.metric x⟩ : RJet K).map (algebraMap K KC)

def row (r : Row) : RJet KC :=
  ⟨q.sound r x, dm (q.sound r) x, ddm (q.sound r) x⟩

def patch : Patch KC :=
  ⟨q.root x, fun i => q.row x (.leaf i), fun i => q.row x (.pair i)⟩

def test (g : Col 4 K → Sq 4 K) : Sq 4 K := einstein 0 g x

end Leafset
end

/-! ## Taylor homomorphism -/

namespace Bridge

abbrev Knob := Row × Bool

open Row

section
open scoped TensorRing.Gen

variable {R S : Type} [CommRing R] [Algebra ℚ R] [Field S]

variable (d : EE.CoordD Knob R) (e : R →+* S) (w : Bool → S)

def one (i : Row) (a : R) := ∑ b, w b * e (d (i, b) a)
def two (i j : Row) (a : R) := ∑ b, ∑ c, w b * w c * e (d (i, b) (d (j, c) a))

def three (i j k : Row) (a : R) :=
  ∑ b, ∑ c, ∑ l, w b * w c * w l * e (d (i, b) (d (j, c) (d (k, l) a)))

local notation "F" => one d e w
local notation "G" => two d e w
local notation "H" => three d e w

lemma two_symm (i j : Row) (a : R) : G i j a = G j i a := by
  unfold two
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [d.commute, mul_comm (w b)]

variable [CharZero S]

lemma one_mul (i) (a b) : F i (a * b) = e a * F i b + F i a * e b := by
  simp only [one, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  tensor_ring

lemma two_mul (i j) (a b) : G i j (a * b) = e a * G i j b + G i j a * e b +
    F i a * F j b + F j a * F i b := by
  simp only [two, one, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  tensor_ring

lemma three_mul (i j k) (a b) :
    H i j k (a * b) = e a * H i j k b + H i j k a * e b +
      (F i a * G j k b + G j k a * F i b) +
      (F j a * G k i b + G k i a * F j b) +
      (F k a * G i j b + G i j a * F k b) := by
  rw [two_symm _ _ _ k i a, two_symm _ _ _ k i b]
  simp only [three, two, one, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  tensor_ring

def raw (a : R) : Slot S :=
  ⟨e a, fun i => F (.leaf i) a,
    fun i => F (pair i) a + G (.leaf (i + 1)) (.leaf (i + 2)) a,
    H (.leaf 0) (.leaf 1) (.leaf 2) a + ∑ i, G (.leaf i) (pair i) a⟩

omit [CharZero S] in
lemma raw_add (a b : R) :
    raw d e w (a + b) = raw d e w a + raw d e w b := by
  have s i : F i (a + b) = F i a + F i b := by
    simp only [one, map_add, mul_add, Finset.sum_add_distrib]
  have u i j : G i j (a + b) = G i j a + G i j b := by
    simp only [two, map_add, mul_add, Finset.sum_add_distrib]
  have t i j k : H i j k (a + b) = H i j k a + H i j k b := by
    simp only [three, map_add, mul_add, Finset.sum_add_distrib]
  apply Slot.ext <;> simp [raw, s, u, t, Finset.sum_add_distrib]
  · exact fun _ => add_add_add_comm ..
  · exact add_add_add_comm ..

lemma raw_mul (a b : R) :
    raw d e w (a * b) = raw d e w a * raw d e w b := by
  apply Slot.ext
  · exact map_mul e a b
  · intro i; exact one_mul d e w (.leaf i) a b
  · intro i
    rw [Slot.pair_mul]
    simp only [raw, two_mul, one_mul]
    ring
  · rw [Slot.tip_mul]
    simp [raw, sum3, Fin.sum_univ_three, three_mul, two_mul]
    ring

def taylor : R →+* Slot S where
  toFun := raw d e w
  map_zero' := by apply Slot.ext <;> simp [raw, one, two, three]
  map_one' := by apply Slot.ext <;> simp [raw, one, two, three]
  map_add' := raw_add d e w
  map_mul' := raw_mul d e w

end

local instance : Fintype Row := by
  classical
  refine Fintype.ofSurjective (fun p : Fin 3 × Bool => if p.2 then Row.leaf p.1 else pair p.1) ?_
  rintro (i|i)
  · exact ⟨(i, true), rfl⟩
  · exact ⟨(i, false), rfl⟩

local instance : DecidableEq Row := Classical.typeDecidableEq _

open Cal EE.Spot EE.Spot.Fiber

variable [Zoom]

/-! ## Germs in settings-space -/

abbrev Settings := Knob → K
def weight : Bool → KC
  | false => 1
  | true => KC.I

def part : Bool → KC →ₗ[K] K
  | false => KC.reₗ
  | true => KC.imₗ

def affine (x : K) (s : Row → KC) (a : Settings) : K :=
  x + ∑ k, a k * part k.2 (s k.1)

section

variable [ZoomTheory]
abbrev R := Fiber (0 : Settings) K
def ev : R →+* KC := (algebraMap K KC).comp value
def expansion : R →+* Slot KC := taylor (coord _) ev weight

lemma ev_rep {b : R} {f} (h : Rep b f) : ev b = (f 0 : KC) := by
  simp [ev, h.value_eq]

lemma nice_affine (x s a) : nice (affine x s) a :=
  (nice_const _).add (nice_sum fun k => (nice_proj k).mul (nice_const _))

lemma D_affine (x s k) :
    D k (affine x s) = fun _ => part k.2 (s k.1) := by
  funext a
  unfold affine
  have h (i : Knob) : nice (fun b => b i * part i.2 (s i.1)) a :=
    (nice_proj i).mul (nice_const _)
  rw [D_add (nice_const _) (nice_sum h), D_const, zero_add, D_sum h]
  simp [D_mul (nice_proj _) (nice_const _), D_proj, D_const]

lemma affine_image (x s) (b : R) (h : Rep b (affine x s)) :
    expansion b = ⟨x, fun i => s (.leaf i), fun i => s (.pair i), 0⟩ := by
  have h₀ : ev b = x := by simp [ev_rep h, affine]
  have h₁ k : ev (coord _ k b) = part k.2 (s k.1) := by
    rw [ev_rep (h.deriv k), D_affine]
  have h₂ k l : coord _ k (coord _ l b) = 0 := by
    refine (((h.deriv l).deriv k).iff Rep.zero).mpr (Filter.Eventually.of_forall fun a => ?_)
    rw [D_affine, D_const]
  have hL i : one (coord _) ev weight i b = s i := by
    apply KC.ext <;> simp [one, h₁, weight, part]
  change raw _ _ _ _ = _
  simp [raw, h₀, hL, two, three, h₂]

end

open Filter

abbrev Pt := Col 4 K

/-! ## Lines persist through spatial differentiation -/

structure Lines (x : Pt) (g : Pt → K) (s : Row → Pt → KC) (f : Settings → Pt → K) : Prop where
  root : nice g x
  waves (r) : nice (s r) x
  shape (a) : f a =ᶠ[hood x] (fun y => affine (g y) (fun r => s r y) a)

section

variable [ZoomTheory]
variable {x : Pt} {g : Pt → K} {s : Row → Pt → KC} {f : Settings → Pt → K}

lemma Lines.der [ArcTheory] (h : Lines x g s f) (i) :
    Lines x (D i g) (fun r => D i (s r)) (fun a => D i (f a)) where
  root := h.root.diff _
  waves r := (h.waves r).diff _
  shape a := by
    have hh : ∀ᶠ y in hood x, ∀ r, nice (s r) y :=
      Filter.eventually_all.mpr fun r => (h.waves r).eventually
    filter_upwards [h.root.eventually, hh, hood_hood (h.shape a).symm] with y hy hs he
    have hp (j : Knob) : nice (fun z => part j.2 (s j.1 z)) y :=
      (nice_zoom.mp (hs j.1)).linear _
    have hu (j : Knob) : nice (fun z => a j * part j.2 (s j.1 z)) y :=
      (nice_const _).mul (hp j)
    unfold affine at *
    rw [← D_congr (hy.add (nice_sum hu)) he i, D_add hy (nice_sum hu), D_sum hu]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [D_const_mul _ (hp j)]
    exact congrArg (a j * ·) ((nice_zoom.mp (hs j.1)).difZ_linear (part j.2) _)

lemma Lines.aff (h : Lines x g s f) :
    (fun a => f a x) = affine (g x) (fun r => s r x) :=
  funext fun a => hood_self (h.shape a)

lemma Lines.rep (h : Lines x g s f) : Rep (germ 0 (fun a => f a x)) (fun a => f a x) := by
  rw [h.aff]
  exact Fiber.rep (nice_affine ..)

lemma Lines.expand (h : Lines x g s f) :
    expansion (germ 0 (fun a => f a x)) =
      ⟨g x, fun i => s (.leaf i) x, fun i => s (.pair i) x, 0⟩ := by
  apply affine_image (g x) (fun r => s r x)
  nth_rw 1 [← h.aff]
  exact h.rep

end

/-! ## Metric pencil; its Einstein expansion -/

abbrev Field4 := Pt → Sq 4 K

variable (q : Leafset)

def variation (k : Knob) : Field4 := fun y => (q.sound k.1 y).map (part k.2)

def family (a : Settings) : Field4 := q.metric + ∑ k, a k • variation q k

lemma family_zero : family q 0 = q.metric := by simp [family]

lemma family_add (a : Settings) (k : Knob) (t : K) :
    family q (a + t • Pi.single k 1) = family q a + t • variation q k := by
  simp [family, add_smul, Finset.sum_add_distrib, Pi.single_apply, add_assoc]

variable {q} {x : Pt}

lemma lines (h : q.Good x) (i j) :
    Lines x (fun y => q.metric y i j) (fun r y => q.sound r y i j)
      (fun a y => family q a y i j) where
  root := niceM_zoom.mpr h.metric i j
  waves r := niceM_zoom.mpr (h.sound r) i j
  shape a := Eventually.of_forall fun y => by simp [family, variation, Matrix.sum_apply, affine]

variable [ZoomTheory]

def matGerm (f : Settings → Sq 4 K) : Sq 4 R :=
  Matrix.of fun i j => germ 0 (fun a => f a i j)

def board (q : Leafset) (x : Pt) : RJet R :=
  ⟨matGerm (fun a => family q a x),
    fun i => matGerm fun a => dm (family q a) x i,
    fun i j => matGerm fun a => ddm (family q a) x i j⟩

section

variable (h : q.Good x)
include h

lemma repG : RepM (board q x).g (fun a => family q a x) :=
  fun i j => (lines h i j).rep

omit [ZoomTheory] in
lemma det_zero : (family q 0 x).det ≠ 0 := by rw [family_zero]; exact h.det

lemma unit : IsUnit (board q x).g.det := (repG h).det.isUnit (det_zero h)

variable [ArcTheory]

lemma repD (k) : RepM ((board q x).d k) (fun a => dm (family q a) x k) :=
  fun i j => ((lines h i j).der k).rep

lemma repDD (k l) :
    RepM ((board q x).dd k l) (fun a => ddm (family q a) x k l) :=
  fun i j => (((lines h i j).der l).der k).rep

lemma repEin : RepM (board q x).ein (fun a => Leafset.test x (family q a)) :=
  (rel 0).einstein_pi (p := 0)
    (dg' := fun a => dm (family q a) x)
    (ddg' := fun a => ddm (family q a) x)
    Rep.zero (repG h) ((repG h).inv (det_zero h)) (repD h) (repDD h)

lemma board_expand : (board q x).map expansion = (q.patch x).bundle := by
  apply RJet.ext
  · exact Matrix.ext fun i j => (lines h i j).expand
  · exact funext fun k => Matrix.ext fun i j => ((lines h i j).der k).expand
  · funext k l
    exact Matrix.ext fun i j => (((lines h i j).der l).der k).expand

lemma patch_unit : IsUnit (q.patch x).bundle.g.det := by
  have hu := (unit h).map expansion
  rw [RingHom.map_det] at hu
  rw [← board_expand h]
  exact hu

lemma patch_ein : (q.patch x).ein = (board q x).ein.map expansion := by
  rw [Patch.ein, ← board_expand h]
  exact RJet.map_ein _ _ (unit h)

end

/-! ## Calculating Taylor coefficients as variations -/

def HasTest (q : Leafset) (s : Sq 4 R) (f : Field4 → Sq 4 K) : Prop :=
  RepM s (fun a => f (family q a))

section

variable {s : Sq 4 R} {f : Field4 → Sq 4 K}
variable (h : HasTest q s f)
include h

namespace HasTest

lemma der (k : Knob) :
    HasTest q (s.map (coord _ k)) (fun g => difZ f g (variation q k)) := by
  intro i j
  refine ((h i j).deriv k).congr ?_
  filter_upwards [h.nice.eventually] with a ha
  rw [← ha.difZ_D]
  have he : difZ (fun a => f (family q a)) a (Pi.single k 1) =
      difZ f (family q a) (variation q k) :=
    difZ_congr_line (Eventually.of_forall fun t => by rw [family_add])
  rw [he]

lemma val (i j) : ev (s i j) = f q.metric i j := by
  rw [ev_rep (h i j)]
  simp only [family_zero]

lemma der1 (k) (i j) :
    ev (coord _ k (s i j)) = difZ f q.metric (variation q k) i j :=
  (h.der k).val i j

lemma der2 (k l) (i j) :
    ev (coord _ k (coord _ l (s i j))) =
      difZ (fun g => difZ f g (variation q l)) q.metric (variation q k) i j :=
  ((h.der l).der k).val i j

lemma der3 (k l m) (i j) :
    ev (coord _ k (coord _ l (coord _ m (s i j)))) =
      difZ (fun g => difZ (fun g' => difZ f g' (variation q m)) g (variation q l))
        q.metric (variation q k) i j :=
  (((h.der m).der l).der k).val i j

end HasTest
end

section
omit [ZoomTheory]
variable (q : Leafset)

lemma pack_apply (x y : Sq 4 K) (i j) :
    (Tint.pack x y : Sq 4 KC) i j = KC.mk (x i j) (y i j) := rfl

lemma vfalse (k) : variation q (k, false) = Tint.re (q.sound k) := rfl
lemma vtrue (k) : variation q (k, true) = Tint.im (q.sound k) := rfl

lemma wt1 (f : Field4 → Sq 4 K) (r) (i j) :
    ∑ b, weight b * f (variation q (r, b)) i j =
      tint f (q.sound r) i j := by
  apply KC.ext <;> simp [tint, pack_apply, vfalse, vtrue, weight]

lemma wt2 (f : Field4 → Field4 → Sq 4 K) (r s) (i j) :
    ∑ b, ∑ c, weight b * weight c *
      f (variation q (r, b)) (variation q (s, c)) i j =
    tint2 f (q.sound r) (q.sound s) i j := by
  apply KC.ext <;> simp [tint2, pack_apply, vfalse, vtrue, weight]
  ring

lemma wt3 (f : Field4 → Field4 → Field4 → Sq 4 K) (r s t) (i j) :
    ∑ b, ∑ c, ∑ d, weight b * weight c * weight d *
      f (variation q (r, b)) (variation q (s, c)) (variation q (t, d)) i j =
    tint3 f (q.sound r) (q.sound s) (q.sound t) i j := by
  apply KC.ext <;> simp [tint3, pack_apply, vfalse, vtrue, weight] <;> ring

end

namespace HasTest

variable {s : Sq 4 R} {f : Field4 → Sq 4 K}
variable (h : HasTest q s f)
include h

lemma first (u) (i j) :
    one (coord _) ev weight u (s i j) =
      var1 f q.metric (q.sound u) i j := by
  rw [var1, ← wt1]
  simp only [one, h.der1]

lemma second (u v) (i j) :
    two (coord _) ev weight u v (s i j) =
      var2 f q.metric (q.sound u) (q.sound v) i j := by
  rw [var2, ← wt2]
  simp only [two, h.der2]

lemma third (u v w) (i j) :
    three (coord _) ev weight u v w (s i j) =
      var3 f q.metric (q.sound u) (q.sound v) (q.sound w) i j := by
  rw [var3, ← wt3]
  simp only [three, h.der3]

lemma pair (k) (i j) :
    (expansion (s i j)).pair k =
      var1 f q.metric (q.sound (.pair k)) i j +
      var2 f q.metric (q.sound (.leaf (k + 1))) (q.sound (.leaf (k + 2))) i j := by
  rw [← h.first, ← h.second]
  rfl

lemma tip (i j) :
    (expansion (s i j)).tip =
      var3 f q.metric (q.sound (.leaf 0)) (q.sound (.leaf 1)) (q.sound (.leaf 2)) i j +
      ∑ k, var2 f q.metric (q.sound (.leaf k)) (q.sound (.pair k)) i j := by
  simp only [← h.third, ← h.second]
  rfl

end HasTest

lemma test [ArcTheory] (h : q.Good x) : HasTest q (board q x).ein (Leafset.test x) := repEin h

end Bridge

public section

namespace Leafset.Good

variable [Zoom] [Cal.ZoomTheory] [ArcTheory]
variable {q : Leafset} {x : Col 4 K} (h : q.Good x)
include h

theorem unit : IsUnit (q.patch x).bundle.g.det := Bridge.patch_unit h

theorem leaf (i) : rows (.leaf i) (q.patch x).ein =
    var1 (test x) q.metric (q.sound (.leaf i)) := by
  rw [Bridge.patch_ein h]
  exact Matrix.ext fun _ _ => (Bridge.test h).first (.leaf i) _ _

theorem pair (i) : rows (.pair i) (q.patch x).ein =
    var1 (test x) q.metric (q.sound (.pair i)) +
    var2 (test x) q.metric (q.sound (.leaf (i + 1))) (q.sound (.leaf (i + 2))) := by
  rw [Bridge.patch_ein h]
  exact Matrix.ext fun _ _ => (Bridge.test h).pair i _ _

theorem tip : cubic (q.patch x).ein =
    var3 (test x) q.metric (q.sound (.leaf 0)) (q.sound (.leaf 1)) (q.sound (.leaf 2)) +
    ∑ i, var2 (test x) q.metric (q.sound (.leaf i)) (q.sound (.pair i)) := by
  rw [Bridge.patch_ein h]
  apply Matrix.ext; intro i j
  rw [Matrix.add_apply, Matrix.sum_apply]
  exact (Bridge.test h).tip i j

end Leafset.Good

end

@[expose] public section

open Set Filter Cal EE.Spot

variable [Zoom]
variable {Z z : K}

/-! ## Tools at a closed interval -/

lemma near_interval (hz : z ∈ Ioo 0 Z) : NearZ z (Ioo 0 Z) := by
  have hpos : 0 < min z (Z - z) := lt_min hz.1 (sub_pos.mpr hz.2)
  obtain ⟨p, hp⟩ := exists_low hpos.ne'
  refine ⟨p, fun y hy => ?_⟩
  have h := (mem_disc.mp hy).abs_lt hp
  rw [abs_of_pos hpos, lt_min_iff, abs_lt, abs_lt] at h
  constructor <;> linarith [h.1.1, h.2.2]

lemma meet_interval (hZ : 0 < Z) (hz : z ∈ Icc 0 Z) (p : ℝ) :
    ∃ y ∈ disc p z, y ∈ Ioo 0 Z := by
  obtain ⟨q, hq⟩ := exists_mon_lt hZ
  obtain ⟨r, hr⟩ := exists_gt (max p q)
  obtain ⟨hpr, hqr⟩ := max_lt_iff.mp hr
  have hp := (Price.mon r).high hpr
  have hm := (mon_strictAnti hqr).trans hq
  rcases hz.1.eq_or_lt with e | h
  · subst z; exact ⟨_, by simpa [mem_disc] using hp, mon_pos r, hm⟩
  rcases hz.2.eq_or_lt with e | h₂
  · subst z
    refine ⟨Z - mon r, ?_, sub_pos.mpr hm, sub_lt_self _ (mon_pos r)⟩
    simpa [mem_disc] using hp.neg
  exact ⟨z, mem_disc_self, h, h₂⟩

section

variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

lemma interval_germ {f g : K → A}
    (hZ : 0 < Z) (hz : z ∈ Icc 0 Z)
    (hf : HolAt f z) (hg : HolAt g z) (e : EqOn f g (Ioc 0 Z)) :
    f =ᶠ[nhdsZ z] g := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  obtain ⟨y, hy, hiy⟩ := meet_interval hZ hz (max p q)
  have ey : f =ᶠ[nhdsZ y] g := (near_interval hiy).mono fun _ h => e (Ioo_subset_Ioc_self h)
  have eq := ((hp.mono (disc_anti (le_max_left p q))).center hy).eqOn_disc_of_eventuallyEq
    ((hq.mono (disc_anti (le_max_right p q))).center hy) ey
  rw [disc_eq hy] at eq
  exact ⟨max p q, eq⟩

end

/-! ## Jets on the ray -/

def mid (z : K) : Col 4 K := point 0 z 0

lemma mid_single (z : K) : mid z = Pi.single 1 z := by
  funext i
  fin_cases i <;> simp [mid, point_vec]

lemma mid_axle (z) : mid z 1 = z := rfl

section

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]

lemma axle (v : Col 4 K → E) (z) :
    D 1 v (mid z) = difZ (fun y => v (mid y)) z 1 := by
  apply difZ_congr_line (x := mid z) (v := Pi.single 1 1)
  apply Eventually.of_forall
  intro t
  apply congrArg v
  ext i
  simp [mid_single, Pi.single_apply]
  split <;> simp

lemma dm_axle [ZoomTheory] {f : Col 4 K → Sq 4 E} (hf : HolAt f (mid z)) :
    dm f (mid z) 1 = difZ (fun y => f (mid y)) z 1 := by
  rw [← axle]
  exact Matrix.ext fun i j => ((niceM_zoom.mpr hf).difZ_D 1 i j).symm

end

section

variable {E : Type} [Field E] [Algebra K E] [Prices E] [Arcs E] [Cart E]

def axleJet (f : Col 4 K → Sq 4 E) (z : K) : RJet E :=
  ⟨f (mid z), dm f (mid z), ddm f (mid z)⟩

variable [Laws K E]
lemma axle_osc {f : Col 4 K → Sq 4 E} (p : Col 4 E)
    (hf : HolAt f (mid z))
    (hu : (fun y => f (mid y) 0 0) =ᶠ[nhdsZ z] (fun _ => 0))
    (h : ∀ i, i ≠ 1 → ∀ x, dm f x i = p i • f x) :
    (axleJet f z).Osc p := by
  have hf' := niceM_zoom.mpr hf
  have aux i j (hj : j ≠ 1) : ddm f (mid z) i j = p j • dm f (mid z) i := by
    change dm (fun x => dm f x j) (mid z) i = _
    rw [funext (h j hj), dm_const_smul _ hf']
    rfl
  refine ⟨fun hi => h _ hi _, ?_, fun i => aux i _, ?_⟩
  · exact fun j hi => (ddm_comm hf' _ _).trans (aux j _ hi)
  · let v := fun x => f x 0 0
    change D 1 (D 1 v) (mid z) = _
    have he : (fun y => D 1 v (mid y)) =ᶠ[nhdsZ z] (fun _ => 0) := by
      filter_upwards [eventually_eventually_nhdsZ hu] with y hy
      have he : (fun w => v (mid w)) =ᶠ[nhdsZ y] (fun _ => 0) := hy
      rw [axle, difZ_congr he, difZ_const]
    rw [axle, difZ_congr he, difZ_const]

end

section

variable [ArcTheory] {n : ℕ} {E : Type} [Field E] [Algebra K E] [Prices E] [Arcs E] [Cart E]
variable {f : K → Sq n E}

omit [ArcTheory] [Field E] [Algebra K E] [Prices E] [Cart E] in
lemma hol_entry (hf : HolAt f z) (i j) : HolAt (fun y => f y i j) z :=
  (HolAt.apply (F := fun y i j => f y i j) hf i).apply j

lemma dif_entry (hf : HolAt f z) (v) (i j) :
    difZ f z v i j = difZ (fun y => f y i j) z v :=
  ((HasDifZ.apply (f := fun y i j => f y i j) (a := fun i j => difZ f z v i j)
    (hf.hasDifZ v) i).apply j).difZ.symm

lemma dif_sym (hf : HolAt f z) (hZ : 0 < Z) (hz : z ∈ Icc 0 Z)
    (hs : ∀ y ∈ Ioc 0 Z, (f y).IsSymm) (v) :
    (difZ f z v).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rw [dif_entry hf, dif_entry hf]
  exact difZ_congr (interval_germ hZ hz (hol_entry hf j i) (hol_entry hf i j)
    (fun y hy => (hs y hy).apply i j)) _

lemma dif_clean {f : K → Sq 4 E}
    (hf : HolAt f z) (hZ : 0 < Z) (hz : z ∈ Icc 0 Z)
    (hs : ∀ y ∈ Ioc 0 Z, Clean (f y)) (v) : Clean (difZ f z v) where
  sym := dif_sym hf hZ hz (fun y hy => (hs y hy).sym) v
  slice j := by
    have he := interval_germ hZ hz (hol_entry hf 0 j) (.const 0)
      (fun y hy => (hs y hy).slice j)
    rw [dif_entry hf, difZ_congr he, difZ_const]

end

/-! ## The played jet -/

def tau : KC := 2 * K.pi * KC.I

def symbol (v : Col 4 K) : Col 4 KC := fun i => tau * v i

def loud (h : Amp) (z : K) := ((z.sin : KC) ^ 2)⁻¹ • h z

lemma play_loud (v h x) : play v h x = KC.wave (dotProduct v x) • loud h (x 1) := by
  simp [play, loud, ← algebraMap_smul KC ((x 1).sin ^2)⁻¹]

lemma play_mid {v} (hv : v 1 = 0) (h z) : play v h (mid z) = loud h z := by
  simp [play_loud, mid_single, hv]

def washL : K →ₗ[K] KC := Algebra.linearMap K KC

lemma hol_wash {f : K → K} (hf : HolAt f z) :
    HolAt (fun y => (f y : KC)) z := hf.linear washL

lemma dif_wash {f : K → K} {v a} (hf : HasDifZ f z v a) :
    HasDifZ (fun y => (f y : KC)) z v a := hf.linear washL

section
variable [ElemTheory]

lemma dm_play (v h i) (hi : i ≠ 1) (x) :
    dm (play v h) x i = symbol v i • play v h x := by
  apply Matrix.ext; intro j k
  let c := loud h (x 1) j k
  have u : HasDifZ (fun s => KC.wave s * c) (dotProduct v x) (v i)
      (symbol v i * play v h x j k) := by
    refine ((hasDifZ_wave _ _).mul (.const _)).congr_value ?_
    simp [symbol, tau, c, play_loud]; ring
  rw [dm_apply, D_zoom]
  apply HasDifZ.difZ
  refine u.congr_line (Eventually.of_forall fun t => ?_)
  simp [c, play_loud, dotProduct_add, dotProduct_smul, hi.symm]

lemma holSin (z) : HolAt K.sin z := ⟨_, hol_sin z⟩

variable [ArcTheory]

lemma hol_loud {h : Amp} (hh : HolAt h z) (hu : z.sin ≠ 0) :
    HolAt (loud h) z :=
  (((hol_wash (holSin z)).pow 2).inv (by simpa)).smul' hh

omit [ElemTheory] [ArcTheory] in
lemma hol_dot (v x : Col 4 K) : HolAt (dotProduct v) x :=
  HolAt.id.linear ⟨⟨dotProduct v, dotProduct_add _⟩, fun c y => dotProduct_smul c v y⟩

lemma hol_wave_dot (v p : Col 4 K) : HolAt (fun x => KC.wave (dotProduct v x)) p :=
  HolAt.comp (f := dotProduct v) ⟨_, hol_wave _⟩ (hol_dot _ _)

omit [ElemTheory] in
lemma hol_x1 {A : Type} [Arcs A] {f : K → A} (h : HolAt f z) :
    HolAt (fun x => f (x 1)) (mid z) :=
  HolAt.comp (x := mid z) (g := f) (f := fun y => y 1) (by rw [mid_axle]; exact h) (HolAt.id.apply 1)

lemma hol_play {h : Amp} (hh : HolAt h z) (hu : z.sin ≠ 0) (v) :
    HolAt (play v h) (mid z) := by
  rw [funext (play_loud v h)]
  exact (hol_wave_dot _ _).smul' (hol_x1 (hol_loud hh hu))

structure Lit (v : Col 4 K) (h : Amp) (z : K) (p : RJet KC) : Prop where
  hol : HolAt (loud h) z
  g : p.g = loud h z
  d : p.d 1 = difZ (loud h) z 1
  osc : p.Osc (symbol v)
  clean : Clean p.g
  clean_d : Clean (p.d 1)

lemma lit [ZoomTheory] {v} (hv : v 1 = 0) {h} (hf : FairAmp Z h)
    (hz : z ∈ Ioc 0 Z) (hu : z.sin ≠ 0) :
    Lit v h z (axleJet (play v h) z) := by
  have hz' := Ioc_subset_Icc_self hz
  have hZ := hz.1.trans_le hz.2
  have hh := hf.gloss.hol z hz'
  have hp := hol_play hh hu v
  have hl := hol_loud hh hu
  have hc y (hy : y ∈ Ioc 0 Z) : Clean (loud h y) := by
    have hy' := Ioc_subset_Icc_self hy
    exact Clean.smul ⟨hf.symm y hy', hf.slice y hy'⟩ _
  have d := (dm_axle hp).trans (congrArg (fun f => difZ f z 1) (funext (play_mid hv h)))
  refine ⟨hl, play_mid hv h z, d, axle_osc _ hp ?_ (dm_play v h), ?_, ?_⟩
  · simp only [play_mid hv]
    exact interval_germ hZ hz' (hol_entry hl _ _) (.const _) (fun y hy => (hc y hy).slice _)
  · simpa [axleJet, play_mid hv] using hc z hz
  · simpa [axleJet, d] using dif_clean hl hZ hz' hc 1

end

/-! ## The background jet -/

def rosenL : (K × Sq 2 K) →ₗ[K] Sq 4 K where
  toFun p := rosen p.1 p.2
  map_add' := by
    intro p q
    apply Matrix.ext
    simp [rosen_eq, forall_four]
  map_smul' := by
    intro c p
    exact (rosen_smul ..).symm

def cross (t : Thread) (z : K) : K := -(t.D z / z.sin ^ 2)
def bulk (t : Thread) (z : K) : Sq 2 K := Lt z ^ 2 • t.H z

variable {t : Thread}

lemma metric_eq (t : Thread) (x) :
    t.metric x = rosen (cross t (x 1)) (bulk t (x 1)) := rfl

lemma holChi (z : K) : HolAt chi z := (.const _ : HolAt (fun _ => K.pi / 2) z).sub .id

lemma metric_det (s : Site t z) (hz : 0 < z) : (t.metric (mid z)).det ≠ 0 := by
  rw [metric_eq, rosen_det, mid_axle, bulk, Matrix.det_smul]
  have : cross t z ≠ 0 := neg_ne_zero.mpr (div_ne_zero s.shift (pow_ne_zero _ (s.sin_pos hz).ne'))
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero this this))
    (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (s.Lt_pos hz).ne')) s.det.ne')

lemma dm_metric (i) (hi : i ≠ 1) (x) : dm t.metric x i = 0 := by
  apply Matrix.ext; intro j k
  rw [dm_apply, D_zoom]
  refine (difZ_congr_line ?_).trans (difZ_const (t.metric x j k) x (Pi.single i 1))
  exact Eventually.of_forall fun a => by simp [metric_eq, hi.symm]

section

variable [ElemTheory] [ArcTheory]

lemma holLt (s : Site t z) (hz : 0 < z) : HolAt Lt z :=
  (holChi z).div (holSin z) (s.sin_pos hz).ne'

variable (s : t.Span Z) (hz : z ∈ Ioc 0 Z)
include s hz

lemma hol_cross : HolAt (cross t) z := by
  have h := s.site (Ioc_subset_Icc_self hz)
  exact ((s.DGloss.hol z (Ioc_subset_Icc_self hz)).div ((holSin z).pow 2)
    (pow_ne_zero _ (h.sin_pos hz.1).ne')).neg

lemma hol_bulk : HolAt (bulk t) z :=
  ((holLt (s.site (Ioc_subset_Icc_self hz)) hz.1).pow 2).smul'
    (s.HGloss.hol z (Ioc_subset_Icc_self hz))

lemma hol_metric : HolAt t.metric (mid z) :=
  hol_x1 (((hol_cross s hz).pair (hol_bulk s hz)).linear rosenL)

variable [ZoomTheory]

lemma dm_metric_1 :
    dm t.metric (mid z) 1 = rosen (difZ (cross t) z 1) (difZ (bulk t) z 1) := by
  rw [dm_axle (hol_metric s hz)]
  exact ((((hol_cross s hz).hasDifZ 1).pair ((hol_bulk s hz).hasDifZ 1)).linear rosenL).difZ

lemma osc_metric : (axleJet t.metric z).Osc 0 :=
  axle_osc _ (hol_metric s hz) (Eventually.of_forall fun _ => rfl)
    (fun i hi x => by simp [dm_metric i hi])

end

/-! ## Session interface -/

/-- A run of the plane calculation; σ lets us use both signs of the carrier. -/
structure Session where
  t : Thread
  Z : K
  span : t.Span Z
  e : Col 2 K
  W : K → K
  lens : t.Lens Z e W
  k : K
  hk : 0 ≤ k
  σ : K
  hσ : σ ≠ 0
  amp : Row → Amp
  fair (r) : FairAmp Z (amp r)
  slope (i) : slopeAt (amp (.pair i)) = 0

namespace Session

variable (s : Session)

def carrier (r : Row) : Col 4 K :=
  s.σ • r.pick (freq s.e s.k) (fun i => -freq s.e s.k i)

def fields : Leafset :=
  ⟨s.t.metric, fun r => play (s.carrier r) (s.amp r)⟩

def patch (z) := s.fields.patch (mid z)

def Solves (r : Row) : Prop :=
  ∀ z ∈ Ioc 0 s.Z, HH (rows r (s.patch z).ein)

lemma patch_row (z r) :
    (s.patch z).row r = axleJet (s.fields.sound r) z := by cases r <;> rfl

lemma carrier_axle (r) : s.carrier r 1 = 0 := by
  cases r <;> simp [carrier, Row.pick, freq, point_vec]

lemma pos : 0 < s.Z := s.span.ok.1

lemma sin_ne (hz : z ∈ Ioc 0 s.Z) : z.sin ≠ 0 :=
  ((s.span.site (Ioc_subset_Icc_self hz)).sin_pos hz.1).ne'

section

variable [ArcTheory] [ElemTheory]

lemma good (hz : z ∈ Ioc 0 s.Z) : s.fields.Good (mid z) where
  metric := hol_metric s.span hz
  sound r := hol_play ((s.fair r).gloss.hol z (Ioc_subset_Icc_self hz)) (s.sin_ne hz) (s.carrier r)
  det := metric_det (s.span.site (Ioc_subset_Icc_self hz)) hz.1

variable [ZoomTheory]

lemma lit_row (hz : z ∈ Ioc 0 s.Z) (r) :
    Lit (s.carrier r) (s.amp r) z ((s.patch z).row r) :=
  s.patch_row z r ▸ lit (s.carrier_axle r) (s.fair r) hz (s.sin_ne hz)

lemma solves_leaf (i)
    (h : Trial s.Z (e₁ s.t (s.fields.sound (.leaf i)))) :
    s.Solves (.leaf i) := by
  intro z hz
  unfold patch
  rw [(s.good hz).leaf]
  exact h z hz

lemma solves_pair (i)
    (h : Trial s.Z (duo s.t
      (fun j => s.fields.sound (.leaf j)) (fun j => s.fields.sound (.pair j)) i)) :
    s.Solves (.pair i) := by
  intro z hz
  unfold patch
  rw [(s.good hz).pair]
  exact h z hz

lemma tip (hz : z ∈ Ioc 0 s.Z) :
    cubic (s.patch z).ein =
      trio s.t (fun i => s.fields.sound (.leaf i)) (fun i => s.fields.sound (.pair i)) z :=
  (s.good hz).tip

end

lemma hh {r} (h : s.Solves r) (hz : z ∈ Ioc 0 s.Z) : HH (rows r (s.patch z).ein) := h z hz

end Session

structure Session.Polyphony (s : Session) (sl : Slopes) : Prop where
  sign : s.σ = 1
  solves (r) : s.Solves r
  note (i) : slopeAt (s.amp (.leaf i)) = Tint.wash (sl i)

lemma fair_zero : FairAmp Z (fun _ => 0) where
  gloss := ⟨LiftsOn.const _, fun _ _ => HolAt.const _⟩
  symm _ _ := Matrix.isSymm_zero
  slice _ _ _ := rfl
  val := rfl

variable [ArcTheory] [ElemTheory] [ZoomTheory]
variable {e : Col 2 K} {W : K → K} {k : K}

lemma session_leaf {v : Col 4 K} {h : Amp} (i)
    (s : t.Span Z) (l : t.Lens Z e W) (hk : 0 ≤ k) (hv : v = freq e k i ∨ v = -freq e k i)
    (hf : FairAmp Z h) (hd : Trial Z (e₁ t (play v h))) :
    ∃ S : Session, S.t = t ∧ S.Z = Z ∧ S.amp (.leaf i) = h ∧ S.Solves (.leaf i) := by
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ : K, σ ≠ 0 ∧ v = σ • freq e k i := by
    rcases hv with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  let S : Session := ⟨t, Z, s, e, W, l, k, hk, σ, hσ,
    fun r => r.pick (fun _ => h) (fun _ _ => 0),
    fun | .leaf _ => hf | .pair _ => fair_zero, fun _ => by
      simp only [Row.pick, slopeAt, difZ_const]; rfl⟩
  exact ⟨S, rfl, rfl, rfl, S.solves_leaf i hd⟩

lemma session_played {sl : Slopes} {s p : Fin 3 → Amp}
    (b : t.Span Z) (l : t.Lens Z e W) (hk : 0 ≤ k) (h : Played t Z e k sl s p) :
    ∃ S : Session, S.t = t ∧ S.Z = Z ∧ S.e = e ∧ S.W = W ∧ S.k = k ∧ S.Polyphony sl ∧
      ∀ z ∈ Ioc 0 Z, yy (cubic (S.patch z).ein) = stress t e k s p z := by
  let S : Session := ⟨t, Z, b, e, W, l, k, hk, 1, one_ne_zero, fun r => r.pick s p,
    fun | .leaf i => h.sfair i | .pair i => h.pfair i, h.pslope⟩
  have e₁ (i) : S.fields.sound (.leaf i) = singles e k s i := by
    simp [Session.fields, Session.carrier, S, Row.pick, singles]
  have e₂ (i) : S.fields.sound (.pair i) = pairs e k p i := by
    simp [Session.fields, Session.carrier, S, Row.pick, pairs]
  refine ⟨S, rfl, rfl, rfl, rfl, rfl, ⟨rfl, ?_, h.sslope⟩, ?_⟩
  · rintro (i|i)
    · apply S.solves_leaf
      rw [e₁]; exact h.sTrial i
    · apply S.solves_pair
      rw [funext e₁, funext e₂]; exact h.pTrial i
  · intro z hz
    rw [S.tip hz, funext e₁, funext e₂]
    rfl

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Score
