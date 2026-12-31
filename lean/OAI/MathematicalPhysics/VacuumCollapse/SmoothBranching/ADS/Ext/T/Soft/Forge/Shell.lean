module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Cup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Linear analysis on the private disk

## Through a few derivatives

On a meridian zone, e.g., the private pupil thickened to the required width,
we keep track of prices through a finite number of derivatives, together
with full regularity in the zoom sense. The norm is complete on these
smooth fields, by the arc width requirement. We'll use this simple
approach in our disk-scale iteration.

We also keep track of arc dependence on parameters. This helps with both
contraction and compatibility of the solutions.

## Flat gauge correction with free boundary metric

As in ADS `tprivate`, Lemma "Free metric boundary data". Working at
the disk scale, we use radial primitives to correct the harmonic
part of a divergence. Adapting the harmonic extension in the cited
argument, we work with the splitting given by our Poisson operator
rather than that coming from zero Dirichlet boundary data. In
particular in the gauge condition we set to zero just this harmonic
part, not necessarily the boundary value.

The construction is linear (though we don't need to package that here).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Forge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section

open ZoomCalc

open Filter

variable [Zoom]

abbrev Plane := KV 2
abbrev Axis := Fin 2
abbrev unit (i : Axis) : Plane := Pi.single i 1

structure Zone where
  w : ℝ
  set : Set Plane
  wide : ∀ {x}, x ∈ set → disc w x ⊆ set

namespace Zone

lemma thick (z : Zone) : kThick z.w z.set = z.set :=
  Set.Subset.antisymm (by rintro _ ⟨_, hx, hy⟩; exact z.wide hx hy) subset_kThick

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [Reps A R] [RepsCart A R]

abbrev Reg (z : Zone) (f : Plane → A) := RegularZ z.w f z.set

lemma build {z : Zone} {f : Plane → A} (h : LiftsOn f z.set)
    (a : ∀ x ∈ z.set, Hol f (disc z.w x)) : z.Reg f :=
  ⟨by rw [z.thick]; exact h, a⟩

lemma at_pt {z : Zone} {f : Plane → A} (h : z.Reg f) {x} (hx : x ∈ z.set) :
    HolAt f x := ⟨_, h.hol _ hx⟩

lemma eventually (z : Zone) {x} (hx : x ∈ z.set) : ∀ᶠ y in nhdsZ x, y ∈ z.set :=
  Filter.mem_of_superset (disc_mem_nhdsZ z.w) (z.wide hx)

end Zone

variable [ArcTheory] [KCartDiff]
  {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [Reps A R] [RepsCart A R]
  {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [Reps B S] [RepsCart B S]

def dx (i : Axis) (f : Plane → A) (x : Plane) := difZ f x (unit i)

/-- Recursive price condition. -/
def Dry (z : Zone) : ℕ → ℝ → (Plane → A) → Prop
  | 0, p, f => ∀ x ∈ z.set, Price p (f x)
  | k + 1, p, f => (∀ x ∈ z.set, Price p (f x)) ∧ ∀ i, Dry z k p (dx i f)

/-- Regular with price through k derivatives. -/
structure Cost (z : Zone) (k : ℕ) (p : ℝ) (f : Plane → A) : Prop where
  reg : z.Reg f
  dry : Dry z k p f

/-- Parametric version. -/
structure Track (z : Zone) (k : ℕ) (p : ℝ) (f : K → Plane → A) : Prop where
  each {t} : t ∈ delta → Cost z k p (f t)
  arc {x} : x ∈ z.set → Arc fun t => f t x

variable {z : Zone} {k : ℕ} {p q : ℝ} {x : Plane}

section
variable {f g : Plane → A}

lemma price_unit_vec (i : Axis) : Price 0 (unit i) := by
  rw [price_pi_iff]
  intro j
  rw [unit, Pi.single_apply]
  split
  · exact .one
  · exact .zero

lemma dx_congr (e : Set.EqOn f g z.set) (i) : Set.EqOn (dx i f) (dx i g) z.set :=
  fun _ hx => difZ_congr ((z.eventually hx).mono (fun _ hy => e hy)) _

lemma dx_reg (e : z.Reg f) (i) : z.Reg (dx i f) :=
  e.difZ_self (.const _)

lemma dx_const (a : A) (i) : dx i (fun _ => a) = fun _ => 0 :=
  funext fun _ => difZ_const ..

namespace Cost

lemma hol (h : Cost z k p f) (hx : x ∈ z.set) : HolAt f x :=
  z.at_pt h.reg hx

lemma price (h : Cost z k p f) (hx : x ∈ z.set) : Price p (f x) := by
  cases k with
  | zero => exact h.dry x hx
  | succ => exact h.dry.1 x hx

lemma der (h : Cost z (k + 1) p f) (i) : Cost z k p (dx i f) :=
  ⟨dx_reg h.reg i, h.dry.2 i⟩

lemma base (h : z.Reg f) (a : ∀ x ∈ z.set, Price p (f x)) : Cost z 0 p f :=
  ⟨h, a⟩

lemma step (h : z.Reg f) (a : ∀ x ∈ z.set, Price p (f x))
    (d : ∀ i, Cost z k p (dx i f)) : Cost z (k + 1) p f :=
  ⟨h, a, fun i => (d i).dry⟩

lemma init (h : z.Reg f) (a : ∀ x ∈ z.set, Price p (f x))
    (d : ∀ n, k = n + 1 → ∀ i, Cost z n p (dx i f)) : Cost z k p f := by
  cases k
  · exact base h a
  · exact step h a (d _ rfl)

lemma congr (h : Cost z k p f) (e : ∀ x ∈ z.set, f x = g x) : Cost z k p g := by
  induction k using Nat.strong_induction_on generalizing f g with
  | h k ih =>
    apply init (h.reg.congr (by rw [z.thick]; exact e)) (fun x hx => e x hx ▸ h.price hx)
    rintro n rfl i
    apply ih n (by omega) (h.der i) (dx_congr e i)

lemma weaken (h : Cost z k p f) (le : q ≤ p) : Cost z k q f := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    apply init h.reg (fun _ hx => (h.price hx).mono le)
    rintro n rfl i
    exact ih n (by omega) (h.der i)

lemma down (h : Cost z (k + 1) p f) : Cost z k p f := by
  induction k generalizing f with
  | zero => exact base h.reg (fun _ hx => h.price hx)
  | succ k ih =>
    exact step h.reg (fun _ hx => h.price hx) (fun i => ih (h.der i))

lemma const {a : A} (ha : Price p a) : Cost z k p (fun _ => a) := by
  induction k generalizing a with
  | zero => exact base (.const _) (fun _ _ => ha)
  | succ k ih =>
    refine step (.const _) (fun _ _ => ha) (fun i => ?_)
    rw [dx_const]
    exact ih .zero

lemma zero : Cost z k p (fun _ => (0 : A)) := const .zero

lemma add (h : Cost z k p f) (g' : Cost z k p g) :
    Cost z k p (fun x => f x + g x) := by
  induction k using Nat.strong_induction_on generalizing f g with
  | h k ih =>
    apply init (h.reg.add g'.reg) (fun _ hx => (h.price hx).add (g'.price hx))
    rintro n rfl i
    exact (ih n (by omega) (h.der i) (g'.der i)).congr fun _ hx =>
      ((h.hol hx).difZ_add (g'.hol hx) _).symm

lemma sub (h : Cost z k p f) (g' : Cost z k p g) :
    Cost z k p (fun x => f x - g x) := by
  induction k using Nat.strong_induction_on generalizing f g with
  | h k ih =>
    apply init (h.reg.sub g'.reg) (fun _ hx => (h.price hx).sub (g'.price hx))
    rintro n rfl i
    exact (ih n (by omega) (h.der i) (g'.der i)).congr fun _ hx =>
      ((h.hol hx).difZ_sub (g'.hol hx) _).symm

lemma smul {c : Plane → K} (h : Cost z k p c) (g' : Cost z k q g) :
    Cost z k (p + q) (fun x => c x • g x) := by
  induction k using Nat.strong_induction_on generalizing c g with
  | h k ih =>
    apply init (h.reg.smul g'.reg) (fun _ hx => (h.price hx).smul (g'.price hx))
    rintro n rfl i
    exact ((ih n (by omega) (h.der i) g'.down).add
      (ih n (by omega) h.down (g'.der i))).congr fun _ hx =>
        ((h.hol hx).difZ_smul (g'.hol hx) _).symm

lemma neg (h : Cost z k p f) : Cost z k p (fun x => -f x) :=
  (zero.sub h).congr fun _ _ => zero_sub _

lemma linear (h : Cost z k p f) (L : A →ₗ[K] B)
    (lp : ∀ {a}, Price p a → Price q (L a)) : Cost z k q (fun x => L (f x)) := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    apply init (h.reg.linear L) (fun _ hx => lp (h.price hx))
    rintro n rfl i
    exact (ih n (by omega) (h.der i)).congr fun _ hx => ((h.hol hx).difZ_linear L _).symm

variable {I : Type} [Finite I] {v : Plane → I → A}

lemma entry (h : Cost z k p v) (i) : Cost z k p (fun x => v x i) :=
  h.linear (LinearMap.proj i) (fun ha => ha.apply i)

lemma pi (h : ∀ i, Cost z k p (fun x => v x i)) : Cost z k p v := by
  induction k using Nat.strong_induction_on generalizing v with
  | h k ih =>
    have hr : z.Reg v := .pi (fun i => (h i).reg)
    apply init hr (fun _ hx => price_pi_iff.mpr (fun i => (h i).price hx))
    rintro n rfl i
    apply ih n (by omega)
    exact fun j => ((h j).der i).congr fun _ hx =>
      (z.at_pt hr hx).difZ_linear (LinearMap.proj j) _

lemma pair {g : Plane → B} (h : Cost z k p f) (g' : Cost z k p g) :
    Cost z k p (fun x => (f x, g x)) := by
  induction k using Nat.strong_induction_on generalizing f g with
  | h k ih =>
    apply init (h.reg.pair g'.reg) (fun _ hx => (h.price hx).pair (g'.price hx))
    rintro n rfl i
    exact (ih n (by omega) (h.der i) (g'.der i)).congr fun _ hx =>
      ((h.hol hx).difZ_pair (g'.hol hx) _).symm

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Plane → A}
    (h : ∀ i ∈ s, Cost z k p (f i)) : Cost z k p (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hs ih =>
    simp only [Finset.sum_insert hs]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma track (h : Cost z k p f) : Track z k p (fun _ => f) :=
  ⟨fun _ => h, fun _ => .const _⟩

end Cost

lemma dx_axis (hf : HolAt f x) (v) :
    difZ f x v = ∑ i : Axis, v i • dx i f x := by
  have e : v = ∑ i, v i • unit i := by
    funext i
    simp [unit, Pi.single_apply]
  conv_lhs => rw [e, hf.difZ_dir_sum]
  simp only [hf.difZ_dir_smul, dx]

lemma Cost.direction (h : Cost z (k + 1) p f) {v : Plane} (hv : Price q v) :
    Cost z k (q + p) (fun x => difZ f x v) :=
  (sum (fun i _ => (Cost.const (hv.apply i)).smul (h.der i))).congr
    fun _ hx => (dx_axis (h.hol hx) _).symm

lemma Cost.cauchy (h : Cost z 0 p f) (hw : 0 ≤ z.w) (k : ℕ) :
    Cost z k (p - k * z.w) f := by
  induction k generalizing p f with
  | zero => simpa using h
  | succ k ih =>
    refine step h.reg (fun x hx => (h.price hx).mono (sub_le_self _ (by positivity))) (fun i => ?_)
    have hi : Cost z 0 (p + 0 - z.w) (dx i f) :=
      base (dx_reg h.reg i) fun x hx => (h.reg.hol _ hx).price_difZ_disc
        (fun _ hy => h.price (z.wide hx hy)) mem_disc_self (price_unit_vec i)
    exact (ih hi).weaken (by push_cast; linarith)

end

namespace Track

variable {f g : K → Plane → A}

lemma atZero (h : Track z k p f) : Cost z k p (f 0) :=
  h.each zero_mem_delta

lemma congr (h : Track z k p f) (e : ∀ t ∈ delta, ∀ x ∈ z.set, f t x = g t x) :
    Track z k p g :=
  ⟨fun ht => (h.each ht).congr (e _ ht),
   fun hx => (h.arc hx).congr (fun _ ht => e _ ht _ hx)⟩

lemma weaken (h : Track z k p f) (le : q ≤ p) : Track z k q f :=
  ⟨fun ht => (h.each ht).weaken le, h.arc⟩

lemma down (h : Track z (k + 1) p f) : Track z k p f :=
  ⟨fun ht => (h.each ht).down, h.arc⟩

lemma der (h : Track z (k + 1) p f) (i) : Track z k p (fun t => dx i (f t)) := by
  refine ⟨fun ht => (h.each ht).der i, ?_⟩
  intro x hx
  refine arc_of_hasDifZ (fun _ ht => ((h.each ht).hol hx).hasDifZ _) ?_
  filter_upwards [(limZ_line x (unit i)).tendsto.eventually (z.eventually hx)] with y hy
  exact h.arc hy

lemma flat {a : K → A} (ha : Arc a) (hp : ∀ t ∈ delta, Price p (a t)) :
    Track z k p (fun t _ => a t) :=
  ⟨fun ht => Cost.const (hp _ ht), fun _ => ha⟩

lemma center (h : Track z k p f) (hx : x ∈ z.set) (l := k) :
    Track z l p (fun t _ => f t x) :=
  flat (h.arc hx) (fun _ ht => (h.each ht).price hx)

lemma const {a : A} (ha : Price p a) : Track z k p (fun _ _ => a) :=
  (Cost.const ha).track

lemma zero : Track z k p (fun _ _ => (0 : A)) := const .zero

lemma add (h : Track z k p f) (g' : Track z k p g) :
    Track z k p (fun t x => f t x + g t x) :=
  ⟨fun ht => (h.each ht).add (g'.each ht),
   fun hx => (h.arc hx).add (g'.arc hx)⟩

lemma sub (h : Track z k p f) (g' : Track z k p g) :
    Track z k p (fun t x => f t x - g t x) :=
  ⟨fun ht => (h.each ht).sub (g'.each ht), fun hx => (h.arc hx).sub (g'.arc hx)⟩

lemma neg (h : Track z k p f) : Track z k p (fun t x => -f t x) :=
  ⟨fun ht => (h.each ht).neg, fun hx => (h.arc hx).neg⟩

lemma smul {c : K → Plane → K} (h : Track z k p c) (g' : Track z k q g) :
    Track z k (p + q) (fun t x => c t x • g t x) :=
  ⟨fun ht => (h.each ht).smul (g'.each ht),
   fun hx => (h.arc hx).smul (g'.arc hx)⟩

lemma mul {c g : K → Plane → K} (h : Track z k p c) (g' : Track z k q g) :
    Track z k (p + q) (fun t x => c t x * g t x) :=
  h.smul g'

lemma linear (h : Track z k p f) (L : A →ₗ[K] B)
    (lp : ∀ {a}, Price p a → Price q (L a)) :
    Track z k q (fun t x => L (f t x)) :=
  ⟨fun ht => (h.each ht).linear L lp, fun hx => (h.arc hx).linear L⟩

variable {I : Type} [Finite I] {v : K → Plane → I → A}

lemma entry (h : Track z k p v) (i) : Track z k p (fun t x => v t x i) :=
  h.linear (LinearMap.proj i) (fun ha => ha.apply i)

lemma pi (h : ∀ i, Track z k p (fun t x => v t x i)) : Track z k p v :=
  ⟨fun ht => .pi (fun i => (h i).each ht), fun hx => (fun i => (h i).arc hx)⟩

variable {J : Type} [Finite J] {m : K → Plane → Matrix I J A}

lemma slot (h : Track z k p m) (i j) : Track z k p (fun t x => m t x i j) := by
  change Track z k p (A := I → J → A) m at h
  exact (h.entry i).entry j

lemma matrix (h : ∀ i j, Track z k p (fun t x => m t x i j)) : Track z k p m := by
  change Track z k p (A := I → J → A) m
  exact pi (fun i => pi (h i))

lemma sum {ι : Type*} {s : Finset ι} {f : ι → K → Plane → A}
    (h : ∀ i ∈ s, Track z k p (f i)) : Track z k p (fun t x => ∑ i ∈ s, f i t x) :=
  ⟨fun ht => Cost.sum (fun i hi => (h i hi).each ht),
    fun hx => Arc.sum (fun i hi => (h i hi).arc hx)⟩

/-- Schwarz estimate in the finite-order price budget. -/
lemma schwarz (h : Track z k p f) {t u : K}
    (ht : t ∈ delta) (hu : u ∈ delta) (d : Price q (t - u)) :
    Cost z k (p + q) (fun x => f t x - f u x) := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    apply Cost.init ((h.each ht).reg.sub (h.each hu).reg) (fun x hx =>
      (h.arc hx).price_sub (fun _ hs => (h.each hs).price hx) ht hu d)
    rintro n rfl i
    exact (ih n (by omega) (h.der i)).congr (fun x hx =>
      (((h.each ht).hol hx).difZ_sub ((h.each hu).hol hx) _).symm)

end Track

lemma Cost.small {f : Plane → A} (h : Cost z k p f) (hp : 0 < p) :
    Set.MapsTo f z.set (disc 0 0) :=
  fun _ hx => show High 0 (_ - 0) by rw [sub_zero]; exact (h.price hx).high hp

lemma Cost.compose {f : Plane → A} {F : A → B}
    (h : Cost z k p f) (hp : 0 < p)
    (ha : Hol F (disc 0 0)) (hz : F 0 = 0)
    (hb : ∀ y ∈ disc 0 0, Price 0 (F y)) :
    Cost z k p (fun x => F (f x)) := by
  induction k using Nat.strong_induction_on generalizing A R with
  | h k ih =>
    apply Cost.init
    · exact Zone.build (ha.lifts_disc.comp h.reg.liftsOn (h.small hp))
        (fun _ hx => ha.comp (h.reg.hol _ hx) (fun _ hy => h.small hp (z.wide hx hy)))
    · intro x hx
      simpa only [hz, sub_zero, zero_add] using ha.price_sub_disc hb (h.small hp hx)
        mem_disc_self (show Price p _ by rw [sub_zero]; exact h.price hx)
    · rintro n rfl i
      let G := fun y : A × A => difZ F y.1 y.2
      have ga : Hol G (disc 0 0) :=
        (ha.hol_difZ (.disc ..)).mono fun _ hy => ⟨High.fst hy, trivial⟩
      have gb : ∀ y ∈ disc 0 0, Price 0 (G y) := by
        intro y hy
        have py := High.price (High.snd hy)
        change Price 0 (y.2 - 0) at py
        rw [sub_zero] at py
        simpa using ha.price_difZ_disc hb (show y.1 ∈ _ from High.fst hy) py
      refine (ih n (by omega) (h.down.pair (h.der i)) ga (difZ_dir_zero ..) gb).congr ?_
      intro x hx
      have hf : HolAt F (f x) := ⟨0, by rwa [disc_eq (h.small hp hx)]⟩
      exact (hf.difZ_comp (h.hol hx) _).symm

lemma Track.compose {f : K → Plane → A} {F : A → B}
    (h : Track z k p f) (hp : 0 < p)
    (ha : Hol F (disc 0 0)) (hz : F 0 = 0)
    (hb : ∀ y ∈ disc 0 0, Price 0 (F y)) :
    Track z k p (fun t x => F (f t x)) :=
  ⟨fun ht => (h.each ht).compose hp ha hz hb,
   fun hx => ha (h.arc hx) (fun _ ht => (h.each ht).small hp hx)⟩

/-! ## Arc contraction -/

def magnify (q : ℝ) (f g : Plane → A) (t : K) (x) :=
  g x + t • mon (-q) • (f x - g x)

section
variable {f g : Plane → A}

@[simp] lemma magnify_zero (q) : magnify q f g 0 = g := by
  funext; simp [magnify]

@[simp] lemma magnify_mon (q) : magnify q f g (mon q) = f := by
  funext
  rw [magnify, mon_neg, smul_inv_smul₀ (mon_pos _).ne']
  abel

lemma Cost.magnify (h : Cost z k p g) (d : Cost z k (p + q) (fun x => f x - g x)) :
    Track z k p (magnify q f g) := by
  have c : Track z k 0 (fun t _ => t) := .flat .id (fun _ ht => High.price ht)
  exact h.track.add ((c.smul ((Track.const (Price.mon _)).smul d.track)).weaken
    (show p ≤ 0 + (-q + (p + q)) by linarith))

end

lemma Track.diff (hq : 0 < q) {f : K → Plane → A} (h : Track z k p f) :
    Cost z k (p + q) (fun x => f (mon q) x - f 0 x) :=
  h.schwarz ((Price.mon q).high hq) zero_mem_delta (by rw [sub_zero]; exact .mon q)

/-- Solver for m = seed + sat(m), e.g. a nonlinear correction to a
Poisson equation. -/
structure Stop (z : Zone) (k : ℕ) (p : ℝ) (sat : (Plane → A) → Plane → A) : Prop where
  w : 0 ≤ z.w
  pos : 0 < p
  track {f} : Track z k p f → Track z k (2 * p) (fun t => sat (f t))

namespace Stop

variable {sat : (Plane → A) → Plane → A} {a f g : Plane → A}

lemma bind (h : Stop z k p sat) (hg : Cost z k p g) :
    Cost z k (2 * p) (sat g) :=
  (h.track hg.track).atZero

lemma shrink (h : Stop z k p sat) (hf : Cost z k p f) (hg : Cost z k p g)
    (d : Cost z k q (fun x => f x - g x)) :
    Cost z k (q + p) (fun x => sat f x - sat g x) := by
  rcases le_or_gt q p with le|lt
  · exact ((h.bind hf).sub (h.bind hg)).weaken (by linarith)
  have t := h.track (hg.magnify (d.weaken (show p + (q - p) ≤ q by linarith)))
  have v := t.diff (sub_pos.mpr lt)
  rw [magnify_mon, magnify_zero] at v
  exact v.weaken (by linarith)

private def seq (sat : (Plane → A) → Plane → A) (a : Plane → A) : ℕ → Plane → A
  | 0 => fun _ => 0
  | n + 1 => fun x => a x + sat (seq sat a n) x

open Classical in
@[no_expose] def result (sat : (Plane → A) → Plane → A) (a : Plane → A) (x : Plane) : A :=
  epsilon (fun v => Convs (fun n => seq sat a n x) v)

variable (h : Stop z k p sat) (ha : Cost z k p a)
include h ha

private lemma cost_seq (n) : Cost z k p (seq sat a n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact ha.add ((h.bind ih).weaken (by linarith only [h.pos]))

private lemma later (q : ℝ) :
    ∃ n : ℕ, ∀ i ≥ n, ∀ j ≥ n, Cost z k q (fun x => seq sat a i x - seq sat a j x) := by
  have b (n : ℕ) (i j) (hi : n ≤ i) (hj : n ≤ j) :
      Cost z k (n * p) (fun x => seq sat a i x - seq sat a j x) := by
    induction n generalizing i j with
    | zero =>
      exact ((h.cost_seq ha i).sub (h.cost_seq ha j)).weaken (by simpa using h.pos.le)
    | succ n ih =>
      obtain _|i := i
      · omega
      obtain _|j := j
      · omega
      simp only [seq, add_sub_add_left_eq_sub, Nat.cast_succ, add_mul, one_mul]
      exact h.shrink (h.cost_seq ha i) (h.cost_seq ha j) (ih _ _ (by omega) (by omega))
  obtain ⟨n, hn⟩ := exists_nat_gt (q / p)
  exact ⟨n, fun _ hi _ hj => (b n _ _ hi hj).weaken ((div_lt_iff₀ h.pos).mp hn).le⟩

private lemma conv (hx : x ∈ z.set) : Convs (fun n => seq sat a n x) (result sat a x) := by
  apply Classical.epsilon_spec
  apply PriceCauchy.complete
  intro q
  obtain ⟨n, b⟩ := h.later ha q
  exact ⟨n, fun _ hi _ hj => (b _ hi _ hj).price hx⟩

private lemma uniform (q : ℝ) :
    ∀ᶠ n in atTop, ∀ x ∈ z.set, Price q (result sat a x - seq sat a n x) := by
  obtain ⟨n, b⟩ := h.later ha q
  filter_upwards [eventually_ge_atTop n] with i hi x hx
  apply (h.conv ha hx).sub_price
  filter_upwards [eventually_ge_atTop n] with j hj
  exact (b j hj i hi).price hx

private lemma regular : z.Reg (result sat a) := by
  apply Zone.build
  · apply LiftsOn.limit
    intro q
    obtain ⟨n, hn⟩ := (h.uniform ha q).exists
    exact ⟨_, (h.cost_seq ha n).reg.liftsOn, fun _ hx => (hn _ hx).sub_symm⟩
  · intro x hx c ha' hm
    exact arc_of_convs (fun n => ((h.cost_seq ha n).reg.hol _ hx) ha' hm)
      (fun _ ht => h.conv ha (z.wide hx (hm ht)))

private lemma uniform' (q : ℝ) :
    ∀ᶠ n in atTop, Cost z k q (fun x => result sat a x - seq sat a n x) := by
  filter_upwards [h.uniform ha (q + k * z.w)] with n hn
  simpa only [add_sub_cancel_right] using
    (Cost.base ((h.regular ha).sub (h.cost_seq ha n).reg) hn).cauchy h.w k

lemma cost : Cost z k p (result sat a) := by
  obtain ⟨n, hn⟩ := (h.uniform' ha p).exists
  exact (hn.add (h.cost_seq ha n)).congr (fun _ _ => sub_add_cancel ..)

lemma equation (hx : x ∈ z.set) :
    result sat a x = a x + sat (result sat a) x := by
  apply eq_of_price
  intro q
  obtain ⟨n, b⟩ := eventually_atTop.mp (h.uniform' ha q)
  apply ((b (n + 1) (by omega)).price hx).sub_trans
  rw [seq, add_sub_add_left_eq_sub]
  exact ((h.shrink (h.cost ha) (h.cost_seq ha n) (b n le_rfl)).price hx).sub_symm.mono
    (by linarith only [h.pos])

lemma unique (hf : Cost z k p f) (eqn : ∀ x ∈ z.set, f x = a x + sat f x) :
    Set.EqOn (result sat a) f z.set := by
  have b (n : ℕ) : Cost z k (n * p) (fun x => result sat a x - f x) := by
    induction n with
    | zero => exact ((h.cost ha).sub hf).weaken (by simpa using h.pos.le)
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (h.shrink (h.cost ha) hf ih).congr fun x hx => by
        rw [h.equation ha hx, eqn x hx, add_sub_add_left_eq_sub]
  intro x hx
  apply eq_of_price
  intro q
  obtain ⟨n, hn⟩ := exists_nat_gt (q / p)
  exact ((b n).price hx).mono ((div_lt_iff₀ h.pos).mp hn).le

omit ha

lemma arc {a : K → Plane → A} (ha : Track z k p a) (hx : x ∈ z.set) :
    Arc (fun t => result sat (a t) x) := by
  have b (n) : Track z k p (fun t => seq sat (a t) n) := by
    induction n with
    | zero => exact .zero
    | succ n ih => exact ha.add ((h.track ih).weaken (by linarith only [h.pos]))
  exact arc_of_convs (fun n => (b n).arc hx) (fun _ ht => h.conv (ha.each ht) hx)

end Stop

/-! ## Laplace operator -/

section
variable {f g : Plane → A}

lemma dx_hol (h : HolAt f x) (i) : HolAt (dx i f) x :=
  h.holAt_difZ_const _

lemma dx_comm (h : HolAt f x) (i j) :
    dx i (dx j f) x = dx j (dx i f) x :=
  h.difZ_comm _ _

lemma dx_add (h : HolAt f x) (g' : HolAt g x) (i) :
    dx i (fun x => f x + g x) x = dx i f x + dx i g x :=
  h.difZ_add g' _

lemma dx_sub (h : HolAt f x) (g' : HolAt g x) (i) :
    dx i (fun x => f x - g x) x = dx i f x - dx i g x :=
  h.difZ_sub g' _

lemma dx_linear (h : HolAt f x) (L : A →ₗ[K] B) (i) :
    dx i (fun x => L (f x)) x = L (dx i f x) :=
  h.difZ_linear L _

lemma dx_germ (e : f =ᶠ[nhdsZ x] g) (i) : dx i f x = dx i g x := difZ_congr e _

lemma lap_eq (f : Plane → A) (x) :
    lap2 f x = dx 0 (dx 0 f) x + dx 1 (dx 1 f) x := Fin.sum_univ_two _

lemma lap_germ (e : f =ᶠ[nhdsZ x] g) : lap2 f x = lap2 g x :=
  Finset.sum_congr rfl (fun i _ => dx_germ ((eventually_eventually_nhdsZ e).mono
    (fun _ hy => dx_germ hy i)) i)

lemma lap_const (a : A) (x) : lap2 (fun _ => a) x = 0 := by simp [lap_eq, dx_const]

lemma lap_add (h : HolAt f x) (g' : HolAt g x) :
    lap2 (fun x => f x + g x) x = lap2 f x + lap2 g x := by
  rw [lap2, lap2, lap2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  refine (dx_germ ?_ i).trans (dx_add (dx_hol h i) (dx_hol g' i) i)
  filter_upwards [h.eventually, g'.eventually] with _ hf hg
  exact dx_add hf hg _

lemma lap_sub (h : HolAt f x) (g' : HolAt g x) :
    lap2 (fun x => f x - g x) x = lap2 f x - lap2 g x := by
  apply eq_sub_of_add_eq
  rw [← lap_add (h.sub g') g']
  simp

lemma lap_linear (h : HolAt f x) (L : A →ₗ[K] B) :
    lap2 (fun x => L (f x)) x = L (lap2 f x) := by
  rw [lap2, lap2, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (dx_germ (h.eventually.mono (fun _ hy => dx_linear hy L i)) i).trans
    (dx_linear (dx_hol h i) L i)

lemma lap_dx (h : HolAt f x) (i) : lap2 (dx i f) x = dx i (lap2 f) x := by
  unfold lap2 dx
  erw [HolAt.difZ_sum (fun j _ => dx_hol (dx_hol h j) j)]
  apply Finset.sum_congr rfl
  intro j _
  exact (dx_germ (h.eventually.mono (fun _ hy => dx_comm hy j i)) j).trans
    (dx_comm (dx_hol h j) j i)

lemma lap_congr (e : Set.EqOn f g z.set) : Set.EqOn (lap2 f) (lap2 g) z.set :=
  fun _ hx => lap_germ ((z.eventually hx).mono fun _ hy => e hy)

lemma Cost.lap (h : Cost z (k + 2) p f) : Cost z k p (lap2 f) :=
  .sum fun i _ => (h.der i).der i

lemma Track.lap {f : K → Plane → A} (h : Track z (k + 2) p f) :
    Track z k p (fun t => lap2 (f t)) :=
  .sum fun i _ => (h.der i).der i

end

/-! ## Poisson operator on the disk -/

/-- Bundled private domain and width. -/
structure Disk where
  cup : Cup
  w : ℝ
  good : cup.Good w

namespace Disk

variable [CupTheory] [IntegrationTheory] [LogTheory]

def zone (d : Disk) : Zone where
  w := d.w
  set := d.cup.through d.w
  wide hx := by
    intro y hy
    change y ∈ kThick _ _
    rw [← kThick_idem]
    exact ⟨_, hx, hy⟩

lemma nonneg (d : Disk) : 0 ≤ d.zone.w := d.good.nonneg

lemma facts (d : Disk) : d.cup.Facts d.w := d.good.facts

lemma inside (d : Disk) : d.cup.inside ⊆ d.zone.set := subset_kThick

lemma zero (d : Disk) : 0 ∈ d.zone.set :=
  d.inside (d.facts.inside_of_high .zero)

lemma price (d : Disk) (hx : x ∈ d.zone.set) : Price 0 x := d.facts.price_through hx

def all (d : Disk) : Zone where
  w := d.w
  set := Set.univ
  wide _ := Set.subset_univ _

variable {d : Disk} {f : Plane → A}

/-- Sufficient for sharp plane potential bounds. -/
structure Band (d : Disk) (f : Plane → A) : Prop where
  reg : d.all.Reg f
  support : ∀ x, f x ≠ 0 → Price 0 x

lemma dx_site {i} (e : dx i f x ≠ 0) (p : ℝ) : ∃ y ∈ disc p x, f y ≠ 0 := by
  by_contra! h
  exact e ((difZ_congr (Filter.eventually_of_mem (disc_mem_nhdsZ p) h) _).trans (difZ_const ..))

namespace Band

lemma int (h : d.Band f) : IntegrableZ f volumeZ :=
  integrableZ_volumeZ.mpr ⟨h.reg.liftsOn, 0, h.support⟩

lemma der (h : d.Band f) (i) : d.Band (dx i f) where
  reg := dx_reg h.reg i
  support x hn := by
    obtain ⟨y, hy, hn⟩ := dx_site hn 0
    simpa using (h.support y hn).sub (High.price hy)

lemma pot_der (h : d.Band f) (i) : dx i (pot f) = pot (dx i f) :=
  funext fun _ => (pot_laws h.int).dif h.reg.smoothZ _ _

lemma lap (h : d.Band f) : ∀ x, lap2 (pot f) x = f x := (pot_laws h.int).lap h.reg.smoothZ

lemma pot_reg (h : d.Band f) : d.all.Reg (pot f) :=
  (pot_laws h.int).regular h.reg

lemma gain (h : d.Band f) (hp : ∀ x, Price p (f x)) : Pot.Gain f p p := by
  have hs : ∀ x, f x ≠ 0 → Price 0 (x - 0) := by simpa using h.support
  simpa using (pot_laws h.int).ball hp hs

lemma pot_cost (h : d.Band f) (c : Cost d.all k p f) :
    Cost d.zone (k + 2) p (pot f) := by
  have g := h.gain (fun _ => c.price trivial)
  have hr : d.zone.Reg (pot f) := h.pot_reg.mono (Set.subset_univ _)
  induction k generalizing f with
  | zero =>
    exact .step hr (fun x _ => g.value x) fun i =>
      .step (dx_reg hr i) (fun _ _ => g.slope h.reg.smoothZ _ (price_unit_vec i)) fun j =>
        .base (dx_reg (dx_reg hr i) j) fun _ _ =>
          (pot_laws h.int).hessian h.reg.smoothZ (fun _ => c.price trivial)
            _ (price_unit_vec i) (price_unit_vec j)
  | succ k ih =>
    refine Cost.step hr (fun x _ => g.value x) fun i => ?_
    rw [h.pot_der]
    exact ih (h.der i) (c.der i) ((h.der i).gain (fun _ => (c.der i).price trivial))
      ((h.der i).pot_reg.mono (Set.subset_univ _))

end Band

lemma window (d : Disk) (x) : d.cup.window x ⊆ d.zone.set :=
  (d.facts.window_sub x).trans d.inside

lemma fill_laws (h : d.zone.Reg f) : d.cup.Laws d.w f :=
  d.good.extends.laws (h.mono d.inside).liftsOn

lemma fill_band (h : d.zone.Reg f) : d.Band (d.cup.fill f) where
  reg := (fill_laws h).regular (h.mono d.inside)
  support x hn := by
    by_cases z : x = 0
    · rw [z]; exact .zero
    have hz : 0 ≤ d.cup.ratio x := div_nonneg (krad_nonneg _) (d.good.pos z).le
    have ht : d.cup.ratio x < 1.01 := lt_of_not_ge (fun h => hn (d.cup.fill_far _ h))
    apply (d.facts.price_ratio x _).mp
    apply (Price.ofNat 2).of_abs_le
    rw [abs_of_nonneg hz, abs_of_pos (by norm_num)]
    exact ht.le.trans (by norm_num)

lemma fill_agree (h : d.zone.Reg f) : Set.EqOn (d.cup.fill f) f d.zone.set :=
  (fill_laws h).agree (h.mono d.inside)

lemma fill_price (h : Cost d.zone k p f) (x) : Price p (d.cup.fill f x) :=
  (fill_laws h.reg).price (fun _ hy => h.price (d.window x hy))

lemma fill_cost (le : k ≤ 1) (h : Cost d.zone k p f) :
    Cost d.all k p (d.cup.fill f) := by
  apply Cost.init (fill_band h.reg).reg (fun x _ => fill_price h x)
  rintro n rfl i
  obtain rfl : n = 0 := by omega
  apply Cost.base (dx_reg (fill_band h.reg).reg i)
  intro x _
  by_cases hx : x ∈ d.zone.set
  · rw [dx_congr (fill_agree h.reg) i hx]
    exact (h.der i).price hx
  refine (fill_laws h.reg).slope (h.reg.mono d.inside) hx ?_ _ (price_unit_vec i)
  intro y hy
  refine ⟨h.price (d.window x hy), fun _ hv => ?_⟩
  simpa only [zero_add] using (h.direction hv).price (d.window x hy)

/-- Poisson operator. -/
def solve (d : Disk) (f : Plane → A) : Plane → A := pot (d.cup.fill f)

lemma lap_solve (h : d.zone.Reg f) (hx : x ∈ d.zone.set) :
    lap2 (d.solve f) x = f x := ((fill_band h).lap x).trans (fill_agree h hx)

lemma solve_reg (h : d.zone.Reg f) : d.zone.Reg (d.solve f) :=
  (fill_band h).pot_reg.mono (Set.subset_univ _)

lemma solve_congr {g} (h : Set.EqOn f g d.zone.set) : d.solve f = d.solve g :=
  congrArg pot (funext fun x => d.cup.fill_congr (h.mono (d.window x)))

lemma solve_linear (d : Disk) (f : Plane → A) (L : A →ₗ[K] B) (x) :
    d.solve (fun y => L (f y)) x = L (d.solve f x) := by
  rw [solve, Cup.fill_map, pot_map]; rfl

lemma solve_zero (d : Disk) (x) : d.solve (fun _ => (0 : A)) x = 0 :=
  d.solve_linear (fun _ => (0 : A)) 0 x

lemma solve_add (d : Disk) (f g : Plane → A) (x) :
    d.solve (fun y => f y + g y) x = d.solve f x + d.solve g x := by
  rw [solve, Cup.fill_add, pot_add]; rfl

lemma solve_cost (h : Cost d.zone k p f) (le : k ≤ 1) : Cost d.zone (k + 2) p (d.solve f) :=
  (fill_band h.reg).pot_cost (fill_cost le h)

lemma solve_track {f : K → Plane → A} (h : Track d.zone k p f) (le : k ≤ 1) :
    Track d.zone (k + 2) p (fun t => d.solve (f t)) where
  each ht := solve_cost (h.each ht) le
  arc {x} _ := by
    apply arc_pot _ (fun _ ht => (fill_band (h.each ht).reg).int)
    intro y
    exact d.good.extends.arc (fun _ ht => (h.each ht).reg.liftsOn.mono (d.window y))
      (fun _ hz => h.arc (d.window y hz))

/-- Poisson range condition; the harmonic remainder is zero. -/
def Range (d : Disk) (f : Plane → A) : Prop :=
  Set.EqOn (d.solve (lap2 f)) f d.zone.set

lemma solve_range (h : d.zone.Reg f) : d.Range (d.solve f) := by
  unfold Range
  rw [solve_congr (fun _ => lap_solve h)]
  exact fun _ _ => rfl

lemma Range.congr (h : d.Range f) {g} (e : Set.EqOn f g d.zone.set) : d.Range g := by
  unfold Range
  rw [solve_congr (lap_congr e.symm)]
  exact Set.EqOn.trans h e

lemma zero_range (d : Disk) : d.Range (fun _ => (0 : A)) := by
  intro x _
  rw [show lap2 _ = _ from funext (lap_const (0 : A)), solve_zero]

lemma Range.add (h : d.Range f) {g} (h' : d.Range g)
    (hf : d.zone.Reg f) (hg : d.zone.Reg g) : d.Range (fun x => f x + g x) := by
  intro x hx
  rw [solve_congr (fun _ hy => lap_add (Zone.at_pt hf hy) (Zone.at_pt hg hy)),
    solve_add, h hx, h' hx]

lemma Range.linear (h : d.Range f) (hf : d.zone.Reg f) (L : A →ₗ[K] B) :
    d.Range (fun x => L (f x)) := by
  intro x hx
  rw [solve_congr (fun _ hy => lap_linear (Zone.at_pt hf hy) L), solve_linear, h hx]

/-- Concentrated strictly inside. -/
structure Inner (d : Disk) (f : Plane → A) : Prop where
  reg : d.all.Reg f
  support : ∀ x, f x ≠ 0 → High 0 x

lemma Inner.band (h : d.Inner f) : d.Band f := ⟨h.reg, fun x hn => (h.support x hn).price⟩

lemma Inner.der (h : d.Inner f) (i) : d.Inner (dx i f) where
  reg := dx_reg h.reg i
  support x hn := by
    obtain ⟨y, hy, hn⟩ := dx_site hn 0
    simpa using (h.support y hn).sub hy

lemma Inner.fill (h : d.Inner f) : d.cup.fill f = f := by
  funext x
  by_cases hx : x ∈ d.cup.inside
  · exact d.cup.fill_inside f hx
  have e : Set.EqOn f 0 (d.cup.window x) := by
    intro y hy
    by_contra n
    obtain ⟨p, hp, hpy⟩ := h.support y n
    have a := (d.facts.price_ratio y p).mpr hpy
    have b := (Price.ofNat 2).mul a
    rw [zero_add] at b
    have c := (b.high hp).abs_lt_mon
    rw [mon_zero, abs_lt] at c
    linarith only [c.2, (d.facts.window_rim hx hy).1]
  have hf : f x = 0 := by
    by_contra n; exact hx (d.facts.inside_of_high (h.support x n))
  rw [hf, d.cup.fill_congr e]
  exact congrFun (map_zero d.cup.fillLinear) x

lemma Inner.range (h : d.Inner f) : d.Range (pot f) := by
  rw [← h.fill]
  exact solve_range (h.reg.mono (Set.subset_univ _))

lemma Inner.range_der (h : d.Inner f) (i) : d.Range (dx i (pot f)) := by
  rw [h.band.pot_der]
  exact (h.der i).range

end Disk

end

open ZoomCalc

/-! ## Radial primitive on the star-shaped pupil -/

variable [Request] [Design] [Block]
variable [CupTheory] [LogTheory] [IntegrationTheory] [ArcTheory] [KCartDiff] [GenericTheory]

namespace Disk

variable {d : Disk} {x : Plane} {p : ℝ} {k : ℕ}

abbrev Form := Axis → Plane → K

def test (f : Form) (x : Plane) (t : K) := ∑ i, x i * f i (t • x)

def rad (f : Form) (x : Plane) := ∫ᶻ t in 0..1, test f x t

section
variable {f : Form}

def ExactForm (d : Disk) (f : Form) : Prop :=
  ∀ i j, Set.EqOn (dx i (f j)) (dx j (f i)) d.zone.set

private abbrev U : MeasureZ K := boxZ 0 1

private lemma setU : U.set = Set.Icc 0 1 := by rw [boxZ_set_k, Set.uIcc_of_le zero_le_one]

private lemma rad_in (hx : x ∈ d.zone.set) {t} (ht : t ∈ U.set) : t • x ∈ d.zone.set :=
  d.facts.smul_through hx t (setU ▸ ht)

variable (h : ∀ i, d.zone.Reg (f i))
include h

private lemma test_slice (hx : x ∈ d.zone.set) : LiftsOn (test f x) U.set :=
  .sum fun i _ => .mul (.const _) ((h i).liftsOn.comp (.smul .id (.const x)) (fun _ => rad_in hx))

private lemma test_hol (hx : x ∈ d.zone.set) (t) (ht : t ∈ U.set) :
    Hol (fun y => test f y t) (disc d.w x) := by
  have pt : Price 0 t := by
    obtain ⟨ha, hb⟩ := setU ▸ ht
    exact Price.one.of_abs_le (by simpa [abs_of_nonneg ha] using hb)
  unfold test
  refine Hol.sum fun i _ => (Hol.id.apply i).mul
    (((h i).hol _ (rad_in hx ht)).comp ((Hol.const t).smul .id) ?_)
  intro y hy
  change High d.w (t • y - t • x)
  rw [← smul_sub]
  zprice [pt, hy]

private lemma rad_reg : d.zone.Reg (rad f) := by
  apply Zone.build
  · apply LiftsOn.integralZ_finite
    unfold Function.uncurry test
    apply LiftsOn.sum
    exact fun i _ => .mul (.apply (.fst .id) i)
      ((h i).liftsOn.comp (.smul (.snd .id) (.fst .id)) fun _ (hz : _ ∈ d.zone.set ×ˢ U.set) => rad_in hz.1 hz.2)
  · intro x hx
    exact hol_integralZ (test_hol h hx)
      (fun _ hy => (test_slice h (d.zone.wide hx hy)).integrableZ)

private lemma test_der (e : d.ExactForm f) (hx : x ∈ d.zone.set) (i) (t) (ht : t ∈ U.set) :
    HasDifZ (fun t => t * f i (t • x)) t 1 (dx i (fun y => test f y t) x) := by
  have m := rad_in hx ht
  have g j := Zone.at_pt (h j) m
  have dg j : HasDifZ (fun y => f j (t • y)) x (unit i) (t * dx j (f i) (t • x)) := by
    rw [← e i j m]
    exact ((HasDifZ.id.const_smul t).comp (g j)).congr_value ((g j).difZ_dir_smul ..)
  have eq := (HasDifZ.sum (s := Finset.univ)
    (fun j _ => ((HasDifZ.id (x := x) (v := unit i)).apply j).mul (dg j))).difZ
  change dx i (fun y => test f y t) x = _ at eq
  have c : HasDifZ (fun t => t • x) t 1 x := by simpa using (HasDifZ.id (x := t) (v := 1)).smul (.const x)
  refine (HasDifZ.id.mul (c.comp (g i))).congr_value ?_
  rw [eq, Finset.sum_add_distrib, one_mul, dx_axis (g i), Finset.mul_sum]
  congr 1
  · simp [unit, Pi.single_apply]
  · exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma rad_dx (e : d.ExactForm f) (hx : x ∈ d.zone.set) (i) :
    dx i (rad f) x = f i x := by
  have a := test_hol h hx
  have b := fun y (hy : y ∈ disc d.w x) => (test_slice h (d.zone.wide hx hy)).integrableZ
  refine (hasDifZ_integralZ_hol a b (.disc ..) (unit i)).difZ.trans ?_
  have g := (integrableZ_difZ_hol a b (.disc ..) (unit i)).lifts
  have l : LiftsOn (fun t => t * f i (t • x)) U.set :=
    .mul .id ((h i).liftsOn.comp (.smul .id (.const x)) fun _ => rad_in hx)
  rw [boxZ_set_k] at g l
  refine (integralZ_eq_sub l g (fun _ ht => test_der h e hx i _ (by
    rw [boxZ_set_k]
    exact Set.uIoo_subset_uIcc_self ht))).trans ?_
  simp

omit h

lemma rad_cost (c : ∀ i, Cost d.zone k p (f i)) (e : d.ExactForm f) :
    Cost d.zone (k + 1) p (rad f) := by
  have hr := fun i => (c i).reg
  refine Cost.step (rad_reg hr) (fun x hx => ?_) (fun i =>
    (c i).congr (fun _ hx => (rad_dx hr e hx i).symm))
  have m : Price 0 U.mass := by rw [boxZ_mass_k, sub_zero]; exact .one
  rw [← zero_add p]
  apply price_integralZ_finite m (test_slice hr hx)
  intro t ht
  exact Price.sum fun i _ => (((d.price hx).apply i).mul ((c i).price (rad_in hx ht))).mono (by simp)

end

lemma rad_track {f : K → Form} (c : ∀ i, Track d.zone k p (fun t => f t i))
    (e : ∀ t ∈ delta, d.ExactForm (f t)) : Track d.zone (k + 1) p (fun t => rad (f t)) where
  each ht := rad_cost (fun i => (c i).each ht) (e _ ht)
  arc hx := arc_integralZ_finite
    (fun _ ht => Arc.sum (fun i _ => .mul (.const _) ((c i).arc (rad_in hx ht))))
    (fun _ ht => test_slice (fun i => ((c i).each ht).reg) hx)

/-! ### Presenting harmonic functions as partial derivatives -/

def pair (i : Axis) (a b : Plane → K) : Form :=
  fun m => if m = i then a else b

lemma pair_track {a b : K → Plane → K} (c : Track d.zone k p a)
    (c' : Track d.zone k p b) (i m) :
    Track d.zone k p (fun t => pair i (a t) (b t) m) := by
  unfold pair
  by_cases h : m = i
  · simpa [h] using c
  · simpa [h] using c'

section
variable {i j : Axis} (ne : i ≠ j)
include ne

private lemma cases_axis (m) : m = i ∨ m = j := by
  unfold Axis at *
  omega

lemma pair_exact {a b} (h : Set.EqOn (dx i b) (dx j a) d.zone.set) :
    d.ExactForm (pair i a b) := by
  intro m n x hx
  rcases cases_axis ne m with rfl | rfl <;> rcases cases_axis ne n with rfl | rfl <;>
    simp [pair, ne.symm, h hx]

lemma lap_ij (f : Plane → K) (x) : lap2 f x = dx i (dx i f) x + dx j (dx j f) x := by
  fin_cases i <;> fin_cases j
  · contradiction
  · exact lap_eq f x
  · exact (lap_eq f x).trans (add_comm ..)
  · contradiction

end

def prim (i j : Axis) (f : Plane → K) :=
  rad (pair i f (rad (pair i (dx j f) (fun x => -dx i f x))))

lemma prim_track {i j} (ne : i ≠ j) {f : K → Plane → K}
    (c : Track d.zone 2 p f)
    (h : ∀ t ∈ delta, ∀ x ∈ d.zone.set, lap2 (f t) x = 0) :
    Track d.zone 3 p (fun t => prim i j (f t)) ∧
      ∀ t ∈ delta, ∀ x ∈ d.zone.set,
        lap2 (prim i j (f t)) x = 0 ∧ dx i (prim i j (f t)) x = f t x := by
  have ta := pair_track (c.der j) (c.der i).neg i
  let a t := pair i (dx j (f t)) (fun x => -dx i (f t) x)
  have ea t (ht : t ∈ delta) : d.ExactForm (a t) := by
    apply pair_exact ne
    intro x hx
    have he := h t ht x hx
    rw [lap_ij ne] at he
    exact (dx_linear ((c.each ht).der i |>.hol hx) (-LinearMap.id) i).trans
      (neg_eq_of_add_eq_zero_right he)
  have da t ht m : Set.EqOn (dx m (rad (a t))) (a t m) d.zone.set :=
    fun _ hx => rad_dx (fun i => ((ta i).each ht).reg) (ea t ht) hx m
  let b t := pair i (f t) (rad (a t))
  have tb := pair_track c (rad_track ta ea) i
  have eb t (ht : t ∈ delta) : d.ExactForm (b t) := by
    apply pair_exact ne
    simpa [a, pair] using da t ht i
  refine ⟨rad_track tb eb, ?_⟩
  intro t ht x hx
  have db m : Set.EqOn (dx m (prim i j (f t))) (b t m) d.zone.set :=
    fun _ hy => rad_dx (fun i => ((tb i).each ht).reg) (eb t ht) hy m
  constructor
  · rw [lap_ij ne, dx_congr (db i) i hx, dx_congr (db j) j hx]
    simp only [b, pair, ite_eq_left, ite_eq_right ne.symm, da t ht j hx]
    simp [a, pair, ne.symm]
  · simpa [b, pair] using db i hx

lemma prim_zero {i j} (ne : i ≠ j) {f : Plane → K} (e : Set.EqOn f 0 d.zone.set)
    (hx : x ∈ d.zone.set) : prim i j f x = 0 := by
  apply zero_of_price
  intro q
  have z : Cost d.zone 2 q f := Cost.zero.congr e.symm
  exact (prim_track ne z.track (fun _ _ _ hy =>
    (lap_congr e hy).trans (lap_const _ _))).1.atZero.price hx

end Disk

/-! ## Flat gauge

The divergence of trace reversal with respect to eta. Also
parity (both fiber coordinates changing sign); here we only define
the slot condition, for symmetric metric arguments.
-/

abbrev V4 := KV 4
abbrev M4 := KMat 4 4
abbrev VField := Plane → V4
abbrev MField := Plane → M4

def unmixed (m : M4) : Prop := ∀ i j, m (mer i) (fiber j) = 0
def straight (v : V4) : Prop := ∀ j, v (fiber j) = 0

def flatTrace (m : M4) := m 0 1 + m 1 0 + m 2 2 + m 3 3

def beltRow (i : Axis) : M4 →ₗ[K] V4 where
  toFun m j := m (mer i) j - (if mer i = j then flatTrace m / 2 else 0)
  map_add' a b := by
    funext j; simp [flatTrace]; split <;> ring
  map_smul' s a := by
    funext j; simp [flatTrace]; split <;> ring

def bill (m : MField) (x : Plane) :=
  beltRow 0 (dx 0 m x) + beltRow 1 (dx 1 m x)

variable {x : Plane} {p : ℝ} {m n : MField}

lemma beltRow_apply (i m j) :
    beltRow i m j = m (mer i) j - (if mer i = j then flatTrace m / 2 else 0) := rfl

lemma row_price (i) {m} (h : Price p m) : Price p (beltRow i m) := by
  rw [price_pi_iff]
  intro j
  rw [beltRow_apply]
  unfold flatTrace; split <;> zprice [h]

lemma bill_add (h : HolAt m x) (h' : HolAt n x) :
    bill (fun x => m x + n x) x = bill m x + bill n x := by
  simp only [bill, dx_add h h', map_add]
  abel

lemma bill_sub (h : HolAt m x) (h' : HolAt n x) :
    bill (fun x => m x - n x) x = bill m x - bill n x := by
  simp only [bill, dx_sub h h', map_sub]
  abel

lemma bill_const (a : M4) (x) : bill (fun _ => a) x = 0 := by simp [bill, dx_const]

lemma Track.toBill {z : Zone} {k} {m : K → MField} (c : Track z (k + 1) p m) :
    Track z k p (fun t => bill (m t)) :=
  ((c.der 0).linear _ (row_price 0)).add ((c.der 1).linear _ (row_price 1))

lemma bill_congr {z : Zone} (e : Set.EqOn m n z.set) : Set.EqOn (bill m) (bill n) z.set := by
  intro x hx; simp only [bill, dx_congr e 0 hx, dx_congr e 1 hx]

def cell (a b : Fin 4) : M4 →ₗ[K] K where
  toFun m := m a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dx_slot (h : HolAt m x) (a b i) : dx i m x a b = dx i (fun x => m x a b) x :=
  (dx_linear h (cell a b) i).symm

lemma dx_v (v : VField) (h : HolAt v x) (a i) :
    dx i v x a = dx i (fun x => v x a) x :=
  (dx_linear h (LinearMap.proj a) i).symm

lemma row_fiber (i m j) : beltRow i m (fiber j) = m (mer i) (fiber j) := by
  rw [beltRow_apply, ite_eq_right, sub_zero]
  fin_cases i <;> fin_cases j <;> decide

lemma straight_bill {z : Zone} (hx : x ∈ z.set) (h : HolAt m x)
    (u : ∀ x ∈ z.set, unmixed (m x)) :
    straight (bill m x) := by
  intro j
  have e (i) : beltRow i (dx i m x) (fiber j) = 0 := by
    rw [row_fiber, dx_slot h,
      dx_congr (g := fun _ => 0) (fun _ hy => u _ hy i j) i hx, dx_const]
  simp [bill, e]

namespace Disk

/-! ### Harmonic lift into free metric data

As in the cited proof: meridian diagonal and fiber-cross
entries. Here rather than undo trace reversal we complete the
correction to trace free (by adding another harmonic term).
-/

def tabs (v : V4) : M4 :=
  let b := -(v 2 + v 3) / 2
  Matrix.of <| vec4
    (vec4 0 b (v 0) 0)
    (vec4 b 0 (v 1) 0)
    (vec4 (v 0) (v 1) (v 2) 0)
    (vec4 0 0 0 (v 3))

def stress : V4 →ₗ[K] M4 where
  toFun := tabs
  map_add' v w := by
    ext i j
    rw [Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> simp [tabs] <;> ring
  map_smul' a v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tabs] <;> ring

private lemma stress_symm (v) : (stress v).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma stress_trace (v) : flatTrace (stress v) = 0 := by
  change flatTrace (tabs v) = 0
  simp [flatTrace, tabs]

private lemma stress_unmixed {v} (u : straight v) : unmixed (stress v) := by
  intro i j
  fin_cases i
  · fin_cases j
    · exact u 0
    · exact u 1
  · fin_cases j <;> rfl

private lemma stress_price {v} (h : Price p v) : Price p (stress v) := by
  rw [price_matrix_iff]
  change ∀ i j, Price p (tabs v i j)
  have b : Price p (-(v 2 + v 3) / 2) := by zprice [h]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [tabs, Matrix.of_apply] <;>
    first | exact .zero | exact b | exact h.apply _

def pick (j : Fin 4) : Axis := if j = 3 then 1 else 0

def batten (v : VField) (x : Plane) : V4 := fun j =>
  prim (pick j) (1 - pick j) (fun y => v y j) x

def supply (v : VField) (x : Plane) : M4 := stress (batten v x)

private lemma pick_ne (j) : pick j ≠ (1 - pick j) := by fin_cases j <;> decide

private lemma grab (v w : V4) (j) :
    (beltRow 0 (stress v) + beltRow 1 (stress w)) j =
    (fun i : Axis => if i = 0 then v else w) (pick j) j := by
  simp only [Pi.add_apply, beltRow_apply, stress_trace, zero_div, ite_self, sub_zero]
  fin_cases j
  · exact add_zero _
  · exact add_zero _
  · exact add_zero _
  · exact zero_add _

variable {d : Disk}

private lemma supply_track {v : K → VField} (c : Track d.zone 2 p v)
    (h : ∀ t ∈ delta, ∀ x ∈ d.zone.set, lap2 (v t) x = 0) :
    Track d.zone 3 p (fun t => supply (v t)) ∧
      ∀ t ∈ delta, ∀ x ∈ d.zone.set,
        lap2 (supply (v t)) x = 0 ∧ bill (supply (v t)) x = v t x := by
  have hk t (ht : t ∈ delta) x (hx : x ∈ d.zone.set) j :
      lap2 (fun x => v t x j) x = 0 := by
    have e := lap_linear ((c.each ht).hol hx) (LinearMap.proj j)
    rw [h t ht x hx, map_zero] at e
    exact e
  have s j := prim_track (pick_ne j) (c.entry j) (fun _ ht _ hx => hk _ ht _ hx j)
  have b : Track d.zone 3 p (fun t => batten (v t)) := .pi fun j => (s j).1
  refine ⟨b.linear stress stress_price, ?_⟩
  intro t ht x hx
  have a := (b.each ht).hol hx
  have e : lap2 (batten (v t)) x = 0 :=
    funext fun j => (lap_linear a (LinearMap.proj j)).symm.trans ((s j).2 t ht x hx).1
  unfold supply bill
  rw [lap_linear a, e, map_zero, dx_linear a, dx_linear a]
  refine ⟨rfl, ?_⟩
  funext j
  rw [grab]
  have g : dx (pick j) (batten (v t)) x j = v t x j :=
    (dx_v _ a ..).trans ((s j).2 t ht x hx).2
  fin_cases j <;> exact g

private lemma supply_unmixed {v : VField} (h : ∀ x ∈ d.zone.set, straight (v x))
    (hx : x ∈ d.zone.set) : unmixed (supply v x) :=
  stress_unmixed (fun j => prim_zero (pick_ne _) (fun _ hy => h _ hy j) hx)

/-! ### Flat solver -/

/-- Solving the Poisson and harmonic equations. -/
structure Balanced (d : Disk) (f : MField) (z : VField) (m : MField) : Prop where
  lap : Set.EqOn (lap2 m) f d.zone.set
  gauge : d.Range (fun x => bill m x - z x)

variable {f g : MField} {z y : VField}

lemma Balanced.congr (h : d.Balanced f z m)
    (em : Set.EqOn m n d.zone.set) (ef : Set.EqOn f g d.zone.set)
    (ez : Set.EqOn z y d.zone.set) : d.Balanced g y n where
  lap := (lap_congr em).symm.trans (h.lap.trans ef)
  gauge := h.gauge.congr (fun _ hx => by dsimp only; rw [ez hx, bill_congr em hx])

lemma bill_reg (h : d.zone.Reg m) : d.zone.Reg (bill m) :=
  ((dx_reg h _).linear _).add ((dx_reg h _).linear _)

lemma Balanced.add (h : d.Balanced f z m) (h' : d.Balanced g y n)
    (hm : d.zone.Reg m) (hn : d.zone.Reg n)
    (hz : d.zone.Reg z) (hy : d.zone.Reg y) :
    d.Balanced (f + g) (z + y) (m + n) where
  lap _ hx := (lap_add (Zone.at_pt hm hx) (Zone.at_pt hn hx)).trans (by rw [h.lap hx, h'.lap hx]; rfl)
  gauge := by
    refine (h.gauge.add h'.gauge ((bill_reg hm).sub hz) ((bill_reg hn).sub hy)).congr ?_
    intro x hx
    have b : bill (m + n) x = _ := bill_add (Zone.at_pt hm hx) (Zone.at_pt hn hx)
    simp only [b, Pi.add_apply]
    abel

lemma Balanced.offset (h : d.Balanced f z m) (hm : d.zone.Reg m) (a : M4) :
    d.Balanced f z (fun x => m x - a) where
  lap _ hx := by rw [lap_sub (Zone.at_pt hm hx) (.const _), lap_const, sub_zero, h.lap hx]
  gauge := h.gauge.congr fun _ hx => by
    rw [bill_sub (Zone.at_pt hm hx) (.const _), bill_const, sub_zero]

lemma Inner.balanced (h : d.Inner f) : d.Balanced f 0 (pot f) where
  lap _ _ := h.band.lap _
  gauge := by
    have hr : d.zone.Reg (pot f) := h.band.pot_reg.mono (Set.subset_univ _)
    simp only [Pi.zero_apply, sub_zero, bill]
    exact ((h.range_der 0).linear (dx_reg hr 0) (beltRow 0)).add
      ((h.range_der 1).linear (dx_reg hr 1) (beltRow 1))
      ((dx_reg hr _).linear _) ((dx_reg hr _).linear _)

/-- Given any Poisson solution m, correct it. -/
def mend (d : Disk) (m : MField) (z : VField) : MField :=
  let v := bill m - z
  let h := v - d.solve (lap2 v)
  m - supply h

private lemma mend_tracks {m : K → MField} {z : K → VField}
    (c : Track d.zone 3 p m) (cz : Track d.zone 2 p z) :
    Track d.zone 3 p (fun t => d.mend (m t) (z t)) ∧
    ∀ t ∈ delta, d.Balanced (lap2 (m t)) (z t) (d.mend (m t) (z t)) := by
  let v t := bill (m t) - z t
  let h t x := v t x - d.solve (lap2 (v t)) x
  have ct : Track d.zone 2 p v := c.toBill.sub cz
  have s := solve_track ct.lap (by decide)
  have ch : Track d.zone 2 p h := ct.sub s
  obtain ⟨a, b⟩ := supply_track ch (fun t ht x hx => by
    rw [lap_sub ((ct.each ht).hol hx) ((s.each ht).hol hx),
      lap_solve (ct.lap.each ht).reg hx, sub_self])
  refine ⟨c.sub a, ?_⟩
  intro t ht
  change d.Balanced _ _ (fun x => m t x - supply (h t) x)
  constructor
  · intro x hx
    rw [lap_sub ((c.each ht).hol hx) ((a.each ht).hol hx), (b t ht x hx).1, sub_zero]
  · apply (solve_range (ct.lap.each ht).reg).congr
    intro x hx
    dsimp only
    rw [bill_sub ((c.each ht).hol hx) ((a.each ht).hol hx), (b t ht x hx).2]
    simp only [h, v, Pi.sub_apply]
    abel

/-- The correction used for inhomogeneous sources in the iteration. -/
def pump (d : Disk) (f : MField) (z : VField) : MField :=
  let n := d.mend (d.solve f) z
  fun x => n x - n 0

lemma pump_track {f : K → MField} {z : K → VField}
    (c : Track d.zone 1 p f) (cz : Track d.zone 2 p z) :
    Track d.zone 3 p (fun t => d.pump (f t) (z t)) :=
  let t := (mend_tracks (solve_track c le_rfl) cz).1
  t.sub (t.center d.zero)

lemma pump_cost (c : Cost d.zone 1 p f) (cz : Cost d.zone 2 p z) :
    Cost d.zone 3 p (d.pump f z) :=
  (pump_track c.track cz.track).atZero

lemma pump_law (c : Cost d.zone 1 p f) (cz : Cost d.zone 2 p z) :
    d.Balanced f z (d.pump f z) := by
  obtain ⟨t, b⟩ := mend_tracks (solve_cost c le_rfl).track cz.track
  exact ((b 0 zero_mem_delta).congr (fun _ _ => rfl) (fun _ => lap_solve c.reg)
    (fun _ _ => rfl)).offset t.atZero.reg _

lemma pump_center : d.pump f z 0 = 0 := sub_self _

lemma pump_null (cf : Set.EqOn f 0 d.zone.set) (cz : Set.EqOn z 0 d.zone.set)
    (hx : x ∈ d.zone.set) : d.pump f z x = 0 := by
  apply zero_of_price
  intro q
  exact (pump_cost (Cost.zero.congr cf.symm) (Cost.zero.congr cz.symm)).price hx

lemma solve_symm (hf : ∀ x ∈ d.zone.set, (f x).IsSymm) (x) : (d.solve f x).IsSymm := by
  let L : M4 →ₗ[K] M4 :=
    { toFun := Matrix.transpose
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change L (d.solve f x) = d.solve f x
  rw [← solve_linear, solve_congr (f := fun x => L (f x)) (g := f) (fun _ hx => (hf _ hx).eq)]

lemma pump_symm (hf : ∀ x ∈ d.zone.set, (f x).IsSymm) (z x) : (d.pump f z x).IsSymm :=
  ((solve_symm hf x).sub (stress_symm _)).sub ((solve_symm hf 0).sub (stress_symm _))

lemma Inner.pot_symm (h : d.Inner f) (hf : ∀ x ∈ d.zone.set, (f x).IsSymm)
    (x) : (pot f x).IsSymm := by
  rw [← h.fill]
  exact solve_symm hf x

lemma solve_unmixed (hf : ∀ x ∈ d.zone.set, unmixed (f x)) (x) : unmixed (d.solve f x) := by
  intro i j
  change cell (mer i) (fiber j) (d.solve f x) = _
  rw [← solve_linear]
  refine (congrFun (solve_congr ?_) x).trans (solve_zero ..)
  exact fun _ hx => hf _ hx i j

private lemma high_straight {v} (r : d.zone.Reg v) (u : ∀ x ∈ d.zone.set, straight (v x))
    (hx : x ∈ d.zone.set) :
    straight (v x - d.solve (lap2 v) x) := by
  intro j
  let L : V4 →ₗ[K] K := LinearMap.proj (fiber j)
  change v x (fiber j) - L (d.solve (lap2 v) x) = _
  have e : Set.EqOn (fun y => L (v y)) (fun _ => 0) d.zone.set := fun _ hy => u _ hy j
  have e' : Set.EqOn (fun y => L (lap2 v y)) (fun _ => 0) d.zone.set :=
    fun _ hy => (lap_linear (Zone.at_pt r hy) L).symm.trans ((lap_congr e hy).trans (lap_const ..))
  rw [u x hx j, ← solve_linear, solve_congr e', solve_zero, sub_zero]

lemma pump_unmixed (cf : d.zone.Reg f) (cz : d.zone.Reg z)
    (hf : ∀ x ∈ d.zone.set, unmixed (f x)) (hz : ∀ x ∈ d.zone.set, straight (z x))
    (hx : x ∈ d.zone.set) : unmixed (d.pump f z x) := by
  have c := solve_reg cf
  let v := bill (d.solve f) - z
  have hv x (hx : x ∈ d.zone.set) : straight (v x) := fun i =>
    sub_eq_zero.mpr ((straight_bill hx (Zone.at_pt c hx)
      (fun _ _ => solve_unmixed hf _) i).trans (hz x hx i).symm)
  have e x (hx : x ∈ d.zone.set) : unmixed (d.mend (d.solve f) z x) := fun i j =>
    sub_eq_zero.mpr ((solve_unmixed hf x i j).trans (supply_unmixed
      (fun _ => high_straight ((bill_reg c).sub cz) hv) hx i j).symm)
  exact fun i j => sub_eq_zero.mpr ((e x hx i j).trans (e 0 d.zero i j).symm)

end Disk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Forge
