module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Peel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Furnace

/-!
# Passing nonlinear compositions through the grammar

For the axial exit (ADS `dann`, compare F D11; data to hand to the
meridional fan). Here we're concerned not directly with harmonics
of the metric but harmonics of a *canonical map*, as represented by
a mixed generating function. We will want to check demodulated frequency
tests **after** the final peel to produce this map. We handle infinite
series the same way as finite ones, by working in a grammar closed under
locally uniform limits. (This file is the grammar-preservation argument,
not the frequency tests themselves.)

A closed linear space of profiles, also closed under multiplication,
supports a powerful substitution rule:

* for each fixed auxiliary argument near zero, suppose we have a profile in
  the space, with analytic dependence on the argument
* we can plug in sufficiently small **variable** values from the space.

Neither the auxiliary surface nor the variable values need to vary
analytically with respect to profile variables. And the radius we may
plug in is dictated by analytic width, even if grammar membership is only
known on a much smaller auxiliary disc at first (`Echo.Drop`, `Echo.Bend`).

We track this through carrying a plate from zero, with a generator
restricted to a moving energy shell; the shell itself need not preserve
grammar (`Key`, masked implicit substitution). Besides grammar membership
we track simultaneously a **sharper** width in momentum; the condition for
the carry generator (and then for the map) is called `Acoustic`.
To pass through the carry we use Picard iteration of the mixed action
equation, even for capturing approximate solutions up to some high
price. This not only means we can work with the specified canonical
construction of the map, by its action law; we can also handle changing
some loads of the solver and adding masks, for a new carry whose generator
is a sufficiently precise representative only locally.

The intended invocation is on `Tune.action`, via `Process`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Engine ZoomCalc Filter
open scoped Classical

variable [Zoom]
variable {X R : Type} [Prices X] [Reps X R]

/-- A unital, multiplicatively closed, stable space. -/
structure Echo (X : Type) [Prices X] {R : Type} [Reps X R] where
  room : Space X
  stable : room.Stable
  one : room 1
  mul {f g} : room f → room g → room (f*g)

namespace Echo
variable (e : Echo X)

/-- The real-on-real predicate. -/
def In (f : X → K) : Prop := e.room (fun x => f x)

namespace In
variable {e} {f g : X → K}

theorem congr (h : e.In f) (hfg : ∀ x, f x = g x) : e.In g :=
  funext hfg ▸ h

theorem add (h : e.In f) (k : e.In g) : e.In (fun x => f x + g x) := by
  unfold In
  simp only [KC.ofK_add]
  exact e.stable.add (f := fun _ x => f x) (g := fun _ x => g x) h k

theorem sub (h : e.In f) (k : e.In g) : e.In (fun x => f x - g x) := by
  unfold In
  simp only [KC.ofK_sub]
  exact e.stable.sub (f := fun _ x => f x) (g := fun _ x => g x) h k

theorem mul (h : e.In f) (k : e.In g) : e.In (fun x => f x * g x) := by
  unfold In
  simp only [KC.ofK_mul]
  exact e.mul (f := fun x => f x) (g := fun x => g x) h k

theorem const (z : K) : e.In (fun _ => z) := by
  unfold In
  have h := e.stable.smul (KC.ofK z) (f := 1) e.one
  change e.room (fun _ => KC.ofK z * 1) at h
  simpa only [mul_one] using h

theorem zero : e.In (fun _ => 0) := .const _

theorem approx (h : ∀ p, ∃ g, e.In g ∧ ∀ x, Price p (g x - f x)) :
    e.In f := by
  choose g hg hp using h
  refine e.stable.limNet (l := atTop) (f := fun _ x => f x)
    (F := fun p _ x => g p x) ?_ hg

  intro _ p q
  refine (eventually_ge_atTop p).mono ?_
  intro r hr x _
  rw [← KC.ofK_sub]
  exact ((hp r x).mono hr).ofK

theorem integral {I S : Type} [Reps I S] (μ : MeasureZ I) [μ.Finite]
    {F : I → X → K}
    (hh : LiftsOn (Function.uncurry F) (μ.set ×ˢ Set.univ))
    (h : ∀ i ∈ μ.set, e.In (F i)) :
    e.In (fun x => ∫ᶻ i, F i x ∂μ) := by
  have eqn x : KC.ofK (∫ᶻ i, F i x ∂μ) = ∫ᶻ i, KC.ofK (F i x) ∂μ :=
    map_integralZ μ _ (Algebra.linearMap K KC)
  unfold In
  simp only [eqn]
  exact e.stable.integral (F := fun i _ x => KC.ofK (F i x)) (fun _ => hh.ofK) h

end In

/-! ## The auxiliary arc -/

/-- There is no regularity requirement in `x` here. -/
structure Drop (q v : ℝ) (f : X → K → K) : Prop where
  arc : ∀ x, Arc (f x)
  bound : ∀ x t, t ∈ delta → Price q (f x t)
  test : ∀ t, Price v t → e.In (fun x => f x t)

variable {e} {q v : ℝ} {f : X → K → K} [ArcTheory]

namespace Drop

/-- Divide after removing the constant; the test for 0 requires a limit. -/
theorem shift (h : e.Drop q v f) : e.Drop q v (fun x => shiftZ (f x)) := by
  have hb x := (h.arc x).price_shift (h.bound x)
  have test (t : K) (ht : Price v t) (ht0 : t ≠ 0) :
      e.In (fun x => shiftZ (f x) t) := by
    refine ((In.const t⁻¹).mul ((h.test t ht).sub (h.test 0 (.zero)))).congr fun x => ?_
    rw [← smul_shiftZ, smul_eq_mul, inv_mul_cancel_left₀ ht0]
  refine ⟨fun x => (h.arc x).shift, hb, fun t ht => ?_⟩
  by_cases ht0 : t ≠ 0
  · exact test t ht ht0

  rw [not_ne_iff.mp ht0]
  refine .approx fun p => ?_
  let r := max 1 (max v (p-q))
  have h1 : 0 < r := one_pos.trans_le (le_max_left _ _)
  have h2 : max v (p-q) ≤ r := le_max_right _ _
  refine ⟨_, test (mon r) ((Price.mon _).mono (le_trans (le_max_left ..) h2))
    (ExactPrice.mon r).ne_zero, fun x => ?_⟩
  refine ((h.arc x).shift.price_sub (hb x)
    (mem_delta.mpr ((Price.mon _).high h1))
    zero_mem_delta (q := r) (by rw [sub_zero]; exact Price.mon r)).mono ?_
  exact sub_le_iff_le_add'.mp (le_trans (le_max_right ..) h2)

variable {t : X → K} {r : ℝ}

/-- Evaluate at an argument of positive price, up to a desired price. -/
theorem approx (h : e.Drop q v f) (ht : e.In t)
    (hr : 0 < r) (hb : ∀ x, Price r (t x)) (n : ℕ) :
    ∃ g, e.In g ∧ ∀ x, Price (q+n*r) (g x - f x (t x)) := by
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine ⟨_, .zero, fun x => Price.zero.sub ?_⟩
    exact h.bound _ _ (mem_delta.mpr ((hb x).high hr))
  | succ n ih =>
    obtain ⟨g, hg, err⟩ := ih h.shift
    refine ⟨_, (ht.mul hg).add (h.test _ .zero), fun x => ?_⟩
    rw [add_sub_assoc, ← neg_sub (f x (t x)), ← smul_shiftZ, smul_eq_mul,
      ← sub_eq_add_neg, ← mul_sub]

    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, add_comm _ r]
    exact (hb x).mul (err x)

/-- Substitution into the arc. -/
theorem eval (h : e.Drop q v f) (ht : e.In t)
    (hr : 0 < r) (hb : ∀ x, Price r (t x)) :
    e.In (fun x => f x (t x)) := by
  refine .approx fun p => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((p-q)/r)
  obtain ⟨g, hg, err⟩ := h.approx ht hr hb n
  have hp := sub_le_iff_le_add'.mp ((div_lt_iff₀ hr).mp hn).le
  exact ⟨_, hg, fun x => (err x).mono hp⟩

end Drop

/-! ## Several variables -/

variable {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
variable {w r : ℝ}

/-- Near a base point varying with the profile variable, analytic
dependence, with constant Price bound; and grammar membership at
all sufficiently small constant displacements from center. -/
structure Bend (e : Echo X) (q w : ℝ) (u : X → Y) (f : X → Y → K) : Prop where
  hol : ∀ x, Hol (f x) (disc w (u x))
  bound : ∀ x y, y ∈ disc w (u x) → Price q (f x y)
  test : ∃ v, ∀ d, Price v d → e.In (fun x => f x (u x + d))

namespace Bend
variable {u : X → Y} {f : X → Y → K} {z : Y} {a : X → K}

omit [ArcTheory] in
theorem in_ (h : e.Bend q w u f) : e.In (fun x => f x (u x)) := by
  obtain ⟨v, hv⟩ := h.test
  simpa only [add_zero] using hv 0 .zero

omit [ArcTheory] in
theorem drop (h : e.Bend q w u f) (hz : Price w z) :
    ∃ s, e.Drop q s (fun x t => f x (u x + t • z)) := by
  obtain ⟨v, hv⟩ := h.test
  refine ⟨v-w, fun x => (h.hol x).line hz, ?_, ?_⟩
  · exact fun x _ ht => h.bound x _ (mapsTo_line_disc _ hz ht)
  · exact fun t ht => hv _ (by simpa only [sub_add_cancel] using ht.smul hz)

omit [ArcTheory] in
theorem offset (h : e.Bend q w u f) :
    ∃ v, ∀ d, Price v d → e.Bend q w (fun x => u x + d) f := by
  obtain ⟨v, hv⟩ := h.test
  refine ⟨max v (w+1), fun d hd => ?_⟩
  have m (x : X) : u x + d ∈ disc w (u x) :=
    add_mem_disc (hd.high ((lt_add_one w).trans_le (le_max_right ..)))
  refine ⟨fun x => (h.hol x).center (m x),
    fun x y hy => h.bound x y (disc_subset (m x) hy), v, fun d' hd' => ?_⟩
  simp only [add_assoc]
  exact hv _ ((hd.mono (le_max_left ..)).add hd')

private theorem eval (h : e.Bend q w u f) (hz : Price 0 z)
    (ha : e.In a) (hr : w < r) (hb : ∀ x, Price r (a x)) :
    e.In (fun x => f x (u x + a x • z)) := by
  have hz' : Price w (mon w • z) := by
    simpa only [add_zero] using (Price.mon w).smul hz
  obtain ⟨s, hs⟩ := h.drop hz'
  refine (hs.eval (ha.mul (In.const (mon w)⁻¹))
    (sub_pos.mpr hr) (fun x => (hb x).mul (ExactPrice.mon w).inv.price)).congr ?_
  intro x
  rw [mul_smul, inv_smul_smul₀ (ExactPrice.mon w).ne_zero]

/-- One variable. The grammar test travels with us. -/
theorem add_smul (h : e.Bend q w u f) (hz : Price 0 z)
    (ha : e.In a) (hr : w < r) (hb : ∀ x, Price r (a x)) :
    e.Bend q w (fun x => u x + a x • z) f := by
  obtain ⟨v, hv⟩ := h.offset
  have m (x : X) : u x + a x • z ∈ disc w (u x) := by
    apply add_mem_disc
    exact ((hb x).smul hz).high (by simpa only [add_zero])
  refine ⟨fun x => (h.hol x).center (m x),
    fun x y hy => h.bound x y (disc_subset (m x) hy), v, fun d hd => ?_⟩
  refine ((hv d hd).eval hz ha hr hb).congr fun x => ?_
  rw [add_right_comm]

theorem add_sum {ι : Type} (s : Finset ι) (h : e.Bend q w u f)
    {z : ι → Y} (hz : ∀ i, Price 0 (z i))
    {c : X → ι → K} (hc : ∀ i, e.In (fun x => c x i))
    (hr : w < r) (hb : ∀ x i, Price r (c x i)) :
    e.Bend q w (fun x => u x + ∑ i ∈ s, c x i • z i) f := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, add_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, add_comm (c _ i • _), ← add_assoc]
    exact ih.add_smul (hz i) (hc i) hr (fun x => hb x i)

/-- Differentials at the center also belong to the space. -/
theorem difZ_in (h : e.Bend q w u f) (z : Y) :
    e.In (fun x => difZ (f x) (u x) z) := by
  obtain ⟨r, hr⟩ := exists_price z
  let c := mon (w-r)
  have hz : Price w (c • z) := by
    simpa only [sub_add_cancel] using (Price.mon (w-r)).smul hr
  obtain ⟨v, hv⟩ := h.drop hz
  refine ((In.const c⁻¹).mul (hv.shift.test 0 .zero)).congr fun x => ?_
  have hh := (h.hol x).at_disc mem_disc_self
  rw [← slopeZ_eq_shiftZ, slopeZ_zero, hh.difZ_dir_smul, smul_eq_mul,
    inv_mul_cancel_left₀ (ExactPrice.mon _).ne_zero]

theorem add {u : X → K} {f : X → K → K} (h : e.Bend q w u f)
    (ha : e.In a) (hr : w < r) (hb : ∀ x, Price r (a x)) :
    e.Bend q w (fun x => u x + a x) f := by
  simpa only [smul_eq_mul, mul_one] using h.add_smul .one ha hr hb

theorem add_pi {ι : Type} [Finite ι] {u : X → ι → K} {f : X → (ι → K) → K}
    (h : e.Bend q w u f) {c : X → ι → K} (hc : ∀ i, e.In (fun x => c x i))
    (hr : w < r) (hb : ∀ x, Price r (c x)) :
    e.Bend q w (fun x => u x + c x) f := by
  cases nonempty_fintype ι
  let z (i : ι) : ι → K := Pi.single i 1
  have hz (i : ι) : Price 0 (z i) := by
    refine price_pi_iff.mpr fun j => ?_
    by_cases h : j = i
    · simpa only [h, z, Pi.single_eq_same] using (Price.one (A := K))
    · simp only [z, Pi.single_eq_of_ne h, Price.zero]
  have eqn x : ∑ i, c x i • z i = c x := by
    funext j
    simp [z, Finset.sum_apply, Pi.single_apply]
  simpa only [eqn] using h.add_sum Finset.univ hz hc hr hb

end Bend

end Echo

/-! ## The plate generator grammar -/

open Plate Raw
variable {i : Type} [Finite i]

/-- Parameters of a grammar. There are two widths; the sharper momentum
holomorphy will be used for control of angular frequency. -/
structure Reed (i : Type) [Finite i] where
  echo : Echo (Site i)
  d : ℝ
  w : ℝ
  pos : 0 < d
  narrow : d ≤ w
  hol {f} : echo.In f → ∀ a θ x,
    Hol (fun y => f (a, θ, y)) (disc w x)
  moves {f} : echo.In f → ∃ v, ∀ dx : K4, Price v dx →
    echo.In (fun y => f (y.1, y.2.1, y.2.2 + dx))

abbrev Tune (i : Type) := Air → Clock i → Family K
abbrev Lot (i : Type) := Air × Clock i × K × Pt K

def scope : Set (Lot i) := {z | z.2.2 ∈ strip}

def Tune.play (f : Tune i) (z : Lot i) : K := f z.1 z.2.1 z.2.2.1 z.2.2.2

/-- A profile (including all repetitions of the passage at different
skies and clocks) which preserves all of our desired grammar regularity.
This doesn't require any holomorphy with respect to `s`. -/
structure Acoustic (r : Reed i) (m : ℝ) (f : Tune i) : Prop where
  paid (a θ) {s} : Price 0 s → Paid m (f a θ s)
  lifts : LiftsOn f.play scope
  echo {s p} : Price 0 s → ExactPrice 0 p →
    r.echo.In (fun y => f y.1 y.2.1 s (y.2.2, p))
  hol (a θ x) {s p} : Price 0 s → ExactPrice 0 p →
    Hol (fun q => f a θ s (x, q)) (disc r.d p)

namespace Acoustic
variable {r : Reed i} {m n : ℝ} {f g : Tune i}

theorem zero : Acoustic r m (fun _ _ _ _ => 0) where
  paid _ _ _ _ _ _ := .zero
  lifts := .const _
  echo _ _ := .zero
  hol _ _ _ _ _ _ _ := .const _

theorem sub (hf : Acoustic r m f) (hg : Acoustic r m g) :
    Acoustic r m (fun a θ s z => f a θ s z - g a θ s z) where
  paid a θ _ hs _ hz := (hf.paid a θ hs _ hz).sub (hg.paid a θ hs _ hz)
  lifts := hf.lifts.sub hg.lifts
  echo hs hp := (hf.echo hs hp).sub (hg.echo hs hp)
  hol a θ x _ _ hs hp := (hf.hol a θ x hs hp).sub (hg.hol a θ x hs hp)

variable {s : K} {z : Pt K}

theorem exact_momentum {p q : Fin 3 → K} (hp : ExactPrice 0 p)
    (hq : q ∈ disc r.d p) : ExactPrice 0 q := by
  simpa only [add_sub_cancel] using hp.add ((mem_disc.mp hq).mono r.pos.le)

variable [ArcTheory]

theorem joint (hf : Acoustic r m f) (a θ) (hs : Price 0 s) (hz : z ∈ band) :
    Hol (f a θ s) (disc r.w z.1 ×ˢ disc r.d z.2) :=
  hol_prod (fun x _ => hf.hol a θ x hs hz) fun _ hp =>
    r.hol (hf.echo hs (exact_momentum hz hp)) a θ _

theorem disc_hol (hf : Acoustic r m f) (a θ) (hs : Price 0 s) (hz : z ∈ band) :
    Hol (f a θ s) (disc r.w z) := by
  rw [disc_prod]
  exact (hf.joint a θ hs hz).mono fun _ hy => ⟨hy.1, disc_anti r.narrow hy.2⟩

omit [ArcTheory] in
theorem dp_difZ (F : Pt K → K) (j) (x p) :
    dp F (x, p) j = difZ (fun q => F (x, q)) p (Pi.single j 1) := by
  unfold dp
  conv_lhs => rw [← difZ_line]
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] using
    (difZ_line (f := fun q => F (x, q)) (x := p) (v := Pi.single j 1))

variable [TransferTheory] [FilterTheory]

theorem pder (hf : Acoustic r m f) (j) :
    Acoustic r (m-r.d) (fun a θ s y => dp (f a θ s) y j) := by
  let e : Fin 3 → K := Pi.single j 1
  have p0 : Price 0 e := by
    refine price_pi_iff.mpr fun l => ?_
    by_cases h : l = j
    · simp only [h, e, Pi.single_eq_same]; exact .one
    · simp only [e, Pi.single_eq_of_ne h, Price.zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro a θ s hs ⟨x,p⟩ hp
    simp only [dp_difZ]
    simpa only [add_zero] using (hf.hol a θ x hs hp).price_difZ_disc
      (fun q hq => hf.paid a θ hs _ (exact_momentum hp hq))
      mem_disc_self p0

  · change LiftsOn (fun x : Lot i => difZ (f x.1 x.2.1 x.2.2.1) x.2.2.2 (0,e)) scope
    refine LiftsOn.difZ_family (v := fun _ => (0,e)) (f := fun x : Lot i => f x.1 x.2.1 x.2.2.1)
      (a := fun x : Lot i => x.2.2.2) (U := scope)
      ?_ (fun z hz => hf.disc_hol _ _ hz.1 hz.2) (.snd (.snd (.snd .id))) (.const _)
    refine hf.lifts.comp
      (f := fun z : Lot i × Pt K => (z.1.1,z.1.2.1,z.1.2.2.1,z.2))
      ((LiftsOn.id.fst.fst).pair (LiftsOn.id.fst.snd.fst.pair
        (LiftsOn.id.fst.snd.snd.fst.pair (.snd .id)))) ?_
    exact fun _ hz => ⟨hz.1.1, disc_subset_band hz.1.2 (r.pos.le.trans r.narrow) hz.2⟩
  · intro s p hs hp
    simp only [dp_difZ]
    refine Echo.Bend.difZ_in (u := fun _ => p) (w := r.d) (q := m)
      (f := fun (z : Site i) q => f z.1 z.2.1 s (z.2.2,q)) ?_ e
    refine ⟨fun _ => hf.hol _ _ _ hs hp,
      fun _ _ hq => hf.paid _ _ hs _ (exact_momentum hp hq), r.d,
      fun d hd => hf.echo hs (hp.add (hd.high r.pos))⟩
  · intro a θ x s p hs hp
    simp only [dp_difZ]
    exact (hf.hol a θ x hs hp).hol_difZ_const (.disc _ _) _

omit [TransferTheory] [FilterTheory] in
theorem shift (hf : Acoustic r m f)
    {c : Air → Clock i → K → Pt K → K4}
    (hc : ∀ j, Acoustic r n (fun a θ s y => c a θ s y j)) (hn : r.w < n) :
    Acoustic r m (fun a θ s y => f a θ s (y.1 + c a θ s y, y.2)) := by
  have cp a θ {s} (hs : Price 0 s) {y} (hy : y ∈ band) :
      Price n (c a θ s y) := price_pi_iff.mpr fun j => (hc j).paid a θ hs y hy
  refine ⟨fun a θ _ hs _ hy => hf.paid a θ hs _ hy, ?_, ?_, ?_⟩
  · let U (x : Lot i) := c x.1 x.2.1 x.2.2.1 x.2.2.2
    have hu : LiftsOn U scope := .pi fun j => (hc j).lifts
    have hz : LiftsOn (fun x : Lot i => x.2.2.2) scope := LiftsOn.id.snd.snd.snd
    exact hf.lifts.comp (LiftsOn.id.fst.pair
      (LiftsOn.id.snd.fst.pair (LiftsOn.id.snd.snd.fst.pair
      ((hz.fst.add hu).pair hz.snd)))) (fun _ hx => hx)

  · intro s p hs hp
    have b : r.echo.Bend m r.w (fun y => y.2.2) (fun y x => f y.1 y.2.1 s (x,p)) :=
      ⟨fun _ => r.hol (hf.echo hs hp) _ _ _,
        fun _ _ _ => hf.paid _ _ hs _ hp,
        r.moves (hf.echo hs hp)⟩
    exact (b.add_pi (c := fun y => c y.1 y.2.1 s (y.2.2,p))
      (fun j => (hc j).echo hs hp) hn (fun _ => cp _ _ hs hp)).in_
  · intro a θ x s p hs hp
    have u : Hol (fun q => c a θ s (x,q)) (disc r.d p) :=
      hol_pi_iff.mpr fun j => (hc j).hol a θ x hs hp
    refine (hf.joint a θ hs (z := (x,p)) hp).comp
      (((Hol.const x).add u).pair .id) (fun _ hq => ⟨add_mem_disc ?_, hq⟩)
    exact (cp _ _ hs (exact_momentum hp hq)).high hn

theorem dst_comp (hf : Acoustic r m f) (hg : Acoustic r n g)
    (hn : r.w < n-r.d) :
    Acoustic r m (fun a θ s y => f a θ s (dst (g a θ s) y)) := by
  refine hf.shift
    (c := fun a θ s y => Fin.cons 0 (dp (g a θ s) y)) (fun j => ?_) hn
  cases j using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using
      (zero (r := r) (m := n-r.d))
  | succ j => simpa only [Fin.cons_succ] using hg.pder j

end Acoustic

/-! ## Integration and limits -/

def Tune.primitive (f : Tune i) : Tune i :=
  fun a θ s y => ∫ᶻ t, f a θ t y ∂(boxZ 1 s)

namespace Acoustic
variable {r : Reed i} {m : ℝ} {f : Tune i} {y : Pt K} {s : K}

theorem lifts_time (hf : Acoustic r m f) (a θ) (hy : y ∈ band) :
    LiftsOn (fun t => f a θ t y) {t | Price 0 t} := by
  exact hf.lifts.comp
    ((LiftsOn.const a).pair ((LiftsOn.const θ).pair (LiftsOn.id.pair (.const y))))
    (fun _ ht => ⟨ht, hy⟩)

theorem on_interval (hs : Price 0 s) : Set.uIcc 1 s ⊆ {t | Price 0 t} := by
  have helper {a b t : K} (ha : Price 0 a) (hb : Price 0 b) (h : a ≤ t ∧ t ≤ b) :
      Price 0 t := by
    rcases le_total 0 t with h'|h'
    · exact hb.of_le h' h.2
    · simpa using ha.neg.of_le (neg_nonneg.mpr h') (neg_le_neg h.1)
  intro t ht
  exact (Set.mem_uIcc.mp ht).elim (helper .one hs) (helper hs .one)

theorem on_box (hs : Price 0 s) : (boxZ 1 s).set ⊆ {t | Price 0 t} :=
  boxZ_set_k 1 s ▸ on_interval hs

theorem time_price [IntegrationTheory] [GenericAPI.BoundTheory] (hs : Price 0 s)
    {F : K → K} (h : LiftsOn F {t | Price 0 t})
    (hp : ∀ t, Price 0 t → Price m (F t)) :
    Price m (integralZ (boxZ 1 s) F) := by
  have hm : Price 0 (boxZ 1 s).mass := by rw [boxZ_mass_k]; exact hs.sub .one
  simpa only [zero_add] using price_integralZ_finite hm (h.mono (on_box hs))
    (fun _ ht => hp _ (on_box hs ht))

theorem primitive [IntegrationTheory] [GenericAPI.BoundTheory] (hf : Acoustic r m f) :
    Acoustic r m f.primitive := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun a θ _ hs _ hy => time_price hs (hf.lifts_time a θ hy)
      (fun _ ht => hf.paid _ _ ht _ hy)
  · refine liftsOn_boxZ
      (f := fun (z : Lot i) t => f z.1 z.2.1 t z.2.2.2)
      (.const 1) (LiftsOn.id.snd.snd.fst) ?_
    exact hf.lifts.comp (f := fun z : Lot i × K => (z.1.1,z.1.2.1,z.2,z.1.2.2.2))
      (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair
        (LiftsOn.id.snd.pair LiftsOn.id.fst.snd.snd.snd)))
      (fun _ hz => ⟨on_box hz.1.1 hz.2, hz.1.2⟩)
  · intro s p hs hp
    refine Echo.In.integral (boxZ 1 s)
      (F := fun t (y : Site i) => f y.1 y.2.1 t (y.2.2,p)) ?_ (fun _ ht => hf.echo (on_box hs ht) hp)
    exact hf.lifts.comp (f := fun z : K × Site i => (z.2.1,z.2.2.1,z.1,z.2.2.2,p))
      (LiftsOn.id.snd.fst.pair (LiftsOn.id.snd.snd.fst.pair
        (LiftsOn.id.fst.pair (LiftsOn.id.snd.snd.snd.pair (.const p)))))
      (fun _ hz => ⟨on_box hs hz.1, hp⟩)

  · intro a θ x s p hs hp γ arc maps
    refine arc_integralZ_finite (f := fun t u => f a θ u (x,γ t))
      (μ := boxZ 1 s)
      (fun _ hu => hf.hol _ _ _ (on_box hs hu) hp arc maps)
      (fun _ ht => (hf.lifts_time _ _ (exact_momentum hp (maps ht))).mono (on_box hs))

theorem approx [ArcTheory] (h : ∀ p, ∃ g, Acoustic r m g ∧
    ∀ a θ s, Price 0 s → Paid p (g a θ s - f a θ s)) :
    Acoustic r m f := by
  choose g hg hp using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a θ s hs z hz
    simpa only [Pi.sub_apply, sub_sub_cancel] using
      ((hg m).paid a θ hs z hz).sub (hp m a θ s hs z hz)
  · exact .limit fun q => ⟨_, (hg q).lifts, fun _ hz => hp q _ _ _ hz.1 _ hz.2⟩
  · exact fun hs hz => .approx fun q => ⟨_, (hg q).echo hs hz,
      fun _ => hp q _ _ _ hs _ hz⟩
  · intro a θ x s p hs h0 γ arc maps
    refine arc_of_limZ (l := atTop)
      (g := fun q t => g q a θ s (x,γ t))
      (.of_forall fun q => (hg q).hol _ _ _ hs h0 arc maps) (fun _ ht e => ?_)
    exact (eventually_ge_atTop e).mono fun q hq =>
      (hp q _ _ _ hs _ (exact_momentum h0 (maps ht))).mono hq

end Acoustic

/-! ## Comparison with the actual plate -/

/-- Estimate a derivative at all parameter values, then conclude a price
for the value. -/
theorem price_primitive [IntegrationTheory] {f g : K → K} {p : ℝ} {s : K}
    (hl : LiftsOn f {t | Price 0 t})
    (hd : ∀ t, Price 0 t → HasDifZ f t 1 (g t))
    (hp : ∀ t, Price 0 t → Price p (g t)) (h0 : Price p (f 1)) (hs : Price 0 s) :
    Price p (f s) := by
  have helper {a b : K} (h : a < b)
      (hm : Set.Icc a b ⊆ Set.uIcc 1 s) : Price p (f b - f a) := by
    have ht := hm.trans (Acoustic.on_interval hs)
    obtain ⟨x, hx, hx'⟩ := mean_valueZ h (hl.mono ht)
      (fun _ hy => hd _ (ht (Set.Ioo_subset_Icc_self hy)))
    have hba : Price 0 (b-a) :=
      Price.sub (ht (Set.right_mem_Icc.mpr h.le)) (ht (Set.left_mem_Icc.mpr h.le))
    rw [hx']
    simpa only [add_zero] using (hp x (ht <| Set.Ioo_subset_Icc_self hx)).mul hba
  rcases lt_trichotomy 1 s with h|h|h
  · simpa only [sub_add_cancel] using (helper h Set.Icc_subset_uIcc).add h0
  · exact h ▸ h0
  · simpa only [sub_sub_cancel] using h0.sub (helper h (Set.uIcc_comm s 1 ▸ Set.Icc_subset_uIcc))

section Dest

variable [ArcTheory] {u p : ℝ} {y z : Pt K} {F G : Fn K}

private theorem price_dp (h : Hol F (disc u z)) (hp : ∀ y ∈ disc u z, Price p (F y))
    (hy : y ∈ disc u z) (j) : Price (p-u) (dp F y j) := by
  have hv : Price 0 ((0,Pi.single j 1) : Pt K) := by
    refine ⟨?_, price_pi_iff.mpr fun i => ?_⟩
    · exact Price.zero
    · by_cases e : i = j
      · simp only [e, Pi.single_eq_same]; exact Price.one
      · simp only [Pi.single_eq_of_ne e, Price.zero]
  simpa only [dp, add_zero] using h.price_difZ_disc hp hy hv

theorem dst_stay (h : Hol F (disc u z)) (hp : ∀ y ∈ disc u z, Price p (F y))
    (hu : 2*u < p) (hy : y ∈ disc u z) : dst F y ∈ disc u z := by
  have hd : Price (p-u) (dst F y - y) := by
    refine ⟨?_, ?_⟩
    · change Price _ (y.1 + Fin.cons 0 (dp F y) - y.1)
      rw [add_sub_cancel_left]
      refine price_pi_iff.mpr fun j => ?_
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero, Price.zero]
      | succ j => rw [Fin.cons_succ]; exact price_dp h hp hy j
    · change Price _ (y.2-y.2)
      rw [sub_self]
      exact .zero
  exact disc_subset hy (hd.high (lt_sub_iff_add_lt.mpr (by rwa [← two_mul])))

theorem dst_diff (h : Hol F (disc u z)) (k : Hol G (disc u z))
    (hp : ∀ y ∈ disc u z, Price p (F y - G y))
    (hy : y ∈ disc u z) : Price (p-u) (dst F y - dst G y) := by
  refine ⟨?_, ?_⟩
  · change Price _ (y.1 + Fin.cons 0 (dp F y) - (y.1 + Fin.cons 0 (dp G y)))
    rw [add_sub_add_left_eq_sub]
    refine price_pi_iff.mpr fun j => ?_
    rw [Pi.sub_apply]
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero, sub_self, Price.zero]
    | succ j =>
      rw [Fin.cons_succ, Fin.cons_succ, dp, dp, ← (h.at_disc hy).difZ_sub (k.at_disc hy)]
      exact price_dp (h.sub k) hp hy j
  · change Price _ (y.2-y.2)
    rw [sub_self]
    exact .zero

end Dest

/-- A local plate satisfying the spatial evolution up to fee p. -/
structure Follows (u m p : ℝ) (z : Pt K) (G S : Family K) : Prop where
  stream : Stream u (-u) S
  price {s} : Price 0 s → ∀ y ∈ disc u z, Price m (S s y)
  zero : ∀ y ∈ disc u z, Price p (S 1 y)
  law {s} : Price 0 s → ∀ y ∈ disc u z,
    Price p (ds S s y - G s (dst (S s) y))

namespace Follows
variable {u m p q : ℝ} {z : Pt K} {G S : Family K} {s : K}
variable (h : Follows u m p z G S)
include h

theorem mono (hp : q ≤ p) : Follows u m q z G S where
  stream := h.stream
  price := h.price
  zero y hy := (h.zero y hy).mono hp
  law hs y hy := (h.law hs y hy).mono hp

/-- If `J` is close to `G`, the plate approximately follows `J` too. -/
theorem other [ArcTheory] {J : Family K}
    (hu : 0 ≤ u) (hm : 2*u < m) (hz : z ∈ band)
    (close : ∀ s, Price 0 s → ∀ y ∈ disc u z, Price p (G s y - J s y)) :
    Follows u m p z J S where
  stream := h.stream
  price := h.price
  zero := h.zero
  law hs y hy :=
    have hol := (h.stream.regular hu le_rfl hs).hol z hz
    (h.law hs y hy).sub_trans (close _ hs _ (dst_stay hol (h.price hs) hm hy))

end Follows

namespace Acoustic
variable {r : Reed i} {m : ℝ} {f : Tune i}
variable [IntegrationTheory] [GenericAPI.BoundTheory] [ArcTheory]
variable {a : Air} {θ : Clock i} {S : Family K} {p u : ℝ} {z : Pt K} {s : K}

/-- Control the primitive-minus-plate error via its derivative. -/
private theorem compare (hf : Acoustic r m f)
    (stream : Stream u (-u) S)
    (hz : z ∈ band) (hs : Price 0 s)
    (at_one : Price p (S 1 z))
    (rate : ∀ t, Price 0 t → Price p (f a θ t z - ds S t z)) :
    Price p (f.primitive a θ s z - S s z) := by
  have ls : LiftsOn (fun t => S t z) {t | Price 0 t} :=
    stream.lifts.comp (LiftsOn.id.pair (.const z)) (fun _ ht => ⟨ht,hz⟩)
  refine price_primitive (f := fun t => f.primitive a θ t z - S t z)
    ((hf.primitive.lifts_time a θ hz).sub ls) ?_ rate ?_ hs
  · intro t ht
    have near : NearZ t {x | Price 0 x} :=
      ⟨0, fun _ hx => by
        simpa only [Set.mem_ofPred_eq, sub_add_cancel] using
          (mem_disc.mp hx).price.add ht⟩
    have hol : HolAt (fun t => S t z) t := by
      refine ⟨u, (stream.hol (t,z) ⟨ht,hz⟩).comp (.pair .id (.const z)) ?_⟩
      rw [disc_prod]
      exact fun _ hv => ⟨hv, mem_disc_self⟩
    exact (hasDifZ_primitive (hf.lifts_time a θ hz) (on_interval ht) near).sub (hol.hasDifZ 1)

  · have hz' : f.primitive a θ 1 z = 0 :=
      integralZ_eq_zero_of_mass_zero (by rw [boxZ_mass_k, sub_self])
        ((hf.lifts_time a θ hz).mono (on_box .one))
    rw [hz']
    exact Price.zero.sub at_one

/-- Claim: an iterate of our grammar-preserving scheme captures
simultaneously all approximate solutions up to a target fee. -/
private def Finds (r : Reed i) (m : ℝ) (f : Tune i) (u p : ℝ) : Prop :=
    ∃ g, Acoustic r m g ∧
      ∀ {a θ S z}, z ∈ band → Follows u m p z (f a θ) S →
      ∀ s, Price 0 s → ∀ y ∈ disc u z, Price p (g a θ s y - S s y)

variable [FilterTheory] [TransferTheory]

private theorem step (hf : Acoustic r m f)
    (hu : r.w ≤ u) (hm : 2*u < m)
    (found : Finds r m f u (p-(m-2*u))) :
    Finds r m f u p := by
  obtain ⟨g, hg, ih⟩ := found
  have d : r.d ≤ u := r.narrow.trans hu
  have w0 : 0 ≤ u := r.pos.le.trans d
  have hg' := hf.dst_comp hg (by linarith only [hu,hm,d])
  refine ⟨_, hg'.primitive, ?_⟩
  intro a θ S z hz hS s hs y hy
  have toBand := disc_subset_band hz w0
  refine hg'.compare hS.stream (toBand hy) hs (hS.zero _ hy) (fun t ht => ?_)
  have fHol := (hf.disc_hol a θ ht hz).mono (disc_anti hu)
  have gHol := (hg.disc_hol a θ ht hz).mono (disc_anti hu)
  have sHol := (hS.stream.regular w0 le_rfl ht).hol z hz
  refine Price.sub_trans ?_ (hS.law ht y hy).sub_symm
  have lower := ih hz (hS.mono (sub_le_self _ (sub_nonneg.mpr hm.le))) t ht
  refine (fHol.price_sub_disc (fun _ hx => hf.paid _ _ ht _ (toBand hx))
    (dst_stay gHol (fun _ hx => hg.paid _ _ ht _ (toBand hx)) hm hy)
    (dst_stay sHol (hS.price ht) hm hy)
    (dst_diff gHol sHol lower hy)).mono ?_
  linarith only

private theorem finds (hf : Acoustic r m f) (hu : r.w ≤ u) (hm : 2*u < m) (p) :
    Finds r m f u p := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((p-m)/(m-2*u))
  replace hn := sub_le_iff_le_add'.mp ((div_lt_iff₀ (by exact sub_pos.mpr hm)).mp hn).le
  induction n generalizing p with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hn
    refine ⟨_, .zero, ?_⟩
    intro _ _ _ _ _ h _ hs _ hy
    exact Price.zero.sub ((h.price hs _ hy).mono hn)
  | succ n ih =>
    refine hf.step hu hm (ih _ ?_)
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hn
    exact sub_le_iff_le_add.mpr hn

/-- The full collection of plate generators inherits grammar
regularity. -/
theorem of_follows (hf : Acoustic r m f)
    (hu : r.w ≤ u) (hm : 2*u < m)
    (S : Tune i)
    (follow : ∀ a θ p z, z ∈ band → Follows u m p z (f a θ) (S a θ)) :
    Acoustic r m S := by
  refine .approx fun p => ?_
  obtain ⟨g, hg, close⟩ := hf.finds hu hm p
  exact ⟨_, hg, fun a θ s hs z hz =>
    close hz (follow _ _ _ _ hz) s hs z mem_disc_self⟩

/-- Comparison with an approximate plate (possibly only known
locally). -/
theorem compare_follows (hf : Acoustic r m f)
    (hu : r.w ≤ u) (hm : 2*u < m)
    (hz : z ∈ band) {T : Family K}
    (hS : Follows u m p z (f a θ) S)
    (hT : Follows u m p z (f a θ) T)
    (hs : Price 0 s) :
    Price p (S s z - T s z) := by
  obtain ⟨g, _, close⟩ := hf.finds hu hm p
  exact (close hz hS s hs z mem_disc_self).sub_symm.sub_trans
    (close hz hT s hs z mem_disc_self)

end Acoustic

/-! ## Masked implicit evaluation

To produce an acoustic generator we evaluate a family on a moving
energy shell. This shell need **not** itself be acoustic. We get grammar
membership only after inserting factors supported on an angular region.
Here is an abstract recipe for the shell substitution; the mask is
already included in the functions.
-/

/-- One argument of frequency-filtered substitution. The `κ` variable
will be a small vertical displacement. -/
structure Recipe (r : Reed i) (u m : ℝ) (F : K → Tune i) : Prop where
  each {κ} : κ ∈ disc u 0 → Acoustic r m (F κ)
  hol (a θ) {s z} : Price 0 s → z ∈ band → Hol (fun κ => F κ a θ s z) (disc u 0)
  lifts : LiftsOn (fun y => (F y.1).play y.2) (disc u 0 ×ˢ scope)

def eval (F : K → Tune i) (f : Tune i) : Tune i :=
  fun a θ s z => F (f a θ s z) a θ s z

namespace Recipe
variable {r : Reed i} {u m v : ℝ} {F : K → Tune i} {f : Tune i}
variable [ArcTheory]

omit [ArcTheory] in
private theorem inside {κ : K} (hv : u < v) (hκ : Price v κ) : κ ∈ disc u 0 := by
  rw [mem_disc, sub_zero]
  exact hκ.high hv

/-- Substitution by an already-regular argument. -/
theorem eval (h : Recipe r u m F) (hv : u < v)
    (hf : Acoustic r v f) : Acoustic r m (eval F f) := by
  have mem a θ {s z} (hs : Price 0 s) (hz : z ∈ band) :=
    inside hv (hf.paid a θ hs _ hz)
  refine ⟨fun a θ _ hs _ hz => (h.each (mem a θ hs hz)).paid a θ hs _ hz,
    ?_, ?_, ?_⟩
  · exact h.lifts.comp (hf.lifts.pair .id) (fun _ hy => ⟨mem _ _ hy.1 hy.2,hy⟩)
  · intro s p hs hp
    have b : r.echo.Bend m u (fun _ => 0) (fun y κ => F κ y.1 y.2.1 s (y.2.2,p)) := by
      refine ⟨fun _ => h.hol _ _ hs hp,
        fun _ _ hκ => (h.each hκ).paid _ _ hs _ hp,
        v, fun κ hκ => ?_⟩
      simpa only [zero_add] using (h.each (inside hv hκ)).echo hs hp
    have e := (b.add (hf.echo hs hp) hv (fun _ => hf.paid _ _ hs _ hp)).in_
    simpa only [zero_add, Ark.eval] using e
  · intro a θ x s p hs hp
    have j : Hol (fun z => F z.1 a θ s (x,z.2)) (disc u 0 ×ˢ disc r.d p) :=
      hol_prod (fun _ hκ => (h.each hκ).hol _ _ _ hs hp)
        (fun q hq => h.hol (z := (x,q)) a θ hs (Acoustic.exact_momentum hp hq))
    exact j.comp ((hf.hol a θ x hs hp).pair .id)
      (fun q hq => ⟨mem (z := (x,q)) a θ hs (Acoustic.exact_momentum hp hq),hq⟩)

end Recipe

/-- Approximate-identity residual `H` and output `F`, with actual
argument `f` (no assumed regularity). In the good region, `H(f)=0`
and `H` is close enough to the identity to improve Picard precision;
outside we only know `F` vanishes. -/
structure Key (r : Reed i) (u v m : ℝ) (good : Set (Lot i))
    (H F : K → Tune i) (f : Tune i) : Prop where
  tiny : u < v
  bound (y) : y ∈ scope → Price v (f.play y)
  Hreg : Recipe r u u H
  Freg : Recipe r u m F
  near (y) : y ∈ scope → Price v ((H 0).play y)
  solves (y) : y ∈ scope → y ∈ good → (H (f.play y)).play y = 0
  gain (y) : y ∈ scope → y ∈ good → ∀ κ ∈ disc u 0, Price v (κ - (H κ).play y)
  dark (y) : y ∈ scope → y ∉ good → ∀ κ ∈ disc u 0, (F κ).play y = 0

namespace Key
variable [ArcTheory]
variable {r : Reed i} {u v m : ℝ} {good : Set (Lot i)}
  {H F : K → Tune i} {f : Tune i}
variable (h : Key r u v m good H F f)
include h

private theorem small {y} (hy : y ∈ scope) {κ} (hk : Price v κ) :
    Price v ((H κ).play y) := by
  have hol : Hol (fun z => (H z).play y) (disc u 0) :=
    h.Hreg.hol _ _ hy.1 hy.2
  have diff := hol.price_sub_disc
    (fun _ hz => (h.Hreg.each hz).paid _ _ hy.1 _ hy.2)
    (Recipe.inside h.tiny hk) mem_disc_self (hk.sub .zero)
  rw [add_sub_cancel_left] at diff
  simpa only [sub_add_cancel] using diff.add (h.near y hy)

private theorem find (n : ℕ) :
    ∃ g, Acoustic r v g ∧
      ∀ y ∈ scope, y ∈ good → Price (v+n*(v-u)) (g.play y - f.play y) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine ⟨_, .zero, fun y hy _ => Price.zero.sub (h.bound y hy)⟩
  | succ n ih =>
    obtain ⟨g, hg, c⟩ := ih
    have d := h.Hreg.eval h.tiny hg
    have d' : Acoustic r v (eval H g) := by
      refine ⟨?_, d.lifts, d.echo, d.hol⟩
      exact fun a θ s hs z hz => h.small (y := (a,θ,s,z)) ⟨hs,hz⟩ (hg.paid a θ hs z hz)

    refine ⟨_, hg.sub d', fun y hy ok => ?_⟩
    have hol : Hol (fun z => (H z).play y) (disc u 0) :=
      h.Hreg.hol _ _ hy.1 hy.2
    have e : Price v (g.play y) := hg.paid _ _ hy.1 _ hy.2
    have diff := (Hol.id.sub hol).price_sub_disc (h.gain y hy ok)
      (Recipe.inside h.tiny e) (Recipe.inside h.tiny (h.bound _ hy))
      (c y hy ok)
    rw [h.solves y hy ok, sub_zero] at diff
    refine diff.mono ?_
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith only

/-- Acoustic regularity after substitution of the actual argument. -/
theorem acoustic : Acoustic r m (eval F f) := by
  refine .approx fun p => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((p-m)/(v-u))
  replace hn := (div_lt_iff₀ (sub_pos.mpr h.tiny)).mp hn
  obtain ⟨g, hg, c⟩ := h.find n
  refine ⟨_, h.Freg.eval h.tiny hg, fun a θ s hs z hz => ?_⟩
  let y : Lot i := (a,θ,s,z)
  have hy : y ∈ scope := ⟨hs,hz⟩
  change Price p ((F (g.play y)).play y - (F (f.play y)).play y)
  have e : Price v (g.play y) := hg.paid _ _ hy.1 _ hy.2
  have gm := Recipe.inside h.tiny e
  have fm := Recipe.inside h.tiny (h.bound _ hy)

  by_cases ok : y ∈ good
  · have hol : Hol (fun t => (F t).play y) (disc u 0) :=
      h.Freg.hol _ _ hy.1 hy.2
    refine (hol.price_sub_disc
      (fun _ ht => (h.Freg.each ht).paid _ _ hy.1 _ hy.2)
      gm fm (c y hy ok)).mono ?_
    linarith only [hn, h.tiny]
  · rw [h.dark y hy ok _ gm, h.dark y hy ok _ fm, sub_self]
    exact .zero

end Key

/-! ## Recommended invocation on the carry -/

/-- Plate action from the generator `f`, starting from zero at `s = 1`. -/
def Tune.action (f : Tune i) : Tune i :=
  fun a θ s => (carry 0 (f a θ) 1 s).S

omit [Finite i] in
theorem Tune.action_zero (f : Tune i) (a θ s) (z : Pt K) (hz : z.2 = 0) :
    f.action a θ s z = 0 := by
  have h : len z = 0 := by simp [len,hz]
  simp only [Tune.action, carry, Carry.padded_eq, h, zero_mul]

/-- Conditions on the generator. We will work with its full-stream price
`v` as well as a lower price `m`, later set to fit comparison to the
outer carry. -/
structure Process (r : Reed i) (u m v : ℝ) (f : Tune i) : Prop where
  narrow : r.w ≤ u
  small : 100*u ≤ v
  paid : m ≤ v - 10*u
  high : 2*u < m
  stream : ∀ a θ, Stream u v (f a θ)
  acoustic : Acoustic r m f

namespace Process
variable {r : Reed i} {u m v : ℝ} {f : Tune i}
variable (h : Process r u m v f)
include h

theorem pos : 0 < u := r.pos.trans_le (r.narrow.trans h.narrow)

variable [CarryTheory] [Plate.Theory]

theorem carried (a θ) : Carried u v 0 (f a θ) 1 :=
  Plate.carried h.pos h.small (.zero h.pos.le) (h.stream a θ) .one

theorem cycles {a θ a' θ' t b}
    (eqn : ∀ s, Price 0 s → Like t b (f a θ s) (f a' θ' s)) :
    Like t b (f.action a θ 0) (f.action a' θ' 0) :=
  carry_equiv h.pos h.small .one .zero (.zero h.pos.le) (.zero h.pos.le)
    (h.stream a θ) (h.stream a' θ') (fun _ _ => rfl) eqn

theorem regular (a θ) : Regular u (f.action a θ 0) :=
  (h.carried a θ).stream.regular h.pos.le le_rfl .zero

theorem follows (a θ p z) (hz : z ∈ band) :
    Follows u m p z (f a θ) (f.action a θ) := by
  have c := h.carried a θ
  have inc := disc_subset_band hz h.pos.le
  refine ⟨c.stream, ?_, ?_, ?_⟩
  · intro s hs y hy
    have d := c.change_S hs y (inc hy)
    change Price _ (f.action a θ s y - 0) at d
    rw [sub_zero] at d
    exact d.mono h.paid
  · intro y hy
    have e : f.action a θ 1 y = 0 := c.initial (band_subset_slit (inc hy))
    rw [e]
    exact .zero
  · intro s hs y hy
    have e : ds (f.action a θ) s y = f a θ s (dst (f.action a θ s) y) :=
      c.ode hs (band_subset_slit (inc hy))
    rw [e, sub_self]
    exact .zero

variable [ArcTheory] [FilterTheory] [TransferTheory]
  [IntegrationTheory] [GenericAPI.BoundTheory]

theorem action : Acoustic r m f.action :=
  h.acoustic.of_follows h.narrow h.high _ h.follows

theorem close {a θ z p} {G S : Family K}
    (hz : z ∈ band)
    (hS : Follows u m p z G S)
    (hG : ∀ s, Price 0 s → ∀ y ∈ disc u z, Price p (G s y - f a θ s y)) :
    Price p (f.action a θ 0 z - S 0 z) :=
  h.acoustic.compare_follows h.narrow h.high hz (h.follows _ _ _ _ hz)
    (hS.other h.pos.le h.high hz hG) .zero

end Process

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark
