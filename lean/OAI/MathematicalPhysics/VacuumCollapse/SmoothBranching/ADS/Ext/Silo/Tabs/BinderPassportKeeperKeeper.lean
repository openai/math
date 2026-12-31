module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs.BinderPassportKeeperMeasure

/-!
# Geometry probe criterion: from tests to coefficients

Continuation of `Measure`.

* Probe scale algebra; relative frame argument.
* Organizing tests/stocks/trails. Passage between chart and spacetime,
  and the palette criterion.
* Geometry factors for a wing.
* Solo and pair criteria. Provider of `Tabs.Theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs

set_option autoImplicit false

@[expose] public section

noncomputable section

/-!
# Scalar probe algebra

This section gives the elementary calculus on a legal probe scale. It
includes a relative-price matrix lemma for the screen geometry. No
hypothesis that any of these scales comes from an arc.
-/

section
open scoped RealArith
open ZoomCalc DSL Stave

variable [Zoom]

/-! ## Scalar little variation -/

namespace Scale
variable {s : Scale}

variable {p q : ℝ} {f g : s.I → K}

lemma Little.mono (h : s.Little p f) (e : q ≤ p) : s.Little q f :=
  ⟨fun i hi => (h.1 i hi).mono e, fun B hB =>
    let ⟨_, l, k⟩ := h.2 B hB
    ⟨_, e.trans_lt l, k⟩⟩

lemma Little.congr (h : s.Little p f) (hs : s.o ∈ s.dom) (e : Set.EqOn f g s.dom) :
    s.Little p g := by
  refine ⟨fun i hi => ?_, fun B hB => ?_⟩
  · rw [← e hi, ← e hs]
    exact h.1 _ hi
  · obtain ⟨_, l, k⟩ := h.2 B hB
    refine ⟨_, l, fun i hi => ?_⟩
    rw [← e hi.2, ← e hs]
    exact k i hi

lemma Little.const (x : K) : s.Little p (fun _ => x) := by
  refine ⟨fun i hi => ?_, fun B hB => ⟨p + 1, by rarith, fun i hi => ?_⟩⟩ <;> simp

lemma Little.neg (h : s.Little p f) : s.Little p (fun i => -f i) := by
  simpa only [Little, ← neg_sub', high_neg_iff, price_neg_iff]

lemma Little.add (h : s.Little p f) (k : s.Little p g) : s.Little p (fun i => f i + g i) := by
  refine ⟨fun i hi => ?_, fun B hB => ?_⟩
  · rw [add_sub_add_comm]
    exact (h.1 _ hi).add (k.1 _ hi)
  · obtain ⟨_, l, u⟩ := h.2 B hB
    obtain ⟨_, m, v⟩ := k.2 B hB
    refine ⟨_, lt_min l m, fun i hi => ?_⟩
    rw [add_sub_add_comm]
    exact ((u i hi).mono (min_le_left ..)).add ((v i hi).mono (min_le_right ..))

lemma Little.cmul (h : s.Little p f) {c} (hc : Price q c) :
    s.Little (q + p) (fun i => c * f i) := by
  refine ⟨fun i hi => ?_, fun B hB => ?_⟩
  · rw [← mul_sub]
    exact hc.mul_high (h.1 _ hi)
  · obtain ⟨w, l, u⟩ := h.2 B hB
    refine ⟨q + w, by rarith [l], fun i hi => ?_⟩
    rw [← mul_sub]
    exact hc.mul (u i hi)

lemma Little.post [ArcTheory] (h : s.Little p f) {G : K → K} (b : Keeper.Bank p q (f s.o) G) :
    s.Little q (fun i => G (f i)) :=
  ⟨fun i hi => b.hol.mapsTo_disc b.price (h.1 i hi),
    fun B hB =>
      let ⟨w, l, u⟩ := h.2 B hB
      ⟨q + w - p, by rarith [l], fun i hi => b.price_sub (u i hi) l⟩⟩

lemma Little.entry {m n : Type} {F : s.I → Matrix m n K}
    (h : s.Little p F) (j k) : s.Little p (fun i => F i j k) :=
  ⟨fun i hi => let ⟨_, l, u⟩ := h.1 i hi; ⟨_, l, u.entry j k⟩, fun B hB =>
    let ⟨_, l, u⟩ := h.2 B hB
    ⟨_, l, fun i hi => (u i hi).entry j k⟩⟩

/-- Price and higher variation. -/
structure Weight (s : Scale) (p : ℝ) (f : s.I → K) : Prop where
  price : Price p (f s.o)
  little : s.Little p f

namespace Weight

lemma atIndex (h : s.Weight p f) {i} (hi : i ∈ s.dom) : Price p (f i) := by
  simpa only [sub_add_cancel] using (h.little.1 i hi).price.add h.price

lemma const {c : K} (hc : Price p c) : s.Weight p (fun _ => c) := ⟨hc, .const c⟩

lemma mono (h : s.Weight p f) (e : q ≤ p) : s.Weight q f :=
  ⟨h.price.mono e, h.little.mono e⟩

lemma add (h : s.Weight p f) (k : s.Weight p g) : s.Weight p (fun i => f i + g i) :=
  ⟨h.price.add k.price, h.little.add k.little⟩

lemma sub (h : s.Weight p f) (k : s.Weight p g) : s.Weight p (fun i => f i - g i) :=
  ⟨h.price.sub k.price, by simpa only [sub_eq_add_neg] using h.little.add k.little.neg⟩

lemma mul (h : s.Weight p f) (k : s.Weight q g) : s.Weight (p + q) (fun i => f i * g i) := by
  refine ⟨h.price.mul k.price, fun i hi => ?_, fun B hB => ?_⟩
  · apply High.sub_trans (b := f i * g s.o)
    · rw [← mul_sub]
      exact (h.atIndex hi).mul_high (k.little.1 i hi)
    · rw [← sub_mul]
      exact (h.little.1 i hi).mul_price k.price
  · obtain ⟨w, l, u⟩ := h.little.2 B hB
    obtain ⟨r, m, v⟩ := k.little.2 B hB
    refine ⟨min (p + r) (w + q), lt_min (by rarith [m]) (by rarith [l]), fun i hi => ?_⟩
    apply Price.sub_trans (b := f i * g s.o)
    · rw [← mul_sub]
      exact ((h.atIndex hi.2).mul (v i hi)).mono (min_le_left ..)
    · rw [← sub_mul]
      exact ((u i hi).mul k.price).mono (min_le_right ..)

end Weight

lemma Firm.congr (h : s.Firm q f) (hs : s.o ∈ s.dom) (e : Set.EqOn f g s.dom) :
    s.Firm q g :=
  let ⟨p, c, u⟩ := h
  ⟨p, e hs ▸ c, u.congr hs e⟩

lemma firm_zero : s.Firm 0 f ↔ ∃ p, ExactPrice p (f s.o) ∧ s.Little p f := by
  simp only [Firm, add_zero]

lemma Firm.neg (h : s.Firm q f) : s.Firm q (fun i => -f i) :=
  let ⟨p, c, u⟩ := h
  ⟨p, c.neg, u.neg⟩

/-! ## Inverses, roots, phases -/

namespace Legal
variable (h : s.Legal)

include h

lemma postK (hf : s.Quiet p f) {G : K → K} (hg : Hol G (disc p (f s.o))) : s.ok (fun i => G (f i)) := by
  simpa only [KC.ofK_re] using (h.post (u := fun t => G t) (fun _ a m => (hg a m).ofK) hf).1

lemma phase [ElemTheory] (hf : s.Quiet p f) {c : K} (hc : Price (-p) c) :
    s.blue (fun i => KC.phase (c * f i)) :=
  h.post (hol_phase _) ⟨h.mul (h.const _) hf.1, (hf.2.cmul hc).mono (by rarith)⟩

variable [ArcTheory]

lemma clear_inv (hf : Clear s 0 f) : Clear s 0 (fun i => (f i)⁻¹) := by
  obtain ⟨r, c, u⟩ := firm_zero.mp hf.2
  have b : Keeper.Bank r (-r) (f s.o) (fun t => t⁻¹) :=
    ⟨Hol.id.inv (fun _ d => Keeper.at_price c (mem_disc.mp d)),
      fun _ d => (Keeper.at_price c (mem_disc.mp d)).inv.price⟩
  exact ⟨h.postK ⟨hf.1, u⟩ b.hol, firm_zero.mpr ⟨_, c.inv, u.post b⟩⟩

lemma clear_sqrt [ElemTheory] (hf : Clear s 0 f) (pos : 0 ≤ f s.o) :
    Clear s 0 (fun i => (f i).sqrt) := by
  obtain ⟨r, c, u⟩ := firm_zero.mp hf.2
  have b : Keeper.Bank r (r / 2) (f s.o) K.sqrt :=
    ⟨hol_sqrt c.low, fun _ d => (Keeper.at_price c (mem_disc.mp d)).price.sqrt⟩
  exact ⟨h.postK ⟨hf.1, u⟩ b.hol, firm_zero.mpr ⟨_, c.sqrt pos, u.post b⟩⟩

end Legal

/-! ## Markers -/

lemma Gate.bright (gate : s.Gate f) (hs : s.o ∈ s.dom) {i} (hi : i ∈ s.dom) :
    Bright (f s.o) ↔ Bright (f i) := by
  rcases gate with dark | quiet
  · exact iff_of_false (dark _ hs) (dark _ hi)
  · exact Keeper.glow_iff (quiet.2.1 i hi)

namespace Legal
variable (h : s.Legal)

include h

lemma blue_const (c) : s.blue (fun _ => c) := ⟨h.const _, h.const _⟩

lemma blue_congr {f g} (hf : s.blue f) (e : Set.EqOn f g s.dom) : s.blue g :=
  ⟨h.congr hf.1 (fun _ hi => congrArg KC.re (e hi)), h.congr hf.2 (fun _ hi => congrArg KC.im (e hi))⟩

lemma blue_zero {f} (e : ∀ i ∈ s.dom, f i = 0) : s.blue f :=
  h.blue_congr (h.blue_const _) (fun _ hi => (e _ hi).symm)

variable [ChartTheory]

lemma flare_blue (gate : s.Gate f) (n) : s.blue (fun i => flare n (f i)) := by
  rcases gate with dark | quiet
  · exact h.blue_zero (fun i hi => by_contra fun ne => dark i hi (visible_iff.mp ⟨n, ne⟩))
  · exact h.post ((flare_uniform n).hol _) quiet

lemma flare_mul (gate : s.Gate f) {G} (hf : Bright (f s.o) → s.blue G) (n) :
    s.blue (fun i => flare n (f i) * G i) := by
  by_cases bright : Bright (f s.o)
  · exact h.mul_blue (h.flare_blue gate n) (hf bright)
  · refine h.blue_zero (fun i hi => ?_)
    exact mul_eq_zero_of_left (by_contra fun ne =>
      bright ((gate.bright h.root hi).mpr (visible_iff.mp ⟨n, ne⟩))) _

end Legal

/-- Scale-localized speed probes. Divide by a constant to test
any smaller speed range; away from that range the test vanishes. -/
lemma Legal.mask (h : s.Legal) (hf : Clear s q f) (hq : 0 ≤ q)
    {χ : K → KC} (hx : UniformZ q χ) (off : ∀ x, 2 < |x| → χ x = 0) (d : K) :
    s.blue (fun i => χ (f i / d)) := by
  by_cases d0 : d = 0
  · simp only [d0, div_zero]; exact h.blue_const _
  obtain ⟨r, c⟩ := exists_exact (inv_ne_zero d0)
  obtain ⟨p, g, u⟩ := hf.2
  simp only [div_eq_inv_mul]
  by_cases pos : 0 ≤ r + p
  · exact h.post (hx.hol _) ⟨h.mul (h.const _) hf.1, (u.cmul c.price).mono (by rarith [pos])⟩
  · refine h.blue_zero (fun i hi => off _ ?_)
    have exact_i := c.mul (Keeper.at_price g ((u.1 i hi).mono (by rarith [hq])))
    simpa using ((Price.ofNat 2).high (not_le.mp pos)).abs_lt exact_i.low

end Scale

namespace Keeper
open Wing

/-! ## The relative frame and screen divisors -/

variable {s : Scale} {P : s.I → M2}

/-- Relative control of a polarization frame. -/
structure Pivot (s : Scale) (P : s.I → M2) : Prop where
  unit : IsUnit (P s.o).det
  relative : s.Little 0 (fun i => (P s.o)⁻¹ * P i)

namespace Pivot
variable (h : Pivot s P)

include h

lemma entry (j k) : s.Weight 0 (fun i => ((P s.o)⁻¹ * P i) j k) where
  price := by
    rw [Matrix.nonsing_inv_mul _ h.unit, Matrix.one_apply]
    split
    · exact .one
    exact .zero
  little := h.relative.entry j k

/-- Gram determinant varies little relative to its center. -/
lemma determinant : s.Firm 0 (fun i => (P i * (P i).transpose).det) := by
  let R i := (P s.o)⁻¹ * P i
  have rdet : s.Weight 0 (fun i => (R i).det) := by
    simp only [Matrix.det_fin_two]
    exact (((h.entry 0 0).mul (h.entry 1 1)).sub ((h.entry 0 1).mul (h.entry 1 0))).mono (by rarith)
  obtain ⟨p, c⟩ := exists_exact h.unit.ne_zero
  have deq i : (P i).det = (P s.o).det * (R i).det := by
    rw [← Matrix.det_mul]
    exact congrArg Matrix.det (Matrix.mul_nonsing_inv_cancel_left _ _ h.unit).symm
  have w : s.Weight p (fun i => (P i).det) := by
    rw [show (fun i => (P i).det) = _ from funext deq]
    exact ((Scale.Weight.const c.price).mul rdet).mono (by rarith)
  simp only [Matrix.det_mul, Matrix.det_transpose]
  exact Scale.firm_zero.mpr ⟨_, c.mul c, (w.mul w).little⟩

/-- Fixed covector screen quadrance, however tiny at center. -/
lemma quadratic (t : Fin 2 → K)
    (ne : dotProduct t ((P s.o * (P s.o).transpose).mulVec t) ≠ 0) :
    s.Firm 0 (fun i => dotProduct t ((P i * (P i).transpose).mulVec t)) := by
  let y i := (P i).transpose.mulVec t
  have eq i : dotProduct t ((P i * (P i).transpose).mulVec t) = ∑ j, y i j * y i j := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rfl
  simp only [eq] at ne ⊢
  obtain ⟨p, c⟩ := exists_exact ne
  have cheap j : Price (p / 2) (y s.o j) := by
    by_cases e : y s.o j = 0
    · rw [e]; exact .zero
    obtain ⟨q, d⟩ := exists_exact e
    have a := c.price.of_le (mul_self_nonneg (y s.o j))
      (Finset.single_le_sum (f := fun k => y s.o k * y s.o k) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ j))
    exact d.price.mono (by rarith [a.le (d.mul d).low])
  have w j : s.Weight (p / 2) (fun i => y i j) := by
    let R i := (P s.o)⁻¹ * P i
    have a i : y i j = ∑ k, R i k j * y s.o k := by
      change y i j = (R i).transpose.mulVec ((P s.o).transpose.mulVec t) j
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        show P s.o * R i = P i from Matrix.mul_nonsing_inv_cancel_left _ _ h.unit]
    rw [show (fun i => y i j) = _ from funext a]
    simp only [Fin.sum_univ_two]
    exact (((h.entry 0 j).mul (.const (cheap 0))).add
      ((h.entry 1 j).mul (.const (cheap 1)))).mono (by rarith)
  refine Scale.firm_zero.mpr ⟨p, c, ?_⟩
  simp only [Fin.sum_univ_two]
  exact (((w 0).mul (w 0)).add ((w 1).mul (w 1))).little.mono (by rarith)

end Pivot

/-! ## Organizing families of coefficients

We need properties of many derived fields: liftability on a patch of
interest, agreement at deck duplicates therein, and regularity on
every trail of interest in the patch. These fit together well and we
collect operation lemmas on this common bundle.
-/

structure Surface (X : Type) where
  patch : Set X
  deck : X → X → Prop
  extra : (s : Scale) → (s.I → X) → Prop

variable {X R : Type}

structure Trail (D : Surface X) (s : Scale) (x : s.I → X) : Prop where
  legal : s.Legal
  mem : ∀ i ∈ s.dom, x i ∈ D.patch
  extra : D.extra s x

variable [Reps X R]

structure Keeps (D : Surface X) (f : X → K) : Prop where
  lift : LiftsOn f D.patch
  eq : {x y : X} → x ∈ D.patch → y ∈ D.patch → D.deck x y → f x = f y
  ok : {s : Scale} → {x : s.I → X} → Trail D s x → s.ok (fun i => f (x i))

structure Seal (D : Surface X) (f : X → KC) : Prop where
  lift : LiftsOn f D.patch
  eq : {x y : X} → x ∈ D.patch → y ∈ D.patch → D.deck x y → f x = f y
  ok : {s : Scale} → {x : s.I → X} → Trail D s x → s.blue (fun i => f (x i))

structure Stable (D : Surface X) (f : X → K) : Prop extends Keeps D f where
  ne : {x : X} → x ∈ D.patch → f x ≠ 0
  firm : {s : Scale} → {x : s.I → X} → Trail D s x → s.Firm 0 (fun i => f (x i))

variable {D : Surface X} {f g : X → K}

namespace Keeps

lemma const (c) : Keeps D (fun _ => c) :=
  ⟨.const _, fun _ _ _ => rfl, fun t => t.legal.const _⟩

lemma congr (h : Keeps D f) (e : Set.EqOn f g D.patch) : Keeps D g where
  lift := h.lift.congr e
  eq B C d := (e B).symm.trans ((h.eq B C d).trans (e C))
  ok t := t.legal.congr (h.ok t) (fun _ hi => e (t.mem _ hi))

lemma add (h : Keeps D f) (k : Keeps D g) : Keeps D (fun x => f x + g x) :=
  ⟨h.lift.add k.lift, fun B C d => by rw [h.eq B C d, k.eq B C d], fun t => t.legal.add (h.ok t) (k.ok t)⟩

lemma neg (h : Keeps D f) : Keeps D (fun x => -f x) :=
  ⟨h.lift.neg, fun B C d => by rw [h.eq B C d], fun t => t.legal.neg (h.ok t)⟩

lemma mul (h : Keeps D f) (k : Keeps D g) : Keeps D (fun x => f x * g x) :=
  ⟨h.lift.mul k.lift, fun B C d => by rw [h.eq B C d, k.eq B C d], fun t => t.legal.mul (h.ok t) (k.ok t)⟩

lemma sum {ι : Type} {u : Finset ι} {F : X → ι → K} (h : ∀ i, Keeps D (fun x => F x i)) :
    Keeps D (fun x => ∑ i ∈ u, F x i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert _ _ hi ih => simp only [Finset.sum_insert hi]; exact (h _).add ih

lemma prod {ι : Type} {u : Finset ι} {F : X → ι → K} (h : ∀ i, Keeps D (fun x => F x i)) :
    Keeps D (fun x => ∏ i ∈ u, F x i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert _ _ hi ih => simp only [Finset.prod_insert hi]; exact (h _).mul ih

lemma blue (h : Keeps D f) : Seal D (fun x => f x) :=
  ⟨h.lift.ofK, fun B C d => by rw [h.eq B C d], fun t => t.legal.blueK (h.ok t)⟩

lemma phase [ElemTheory] (h : Keeps D f) {p : ℝ}
    (quiet : ∀ {s x}, Trail D s x → s.Quiet p (fun i => f (x i)))
    {c} (hc : Price (-p) c) :
    Seal D (fun x => KC.phase (c * f x)) where
  lift := ((LiftsOn.const c).mul h.lift).phase
  eq B C d := by rw [h.eq B C d]
  ok t := t.legal.phase (quiet t) hc

end Keeps

namespace Stable

lemma congr (h : Stable D f) (e : Set.EqOn f g D.patch) : Stable D g where
  toKeeps := h.toKeeps.congr e
  ne B := e B ▸ h.ne B
  firm t := (h.firm t).congr t.legal.root (fun _ hi => e (t.mem _ hi))

lemma neg (h : Stable D f) : Stable D (fun x => -f x) :=
  ⟨h.toKeeps.neg, fun B => neg_ne_zero.mpr (h.ne B), fun t => (h.firm t).neg⟩

lemma clear (h : Stable D f) {s x} (t : Trail D s x) : Clear s 0 (fun i => f (x i)) :=
  ⟨h.ok t, h.firm t⟩

lemma inv [ArcTheory] (h : Stable D f) : Stable D (fun x => (f x)⁻¹) where
  lift := h.lift.inv (fun _ => h.ne)
  eq B C d := by rw [h.eq B C d]
  ok t := (t.legal.clear_inv (h.clear t)).1
  firm t := (t.legal.clear_inv (h.clear t)).2
  ne B := inv_ne_zero (h.ne B)

lemma sqrt [ArcTheory] [ElemTheory] (h : Stable D f) (pos : ∀ x ∈ D.patch, 0 < f x) :
    Stable D (fun x => (f x).sqrt) where
  lift := h.lift.sqrt
  eq B C d := by rw [h.eq B C d]
  ok t := (t.legal.clear_sqrt (h.clear t) (pos _ (t.mem _ t.legal.root)).le).1
  firm t := (t.legal.clear_sqrt (h.clear t) (pos _ (t.mem _ t.legal.root)).le).2
  ne B := (K.sqrt_pos.mpr (pos _ B)).ne'

end Stable

variable {n : Type}

def Table (D : Surface X) (F : X → Matrix n n K) := ∀ i j, Keeps D (fun x => F x i j)

namespace Table
variable {F G : X → Matrix n n K}

lemma transpose (h : Table D F) : Table D (fun x => (F x).transpose) := fun i j => h j i

lemma congr (h : Table D F) (e : Set.EqOn F G D.patch) : Table D G :=
  fun i j => (h i j).congr (fun _ hx => by dsimp only; rw [e hx])

variable [Fintype n]

lemma mul (h : Table D F) (k : Table D G) : Table D (fun x => F x * G x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Keeps.sum (fun l => (h i l).mul (k l j))

variable [DecidableEq n]

lemma det (h : Table D F) : Keeps D (fun x => (F x).det) := by
  simp only [Matrix.det_apply']
  exact Keeps.sum (fun _ => Keeps.mul (.const _) (Keeps.prod (fun _ => h _ _)))

lemma adjugate (h : Table D F) : Table D (fun x => (F x).adjugate) := by
  intro i j
  simp only [Matrix.adjugate_apply]
  apply det
  intro k l
  by_cases e : k = j
  · subst k; simpa using Keeps.const ((Pi.single i 1 : n → K) l)
  · simpa [e] using h k l

lemma inv [ArcTheory] (h : Table D F) (d : Stable D (fun x => (F x).det)) :
    Table D (fun x => (F x)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact d.inv.toKeeps.mul (h.adjugate i j)

end Table

end Keeper

end

/-!
# Passing from tests on the chart to weather coefficients

Over a probe centered at bright pad it suffices to supply one good
trail through the chart; fields passing on such trails (with
liftability and deck requirements) are admitted at every marker
level. The proof pushes by the branches at a slightly higher marker
level. We use this to install the palette.
-/

section
open ZoomCalc DSL Stave

namespace Keeper
open Wing
variable [Zoom]
variable {ρ : Type}
local notation "V" => (ρ → K)

section
variable [ChartTheory]

lemma lit_of_flare {n x} (h : flare n x ≠ 0) : Bright x := visible_iff.mp ⟨n, h⟩

lemma bigger {n x} (h : flare n x ≠ 0) : flare (n + 1) x = 1 := flare_one (flare_nonzero h).le

lemma lift_flare {X R : Type} [Reps X R] {p : X → K} {F : X → KC} (hp : Lifts p)
    (hf : LiftsOn F {x | Bright (p x)}) (n) :
    Lifts (fun x => flare n (p x) * F x) := by
  have li m := hp.post (flare_uniform m).lifts
  refine LiftsOn.glue₂ (.ne (li (n + 1)) (.const 0)) (.ne (li (n + 1)) (.const 1)) ?_ ?_ ?_
  · exact fun x _ => (show flare (n + 1) (p x) ≠ 0 ∨ _ from
      (em (flare (n + 1) (p x) = 0)).elim (fun h => .inr (h.trans_ne zero_ne_one)) .inl)
  · exact ((li n).mono (Set.subset_univ _)).mul (hf.mono (fun _ h => lit_of_flare h.2))
  · refine (LiftsOn.const 0).congr fun x h => ?_
    exact (mul_eq_zero_of_left (by_contra fun ne => h.2 (bigger ne)) _).symm

end

abbrev Plot (ρ : Type) := (ρ → K) × Coord K

abbrev Extra (ρ : Type) := (s : Scale) → (s.I → Plot ρ) → Prop

inductive Duplicate (c : V → Chart K) : Plot ρ → Plot ρ → Prop
  | mk {v a b} (h : (c v).Same a b) : Duplicate c (v, a) (v, b)

abbrev page (c : V → Chart K) (e : Extra ρ) : Surface (Plot ρ) where
  patch := {z | Bright ((c z.1).light z.2)}
  deck := Duplicate c
  extra := e

/-- Coverage by at least one good trail over each bright-centered
probe, together with ordinary chart quality facts. -/
structure Port (P : Weather ρ) (c : V → Chart K) (e : Extra ρ) : Prop where
  valid : Weather.Valid P
  qual : ∃ b, Chart.Quality b b c
  pad : ∀ a ∈ P, a.scale.Gate (fun i => (c (a.visit i).1).pad (a.visit i).2)
  cover : ∀ a ∈ P, Bright ((c (a.visit a.scale.o).1).pad (a.visit a.scale.o).2) →
    ∃ y, Tabs.Lit a.scale (fun i => (a.visit i).2) (fun i => c (a.visit i).1) y ∧
      e a.scale (fun i => ((a.visit i).1, y i))

abbrev Printed (P : Weather ρ) (c : V → Chart K) :=
  Chart.Admits (fun _ : Unit => c) (Air P)

namespace Port
variable [ChartTheory] {P : Weather ρ} {c : (ρ → K) → Chart K} {e : Extra ρ} {F : Plot ρ → KC}

abbrev masked (c : V → Chart K) (F : Plot ρ → KC) (n : ℕ) (z : Plot ρ) : KC :=
  flare n ((c z.1).light z.2) * F z

abbrev printAt (c : V → Chart K) (F : Plot ρ → KC) (n : ℕ) : State ρ → KC :=
  Chart.descend c n (masked c F (n + 1))

variable (h : Port P c e)

include h

lemma printed_value (k : Seal (page c e) F) (n) {v a x}
    (lit : Bright ((c v).light a)) (pos : (c v).pos a = x) :
    printAt c F n (v, x) = flare n ((c v).pad x) * F (v, a) := by
  obtain ⟨_, q⟩ := h.qual
  have g := q.legal v
  have pad : Bright ((c v).pad x) := by rw [← pos, g.pad_at (positive lit)]; exact lit
  dsimp only [printAt, Chart.descend, Chart.push]
  by_cases zero : flare n ((c v).pad x) = 0
  · rw [zero, zero_mul, zero_mul]
  congr 1
  calc
    _ = ∑ j, ((c v).share j x : KC) * F (v, a) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases (g.share j x).1.eq_or_lt with hj | hj
      · rw [← hj, KC.ofK_zero, zero_mul, zero_mul]
      · have eq := g.light_back (positive pad) hj
        have l : Bright ((c v).light ((c v).back j x)) := eq.symm ▸ pad
        have deck : Duplicate c (v, (c v).back j x) (v, a) :=
          .mk ⟨positive l, positive lit, (g.pos_back (positive pad) hj).trans pos.symm⟩
        dsimp only [masked]
        rw [eq, bigger zero, one_mul, k.eq l lit deck]
    _ = F (v, a) := by
      rw [← Finset.sum_mul, ← KC.ofK_sum, g.sum_share (positive pad), KC.ofK_one, one_mul]

lemma printLift (k : Seal (page c e) F) (n) : Lifts (printAt c F n) := by
  obtain ⟨_, q⟩ := h.qual
  have lift : Lifts (masked c F (n + 1)) := lift_flare q.light.lifts k.lift _
  have branch (j) := (q.share j).lifts.ofK.mul ((LiftsOn.id.fst.pair (q.back j).lifts).post lift)
  unfold printAt Chart.descend Chart.push
  exact (q.pad.lifts.post (flare_uniform n).lifts).mul (.sum (fun j _ => branch j))

lemma printCue (k : Seal (page c e) F) (n) : Cue P (printAt c F n) where
  lifts := h.printLift k n
  passes a ha := by
    have law := h.valid a ha
    have gate := h.pad a ha
    by_cases br : Bright ((c (a.visit a.scale.o).1).pad (a.visit a.scale.o).2)
    · obtain ⟨y, lit, extra⟩ := h.cover a ha br
      have t : Trail (page c e) a.scale (fun i => ((a.visit i).1, y i)) :=
        ⟨law, fun i hi => (lit i hi).1, extra⟩
      refine law.blue_congr (law.mul_blue (law.flare_blue gate n) (k.ok t)) ?_
      exact fun i hi => (h.printed_value k n (lit i hi).1 (lit i hi).2).symm
    · refine law.blue_zero (fun i hi => ?_)
      exact mul_eq_zero_of_left (by_contra fun ne => br ((gate.bright law.root hi).mpr (lit_of_flare ne))) _

@[elab_without_expected_type]
lemma admit (k : Seal (page c e) F) : Printed P c (fun _ => F) := by
  intro n
  refine ⟨fun _ => printAt c F (n + 1), h.printCue k (n + 1), ?_⟩
  intro _ v a m
  obtain ⟨_, q⟩ := h.qual
  dsimp only at m ⊢
  have lit := lit_of_flare m
  rw [h.printed_value k (n + 1) lit rfl, (q.legal v).pad_at (positive lit), bigger m, one_mul]

variable {f : Plot ρ → K}

@[elab_without_expected_type]
lemma real (k : Keeps (page c e) f) : Printed P c (fun _ z => f z) := h.admit k.blue

end Port

lemma on_page {c : V → Chart K} {e : Extra ρ} {f : Plot ρ → K}
    (lf : Lifts f)
    (eq : ∀ {v a b}, Bright ((c v).light a) → Bright ((c v).light b) → (c v).Same a b →
      f (v, a) = f (v, b))
    (ok : ∀ {s x}, Trail (page c e) s x → s.ok (fun i => f (x i))) :
    Keeps (page c e) f where
  lift := lf.mono (Set.subset_univ _)
  eq := by rintro _ _ p q ⟨d⟩; exact eq p q d
  ok := ok

namespace Port
variable [ChartTheory] {P : Weather ρ} {c : (ρ → K) → Chart K} {e : Extra ρ} {f : Plot ρ → K}
variable (h : Port P c e)

include h

@[elab_without_expected_type]
lemma simple (lf : Lifts f)
    (eq : ∀ {v a b}, Bright ((c v).light a) → Bright ((c v).light b) → (c v).Same a b →
      f (v, a) = f (v, b))
    (ok : ∀ {s x}, Trail (page c e) s x → s.ok (fun i => f (x i))) :
    Printed P c (fun _ z => f z) :=
  h.real (on_page lf eq ok)

@[elab_without_expected_type]
lemma band [ElemTheory] (w : ℝ) (lf : Lifts f)
    (eq : ∀ {v a b}, Bright ((c v).light a) → Bright ((c v).light b) → (c v).Same a b →
      f (v, a) = f (v, b))
    (ok : ∀ {s x}, Trail (page c e) s x → s.Quiet w (fun i => f (x i))) :
    Band w (Printed P c) (fun _ => f) :=
  let k : Keeps (page c e) f := on_page lf eq (fun t => (ok t).1)
  ⟨h.real k, fun hc => h.admit (k.phase ok hc)⟩

lemma padCue (n) : Cue P (fun z => flare n ((c z.1).pad z.2)) := by
  obtain ⟨_, q⟩ := h.qual
  exact ⟨q.pad.lifts.post (flare_uniform n).lifts, fun a ha => (h.valid _ ha).flare_blue (h.pad a ha) n⟩

@[elab_without_expected_type]
lemma gate (lf : Lifts f)
    (eq : ∀ {v a b}, (c v).Same a b → f (v, a) = f (v, b))
    (ok : ∀ {s x}, Trail (page c e) s x → s.Gate (fun i => f (x i))) (n) :
    Printed P c (fun _ z => flare n (f z)) := by
  have k : Seal (page c e) (fun z => flare n (f z)) :=
    ⟨(lf.post (flare_uniform n).lifts).mono (Set.subset_univ _),
      by rintro _ _ _ _ ⟨d⟩; exact congrArg _ (eq d),
      fun t => t.legal.flare_blue (ok t) n⟩
  exact h.admit k

end Port

/-! ## Installation -/

variable {P : Weather ρ} {p : (ρ → K) → Ruling} {b W : ℝ}

abbrev range (W : ℝ) (p : V → Ruling) : Extra ρ :=
  fun s x => Range s W (fun i => p (x i).1) (fun i => (x i).2)

lemma for_palette (hp : Ready P W p) (d : Standard b p) (valid : Weather.Valid P) :
    Port P (fun v => (p v).chart) (range W p) :=
  ⟨valid, ⟨_, d.chart⟩, fun a ha => (hp a ha).pad, fun a ha => (hp a ha).see⟩

variable [ChartTheory] [Finite ρ]

abbrev invChart (p : V → Ruling) (k : K4) (z : Plot ρ) :=
  let c := (p z.1).chart
  c.inverse (c.pos z.2) k

lemma invTrail (d : Standard b p) {s x}
    (t : Trail (page (fun v => (p v).chart) (range W p)) s x) (k : K4) :
    (∀ j, s.ok (fun i => (invChart p k (x i)).1 j)) ∧
    s.ok (fun i => (invChart p k (x i)).2) := by
  obtain ⟨G, hg, u, z⟩ := t.extra.inv
  have eq i (hi : i ∈ s.dom) : G i k = invChart p k (x i) := by
    have pos := (d.cv.rich _).pos_inv (positive (t.mem i hi)) k
    exact (congrArg _ pos.symm).trans (hg _ hi _)
  exact ⟨fun j => t.legal.congr (u k j) (fun i hi => by rw [eq i hi]),
    t.legal.congr (z k) (fun i hi => congrArg Prod.snd (eq i hi))⟩

lemma installed [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    (hp : Ready P W p) (d : Standard b p) (valid : Weather.Valid P) (band) :
    (palette p band).Installed W (Air P) := by
  have h := for_palette hp d valid
  have inv k : Lifts (invChart p k) :=
    d.cv.embark.lifts.post (inverse d k).lifts
  have eq k {v a z} (same : (p v).chart.Same a z) :
      invChart p k (v, a) = invChart p k (v, z) := by dsimp only [invChart]; rw [same.pos]
  have bend := d.wv.bend.lifts
  exact {
    pad n := h.padCue n
    jac k i := h.simple ((along d.chart.pos k).lifts.apply i)
      (fun _ _ same => congrArg (fun F => F k i) ((d.chart.legal _).deck_dif same))
      (fun t => t.extra.pos k i)
    inv_fst k i := h.simple ((inv k).fst.apply i)
      (fun _ _ same => congrArg (fun x => x.1 i) (eq k same)) (fun t => (invTrail d t k).1 i)
    inv_snd k := h.simple (inv k).snd (fun _ _ same => congrArg Prod.snd (eq k same))
      (fun t => (invTrail d t k).2)
    stretch := h.simple (bend.post d.wv.stretch.lifts)
      (fun _ _ same => d.vision.deck_stretch (b := ()) same)
      (fun t => t.extra.stretch)
    limit side n := by
      cases side with
      | plus =>
        exact h.gate (bend.post d.warp.plus.lifts) (fun s => (d.warp.legal _).deck_plus s)
          (fun t => t.extra.plus) n
      | minus =>
        exact h.gate (bend.post d.warp.minus.lifts) (fun s => (d.warp.legal _).deck_minus s)
          (fun t => t.extra.minus) n
    slope := h.band W d.warp.slope.lifts (fun _ _ s => (d.warp.legal _).deck_slope s)
      (fun t => t.extra.slope)
    g := h.simple (bend.post d.warp.g.lifts) (fun _ _ s => (d.warp.legal _).deck_g s)
      (fun t => t.extra.g)
    gSlope := h.band W (bend.post d.wv.gSlope.lifts)
      (fun _ _ s => d.vision.deck_gSlope (b := ()) s) (fun t => t.extra.gSlope)
  }

end Keeper

end

/-!
# Wing geometry factors

We hold an offset fixed when testing posed geometry. Frame divisions
reduce to divisions by the Jacobian determinant and one optical
derivative. For screen divisions, we work with the relative-frame
condition, so invert even a very cheap directional quadrance. Finally
we print these coefficients back onto spacetime.

-/

section
open ZoomCalc DSL Stave

namespace Keeper
open Wing
variable [Zoom]
variable {ρ : Type}
local notation "V" => (ρ → K)

lemma shift [ArcTheory] {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {p : ℝ} {f : X → K} {x y : X} (hx : HolAt f x)
    (c d : K) (e : ∀ h, High p h → f (x + h) - c = f (y + h) - d) (i) :
    difZ f x i = difZ f y i := by
  have h := ((hx.hasDifZ i).sub (.const c)).add (.const d)
  rw [sub_zero, add_zero] at h
  symm
  refine (h.congr_line ?_).difZ
  filter_upwards [(limZ_line (0 : X) i).high p] with t ht
  rw [e _ (by simpa using ht), sub_add_cancel]

lemma lift_line : Lifts (fun x : Plot ρ => (x.1, x.2.1)) := LiftsOn.id.fst.pair LiftsOn.id.snd.fst

lemma intRefl (z : K) : IntK (z - z) := by rw [sub_self]; exact .zero

variable {r : Gear} {p : (ρ → K) → Ruling} {g : (ρ → K) → K4 → M4} {f : (ρ → K) → Wing K}
variable {v : ρ → K} {a : Coord K} {z : K}

lemma Book.twins (b : Book r g f) {c} (ha : (f v).Lit a) (hc : (f v).Lit c) (s : (f v).chart.Same a c) :
    (f v).Twins r a c := (b.rich v).twins ⟨ha, hc, s⟩

lemma Book.lightU (b : Book r g f) {l} : HolAt (Function.uncurry (f v).u) (z, l) := by
  refine ⟨r.b, ((b.rich v).smooth.u.hol z l).mono fun _ h => ?_⟩
  exact ⟨(mem_disc.mp h).fst.mono b.valid.offset_le, (mem_disc.mp h).snd⟩

lemma Book.optical [ArcTheory] (b : Book r g f) (v z a i) :
    (f v).opt z a i = difZ (f v).theta a.1 (unit i).1 * difZ (Function.uncurry (f v).u) (z, a.1) (1, 0) +
      difZ (Function.uncurry (f v).u) (z, a.1) (0, (unit i).1) := by
  let d := difZ (f v).theta a.1 (unit i).1
  calc
    _ = difZ (Function.uncurry (f v).u) (z, a.1) (d, (unit i).1) :=
      difZ_congr_line (Filter.Eventually.of_forall fun _ => rfl)
    _ = _ := by
      rw [show (d, (unit i).1) = d • (1, 0) + (0, (unit i).1) by ext <;>simp,
        b.lightU.difZ_dir_add, b.lightU.difZ_dir_smul, smul_eq_mul]

abbrev tests (r : Gear) (W : ℝ) (f : V → Wing K) : Extra ρ :=
  fun s x => Snap s r W (fun i => f (x i).1) (fun i => (x i).2)

abbrev side (r : Gear) (W : ℝ) (f : V → Wing K) := page (fun v => (f v).chart) (tests r W f)

structure Store (P : Weather ρ) (r : Gear) (W : ℝ) (g : V → K4 → M4) (f : V → Wing K) :
    Prop extends Book r g f where
  port : Port P (fun v => (f v).chart) (tests r W f)

namespace Store
variable {P : Weather ρ} {W : ℝ} (b : Store P r W g f)

include b
local notation "D" => side r W f

lemma mesh : Table D (fun x => (f x.1).mesh x.2.1) :=
  fun i j => on_page ((lift_line.post b.varies.mesh.lifts).entry i j)
    (fun h k s => congrArg (fun A => A i j) (b.twins h k s).mesh) (fun t => t.extra.mesh i j)

lemma mesh_det : Stable D (fun x => ((f x.1).mesh x.2.1).det) where
  toKeeps := b.mesh.det
  ne h := ((b.rich _).mesh h).det_low.ne_zero
  firm t := t.extra.mesh_det

lemma q : Table D (fun x => (f x.1).q x.2.1) :=
  fun i j => on_page ((lift_line.post b.qual.q.lifts).entry i j)
    (fun h k s => congrArg (fun A => A i j) (b.twins h k s).q) (fun t => t.extra.q i j)

/-! ## Frame -/
section
variable (hz : z ∈ r.portal)

include hz

lemma w : Table D (fun x => (f x.1).w z x.2) :=
  fun i j => on_page ((fixOffset b.qual.w z).lifts.entry i j)
    (fun h k s => congrArg (fun A => A i j) ((b.twins h k s).w z))
    (fun t => (t.extra.pose hz).w_ i j)

lemma jac : Table D (fun x => (f x.1).jac z x.2) :=
  fun i j => on_page ((fixOffset b.varies.jac z).lifts.entry i j)
    (fun h k s => congrArg (fun A => A i j) ((b.twins h k s).jac (intRefl z)))
    (fun t => (t.extra.pose hz).jac.shape i j)

lemma jac_det : Stable D (fun x => ((f x.1).jac z x.2).det) where
  toKeeps := (b.jac hz).det
  ne h := (b.pose h hz).jac_low.ne_zero
  firm t := (t.extra.pose hz).jac.det

variable [ArcTheory]

lemma jac_inv : Table D (fun x => ((f x.1).jac z x.2)⁻¹) :=
  (b.jac hz).inv (b.jac_det hz)

omit hz in
lemma opt (z) (i) : Keeps D (fun x => (f x.1).opt z x.2 i) := by
  apply on_page ((fixOffset b.varies.opt z).lifts.apply i)
    (fun h k s => congrFun ((b.twins h k s).opt (intRefl z)) i)
  intro s x t
  simp only [b.optical]
  exact t.legal.add (t.legal.mul (t.extra.theta _) (t.extra.u _ _)) (t.extra.u _ _)

lemma opt0 : Stable D (fun x => (f x.1).opt z x.2 0) where
  toKeeps := b.opt z 0
  ne h := (b.pose h hz).opt_low.ne_zero
  firm t := (t.extra.pose hz).root

omit hz in
lemma adapt (z) : Table D (fun x => (f x.1).adapt z x.2) := by
  intro i j
  simp only [Wing.adapt, Matrix.of_apply]
  by_cases e : i = 0
  · simp only [ite_eq_left e]
    exact b.opt z j
  · simp only [ite_eq_right e]
    exact .const _

lemma adapt_det : Stable D (fun x => ((f x.1).adapt z x.2).det) :=
  (b.opt0 hz).congr (fun _ h => (b.pose h hz).det_adapt.symm)

lemma frame : Table D (fun x => (f x.1).frame 0 z x.2) := by
  simp only [Wing.frame, clipMat_zero_floor]
  exact (b.jac hz).mul ((b.adapt z).inv (b.adapt_det hz))

lemma frame_inv : Table D (fun x => ((f x.1).frame 0 z x.2)⁻¹) := by
  simp only [Wing.frame, clipMat_zero_floor, Matrix.mul_inv_rev]
  refine ((b.adapt z).congr ?_).mul (b.jac_inv hz)
  exact fun _ h => (Matrix.nonsing_inv_nonsing_inv _ ((b.adapt_det hz).ne h).isUnit).symm

end

/-! ## Screen divisors -/
abbrev screenAt (g : V → K4 → M4) (f : V → Wing K) (z) (x : Plot ρ) :=
  (f x.1).screen (g x.1) 0 z x.2

abbrev polAt (f : V → Wing K) (z) (x : Plot ρ) := (f x.1).pol z x.2
local notation "G" => screenAt g f z
local notation "M" => polAt f z

section
variable (hz : z ∈ r.portal)

include hz

lemma pol : Table D M :=
  fun i j => on_page ((fixOffset b.qual.pol z).lifts.entry i j)
    (fun h k s => congrArg (fun A => A i j) ((b.twins h k s).pol z))
    (fun t => (t.extra.pose hz).pol i j)

lemma pivot {s x} (t : Trail D s x) : Pivot s (fun i => M (x i)) where
  unit := by
    have e := congrArg Matrix.det (b.pose (t.mem _ t.legal.root) hz).orthonormal
    rw [Matrix.det_mul, Matrix.det_one] at e
    exact (right_ne_zero_of_mul_eq_one e).isUnit
  relative := (t.extra.pose hz).relative

lemma pos {x} (h : x ∈ (D).patch) : 0 < (G x).det := (b.pose h hz).det_screen_pos

lemma gram {x} (h : x ∈ (D).patch) : M x * (M x).transpose = (G x)⁻¹ :=
  (b.pose h hz).inv_eq_pol.symm

lemma inverse : Table D (fun x => (G x)⁻¹) :=
  ((b.pol hz).mul (b.pol hz).transpose).congr (fun _ => b.gram hz)

lemma det_inverse : Stable D (fun x => (G x)⁻¹.det) where
  toKeeps := (b.inverse hz).det
  ne h := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero (b.pos hz h).ne'
  firm t := (b.pivot hz t).determinant.congr t.legal.root
    (fun _ hi => congrArg Matrix.det (b.gram hz (t.mem _ hi)))

lemma cq : Stable D (fun x => pair (G x)⁻¹ ((f x.1).q x.2.1)) where
  toKeeps := Keeps.sum (fun i => Keeps.sum (fun j => (b.inverse hz i j).mul (b.q i j)))
  ne h := (b.pose h hz).cq_pos.ne'
  firm t := (t.extra.pose hz).cq.congr t.legal.root
    (fun _ hi => congrArg (fun H => pair H _) (b.gram hz (t.mem _ hi)))

lemma quadratic {u} (hu : u ≠ 0) : Stable D (fun x => dotProduct u ((G x)⁻¹.mulVec u)) where
  toKeeps := Keeps.sum (fun i => Keeps.mul (.const (u i)) (Keeps.sum (u := Finset.univ)
    (fun j => (b.inverse hz i j).mul (.const (u j)))))
  ne h := ((b.pose h hz).quad_pos u hu).ne'
  firm {s x} t := by
    have eq i (hi : i ∈ s.dom) := congrArg (fun Q : M2 => dotProduct u (Q.mulVec u))
      (b.gram hz (t.mem i hi))
    refine ((b.pivot hz t).quadratic u ?_).congr t.legal.root (fun _ hi => eq _ hi)
    exact (eq _ t.legal.root).trans_ne ((b.pose (t.mem _ t.legal.root) hz).quad_pos u hu).ne'

variable [ArcTheory]

lemma quad_inv (u) : Keeps D (fun x => (dotProduct u ((G x)⁻¹.mulVec u))⁻¹) := by
  by_cases e : u = 0
  · subst u
    simp only [zero_dotProduct]
    exact .const _
  exact (b.quadratic hz e).inv.toKeeps

lemma screen : Table D G :=
  ((b.inverse hz).inv (b.det_inverse hz)).congr
    (fun _ h => Matrix.nonsing_inv_nonsing_inv _ (b.pos hz h).ne'.isUnit)

lemma area [ElemTheory] : Stable D (fun x => quarter (G x)) := by
  have det : Stable D (fun x => (G x).det) := by
    simpa only [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, inv_inv] using (b.det_inverse hz).inv
  exact (det.sqrt (fun _ => b.pos hz)).sqrt (fun _ h => K.sqrt_pos.mpr (b.pos hz h))

lemma poseStock [ChartTheory] [ElemTheory] : PoseStock (Air P) (fun _ => g) (fun _ => f) z where
  w i j := b.port.real (b.w hz i j)
  pol i j := b.port.real (b.pol hz i j)
  jac i j := b.port.real (b.jac hz i j)
  jac_inv i j := b.port.real (b.jac_inv hz i j)
  opt i := b.port.real (b.opt z i)
  opt_inv := b.port.real (b.opt0 hz).inv.toKeeps
  frame i j := b.port.real (b.frame hz i j)
  frame_inv i j := b.port.real (b.frame_inv hz i j)
  screen i j := b.port.real (b.screen hz i j)
  screen_inv i j := b.port.real (b.inverse hz i j)
  area := b.port.real (b.area hz).toKeeps
  area_inv := b.port.real (b.area hz).inv.toKeeps
  cq := b.port.real (b.cq hz).inv.toKeeps
  quad t := b.port.real (b.quad_inv hz t)

end

/-! ## Remaining wing factors -/

variable [Finite ρ] [ArcTheory] [FilterTheory] [TransferTheory]

lemma theta (i) : Keeps D (fun x => difZ (f x.1).theta x.2.1 i) :=
  on_page (lift_line.post (along b.qual.theta i).lifts)
    (fun h k s => shift ⟨_, (b.rich _).smooth.theta.hol _⟩ _ _
      (fun _ => (b.twins h k s).theta_shift) i)
    (fun t => t.extra.theta i)

lemma fine (i) : Keeps D (fun x => difZ (f x.1).fine x.2.1 i) :=
  on_page (lift_line.post (along b.qual.fine i).lifts)
    (fun h k s => shift ⟨_, (b.rich _).smooth.fine.hol _⟩ _ _
      (fun _ => (b.twins h k s).fine_shift) i)
    (fun t => t.extra.fine i)

lemma u (z i) : Keeps D (fun x => difZ (Function.uncurry (f x.1).u) (z, x.2.1) i) :=
  on_page ((LiftsOn.id.fst.pair ((LiftsOn.const z).pair LiftsOn.id.snd.fst)).post
      (along (strip_joint b.valid b.qual.u) i).lifts)
    (fun h k s => shift b.lightU _ _ (fun _ hw => (b.twins h k s).u_shift hw.snd _) i)
    (fun t => t.extra.u z i)

lemma stocked [ChartTheory] [ElemTheory] : Wing.Stocked (Air P) r (fun _ => g) (fun _ => f) where
  leg := b.port.simple (b.std.wv.bend.lifts.post b.qual.leg.lifts)
    (by
      intro v x y h k s
      have e := b.twins h k s
      change (f v).leg (x.1, (f v).warp.slope x) = _
      rw [e.slope]
      exact e.leg _)
    (fun t => t.extra.leg)
  shine := b.port.band 0 (lift_line.post b.qual.shine.lifts)
    (fun h k s => (b.twins h k s).shine) (fun t => t.extra.shine)
  canvas := b.port.band 0 b.qual.canvas.lifts
    (fun h k s => (b.twins h k s).canvas) (fun t => t.extra.canvas)
  hinge := b.port.simple b.qual.hinge.lifts
    (fun h k s => (b.twins h k s).hinge) (fun t => t.extra.hinge)
  q i j := b.port.real (b.q i j)
  p i j := b.port.simple ((lift_line.post b.qual.p.lifts).entry i j)
    (fun h k s => congrArg (fun A => A i j) (b.twins h k s).p) (fun t => t.extra.p i j)
  theta i := b.port.real (b.theta i)
  mesh i j := b.port.real (b.mesh i j)
  mesh_inv i j := b.port.real ((b.mesh.inv b.mesh_det) i j)
  fine i := b.port.real (b.fine i)
  u z i := b.port.real (b.u z i)
  skew_fst z i := b.port.simple ((fixOffset b.qual.skew z).lifts.fst.apply i)
    (fun h k s => congrArg (fun x => x.1 i) ((b.twins h k s).skew z))
    (fun t => t.extra.skew_fst z i)
  skew_snd z := b.port.simple (fixOffset b.qual.skew z).lifts.snd
    (fun h k s => congrArg Prod.snd ((b.twins h k s).skew z))
    (fun t => t.extra.skew_snd z)
  unskew_fst z i := b.port.simple ((fixOffset b.qual.unskew z).lifts.fst.apply i)
    (fun h k s => congrArg (fun x => x.1 i) ((b.twins h k s).unskew z))
    (fun t => t.extra.unskew_fst z i)
  unskew_snd z := b.port.simple (fixOffset b.qual.unskew z).lifts.snd
    (fun h k s => congrArg Prod.snd ((b.twins h k s).unskew z))
    (fun t => t.extra.unskew_snd z)
  drift z := b.port.band r.cap (fixOffset b.qual.drift z).lifts
    (fun h k s => (b.twins h k s).drift z) (fun t => t.extra.drift z)
  pose hz := b.poseStock hz

end Store

end Keeper

end

/-!
# Completing the probe criterion

Geometry factors on the ground: all-weather probes, or probes
restricted by the mast mark. This gives the remaining single-stave
requirements. Finally we show how the pair probes guarantee admissible
speed tests. Crucially we can use different good trails in the chart
for that check at each offset; they need not match each other or
the ones furnishing the wing ingredients.

See `Keeper.allTabs`.

-/

section
open ZoomCalc DSL Stave

namespace Keeper
open Wing
variable [Zoom]
variable {ρ : Type}
local notation "V" => (ρ → K)

abbrev ground (P : Weather ρ) (S : Set (State ρ)) : Surface (State ρ) where
  patch := S
  deck _ _ := False
  extra s x := ⟨s, x⟩ ∈ P

variable {P : Weather ρ} {W : ℝ}

lemma fullTrail (h : Weather.Valid P) {a} (ha : a ∈ P) :
    Trail (ground P Set.univ) a.scale a.visit :=
  ⟨h a ha, fun _ _ => Set.mem_univ _, ha⟩

@[elab_without_expected_type]
lemma airOf (h : Weather.Valid P) {F} (k : Seal (ground P Set.univ) F) :
    Air P (fun _ => F) :=
  ⟨k.lift, fun _ ha => k.ok (fullTrail h ha)⟩

/-- Scene with weather. -/
structure Sky (P : Weather ρ) (r : Gear) (W : ℝ) (g : V → K4 → M4)
    (l : V → Stave K) (m : V → Mast) : Prop extends Scene r g l m where
  valid : Weather.Valid P
  solo : Solo P r W g l m

variable {r : Gear} {p : (ρ → K) → Ruling} {g : (ρ → K) → K4 → M4} {f : (ρ → K) → Wing K}
variable {v : ρ → K} {a : Coord K} {z : K}
variable {l : (ρ → K) → Stave K} {m : (ρ → K) → Mast}

namespace Sky
variable (d : Sky P r W g l m)

include d

section
variable (S : Set (State ρ))

lemma metric : Table (ground P S) (Function.uncurry g) :=
  fun i j => ⟨(d.stave.nominal.lifts.entry i j).mono (Set.subset_univ _), fun _ _ h => h.elim,
    fun t => (d.solo _ t.extra).nominal.shape i j⟩

lemma det : Stable (ground P S) (fun x => (g x.1 x.2).det) :=
  ⟨(d.metric S).det, fun _ => ((d.nominal _).det_neg _).ne,
    fun t => (d.solo _ t.extra).nominal.det⟩

lemma inverse [ArcTheory] : Table (ground P S) (fun x => (g x.1 x.2)⁻¹) :=
  (d.metric S).inv (d.det S)

lemma vol [ArcTheory] [ElemTheory] : Stable (ground P S) (fun x => volume (g x.1 x.2)) :=
  (d.det S).neg.sqrt (fun _ _ => neg_pos.mpr ((d.nominal _).det_neg _))

end

abbrev post (m : V → Mast) (x : State ρ) := (m x.1).mark x.2

abbrev region (m : V → Mast) := {x | Bright (post m x)}

lemma postBand [ElemTheory] : Band 0 (Air P) (fun _ => post m) := by
  have k : Keeps (ground P Set.univ) (post m) :=
    ⟨d.mast.mark.lifts, fun _ _ h => h.elim, fun t => (d.solo _ t.extra).mark.1⟩
  exact ⟨airOf d.valid k.blue,
    fun hc => airOf d.valid (k.phase (fun t => (d.solo _ t.extra).mark) hc)⟩

lemma gate {a} (ha : a ∈ P) : a.scale.Gate (fun i => post m (a.visit i)) :=
  .inr (d.solo a ha).mark

@[elab_without_expected_type]
lemma flashed [ChartTheory] {F} (k : Keeps (ground P (region m)) F) (n) :
    Air P (fun _ x => flare n (post m x) * F x) := by
  refine ⟨lift_flare d.mast.mark.lifts k.blue.lift n, fun a ha => ?_⟩
  have law := d.valid a ha
  exact law.flare_mul (d.gate ha) (fun h => k.blue.ok
    ⟨law, fun _ hi => ((d.gate ha).bright law.root hi).mp h, ha⟩) n

lemma freqKeep (i) : Keeps (ground P (region m)) (fun x => (l x.1).sail.freq x.2 i) where
  lift := (d.stave.freq.lifts.apply i).mono (Set.subset_univ _)
  eq _ _ h := h.elim
  ok t := (d.solo _ t.extra).freq (t.mem _ t.legal.root) i

lemma symbolStable [ArcTheory] :
    Stable (ground P (region m)) (fun x => (l x.1).sail.symbol (g x.1) x.2) where
  toKeeps := Keeps.sum (u := Finset.univ) (fun i =>
    (d.freqKeep i).mul (Keeps.sum (u := Finset.univ) (fun j => (d.inverse _ i j).mul (d.freqKeep j))))
  ne h := ((d.sail _).symbol_pos (d.flag h)).ne'
  firm t := (d.solo _ t.extra).symbol (t.mem _ t.legal.root)

lemma store [Finite ρ] [Stave.Theory] (e) : Store P r W g (fun v => (l v).wing e) where
  toBook := d.book e
  port := ⟨d.valid, ⟨_, (d.stave.wing e).chart⟩,
    fun _ ha => (d.solo _ ha).pad e, fun _ ha => (d.solo _ ha).see e⟩

lemma stocked [Finite ρ] [ArcTheory] [ElemTheory] [FilterTheory] [TransferTheory]
    [ChartTheory] [Stave.Theory] :
    Stave.Stocked (Air P) r (fun _ => g) (fun _ => l) (fun _ => m) where
  nominal i j := airOf d.valid (d.metric _ i j).blue
  nominal_inv i j := airOf d.valid (d.inverse _ i j).blue
  vol := airOf d.valid (d.vol _).blue
  vol_inv := airOf d.valid (d.vol _).inv.blue
  wing e := (d.store e).stocked
  mast := d.postBand
  freq n i := d.flashed (d.freqKeep i) n
  symbol_inv n := d.flashed d.symbolStable.inv.toKeeps n

end Sky

/-! ## Pair tests -/

variable {H : ℝ} {χ : K → KC}

@[elab_without_expected_type]
lemma cutoff_lift {X R : Type} [Reps X R] {F : X → K} (hχ : UniformZ H χ) (h : Lifts F) (c : K) :
    Lifts (fun x => χ (F x / c)) := by
  simp only [div_eq_mul_inv]
  exact (h.mul (.const _)).post hχ.lifts

variable [ChartTheory]

lemma cutoff_blue {s : Scale} (h : s.Legal) {pad speed : s.I → K}
    (check : Check s H pad speed) (hH : 0 ≤ H)
    (hχ : UniformZ H χ) (off : ∀ x, 2 < |x| → χ x = 0) (n) (c : K) :
    s.blue (fun i => flare n (pad i) * χ (speed i / c)) :=
  h.flare_mul check.1 (fun bright => h.mask (check.2 bright) hH hχ off c) n

lemma sail_blue {s : Scale} (h : s.Legal) {mark pad ride speed : s.I → K}
    (gate : s.Gate mark) (blue : s.blue (fun i => ride i))
    (check : Bright (mark s.o) →
      (∀ i ∈ s.dom, Bright (pad i) → ride i = 1) ∨ Check s H pad speed) (hH : 0 ≤ H)
    (hχ : UniformZ H χ) (off : ∀ x, 2 < |x| → χ x = 0) (n) (c : K) :
    s.blue (fun i =>
      flare n (pad i) * flare n (mark i) * (1 - (ride i : KC)) * χ (speed i / c)) := by
  suffices s.blue (fun i => flare n (mark i) *
      ((1 - (ride i : KC)) * (flare n (pad i) * χ (speed i / c)))) from
    h.blue_congr this (fun _ _ => by ac_rfl)
  refine h.flare_mul gate (fun br => ?_) n
  rcases check br with eq | ok
  · refine h.blue_zero (fun i hi => ?_)
    by_cases z : flare n (pad i) = 0
    · rw [z, zero_mul, mul_zero]
    · rw [eq i hi (lit_of_flare z), KC.ofK_one, sub_self, zero_mul]
  · refine h.mul_blue ?_ (cutoff_blue h ok hH hχ off n c)
    simpa only [neg_one_mul, sub_eq_add_neg] using
      h.add_blue (h.blue_const 1) (h.mul_blue (h.blue_const (-1)) blue)

/-- Extra trail condition for a single offset test. -/
abbrev watch (p : V → Ruling) (g : V → K4 → M4) (f : V → Wing K) (H : ℝ) (z : K) : Extra ρ :=
  fun s x => Check s H
    (fun i => (p (x i).1).chart.pad ((f (x i).1).hit z (x i).2))
    (fun i => measured p g f (x i).1 (x i).2 z)

variable [Finite ρ] (u : Standard r.b p)

include u

lemma Book.guardProbe (b : Book r g f) (z) (hH : 0 ≤ H)
    (hχ : UniformZ H χ) (off : ∀ x, 2 < |x| → χ x = 0) (n) (c : K) :
    Seal (page (fun v => (f v).chart) (watch p g f H z))
      (fun x => flare n ((p x.1).chart.pad ((f x.1).hit z x.2)) * χ (measured p g f x.1 x.2 z / c)) where
  lift := by
    have hit := LiftsOn.id.fst.pair (fixOffset b.varies.hit z).lifts
    have vec := hit.post (b.nominal.lifts.mulVec (u.vision.velocity_lifts ()))
    have speed : Lifts (fun x : Plot ρ => measured p g f x.1 x.2 z) :=
      .neg (.sum (fun i _ => ((fixOffset b.varies.jac z).lifts.entry i 3).mul (vec.apply i)))
    exact (((hit.post u.chart.pad.lifts).post (flare_uniform n).lifts).mul
      (cutoff_lift hχ speed c)).mono (Set.subset_univ _)
  eq := by
    rintro _ _ h k ⟨s⟩
    have tw := b.twins h k s
    dsimp only [measured, Wing.speed]
    rw [tw.hit (intRefl z), tw.jac (intRefl z)]
  ok t := cutoff_blue t.legal t.extra hH hχ off n c

variable [ArcTheory] [Stave.Theory]

lemma Sky.against (d : Sky P r W g l m)
    (cross : Cross P r H g l m (fun v => (p v).chart) (fun v => (p v).velocity))
    (lo : 0 ≤ H) (hi : H ≤ r.b) :
    Stave.Against (Air P) r (fun _ => g) (fun _ => l) (fun _ => m) H
      (fun _ v => (p v).chart) (fun _ v => (p v).velocity) := by
  obtain ⟨ride, k⟩ := cross
  constructor
  · intro e
    let f v := (l v).wing e
    have b : Book r g f := d.book e
    have rel {v z a} (hz : z ∈ Window r) (lit : (f v).Lit a)
        (pad : Bright ((p v).chart.pad ((f v).hit z a))) :=
      let en := (b.padHit u lit z).mpr pad
      b.relative u hi en (k.gap e lit en.2) hz
    exact {
      low hz h q := (rel hz h q).1
      relative hz h q := (rel hz h q).2
      probe {z} n {χ} c hz hχ off := by
        have port : Port P (fun v => (f v).chart) (watch p g f H z) :=
          ⟨d.valid, ⟨_, b.qual.chart⟩, fun _ ha => (d.solo _ ha).pad e,
            fun _ ha => (d.beat u k hi ha).wing e hz⟩
        exact port.admit (b.guardProbe u z lo hχ off n c)
    }
  · exact ⟨fun _ => ride, {
      coeff := k.coeff
      decide h := k.decide h
      holds h := k.holds h
      twist hk := by
        obtain ⟨F, G, hF, hG, t⟩ := k.twist hk
        exact ⟨fun _ => F, fun _ => G, hF, hG, fun _ _ _ _ h => t h⟩
      low h := k.sail h
      probe n {χ} c hχ off := by
        constructor
        · have speed : Lifts (fun x : State ρ => (l x.1).sail.speed (p x.1).velocity x.2) := by
            unfold Sail.speed dotProduct
            exact .sum (fun i _ => (d.stave.freq.lifts.apply i).mul ((u.vision.velocity_lifts ()).apply i))
          have flare := (flare_uniform n).lifts
          exact ((((u.chart.pad.lifts.post flare).mul (d.mast.mark.lifts.post flare)).mul
            ((LiftsOn.const 1).sub k.coeff.lifts)).mul (cutoff_lift hχ speed c) :)
        · exact fun _ ha => (sail_blue (d.valid _ ha) (d.gate ha) (k.coeff.passes _ ha)
            (d.beat u k hi ha).sail lo hχ off n c :)
    }⟩

end Keeper

theorem Keeper.allTabs [ArcTheory] [ElemTheory] [FilterTheory] [TransferTheory]
    [ChartTheory] [Stave.Theory] :
    Tabs.Theory where
  stocked solo a b v := Keeper.Sky.stocked ⟨⟨a, b⟩, v, solo⟩
  installed := Keeper.installed
  against c solo a b v s := Keeper.Sky.against s ⟨⟨a, b⟩, v, solo⟩ c
  ready_iso s := Keeper.ready_iso s
  solo_iso a b := Keeper.Scene.solo_iso ⟨a, b⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Silo.Tabs.Keeper.allTabs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs
