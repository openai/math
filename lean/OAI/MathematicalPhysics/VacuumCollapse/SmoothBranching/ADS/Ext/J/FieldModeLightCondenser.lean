module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeLightGrade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Lit.LightRadiance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.LightVoltage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldPave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Energy calculus and application of the light reduction

For profile fields we have a section energy price (see `Light`, `Voltage`).
This file develops basic methods to propagate it through field operations.
The derivative estimate exploits holomorphic width: test against another
field and use energy conservation under translations. This works even
when the normal support has large cost.

We apply the light reduction and regularity methods of `Radiance`
and `Grade`. In particular, the grade calculation applies to the
energy scale (for fields in a balanced window) and to analytic
families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Mode.Lit
open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-! ### Positive integrals -/

/-- Upper bound by multiples priced q, allowing an arbitrarily small loss. -/
def Under (q : ℝ) (a b : K) : Prop :=
  ∀ t < q, a ≤ mon t * b

theorem Under.mul {q : ℝ} {a b : K} (h : Price q a) (hb : 0 ≤ b) :
    Under q (a * b) b :=
  fun _ ht => mul_le_mul_of_nonneg_right
    ((le_abs_self a).trans (price_mon_all_iff.mp h _ ht).le) hb

theorem Under.mul' {q : ℝ} {a b : K} (h : b ≠ 0 → Price q a) (hb : 0 ≤ b) :
    Under q (a * b) b := by
  by_cases e : b = 0
  · exact fun _ _ => by simp only [e, mul_zero, le_refl]
  · exact Under.mul (h e) hb

theorem Under.price {q p : ℝ} {a b : K} (h : Under q a b) (ha : 0 ≤ a) (hb : Price p b) :
    Price (q+p) a := by
  refine price_mon_all_iff.mpr fun u hu => ?_
  obtain ⟨t, lt, ht⟩ := exists_between (sub_lt_iff_lt_add.mpr hu)
  exact price_mon_all_iff.mp (((Price.mon t).mul hb).of_le ha (h t ht)) _ (sub_lt_iff_lt_add.mp lt)

theorem Under.normSq {q : ℝ} {a b : KC} (h : b ≠ 0 → Price q a) :
    Under (2*q) (a*b).normSq b.normSq := by
  rw [KC.normSq_mul, two_mul]
  exact Under.mul' (fun e => (h (mt (KC.normSq_eq_zero b).mpr e)).normSq) b.normSq_nonneg

section
variable [GenericTheory] {A B : Type} [Reps A B] {μ : MeasureZ A} [μ.Pos] {p q : ℝ}

theorem under_integral {f g : A → K} (hf : IntegrableZ f μ) (hg : IntegrableZ g μ)
    (h : ∀ x ∈ μ.set, Under q (f x) (g x)) :
    Under q (integralZ μ f) (integralZ μ g) := by
  intro t ht
  rw [← integralZ_const_mul]
  exact integralZ_mono hf (hg.const_smul (mon t)) fun x hx => h x hx _ ht

theorem cs_price {f g : A → KC} (hf : IntegrableZ f μ) (hg : IntegrableZ g μ)
    (h : Price (2*p) (∫ᶻ x, (f x).normSq ∂μ))
    (k : Price (2*q) (∫ᶻ x, (g x).normSq ∂μ)) :
    Price (p+q) (∫ᶻ x, f x * g x ∂μ) := by
  have le := norm_integralZ_mul_sq_le hf hg
  simp only [KC.sq_abs] at le
  have t := (h.mul k).of_le (KC.normSq_nonneg _) le
  zprice [t]

end

open Filter

private def face (s : K × K) : K4 := section4 s.2 (2*K.pi*s.1)

private theorem lifts_face : Lifts face :=
  liftsOn_section (.snd .id) ((LiftsOn.const _).mul (.fst .id))

private abbrev panel (t : ℝ) : MeasureZ (K × K) :=
  boxZ (0, -mon t) (1, mon t)

private theorem dir (t) : Cart.LE (-mon t) (mon t) :=
  fun _ => neg_le_self (mon_pos t).le

variable [IntegrationTheory]

private theorem panel_pos [GenericTheory] (t : ℝ) : (panel t).Pos :=
  boxZ_pos_of_le (Cart.le_prod.mpr ⟨fun _ => zero_le_one, dir t⟩)

private theorem crop {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Cart A] [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
    {f : K4 → A} (hl : Lifts f) (hs : Short f) :
    ∀ᶠ t in atBot, pave f = ∫ᶻ s, f (face s) ∂panel t := by
  obtain ⟨p, hp⟩ := hs
  filter_upwards [eventually_lt_atBot p] with t ht
  unfold panel pave
  rw [boxZ_prod ((lifts_face.post hl).restrict _)]
  refine integralZ_congr (μ := unitZ) fun s _ =>
    volumeZ_eq_boxZ ((liftsOn_section .id (.const _)).post hl) (dir t) ?_
  intro x hx
  have h : Price p x := hp _ hx
  rw [boxZ_set_k, Set.uIcc_of_le (neg_le_self (mon_pos t).le)]
  exact abs_le.mp (price_mon_all_iff.mp h t ht).le

/-! ### Paved energy -/

section

omit [IntegrationTheory]

/-- Dry fields have short, liftable profiles (no Flo or width necessary). -/
structure Dry {A B : Type} [Zero A] [Reps A B] (f : K4 → A) : Prop where
  lifts : Lifts f
  short : Short f

variable {f g : K4 → KC} {p : ℝ}

theorem dry {l : Label} (hf : Profile l f) : Dry f :=
  ⟨hf.reg.lifts, hf.short⟩

theorem Dry.conj (hf : Dry f) : Dry (fun X => conj (f X)) :=
  ⟨hf.lifts.conj, hf.short.mono (fun _ e => by rw [e, map_zero])⟩

theorem Dry.normSq (hf : Dry f) : Dry (fun X => (f X).normSq) :=
  ⟨hf.lifts.normSq, hf.short.mono (fun _ e => by rw [e, KC.normSq_zero])⟩

theorem Dry.mul (hf : Dry f) (hg : Lifts g) : Dry (fun X => g X * f X) :=
  ⟨hg.mul hf.lifts, hf.short.smul_right g⟩

theorem energy_iff : Energy p f ↔ Price (2*p) (pave fun X => (f X).normSq) := by
  simp only [KC.normSq_apply, Energy]

end

variable [GenericTheory]
variable {p q : ℝ}

theorem under_pave {f g : K4 → K} (hf : Dry f) (hg : Dry g)
    (h : ∀ X, Under q (f X) (g X)) :
    Under q (pave f) (pave g) := by
  obtain ⟨t, a, b⟩ := ((crop hf.lifts hf.short).and (crop hg.lifts hg.short)).exists
  rw [a, b]
  have := panel_pos t
  exact under_integral (Lifts.integrableZ (lifts_face.post hf.lifts) _)
    (Lifts.integrableZ (lifts_face.post hg.lifts) _) (fun _ _ => h _)

namespace Dry

variable {f g : K4 → KC}

theorem mass (hf : Dry f) : 0 ≤ pave (fun X => (f X).normSq) :=
  pave_nonneg hf.normSq.lifts hf.normSq.short (fun _ => KC.normSq_nonneg _)

theorem compare (hf : Dry f) (hg : Dry g)
    (h : ∀ X, Under (2*q) (g X).normSq (f X).normSq)
    (e : Energy p f) : Energy (p+q) g := by
  rw [energy_iff] at *
  rw [add_comm p, mul_add]
  exact (under_pave hg.normSq hf.normSq h).price hg.mass e

theorem mul_energy (hf : Dry f) (hg : Lifts g)
    (h : ∀ X, f X ≠ 0 → Price q (g X))
    (e : Energy p f) : Energy (p+q) (fun X => g X * f X) :=
  hf.compare (hf.mul hg) (fun X => Under.normSq (h X)) e

theorem cs (hf : Dry f) (hg : Dry g) (e : Energy p f) (d : Energy q g) :
    Price (p+q) (pave fun X => f X * g X) := by
  have s := hg.mul hf.lifts
  obtain ⟨t, a, b, c⟩ := ((crop s.lifts s.short).and
    ((crop hf.normSq.lifts hf.normSq.short).and (crop hg.normSq.lifts hg.normSq.short))).exists
  rw [a]
  rw [energy_iff, b] at e
  rw [energy_iff, c] at d
  have := panel_pos t
  exact cs_price (Lifts.integrableZ (lifts_face.post hf.lifts) _)
    (Lifts.integrableZ (lifts_face.post hg.lifts) _) e d

end Dry

section
variable {f g : K4 → KC}

omit [GenericTheory] [IntegrationTheory] in
theorem energy_herm (f : K4 → KC) :
    pave (fun X => conj (f X) * f X) = ((pave fun X => (f X).normSq : K) : KC) := by
  rw [← pave_ofK]
  exact congrArg pave (funext fun X => (mul_comm ..).trans (KC.mul_conj (f X)))

omit [GenericTheory] [IntegrationTheory] in
theorem energy_iff' : Energy p f ↔ Price (2*p) (pave fun X => conj (f X) * f X) := by
  rw [energy_iff, energy_herm]
  zprice []

omit [GenericTheory] [IntegrationTheory] in
theorem zero_energy : Energy p 0 := by
  rw [energy_iff]
  simp only [Pi.zero_apply, KC.normSq_zero, pave_zero]
  exact .zero

omit [GenericTheory] [IntegrationTheory] in
theorem conj_energy (h : Energy p f) : Energy p (fun X => conj (f X)) := by
  simpa only [energy_iff, KC.normSq_conj] using h

theorem Dry.add_energy (hf : Dry f) (hg : Dry g) (e : Energy p f) (d : Energy p g) :
    Energy p (f+g) := by
  rw [energy_iff', two_mul]
  simp only [Pi.add_apply, map_add, add_mul]
  simp only [mul_add, pave_add]
  have e' := conj_energy e
  have d' := conj_energy d
  exact ((hf.conj.cs hf e' e).add (hf.conj.cs hg e' d)).add
    ((hg.conj.cs hf d' e).add (hg.conj.cs hg d' d))

end

theorem energy_laws : EnergyLaws where
  zero _ := zero_energy
  add hu hv := (dry hu).add_energy (dry hv)
  star _ := conj_energy
  mul {_ _} hu {_} hf {_ _} h := (dry hu).mul_energy hf.lifts h
  pairing := by
    intro l l' u v hu hv f hf p p' q h e d
    have a := dry hu
    have b := dry hv
    have t := a.mul_energy hf.lifts h e
    rw [add_right_comm]
    exact (a.mul hf.lifts).cs b t d

/-! ### Energy and differentiation -/

omit [GenericTheory] [IntegrationTheory] in
/-- Dual energy test. One test (against oneself) is enough. -/
theorem energy_test {f : K4 → KC} (hf : Dry f)
    (h : ∀ (g : K4 → KC), Dry g → ∀ q, Energy q g → Price (q+p) (pave fun X => g X * f X)) :
    Energy p f := by
  rw [energy_iff']
  by_cases z : (pave fun X => conj (f X) * f X) = 0
  · rw [z]; exact .zero
  obtain ⟨r, er⟩ := exists_exact z
  have e : Energy (r/2) f := by rw [energy_iff']; zprice [er]
  have t := h _ hf.conj _ (conj_energy e)
  zprice [t, er]

theorem arc_energy [ArcTheory] {F : K → K4 → KC}
    (ha : ∀ X, Arc (fun t => F t X)) (hd : ∀ t ∈ delta, Dry (F t))
    (he : ∀ t ∈ delta, Energy p (F t))
    {s v} (hs : s ∈ delta) (hv : Price q v)
    (d : Dry (fun X => difZ (fun t => F t X) s v)) :
    Energy (p+q) (fun X => difZ (fun t => F t X) s v) := by
  refine energy_test d fun g hg r e => ?_
  have a : ∀ X, Arc (fun t => g X * F t X) := fun X => (Arc.const _).mul (ha X)
  have l := fun t ht => ((hd t ht).mul hg.lifts).lifts
  have b := fun t ht => ((hd t ht).mul hg.lifts).short
  have h := (arc_pave (F := fun t X => g X * F t X) a l b).price_difZ
    (fun t ht => hg.cs (hd t ht) e (he t ht)) hs hv
  rw [(hasDifZ_pave_arc (F := fun t X => g X * F t X) a l b hs v).difZ] at h
  have k (X) : difZ (fun t => g X * F t X) s v = g X * difZ (fun t => F t X) s v := by
    rw [((Arc.const _).atZ hs).difZ_mul ((ha X).atZ hs), difZ_const, zero_mul, zero_add]
  simpa only [k, add_assoc] using h

variable {l : Label} {f : K4 → KC}

theorem translate_energy (hf : Profile l f) (h : Energy p f) (v : K4) :
    Energy p (fun X => f (X+v)) := by
  have s : Still (fun X => (f X).normSq) := by
    intro X y u k hk
    beta_reduce
    rw [hf.flo _ _ _ _ hk, smul_eq_mul, KC.normSq_mul, ph, KC.normSq_phase, one_mul]
  have d := (dry hf).normSq
  rwa [energy_iff, pave_translate d.lifts d.short s, ← energy_iff]

omit [IntegrationTheory] [GenericTheory] in
theorem price_single (i : Fin 4) : Price 0 (Pi.single i 1 : K4) := by
  intro j
  by_cases h : j = i
  · rw [h, Pi.single_eq_same]; exact .one
  · rw [Pi.single_eq_of_ne h]; exact .zero

theorem derivative_energy [ArcTheory] [TransferTheory] [FilterTheory]
    (hf : Profile l f) (u : UniformZ q f) (h : Energy p f) (i : Fin 4) :
    Energy (p-q) (Cal.D i f) := by
  let w := mon q • (Pi.single i 1 : K4)
  let F (t : K) (X : K4) := f (X + t • w)
  have hw : Price q w := by simpa only [add_zero] using (Price.mon q).smul (price_single i)
  have ha (X) : Arc (fun t => F t X) := by
    refine u.hol X ((Arc.const X).add (Arc.id.smul (Arc.const w))) ?_
    intro t ht
    rw [mem_disc, add_sub_cancel_left]
    simpa only [zero_add] using (show High 0 t from ht).smul_price hw
  have e : (fun X => difZ (fun t => F t X) 0 (mon q)⁻¹) = Cal.D i f := by
    funext X
    rw [Cal.D_zoom]
    apply difZ_congr_line
    exact Eventually.of_forall fun t => by
      simp only [F, w, zero_add, smul_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (mon_pos q).ne',
        mul_one]
  rw [← e, sub_eq_add_neg]
  apply arc_energy ha
  · exact fun t _ => ⟨(u.translate _).lifts, hf.short.translate _⟩
  · exact fun t _ => translate_energy hf h _
  · exact zero_mem_delta
  · zprice []
  · rw [e]
    exact dry (hf.D i)

end Mode.Lit
end

section
namespace Mode.Lit
open ZoomCalc

variable [Zoom]

/-! ### Field power -/

variable {w P R : ℝ} {l : Label}

theorem confined {A T : Type} [Arcs A] [Reps A T] [Zero A] [SMul KC A]
    (b : Balanced w P R l) {u : K4 → A} (hu : Window P R l u)
    {X : K4} (h : u X ≠ 0) : Price 0 (X 2) := by
  zprice [b.scale, b.radial, hu.within X h]

theorem nonnegR (b : Balanced w P R l) : 0 ≤ R :=
  b.nonneg.trans b.radial

theorem balanced_b (b : Balanced w P R l) : Price (-R) l.b := by
  zprice [b.scale, b.offset, b.radial]

private theorem coeff_lifts {G : Rest} (bg : G.BackgroundLaw) {d n : ℕ}
    {c : Invoice.Base KC → KC} (hc : Invoice.Coeff d n c) :
    Lifts (fun X => c (G.base X)) := by
  induction hc with
  | atom i => exact (bg.reg_base i).lifts
  | zero => exact LiftsOn.const _
  | one => exact LiftsOn.const _
  | half => exact LiftsOn.const _
  | mono _ _ ih => exact ih
  | neg _ ih => exact ih.neg
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

variable [IntegrationTheory] [GenericTheory] {r : ℝ}

theorem energy_sum {ι : Type*} [Fintype ι] (f : ι → K4 → KC)
    (hf : ∀ i, Dry (f i) ∧ Energy r (f i)) : Energy r (fun X => ∑ i, f i X) := by
  have t : Dry (∑ i, f i) ∧ Energy r (∑ i, f i) := by
    refine Finset.sum_induction f (fun g => Dry g ∧ Energy r g) ?_ ?_ (fun i _ => hf i)
    · rintro _ _ ⟨a, b⟩ ⟨c, d⟩
      exact ⟨⟨a.lifts.add c.lifts, a.short.add c.short⟩, a.add_energy c b d⟩
    · exact ⟨⟨LiftsOn.const 0, Short.zero⟩, zero_energy⟩
  simpa only [Finset.sum_apply, ← Finset.sum_fn] using t.2

theorem of_price (b : Balanced w P R l) {f : K4 → KC} (hf : Window P R l f)
    (h : Price r f) : Energy r f := by
  rw [energy_iff, two_mul, ← add_zero (r+r)]
  exact price_pave hf.reg.lifts.normSq (fun X => (h X).normSq)
    (fun X e => confined b hf (mt (KC.normSq_eq_zero _).mpr e))

namespace Supply

variable (b : Balanced w P R l) {u : MF}
include b
variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]

theorem slope {f : K4 → KC} (hf : Window P R l f) (i) (h : Energy r f) :
    Energy (r-R) (Cal.D i f) :=
  derivative_energy hf.toProfile (hf.uniform b.radial le_rfl (balanced_b b) b.scale.price) h i

theorem jet (hu : Window P R l u) (h : Energies r u) (a) :
    Energy (r - (Invoice.Spot.weight a : ℝ)*R) (fun X => jet4 u X a) := by
  cases a with
  | v i j =>
    rw [Invoice.Spot.weight, Nat.cast_zero, zero_mul, sub_zero]
    exact h i j
  | d k i j =>
    rw [Invoice.Spot.weight, Nat.cast_one, one_mul]
    exact slope b (hu.entry i j) k (h i j)
  | dd k t i j =>
    rw [Invoice.Spot.weight, Nat.cast_ofNat, two_mul, ← sub_sub]
    exact slope b ((hu.entry i j).D b.charge t) k (slope b (hu.entry i j) t (h i j))

theorem jet_sum (hu : Window P R l u) (h : Energies r u)
    (c : Invoice.Spot → K4 → KC) (hc : ∀ a, Lifts (c a))
    {q : ℝ} (hprice : ∀ a X, Price 0 (X 2) → Price q (c a X)) :
    Energy (r-2*R+q) (fun X => ∑ a, c a X * jet4 u X a) := by
  refine energy_sum (fun a X => c a X * jet4 u X a) fun a => ?_
  have w := (hu.jet4 b.charge).apply a
  have d := dry w.toProfile
  refine ⟨d.mul (hc a), d.mul_energy (hc a) (fun X e => hprice a X (confined b w e)) ?_⟩
  refine (jet b hu h a).mono (sub_le_sub_left ?_ _)
  refine mul_le_mul_of_nonneg_right ?_ (nonnegR b)
  have h' : a.weight ≤ 2 := by cases a <;> simp [Invoice.Spot.weight]
  exact_mod_cast h'

open Invoice
variable [ProfileTheory]

theorem L {G : Rest} (hg : G.Valid) (base : ∀ X : K4, Price 0 (X 2) → Price 0 (G.base X))
    (hu : Window P R l u) (h : Energies r u) : Energies (r-2*R) (G.L u) := by
  intro i j
  rw [funext (fun X => hg.expand_L u X i j), ← add_zero (r-2*R)]
  refine jet_sum b hu h (fun a X => Lc a (G.base X) i j)
    (fun a => coeff_lifts hg.field.toBackgroundLaw (kernel_L a i j).recipe) fun a X hx => ?_
  simpa only [mul_zero] using (kernel_L a i j).recipe.price le_rfl (base X hx)

theorem sub_L {G H : Rest} (hg : G.Valid) (hh : H.Valid) {e : ℝ}
    (base : ∀ X : K4, Price 0 (X 2) →
      Price 0 (G.base X) ∧ Price 0 (H.base X) ∧ Price e (G.base X - H.base X))
    (hu : Window P R l u) (h : Energies r u) :
    Energies (r-2*R+e) (G.L u - H.L u) := by
  intro i j
  simp only [Pi.sub_apply, Matrix.sub_apply, hg.expand_L, hh.expand_L,
    ← Finset.sum_sub_distrib, ← sub_mul]
  refine jet_sum b hu h
    (fun a X => Lc a (G.base X) i j - Lc a (H.base X) i j)
    (fun a => (coeff_lifts hg.field.toBackgroundLaw (kernel_L a i j).recipe).sub
      (coeff_lifts hh.field.toBackgroundLaw (kernel_L a i j).recipe)) fun a X hx => ?_
  obtain ⟨c, d, h'⟩ := base X hx
  simpa only [mul_zero, zero_add, sub_zero] using (kernel_L a i j).recipe.price_sub le_rfl c d h'

theorem power : Power w P R l where
  deriv hu i := slope b hu i
  of_price hu := of_price b hu
  of_priceM hu := fun h i j => of_price b (hu.entry i j) (fun X => (h X).entry i j)
  priceM := by
    intro p bal u hu t h X
    exact price_matrix_iff.mpr (fun i j => bal.price (hu.entry i j) (h i j) X)
  jet hu a := fun h => jet b hu h a
  L hg base _ hu := L b hg base hu
  sub_L hg hh _ base _ hu := sub_L b hg hh base hu

end Supply

end Mode.Lit
end

section
namespace Mode.Lit
open ZoomCalc Filter Emission
variable [Zoom]

/-! ### Analytic dependence

In narrow windows, analytic dependence of the untwisted envelope can
equivalently be tested by sampling the full field on a subregion:
bounded s, and near zero in toric coordinates. We can commute through
differentiation even without quantitative hypotheses.
-/

structure Cabin (R : ℝ) (X : K4) : Prop where
  y : Price R (X 0)
  u : Price R (X 1)
  s : Price 0 (X 3)

def Local (R : ℝ) {A : Type} [Arcs A] (f : K → K4 → A) : Prop :=
  ∀ X, Cabin R X → Arc (fun z => f z X)

variable {R : ℝ}

theorem cabin_section (x : K) {s} (h : Price 0 s) : Cabin R (section4 x s) :=
  ⟨show Price R (0 : K) from .zero, show Price R (0 : K) from .zero, h⟩

theorem Cabin.near {X} (h : Cabin R X) (i : Fin 4) :
    ∀ᶠ t : K in nhdsZ 0, Cabin R (X + t • Pi.single i 1) := by
  filter_upwards [disc_mem_nhdsZ (max R 0)] with t ht
  have p := (mem_disc.mp ht).price
  rw [sub_zero] at p
  have v := p.smul (price_single i)
  rw [add_zero] at v
  exact ⟨h.y.add ((v.mono (le_max_left ..)).apply 0),
    h.u.add ((v.mono (le_max_left ..)).apply 1),
    h.s.add ((v.mono (le_max_right ..)).apply 3)⟩

namespace Local

theorem entry {f : K → MF} (h : Local R f) (i j) :
    Local R (fun z X => f z X i j) :=
  fun X hx => (h X hx).entry i j

theorem deriv [ArcTheory] {f : K → K4 → KC} (h : Local R f)
    (hf : ∀ z ∈ delta, Reg (f z)) (i) :
    Local R (fun z => Cal.D i (f z)) :=
  fun _ hx => arc_of_hasDifZ (f := f)
    (fun z hz => ((hf z hz).holAt _).hasDifZ (Pi.single i 1))
    ((hx.near i).mono fun _ hc => h _ hc)

variable {f : K → MF}

theorem jet [ArcTheory] [TransferTheory] [FilterTheory] (h : Local R f)
    (hf : ∀ z ∈ delta, Reg (f z)) (a) :
    Local R (fun z X => jet4 (f z) X a) := by
  have d i j := (h.entry i j).deriv (fun z hz => (hf z hz).entry i j)
  cases a with
  | v i j => exact h.entry i j
  | d k i j => exact d i j k
  | dd k t i j =>
    exact (d i j t).deriv (fun z hz => ((hf z hz).entry i j).D t) k

theorem L [ArcTheory] [TransferTheory] [FilterTheory] (h : Local R f)
    (hf : ∀ z ∈ delta, Reg (f z)) {G : Rest} (hg : G.Valid) :
    Local R (fun z => G.L (f z)) := by
  intro X hx
  apply arc_matrix_iff.mpr
  intro i j
  simp only [hg.expand_L]
  exact Arc.sum fun a _ => (Arc.const _).mul (h.jet hf a X hx)

end Local

theorem phase_arc [ElemTheory] {u : K → K} (ha : Arc u) (h : ∀ z ∈ delta, Price 0 (u z)) :
    Arc (fun z => KC.phase (u z)) :=
  ha.phase (fun z hz => (h z hz).sub (h 0 zero_mem_delta))

section
open scoped ZoomCalc.KRing

variable [ElemTheory] {l : K → Label} {f : K → MF}

/-- The envelope arc implied by local arcs. -/
theorem Local.strip (h : Local R f)
    (hf : ∀ z ∈ delta, Flo (l z) (f z))
    (ha : Arc (fun z => (l z).ell)) (hp : ∀ z ∈ delta, Price 0 (l z).ell) :
    StripArc (fun z => (l z).ell) f := by
  intro x s
  obtain ⟨t, ht, k, hk, e⟩ := exists_section (section4 x s)
  change section4 x t + shift4 0 0 k = section4 x s at e
  have d : t + 2*K.pi*k = s := congrFun e 3
  have p : Price 0 t := Price.of_le (by zprice []) ht.1 ht.2
  have a := phase_arc (ha.mul (Arc.const t)).neg
    (fun z hz => by zprice [p, hp z hz])
  refine (a.smul' (h _ (cabin_section x p))).congr fun z hz => ?_
  beta_reduce
  rw [← e, hf z hz _ _ _ _ hk, smul_smul, ph, ← KC.phase_add, ← d]
  congr 2
  kring +merge

theorem local_of_strip {w P : ℝ} (ha : Arc l)
    (b : ∀ z ∈ delta, Balanced w P R (l z))
    (hp : ∀ z ∈ delta, Price 0 (l z).ell)
    (hf : ∀ z ∈ delta, Flo (l z) (f z))
    (h : StripArc (fun z => (l z).ell) f) : Local R f := by
  intro X hx
  have a : Arc (fun z => KC.phase ((l z).b * X 0 + (l z).q * X 1 + (l z).ell * X 3)) := by
    apply phase_arc
    · exact ((ha.fst.fst.mul (.const _)).add (ha.fst.snd.mul (.const _))).add
        (ha.snd.mul (.const _))
    intro z hz
    zprice [balanced_b (b z hz), (b z hz).scale, hp z hz, hx.y, hx.u, hx.s]
  refine (a.smul' (h (X 2) (X 3))).congr (fun z hz => ?_)
  have e : section4 (X 2) (X 3) + shift4 (X 0) (X 1) 0 = X := by
    funext i; fin_cases i <;> simp [section4, shift4]
  have d := hf z hz (section4 (X 2) (X 3)) (X 0) (X 1) 0 .zero
  rw [e, ph, mul_zero, mul_zero, add_zero] at d
  beta_reduce
  rw [smul_smul, ← KC.phase_add, add_neg_cancel_right, d]

end

end Mode.Lit
end

section
namespace Mode.Lit
open ZoomCalc

theorem energyTheory
    [IntegrationTheory] [GenericTheory] [ArcTheory]
    [TransferTheory] [FilterTheory] [ElemTheory]
    [ProfileTheory] : EnergyTheory where
  laws := energy_laws
  addM := by
    intro z l u v hu hv r eu ev
    exact fun i j => energy_laws.add (hu.entry i j) (hv.entry i j) (eu i j) (ev i j)
  power h := Supply.power h
  stripArc_L := by
    intro _ w P R G hg l hl u hu ha
    have p := fun z hz => (hu z hz).2.1
    have w := fun z hz => (hu z hz).2.2.toProfile
    have d := local_of_strip hl (fun z hz => (hu z hz).1) p (fun z hz => (w z hz).flo) ha
    exact (d.L (fun z hz => (w z hz).reg) hg).strip
      (fun z hz => (hg.field.profile_L (w z hz)).flo) hl.snd p

end Mode.Lit
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Mode.Lit.energyTheory

section
namespace Plane.Valid
open ZoomCalc Mode.Lit EE.Spot

/-! ## Valid planes

Application of the light reduction to the plane. -/

variable [Zoom] [ProfileTheory] [PlaneTheory]
  {p : Plane} {w : ℝ} (hp : p.Valid w)
include hp

variable [ArcTheory] [Cal.ZoomTheory]

theorem radiance : Radiance p where
  manifold := hp.geometry.valid.field.metricAt_c
  inv X i j := by
    have m := hp.geometry.valid.field.metricAt X
    have h : (p.rest.gc X)⁻¹ = ((p.rest.g X)⁻¹).map (algebraMap K KC) := by
      apply Matrix.inv_eq_left_inv
      rw [Rest.gc, ← Matrix.map_mul, m.isMetric.inv_mul]
      simp
    rw [h, show p.rest.g = p.metric from rfl, hp.geometry.metric_inv]
    rfl
  volume X := congrArg _ (hp.geometry.vol X)
  gamma X i j k := by
    rw [← hp.geometry.valid.fieldLive.christ_cast,
      show p.rest.g = p.metric from rfl, hp.geometry.christ]
    rfl
  vac X := by
    have k := hp.geometry.valid.field
    have m := (k.metricAt_c X).isMetric
    have h := k.density_zero (hp.geometry.vacuum X)
    rw [density, m.density_zero_iff _ (isUnit_iff_ne_zero.mpr (k.mu_ne_zero X)),
      m.einstein_zero_iff (by decide), show p.rest.lam = 0 by rfl, KC.ofK_zero, zero_smul] at h
    exact h
  nz s := (hp.A_pos s).ne'
  clock s := (hp.posClock s).ne'
  nice := (J.Reg.of_uniform hp.coefA.angle).nice

  d i X := by
    let v : K := (Pi.single i 1 : K4) 3
    have h := ((hp.A_reg.holAt (X 3)).hasDifZ v).linear (Algebra.linearMap K KC)
    rw [Cal.D_zoom, (h.congr_line (.of_forall (fun _ => rfl))).difZ]
    by_cases hi : i = 3
    · subst i
      rw [show v = 1 from Pi.single_eq_same .., ite_eq_left rfl]
      rfl
    rw [show v = 0 from Pi.single_eq_of_ne (Ne.symm hi) _, ite_eq_right hi, difZ_dir_zero, map_zero]

variable [ElemTheory] [TransferTheory] [FilterTheory]

theorem wiring {l : Label} (hq : l.q ≠ 0) : Wiring p l where
  toRadiance := hp.radiance
  charge := hq
  ops := hp.geometry.valid.field.toHessLaw
  ray hf h :=
    ⟨h, hf.reg.niceM,
      fun X i j => (hf.entry i j).flo.D_Y X,
      fun X i j => (hf.entry i j).flo.D_U X⟩
  source hv := hv.reg.nice
  ext := hp.profile_extend
  comp := hp.profile_component
  first := hp.profile_traceFix
  mixed := hp.profile_mixFix
  last := hp.profile_lastFix

end Plane.Valid
end

section
namespace Mode.Lit
open ZoomCalc

/-! ## The balanced grade

On a balanced window, the energy filtration is a grade and is
stable under L at double cost.
-/

variable [Zoom]

structure Battery (P R : ℝ) (l : Label) (r : ℝ) (f : K4 → KC) : Prop where
  win : Window P R l f
  energy : Energy r f

structure BatteryM (P R : ℝ) (l : Label) (r : ℝ) (f : MF) : Prop where
  win : Window P R l f
  energy : Energies r f

variable {w P R r s : ℝ} {l : Label} {f g : K4 → KC} {u v : MF}

theorem Battery.mono (hf : Battery P R l r f) (le : s ≤ r) : Battery P R l s f :=
  ⟨hf.win, hf.energy.mono le⟩

theorem BatteryM.mono (hu : BatteryM P R l r u) (le : s ≤ r) : BatteryM P R l s u :=
  ⟨hu.win, hu.energy.mono le⟩

theorem BatteryM.entry (hu : BatteryM P R l r u) (i j) :
    Battery P R l r (fun X => u X i j) :=
  ⟨hu.win.entry i j, hu.energy i j⟩

theorem BatteryM.of_entry (h : ∀ i j, Battery P R l r (fun X => u X i j)) :
    BatteryM P R l r u :=
  ⟨Window.matrix (fun i j => (h i j).win), fun i j => (h i j).energy⟩

theorem Battery.zero : Battery P R l r 0 := ⟨.zero, zero_energy⟩

theorem BatteryM.zero : BatteryM P R l r 0 := of_entry fun _ _ => Battery.zero

theorem Angular.window {a : K → KC} (ha : Angular R a) (hf : Window P R l f) :
    Window P R l (fun X => a (X 3) * f X) := by
  refine hf.still_smul (.of_uniform ha.angle) ha.still (fun x s h hh hm => ?_)
  have := ha.unif.hol s hh.snd (fun _ ht => (hm ht).2)
  exact this

theorem xWindow (hf : Window P R l f) :
    Window P R l (fun X => (X 2 : KC) * f X) :=
  hf.still_smul xReg xStill (fun _ _ _ hh _ => hh.fst.ofK)

variable [EnergyTheory]

theorem Battery.add (hf : Battery P R l r f) (hg : Battery P R l r g) :
    Battery P R l r (f + g) :=
  ⟨hf.win.add hg.win, EnergyTheory.laws.add hf.win.toProfile hg.win.toProfile hf.energy hg.energy⟩

theorem BatteryM.add (hu : BatteryM P R l r u) (hv : BatteryM P R l r v) :
    BatteryM P R l r (u + v) :=
  of_entry fun i j => (hu.entry i j).add (hv.entry i j)

theorem Battery.scale (hf : Battery P R l r f) {c : KC} (hc : Price s c) :
    Battery P R l (r+s) (c • f) :=
  ⟨hf.win.const_smul _, EnergyTheory.laws.mul hf.win.toProfile
    (.const c) (fun _ _ => hc) hf.energy⟩

theorem BatteryM.scale (hu : BatteryM P R l r u) {c : KC} (hc : Price s c) :
    BatteryM P R l (r+s) (c • u) :=
  of_entry fun i j => (hu.entry i j).scale hc

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]

def batteryGrade (b : Balanced w P R l) : Grade w R (fun _ => l) where
  nn := nonnegR b
  ok r f := Battery P R l r (f 0)
  mono := Battery.mono
  zero := Battery.zero
  add := Battery.add
  const hc := fun _ _ h => Battery.scale h hc
  angle ha := fun _ _ h =>
    ⟨(ha.angular.mono b.geometry).window h.win,
      EnergyTheory.laws.mul h.win.toProfile (.of_uniform ha.angle)
        (fun _ _ => (ha.price _).ofK) h.energy⟩
  x := fun _ _ h =>
    ⟨xWindow h.win, EnergyTheory.laws.mul h.win.toProfile xReg
      (fun _ e => (confined b h.win e).ofK) h.energy⟩
  b := fun _ _ h => Battery.scale h (balanced_b b).ofK
  q := fun _ _ h => Battery.scale h b.scale.price.ofK
  iq := fun _ _ h => Battery.scale h (show Price R (l.q : KC)⁻¹ by zprice [b.scale])
  d h i := ⟨h.win.D b.charge i, b.power.deriv h.win i h.energy⟩

variable (b : Balanced w P R l)

theorem Battery.graded (h : Battery P R l r f) :
    (batteryGrade b).ok r (fun _ => f) := h

theorem BatteryM.graded (h : BatteryM P R l r u) :
    (batteryGrade b).okM r (fun _ => u) := h.entry

theorem ungrade {u : K → MF} (h : (batteryGrade b).okM r u) :
    BatteryM P R l r (u 0) := BatteryM.of_entry h

variable [PlaneTheory] {p : Plane} (hp : p.Valid w) {σ : K}
include b hp

theorem Battery.extend (hf : Battery P R l r f) (hs : Price 0 σ) :
    BatteryM P R l r (p.extend l σ f) :=
  have h := (batteryGrade b).extend hp ((batteryGrade b).ordinary hs) (hf.graded b)
  BatteryM.of_entry h

theorem Battery.tone (hf : Battery P R l r f) (hs : Price 0 σ) :
    BatteryM P R l r (p.toneDen σ f) :=
  have h := (batteryGrade b).toneDen hp ((batteryGrade b).ordinary hs) (hf.graded b)
  BatteryM.of_entry h

variable [ProfileTheory]

omit [PlaneTheory] in
theorem batteryStable : (batteryGrade b).stable p := by
  intro r u h
  have t := (hp.fieldTape.coat 0).mono le_rfl b.geometry
  have v := ungrade b h
  have win := t.fieldCloth.window_L v.win
    (b.scale.low.mono (by zprice [b.radial, b.nonneg]))
  have base (X : K4) (hx : Price 0 (X 2)) : Price 0 (p.rest.base X) := by
    have d := (hp.fieldTape.tape (R := 0) le_rfl (X := X) (by simpa) 0).base.center
    simpa only [mul_zero] using d
  have en := b.power.L t.toValid base v.win v.energy
  rw [add_sub_cancel_right] at en
  exact BatteryM.entry ⟨win, en⟩

theorem BatteryM.aux (h : BatteryM P R l r u) :
    BatteryM P R l (r+2*R) (p.aux l u) :=
  have h' := (batteryGrade b).aux hp (batteryStable b hp) (h.graded b)
  BatteryM.of_entry h'

theorem BatteryM.forcing (h : BatteryM P R l r u) (hs : Price 0 σ) :
    Battery P R l r (p.forcing l σ u) :=
  have h' := (batteryGrade b).forcing hp (batteryStable b hp)
    ((batteryGrade b).ordinary hs) (h.graded b)
  h'

end Mode.Lit
end

namespace Mode.Lit
open ZoomCalc

/-! ## Analytic grade

For families we retain local analyticity, testing at fixed points of
the cabin. Pointwise only baseline regularity is required.
-/

variable [Zoom]

structure Warm (R : ℝ) (f : Beam) : Prop where
  reg : ∀ z ∈ delta, Reg (f z)
  cabin : Local R f

structure WarmM (R : ℝ) (f : K → MF) : Prop where
  reg : ∀ z ∈ delta, Reg (f z)
  cabin : Local R f

variable {R : ℝ} {f g : Beam} {u v : K → MF}

theorem WarmM.entry (h : WarmM R u) (i j) :
    Warm R (fun z X => u z X i j) :=
  ⟨fun z hz => (h.reg z hz).entry i j, h.cabin.entry i j⟩

theorem WarmM.of_entry (h : ∀ i j, Warm R (fun z X => u z X i j)) :
    WarmM R u :=
  ⟨fun z hz => Reg.matrix fun i j => (h i j).reg z hz,
    fun X hx => arc_matrix_iff.mpr fun i j => (h i j).cabin X hx⟩

theorem Warm.add (hf : Warm R f) (hg : Warm R g) :
    Warm R (fun z X => f z X + g z X) :=
  ⟨fun z hz => (hf.reg z hz).add (hg.reg z hz), fun X hx => (hf.cabin X hx).add (hg.cabin X hx)⟩

theorem WarmM.add (hu : WarmM R u) (hv : WarmM R v) :
    WarmM R (fun z => u z + v z) :=
  .of_entry fun i j => (hu.entry i j).add (hv.entry i j)

theorem Warm.mul (hf : Warm R f) (hg : Warm R g) :
    Warm R (fun z X => f z X * g z X) :=
  ⟨fun z hz => (hf.reg z hz).mul (hg.reg z hz), fun X hx => (hf.cabin X hx).mul (hg.cabin X hx)⟩

theorem Warm.field {f : K4 → KC} (h : Reg f) : Warm R (fun _ => f) :=
  ⟨fun _ _ => h, fun _ _ => .const _⟩

theorem Warm.scalar {a : K → KC} (h : Arc a) : Warm R (fun z _ => a z) :=
  ⟨fun _ _ => .const _, fun _ _ => h⟩

theorem WarmM.scale {a : K → KC} (hf : WarmM R u) (h : Arc a) :
    WarmM R (fun z => a z • u z) :=
  .of_entry fun i j => (Warm.scalar h).mul (hf.entry i j)

theorem Warm.acts (hf : Warm R f) {r} : Acts (fun _ => Warm R) r f :=
  fun _ _ => hf.mul

/-- Analytic label and reciprocal charge. -/
structure Lead (l : K → Label) : Prop where
  arc : Arc l
  inv : Arc (fun z => (l z).q⁻¹)

variable [ArcTheory] [TransferTheory] [FilterTheory] {l : K → Label}

def Lead.grade (h : Lead l) (w R : ℝ) : Grade w 0 l where
  nn := le_rfl
  ok _ := Warm R
  mono a _ := a
  zero := .field (.const _)
  add := Warm.add
  const _ := (Warm.field (.const _)).acts
  angle ha := (Warm.field (.of_uniform ha.angle)).acts
  x := (Warm.field xReg).acts
  b := (Warm.scalar h.arc.fst.fst.ofK).acts
  q := (Warm.scalar h.arc.fst.snd.ofK).acts
  iq := (Warm.scalar (h.inv.ofK.congr (fun _ _ => KC.ofK_inv _))).acts
  d v i := ⟨fun z hz => (v.reg z hz).D i, v.cabin.deriv v.reg i⟩

variable (h : Lead l) {σ : K → K}

theorem Warm.graded (w : ℝ) (hf : Warm R f) : (h.grade w R).ok 0 f := hf

theorem WarmM.graded (w : ℝ) (hu : WarmM R u) : (h.grade w R).okM 0 u := hu.entry

theorem Lead.spin (w R : ℝ) (hs : Arc σ) : (h.grade w R).Spin σ :=
  (Warm.scalar hs.ofK).acts

variable [PlaneTheory] {w : ℝ} {p : Plane} (hp : p.Valid w)
include hp h

theorem Warm.extend (hf : Warm R f) (hs : Arc σ) :
    WarmM R (fun z => p.extend (l z) (σ z) (f z)) :=
  have v := (h.grade w R).extend hp (h.spin w R hs) (hf.graded h w)
  WarmM.of_entry v

theorem Warm.tone (hf : Warm R f) (hs : Arc σ) :
    WarmM R (fun z => p.toneDen (σ z) (f z)) :=
  have v := (h.grade w R).toneDen hp (h.spin w R hs) (hf.graded h w)
  WarmM.of_entry v

variable [ProfileTheory]

theorem Lead.stable : (h.grade w R).stable p := by
  intro r u hu
  have a : WarmM R u := WarmM.of_entry hu
  have c := hp.geometry.valid
  have d : WarmM R (fun z => p.rest.L (u z)) :=
    ⟨fun z hz => c.field.reg_L (a.reg z hz), a.cabin.L a.reg c⟩
  exact d.entry

theorem WarmM.aux (hu : WarmM R u) :
    WarmM R (fun z => p.aux (l z) (u z)) :=
  have v := (h.grade w R).aux hp (h.stable hp) (hu.graded h w)
  WarmM.of_entry v

theorem WarmM.forcing (hu : WarmM R u) (hs : Arc σ) :
    Warm R (fun z => p.forcing (l z) (σ z) (u z)) :=
  have v := (h.grade w R).forcing hp (h.stable hp) (h.spin w R hs) (hu.graded h w)
  v

end Mode.Lit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
