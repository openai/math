module

import OAI.NumberTheory.Langlands.RectReads
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Bank
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Book
public import OAI.NumberTheory.Langlands.RectReader
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# External ledger at a window

Use triangle cuts at intercept loaded by one common marker reading.
Energy lower bound for the window joining loss of widened blocks.
Markers used one at a time for energy, in pairs locally to one block
for intersection credits. Mixed blocks need no readings.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integral certificate. -/
structure Avg (μ : Measure Ω) (f : Ω → ℝ) (x : ℝ) : Prop where
  int : Integrable f μ
  eqn : (∫ t, f t ∂μ) = x

namespace Avg

variable {μ : Measure Ω} {f g : Ω → ℝ} {x y : ℝ}

lemma congr_ae (h : Avg μ f x) (e : f =ᵐ[μ] g) (ex : x = y) : Avg μ g y :=
  ⟨h.int.congr e, (integral_congr_ae e.symm).trans (h.eqn.trans ex)⟩

lemma congr (h : Avg μ f x) (e : ∀ t, f t = g t) (ex : x = y) : Avg μ g y :=
  h.congr_ae (.of_forall e) ex

lemma le_ae (h : Avg μ f x) (k : Avg μ g y) (e : f ≤ᵐ[μ] g) : x ≤ y := by
  rw [← h.eqn, ← k.eqn]
  exact integral_mono_ae h.int k.int e

lemma le (h : Avg μ f x) (k : Avg μ g y) (e : ∀ t, f t ≤ g t) : x ≤ y :=
  h.le_ae k (.of_forall e)

lemma unique (h : Avg μ f x) (k : Avg μ f y) : x = y := h.eqn.symm.trans k.eqn

lemma zero : Avg μ (fun _ => 0) 0 := ⟨integrable_zero _ _ _, integral_zero ..⟩

lemma const [IsProbabilityMeasure μ] (c : ℝ) : Avg μ (fun _ => c) c :=
  ⟨integrable_const _, by simp⟩


lemma add (h : Avg μ f x) (k : Avg μ g y) :
    Avg μ (fun t => f t + g t) (x+y) :=
  ⟨h.int.add k.int, by rw [integral_add h.int k.int, h.eqn, k.eqn]⟩

lemma sub (h : Avg μ f x) (k : Avg μ g y) :
    Avg μ (fun t => f t - g t) (x-y) :=
  ⟨h.int.sub k.int, by rw [integral_sub h.int k.int, h.eqn, k.eqn]⟩

lemma mul (h : Avg μ f x) (c : ℝ) :
    Avg μ (fun t => c * f t) (c*x) :=
  ⟨h.int.const_mul _, by rw [integral_const_mul, h.eqn]⟩

lemma mul_right (h : Avg μ f x) (c : ℝ) :
    Avg μ (fun t => f t * c) (x*c) :=
  (h.mul c).congr (fun _ => mul_comm ..) (mul_comm ..)

lemma sum {J : Type*} [Fintype J] {f : J → Ω → ℝ} {x : J → ℝ}
    (h : ∀ j, Avg μ (f j) (x j)) :
    Avg μ (fun t => ∑ j, f j t) (∑ j, x j) := by
  have i j (_ : j ∈ univ) := (h j).int
  exact ⟨integrable_finsetSum _ i, by
    rw [integral_finsetSum _ i]
    exact sum_congr rfl fun j _ => (h j).eqn⟩

lemma comp {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {p : Θ → Ω}
    (h : Avg μ f x) (hp : MeasurePreserving p ν μ) :
    Avg ν (fun t => f (p t)) x := by
  obtain ⟨hm, rfl⟩ := hp
  exact ⟨h.int.comp_measurable hm, by
    rw [← integral_map hm.aemeasurable h.int.aestronglyMeasurable, h.eqn]⟩

end Avg

lemma _root_.OAI.NumberTheory.Langlands.RectReader.Reads.avg [Preorder Ω]
    {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M] {R : RectReader Ω L M}
    {f : Ω → L} {x : M} (h : R.Reads f x) :
    Avg R.law (fun t => rk (f t)) (rk x) := ⟨h.integrable, h.rk_eq.symm⟩

/-- Centered variable with second moment. -/
structure Watt (μ : Measure Ω) (f : Ω → ℝ) (m : ℝ) : Prop where
  zero : Avg μ f 0
  sq : Avg μ (fun t => f t ^ 2) m

variable {μ : Measure Ω}

namespace Watt
variable {f g : Ω → ℝ} {m n c : ℝ}

lemma self (h : Watt μ f m) : Avg μ (fun t => f t * f t) m :=
  h.sq.congr (fun _ => pow_two _) rfl

lemma comp {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {p : Θ → Ω}
    (h : Watt μ f m) (hp : MeasurePreserving p ν μ) :
    Watt ν (fun t => f (p t)) m := ⟨h.zero.comp hp, h.sq.comp hp⟩

lemma product (h : Watt μ f m) (k : Watt μ g n) :
    Avg μ (fun t => f t * g t) (∫ t, f t * g t ∂μ) := by
  refine ⟨(h.sq.int.add k.sq.int).mono' (h.zero.int.aestronglyMeasurable.mul
    k.zero.int.aestronglyMeasurable) (.of_forall fun t => ?_), rfl⟩
  rw [Real.norm_eq_abs]
  change |f t * g t| ≤ f t ^ 2 + g t ^ 2
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (f t + g t)],
    by nlinarith [sq_nonneg (f t - g t)]⟩

variable [IsProbabilityMeasure μ]

lemma shifted (h : Watt μ f m) (a : ℝ) :
    Avg μ (fun t => a + f t) a :=
  ((Avg.const a).add h.zero).congr (fun _ => rfl) (add_zero _)

lemma square (h : Watt μ f m) (a : ℝ) :
    Avg μ (fun t => (a + f t) ^ 2) (a^2 + m) :=
  (((Avg.const (a^2)).add (h.zero.mul (2*a))).add h.sq).congr (fun _ => by ring) (by ring)

lemma affine_mul (h : Watt μ f m) (k : Watt μ g n) (hc : Avg μ (fun t => f t * g t) c)
    (a b u v : ℝ) :
    Avg μ (fun t => (a + b * f t) * (u + v * g t)) (a*u + b*v*c) :=
  ((((Avg.const (a*u)).add (h.zero.mul (b*u))).add (k.zero.mul (a*v))).add
    (hc.mul (b*v))).congr (fun _ => by ring) (by ring)

end Watt

namespace Book

variable {J : Type} [Fintype J] [IsProbabilityMeasure μ]
variable {x z : Ω → ℝ} {m V c : ℝ}

lemma avg_cost (b : Book J) (θ) (hx : Watt μ x V) (j) :
    Avg μ (fun t => b.intercept θ (x t) j * b.charge θ (x t) j)
      (b.cost θ V j) := by
  refine (hx.affine_mul hx hx.self (b.intercept θ 0 j) (b.bonus j)
    (b.center θ j) (b.width j * b.load j)).congr ?_ ?_
  · intro t
    rw [← charge_eq, ← intercept_eq]
  · unfold cost
    ring

lemma avg_clean (b : Book J) (θ) (hx : Watt μ x V)
    (hz : Watt μ z m) (hc : Avg μ (fun t => x t * z t) c) (j) :
    Avg μ (fun t =>
      let Y := b.width j * (θ + z t)
      2 * b.intercept θ (x t) j * Y - b.d j j * Y^2)
      (b.clean θ m c j) := by
  refine (((hx.affine_mul hz hc (b.intercept θ 0 j) (b.bonus j) θ 1).mul (2 * b.width j)).sub
    ((hz.square θ).mul (b.d j j * b.width j ^ 2))).congr ?_ ?_
  · intro t
    rw [← intercept_eq]; ring
  · unfold clean center
    ring

end Book

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open MeasureTheory Finset Set

variable {J : Type} [Fintype J]

namespace Book

variable (b : Book J)

/-- Numeric conditions at one center. -/
structure Center (δ C Q θ : ℝ) : Prop extends Law b δ where
  pos : 0 ≤ θ
  le : θ ≤ Q
  fits : ∑ j, b.width j * Q ≤ C

variable {b} {δ C Q θ : ℝ}

namespace Center
variable (h : Center b δ C Q θ)
include h

lemma q : 0 ≤ Q := h.pos.trans h.le

lemma fits_charge {x} (hx : x ∈ Icc (-θ) (Q - θ)) :
    ∑ j, b.charge θ x j ≤ C :=
  (sum_le_sum fun j _ => h.charge_right j hx.2 h.le).trans h.fits

lemma fits_one (j) : b.width j * Q ∈ Icc 0 C :=
  ⟨mul_nonneg (h.width j) h.q,
    (single_le_sum (f := fun j => b.width j * Q)
      (fun i _ => mul_nonneg (h.width i) h.q) (mem_univ j)).trans h.fits⟩

lemma fits_age {z} (hz : z ∈ Icc (-θ) (Q - θ)) (j) :
    b.width j * (θ + z) ∈ Icc 0 C :=
  ⟨mul_nonneg (h.width j) (by linarith [hz.1]),
    (mul_le_mul_of_nonneg_left (by linarith [hz.2]) (h.width j)).trans (h.fits_one j).2⟩


lemma intercept_le {x} (hx : x ∈ Icc (-θ) (Q - θ)) (j) :
    b.intercept θ x j ≤ b.d j j * C := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.fits_charge hx) (h.cap.nonneg j j))
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.cap.diag j i)
    (h.charge_left i hx.1 h.pos)

lemma intercept_zero_le (j) : b.intercept θ 0 j ≤ b.d j j * C :=
  h.intercept_le ⟨neg_nonpos.mpr h.pos, sub_nonneg.mpr h.le⟩ j

end Center

variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

def capstone (b : Book J) (p : ℝ → L) (r : J → ℝ → L) (C θ : ℝ) (j : J) (x : ℝ) :=
  Bank.tri p (r j) C (b.d j j) (b.intercept θ x j)

variable [Ranked L] [Ranked M] [CutOK L] [CutOK M]
variable {p : ℝ → L} {r : J → ℝ → L} {D k : ℝ}
variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {R : RectReader Ω L M}
variable {V : ℝ}

omit [CutOK L] in
lemma Center.capstone_mono (h : Center b δ C Q θ) (g : Banks p r D C k b.d) (j) :
    Monotone (b.capstone p r C θ j) :=
  ((g.bank j).tri_mono _).comp (h.intercept_mono_right _ _)

section marker

/-- Total cost through a single common marker. -/
lemma Center.energy (h : Center b δ C Q θ) (g : Banks p r D C k b.d) (hk : 0 ≤ k)
    [IsProbabilityMeasure R.law]
    {x : Ω → ℝ} (vx : Watt R.law x V) (hx : ∀ t, x t ∈ Icc (-θ) (Q - θ))
    {T : J → M} (ht : ∀ j, R.Reads (fun t => b.capstone p r C θ j (x t)) (T j)) :
    rk (⨆ j, T j) ≤ k/2 * ∑ j, b.cost θ V j :=
  (RectReader.reads_iSup ht).avg.le ((Avg.sum (b.avg_cost θ vx)).mul _) fun t =>
    h.cap.charge hk g.moves (fun j => h.charge_left j (hx t).1 h.pos) (h.fits_charge (hx t))

/-- Storage credit by intersection with clean block. -/
lemma Center.clean_credit (h : Center b δ C Q θ) (g : Banks p r D C k b.d) (j)
    [IsProbabilityMeasure R.law]
    {x z : Ω → ℝ} {m c : ℝ} (vx : Watt R.law x V) (vz : Watt R.law z m)
    (hx : ∀ t, x t ∈ Icc (-θ) (Q - θ)) (hz : ∀ t, z t ∈ Icc (-θ) (Q - θ))
    (cov : Avg R.law (fun t => x t * z t) c)
    {T Y : M} (ht : R.Reads (fun t => b.capstone p r C θ j (x t)) T)
    (hy : R.Reads (fun t => r j (b.width j * (θ + z t))) Y) :
    k * b.clean θ m c j ≤ 2 * rk (Y ⊓ T) := by
  refine ((b.avg_clean θ vx vz cov j).mul k).le ((hy.inf ht).avg.mul 2) fun t => ?_
  unfold capstone
  linear_combination
    2 * (g.bank j).tri_area (h.cap.nonneg j j)
      ((h.intercept_le (hx t) j).trans (g.fits j)) (h.fits_age (hz t) j)

/-- Crude credit: storage through the bottom of the triangle. -/
lemma Center.crude_credit (h : Center b δ C Q θ) (g : Banks p r D C k b.d) (j)
    (hn : b.bonus j = 0)
    {x : Ω → ℝ} {T Y : M} (ht : R.Reads (fun t => b.capstone p r C θ j (x t)) T)
    (hY : Y ≤ R.left (r j (b.width j * Q)))
    (fill : ∀ a ∈ Icc 0 D, rk (Y ⊓ R.left (p a)) = k * b.center θ j * a) :
    k * b.crude θ Q j ≤ 2 * rk (Y ⊓ T) := by
  let a := b.intercept θ 0 j - b.d j j * (b.width j * Q)
  rw [show k * b.crude θ Q j = 2 * (k * b.center θ j * a) by unfold a crude; ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total a 0 with hn'|hp
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (g.bank j).k₀ (h.center_nonneg h.pos j)) hn').trans (rk_nonneg _)
  have ha : a ≤ D := (sub_le_self _ (mul_nonneg (h.cap.nonneg j j)
    (h.fits_one j).1)).trans ((h.intercept_zero_le j).trans (g.fits j))
  rw [← fill a ⟨hp,ha⟩]
  refine rk_mono (le_inf inf_le_left ((inf_le_inf hY le_rfl).trans ?_))
  rw [← R.left_inf]
  refine ((R.reads_left _).le_iff ht).mpr (.of_forall fun t => ?_)
  change _ ≤ Bank.tri _ _ _ _ (b.intercept θ (x t) j)
  rw [intercept_eq, hn, zero_mul, add_zero]
  exact Bank.le_tri (h.fits_one j)

end marker

omit [CutOK M] in
/-- Lower bound on external rank deficit through charged triangles. -/
lemma deficit {T Y : J → M} {m ε : ℝ}
    (energy : rk (⨆ j, T j) ≤ k/2 * ∑ j, b.cost θ V j)
    (credit : ∀ j, k * b.need θ m ε j ≤ 2 * rk (Y j ⊓ T j) - k * b.cost θ V j) :
    k * ∑ j, b.need θ m ε j ≤ 2 * ((∑ j, rk (Y j)) - rk (⨆ j, Y j)) := by
  classical
  have h := marginal_le T Y (fun j => gap (Y j) (T j)) fun j => by
    exact single_le_sum (f := fun j => gap (Y j) (T j)) (fun _ _ => gap_nonneg ..)
      (mem_filter.mpr ⟨Finset.mem_univ j,rfl⟩)
  simp only [gap, sum_sub_distrib] at h
  rw [mul_sum]
  apply (sum_le_sum fun j _ => credit j).trans
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  linear_combination 2 * h + 2 * energy

end Book

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
