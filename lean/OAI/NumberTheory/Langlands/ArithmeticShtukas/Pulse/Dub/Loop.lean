module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Patch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Deck

/-!
# Storage and chamber interfaces
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}

open _root_.MeasureTheory

/-- Upper certificate on probability space. -/
def Mean {Ω : Type} [MeasureSpace Ω] (F : Ω → ℝ) (c : ℝ) : Prop :=
  ∃ g : Ω → ℝ, Integrable g ∧ F ≤ᵐ[volume] g ∧ (∫ r, g r) ≤ c

/-- Arithmetic cut at a frequency (all rolls); `S` is the one-step scale,
`log S` center frequency. -/
structure Loop (B : Base) (Ω : Type) where
  V : B.R.Bundle
  S : ℝ
  line : ℝ → Ω → V.Cut

namespace Loop

variable {Ω : Type} [MeasureSpace Ω] (L : Loop B Ω) (D : Deck B E)

abbrev T := D.X.tensor L.V

def stash (b : Bar) (x : ℝ) (r : Ω) : (L.T D).Cut :=
  (D.slot (b.tile x (1 : E.G))).tensor (L.line x r)

structure Ground : Prop where
  neutral : L.V.Neutral
  rank : L.V.rank = 1
  pos : 0 < L.S

/-- At infinitely many remote frequencies the tape bill is at most `p`. -/
def Remote (b : Bar) (x : ℕ → ℝ) (r : Ω) (U : (L.T D).Cut) (p : ℝ) :=
  ∃ᶠ k in atTop, L.V.Rational (L.line (x k) r) ∧ gap (L.stash D b (x k) r) U ≤ p

/-- Storage deposit reaches far recordings at a low relative gap on average. -/
structure Vault (U : Ω → (L.T D).Cut) : Prop extends L.Ground where
  rat : ∀ᵐ r ∂volume, (L.T D).Rational (U r)
  rank_bound : Mean (fun r => rk (U r)) (D.w / 2 + 256)
  height : Mean (fun r => -(L.T D).rd (U r)) (100 * D.w * L.S)
  replay : ∃ d > 0, ∀ l : ℝ, 0 < l → l < d → ∃ A > 0, ∀ b : Bar, b.len = l → b.age < A →
    ∀ x : ℕ → ℝ, Tendsto x atTop atTop → ∃ F : Ω → ℝ, Mean F (b.mass E * (8 / D.w)) ∧
      ∀ᵐ r ∂volume, L.Remote D b x r (U r) (F r)

def test (f h : Profile E.G) (U : (L.T D).Cut)
    (a : ℝ) (v : FinPlace E) (q : (pl B v).Lat L.V) :=
  let z := (spec B v).strip (-a) a (L.T D)
  gap (z ((D.slot h).tensor ⊤) ⊓ (0 : (pl B v).Lat D.X).tensor q)
    (z (U ⊔ (D.slot f).tensor ⊤))

open Classical in
def rate (g : E.G) (p : ℝ) := if g = 1 then p else 0

def total (B : Base) {ι : Type} [Fintype ι] (v : ι → FinPlace E) :=
  ∑ i, (pl B (v i)).weight

/-- Local chamber comparison, available for each needed patch width.
First choose sites and remote sequences; then at any roll,
if all sites are reachable, produce a cheap patch.
`Y x r` is the scaled regret at relative pitch `x`. -/
def Loopback (Y : ℝ → Ω → ℝ) (g : E.G) (x : ℝ) (b : Bar) (f : Profile E.G) :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → FinPlace E) (seq : ι → ℕ → ℝ),
    0 < total B v ∧
    (Pairwise fun i j => (pl B (v i)).Coprime (pl B (v j))) ∧
    (∀ i, Tendsto (seq i) atTop atTop) ∧
    ∀ (r : Ω) {a : ℝ}, 0 < a → D.w * L.S ≤ total B v * a →
      ∀ (U : (L.T D).Cut), (L.T D).Rational U →
      ∀ (p : ι → ℝ), (∀ i, L.Remote D b (seq i) r U (p i)) →
      ∀ ε > 0,
      ∃ q : ∀ i, (pl B (v i)).Lat L.V,
        (∀ i, (pl B (v i)).scalarLat L.V (-a) ≤ q i) ∧
        (∀ i, q i ≤ (pl B (v i)).scalarLat L.V a) ∧
        (L.V.patch (fun i => pl B (v i)) q Finset.univ).rep.put ⊥ ⊤ 0 ≤
          total B v * a / 2 + L.S - rate g (Y x r) ∧
        ∀ i, L.test D f (f + b.tile (log L.S+x) g) U a (v i) (q i) ≤
          2 * a * (p i + ε)

structure Reply (Y : ℝ → Ω → ℝ) : Prop where
  cont : Continuous fun x => ∫ r, Y x r
  nn : ∀ x r, 0 ≤ Y x r
  integrable : ∀ x, Integrable (Y x)
  chamber : ∃ d > 0, ∀ (g : E.G) (x : ℝ) (b : Bar), b.len < d → b.mass E < 1/2 →
    ∀ (f : Profile E.G), f.Step →
      (f + b.tile (log L.S+x) g).mass ≤ D.w-1 → L.Loopback D Y g x b f

end Loop

def LoopAPI (B : Base) (E : GField) :=
  ∃ K > 0, ∀ {D : Deck B E}, D.Sound → 1024 ≤ D.w →
    ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
      {L : Loop B Ω} {Y U}, L.Reply D Y → L.Vault D U →
      ∫ x : unitInterval, ∫ r, Y x r ≤ K * L.S

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Mean estimates
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}

open _root_.MeasureTheory
variable {Ω : Type} [MeasureSpace Ω]

namespace Mean
variable {F G : Ω → ℝ} {a b : ℝ}

lemma integral (h : Integrable F) : Mean F (∫ r, F r) :=
  ⟨F,h,Eventually.of_forall fun _ => le_rfl,le_rfl⟩

lemma trans (h : Mean F a) (le : a ≤ b) : Mean F b := by
  obtain ⟨f,i,s,u⟩ := h
  exact ⟨f,i,s,u.trans le⟩

lemma mono (h : Mean F a) (le : G ≤ᵐ[volume] F) : Mean G a := by
  obtain ⟨f,i,s,u⟩ := h
  exact ⟨f,i,le.trans s,u⟩

lemma add (h : Mean F a) (k : Mean G b) :
    Mean (fun r => F r + G r) (a+b) := by
  obtain ⟨f,i,s,u⟩ := h
  obtain ⟨g,j,t,v⟩ := k
  refine ⟨_,i.add j,(s.and t).mono fun _ h => add_le_add h.1 h.2,?_⟩
  rw [integral_add' i j]
  exact add_le_add u v

lemma mul (h : Mean F a) (hb : 0 ≤ b) :
    Mean (fun r => b * F r) (b*a) := by
  obtain ⟨f,i,s,u⟩ := h
  refine ⟨_,i.const_mul b,s.mono fun r le => mul_le_mul_of_nonneg_left le hb,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left u hb

lemma sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} {z : ι → ℝ}
    (h : ∀ i ∈ s, Mean (f i) (z i)) :
    Mean (fun r => ∑ i ∈ s, f i r) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change Mean (0 : Ω → ℝ) 0
    simpa using integral (integrable_zero Ω ℝ volume)
  | insert i s n ih =>
    simp only [Finset.sum_insert n]
    exact (h i (by simp)).add (ih fun j m => h j (by simp [m]))

variable [IsProbabilityMeasure (volume : Measure Ω)]

lemma const (a : ℝ) : Mean (fun _ : Ω => a) a := by
  simpa using integral (integrable_const (μ := (volume : Measure Ω)) a)

lemma upper (h : ∀ᵐ r ∂volume, F r ≤ a) : Mean F a := (const a).mono h

lemma lower (h : Mean F a) (le : ∀ᵐ r ∂volume, b ≤ F r) : b ≤ a := by
  obtain ⟨f,i,s,u⟩ := h
  refine le_trans ?_ u
  simpa using integral_mono_ae (integrable_const b) i (EventuallyLE.trans le s)

omit [IsProbabilityMeasure (volume : Measure Ω)] in
lemma enn {f : Ω → ENNReal} (ha : 0 ≤ a) (m : AEMeasurable f volume)
    (b : ∫⁻ r, f r ≤ ENNReal.ofReal a) :
    Mean (fun r => (f r).toReal) a ∧ ∀ᵐ r ∂volume, f r < ⊤ := by
  have fin := (b.trans_lt ENNReal.ofReal_lt_top).ne
  have ae := ae_lt_top' m fin
  refine ⟨(integral (integrable_toReal_of_lintegral_ne_top m fin)).trans ?_,ae⟩
  rw [integral_toReal m ae]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top b).trans (ENNReal.toReal_ofReal ha).le

lemma fatou {f : ℕ → Ω → ℝ}
    (h : ∀ n, Mean (f n) a) (nn : ∀ n, 0 ≤ᵐ[volume] f n)
    {ε : ℝ} (he : 0 < ε) :
    ∃ F, Mean F (a+ε) ∧ ∀ᵐ r ∂volume, ∃ᶠ n in atTop, f n r ≤ F r := by
  have rep (n : ℕ) : ∃ g : Ω → ENNReal, Measurable g ∧
      (∀ᵐ r ∂volume, ENNReal.ofReal (f n r) ≤ g r) ∧ (∫⁻ r, g r) ≤ ENNReal.ofReal a := by
    obtain ⟨z,i,s,b⟩ := h n
    have v := i.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    refine ⟨_,v.measurable_mk,?_,?_⟩
    · filter_upwards [v.ae_eq_mk,s] with r eq le
      exact (ENNReal.ofReal_le_ofReal le).trans eq.le
    · rw [← lintegral_congr_ae v.ae_eq_mk,
          ← ofReal_integral_eq_lintegral_ofReal i ((nn n).trans s)]
      exact ENNReal.ofReal_le_ofReal b
  choose g m s b using rep
  let z (r : Ω) := liminf (fun n => g n r) atTop
  have bound : ∫⁻ r, z r ≤ ENNReal.ofReal a := by
    apply (lintegral_liminf_le m).trans
    refine liminf_le_of_le (by isBoundedDefault) fun t ht => ?_
    obtain ⟨n,le⟩ := ht.exists
    exact le.trans (b n)
  obtain ⟨p,ae⟩ := enn ((h 0).lower (nn 0)) (Measurable.liminf m).aemeasurable bound
  refine ⟨_,p.add (const ε),?_⟩
  filter_upwards [ae,ae_all_iff.mpr s] with r hr sr
  have lt : z r < ENNReal.ofReal ((z r).toReal+ε) := by
    rwa [← ENNReal.toReal_lt_toReal hr.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity),lt_add_iff_pos_right]
  exact (frequently_lt_of_liminf_lt (by isBoundedDefault) lt).mono fun n hn =>
    le_of_not_gt fun gt => (lt_of_le_of_lt (sr n) hn).not_ge (ENNReal.ofReal_le_ofReal gt.le)

end Mean

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
