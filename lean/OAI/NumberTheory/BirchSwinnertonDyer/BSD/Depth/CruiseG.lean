module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Ticks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Altitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Flexible depth budgets
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol

variable {I J : Type*}

/-- Like `Cruise` but allowing budget g times basic. -/
structure CruiseG (v low high g : I → ℝ) (l : I → Label) : Prop where
  a : ∀ i, (l i).a = low i
  b : ∀ i, (l i).b = high i
  one : ∀ i, 1 ≤ g i
  budget : ExpLin v fun i => (l i).K / g i

namespace CruiseG
variable {u v w a b a' b' g : I → ℝ} {l m : I → Label}

lemma of_cruise (h : Cruise v a b l) (hg : ∀ i, 1 ≤ g i) :
    CruiseG v a b g l := by
  refine ⟨h.a, h.b, hg, h.budget.of_le' ?_⟩
  intro i
  rw [abs_of_pos (div_pos (l i).pos (zero_lt_one.trans_le (hg i)))]
  exact div_le_self (l i).pos.le (hg i)

lemma ab (h : CruiseG v a b g l) (i : I) : a i ≤ b i := by
  rw [← h.a, ← h.b]; exact (l i).ab

lemma pos (h : CruiseG v a b g l) (i : I) : 0 < g i := zero_lt_one.trans_le (h.one i)

lemma reindex (h : CruiseG v a b g l) (f : J → I) :
    CruiseG (v ∘ f) (a ∘ f) (b ∘ f) (g ∘ f) (l ∘ f) :=
  ⟨fun _ => h.a _, fun _ => h.b _, fun _ => h.one _, h.budget.comp f⟩

lemma mono (h : CruiseG v a b g l) (hv : Lin w v) :
    CruiseG w a b g l :=
  ⟨h.a, h.b, h.one, h.budget.mono hv⟩

lemma congr (h : CruiseG v a b g l)
    (ha : ∀ i, a i = a' i) (hb : ∀ i, b i = b' i) :
    CruiseG v a' b' g l :=
  funext ha ▸ funext hb ▸ h

lemma sup (h : CruiseG v a b g l) (k : CruiseG v a b g m) :
    CruiseG v a b g (fun i => l i ⊔ m i) where
  a i := by simp [h.a, k.a]
  b i := by simp [h.b, k.b]
  one := h.one
  budget := (h.budget.max k.budget).congr fun i =>
    max_div_div_right (h.pos i).le _ _

lemma mul (h : CruiseG v a b g l) (k : CruiseG v a' b' g m)
    (ha : ExpLin v fun i => Real.exp (-a i)) :
    CruiseG v (fun i => a i + a' i) (fun i => b i + b' i) g (fun i => l i * m i) where
  a i := by simp [h.a, k.a]
  b i := by simp [h.b, k.b]
  one := h.one
  budget := (h.budget.max (ha.mul k.budget)).congr fun i => by
    rw [Label.mul_K, h.a, ← mul_div_assoc, max_div_div_right (h.pos i).le]

lemma mul_cruise (h : CruiseG v a b g l) (k : Cruise v a' b' m)
    (ha : ExpLin v fun i => Real.exp (-a i)) :
    CruiseG v (fun i => a i + a' i) (fun i => b i + b' i) g (fun i => l i * m i) :=
  h.mul (of_cruise k h.one) ha

def envelope (v : I → ℝ) (hab : ∀ i, a i ≤ b i) (hg : ∀ i, 1 ≤ g i)
    (c : ℝ) (i : I) : Label :=
  ⟨a i, b i, g i * Real.exp (c*(1 + |v i|)), hab i,
    mul_pos (zero_lt_one.trans_le (hg i)) (Real.exp_pos _)⟩

lemma envelope_cruise (v : I → ℝ) (hab : ∀ i, a i ≤ b i) (hg : ∀ i, 1 ≤ g i) (c : ℝ) :
    CruiseG v a b g (envelope v hab hg c) where
  a _ := rfl
  b _ := rfl
  one := hg
  budget := (Cruise.envelope_cruise v hab c).budget.congr fun i =>
    (mul_div_cancel_left₀ _ (zero_lt_one.trans_le (hg i)).ne').symm

lemma envelope_regular (ha : Poly w a) (hb : Poly w b)
    (hv : Poly w v) (hg : Moderate w g)
    (hab : ∀ i, a i ≤ b i) (hone : ∀ i, 1 ≤ g i) (c : ℝ) :
    Regular w (envelope v hab hone c) where
  a := ha
  b := hb
  logK := by
    have := (Cruise.envelope_regular ha hb hv hab c).logK
    have log : Poly w fun i => Real.log (g i) := by
      refine Poly.of_le' hg fun i => ?_
      rw [abs_of_nonneg (Real.log_nonneg (hone i))]
      exact Real.log_le_log (zero_lt_one.trans_le (hone i))
        ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
    refine (log.add this).congr fun i => ?_
    exact (Real.log_mul (zero_lt_one.trans_le (hone i)).ne' (Real.exp_pos _).ne').symm

lemma le_envelope (h : CruiseG v a b g l) :
    ∃ c, 0 ≤ c ∧ ∀ i, l i ≤ envelope v h.ab h.one c i := by
  obtain ⟨c, hc, hK⟩ := h.budget.bound
  exact ⟨c, hc, fun i => ⟨(h.a i).ge, (h.b i).le,
    (div_le_iff₀' (h.pos i)).mp ((le_abs_self _).trans (hK i))⟩⟩

lemma widen (h : CruiseG v a b g l) (hr : Regular w l)
    (ha : Poly w a') (hb : Poly w b')
    (ha' : ∀ i, a' i ≤ a i) (hb' : ∀ i, b i ≤ b' i) :
    ∃ m, CruiseG v a' b' g m ∧ Regular w m ∧ ∀ i, l i ≤ m i := by
  let m i : Label := ⟨a' i, b' i, (l i).K, (ha' i).trans ((h.ab i).trans (hb' i)), (l i).pos⟩
  exact ⟨m, ⟨fun _ => rfl, fun _ => rfl, h.one, h.budget⟩, ⟨ha, hb, hr.logK⟩,
    fun i => ⟨(ha' i).trans (h.a i).ge, (h.b i).le.trans (hb' i), le_rfl⟩⟩

end CruiseG

/-! ## Changing viewpoint -/

/-- Choose the size parameter, budget stretch g, and center z. -/
structure WaveView (u v w g : I → ℝ) (z : I → ℂ) : Prop where
  size : Poly w u
  geometry : Poly w v
  one : ∀ i, 1 ≤ g i
  gain : Moderate w g
  height : Moderate w (fun i => slopeHeight (z i))

lemma WaveView.reindex {u v w g : I → ℝ} {z : I → ℂ}
    (h : WaveView u v w g z) (f : J → I) :
    WaveView (u ∘ f) (v ∘ f) (w ∘ f) (g ∘ f) (z ∘ f) :=
  ⟨h.size.comp f, h.geometry.comp f, fun _ => h.one _, h.gain.comp f, h.height.comp f⟩

/-- Type shift and extra price. -/
def wavePrice (a b η g : ℝ) (z : ℂ) :=
  typeShift a b z + η * slopeHeight z / g

lemma wavePrice_add {a b a' b' : ℝ} (h : a ≤ b) (k : a' ≤ b') (η η' g : ℝ) (z : ℂ) :
    wavePrice (a + a') (b + b') (η + η') g z =
      wavePrice a b η g z + wavePrice a' b' η' g z := by
  unfold wavePrice
  rcases le_total 0 z.re with hz|hz
  · rw [typeShift_of_nonneg (add_le_add h k) hz, typeShift_of_nonneg h hz, typeShift_of_nonneg k hz]
    ring
  · rw [typeShift_of_nonpos (add_le_add h k) hz, typeShift_of_nonpos h hz, typeShift_of_nonpos k hz]
    ring

lemma wavePrice_mono {a b a' b' η η' g : ℝ} (h : a ≤ b) (ha : a' ≤ a) (hb : b ≤ b')
    (hη : η ≤ η') (hg : 0 < g) (z : ℂ) :
    wavePrice a b η g z ≤ wavePrice a' b' η' g z := by
  have := one_le_slopeHeight z
  unfold wavePrice
  refine add_le_add (typeShift_le h ?_) ?_
  · exact fun _ ht => le_typeShift ⟨ha.trans ht.1, ht.2.trans hb⟩ z
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hη (by linarith)) hg.le

universe k

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [Linear ℂ C]
  {ι : Type k} {X Y : ι → DSeq (Formal C)}

/-- Path estimate including sharp pricing when re-centered. -/
structure Wavelet (u v a b : ι → ℝ) (η : ℝ) (F : ∀ i, Mat (X i) (Y i)) : Prop where
  ticks : Ticks u v a b F
  view {ι' : Type k} (f : ι' → ι) {w g : ι' → ℝ} {z : ι' → ℂ}
      (h : WaveView (u ∘ f) (v ∘ f) w g z) :
    ∃ l, CruiseG (v ∘ f) (a ∘ f) (b ∘ f) g l ∧
      PMWt w l (fun i => (a (f i), b (f i)))
        (fun i => wavePrice (a (f i)) (b (f i)) η (g i) (z i))
        (fun i => (F (f i)).center (z i) 1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
