module

public import OAI.NumberTheory.Langlands.BlochKato.SR.DuetTorch.Torch
public import OAI.NumberTheory.Langlands.BlochKato.SR.KickDefs
import OAI.NumberTheory.Langlands.BlochKato.HS.TraceBasic

/-!
# Sensor output bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open HS Lab EN _root_.MeasureTheory Filter
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes} {A : Lab finiteKit} {E : Engine B}

section
variable {X H : Type} [MetricSpace X] [CAT0 X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : DegreePair X} {W : X → H} {χ α β M r w : ℝ}

private lemma cone {A B C F g e : ℝ} (h₁ : 0 ≤ F) (h₂ : e ≤ F)
    (h₃ : C^2 ≤ 4*e*(F/(α*β))) (h₄ : B^2 ≤ w*(M*r))
    (h₅ : |A| ≤ C*B) (ha : 0 < α) (hb : 0 < β)
    (hm : 0 < M) (hr : 0 < r) (hw : 1/4 ≤ w)
    (hg : g = 4 * Real.sqrt (r / (M * α * β))) :
    |A| ≤ w * M * (g * F) := by
  have wp : 0 < w := lt_of_lt_of_le (by norm_num) hw
  subst g
  refine h₅.trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow]
  have e₃ : C^2 ≤ 4*F*(F/(α*β)) := h₃.trans (by gcongr)
  refine (mul_le_mul e₃ h₄ (sq_nonneg _) (by positivity)).trans ?_
  rw [mul_pow,mul_pow (4 * _),mul_pow (4:ℝ),Real.sq_sqrt (by positivity)]
  have : w ≤ 4 * w^2 := by nlinarith
  calc
    _ ≤ 4*F*(F/(α*β)) * (4*w^2*(M*r)) := by gcongr
    _ = _ := by field_simp

private lemma around (h : Trace D W χ) (ha : 0 < α) (hb : 0 < β)
    (hm : 0 < M) (hr : 0 < r) (hw : 1/4 ≤ w)
    {u : H} (hu : ‖u‖^2 ≤ w*(M*r)) (x) {y} (hy : y ∈ D.dom) :
    |⟪W y,u⟫ - ⟪W (joint D α β x),u⟫| ≤
      w * M * (4 * Real.sqrt (r / (M * α * β)) * fee D χ α β x y) := by
  have he : miss D α β x y ≤ fee D χ α β x y :=
    le_add_of_nonneg_right (sub_nonneg.mpr (h.reserve ha hb x))
  have eq : fee D χ α β x y / (α*β) = above D χ α β x + miss D α β x y / (α*β) := by
    unfold above miss fee
    field_simp; ring
  rw [← inner_sub_left]
  refine cone ((miss_nonneg α β x hy).trans he) he ?_ hu
    (abs_real_inner_le_norm _ _) ha hb hm hr hw rfl
  rw [← dist_eq_norm,eq]
  exact h.stable ha hb x hy

end

namespace DuetTorch
variable (t : DuetTorch B p)

/-- Normalized sensor integral. -/
def mic (m f : PhasePair G p → ℝ) :=
  (∫ z, f z * m z ∂legMeasure G p) / t.mass

/-- Dark plus discrepancy (after event microphone). -/
def wave (E : Engine B) (m : PhasePair G p → ℝ) (x : State E.X A) (f : PhasePair G p → ℝ) :=
  t.mic m (E.dark p t.r x) + t.mic m f

/-- One cell of this plan reads out the specified discrepancy. -/
structure Hears (P : Plan E.remote A) {Y : Type} (x : Y → State E.X A)
    (f : Y → PhasePair G p → ℝ) : Prop where
  valid : P.Valid
  event : ∃ k, 1/4 ≤ P.both.w k ∧
    ∃ a, (t.bend a).Valid E.X.rate (P.cell k).s ∧
      ∀ y, ∀ z ∈ t.event, E.discrepancy (P.cell k).s (t.bend a) (x y) t.slot z = f y z

variable {t} {P : Plan E.remote A} {m : PhasePair G p → ℝ}

lemma Filtered.wave (h : t.Filtered m) (e : E.Energy)
    (v : P.Valid) (k : P.both)
    (x) (hx : x ∈ (E.free A).dom) (a : PhasePair G p → Tone A)
    (f : PhasePair G p → ℝ)
    (eq : ∀ z ∈ t.event, E.discrepancy (P.cell k).s (t.bend a) x t.slot z = f z) :
    E.background (t.sound k m) x + E.signal P (t.light k a) (t.sound k m) x =
      P.both.w k * t.mass * t.wave E m x f := by
  rw [Engine.background,Engine.signal, ← e.spectral v.rel hx (h.valid k a).test,
    show (t.sound k m).f = 0 from rfl,map_zero,inner_zero_right,inner_zero_right,
    zero_add,zero_add,sound_read,sound_read]
  simp only [burst]
  have e₁ :
      (∫ z, E.discrepancy (P.cell k).s (t.bend a) x t.slot z * m z ∂legMeasure G p) =
        ∫ z, f z * m z ∂legMeasure G p := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : z ∈ t.event
    · rw [eq z hz]
    · rw [h.off _ hz,mul_zero,mul_zero]
  rw [e₁,DuetTorch.wave,mic,mic, ← add_div,mul_assoc,mul_div_cancel₀ _ (show t.mass ≠ 0 from t.pos.ne'),
    mul_add]

lemma Hears.echo {Y : Type} {seat : Y → State E.X A} {f} (w : t.Hears P seat f)
    (e : E.Energy) (h : t.Filtered m) {χ α β} (hp : χ ≤ E.cost P) (ha : 0 < α) (hb : 0 < β)
    {y z} (hy : seat y ∈ (E.free A).dom) (hz : seat z ∈ (E.free A).dom)
    (x) :
    |t.wave E m (seat y) (f y) - t.wave E m (seat z) (f z)| ≤
      4 * Real.sqrt (t.r / (t.mass * α * β)) *
        (fee (E.obj P) χ α β x (seat y) + fee (E.obj P) χ α β x (seat z)) := by
  obtain ⟨k,hw,a,v,r⟩ := w.event
  obtain ⟨H,g,i,W,tr,l⟩ := e.field P w.valid (t.light k a) (t.allows _ _ v)
  rw [Engine.net,DuetTorch.bill,zero_div,sub_zero] at tr
  obtain ⟨u,hu,eq⟩ := l (t.sound k m) (h.valid k a)
  have bnd {y}  := around (tr.mono hp) ha hb (show 0 < t.mass from t.pos) t.hr hw
    (hu.trans (h.charge k)) x (y := y)
  have hp' : 0 < P.both.w k * t.mass := mul_pos (lt_of_lt_of_le (by norm_num) hw) t.pos
  apply le_of_mul_le_mul_left _ hp'
  rw [← abs_of_pos hp', ← abs_mul,abs_of_pos hp', mul_sub,
    ← h.wave e w.valid k _ hy a _ (r y), ← h.wave e w.valid k _ hz a _ (r z),
    ← eq _ hy, ← eq _ hz,mul_add _ (fee _ _ _ _ _ _),mul_add]
  refine (abs_sub_le _ _ _).trans (add_le_add (bnd hy) ?_)
  rw [abs_sub_comm]; exact bnd hz

end DuetTorch
end OAI.NumberTheory.Langlands.BlochKato.SR
