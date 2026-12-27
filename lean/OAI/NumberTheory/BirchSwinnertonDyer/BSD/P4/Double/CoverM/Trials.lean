module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Tag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Glaze
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len

/-! Error via exact lengths and the three trials. -/


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 BSD.Bound Log Real

section
variable {C : Type*} [Category* C] [Abelian C]
open scoped ENNReal

/-- Assertion of finite length exactly equal to a given real. -/
structure Measured (L : Len C ℝ≥0∞) (X : C) (x : ℝ) : Prop where
  finite : L X ≠ ∞
  value : (L X).toReal = x

namespace Measured
variable {L : Len C ℝ≥0∞} {X Y Z : C} {x y z : ℝ}

theorem eq (h : Measured L X x) : L X = ENNReal.ofReal x := by
  rw [← h.value, ENNReal.ofReal_toReal h.finite]

theorem third {i : X ⟶ Y} {p : Y ⟶ Z} (hx : Measured L X x) (hy : Measured L Y y)
    (h : IsSES i p) : Measured L Z (y-x) := by
  have := h.epi
  have hz : L Z ≠ ∞ := ((L.len_le_of_epi p).trans_lt (lt_top_iff_ne_top.mpr hy.finite)).ne
  refine ⟨hz, ?_⟩
  have e : L Y = L X + L Z := L.len_shortExact h.shortExact
  rw [← hx.value, ← hy.value, e, ENNReal.toReal_add hx.finite hz, add_sub_cancel_left]

end Measured
end

variable {α : Type} {R : Realization} [R.World] {N : Model R} {b : Budget α}
variable {P : Stage N} {B : α → AxBlock ℝ Ax}

namespace Stage.Pilot
variable (L : P.Pilot b B)

/-- Horizontal contribution divided by the x scale. -/
def wedges (g : Recipe) (t : Topping) (i : α) : ℝ :=
  L.width t i + g.size P.seed

lemma one_d (s g a) : Fintype.card (L.payload s g a).ι = 1 := by
  cases g <;> rfl

end Stage.Pilot

namespace Tray
open Stage.Pilot
variable {L : P.Pilot b B} (T : Tray L)

section
variable (s : Sonde R b B)

def normFactor : ℝ := (if s.sense.n = 0 then 0 else 1) / R.b^2

lemma tilt (t j) : (T.tone s t).twist.width j = (T.wire t).width j s.i := by
  change (SBase.ofOrd s.p ((T.wire t).eval s.i)).width j = _
  rw [← Twist.width_eval]
  simp [Twist.width_def]

def stain (t : Topping) : ℝ := rrEnergy ((T.tone s t).twist.seam z x)

lemma before (g t a) : Measured s.sense.len (T.Bun g t a none s)
    (normFactor s * (((T.wire t).width z s.i + exp (L.endpt a s.i)) *
      (L.wedges g t s.i * exp (L.c s.i)) - T.stain s t)) := by
  have c : Concentrated (L.plain s g a none) (T.tone s t) :=
    ((L.slot g a none).test s).conc (T.concentrated g t a none)
  refine ⟨s.sense.len_sections_finite _ _, (s.sense.len_sections_of_concentrated
    (L.payload s g a) c).trans ?_⟩
  have h : Sense.Pruning (p := s.p) [] {z,x} 1 := by
    rw [show ({z,x} : Finset Ax) = Finset.univ by decide]
    exact .nil
  refine ((s.sense.eye_quoted_ite _).rr_pair ne_zx h _).trans ?_
  rw [L.one_d, Nat.cast_one, mul_one, mul_one, show Fintype.card Ax = 2 by decide,
    show (T.tone s t).leg = 0 from rfl, WW.bias_zero, T.tilt, T.tilt, T.wire_x]
  simp [payload, L.margin, plus, wedges, stain, normFactor, add_mul]

def unitLoss (L : P.Pilot b B) (s : Sonde R b B) : ℝ :=
  normFactor s * exp (L.c s.i) * (L.tip.r s.i - L.tip.l s.i)

lemma measured (g t) : Measured s.sense.len (T.Tag g t none s)
    (unitLoss L s * L.wedges g t s.i) := by
  convert (T.before s g t false).third (T.before s g t true) (T.seq s g t none) using 1
  rw [unitLoss, endpt, endpt, L.tip.exp_hi, L.tip.exp_lo]
  ring

variable {g g' : Recipe} {t : Topping}
variable {i : T.Tag g t none ⟶ T.Tag g' .dry none}

lemma deficit [Mono (i s)] : Measured s.sense.len (cokernel (i s))
    (unitLoss L s * (L.wedges g' .dry s.i - L.wedges g t s.i)) := by
  rw [mul_sub]
  exact (T.measured s g t).third (T.measured s g' .dry) (.cokernel _)

lemma ratio {d : ℝ} (h : d ≤ 100 * (L.τ s.i).ε) :
    unitLoss L s * d ≤ L.tip.error L.c.val s.i := by
  have hz := sub_pos.mpr (L.tip.lr s.i)
  rw [unitLoss, normFactor]
  split
  · simpa using (L.tip.error_pos L.c.val s.i).le
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by
    rw [Stage.Tip.error, show (L.τ s.i).ε = δ (L.tip.n s.i) from rfl]
    ring)

/-- Rank estimate for errors vanishing on the seam approximation. -/
lemma loss (m : (T.tagRig g t none).LSM (T.tagRig g' .dry none) i)
    (h : L.wedges g' .dry s.i - L.wedges g t s.i ≤ 100 * (L.τ s.i).ε)
    {V : Seen R b B} {e : T.Tag g' .dry none ⟶ V} (k : i ≫ e = 0) :
    s.sense.len.rk (e s) ≤ ENNReal.ofReal (L.tip.error L.c.val s.i) := by
  have := m.split
  have : Mono (i s) := (Pi.mono_iff i).mp inferInstance s
  have hz : i s ≫ e s = 0 := congrFun k s
  rw [← cokernel.π_desc _ _ hz]
  exact (s.sense.len.rk_comp_le_right ..).trans <|
    (s.sense.len.rk_le_len_source ..).trans <|
      (T.deficit s).eq.trans_le <| ENNReal.ofReal_le_ofReal (ratio s h)

lemma small_pair :
    L.wedges .y .dry s.i - L.wedges .tiny .pair s.i ≤ 100 * (L.τ s.i).ε := by
  simp [wedges, width, Topping.dry_zero, Recipe.size, Recipe.bake, Slice.size]
  linarith [(Topping.pair_wide P.seed (L.τ s.i)).1, (L.τ s.i).pos]

lemma small_fork :
    L.wedges .e .dry s.i - L.wedges .a .ij s.i ≤ 100 * (L.τ s.i).ε := by
  simp [wedges, width, Topping.dry_zero, Recipe.size, Recipe.bake, Slice.size]
  linarith [(Topping.ij_wide P.seed (L.τ s.i)).1, (L.τ s.i).pos]

end

lemma shortExact :
    (T.tagRig .y .dry none).LSE (T.tagRig .y .dry (some P.short)) (T.read .y .dry P.short) := by
  rw [show Recipe.y = Glide.y.hi from rfl]
  refine Rig.LSE.of_comp ?_ (T.lsm_cheap .y (L.start .pair)).lift (T.lift_read ..)
  rw [T.read_cheap]
  exact (T.lse_read Glide.y.lo _ (r := P.short) L.short).comp
    (T.link_cheap .y (L.start .pair) P.short).lse

public lemma short :
    ∃ f, (T.tagRig .y .dry (some P.short)).Lift (T.tagRig .y .dry none) f ∧
      ∀ s : Sonde R b B, s.sense.len.rk ((𝟙 (T.Tag .y .dry (some P.short)) -
        f ≫ T.read .y .dry P.short) s) ≤
        ENNReal.ofReal (L.tip.error L.c.val s.i) := by
  obtain ⟨f,h,e⟩ := T.shortExact.exists_sec
  exact ⟨f,h, fun s => by rw [e, sub_self, Pi.zero_apply, Len.rk_zero]; exact zero_le⟩

public lemma mid :
    ∃ f, (T.tagRig .y .dry (some P.mid)).Lift (T.tagRig .y .dry none) f ∧
      ∀ s : Sonde R b B, s.sense.len.rk ((𝟙 (T.Tag .y .dry none) -
        T.read .y .dry P.mid ≫ f) s) ≤
        ENNReal.ofReal (L.tip.error L.c.val s.i) := by
  rw [show Recipe.y = Glide.y.hi from rfl]
  have w := T.lsm_cheap .y (L.start .pair)
  obtain ⟨g,h,e⟩ := ((T.lsm_read Glide.y.lo _ (r := P.mid) L.mid).comp
    (T.link_cheap .y (L.start .pair) _).lsm).exists_ret
  refine ⟨_, h.comp w.lift, fun s => T.loss s w (small_pair s) ?_⟩
  rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc]
  rw [T.read_cheap, ← Category.assoc, e, Category.id_comp, sub_self]

public lemma comparator (p : T.Tag .e .dry none ⟶ T.Tag .c .dry none)
    (h : (T.tagRig .c .dry none).Lift (T.tagRig .c .dry none) (T.ce ≫ p))
    (k : ∀ s, QSlot.inc (Γ (L.tagged s .e none)) (L.leg s .i) (T.tone s .dry) ≫ p s = 0) :
    ∃ f, (T.tagRig .e .dry none).Lift (T.tagRig .c .dry none) f ∧
      ∀ s : Sonde R b B, s.sense.len.rk ((p - f) s) ≤
        ENNReal.ofReal (L.tip.error L.c.val s.i) := by
  obtain ⟨r,g,e⟩ := T.lsm_β.exists_ret
  refine ⟨_, g.comp (T.β_lift p h k), fun s => T.loss s T.lsm_β (small_fork s) ?_⟩
  rw [Preadditive.comp_sub, ← Category.assoc, e, Category.id_comp, sub_self]

end Tray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
