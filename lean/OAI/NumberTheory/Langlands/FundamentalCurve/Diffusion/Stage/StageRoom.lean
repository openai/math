module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.StageTilt
public import OAI.NumberTheory.Langlands.Profile.Weight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import Mathlib.Order.Sublattice

/-!
# Building a room from packets

Rational cuts on pair of tapes; price by negative degree less a penalty
times codimension. Slicing potential at height `u`: price of part under
passive `k u`, plus a missing-rank correction and minus moment drift.
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open TimeGroup ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}
variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

namespace Stage

/-- Rational cut lattice. -/
def sub (C : R.Bundle) : Sublattice C.Cut where
  carrier := {X | C.Rational X}
  supClosed' := fun _ hx _ hy => Bundle.Rational.sup hx hy
  infClosed' := fun _ hx _ hy => Bundle.Rational.inf hx hy

variable {E : Profile G → ℝ≥0∞} {w m : ℝ} {C : R.Bundle}
variable (S : Stage E w m C)

local notation "T" => Bundle.tensor C C

theorem rational {a} (h : Fits w a) : C.Rational (S.k a) := by
  rw [← Bundle.d_ne_bot, S.degree h]
  exact EReal.coe_ne_bot _

theorem rjet {g f} (hg : Fits w g) (hf : Fits w f) : (T).Rational (S.jet g f) := by
  rw [← Bundle.d_ne_bot, S.jet_d hg hf]
  exact EReal.coe_ne_bot _

/-- Unused outside smooth broad pairs. -/
def jetCut (g f : Profile G) : sub (T) := by
  classical
  exact if h : (T).Rational (S.jet g f) then ⟨_, h⟩ else ⟨⊤,(T).rational_top⟩

theorem jetCut_eq {g f} (hg : Fits w g) (hf : Fits w f) :
    (S.jetCut g f).val = S.jet g f := by
  simp [jetCut, S.rjet hg hf]

def price (w m : ℝ) (n : ℕ) (X : (T).Cut) : ℝ :=
  -(value (T) n X) / m^2 - n*w^2

def pot (i : Axis) (n : ℕ) (X : (T).Cut) (u : Profile G) : ℝ :=
  price w m n (X ⊓ i.cyl (S.k u)) + n*w*u.mass - w^2*u.moment

theorem jet_price {g f} (hg : Fits w g) (hf : Fits w f) (n : ℕ) :
    price w m n (S.jetCut g f).val =
      f.mass * (charge E w g - n*g.mass) + g.moment*charge E w f := by
  rw [S.jetCut_eq hg hf, price, value, S.jet_rk hg hf, S.jet_d hg hf, EReal.toReal_coe]
  have := S.mw
  field_simp
  ring

variable [Ambient R]

def reg (n : ℕ) (a : Profile G) : ℝ :=
  -(C.degree.reg n (S.k a)) / m

theorem reg_dense {a : Profile G} (h : a.mass < w) (r : ℝ) (hr : ENNReal.ofReal r < E a) :
    ∃ n, r < S.reg n a := by
  have td := (C.degree.tendsto_reg (S.k a)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := (td.eventually (gt_mem_nhds (S.lower h r hr))).exists
  refine ⟨n, (lt_div_iff₀' S.mw).mpr ?_⟩
  have e : C.degree.reg n (S.k a) < -(m*r) := EReal.coe_lt_coe_iff.mp hn
  linarith

theorem reg_nonneg (n : ℕ) (a) : 0 ≤ S.reg n a := by
  refine div_nonneg (neg_nonneg.mpr ((C.degree.reg_le_iff (by positivity : 0 ≤ (n:ℝ))
    _ _).mpr ?_)) S.mw.le
  intro y
  apply (S.neutral.nonpos y).trans
  rw [zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  exact mul_nonneg (by positivity) (rdist_nonneg ..)

theorem pot_bound {b} (hb : Fits w b) {i : Axis} {X}
    (h : i.strip (S.k 0) (S.k b) ≤ X) (n : ℕ) :
    -(w^2*b.moment) ≤ S.pot i n X b := by
  let Y := i.cyl (S.k b)
  have d : ((T).d Y).toReal ≤ 0 := by
    rw [← EReal.coe_le_coe_iff, real_d (i.rational (S.rational hb)), EReal.coe_zero]
    exact (S.neutral.tensor S.neutral).nonpos Y
  have r : rk Y = (m*w) * (m*(w-b.mass)) := by
    have rt : rk (⊤ : C.Cut) = m*w := by simpa [S.zero] using S.rk_k (a := 0) (by simpa using S.pos)
    exact (i.rk_strip ..).trans (congrArg₂ _ rt (S.rk_k hb.mass_lt))
  rw [S.zero] at h
  rw [pot, inf_eq_right.mpr (show Y ≤ X from h), price, value, r]
  have := S.mw
  field_simp
  linarith only [d]

omit [Ambient R] in
theorem budget {u z} (hu : Fits w u) (hz : Fits w z) (le : u ≤ z) :
    Jet.Budget C (S.k z) (S.k u)
      (m * (w * (z.moment-u.moment) + (E z).toReal)) 0 := by
  intro v lo hi
  rw [S.degree hz, zero_mul, add_zero]
  refine le_trans (b := _ - ((-(m*charge E w z) : ℝ) : EReal))
    (add_le_add (S.slope hu v hi) le_rfl) ?_
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
  have r := mul_le_mul_of_nonneg_left (rk_mono lo) u.moment_nonneg
  rw [S.rk_k hz.mass_lt] at r
  unfold charge
  linarith only [r, mul_le_mul_of_nonneg_left (Profile.moment_le_moment le)
    (mul_nonneg S.mw.le z.mass_nonneg)]

omit [Ambient R] in
theorem contain {u z : Profile G} (le : u ≤ z)
    {i : Axis} {a b X} (h : i.strip (S.k a) (S.k b) ≤ X) (hm : (b ⊔ z).mass < w)
    (step : ∀ y, u y < z y → b y ≤ u y) :
    i.strip (S.k a) (S.k u) ≤ grCut (i.cyl (S.k z)) (i.cyl (S.k u)) X := by
  have meet : (b ⊔ u) ⊓ z = u := by
    ext y
    rw [Profile.inf_apply, Profile.sup_apply]
    rcases (le y).eq_or_lt with e|e
    · rw [e, min_eq_right (le_max_right ..)]
    · rw [max_eq_right (step _ e), min_eq_left e.le]
  have k := S.paste (a := b ⊔ u) (b := z) (by rw [sup_assoc, sup_eq_right.mpr le]; exact hm)
  rw [meet] at k
  apply le_trans (congrArg (i.strip (S.k a)) k).le
  rw [Axis.sup_right]
  exact sup_le_sup (le_inf ((i.mono le_rfl (S.anti le_sup_left)).trans h)
    (i.mono le_top (S.anti le_sup_right))) (i.mono le_top le_rfl)

variable [Jet.TiltAPI]

theorem pot_step {u z} (hu : Fits w u) (hz : Fits w z) (le : u ≤ z)
    {i : Axis} {a b X} (h : i.strip (S.k a) (S.k b) ≤ X)
    (r : (T).Rational X) (ha : a.mass < w) (hm : (b ⊔ z).mass < w)
    (step : ∀ y, u y < z y → b y ≤ u y) (n : ℕ) :
    (z.mass - u.mass)*(S.reg n a - n*a.mass) - w*(E z).toReal ≤
      S.pot i n X u - S.pot i n X z := by
  have e := i.increment (S.rational hz) (S.rational hu) (S.anti le) r
    (S.budget hu hz le) (Nat.cast_nonneg n) (S.k a) (S.contain le h hm step)
  rw [S.rk_k ha, S.rk_k hz.mass_lt, S.rk_k hu.mass_lt, S.rank] at e
  unfold pot price reg
  have := S.mw
  field_simp
  linarith only [e]

/-- Stage provides a room as required by triangle obstruction. -/
def room : Room E w where
  Cut := sub (T)
  price n X := price w m n X.val
  rect i a b X := i.strip (S.k a) (S.k b) ≤ X.val
  jet := S.jetCut
  reg := S.reg
  pot i n X := S.pot i n X.val
  submod n X Y := by
    show price w m n (X.val ⊓ Y.val) + price w m n (X.val ⊔ Y.val) ≤ _
    have e := value_super (C := T) (X := X.val) (Y := Y.val) n X.property Y.property
    unfold price
    have := S.mw
    field_simp
    linarith only [e]
  flip := Iff.rfl
  mono := by
    intro i _ _ _ _ _ _ h a b k
    exact ((i.mono (S.anti a) (S.anti b)).trans h).trans k
  inf := le_inf
  paste := by
    intro i a a' b X h h' m
    rw [S.paste m, Axis.sup_left]
    exact sup_le h h'
  compare := by
    intro _ _ hg hf _ _ ca cb ma mb _ hp le
    rw [S.jetCut_eq hg hf]
    exact S.compare hg hf ca cb ma mb hp le
  cross {g g' f f'} hg hg' hf hf' lg lf := by
    apply Subtype.ext
    show (S.jetCut g f).val ⊔ (S.jetCut g' f').val = _
    rw [S.jetCut_eq hg hf, S.jetCut_eq hg' hf', S.jetCut_eq hg' hf]
    exact S.cross hg hg' hf hf' lg lf
  jet_price := S.jet_price
  reg_cont n := ((C.degree.lipschitz_reg (Nat.cast_nonneg n)).continuous.comp
    S.continuous).neg.div_const m
  reg_mono h a := div_le_div_of_nonneg_right (neg_le_neg
    (C.degree.reg_anti (by positivity) (by exact_mod_cast h) _)) S.mw.le
  reg_nonneg := S.reg_nonneg
  reg_dense := S.reg_dense
  pot_zero i n X := by simp [pot, S.zero]
  pot_bound := by
    intro _ hb _ _ h; exact S.pot_bound hb h
  pot_step := by
    intro _ _ hu hz le _ _ _ X h
    exact S.pot_step hu hz le h X.property

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
