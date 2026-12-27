module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Compass
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Series in a local parameter
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Pencil.Lens

open PowerSeries

lemma change_series (T : Qbar⟦X⟧)
    (ht : constantCoeff T = 0) (hd : coeff 1 T ≠ 0) :
    ∃ σ : Qbar⟦X⟧ →ₐ[Qbar] Qbar⟦X⟧, σ T = X := by
  have h := isUnit_iff_ne_zero.mpr hd
  refine ⟨substAlgHom (HasSubst.substInvOfIsUnit T h), ?_⟩
  rw [coe_substAlgHom, subst_substInvOfIsUnit_right]
  exact ht

variable {P : Pencil} {e : P.Lens}

/-- Local parameter choice. -/
structure View (e : P.Lens) where
  x : e.FieldOfView
  i : P.Ray
  reg : e.deriv x i ≠ 0


namespace View
variable (a : View e)

def turn := (change_series (e.T a.x a.i) (e.constant_T ..)
  (by rw [coeff_one_T]; exact a.reg)).choose

lemma turn_T : a.turn (e.T a.x a.i) = X :=
  (change_series _ (e.constant_T ..) (by rw [coeff_one_T]; exact a.reg)).choose_spec

lemma turn_C (r) : a.turn (C r) = C r :=
  a.turn.commutes _

lemma T_eq : ∃ u, e.T a.x a.i = X * u ∧ constantCoeff u = e.deriv a.x a.i := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr (e.constant_T a.x a.i)
  refine ⟨u,hu,?_⟩
  rw [← coeff_one_T, hu, coeff_one_mul]; simp

lemma T_dvd_X : e.T a.x a.i ∣ X := by
  obtain ⟨u, hu, he⟩ := a.T_eq
  have hn : IsUnit u := by rw [isUnit_iff_constantCoeff, he]; exact isUnit_iff_ne_zero.mpr a.reg
  rw [hu, hn.mul_right_dvd]


lemma constant_turn (f : Qbar⟦X⟧) : constantCoeff (a.turn f) = constantCoeff f := by
  obtain ⟨u,hu⟩ : e.T a.x a.i ∣ f - C (constantCoeff f) :=
    a.T_dvd_X.trans (X_dvd_iff.mpr (by simp))
  have h := congrArg (fun p ↦ constantCoeff (a.turn p)) hu
  simpa [turn_C, turn_T, sub_eq_zero] using h

def series (k : ℕ) : P.USec →ₗ[Qbar] Qbar⟦X⟧ :=
  a.turn.toLinearMap ∘ₗ e.raw a.x k

lemma series_eq (k s) : a.series k s = a.turn (e.raw a.x k s) := rfl

lemma series_edge : a.series 1 e.edge = 1 := by rw [series_eq,raw_edge,map_one]

lemma series_mul (k n s t) :
    a.series (k+n) (s*t) = a.series k s * a.series n t := by
  rw [series_eq,raw_mul,map_mul]; rfl

lemma series_diff (y) :
    a.series P.very (e.diff y a.i) = X - C (e.c y a.i - e.c a.x a.i) := by
  rw [series_eq, raw_diff, map_sub, turn_C, map_sub, ← a.turn_T,
    T, map_sub, turn_C]
  abel

private lemma at_coeff (f : Qbar⟦X⟧) (j : ℕ) :
    coeff j (X ^ j * f) = constantCoeff f := by
  simpa using coeff_X_pow_mul f j 0


def factor (k j : ℕ) := e.scale a.x ^ k * e.deriv a.x a.i ^ j

lemma factor_ne (k j) : a.factor k j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (e.ne_scale _)) (pow_ne_zero _ a.reg)

lemma lead (k : ℕ) (s : P.USec) (j : ℕ) (h : ↑j ≤ s.order () a.x) :
    P.uJet a.x j s = a.factor k j * coeff j (a.series k s) := by
  rw [← e.order_raw a.x k] at h
  obtain ⟨f,hf⟩ : e.T a.x a.i ^ j ∣ e.raw a.x k s :=
    (pow_dvd_pow_of_dvd a.T_dvd_X j).trans (X_pow_dvd_iff.mpr
      (fun _ ih ↦ coeff_of_lt_order _ ((Nat.cast_lt.mpr ih).trans_le h)))
  change coeff j (P.uExpansion a.x s) = _
  obtain ⟨u,hu,he⟩ := a.T_eq
  rw [← raw_pow_mul e a.x k, series_eq, hf, map_mul a.turn, map_pow a.turn,
    turn_T, at_coeff, constant_turn, hu, mul_pow, mul_assoc, mul_left_comm,
    at_coeff, map_mul, map_pow, constant_unit, map_mul, map_pow, he, ← mul_assoc]
  rfl


lemma order (k s) : (a.series k s).order = s.order () a.x := by
  rw [P.order_unit]
  have h (j : ℕ) (hj : ↑j ≤ (P.uExpansion a.x s).order) :
      coeff j (P.uExpansion a.x s) = 0 ↔ coeff j (a.series k s) = 0 := by
    change P.uJet a.x j s = 0 ↔ _
    rw [a.lead k _ _ (by rwa [P.order_unit]), mul_eq_zero, or_iff_right (a.factor_ne _ _)]
  by_contra hn
  rcases lt_or_gt_of_ne hn with lt | lt
  · obtain ⟨j,hj⟩ := ENat.ne_top_iff_exists.mp (lt.trans_le le_top).ne
    rw [← hj] at lt
    exact (order_eq_nat.mp hj.symm).1 ((h j lt.le).mp (coeff_of_lt_order _ lt))
  · obtain ⟨j,hj⟩ := ENat.ne_top_iff_exists.mp (lt.trans_le le_top).ne
    rw [← hj] at lt
    exact (order_eq_nat.mp hj.symm).1 ((h j hj.le).mpr (coeff_of_lt_order _ lt))

end View
end BSD.P2.Pencil.Lens

namespace BSD.P2.Pencil.Lens

open PowerSeries Filter Real

variable {P : Pencil} {e : P.Lens}

/-- An estimating session. -/
structure Sky (g : e.Guide) extends View e where
  chosen : g.b x i ≠ 0
  v : AbsPlace
  F : IntermediateField ℚ Qbar

namespace Sky

variable {g : e.Guide} (s : Sky g)

def arch := Pole.H (.inl s.v)

lemma arch_nonneg : 0 ≤ s.arch := Pole.H_nonneg _

def Cost (a : Qbar) (r : ℝ) :=
  a ∈ s.F ∧ s.v.abs a ≤ exp r

lemma cost_zero (r) : s.Cost 0 r := ⟨zero_mem _, by rw [map_zero]; positivity⟩
lemma cost_one : s.Cost 1 0 := ⟨one_mem _, by simp⟩

namespace Cost

variable {s} {a b : Qbar} {r u : ℝ} (ha : s.Cost a r)
include ha

lemma mono (h : r ≤ u) : s.Cost a u := ⟨ha.1, ha.2.trans (exp_le_exp.mpr h)⟩

lemma mul (hb : s.Cost b u) : s.Cost (a*b) (r+u) :=
  ⟨mul_mem ha.1 hb.1, by rw [map_mul, exp_add]
                         exact mul_le_mul ha.2 hb.2 (s.v.abs.nonneg _) (exp_nonneg _)⟩

lemma neg : s.Cost (-a) r := ⟨neg_mem ha.1, by rw [AbsoluteValue.map_neg]; exact ha.2⟩


lemma add {δ : ℝ} (hδ : 0 < δ) (hb : s.Cost b (r + log δ * s.arch)) :
    s.Cost (a+b) (r + δ * s.arch) := by
  refine ⟨add_mem ha.1 hb.1, ?_⟩
  by_cases hv : s.v.IsArch
  · apply ((s.v.abs.add_le ..).trans (add_le_add ha.2 hb.2)).trans
    rw [arch, Pole.H_inl, _root_.ite_eq_left hv, mul_one, mul_one, exp_add, exp_add, exp_log hδ]
    simpa [mul_add] using (mul_le_mul_of_nonneg_left
      (show 1 + δ ≤ exp δ from add_comm 1 δ ▸ add_one_le_exp δ) (exp_nonneg r))
  · rw [arch, Pole.H_inl, _root_.ite_eq_right hv, mul_zero, add_zero] at hb ⊢
    exact (AbsPlace.nonarch hv ..).trans (max_le ha.2 hb.2)

end Cost

def read (j : ℕ) (f) := coeff j (s.turn f)

lemma read_zero (f) : s.read 0 f = constantCoeff f := by simp [read, View.constant_turn]

lemma read_add (j f k) : s.read j (f+k) = s.read j f + s.read j k := by simp [read]

lemma read_T (j f) : s.read (j+1) (e.T s.x s.i * f) = s.read j f := by
  rw [read, map_mul, View.turn_T]; simp [read]

lemma read_C (j a f) : s.read j (C a * f) = a * s.read j f := by
  rw [read, map_mul, View.turn_C, coeff_C_mul]; rfl


def word (L : List (Option P.Ray)) := (L.map (g.glyph s.x s.i)).prod

lemma word_nil : s.word [] = 1 := List.prod_nil

lemma word_cons (k L) : s.word (k::L) = g.glyph s.x s.i k * s.word L := by simp [word]

lemma constant_glyph (k) : constantCoeff (g.glyph s.x s.i k) = 0 := by
  obtain ⟨_,h⟩ := g.glyph_eq (i := s.i) k
  rw [h s.x s.chosen, map_mul, constant_T, zero_mul]

/-- Cost in one order, stable under adjoining any letters. -/
def Pack (j : ℕ) (f : Qbar⟦X⟧) (r : ℝ) : Prop :=
  ∀ L, s.Cost (s.read j (f * s.word L)) r

/-- Operator norm bound for multiplication on each Pack seminorm. -/
def Fee (f : Qbar⟦X⟧) (r : ℝ) : Prop :=
  ∀ ⦃j k u⦄, s.Pack j k u → s.Pack j (f * k) (r + u)

lemma pack_zero {f r} (h : s.Cost (constantCoeff f) r) : s.Pack 0 f r := by
  intro L
  rw [read_zero]
  cases L with
  | nil => rwa [word_nil, mul_one]
  | cons k L =>
    rw [word_cons, map_mul, map_mul, constant_glyph, zero_mul, mul_zero]
    exact s.cost_zero _

lemma fee_glyph (k) : s.Fee (g.glyph s.x s.i k) 0 := by
  intro j f u hf L
  rw [mul_comm _ f, mul_assoc, ← word_cons, zero_add]
  exact hf _


lemma fee_one : s.Fee 1 0 := by
  intro _ _ _ h
  rwa [one_mul, zero_add]

variable {s} {f k : Qbar⟦X⟧} {r u : ℝ}

lemma Cost.fee {a} (ha : s.Cost a r) : s.Fee (C a) r := by
  intro j f u hf L
  rw [mul_assoc, read_C]
  exact ha.mul (hf L)

namespace Pack
variable {j : ℕ} (hf : s.Pack j f r)
include hf

lemma cost : s.Cost (s.read j f) r := by simpa [word_nil] using hf []

lemma mono (h : r ≤ u) : s.Pack j f u := fun _ ↦ (hf _).mono h

lemma add {δ : ℝ} (hδ : 0 < δ) (hk : s.Pack j k (r + log δ * s.arch)) :
    s.Pack j (f+k) (r + δ * s.arch) := by
  intro L
  rw [add_mul, read_add]
  exact (hf L).add hδ (hk L)

lemma rise : s.Pack (j+1) (e.T s.x s.i * f) r := by
  intro L
  rw [mul_assoc, read_T]
  exact hf L

end Pack

namespace Fee
variable (hf : s.Fee f r)
include hf

lemma mono (h : r ≤ u) : s.Fee f u := by
  intro _ _ _ hk
  exact (hf hk).mono (add_le_add h le_rfl)

lemma mul (hk : s.Fee k u) : s.Fee (f*k) (r+u) := by
  intro _ _ _ h
  rw [mul_assoc, add_assoc]
  exact hf (hk h)


lemma neg : s.Fee (-f) r := by
  simpa using s.cost_one.neg.fee.mul hf

lemma add (hk : s.Fee k r) : s.Fee (f+k) (r+s.arch) := by
  intro j w a h
  rw [add_mul, add_right_comm]
  simpa using (hf h).add zero_lt_one (k := k*w) (by simpa using hk h)

lemma constant : s.Cost (constantCoeff f) r := by
  have hone : s.Pack 0 1 0 := s.pack_zero (by rw [map_one]; exact s.cost_one)
  simpa [read_zero] using (hf hone).cost

end Fee
end Sky
end BSD.P2.Pencil.Lens

end OAI.NumberTheory.BirchSwinnertonDyer
