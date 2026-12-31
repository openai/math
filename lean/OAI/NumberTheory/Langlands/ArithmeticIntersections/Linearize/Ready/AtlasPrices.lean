module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.PositivePrices
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Ready

/-!
# Pricing a generic atlas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Ready

variable {C : Ac.{0}} [Tensor C] [Rows C] {G : LMS C}
  [∀ A, LampOK (G A)] {I : Type} [Fintype I]
  {n : I → ℝ} {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
  {H : G.Height n L R} (h : Ready H) {W : WireSys C}
  {T : Atlas G W} (t : T.Onto) {A B : Row C}

def read (D : Degree (Lamp (G A))) : Degree (W.pred A.obj) where
  toFun p := D (t.read A p)
  bot := by rw [map_bot, D.bot]
  top_ne_bot := by rw [map_top]; exact D.top_ne_bot
  bounded := by obtain ⟨b, hb⟩ := D.bounded; exact ⟨b, fun _ => hb _⟩
  supermod p q := by dsimp only; rw [map_sup, map_inf]; exact D.supermod ..
  usc := by
    let := Ranked.metricSpace (Lamp (G A))
    exact D.upperSemicontinuous.comp (t.continuous_read A)

/-- Total units. -/
def degree (z : Ref L A) : Degree (W.pred A.obj) :=
  NNReal.mk A.dim A.dim_pos.le • read t (h.restrict z).choose

theorem degree_cut (z : Ref L A) (a : Lamp (G A)) :
    h.degree t z (T.cut a) = ↑A.dim * H.adj .univ z a.val := by
  change (A.dim : EReal) * (h.restrict z).choose (t.read A (T.cut a)) = _
  rw [t.read_cut, (h.restrict z).choose_spec]

theorem degree_total (z : Ref L A) :
    (h.degree t z).total = A.dim * H.adjTop .univ z := by
  apply EReal.coe_eq_coe_iff.mp
  rw [Degree.coe_total, ← T.cut_top A, degree_cut, Lamp.val_top, h.laws.adj_shift,
    h.laws.adj_zero, zero_add, one_mul, EReal.coe_mul]

theorem degree_finite (z : Ref L A) {a : Lamp (G A)} (ha : H.d a.val ≠ ⊥) :
    h.degree t z (T.cut a) = ↑(A.dim * ((H.d a.val).toReal + charge n R z a.val)) := by
  rw [degree_cut, EReal.coe_mul, coe_base_charge z ha]

theorem degree_ne_bot_iff (z : Ref L A) (a : Lamp (G A)) :
    h.degree t z (T.cut a) ≠ ⊥ ↔ H.d a.val ≠ ⊥ := by
  constructor
  · contrapose!; intro e
    rw [degree_cut, LMS.Height.adj, e, EReal.bot_add, EReal.coe_mul_bot_of_pos A.dim_pos]
  · intro ha
    rw [degree_finite _ _ _ ha]
    exact EReal.coe_ne_bot _

theorem degree_dense (z : Ref L A) : Dense {p | h.degree t z p ≠ ⊥} := by
  let := Ranked.metricSpace (Lamp (G A))
  refine ((t A).denseRange.dense_image (T.continuous_cut _) (h.dense A)).mono ?_
  rintro _ ⟨a, ha, rfl⟩
  exact (h.degree_ne_bot_iff t z a).mpr ha

theorem degree_grid (z : Ref L A) (w : Ref L B) :
    GridLaw (h.degree t z) (h.degree t w) (h.degree t (z.mul w)) := by
  intro p q hp hq
  obtain ⟨a, rfl⟩ := t A p
  obtain ⟨b, rfl⟩ := t B q
  have ha := (h.degree_ne_bot_iff t z a).mp hp
  have hb := (h.degree_ne_bot_iff t w b).mp hq
  obtain ⟨g, e⟩ := h.grid .univ z w a.isLamp b.isLamp ha hb
  erw [← T.cut_rect, ← T.cut_cyl, ← T.cut_lcyl, ← T.cut_sup]
  constructor
  · rw [degree_cut, T.rk_cut, T.rk_cut, degree_finite _ _ _ ha, degree_finite _ _ _ hb,
      EReal.toReal_coe, EReal.toReal_coe, Row.dim_mul]
    rw [G.rk_lamp_val, G.rk_lamp_val,
      ← coe_base_charge z ha, ← coe_base_charge w hb] at g
    erw [g]
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul]
    congr 1
    ring
  · rw [degree_cut, degree_cut, degree_cut, degree_cut]
    have dist := EReal.left_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.mpr (A * B).dim_pos.le) (EReal.coe_ne_top _)
    rw [← dist, ← dist]
    exact congrArg (_ * ·) e

theorem degree_lip (x : Ref L A) (y z : Ref L B) {p q}
    (hp : h.degree t (x.mul y) p ≠ ⊥) (hq : h.degree t (x.mul y) q ≠ ⊥) :
    (h.degree t (x.mul z) p).toReal - (h.degree t (x.mul y) p).toReal ≤
      (h.degree t (x.mul z) q).toReal - (h.degree t (x.mul y) q).toReal +
        cost n y z * dist p q := by
  obtain ⟨a, rfl⟩ := t (A * B) p
  obtain ⟨b, rfl⟩ := t (A * B) q
  rw [degree_ne_bot_iff] at hp hq
  simp only [degree_finite _ _ _ hp, degree_finite _ _ _ hq, EReal.toReal_coe, T.dist_cut]
  have e := mul_le_mul_of_nonneg_left (h.charge_diff x y z a b) (A * B).dim_pos.le
  linarith only [e]

variable [W.Complete] (m : Tuner H)

theorem degree_neutral {z : Ref L A} (hz : m.mute z) :
    (h.degree t z).Neutral := by
  refine ⟨fun p => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := t A p
    rw [degree_cut]
    exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr A.dim_pos.le)
      (m.nonpos hz _)
  · rw [← Degree.coe_total, degree_total, m.top hz, mul_zero, EReal.coe_zero]

def rowPrices : RowPrices (Ref.rowSym L) W where
  d := h.degree t
  same_rat {A} x y p := by
    obtain ⟨a, rfl⟩ := t A p
    erw [degree_ne_bot_iff, degree_ne_bot_iff]; exact id
  dense := h.degree_dense t
  act {A B} e x p := by
    obtain ⟨a, rfl⟩ := t A p
    erw [← T.cut_act, degree_cut, degree_cut, e.dim_eq]
    congr 1
    exact h.laws.adj_act .univ (Ref.val x) e a.val
  sum {A B} k x y p q := by
    obtain ⟨a, rfl⟩ := t A p
    obtain ⟨b, rfl⟩ := t B q
    erw [← T.cut_sum k, degree_cut, degree_cut, degree_cut]
    exact h.laws.adj_sum .univ (Ref.val x) (Ref.val y) k a.val b.val
  grid := h.degree_grid t
  N := m.mute
  N_neutral := h.degree_neutral t m
  N_exists := m.exists_mute
  N_mul := m.mul
  K := cost n
  lip := h.degree_lip t

variable [Rows.Regular C] [W.Independent]

def initial : Initial (Ref.symbols L) W := (h.rowPrices t m).initial

theorem initial_degree (z : Ref L A) :
    (h.initial t m).P.degree (Ref.lab z) = h.degree t z :=
  (h.rowPrices t m).initial_degree z

theorem initial_N (z : Ref L A) :
    (h.initial t m).N (Ref.lab z) ↔ m.mute z :=
  (h.rowPrices t m).initial_N z

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Ready
