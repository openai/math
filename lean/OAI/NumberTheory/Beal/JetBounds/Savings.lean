module

public import OAI.NumberTheory.Beal.JetBounds.Envelope
public import OAI.NumberTheory.Beal.JetBounds.Optimization

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable {I : Sector}

/-! ## Linear combinations with coefficients -/

namespace Coeff

variable {X : ι → Type} [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable (f g : ∀ i, Y i →+ X i)

/-- Linear combination. -/
def row (x y : R) (i) : Y i →+ X i :=
  (C.act x i).comp (f i) + (C.act y i).comp (g i)

omit [∀ i, Finite (Y i)] in
theorem row_apply (x y : R) (i) (a) :
    C.row f g x y i a = C.rep x i * f i a + C.rep y i * g i a := rfl

variable [∀ i, Finite (X i)] (Q : BProbe L I X)

theorem row_le (x y : R) :
    Q.pull (C.row f g x y) ≤ (C.star x Q).pull f ⊔ (C.star y Q).pull g := by
  simp only [star, pull_pull]
  exact pull_add_le ..

theorem row_star (x y a : R) :
    (C.star a Q).pull (C.row f g x y) = Q.pull (C.row f g (a*x) (a*y)) := by
  rw [star, pull_pull]
  apply pull_congr
  filter_upwards [C.mul a x, C.mul a y] with i h k z
  simp [act_apply, row_apply, mul_add, h, k, mul_assoc]

theorem row_add (x y x' y' : R) :
    Q.pull (C.row f g (x+x') (y+y')) ≤
      Q.pull (C.row f g x y) ⊔ Q.pull (C.row f g x' y') := by
  refine (pull_congr _ ?_).trans_le (pull_add_le ..)
  filter_upwards [C.add x x', C.add y y'] with i h k z
  simp only [Pi.add_apply, AddMonoidHom.add_apply, row_apply, h, k, add_mul]
  exact add_add_add_comm ..

theorem row_mod {x y x' y' a : R} (h : C.star a Q = ⊥)
    (hx : a ∣ x-x') (hy : a ∣ y-y') :
    Q.pull (C.row f g x y) ≤ Q.pull (C.row f g x' y') := by
  have hb := C.row_le f g Q (x-x') (y-y')
  rw [C.kill_dvd h hx, C.kill_dvd h hy, pull_bot, pull_bot, sup_idem, le_bot_iff] at hb
  simpa only [sub_add_cancel, hb, bot_sup_eq] using C.row_add f g Q (x-x') (y-y') x' y'

end Coeff

namespace Frame

variable (T : Frame L P b)

section Blocks
variable (I) {m : ℕ} {g h : Strip b}

theorem kill_first (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.star (P.xi m) (T.block I m 1 g) = ⊥ := by
  simpa using T.kill_block I hm (by decide : 1 ≤ 2) g

theorem cap_blocks (hm : m ≤ b.shifts) (hle : h ≤ g) :
    (T.block I m 1 g ⊔ T.block I m 2 h).cap = Module.finrank ℚ K * (g.area + h.area) := by
  have hj : 1 ≤ 2 := by decide
  have he := T.block_eq_ker I hm hj g
  rw [pow_one] at he
  rw [← T.C.cap_add (P.xi m), T.C.ker_interval (he.symm.trans_le le_sup_left) ?_,
    ← he, Coeff.star_sup, T.kill_first I hm, cancel_block, bot_sup_eq,
    T.cap_block I hm hj, T.cap_block I hm hj, Nat.cast_one, one_mul, one_mul, add_comm, mul_add]
  exact sup_le (T.block_le ..) ((T.block_le ..).trans (T.F_mono I hle))

theorem tilt_block (m j : ℕ) (g : Strip b) {x : P.R} {t : ℝ} (h : P.AtLeast x t) :
    T.C.star x (T.block I m j g) ≤ T.block I m j (g.tilt t) := by
  by_cases hx : x = 0
  · rw [hx, Coeff.star_zero]; exact bot_le
  let i := branch v m 1
  rw [T.block_teich I _ _ i h.1 hx]
  apply T.block_mono
  refine Strip.le_of_pos fun r hr => ?_
  simp only [Strip.tilt, Strip.lower]
  gcongr
  exact h.2 hx _

theorem ceil_block (m j : ℕ) {t : ℝ} (h : g.Ceil t) :
    (T.block I m j g).Ceil t :=
  (T.ceil_F I g h).of_le (T.block_le ..)

end Blocks

/-! ## Tile request -/

variable (α β : ∀ i, Y i →+ T.X i)

/-- Requests on the linear rows of the slots. -/
def requests (I : Sector) (s : Input K) (D : Band) (m : ℕ) (U : ℝ) : BProbe L I Y :=
  Finset.univ.sup fun τ =>
    (T.jet I (branch v m τ) 2 (Strip.rect b D U)).pull
      (T.C.row α β (P.of (hot s v τ)) (P.of (cold s v τ)))

variable {m : ℕ} {D : Band} {A U H B : ℝ} (c : Clearing s v P m)

/-- Common argument. -/
def common := T.C.row α β c.z (c.t₀ + P.xi m * c.t₁)

theorem cleared (hm : m ≤ b.shifts) (R : Design b D m (s.flag v) A U c.Z H B) :
    T.requests α β I s D m U ≤
      (T.envelope c I R.g).pull (T.common α β c) := by
  apply Finset.sup_le
  intro τ _
  let i := branch v m τ
  have ene : c.z ^ 2 ≠ 0 := by
    intro he
    have := congrArg (P.ev i) he
    rw [map_pow, map_zero] at this
    exact pow_ne_zero _ (P.teich_ne c.teich c.ne _) this
  have ht : T.jet I i 2 (Strip.rect b D U) ≤ T.C.star (c.z^2) (T.jet I i 2 R.g) := by
    rw [T.jet_teich I _ _ (P.teich_pow c.teich _) ene, Prism.w_pow, c.w, Nat.cast_ofNat,
        ← mul_div_assoc]
    exact T.jet_mono I _ _ R.target
  refine (pull_mono _ ht).trans (le_trans ?_ (pull_mono _ (T.le_envelope c I _ (emb v τ))))
  rw [common, Coeff.row_star, Coeff.row_star]
  exact T.C.row_mod α β _ (T.kill_jet I (s := i) hm le_rfl _) (c.alpha τ) (c.beta τ)

/-- Supply frame probes on a form up to height t. -/
def Covers (G : BProbe L I Y) (t : ℝ) : Prop :=
  ∀ Q : BProbe L I T.X, Q.Ceil t → Q.pull α ≤ G

variable {α β} {G : BProbe L I Y}
variable (R : Design b D m (s.flag v) A U c.Z H B)

/-- Extra first-layer request on β. -/
def extra (β : ∀ i, Y i →+ T.X i) : BProbe L I Y :=
  (T.block I m 1 R.extra).pull β

/-- Two shorter profiles. -/
def shorter : BProbe L I T.X :=
  T.block I m 1 R.h₁ ⊔ T.block I m 2 R.h₂

theorem shorter_pull (hm : m ≤ b.shifts)
    (ha : T.Covers α G (A+(s.flag v).w/2))
    (hb : T.Covers β G (A-(s.flag v).w/2)) :
    (T.shorter c R).pull (T.common α β c) ≤ T.extra c R β ⊔ G := by
  unfold shorter common extra
  refine (T.C.row_le ..).trans (sup_le ?_ ?_)
  · apply le_sup_of_le_right
    have hz : T.C.star c.z (T.block I m 2 R.h₁) ≤
        T.block I m 2 (R.h₁.tilt (c.Z / factor v.resPrime m)) :=
      T.tilt_block I _ _ _ ⟨c.teich, fun _ i => (c.w i).ge⟩
    apply ha
    refine ((T.ceil_block I m 2 R.alpha).of_le hz).of_le (T.C.star_mono _ ?_)
    exact sup_le (T.block_one_le_two ..) (T.block_mono I _ _ R.order)
  refine (pull_mono _ (T.C.star_add ..)).trans ?_
  rw [pull_sup, Coeff.star_mul, Coeff.star_sup _ (P.xi m), T.kill_first I hm, bot_sup_eq,
    T.cancel_block]
  refine sup_le ?_ (le_sup_of_le_left (pull_mono _
    ((T.tilt_block I _ _ _ c.deriv).trans (T.block_mono I _ _ R.deriv))))
  rw [Coeff.star_sup, pull_sup]
  refine sup_le_sup ?_ ?_
  · exact pull_mono _ ((T.tilt_block I _ _ _ c.value).trans (T.block_mono I _ _ R.beta₁))
  · exact hb _ ((T.ceil_block I _ _ R.beta₂).of_le (T.tilt_block I _ _ _ c.value))

theorem savings (hm : m ≤ b.shifts)
    (ha : T.Covers α G (A+(s.flag v).w/2))
    (hb : T.Covers β G (A-(s.flag v).w/2))
    (h : T.block I m 2 (R.g.tilt B) ≤ T.envelope c I R.g) :
    (T.requests α β I s D m U).defect G ≤
      ((T.envelope c I R.g).cap - Module.finrank ℚ K * (R.h₁.area + R.h₂.area))
       + Module.finrank ℚ K * (R.extra.area - R.free.area) := by
  refine (defect_triangle _ (T.extra c R β ⊔ G) _).trans (add_le_add ?_ ?_)
  · refine (defect_mono (T.cleared α β c hm R)
      (T.shorter_pull c R hm ha hb)).trans ((defect_pull_le ..).trans ?_)
    rw [shorter, defect_of_ge, T.cap_blocks I hm R.order]
    refine (sup_le ?_ ?_).trans h
    · exact (T.block_one_le_two ..).trans (T.block_mono I _ _ R.shorter)
    · exact T.block_mono I _ _ (R.order.trans R.shorter)
  · have hj : 1 ≤ 2 := by decide
    have free := hb _ (T.ceil_block I m 1 R.cold)
    rw [defect, sup_right_idem, ← defect]
    refine (defect_mono le_rfl free).trans ((defect_pull_le ..).trans ?_)
    rw [defect_of_ge (T.block_mono I _ _ R.free_le), T.cap_block I hm hj,
      T.cap_block I hm hj, Nat.cast_one, one_mul, one_mul, mul_sub]

end Frame

/-! ## Net tile price -/

/-- Price of the slot requests after flag taps, for one frequency band. -/
def remainder (s : Input K) (v : FinPlace K) (A U : ℝ) (D : Band) : ℝ :=
  Module.finrank ℚ K * (2*(U-A)*D.len - (s.flag v).psi D - 2 * s.δ v * D.width)
    + 2 * Real.log (v.abv (discr K)) * D.width

theorem sum_remainder (s : Input K) (v : FinPlace K) {I : Band}
    (F : Fold v.resPrime I) (A U : ℝ) :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, remainder s v A U (tile v.resPrime D m) =
      remainder s v A U I := by
  simp only [remainder, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    F.sum_len, F.sum_width, F.sum_psi]

/-- Condition for a budget, uniformly in the frame. -/
def Priced (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K)
    (b : Budget v.resPrime) (A U : ℝ) (D : Band) (m : ℕ) : Prop :=
  ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (T : Frame L P b)
    {I : Sector} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    {α β : ∀ i, Y i →+ T.X i} {G : BProbe L I Y},
    T.Covers α G (A+(s.flag v).w/2) →
    T.Covers β G (A-(s.flag v).w/2) →
    (T.requests α β I s D m U).defect G ≤ remainder s v A U (tile v.resPrime D m)

theorem eventually_priced (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K)
    {A : ℝ} (hA : (s.flag v).w/2 ≤ A) (D : Band) (m : ℕ) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime, Priced s v P b A U D m := by
  obtain ⟨c⟩ := Clearing.exists_clearing s v P m
  obtain ⟨H, discount⟩ := c.discount
  obtain ⟨B, hB, contains⟩ := c.contains
  filter_upwards [Design.eventually v.resPrime D m _ hA c.nonneg c.shift H hB] with U h
  filter_upwards [h, ample_shifts v.resPrime m] with b hd hm
  obtain ⟨R⟩ := hd
  intro ι u L T I Y _ _ α β G ha hb
  refine (T.savings c R hm ha hb (contains hm T I R.g)).trans ?_
  refine (add_le_add (sub_le_sub_right (discount hm T I R.high) _) le_rfl).trans_eq ?_
  have net := R.net
  rw [remainder, tile, Band.len_scale, Band.width_scale]
  unfold tile at net
  linear_combination (Module.finrank ℚ K : ℝ) * net

end OAI.NumberTheory.Beal.Jets
