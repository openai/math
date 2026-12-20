module

public import OAI.NumberTheory.BSD.C05.Energy.MatrixDegree
public import OAI.NumberTheory.BSD.C05.Energy.Request

/-!
# The scalar degree attached to a request

A request carries a flag pairing contribution `toll`, namely the sum of pairings
against its charged flags, with coefficients the charge weights.
For any positive request, its test gives a scalar degree; adding to this
the toll gives a new scalar degree, called the channel. Later we optimize on
this channel.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Paints

open HeckeWeil.AR

variable {P : Paint} {L M : Type*} [RankLat L] [RankLat M]
  {ι : Type*} [Fintype ι]

namespace Request

section Tally

/-- Sum the values at charged flags. -/
def tally (q : Request P L) (f : ShaFiniteness.F L → ℝ) : ℝ :=
  ∑ F ∈ q.2.support, q.2 F * f F

variable (q r : Request P L) (f g : ShaFiniteness.F L → ℝ)

theorem tally_lc :
    q.tally f = Finsupp.linearCombination ℝ f q.2 := by
  rw [Finsupp.linearCombination_apply]
  rfl

@[simp] theorem zero_tally :
    (0 : Request P L).tally f = 0 := by simp [tally]

theorem add_tally : (q+r).tally f = q.tally f + r.tally f := by
  simp [tally_lc]

theorem smul_tally (a : ℝ) : (a • q).tally f = a * q.tally f := by
  simp [tally_lc]

theorem sum_tally {α : Type*} (s : Finset α) (b : α → Request P L) :
    (∑ i ∈ s, b i).tally f = ∑ i ∈ s, (b i).tally f := by
  simp [tally_lc, Prod.snd_sum]

@[simp] theorem bare_tally (X : P.Swatch) :
    (bare X).tally f = 0 := by simp [tally]

@[simp] theorem atom_tally (F : ShaFiniteness.F L) (a : ℝ) :
    (atom F a : Request P L).tally f = a * f F := by
  rw [tally_lc, atom_snd, Finsupp.linearCombination_single, smul_eq_mul]

theorem ask_tally (X : P.Swatch) (F : ι → ShaFiniteness.F L) (a : ι → ℝ) :
    (ask X F a).tally f = ∑ i, a i * f (F i) := by
  simp [ask_eq, add_tally, sum_tally]

theorem map_tally (p : ShaFiniteness.F L → ShaFiniteness.F M) (g : ShaFiniteness.F M → ℝ) :
    (map p q).tally g = q.tally (fun F => g (p F)) := by
  rw [repr q]
  simp [add_tally, sum_tally]

@[simp] theorem tally_zero : q.tally (fun _ => 0) = 0 := by simp [tally]

theorem tally_add :
    q.tally (fun F => f F + g F) = q.tally f + q.tally g := by
  simp [tally, mul_add, Finset.sum_add_distrib]

theorem tally_mul (a : ℝ) :
    q.tally (fun F => a * f F) = a * q.tally f := by
  unfold tally
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm _ a]

theorem tally_comm (h : ShaFiniteness.F L → ShaFiniteness.F L → ℝ) :
    q.tally (fun F => r.tally (fun G => h F G)) =
    r.tally (fun G => q.tally (fun F => h F G)) := by
  simp only [tally, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (q.2 _)]

variable {q f g}

theorem tally_mono (hq : 0 ≤ q) (h : ∀ F ∈ q.2.support, f F ≤ g F) :
    q.tally f ≤ q.tally g :=
  Finset.sum_le_sum fun F hF =>
    mul_le_mul_of_nonneg_left (h F hF) (hq.2 F)

theorem tally_nonneg (hq : 0 ≤ q) (h : ∀ F ∈ q.2.support, 0 ≤ f F) :
    0 ≤ q.tally f := by
  rw [← tally_zero q]
  exact tally_mono hq h

theorem tally_congr (h : ∀ F ∈ q.2.support, f F = g F) :
    q.tally f = q.tally g :=
  Finset.sum_congr rfl fun F hF => by rw [h F hF]

end Tally

section Toll

/-- Contribution of the charges to the variational objective. -/
def toll (q : Request P L) (F : ShaFiniteness.F L) : ℝ :=
  q.tally (fun J => pair J F)

variable (q r : Request P L) (F : ShaFiniteness.F L)

@[simp] theorem bare_toll (X : P.Swatch) : (bare X).toll F = 0 :=
  bare_tally ..

@[simp] theorem atom_toll (J : ShaFiniteness.F L) (a : ℝ) :
    (atom J a : Request P L).toll F = a * pair J F :=
  atom_tally ..

@[simp] theorem zero_toll :
    (0 : Request P L).toll F = 0 :=
  zero_tally ..

theorem add_toll : (q+r).toll F = q.toll F + r.toll F :=
  add_tally ..

theorem smul_toll (a : ℝ) :
    (a • q).toll F = a * q.toll F :=
  smul_tally ..

theorem ask_toll (X : P.Swatch) (G : ι → ShaFiniteness.F L) (a : ι → ℝ) :
    (ask X G a).toll F = ∑ i, a i * pair (G i) F :=
  ask_tally ..

@[simp] theorem toll_zero : q.toll 0 = 0 := by simp [toll, pair_zero_right]

theorem tally_toll_comm : q.tally r.toll = r.tally q.toll := by
  unfold toll
  rw [tally_comm]
  congr
  funext F
  simp_rw [pair_comm F]

theorem continuous_toll : Continuous q.toll := by
  unfold toll tally
  apply continuous_finsetSum
  intro J _
  have p : Continuous (fun F : ShaFiniteness.F L => (J,F)) := continuous_const.prodMk continuous_id
  have h := ((continuous_pair (X := ShaFiniteness.F L)).comp p).const_mul (q.2 J)
  exact h

theorem toll_le {q : Request P L} (hq : 0 ≤ q) (F : ShaFiniteness.F L) :
    q.toll F ≤ q.tally size * size F := by
  rw [mul_comm, ← tally_mul]
  refine tally_mono hq fun J _ => ?_
  rw [mul_comm]
  exact pair_le ..

theorem toll_bdd {q : Request P L} (hq : 0 ≤ q) :
    ∃ C, ∀ x, q.toll (ShaFiniteness.indic x) ≤ C := by
  refine ⟨q.tally size * Real.sqrt (total L), fun x => (toll_le hq _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (tally_nonneg hq ?_)
  · rw [ShaFiniteness.indic, size_sq_ind]
    exact len_le_total x
  · exact fun F _ => size_nonneg F

theorem toll_supermod {q : Request P L} (hq : 0 ≤ q) (x y : L) :
    q.toll (ShaFiniteness.indic x) + q.toll (ShaFiniteness.indic y) ≤
      q.toll (ShaFiniteness.indic (x ⊓ y)) + q.toll (ShaFiniteness.indic (x ⊔ y)) := by
  unfold toll
  rw [← tally_add, ← tally_add]
  refine tally_mono hq fun J _ => ?_
  simp only [pair_comm J]
  change pair (ind x) J + pair (ind y) J ≤
    pair (ind (x ⊓ y)) J + pair (ind (x ⊔ y)) J
  rw [ind_inf, ind_sup]
  exact pair_supermod ..

end Toll

open Classical in
/-- Return a positive request unchanged; replace others by zero. -/
def clip (q : Request P L) : Request P L := if 0 ≤ q then q else 0

theorem clip_nonneg (q : Request P L) : 0 ≤ q.clip := by
  unfold clip; split
  · assumption
  · exact le_rfl

theorem clip_eq {q : Request P L} (h : 0 ≤ q) : q.clip = q :=
  ite_eq_left h

end Request

namespace MatrixDegree

variable (D : MatrixDegree P L)

/-- Scalar degree: view plus toll. Use at positive requests. -/
def channel (q : Request P L) : Degree L :=
  (D.view q.1).addRegular (fun x => q.clip.toll (ShaFiniteness.indic x))
    (by change q.clip.toll (ind ⊥) = 0; rw [ind_bot, Request.toll_zero])
    (Request.toll_supermod q.clip_nonneg)
    (Request.toll_bdd q.clip_nonneg)

@[simp] theorem reg_channel (q : Request P L) :
    (D.channel q).reg = D.reg := rfl

theorem d_channel {q : Request P L} (hq : 0 ≤ q) {x} (hx : D.reg x) :
    (D.channel q).d x = q.1 ⬝ₘ D.d x + q.toll (ShaFiniteness.indic x) := by
  rw [channel, Degree.d_addRegular _ hx, d_view _ hq.1, Request.clip_eq hq]

theorem d_channel_ask {X : P.Swatch} (hX : 0 ≤ X)
    (F : ι → ShaFiniteness.F L) {a : ι → ℝ} (ha : 0 ≤ a) {x} (hx : D.reg x) :
    (D.channel (ask X F a)).d x =
      X ⬝ₘ D.d x + ∑ i, a i * pair (F i) (ShaFiniteness.indic x) := by
  rw [d_channel _ (ask_nonneg F hX ha) hx, ask_fst, Request.ask_toll]

theorem d_channel_bid {X : P.Swatch} (hX : 0 ≤ X)
    (U : ι → L) {a : ι → ℝ} (ha : 0 ≤ a) {x} (hx : D.reg x) :
    (D.channel (bid X U a)).d x =
      X ⬝ₘ D.d x + ∑ i, a i * len (x ⊓ U i) := by
  rw [bid, d_channel_ask _ hX _ ha hx]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_comm]
  congr 1
  exact pair_ind (X := ShaFiniteness.F L) x (U i)

theorem channel_bare (X : P.Swatch) :
    D.channel (bare X) = D.view X := by
  refine Degree.ext _ _ (fun _ => .rfl) fun x hx => ?_
  change D.reg x at hx
  rw [channel, Degree.d_addRegular _ hx, bare_fst, Request.clip]
  split <;> simp

theorem channel_closed_of_view {D : MatrixDegree P L} {q : Request P L}
    (h : (D.view q.1).Closed) : (D.channel q).Closed :=
  h.addRegular (q.clip.continuous_toll.comp (continuous_ind (X := ShaFiniteness.F L)))

end MatrixDegree

end OAI.NumberTheory.BSD.Paints
