module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Trade

@[expose] public noncomputable section

open Filter Topology
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Dusk Fan OAI.NumberTheory.HeckeWeil.G

/-- Can pay for a predicate (taking actual payment as last argument)
on any tilt of the grid and with common run-up parameter u.
Estimated on average; can select one tilt via `Funded.finish`. -/
def Funded (g : ℕ → Grid) (a : ℝ) (P : ℕ → ℝ → Tilt → ℝ → Prop) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ z : ℝ in atTop, ∀ᶠ n in Tape.limFilter,
    ∃ b : Fin (g n).n → ℝ, (∑ j, b j) / (g n).n ≤ a + ε ∧
      ∀ j, P n (z * Tape.n n) ((g n).tilt j) (b j)

namespace Funded

variable {g : ℕ → Grid} {a b : ℝ} {P Q R : ℕ → ℝ → Tilt → ℝ → Prop}

lemma const (h : ∀ n u ι, P n u ι a) : Funded g a P :=
  fun _ hε => .of_forall fun _ => .of_forall fun n =>
    ⟨fun _ => a, by
      have hpos : 0 < ((g n).n : ℝ) := Nat.cast_pos.mpr (g n).pos
      simpa [mul_div_cancel_left₀ _ hpos.ne'] using hε.le, fun _ => h ..⟩

lemma mono (h : Funded g a P) (h' : ∀ n u ι r, P n u ι r → Q n u ι r) :
    Funded g a Q := by
  intro ε hε
  refine (h ε hε).mono fun _ hz => hz.mono fun _ hn => ?_
  exact ⟨_, hn.choose_spec.1, fun j => h' _ _ _ _ (hn.choose_spec.2 j)⟩

lemma add (h : Funded g a P) (k : Funded g b Q)
    (act : ∀ n u ι r t, P n u ι r → Q n u ι t → R n u ι (r+t)) :
    Funded g (a+b) R := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with z hx hy
  filter_upwards [hx,hy] with n hx hy
  obtain ⟨x,X,hx⟩ := hx
  obtain ⟨y,Y,hy⟩ := hy
  exact ⟨fun j => x j + y j, by rw [Finset.sum_add_distrib, add_div]; linarith,
    fun j => act _ _ _ _ _ (hx j) (hy j)⟩

lemma add_const (h : Funded g a P) (act : ∀ n u ι r, P n u ι r → Q n u ι (r+b)) :
    Funded g (a+b) Q :=
  h.add (const (P := fun _ _ _ t => t = b) (fun _ _ _ => rfl))
    fun n u ι r _ p ht => ht.symm ▸ act n u ι r p

lemma finish (h : Funded g a P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Tape.limFilter, ∃ u, 0 < u ∧ ∃ ι r, r ≤ a + ε ∧ P n u ι r := by
  obtain ⟨z,hz,H⟩ := ((eventually_gt_atTop 0).and (h _ hε)).exists
  filter_upwards [H] with n hn
  obtain ⟨w,hw,p⟩ := hn
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  refine ⟨_, mul_pos hz (Tape.n_pos_real n), _, _, le_trans ?_ hw, p j⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr (g n).pos), mul_comm]
  simpa using Finset.sum_le_sum hj

end Funded

/-- The two rooms. -/
def hop (i : ℕ) : Bool → ℕ
  | true => i+1
  | false => i

/-- Between-room physical scaling. -/
def stride (i : ℕ) : ℝ := rate i / rate (i+1)

lemma stride_pos (i : ℕ) : 0 < stride i :=
  div_pos (rate_pos _) (rate_pos _)

lemma rate_hop (i : ℕ) (l : Bool) :
    rate (hop i l) = rate i / factor (stride i) l := by
  cases l
  · exact (div_one _).symm
  · unfold hop factor stride
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (rate_pos i).ne']

lemma roomUnit_hop (M : Tape.WeightPlan) (i : ℕ) (l : Bool) (n : ℕ) :
    roomUnit M (hop i l) n = factor (stride i) l * roomUnit M i n := by
  rw [roomUnit, unit, rate_hop, div_div_eq_mul_div, mul_comm, mul_div_assoc]
  rfl

/-- Long column displacement, pre-stride. -/
def aft (M : Tape.WeightPlan) (i n : ℕ) (ι : Tilt) (H : ℝ) : Base :=
  -((roomUnit M i n * H) • z ι)

lemma norm_aft (M : Tape.WeightPlan) (i n : ℕ) (ι : Tilt) {H : ℝ} (h : 0 ≤ H) :
    ‖aft M i n ι H‖ = roomUnit M i n * H := by
  rw [aft, norm_neg, norm_smul, norm_z, mul_one,
    Real.norm_of_nonneg (mul_nonneg (roomUnit_pos ..).le h)]

/-- Column site in physical units. -/
def aftSite (M : Tape.WeightPlan) (i n : ℕ) (u : ℝ) (ι : Tilt)
    (k H : ℝ) (l : Bool) : Base :=
  factor (stride i) l • (harbor u + cut k l • aft M i n ι H)

lemma aftSite_eq (M : Tape.WeightPlan) (i n : ℕ) (u : ℝ) (ι : Tilt)
    (k H : ℝ) (l : Bool) :
    aftSite M i n u ι k H l =
      factor (stride i) l • harbor u -
        ι (roomUnit M (hop i l) n • ((cut k l * H) • zen)) := by
  rw [aftSite, smul_add, roomUnit_hop]
  simp only [aft, z, smul_neg, smul_smul, sub_eq_add_neg, map_smul]
  rw [mul_left_comm (cut k l), ← mul_assoc]

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes}
         {c : Camp F M A} {X : Rows ℕ}

/-- Actual ledgers of caption flights, in the two rooms.
Parameter k is the shortening (t, H before shortening). -/
def page (c : Camp F M A) (x : Path F A X) (i : ℕ) (k t H : ℝ)
    (n : ℕ) (u : ℝ) (ι : Tilt) : Play c (X n) :=
  fun l v => x.ledger M c.deck (hop i l) v (cut k l * t) n ι (aftSite M i n u ι k H l)

lemma get_page (x : Path F A X) (i : ℕ) (k t H : ℝ) (n u ι l v) :
    Play.get l v (page c x i k t H n u ι) =
      x.ledger M c.deck (hop i l) v (cut k l * t) n ι (aftSite M i n u ι k H l) :=
  rfl

section
variable [Fintype (Tape.Local F A)]

/-- Normalization to trade ledgers. -/
def Clears (G : Gala c) (s u : ℝ) {α : Type} [Finite α] [Nonempty α]
    (x : Play c α) (b : ℝ) : Prop :=
  ∃ p : Play c α, Trade G s u p Eq b ∧
    (∀ l v, ∃ r, Play.get l v x = Play.get l v p + cash r) ∧
    (∀ l v d, cost (G.day v d) (Play.get l v p +
      stamp _ _ (c.deck.a.site (factor s l • harbor u)) id) = 0)

/-- Caption is allowed at fee f. -/
def Allowed (G : Gala c) (g : ℕ → Grid) (f : ℝ) (x : Path F A X) : Prop :=
  ∀ (i : ℕ) {e t H : ℝ}, e ∈ Set.Ioc (0:ℝ) (1/4) → 0 < t → 0 < H →
    Funded g (rate i / c.rhythm.mass * (t/H) * ((1 + 3*e) * f)) fun n u ι b =>
      Clears G (stride i) u (page c x i (e^2/2) t H n u ι) (roomUnit M i n * b)

end

/-- Single flight expansion: its columns are spin column × caption column.
Spin has square matrix m and scores w, on site 0. Gate q.
No requirement on trims. -/
def Replays {K C R P : Type} [Field K]
    (x : Flight Plane (R → K))
    (m : Matrix C C K) (w : C → ℝ)
    (z : Flight Plane (P → K)) (q : C × P ≃ R) : Prop :=
  ∃ e : C × z.X ≃ x.X,
    (∀ a b, x.val (e a) (q b) = m b.1 a.1 * z.val a.2 b.2) ∧
    (∀ a, x.w (e a) = w a.1 + z.w a.2) ∧
    (∀ s a b, x.loc.rel s (e a) (e b) ↔ ((s = 0 → a.1 = b.1) ∧ z.loc.rel s a.2 b.2))

lemma Replays.bare {K C : Type} [Field K] [Finite C] (m : Matrix C C K) (w : C → ℝ) :
    Replays (.singleLeg 0 w m) m w (.wire K Unit 0) (.prodPUnit C) := by
  refine ⟨.prodPUnit C, fun a b => ?_, fun _ => (add_zero _).symm, fun _ _ _ => ?_⟩
  · have h : (Flight.wire K Unit (0:Plane)).val a.2 b.2 = 1 := by
      let : DecidableEq Unit := Classical.typeDecidableEq _
      exact @Matrix.one_apply_eq _ _ _ _ _ _
    rw [h, mul_one]
    rfl
  · exact ⟨fun h => ⟨h,fun _ => rfl⟩, And.left⟩

abbrev blanks : Rows ℕ := .const ℕ Unit

abbrev blank (F A) : Path F A blanks :=
  fun _ _ _ _ => .wire _ Unit 0

lemma page_blank (i : ℕ) (k t H : ℝ) (n u ι) :
    page c (blank F A) i k t H n u ι = 0 := by
  refine Play.ext fun l v => ?_
  rw [get_page, map_zero, Path.ledger]
  unfold blank
  rw [Flight.drops_wire]
  exact stamp_const _ _ _ ()

variable [Fintype (Tape.Local F A)]

lemma Trade.zero (G : Gala c) (s u : ℝ) {α : Type} [Finite α] [Nonempty α] :
    Trade G s u (0 : Play c α) (fun _ _ => True) 0 := by
  have h : Play.bonus c s 0 = (0 : Play c α) := by
    refine Play.ext fun l v => ?_
    rw [map_zero]
    change cash (factor s l * 0) = _
    simp
  exact h ▸ .bonus _

lemma Trade.sum {G : Gala c} {s u : ℝ} {α : Type} [Finite α] [Nonempty α]
    {I : Type} (is : Finset I) {x : I → Play c α}
    {r : I → α → α → Prop} {b : I → ℝ}
    (h : ∀ i ∈ is, Trade G s u (x i) (r i) (b i)) :
    Trade G s u (∑ i ∈ is, x i) (fun a a' => ∀ i ∈ is, r i a a') (∑ i ∈ is, b i) := by
  classical
  induction is using Finset.induction_on with
  | empty => simpa using (Trade.zero (α := α) G s u)
  | @insert i is hi ih =>
    simp only [Finset.sum_insert hi, Finset.forall_mem_insert] at *
    exact h.1.add (ih h.2)

lemma Trade.sum_univ {G : Gala c} {s u : ℝ} {α : Type} [Finite α] [Nonempty α]
    {I : Type} [Fintype I] {x : I → Play c α}
    {r : I → α → α → Prop} {b : I → ℝ}
    (h : ∀ i, Trade G s u (x i) (r i) (b i)) :
    Trade G s u (∑ i, x i) (fun a a' => ∀ i, r i a a') (∑ i, b i) := by
  simpa using Trade.sum Finset.univ (fun i _ => h i)

lemma Clears.blank (G : Gala c) (i : ℕ) (k t H : ℝ) (n u ι) :
    Clears G (stride i) u (page c (blank F A) i k t H n u ι) 0 := by
  rw [page_blank]
  exact ⟨0, (Trade.zero ..).mono (fun _ _ _ => rfl) le_rfl, fun _ _ => ⟨0, by simp⟩,
    fun _ _ _ => by rw [map_zero, zero_add, cost_stamp_id]⟩

/-- Normal form for a grammar entry. Overview:

* Route is the trims of Flights (`air`).
* Those Flights have spin * caption decomposition (`replay`).
* Spin paid. Caption allowed. Fees.

Rows B are spin rows; X caption rows.
-/
structure Form (G : Gala c) (g : ℕ → Grid)
    {R : frame} (fee : ℝ) (x : Route (world F M A) R) where
  B : frame
  X : Rows ℕ
  air : ℕ → ∀ v : Tape.Local F A, ℝ → ∀ y : Y, Flight Plane (R y → Cp v.val.1)
  spin : Spin B F
  cap : Path F A X
  gate : (B ▣ rackReg X) ⟶ᵍ R
  trim (i v t j) : (air i v t j.toY).gene j.k = x i v t j
  replay (i v t y) : Replays (air i v t y)
    ((spin.mat y).map v.val.2) (fun a => t * spin.score y a)
    (cap i v t y) (gate y)
  matrixFee : ℝ
  captionFee : ℝ
  fees : matrixFee + captionFee = fee
  paid : spin.Paid M matrixFee
  allowed : Allowed G g captionFee cap

def Grammar.Normal (G : Gala c) (g : ℕ → Grid) (K : Grammar (world F M A)) : Prop :=
  ∀ ⦃R fee x⦄, K.OK R fee x → Nonempty (Form G g fee x)

/-- Delivery to the arithmetic comparison used in marking. -/
class Delivery : Prop where
  wins {F : NF} {M A} [Fintype (Tape.Local F A)] {c : Camp F M A}
    (_hF : Tape.FieldOK F) (_hA : A.Nonempty) (G : Gala c) (g : ℕ → Grid)
    (K : Grammar (world F M A))
    (_normal : K.Normal G g) (_closed : K.Closed)
    {τ : Type} (D : Stamp.Decor τ) (_dir : D.dir = zen)
    (_common : (c.venue D).Common) :
      Grammar.Wins (c.venue D) K

end OAI.NumberTheory.BSD.RADCOM.CT
