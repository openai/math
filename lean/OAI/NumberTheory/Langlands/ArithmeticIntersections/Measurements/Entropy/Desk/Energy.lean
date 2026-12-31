module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Print
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Attach
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic

/-!
# Starter pins, payloads, energy

Pins in a stack have energy defined as a forward-copy price slope.
Payloads shipped to a pin can be fresh-attached without increasing
the old energies (leverage by extrapolating the query).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]

def Pin (A : Stack V L) (b : Post) (x : Code L) : Prop :=
  ∀ σ t, b.send x σ 0 ≤ A σ t

/-- A payload sized by one distance. -/
abbrev Payload (V : Venue) (L : Type) [Finite L] := ℝ → Pad V L

structure Safe (P : Payload V L) (x : Code L) : Prop where
  shape : Shape P
  zero : P 0 ≤ axis x 0
  cost (t : ℝ) : 0 ≤ t → ∃ C, Pays (axis x 0) (P t) C

structure Postage (P : Payload V L) (x : Code L) (fee : ℝ) : Prop extends Safe P x where
  compare (t : ℝ) : 0 < t → ∀ E, E.Nonempty →
    V.M.Compare E (fun _ => (P t).pack) (P t).pack fee

def deliver (b : Post) (P : Payload V L) : Piece V L :=
  fun a => (P a.2).vert (b.clock.read a.1)

def append (A : Stack V L) (b : Post) (P : Payload V L) (n : ℕ) : Stack V L :=
  attach A (deliver b P) n

structure Fresh (A : Stack V L) (b : Post) (n : ℕ) : Prop where
  stack : Scale.Uses n A
  time : Scale.Uses n b.clock.read

variable {A B : Stack V L} {b c : Post} {x y : Code L} {P : Payload V L} {n : ℕ}

lemma Sound.fresh (h : Sound A) (b : Post) : ∀ᶠ n in atTop, Fresh A b n :=
  (h.sparse.and b.clock.sparse).mono fun _ h => ⟨h.1,h.2⟩

lemma le_append : A ≤ append A b P n :=
  fun _ _ => le_sup_left

lemma Pin.mono (h : Pin A b x) (hle : y ≤ x) : Pin A b y :=
  fun σ t => (b.mono hle σ 0).trans (h σ t)

lemma Pin.more (h : Pin A b x) (hle : A ≤ B) : Pin B b x :=
  fun σ t => (h σ t).trans (hle σ t)

namespace Safe

lemma mono (h : Safe P y) (hle : y ≤ x) : Safe P x where
  shape := h.shape
  zero := h.zero.trans (record_mono _ hle)
  cost t ht := (h.cost t ht).imp fun _ hp => hp.have_more (record_mono _ hle)

lemma cost_vert (h : Safe P x) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C, ∀ u, Pays (axis x u) ((P t).vert u) C :=
  (h.cost _ ht).imp fun _ hp u => by simpa [vert_axis] using hp.vert u

lemma pays (h : Safe P x) (pin : Pin A b x) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C, ∀ σ d, Pays (A σ d) (deliver b P (σ,t)) C :=
  (h.cost_vert ht).imp fun _ hp σ d => (hp _).have_more
    (by simpa [Post.send] using pin σ d)

lemma shape_deliver (h : Safe P x) (b) :
    Shape (deliver b P) :=
  (h.shape.pre Prod.snd (by intros; rfl) (by intros; rfl)).vert
    (b.clock.val.comp (LinearMap.fst ..))

lemma fits (h : Safe P x) (pin : Pin A b x) (fresh : Fresh A b n) :
    Fits A (deliver b P) n where
  shape := h.shape_deliver b
  old := fresh.stack
  uses := fun _ _ k => by simp [deliver, fresh.time k]
  zero σ := sup_eq_left.mpr (by
    simpa [vert_axis,deliver]
      using (Pad.vert_mono h.zero (b.clock.read σ)).trans
        (by simpa [vert_axis,Post.send] using pin σ 0))

lemma stable (h : Safe P x) (b n) :
    Stable (fun σ _ => deliver b P (σ,σ n)) :=
  ((h.shape_deliver b).pre (fun σ => (σ,σ n)) (by intros; rfl) (by intros; rfl)).stable
    (b.clock.sparse.map₂ (Sparse.coord n) (fun d t => (P t).vert d))

lemma append_sound (h : Safe P x) (s : Sound A) :
    Sound (append A b P n) :=
  s.sup (h.stable b n)

end Safe

lemma Postage.afford {fee} (h : Postage P x fee) (pin : Pin A b x)
    (fresh : Fresh A b n) (s : Sound A) :
    Affordable A (deliver b P) n fee where
  toFits := h.fits pin fresh
  bound t ht := (h.pays pin ht).imp fun _ hp d hd =>
    .of_forall fun σ => (hp σ d).add (s.nice _ _ hd) ((h.shape_deliver b).ok _)
  compare := by
    let p : Nat.Primes := ⟨2,Nat.prime_two⟩
    filter_upwards [eventually_ge_atTop ({p} : Finset _)] with E hE
    filter_upwards [(Scale.tendsto_coord n).eventually (eventually_gt_atTop 0)] with σ ht
    exact (h.compare _ ht E ⟨p,hE (Finset.mem_singleton_self _)⟩).vert _

/-- Copy payload. -/
def copy (b : Post) (x : Code L) : Payload V L :=
  fun t => axis x (b.pole.sign*t)

@[simp] lemma deliver_copy (b : Post) (x : Code L) (σ t) :
    deliver (V := V) b (copy b x) (σ,t) = b.send x σ t := by
  simp [deliver,copy,vert_axis,Post.send,Post.time,add_comm]

def query (A : Stack V L) (b : Post) (x : Code L) (σ : Scale) (d : ℝ) :=
  A σ 0 ⊔ b.send x σ d

def increment (A : Stack V L) (b : Post) (x : Code L) (σ : Scale) (d : ℝ) :=
  (query A b x σ d).rate - (A σ 0).rate

lemma query_nice (s : Sound A) (σ d) : (query A b x σ d).Nice :=
  (s.base σ).sup (b.ok ..)

lemma fitted_copy (σ t) : fitted A (deliver b (copy b x)) σ t = query A b x σ t := by
  simp [fitted,query]

def energy (A : Stack V L) (b : Post) (x : Code L) :=
  limUnder through (fun σ => increment A b x σ 1)

def reveal (A : Stack V L) (b : Post) (x : Code L) (n : ℕ) :=
  append A b (copy b x) n

lemma reveal_eq (σ d) :
    reveal A b x n σ d = A σ d ⊔ b.send x σ (σ n) := by
  simp [reveal,append,attach]

lemma le_reveal : A ≤ reveal A b x n := le_append

lemma pin_next : Pin (reveal A b x n) (b.next n) x := by
  intro σ t
  rw [Post.send_next,add_zero,reveal_eq]
  exact le_sup_right

variable [Nonempty L]

lemma postage_copy (b : Post) (x : Code L) :
    Postage (V := V) (copy b x) x 0 where
  shape := (shape_axis x).pre _ (by intros; ring) (by intros; simp; ring)
  zero := by simp [copy]
  cost t _ := by simp only [copy,axis_eq]; exact ⟨_,pay_record _ _ _ _⟩
  compare t _ E _ := by simp only [copy,axis_eq]; exact compare_record ..

lemma Sound.reveal (s : Sound A) :
    Sound (reveal A b x n) :=
  (postage_copy ..).append_sound s

namespace Pin

lemma tends (pin : Pin A b x) (s : Sound A) {d} (hd : 0 ≤ d) :
    Tendsto (fun σ => increment A b x σ d) through (𝓝 (d * energy A b x)) := by
  obtain ⟨n,f⟩ := (s.fresh b).exists
  obtain ⟨e,h⟩ := ((postage_copy b x).fits pin f).exists_slope s
  simp_rw [fitted_copy] at h
  rw [energy]
  unfold increment
  rw [ (h 1 zero_le_one).limUnder_eq, one_mul]
  exact h d hd

lemma tends_one (pin : Pin A b x) (s : Sound A) :
    Tendsto (fun σ => increment A b x σ 1) through (𝓝 (energy A b x)) := by
  simpa using pin.tends s zero_le_one

lemma energy_nonneg (pin : Pin A b x) (s : Sound A) : 0 ≤ energy A b x :=
  ge_of_tendsto (pin.tends_one s) (.of_forall fun σ =>
    sub_nonneg.mpr ((s.base σ).rate_mono (query_nice s ..) le_sup_left))

lemma energy_mono (pin : Pin A b x) (s : Sound A) (le : y ≤ x) :
    energy A b y ≤ energy A b x :=
  le_of_tendsto_of_tendsto' ((pin.mono le).tends_one s) (pin.tends_one s)
    (fun σ => sub_le_sub_right ((query_nice s σ 1).rate_mono
      (query_nice s σ 1) (sup_le_sup le_rfl (b.mono le _ _))) _)

end Pin

namespace Safe

variable (h : Safe P x) (s : Sound A) (pin : Pin A b x) (atY : Pin A c y)
include h s pin atY

private lemma bound (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu : 0 ≤ u) :
    let f σ d := (fitted A (deliver b P) σ t ⊔ c.send y σ d).rate
    Reaches through (fun σ => f σ u - f σ (u+1)) (-energy A c y) := by
  intro f
  obtain ⟨K,hK⟩ := h.pays pin ht
  have nn σ d : (fitted A (deliver b P) σ t ⊔ c.send y σ d).Nice :=
    ((s.base σ).sup ((h.shape_deliver b).ok _)).sup (c.ok ..)
  apply credit_shift through f _ (K + u * energy A c y)
  · intro D hD
    rw [mul_one]
    intro ε he
    filter_upwards [Reaches.of_tendsto (atY.tends s (add_nonneg hu hD.le)).neg _ he]
      with σ hσ
    have hlo : (A σ 0).rate ≤ f σ u :=
      (s.base σ).rate_mono (nn ..) (le_sup_of_le_left le_sup_left)
    have hi : f σ (u + D) ≤ (query A c y σ (u+D)).rate + K := by
      dsimp only [f,fitted]
      rw [sup_right_comm]
      exact ((hK σ 0).have_more le_sup_left).add (query_nice s ..) ((h.shape_deliver b).ok _)
    dsimp only [increment] at hσ
    linarith
  · exact fun z d hz => .of_forall fun σ =>
      ((Pad.arc_const _ _).sup (c.arc y σ z u d)).rate_bound hz (nn ..) (nn ..) (nn ..)

private lemma reach (fresh : Fresh A b n) (freshY : Fresh A c n)
    (d : Post) (u : ℝ → ℝ) (hu : ∀ t, 0 ≤ t → 0 ≤ u t)
    (he : ∀ σ t, d.time σ t = c.time σ (u (σ n)+t))
    (pd : Pin (append A b P n) d y) :
    energy (append A b P n) d y ≤ energy A c y := by
  let f σ t z := (fitted A (deliver b P) σ t ⊔ c.send y σ z).rate
  have hr := Reaches.fresh (F := fun σ t => f σ t (u t) - f σ t (u t+1)) n
    (fun σ δ k => by simp [f,(h.fits pin fresh).fitted_uses k,Post.send,Post.time,freshY.time k])
    ((eventually_ge_atTop 0).mono fun _ ht => h.bound s pin atY _ ht _ (hu _ ht))
  rw [← neg_le_neg_iff]
  apply Reaches.le _ (pd.tends_one (h.append_sound s)).neg
  refine hr.mono (.of_forall fun σ => ?_)
  have e (t) : d.send (V := V) y σ t = c.send y σ (u (σ n)+t) := by simp [Post.send,he]
  have h₀ := pd σ 0
  rw [e, add_zero] at h₀
  simp only [increment, query, e, neg_sub, f, ← show
    append A b P n σ 0 = fitted A (deliver b P) σ (σ n) from rfl,
    sup_eq_left.mpr h₀, le_refl]

lemma reduce (fresh : Fresh A b n) (freshY : Fresh A c n) :
    energy (append A b P n) c y ≤ energy A c y :=
  h.reach s pin atY fresh freshY c (fun _ => 0) (by simp) (by simp) (atY.more le_append)

end Safe

lemma Pin.energy_next_le (pin : Pin A b x) (s : Sound A)
    (fresh : Fresh A b n) (le : y ≤ x) :
    energy (reveal A b x n) (b.next n) y ≤ energy A b y :=
  (postage_copy b x).reach s pin (pin.mono le) fresh fresh _ id
    (fun _ => id) (b.time_next n) (pin_next.mono le)

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
