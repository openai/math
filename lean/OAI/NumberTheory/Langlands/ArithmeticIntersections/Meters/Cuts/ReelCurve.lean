module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pi
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Mosaic

/-!
# Raw clips: paired-state energies at one scale

A Clip in this development has real price and records the center. We take such
Clip sequences guarding eventually and with asymptotic pair prices, called
curves here. In this file: one scale, one pair. The normalization is useful
for repeated clips.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Real Measurements

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

namespace Cuts
variable [Finite L] [Finite L'] (c : LocalScene p N)

/-- A real-price state holding the label at center. -/
structure Clear (x : State c.D.data L) : Prop where
  center : c.D.record (0,0) id ≤ x
  real : (x.val.price.toReal : EReal) = x.val.price

/-- Pair state at displacement H. -/
def both (H : ℝ) (x y : State c.D.data L) : State c.D.data L :=
  x ⊔ c.D.vertState H y

def bill (H : ℝ) (x y : State c.D.data L) :=
  4 * H * ((both c H x y).val.price.toReal
    - (x.val.price.toReal + y.val.price.toReal)/2
    - H * log (Nat.card L))

lemma both_zero_self (x : State c.D.data L) :
    both c 0 x x = x := by
  have : c.D.vertState 0 x = x := State.ext (c.D.vert_zero _)
  rw [both, this, sup_idem]

structure Link (H : ℝ) (x y : State c.D.data L) : Prop where
  left : Clear c x
  right : Clear c y
  seam : Clear c (both c H x y)


variable {c} {x y : State c.D.data L} {x' y' : State c.D.data L'} {H : ℝ}

lemma both_pull (f : L' → L) :
    (both c H x y).pull f = both c H (x.pull f) (y.pull f) := by
  rw [both, State.pull_sup, both, Scene.vertState_pull]

lemma price_pull (e : L' ≃ L) :
    (x.pull e).val.price = x.val.price :=
  Probe.price_pull_equiv ..

lemma Clear.pull (h : Clear c x) (e : L' ≃ L) : Clear c (x.pull e) where
  center :=
    calc
      _ ≤ c.D.record (0,0) e := c.D.record_le _ (fun _ _ he => e.injective he)
      _ = _ := (c.D.pull_record _ id _).symm
      _ ≤ _ := State.pull_mono _ h.center
  real := by rw [price_pull]; exact h.real

lemma Link.pull (h : Link c H x y) (e : L' ≃ L) :
    Link c H (x.pull e) (y.pull e) :=
  ⟨h.left.pull _, h.right.pull _, by rw [← both_pull]; exact h.seam.pull _⟩

lemma bill_pull (e : L' ≃ L) :
    bill c H (x.pull e) (y.pull e) = bill c H x y := by
  rw [bill, ← both_pull, price_pull, price_pull, price_pull, Nat.card_congr e, bill]

/-- Two independent coordinates. -/
def twin {D : ProbeData} (x : State D L) (x' : State D L') :
    State D (L × L') :=
  x.pull Prod.fst ⊔ x'.pull Prod.snd


lemma both_twin : both c H (twin x x') (twin y y') = twin (both c H x y) (both c H x' y') := by
  unfold both twin
  rw [map_sup, Scene.vertState_pull, Scene.vertState_pull, State.pull_sup, State.pull_sup]
  exact sup_sup_sup_comm ..

lemma price_twin : (twin x x').val.price = x.val.price + x'.val.price :=
  Probe.price_prod ..

lemma Clear.price_twin (h : Clear c x) (h' : Clear c x') :
    (twin x x').val.price = ((x.val.price.toReal + x'.val.price.toReal : ℝ) : EReal) := by
  rw [Cuts.price_twin, EReal.coe_add, h.real, h'.real]

lemma Clear.twin (h : Clear c x) (h' : Clear c x') : Clear c (twin x x') where
  center := by
    have he : _ = _ := c.D.record_prod (0,0) (Prod.fst : L × L' → _) Prod.snd
    exact he.le.trans (sup_le_sup (by simpa using State.pull_mono (Prod.fst : L × L' → _) h.center)
      (by simpa using State.pull_mono (Prod.snd : L × L' → _) h'.center))
  real := by rw [h.price_twin h', EReal.toReal_coe]

lemma Link.twin (h : Link c H x y) (h' : Link c H x' y') :
    Link c H (twin x x') (twin y y') :=
  ⟨h.left.twin h'.left, h.right.twin h'.right, by rw [both_twin]; exact h.seam.twin h'.seam⟩


lemma Link.bill_twin [Nonempty L] [Nonempty L'] (h : Link c H x y) (h' : Link c H x' y') :
    bill c H (Cuts.twin x x') (Cuts.twin y y') = bill c H x y + bill c H x' y' := by
  unfold bill
  rw [both_twin, h.seam.price_twin h'.seam, h.left.price_twin h'.left,
    h.right.price_twin h'.right, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe,
    Nat.card_prod, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  ring

variable {I : Type} {X : I → Type} [∀ i, Finite (X i)]

/-- Independent coordinates. -/
def crowd [Finite I] {D : ProbeData} (x : ∀ i, State D (X i)) :
    State D (∀ i, X i) :=
  ⨆ i, (x i).pull (fun w => w i)

lemma both_crowd [Finite I] (x y : ∀ i, State c.D.data (X i)) :
    both c H (crowd x) (crowd y) = crowd (fun i => both c H (x i) (y i)) := by
  simp only [both, crowd, OrderIso.map_iSup, Scene.vertState_pull, State.pull_sup, iSup_sup_eq]

lemma price_crowd [Fintype I] (x : ∀ i, State c.D.data (X i))
    (h : ∀ i, Clear c (x i)) :
    (crowd x).val.price = ((∑ i, (x i).val.price.toReal : ℝ) : EReal) := by
  let f : ℝ →+ EReal := ⟨⟨_, EReal.coe_zero⟩, EReal.coe_add⟩
  rw [crowd, State.price_pi]
  exact (map_sum f _ _ |>.trans (Finset.sum_congr rfl fun i _ => (h i).real)).symm

lemma Clear.crowd [Finite I] {x : ∀ i, State c.D.data (X i)}
    (h : ∀ i, Clear c (x i)) : Clear c (crowd x) where
  center := by
    rw [Scene.record_pi_id]
    exact iSup_mono fun i => by
      simpa using State.pull_mono (fun w : ∀ i, X i => w i) (h i).center
  real := by
    let := Fintype.ofFinite I
    rw [price_crowd _ h, EReal.toReal_coe]

lemma Link.crowd [Finite I] {x y : ∀ i, State c.D.data (X i)}
    (h : ∀ i, Link c H (x i) (y i)) :
    Link c H (crowd x) (crowd y) :=
  ⟨.crowd (fun i => (h i).left), .crowd (fun i => (h i).right),
    by rw [both_crowd]; exact .crowd fun i => (h i).seam⟩

lemma Link.bill_crowd [Fintype I] [∀ i, Nonempty (X i)]
    {x y : ∀ i, State c.D.data (X i)}
    (h : ∀ i, Link c H (x i) (y i)) :
    bill c H (Cuts.crowd x) (Cuts.crowd y) = ∑ i, bill c H (x i) (y i) := by
  unfold bill
  rw [both_crowd, price_crowd _ (fun i => (h i).seam), price_crowd _ (fun i => (h i).left),
    price_crowd _ (fun i => (h i).right)]
  simp only [EReal.toReal_coe]
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.mul_sum]

end Cuts

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
