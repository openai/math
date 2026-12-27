module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.OfWord


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate Edge
open scoped Common.Analytic

/-- Data for an integral scaled projector. -/
structure Lantern (X : QP ℚ) where
  mass : ℕ
  pos : 0 < mass
  I : Type
  [finite : Fintype I]
  weight : I → ℤ
  spot : I → (X ⟶ X)

attribute [instance] Lantern.finite

variable {X : QP ℚ}

namespace Lantern

variable (l : Lantern X)

instance : NeZero l.mass := ⟨l.pos.ne'⟩

def signalWord : Word (X ⟶ X) := ∑ i, l.weight i • Word.single (l.spot i)

def signal : Dia.of X ⟶ᵈ Dia.of X := Dia.ofWord l.signalWord

/-- One branch of the slant morphism. -/
def fork (p : l.I × l.I) : X ⟶ X ×ᶜ X :=
  ProdCat.fork (l.spot p.1) (l.spot p.2)

def amount (p : l.I × l.I) : ℤ := l.weight p.1 * l.weight p.2

def slantWord : Word (X ⟶ X ×ᶜ X) := ∑ p, l.amount p • Word.single (l.fork p)

/-- The slant morphism. -/
def slant : Dia.of X ⟶ᵈ Dia.of (X ×ᶜ X) := Dia.ofWord l.slantWord

lemma signal_eq_sum :
    l.signal = ∑ i, l.weight i • Dia.ofHom (l.spot i) := by
  simp [signal, signalWord]

lemma slant_eq_sum :
    l.slant = ∑ p, l.amount p • Dia.ofHom (l.fork p) := by
  simp [slant, slantWord]

lemma slantWord_eq_bind :
    l.slantWord = l.signalWord.bind (fun f ↦ l.signalWord.map (ProdCat.fork f)) := by
  refine Word.ext fun M _ k ↦ ?_
  simp [slantWord, signalWord, Fintype.sum_prod_type, amount, fork, mul_smul, Finset.smul_sum]

variable {M : Type} [AddCommGroup M]

lemma run_signalWord (k : (X ⟶ X) → M) :
    l.signalWord.run k = ∑ i, l.weight i • k (l.spot i) := by
  simp [signalWord]

lemma run_slantWord (k : (X ⟶ X ×ᶜ X) → M) :
    l.slantWord.run k = ∑ p, l.amount p • k (l.fork p) := by
  simp [slantWord]

lemma all_signalWord {P : (X ⟶ X) → Prop} (h : ∀ i, P (l.spot i)) :
    l.signalWord.All P :=
  .sum fun i _ ↦ .zsmul (.single (h i)) _

lemma all_slantWord {P : (X ⟶ X ×ᶜ X) → Prop} (h : ∀ p, P (l.fork p)) :
    l.slantWord.All P :=
  .sum fun p _ ↦ .zsmul (.single (h p)) _

/-- Pulling a box product by the slant. -/
lemma slant_product {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (mu : A → B → M)
    (lhs : ∀ x x' y, mu (x+x') y = mu x y + mu x' y)
    (rhs : ∀ x y y', mu x (y+y') = mu x y + mu x y')
    (a : (X ⟶ X) → A) (b : (X ⟶ X) → B) (k : (X ⟶ X ×ᶜ X) → M)
    (h : ∀ f g, k (ProdCat.fork f g) = mu (a f) (b g)) :
    l.slantWord.run k = mu (l.signalWord.run a) (l.signalWord.run b) := by
  rw [slantWord_eq_bind, Word.apply_run _ a (g := fun x ↦ mu x _) (fun x x' ↦ lhs x x' _)]
  simp only [Word.run_bind, Word.run_map, h, Word.apply_run _ b (rhs _)]

end Lantern

variable {D t : ℕ} [NeZero D] {B : Scene (X.pt here)} {b : Book D t B}

namespace Edge.Family

variable (fam : Family X b)

/-- Signed permutations lantern. -/
@[instance_reducible]
def lantern : Lantern X where
  mass := Fintype.card (Signed t)
  pos := Fintype.card_pos
  I := Signed t
  weight i := (Signed.sign i).val
  spot := fam.turn

lemma mass_lantern : fam.lantern.mass = Fintype.card (Signed t) := rfl
lemma spot_lantern (g : Signed t) : fam.lantern.spot g = fam.turn g := rfl
lemma weight_lantern (g : Signed t) : fam.lantern.weight g = (Signed.sign g).val := rfl

lemma signalWord_lantern :
    fam.lantern.signalWord = ∑ g : Signed t, (Signed.sign g).val • Word.single (fam.turn g) :=
  rfl

lemma signal_lantern :
    fam.lantern.signal = ∑ g : Signed t, (Signed.sign g).val • Dia.ofHom (fam.turn g) :=
  fam.lantern.signal_eq_sum

@[simp] lemma turn_one : fam.turn 1 = 𝟙 X := by simp [turn]

lemma turn_mul (g h : Signed t) : fam.turn (g*h) = fam.turn h ≫ fam.turn g := by
  simp [turn, spin_mul]

instance turn_iso (g : Signed t) : IsIso (fam.turn g) := fam.spin_iso _

lemma run_signalWord_lantern {M : Type} [AddCommGroup M]
    (k : (X ⟶ X) → M) {x : M}
    (h : ∀ g, k (fam.turn g) = (Signed.sign g).val • x) :
    fam.lantern.signalWord.run k = fam.lantern.mass • x := by
  rw [signalWord_lantern, mass_lantern]
  simp [h, ← mul_smul]

lemma turn_signal (g : Signed t) :
    Dia.ofHom (fam.turn g) ≫ᵈ fam.lantern.signal =
      (Signed.sign g).val • fam.lantern.signal := by
  rw [Lantern.signal, Dia.ofHom_post_ofWord, ← map_zsmul]
  refine congrArg Dia.ofWord <| Word.ext fun M _ k ↦ ?_
  simp only [signalWord_lantern, Word.run_map, Word.run_sum, Word.run_zsmul, Word.run_single,
    ← turn_mul, Finset.smul_sum]
  conv => rhs; rw [← Equiv.sum_comp (Equiv.mulRight g)]
  simp [← mul_smul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_left_comm]
  simp

lemma signal_turn (g : Signed t) :
    fam.lantern.signal ≫ᵈ Dia.ofHom (fam.turn g) =
      (Signed.sign g).val • fam.lantern.signal := by
  rw [Lantern.signal, Dia.ofWord_post_ofHom, ← map_zsmul]
  refine congrArg Dia.ofWord <| Word.ext fun M _ k ↦ ?_
  simp only [signalWord_lantern, Word.run_map, Word.run_sum, Word.run_zsmul, Word.run_single,
    ← turn_mul, Finset.smul_sum]
  conv => rhs; rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  simp [← mul_smul, ← mul_assoc]

lemma signal_sq :
    fam.lantern.signal ≫ᵈ fam.lantern.signal = fam.lantern.mass • fam.lantern.signal := by
  nth_rw 1 [signal_lantern]
  simp [Dia.Hom.sum_post, turn_signal, ← mul_smul, mass_lantern]

end Edge.Family

/-- Action changing the marking (on the left). -/
structure Book.Deck (X : QP ℚ) {B : Scene (X.pt here)} (b : Book D t B) where
  deck : Step D → (X ⟶ X)
  deck_ch (g : Step D) (M : Label D) {x : Plane t} (hx : 0 < x.1.im) :
    (deck g).pt here (b.ch M x) = b.ch (incl D g * M) x

namespace Book.Deck

variable (d : Book.Deck X b)

omit [NeZero D] in
@[simp] lemma deck_one : d.deck 1 = 𝟙 X := by
  refine qp_ext_here fun q ↦ ?_
  obtain ⟨M, x, hx, rfl⟩ := b.onto q
  simpa using d.deck_ch 1 M hx

omit [NeZero D] in
lemma deck_mul (g h : Step D) : d.deck (g*h) = d.deck h ≫ d.deck g := by
  refine qp_ext_here fun q ↦ ?_
  obtain ⟨M, x, hx, rfl⟩ := b.onto q
  change _ = (d.deck g).pt here ((d.deck h).pt here _)
  rw [d.deck_ch _ _ hx, d.deck_ch _ _ hx, d.deck_ch _ _ hx, map_mul, mul_assoc]

instance deck_iso (g : Step D) : IsIso (d.deck g) :=
  ⟨d.deck g⁻¹, by rw [← deck_mul]; simp, by rw [← deck_mul]; simp⟩

/-- Change-of-marking lantern, one minus averaging. -/
@[instance_reducible]
def lantern : Lantern X where
  mass := Fintype.card (Step D)
  pos := Fintype.card_pos
  I := Option (Step D)
  weight
    | none => Fintype.card (Step D)
    | some _ => -1
  spot
    | none => 𝟙 X
    | some g => d.deck g

lemma mass_lantern : d.lantern.mass = Fintype.card (Step D) := rfl

lemma signalWord_lantern :
    d.lantern.signalWord = d.lantern.mass • Word.single (𝟙 X) -
      ∑ g, Word.single (d.deck g) := by
  simp [Lantern.signalWord, lantern, Fintype.sum_option, sub_eq_add_neg]

lemma signal_lantern :
    d.lantern.signal = d.lantern.mass • (Dia.of X).id - ∑ g, Dia.ofHom (d.deck g) := by
  simp [Lantern.signal, signalWord_lantern]

lemma sum_deck_signal :
    (∑ g, Dia.ofHom (d.deck g)) ≫ᵈ d.lantern.signal = 0 := by
  rw [signal_lantern, Dia.Hom.post_sub, Dia.Hom.post_nsmul, Dia.Hom.post_id, Dia.Hom.post_sum]
  have this (g) : (∑ h, Dia.ofHom (d.deck h)) ≫ᵈ Dia.ofHom (d.deck g) =
      ∑ h, Dia.ofHom (d.deck h) := by
    simp only [Dia.Hom.sum_post, ← Dia.ofHom_comp, ← deck_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h ↦ Dia.ofHom (d.deck h))
  simp [this, mass_lantern]

lemma signal_sq :
    d.lantern.signal ≫ᵈ d.lantern.signal = d.lantern.mass • d.lantern.signal := by
  nth_rw 1 [signal_lantern]
  simp [sum_deck_signal]

lemma signal_sum_deck :
    d.lantern.signal ≫ᵈ (∑ g, Dia.ofHom (d.deck g)) = 0 := by
  have h := d.signal_sq
  nth_rw 2 [signal_lantern] at h
  simpa using h

end Book.Deck

/-- Our two lantern choices for the Eisenstein extension. -/
inductive Flash (b : Book D t B) : Lantern X → Prop
  | positive (ht : 0 < t) (fam : Family X b) : Flash b fam.lantern
  | zero (ht : t = 0) (d : Book.Deck X b) : Flash b d.lantern

namespace Flash

variable {l : Lantern X}

lemma signal_sq (h : Flash b l) : l.signal ≫ᵈ l.signal = l.mass • l.signal := by
  cases h with
  | positive _ fam => exact fam.signal_sq
  | zero _ d => exact d.signal_sq

lemma spot_isIso (h : Flash b l) (i : l.I) : IsIso (l.spot i) := by
  cases h with
  | positive _ fam => exact fam.turn_iso i
  | zero _ d =>
    change Option (Step D) at i
    cases i with
    | none => exact inferInstanceAs (IsIso (𝟙 X))
    | some g => exact d.deck_iso g

end Flash

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
