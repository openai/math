module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Echo.Music
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Forms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Echo.Couplet

/-!
## Signal on smooth forms and its signed/fresh image

Concentration and echo both use the action of the signal:
on genuine global smooth forms, including before passing to
cohomology. For positive vertical dimension use signed permutation
symmetry; at zero use the trace-free part under deck changes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate
open scoped Common.Analytic

variable {D t : ℕ} [NeZero D]
variable {X : QP ℚ} {b : Book D t (X.scene here)} {l : Lantern X}

open Edge ProdCat

namespace Echo

variable {Y Z : QP ℚ}

/-- Evaluation cast to the standard dR types. -/
abbrev hear (f : Dia.of X ⟶ᵈ Dia.of Y) : (tones Y).Hom (tones X) :=
  listen music f

lemma hear_post (f : Dia.of X ⟶ᵈ Dia.of Y) (g : Dia.of Y ⟶ᵈ Dia.of Z) (a) :
    hear (f ≫ᵈ g) a = hear f (hear g a) := by
  exact listen_post music f g a

lemma hear_smul (f : Dia.of X ⟶ᵈ Dia.of Y) (c : ℂ) (a : tones Y) :
    hear f (c • a) = c • hear f a :=
  listen_smul music f c a

lemma hear_zsmul (f : Dia.of X ⟶ᵈ Dia.of Y) (z : ℤ) (a : tones Y) :
    hear (z • f) a = z • hear f a := by
  exact listen_zsmul music f z a

lemma hear_word (w : Word (X ⟶ Y)) (a) :
    hear (Dia.ofWord w) a = w.run fun f => row f a := listen_word music w a

lemma hear_ofHom (f : X ⟶ Y) : hear (Dia.ofHom f) = row f := listen_ofHom music f

abbrev beat (l : Lantern X) := hear l.signal

lemma beat_sum (l : Lantern X) (a) :
    beat l a = ∑ i, l.weight i • row (l.spot i) a := by
  rw [beat, Lantern.signal, hear_word, l.run_signalWord]

lemma row_val (f : X ⟶ Y) (a) : (row f a).val = ear f a.val := rfl

lemma row_id (a : tones X) : row (𝟙 X) a = a := music.pull_id _ _

lemma row_row (f : X ⟶ Y) (g : Y ⟶ Z) (a) :
    row f (row g a) = row (f ≫ g) a := (music.pull_comp ..).symm

lemma row_smul (f : X ⟶ Y) (c : ℂ) (a) :
    row f (c • a) = c • row f a := Stage.dRPull_linear _ _ _ _ _

lemma row_mul (f : X ⟶ Y) (a a') :
    row f (a * a') = row f a * row f a' := Stage.dRPull_mul ..

/-- Intertwining the signal and the slant. -/
lemma slant_mul (l : Lantern X) (a a' : tones X) :
    hear l.slant (row (fst X X) a * row (snd X X) a') =
      beat l a * beat l a' := by
  rw [Lantern.slant, hear_word, beat, Lantern.signal, hear_word, hear_word]
  refine l.slant_product (· * ·) add_mul mul_add _ _ _ (fun f g => ?_)
  rw [row_mul, row_row, row_row]

/-- Pull on dR along a diagrammatic sum of morphisms. -/
lemma hear_sum {J : Type} [Fintype J] (f : J → (X ⟶ Y)) (a : tones Y) :
    hear (∑ i, Dia.ofHom (f i)) a = ∑ i, row (f i) a := by
  exact listen_sum music f a

lemma hear_zero (a : tones X) :
    hear (X := X) 0 a = 0 := by
  exact listen_zero music a

lemma accent_iff (fam : Family X b) (a : tones X) :
    b.Accent a.val ↔ ∀ g, row (fam.turn g) a = (Signed.sign g : ℤ) • a := by
  rw [b.accent_iff_turn (fun g => (fam.turn g).pt here)
    (fun g => ((fam.turn g).hol_pt here).smooth)
    (fun g M _ hx => fam.turn_ch g M hx)]
  apply forall_congr'
  intro g
  rw [← Subtype.val_inj, Stage.dR_zsmul_val]
  rfl

lemma fresh_iff (d : Book.Deck X b) (a : tones X) :
    b.Fresh a.val ↔ ∑ g, row (d.deck g) a = 0 := by
  rw [b.fresh_iff_step (fun g => (d.deck g).pt here)
    (fun g => ((d.deck g).hol_pt here).smooth)
    (fun g M _ hx => d.deck_ch g M hx)]
  symm
  rw [← Subtype.val_inj, Stage.dR_sum_val]
  rfl

lemma accent_beat (fam : Family X b) (a : tones X) :
    b.Accent (beat fam.lantern a).val := by
  rw [accent_iff fam]
  intro g
  rw [← hear_ofHom, beat]
  rw [← hear_post, fam.turn_signal, hear_zsmul]

lemma fresh_beat (d : Book.Deck X b) (a : tones X) :
    b.Fresh (beat d.lantern a).val := by
  rw [fresh_iff d, ← hear_sum, beat, ← hear_post, d.sum_deck_signal, hear_zero]

omit [NeZero D] in
private lemma accent_zero {b : Book D 0 (X.scene here)} (a : (hall X).Form) :
    b.Accent a := by
  intro g M x _
  have : g = 1 := by ext i <;> exact Fin.elim0 i
  subst g
  have e : ((Signed.page (1 : Signed 0)) : Plane 0 → Plane 0) = (fun x => x) :=
    funext fun _ => Signed.page_one _
  rw [e, Stage.pull_id]
  simp

lemma beat_range (h : Flash b l) (a : tones X) :
    b.Accent (beat l a).val ∧ (t = 0 → b.Fresh (beat l a).val) := by
  cases h with
  | positive ht fam => exact ⟨accent_beat fam a, fun e => (ht.ne' e).elim⟩
  | zero ht d =>
      subst t
      exact ⟨accent_zero _, fun _ => fresh_beat d a⟩

lemma resound (h : Flash b l) (a : tones X)
    (ha : b.Accent a.val) (hf : t=0 → b.Fresh a.val) :
    beat l a = (l.mass:ℂ) • a := by
  rw [beat, Lantern.signal, hear_word, Nat.cast_smul_eq_nsmul]
  cases h with
  | positive ht fam =>
      exact fam.run_signalWord_lantern _ ((accent_iff fam a).mp ha)
  | zero ht d =>
      have ht := (fresh_iff d a).mp (hf ht)
      simp [d.signalWord_lantern, ht]


end Echo

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
