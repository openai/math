module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Chip
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Dye
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Amp

/-!
# Chip mass and degree

From probability units to actual units via slot count. This is at an
individual grade (still to be multiplied by the grade weight).

Additivity for packing follows from the amplification lemmas.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting.Chip
open OAI.NumberTheory.HeckeWeil AR G C02

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A B C : S.F}
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]

open scoped Classical in
def mass (x : Chip S A ι) : ℝ :=
  if h : Nonempty ι then Fintype.card ι * len (x.tile.row h) else 0

def Reg (x : Chip S A ι) : Prop := ∀ h, S.h (x.tile.row h) ≠ ⊤

open scoped Classical in
/-- Degree on regular chips. -/
def deg (d : Dye S A ι) (x : Chip S A ι) : ℝ :=
  if h : Nonempty ι then Fintype.card ι * S.val (d.ref h) (x.tile.row h) else 0

lemma mass_eq (x : Chip S A ι) (h : Nonempty ι) :
    x.mass = Fintype.card ι * len (x.tile.row h) := dite_eq_left h

lemma reg_iff (x : Chip S A ι) (h : Nonempty ι) :
    x.Reg ↔ S.h (x.tile.row h) ≠ ⊤ := ⟨fun r => r h, fun r _ => r⟩

lemma deg_eq (d : Dye S A ι) (x : Chip S A ι) (h : Nonempty ι) :
    deg d x = Fintype.card ι * S.val (d.ref h) (x.tile.row h) := dite_eq_left h

section
variable [IsEmpty ι]

lemma mass_empty (x : Chip S A ι) : x.mass = 0 := dite_eq_right (not_nonempty_iff.mpr ‹_›)
lemma reg_empty (x : Chip S A ι) : x.Reg := fun h => isEmptyElim h.some
lemma deg_empty (d : Dye S A ι) (x : Chip S A ι) : deg d x = 0 :=
  dite_eq_right (not_nonempty_iff.mpr ‹_›)

end

@[simp] lemma mass_bot : (⊥ : Chip S A ι).mass = 0 := by simp [mass]

@[simp] lemma mass_top : (⊤ : Chip S A ι).mass = Fintype.card ι := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [mass_empty]
  | inr h => rw [mass_eq _ h]; simp; exact Lat.rate_one _

lemma mass_val (x y : Chip S A ι) :
    (x ⊓ y).mass + (x ⊔ y).mass = x.mass + y.mass := by
  unfold mass
  split
  · simp [← mul_add, len_val]
  · rfl

lemma mass_mono : Monotone (mass : Chip S A ι → ℝ) := by
  intro x y h
  unfold mass
  split
  · exact mul_le_mul_of_nonneg_left (len_mono (h _)) (Nat.cast_nonneg _)
  · exact le_rfl

lemma Clean.reg {x : Chip S A ι} (h : x.Clean) : x.Reg := by
  intro k
  rw [h k]
  exact WithTop.coe_ne_top

@[simp] lemma reg_top : (⊤ : Chip S A ι).Reg := clean_top.reg
@[simp] lemma reg_bot : (⊥ : Chip S A ι).Reg := clean_bot.reg

lemma Clean.deg {x : Chip S A ι} (h : x.Clean) : deg 0 x = 0 := by
  unfold Chip.deg
  split
  · simp [Stage.val, h _]
  · rfl

lemma deg_nonpos (x : Chip S A ι) : deg 0 x ≤ 0 := by
  unfold deg
  split
  · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (S.val_zero_nonpos _)
  · exact le_rfl

@[simp] lemma deg_bot (d : Dye S A ι) : deg d ⊥ = 0 := by simp [deg]

@[simp] lemma deg_zero_top : deg (0 : Dye S A ι) ⊤ = 0 := clean_top.deg

lemma deg_mono {d e : Dye S A ι} (h : d ≤ e) (x : Chip S A ι) :
    deg d x ≤ deg e x := by
  unfold deg
  split
  · exact mul_le_mul_of_nonneg_left (S.val_mono (d.valid _) (e.valid _)
      (fun v => h v _) (x.ind _).1) (Nat.cast_nonneg _)
  · exact le_rfl

lemma deg_inc_le {d e : Dye S A ι} {t : P → ℝ} (ht : Set.Finite {v | t v ≠ 0})
    (h : ∀ v, e.hue v ≤ (d.hue v).slide (t v)) {x y : Chip S A ι} (k : x ≤ y) :
    deg e y - deg d y - (deg e x - deg d x) ≤ (∑ᶠ v, ν v * t v) * (y.mass - x.mass) := by
  unfold deg mass
  split
  · rw [← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub, mul_left_comm (∑ᶠ v, _)]
    exact mul_le_mul_of_nonneg_left (S.val_inc_le (d.valid _) (e.valid _) ht
      (fun v => h v _) (k _)) (Nat.cast_nonneg _)
  · simp

lemma deg_indep (d a b o : Dye S A ι)
    (h : ∀ v, d.hue v = a.hue v ∧ o.hue v = b.hue v ∨
      d.hue v = b.hue v ∧ o.hue v = a.hue v)
    (x : Chip S A ι) :
    deg d x + deg o x = deg a x + deg b x := by
  classical
  rcases isEmpty_or_nonempty ι with e|k
  · simp [deg_empty]
  simp only [fun z => deg_eq z x k, ← mul_add]
  congr 1
  obtain ⟨s,hd,ha,hb,ho⟩ := ((d.valid k).prize.and ((a.valid k).prize.and
    ((b.valid k).prize.and (o.valid k).prize))).exists
  simp only [Stage.val, hd, ha, hb, ho, sub_add_sub_comm, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  simp only [Dye.ref]
  rcases h v with e|e
  · rw [e.1,e.2]
  · rw [e.1,e.2,add_comm]

section action
variable [Polished S.X] [Cell.ExactTheory]
  (σ : ι ≃ κ) (g : ι → (A ⟶ᵍ A))

lemma reg_line (x : Chip S A ι) :
    (map (Wire.line σ g) x).Reg ↔ x.Reg := by
  unfold Reg
  simp only [tile_line,Tile.row_act,S.h_act]
  exact ⟨fun r h => r (h.map σ), fun r _ => r _⟩

lemma deg_line (d : Dye S A ι) (x : Chip S A ι) :
    deg (Dye.act σ g d) (map (Wire.line σ g) x) = deg d x := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have : IsEmpty κ := ⟨fun j => h.false (σ.symm j)⟩
    simp [deg_empty]
  | inr h =>
    rw [deg_eq _ _ (h.map σ), deg_eq _ _ h, Fintype.card_congr σ, tile_line,
      Tile.row_act]
    exact congrArg _ (S.val_act _ (d.ref h) _)

end action

variable {D : Type*} {I : D → Type} {e : ∀ p, I p → κ}

private lemma sum_live (he : Divides e) (f : D → ℝ) (hf : ∀ p, IsEmpty (I p) → f p = 0) :
    ∑ᶠ p, f p = ∑ p : he.live, f p := by
  rw [← Finset.attach_eq_univ, Finset.sum_attach]
  exact finsum_eq_sum_of_support_subset _ (fun p hp =>
    (he.mem_live p).mpr (by_contra fun h => hp (hf p (not_nonempty_iff.mp h))))

private lemma ne_live (he : Divides e) (p : he.live) : Nonempty (I p) :=
  (he.mem_live p).mp p.2

private lemma empty_live (he : Divides e) [IsEmpty κ] : IsEmpty ↥he.live :=
  ⟨fun p => isEmptyElim (e p (ne_live he p).some)⟩

private lemma div_live (he : Divides e) :
    Divides (fun p : he.live => e p) :=
  he.restrict _ (fun p => (he.mem_live p).mpr)

variable [Polished S.X] [∀ p, Fintype (I p)]

lemma mass_pack (he : Divides e) (x : ∀ p, Chip S A (I p)) (y)
    (h : ∀ p, Part (e p) (x p) y) :
    y.mass = ∑ᶠ p, (x p).mass := by
  rw [sum_live he _ (fun _ _ => mass_empty _)]
  cases isEmpty_or_nonempty κ with
  | inl _ =>
    have := empty_live he
    simp [mass_empty]
  | inr k =>
    rw [mass_eq y k]
    simp only [fun p : he.live => mass_eq (x p) (ne_live he p)]
    exact Row.len_pack (T := fun p => tray _ (ne_live he p)) (div_live he) (y.tile.row k)
      (y.tile.cap k) (fun p => (x p).tile.row (ne_live he p)) (fun p => h p _)

lemma reg_pack (he : Divides e) (x : ∀ p, Chip S A (I p)) (y)
    (h : ∀ p, Part (e p) (x p) y) :
    y.Reg ↔ ∀ p, (x p).Reg := by
  rcases isEmpty_or_nonempty κ with k|k
  · exact iff_of_true (reg_empty _) (fun p hp => isEmptyElim (e p hp.some))
  rw [reg_iff y k, Row.finite_pack S (T := fun p => tray _ (ne_live he p)) (div_live he)
    (y.tile.row k) (y.tile.cap k) (fun p => (x p).tile.row (ne_live he p)) (fun p => h p _)]
  exact ⟨fun t p hp => t ⟨p,(he.mem_live p).mpr hp⟩, fun t p => t p _⟩

lemma deg_pack [∀ v, Polished (S.Y v)] (he : Divides e)
    (x : ∀ p, Chip S A (I p)) (y) (h : ∀ p, Part (e p) (x p) y)
    (d : ∀ p, Dye S A (I p)) (z) (r : ∀ p, Dye.Part (e p) (d p) z)
    (hy : y.Reg) :
    deg z y = ∑ᶠ p, deg (d p) (x p) := by
  rw [sum_live he _ (fun _ _ => deg_empty _ _)]
  cases isEmpty_or_nonempty κ with
  | inl _ =>
    have := empty_live he
    simp [deg_empty]
  | inr k =>
    rw [deg_eq z y k]
    simp only [fun p : he.live => deg_eq (d p) (x p) (ne_live he p)]
    exact Row.val_pack S (T := fun p => tray _ (ne_live he p)) (div_live he) (y.tile.row k)
      (y.tile.cap k) (hy k) (z.ref k) (z.valid k)
      (fun p => (x p).tile.row (ne_live he p)) (fun p => h p _)
      (fun p => (d p).ref (ne_live he p)) (fun p => (d p).valid _) (fun p v => r p v _)

end OAI.NumberTheory.BSD.RADCOM.C03.Casting.Chip
