module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount.Pre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Paving
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Context

/-!
# Relabeling joined contexts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount

abbrev Stack (n : ℕ) (P : Type) :=
  (Fin n → P) × (Fin n → Box (Fin n))

variable {n : ℕ} {P : Type}
  [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]

def volume (c : Stack n P) : ℝ :=
  Poles.vol c.1 * ∏ i, Twist.bandVol (c.2 i)

variable (P)

def slot : Box (Axes n) →+ Stack n P where
  toFun b := (fun i => Poles.box (b (.inl i)), fun i j => b (.inr (i,j)))
  map_zero' := Prod.ext (funext fun _ => map_zero (Poles.rect P)) rfl
  map_add' _ _ := Prod.ext (funext fun _ => map_add (Poles.rect P) _ _) rfl

lemma slot_mono : Monotone (slot (n := n) P) :=
  fun _ _ h => ⟨fun _ => Poles.box_mono (h _), fun _ _ => h _⟩

lemma slot_volume (b : Box (Axes n)) : volume (slot P b) = Paving.vol b := by
  simp [volume, slot, Poles.vol, finprod_eq_prod_of_fintype, Twist.bandVol_prod,
    Paving.vol, Axes, Fintype.prod_sum_type, Fintype.prod_prod_type]

lemma slot_inf (b b' : Box (Axes n)) :
    slot P (b ⊓ b') = slot P b ⊓ slot P b' :=
  Prod.ext (funext fun _ => Poles.box_inf _ _) rfl

lemma slot_cofinal (c : Stack n P) : ∃ b, c ≤ slot P b :=
  ⟨Sum.elim (fun i => Poles.cover (c.1 i)) (fun ij => c.2 ij.1 ij.2),
   fun i => Poles.le_box_cover (c.1 i), le_rfl⟩

lemma slot_main (i : Fin n) (r : ℝ) :
    slot P (point (Pi.single (.inl i) r)) =
      (Pi.single i (Poles.box (r,-r)), 0) := by
  apply Prod.ext
  · funext j
    by_cases h : j = i
    · simp [slot, point, h]
    · simp [slot, point, Pi.single_apply, h, Prod.mk_zero_zero]
  · funext j k
    simp [slot, point, Pi.single_apply]

variable {P} (pin : Pin →+ P)

omit [Lattice P] [Module ℝ P] [Poles P] in
def peg (i : Fin n) : Twist.Base (Fin n) →+ Stack n P where
  toFun d := (Pi.single i (pin d.1), Pi.single i d.2)
  map_zero' := by simp
  map_add' _ _ := by simp [Pi.single_add]

omit [Lattice P] [Module ℝ P] [Poles P] in
lemma peg_pin (i : Fin n) (d : Pin) :
    peg pin i (Twist.spot d) = (Pi.single i (pin d), 0) :=
  Prod.ext rfl (Pi.single_zero _)

lemma peg_fee (hpin : ∀ h, pin (h • Pin.H) = Poles.box (h,0)) (i : Fin n)
    (h : ℝ) (w : Fin n → ℝ) :
    peg pin i (Twist.fee h w) = slot P (envelope (read i) h w) := by
  apply Prod.ext
  · funext j
    by_cases hj : j = i <;>
      simp [peg, slot, envelope, read, Twist.fee, hj, hpin]
  · funext j k
    by_cases hj : j = i <;>
      simp [peg, slot, envelope, read, Twist.fee, hj]

lemma peg_point (i j : Fin n) (r : ℝ) :
    peg pin i (Twist.point j r) = slot P (spot i j r) := by
  apply Prod.ext
  · funext k
    simp [peg, slot, spot, point, Pi.single_apply, Twist.point_fst, Prod.mk_zero_zero]
  · funext k l
    by_cases hk : k = i <;> by_cases hl : l = j <;>
      simp [peg, slot, spot, point, Twist.point, Pi.single_apply, hk, hl, Prod.mk_zero_zero]

lemma spot_zero (i j : Fin n) : spot i j 0 = 0 := by
  funext k
  simp [spot, point]

lemma spot_neg (i j : Fin n) (r : ℝ) : spot i j (-r) = -spot i j r := by
  funext k
  simp [spot, point, Pi.single_neg]

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount
