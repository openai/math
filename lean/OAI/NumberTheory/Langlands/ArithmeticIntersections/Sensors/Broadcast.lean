module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Square
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Monitor
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.FinLaw.MutualInfo
import OAI.NumberTheory.Langlands.EN.HeatSolar

/-!
# Placing a hash on the display; stability
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real

variable {A B C D : Letter} {G : Geo finiteKit} {t ε : ℝ}

private lemma cond_le (p : Piece A B) (q : Piece A C)
    {α : Type} (z : A → α) (hz : ent z ≤ ε)
    (h : ∀ a b, z a = z b → q a = q b → p a = p b) :
    (FinLaw.unif A).condEntropy p q ≤ ε := by
  apply le_trans _ hz
  rw [FinLaw.condEntropy, sub_le_iff_le_add]
  refine le_trans ?_ ((FinLaw.unif A).entropy_pair_le z q)
  apply FinLaw.Refines.entropy_le
  intro a _ b _ e
  obtain ⟨e₁,e₂⟩ := Prod.ext_iff.mp e
  exact Prod.ext (h a b e₁ e₂) e₂

/-- Stability of heating under low-entropy discrepancy. -/
def StableHeat (G : Geo finiteKit) : Prop :=
  ∀ {A B C : Letter} (p : Piece A B) (q : Piece A C)
    {α : Type} (z : A → α) {ε t : ℝ}, ent z ≤ ε →
    (∀ a b, z a = z b → (p a = p b ↔ q a = q b)) →
    0 ≤ t → ∀ x : State G A,
      dist (heat p x t) (heat q x t) ≤ t * (2 * √ε)

lemma sun_stable [ReadingComparisonResults] {H : Geo finiteKit} [IsCone H]
    (R : Solar H G) (rate : HasRate H 1) : StableHeat G := by
  intro A B C p q α z ε t hz h ht x
  have e := R.dist_dir_le (tag H p) (tag H q)
  rw [Solar.dir_tag, Solar.dir_tag] at e
  refine (Tits.dist_ray_le _ _ x ht).trans (mul_le_mul_of_nonneg_left (e.trans ?_) ht)
  apply (dist_tag_le rate p q).trans
  rw [one_mul, one_mul, two_mul]
  exact add_le_add (sqrt_le_sqrt (cond_le p q z hz (fun a b e => (h a b e).mpr)))
    (sqrt_le_sqrt (cond_le q p z hz (fun a b e => (h a b e).mp)))

lemma StableHeat.lift (st : StableHeat G)
    (e : Gate A D) (p : Piece A B) (q : Piece D C)
    {α : Type} (z : A → α) (hz : ent z ≤ ε)
    (h : ∀ a b, z a = z b → (p a = p b ↔ q (e a) = q (e b)))
    (ht : 0 ≤ t) (x : State G A) (y : State G D) :
    dist (push e (heat p x t)) (heat q y t) ≤ dist (push e x) y + t * (2 * √ε) := by
  rw [add_comm]
  apply (dist_triangle _ (heat q (push e x) t) _).trans
  refine add_le_add ?_ (dist_heat_le ..)
  rw [heat_push, dist_push]
  exact st p (q.pull e) z hz h ht x

variable (V : Display)

def twist (h : A → V) : Gate (Panel V A) (Panel V A) :=
  ⟨⟨fun i => ((i.1 : V) + h i.2, i.2), fun i => ((i.1 : V) - h i.2, i.2),
    fun _ => Prod.ext (add_sub_cancel_right ..) rfl,
    fun _ => Prod.ext (sub_add_cancel ..) rfl⟩, trivial⟩

def plate (h : A → V) (x : State G A) (t : ℝ) :=
  push (twist V h) (anchor G V.lab t ⊗ₑ x)


def encoded (h : A → V) := (Piece.fst ..).pull (twist V h).symm

lemma plate_heat [Control G] (h : A → V) {x : State G A} (hx : LowAll x 0) (ht : 0 ≤ t) :
    plate V h x t = heat (encoded V h) (0 ⊗ₑ x) t := by
  have low : push (twist V h) (0 ⊗ₑ x) = 0 ⊗ₑ x := by
    let e := ((Gate.swap ..).trans (twist V h)).trans (.swap ..)
    have a := hx.control e (fun _ => rfl)
    apply push_injective (.swap ..)
    simpa [e,push_trans,push_swap] using a
  rw [← low, ← push_heat _ (.fst ..) _ _ _, heat_fst _ _ ht]; rfl
  intro a b
  simp [encoded]

lemma plate_compare [Control G] (st : StableHeat G)
    (e : Gate A B) (v : Gate V.lab V.lab)
    {h : A → V} {k : B → V} {x : State G A} {y : State G B}
    (hx : LowAll x 0) (hy : LowAll y 0) (ht : 0 ≤ t)
    {α : Type} (z : A → α) (hz : ent z ≤ ε)
    (d : ∀ a b, z a = z b → ∀ i j : V, (i - h a = j - h b ↔
      (v i : V) - k (e a) = (v j : V) - k (e b))) :
    dist (push (v.prod e) (plate V h x t)) (plate V k y t) ≤
      dist (push e x) y + t * (2 * √ε) := by
  rw [plate_heat V h hx ht, plate_heat V k hy ht]
  refine (st.lift _ _ _ (z ∘ Piece.snd ..)
    ((ent_comp _ _).trans_le hz) (fun a b e => d _ _ e a.1 b.1) ht _ _).trans ?_
  rw [push_prod,push_zero,dist_tens_tens_left]

lemma offset_iff {α : Type} [AddCommGroup α] {a b c d : α} (h : a-c = b-d) (i j : α) :
    i-a = j-b ↔ i-c = j-d := by
  rw [← sub_add_sub_cancel i a c, ← sub_add_sub_cancel j b d, h, add_left_inj]

lemma diff_iff {α : Type} [AddCommGroup α] {a b c d : α} (h : a-c = b-d) :
    a=b ↔ c=d := by
  constructor <;> rintro rfl <;> simpa using h

lemma plate_append (h : A → V) (x : State G A) (u : State G B) (t) :
    append V (plate V h x t) u =
      plate V (fun p : A.prod B => h p.1) (x ⊗ₑ u) t := by
  unfold append plate
  conv_lhs => arg 2; rhs; rw [← push_refl u]
  rw [← push_prod, ← push_trans, ← push_assoc, ← push_trans]
  rfl

lemma plate_shuffle
    (h : A → V) (x : State G A) (k : B → V) (y : State G B) (t) :
    push (.shuffle ..) (plate V h x t ⊗ₑ plate V k y t) =
      plate (V.prod V) (fun p : A.prod B => (h p.1, k p.2)) (x ⊗ₑ y) t := by
  unfold plate
  rw [← push_prod, ← push_trans, anchor_prod, ← push_shuffle, ← push_trans]; rfl

/-- Adding tags of supplementary numbers. -/
lemma heat_extra (st : StableHeat G) (e : Gate (A.prod B) (C.prod D))
    (i : B ↪ ℤ) (j : D ↪ ℤ) (h : ent (fun p => i p.2 - j (e p).2) ≤ ε)
    (ht : 0 ≤ t) (x : State G A) (y : State G C) :
    dist (push e (x ⊗ₑ anchor G B t)) (y ⊗ₑ anchor G D t) ≤
      dist (push e (x ⊗ₑ 0)) (y ⊗ₑ 0) + t * (2 * √ε) := by
  have r := st.lift e (.snd ..) (.snd ..) _ h (fun a b e =>
    (i.injective.eq_iff.symm.trans (diff_iff e)).trans j.injective.eq_iff)
    ht (x ⊗ₑ 0) (y ⊗ₑ 0)
  rw [heat_snd _ _ ht, heat_snd _ _ ht] at r
  exact r

/-- Transmitting on a panel, cooling back down all factors. -/
def message (h : A → V) (x : State G A) (t : ℝ) :=
  warm (plate V h x t) (-t)

/-- Appending cold factors, and transporting complementary coordinates. -/
def extend (x : State G (Panel V A)) (B : Letter) := append V x (0 : State G B)

def route (e : Gate A B) (x : State G (Panel V A)) := push ((Gate.refl _).prod e) x

lemma extend_message (h : A → V) (x : State G A) (t : ℝ) (B : Letter) :
    extend V (message V h x t) B =
      message V (fun p : A.prod B => h p.1) (x ⊗ₑ anchor G B t) t := by
  rw [message,message, ← plate_append]
  unfold extend append
  rw [← push_warm,warm_tens,warm_anchor,add_neg_cancel,anchor_zero]

lemma stable_message [Control G] (st : StableHeat G) (e : Gate (A.prod B) (C.prod D))
    (i : B ↪ ℤ) (j : D ↪ ℤ) (numbers : ent (fun p => i p.2 - j (e p).2) ≤ ε)
    {h : A → V} {k : C → V} (letters : ent (fun p => h p.1 - k (e p).1) ≤ ε)
    {x : State G A} {y : State G C}
    (hx : LowAll x 0) (hy : LowAll y 0) (ht : 0 ≤ t) :
    dist (route V e (extend V (message V h x t) B)) (extend V (message V k y t) D) ≤
      dist (push e (x ⊗ₑ 0)) (y ⊗ₑ 0) + t * (4 * √ε) := by
  rw [route,extend_message,extend_message,message,message,push_warm,dist_warm]
  apply (plate_compare V st e _
    (hx.tens ((lowAll_anchor _ _ _).mono ht))
    (hy.tens ((lowAll_anchor _ _ _).mono ht))
    ht _ letters (fun a b e => offset_iff e)).trans
  linarith [heat_extra st e i j numbers ht x y]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
