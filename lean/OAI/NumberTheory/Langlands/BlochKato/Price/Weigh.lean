module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Fan
public import OAI.NumberTheory.Langlands.BlochKato.Price.Exchange.Bridge
public import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler

import OAI.NumberTheory.Langlands.BlochKato.Price.SoftTags
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.CoreTransfer
import OAI.NumberTheory.Langlands.BlochKato.Price.Wire

/-!
# Price exchange for rooms

Apply the abstract exchange story. Shared instruments: a scalar
and size n diagonal, combined to a multiplying factor. For one side
bundle input and output tapes multiplied by those factors into one
larger tape whose evaluation bill is the desired bill. Thus profile
domination transfers all comparisons; the tags already present on
output are crucial for comparison at the side's own width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price
open scoped NNReal Classical
open Exchange

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s t : Set I}
  {α : Type} [Fintype α] {p b : Finset I} {m n : ℕ}

namespace Room
variable (C : Room k s)

def hN (x : C.V) : ℝ≥0 := ⟨C.h x, C.nn x⟩
def wN (p) := (C.width p).toNNReal

lemma coe_hN (x) : (C.hN x : ℝ) = C.h x := rfl
lemma coe_wN (hp : Active s p) : (C.wN p : ℝ) = C.width p :=
  Real.coe_toNNReal _ (C.width_nonneg hp)

lemma hN_bill {x y} (h : C.bill x ≤ C.bill y) : C.hN x ≤ C.hN y :=
  C.h_bill_le h

lemma hN_bill_eq {x y} (h : C.bill x = C.bill y) : C.hN x = C.hN y :=
  NNReal.eq (C.h_bill_eq h)

@[simp] lemma hN_t (x y) : C.hN (C.t x y) = C.hN x * C.hN y :=
  NNReal.eq (C.h_t _ _)

@[simp] lemma hN_label (m x) : C.hN (C.label m x) = C.hN x :=
  C.hN_bill_eq (C.bill_label ..)

@[simp] lemma hN_tag (p j x) : C.hN (C.tag p j x) = C.hN x :=
  C.hN_label _ _

@[simp] lemma hN_u : C.hN C.u = 1 := NNReal.eq C.h_u

lemma hN_sum (hp : Active s p) (x : α → C.V) (hx : ∀ i, C.Lives p (x i)) :
    C.hN (∑ i, x i) ≤ N (C.wN p) (fun i => C.hN (x i)) := by
  rw [← NNReal.coe_le_coe, coe_N, C.coe_wN hp]
  exact C.h_sum_le_softs hp x hx

lemma hN_sum_tag (hp : Active s p) (x : Fin n → C.V) (hx : ∀ i, C.Lives p (x i)) :
    C.hN (∑ i : Fin n, C.tag p i (x i)) = N (C.wN p) (fun i => C.hN (x i)) := by
  ext
  rw [coe_N, C.coe_wN hp]
  exact C.h_sum_tag hp Fin.val Fin.val_injective x hx

end Room

namespace Exchange

/-- The multiplying instrument, and its price at width d. -/
structure Coin (k : Type) where
  size : ℕ
  scalar : k

def Coin.value (c : Coin k) (d : ℝ≥0) : ℝ≥0 :=
  ‖c.scalar‖₊ * N d (fun _ : Fin c.size => 1)

def Coin.play (c : Coin k) (C : Room k s) (b : Finset I) : C.V :=
  c.scalar • ∑ j : Fin c.size, C.tag b j C.u

lemma Coin.price (c : Coin k) (C : Room k s) (hb : Active s b) :
    C.hN (c.play C b) = c.value (C.wN b) := by
  have hh (x) : C.hN (c.scalar • x) = ‖c.scalar‖₊ * C.hN x :=
    NNReal.eq (C.ground ..)
  rw [play, hh, C.hN_sum_tag hb _ (fun _ => C.lives_u _)]
  simp [value]

lemma Coin.lives (c : Coin k) (C : Room k s) (b : Finset I) : C.Lives b (c.play C b) :=
  Pre.Lives.smul (Pre.Lives.sum (fun _ _ => (C.lives_u _).tag _)) _

def Tender (k : Type) [NormedField k] (d x : ℝ≥0) : Prop :=
  ∃ c : Coin k, c.value d = x

omit [IsUltrametricDist k] in
lemma tender_norm (d) (a : k) : Tender k d ‖a‖₊ := by
  have : N d (fun _ : Fin 1 => 1) = 1 := NNReal.eq (softs_unique d (fun _ => by simp))
  exact ⟨⟨1, a⟩, by simp [Coin.value, this]⟩

omit [IsUltrametricDist k] in
lemma tender_diag {d} (hd : 0 < d) (n : ℕ) : Tender k d ((n : ℝ≥0) ^ (d : ℝ)) := by
  refine ⟨⟨n, 1⟩, ?_⟩
  simp only [Coin.value, nnnorm_one, one_mul]
  ext
  rw [coe_N]
  cases n with
  | zero => rw [softs_empty]; simp [NNReal.zero_rpow (show (d : ℝ) ≠ 0 by positivity)]
  | succ => rw [softs_const d.coe_nonneg (by simp)]; simp

variable {V : Type} [AddCommGroup V] [Module k V]

def batch (c : Fin n → Coin k) (T : Fin n → Tape b α V) :
    Tape b (Σ i, Fin (c i).size × α) V where
  label w := (Mark.tag b w.1).zip ((Mark.tag b w.2.1).zip ((T w.1).label w.2.2))
  entry w := (c w.1).scalar • (T w.1).entry w.2.2
  location w := (Mark.on_tag ..).zip ((Mark.on_tag ..).zip ((T w.1).location _))

variable (C : Room k s) (c : Fin n → Coin k) (T : Fin n → Tape b α V)
  (f : V →ₗ[k] C.V)

lemma price_batch :
    C.hN ((batch c T).read C.toPre f) =
    C.hN (∑ i : Fin n,
      C.tag b i (C.t ((c i).play C b) ((T i).read C.toPre f))) := by
  let A := Σ i, Fin (c i).size × α
  have h :
      C.note (fun w : A => C.label ((batch c T).label w) (f ((T w.1).entry w.2.2))) =
      C.note (fun w : A => C.tag b w.1 (C.t (C.tag b w.2.1 C.u)
        (C.label ((T w.1).label w.2.2) (f ((T w.1).entry w.2.2))))) := by
    simp [batch, mul_assoc]
  apply C.hN_bill_eq (Pre.bill_lin h _)
  intro _ _ _ g g' e
  simp only [Tape.read, batch, map_sum, Fintype.sum_sigma, Fintype.sum_prod_type,
    Coin.play, Finset.smul_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    congrArg ((c i).scalar • ·) (e ⟨i, l, j⟩)

variable (R : Room k (↑b : Set I))

lemma center_batch (hb : b.Nonempty) (f : V →ₗ[k] R.V) :
    R.hN ((batch c T).read R.toPre f) =
      N (R.wN b) (fun i => (c i).value (R.wN b) * R.hN ((T i).read R.toPre f)) := by
  have act : Active (↑b : Set I) b := ⟨hb, subset_rfl⟩
  rw [price_batch, R.hN_sum_tag act _ (fun _ => R.lives_full _)]
  simp [Coin.price _ _ act]

/-- Portion of a patch p belonging to a given factor. -/
def portion (s : Set I) (p : Finset I) : Finset I :=
  p.filter (· ∈ s)

@[simp] lemma mem_portion {i} : i ∈ portion s p ↔ i ∈ p ∧ i ∈ s := Finset.mem_filter

lemma portion_active (hb : Active s b) (hp : b ⊆ p) : Active s (portion s p) :=
  ⟨hb.1.mono (fun _ hi => mem_portion.mpr ⟨hp hi, hb.2 hi⟩),
   fun _ hi => (mem_portion.mp hi).2⟩

lemma portion_lives {x} (hx : C.Lives p x) : C.Lives (portion s p) x :=
  fun i hi => hx i (fun h => hi (mem_portion.mpr ⟨h, i.property⟩))

lemma block_lives (hp : b ⊆ p) {x} (hx : C.Lives p x) (i) (u : Coin k) :
    C.Lives (portion s p) (C.tag b i (C.t (u.play C b) x)) :=
  portion_lives C ((((u.lives C b).mono hp).t hx).label (Mark.on_tag_of_subset hp i))

lemma input_batch (hb : Active s b) (hp : b ⊆ p)
    (T : Fin n → Tape b α C.V) (x : Fin n → C.V)
    (hx : ∀ i, C.Affordable p ((T i).read C.toPre .id) (x i)) :
    C.hN ((batch c T).read C.toPre .id) ≤
      N (C.wN (portion s p)) (fun i => (c i).value (C.wN b) * C.hN (x i)) := by
  rw [price_batch]
  refine (C.hN_sum (portion_active hb hp) _ (fun i => block_lives C hp (hx i).1 _ _)).trans ?_
  refine N_mono _ fun i => ?_
  simp only [Room.hN_tag, Room.hN_t, Coin.price _ _ hb]
  exact mul_le_mul_right (C.hN_bill (hx i).2) _

/-- One-entry tapes carrying their full output tag. -/
def out (p b : Finset I) (y : Fin n → C.V) (i : Fin n) : Tape b Unit C.V where
  label _ := 0
  entry _ := C.tag p i (y i)
  location _ := Mark.on_zero

lemma out_read (y : Fin n → C.V) (i) (D : Room k t) (f : C.V →ₗ[k] D.V) :
    (out C p b y i).read D.toPre f = D.label 0 (f (C.tag p i (y i))) := by
  simp [Tape.read, out]

lemma out_batch (hb : Active s b) (hp : b ⊆ p)
    (y : Fin n → C.V) (hy : ∀ i, C.Lives p (y i)) :
    C.hN ((batch c (out C p b y)).read C.toPre .id) =
      N (C.wN (portion s p)) (fun i => (c i).value (C.wN b) * C.hN (y i)) := by
  have eq :
      C.note (fun i : Fin n => C.tag b i
        (C.t ((c i).play C b) ((out C p b y i).read C.toPre .id))) =
      C.note (fun i : Fin n => C.tag (portion s p) i
        (C.tag b i (C.t ((c i).play C b) (y i)))) := by
    have m :
        C.note (fun i : Fin n => C.mark (.tag p i)) =
        C.note (fun i : Fin n => C.mark (.tag (portion s p) i)) :=
      C.note_mark_eq (by intro i; simp)
    simp only [out_read C y _ C, LinearMap.id_apply, Pre.note_tag, Pre.note_t, Pre.note_label,
      Pre.note_mark_const, m, one_mul]
    ac_rfl
  rw [price_batch]
  have sw : C.bill (∑ i : Fin n, C.tag b i
      (C.t ((c i).play C b) ((out C p b y i).read C.toPre .id))) = C.bill (∑ i : Fin n, C.tag (portion s p) i
      (C.tag b i (C.t ((c i).play C b) (y i)))) := Pre.bill_lin eq
        (by intro _ _ _ f g e; rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun i _ => e i)
  rw [C.hN_bill_eq sw, C.hN_sum_tag (portion_active hb hp) _ (fun i => block_lives C hp (hy i) _ _)]
  simp [Coin.price _ _ hb]

structure Access : Prop where
  active : Active s b
  width : C.wN b = R.wN b
  dominates : ∀ t : Test k I, t.On b → C.profile t ≤ R.profile t
  grid : R.wN b = 0 → ∀ x, ∃ a : k, R.hN x = ‖a‖₊

variable {C R}

lemma Access.transfer {β : Type} [Fintype β] (h : Access C R)
    (X : Tape b α C.V) (Y : Tape b β C.V) (D : ℝ≥0)
    (hp : ∀ f, R.hN (Y.read R.toPre f) ≤ D * R.hN (X.read R.toPre f)) :
    C.hN (Y.read C.toPre .id) ≤ D * C.hN (X.read C.toPre .id) := by
  exact Room.transfer h.active.2 subset_rfl h.dominates
    Finset.univ Finset.univ Y.label X.label
    (fun _ _ => Y.location _) (fun _ _ => X.location _)
    Y.entry X.entry D.coe_nonneg hp .id

lemma Access.trial (h : Access C R) (hp : b ⊆ p)
    (T : Fin n → Tape b α C.V) (x : Fin n → C.V) (y : Fin m → C.V)
    (hx : ∀ i, C.Affordable p ((T i).read C.toPre .id) (x i))
    (hy : ∀ i, C.Lives p (y i)) :
    Trial (R.wN b) (C.wN (portion s p))
      (fun f i => R.hN ((T i).read R.toPre f))
      (fun f (j : Fin m) => R.hN (f (C.tag p j (y j))))
      (fun i => C.hN (x i)) (fun j => C.hN (y j)) (Tender k (R.wN b)) := by
  intro v z hv hz D hd
  choose c hc using hv
  choose d ht using hz
  have tr := h.transfer (batch c T) (batch d (out C p b y)) D (by
    intro f
    rw [center_batch _ _ _ h.active.1, center_batch _ _ _ h.active.1]
    simp only [hc, ht, out_read C y _ R, Room.hN_label]
    exact hd f)
  rw [out_batch C d h.active hp y hy] at tr
  have := tr.trans (mul_le_mul_right (input_batch C c h.active hp T x hx) _)
  simp only [h.width, hc, ht] at this
  exact this

lemma Access.bridge (h : Access C R) (hp : b ⊆ p)
    (T : Fin n → Tape b α C.V) (x : Fin n → C.V) (y : Fin m → C.V)
    (hx : ∀ i, C.Affordable p ((T i).read C.toPre .id) (x i))
    (hy : ∀ i, C.Lives p (y i)) :
    Bridge (R.wN b) (C.wN (portion s p))
      (fun f i => R.hN ((T i).read R.toPre f))
      (fun f (j : Fin m) => R.hN (f (C.tag p j (y j))))
      (fun i => C.hN (x i)) (fun j => C.hN (y j)) := by
  have ht := h.trial hp T x y hx hy
  rcases (zero_le : 0 ≤ R.wN b).lt_or_eq with hw | hw
  · exact ht.positive hw (tender_diag hw)
  let U := Set.range (fun a : k => ‖a‖₊)
  have g z : R.hN z ∈ U := (h.grid hw.symm z).imp fun _ e => e.symm
  rw [← hw] at ht ⊢
  refine ht.tropical (U := U) ⟨0, by simp⟩ ⟨1, by simp⟩ ?_ ?_ ?_
    (fun _ _ => g _) (fun _ _ => g _)
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, by simp⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, by simp⟩
  · rintro _ ⟨a, rfl⟩; exact tender_norm 0 a

lemma supply_run {C : Pre (o k) k s} {x y} (h : C.Supply p x y) :
    ∃ a, C.run p a x = y := by
  obtain ⟨t, ht, a, rfl⟩ := Pre.supply_iff.mp h
  obtain ⟨u, e⟩ := C.op_enlarge C.valid.support (fun _ : Unit => x)
    (show t ⊆ C.part p from fun _ z => C.mem_part.mpr (ht _ z)) a
  exact ⟨fun i hi => u ⟨i, hi.down⟩, e ()⟩

variable {D : Room k t}

/-- Inclusion-exclusion width condition on the patch; references first side for
overlap. -/
def Width (C : Room k s) (D : Room k t) (p : Finset I) (w : ℝ≥0) :=
  w + C.wN (portion (s ∩ t) p) = C.wN (portion s p) + D.wN (portion t p)

lemma Access.le (h : Access C R) (hp : b ⊆ p) :
    R.wN b ≤ C.wN (portion s p) := by
  rw [← h.width]
  exact Real.toNNReal_le_toNNReal (C.width_mono h.active (portion_active h.active hp)
    (fun _ hi => mem_portion.mpr ⟨hp hi, h.active.2 hi⟩))

lemma weigh (E : Loom C.toPre D.toPre) (hb : b = portion (s ∩ t) p)
    (h : Access C R) (h' : Access D R)
    {w} (hw : Width C D p w)
    (x : Fin n → C.V) (x' : Fin n → D.V) (y : Fin m → C.V) (y' : Fin m → D.V)
    (hx : ∀ i, C.Lives p (x i)) (hx' : ∀ i, D.Lives p (x' i))
    (hy : ∀ i, C.Lives p (y i)) (hy' : ∀ i, D.Lives p (y' i))
    (supply : E.pre.Supply p
      (∑ i : Fin n, E.pre.tag p i (E.sew (x i) (x' i)))
      (∑ i : Fin m, E.pre.tag p i (E.sew (y i) (y' i)))) :
    N w (fun i => C.hN (y i) * D.hN (y' i)) ≤
      N w (fun i => C.hN (x i) * D.hN (x' i)) := by
  have iff (i) : i ∈ b ↔ i ∈ p ∧ i ∈ s ∧ i ∈ t := by rw [hb]; exact mem_portion
  have hp : b ⊆ p := fun i hi => ((iff i).mp hi).1
  simp only [E.tag] at supply
  obtain ⟨r, hr⟩ := supply_run supply
  obtain ⟨α, _, T, U, a, b', g⟩ := E.riff iff _ _ y y'
    (fun i => (hx i).tag i) (fun i => (hx' i).tag i) r hr
  have l := h.bridge hp T _ y a hy
  have j := h'.bridge hp U _ y' b' hy'
  simp only [Room.hN_tag] at l j
  unfold Width at hw
  rw [← hb, h.width] at hw
  refine l.cross j (h.le hp) (h'.le hp) hw ?_
  intro f f'
  obtain ⟨u, e, g⟩ := g R.toPre f f'
  have act : Active (↑b : Set I) b := ⟨h.active.1, subset_rfl⟩
  have h := R.hN_sum act u (fun _ => R.lives_full _)
  rw [g, R.hN_sum_tag act _ (fun _ => R.lives_full _)] at h
  simp only [Room.hN_t] at h
  refine h.trans (N_mono _ (fun i => ?_))
  rw [Pi.mul_apply, ← Room.hN_t]
  apply R.hN_bill
  rw [Pre.bill_t]
  exact e i

end Exchange
end OAI.NumberTheory.Langlands.BlochKato.Price
