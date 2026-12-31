module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Fan
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Gift
public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Prices

/-!
# Width parameters

Only positive rational rays here. For kernel and crossing questions
with gray columns use Cuisine or Cache directly.
The threshold in the strait is against the **hub coordinate**:
on a positive axis total advance `w`, this says
`g*a < w * ray(hub)`. We particularly use this for
`w = y-label`, i.e. tester plus satellite. The weather suppliers
arrange for the threshold to work along the whole flight e.g.
whenever `w ≥ bar * a`.
Here we set common notation and prepare the unary calibration.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply PIT Stereo Clearance

structure Beam (F : Face) where
  ray : F → ℚ
  hub : F

namespace Beam

variable {F : Face}

def Positive (b : Beam F) : Prop := ∀ c, 0 < b.ray c

def width (b : Beam F) (w : ℚ) : Qty := w • F.extend b.ray

abbrev lot (b : Beam F) (d : ℕ) : Daylot Unit :=
  ⟨fun _ => F.extend b.ray, fun _ => d⟩

lemma width_val (b : Beam F) (w : ℚ) (c : F) : b.width w c = w * b.ray c := by
  simp [width]

lemma pack (b : Beam F) (w : ℚ) : F.pack (b.width w) = w • b.ray := by
  simp [width]

lemma supports (b : Beam F) (w : ℚ) : F.supports (b.width w) := by
  intro c h
  simp [width, Face.extend_apply, h]

lemma width_add (b : Beam F) (u v : ℚ) : b.width (u + v) = b.width u + b.width v :=
  add_smul u v _

namespace Positive

variable {b : Beam F} (h : b.Positive)
include h

lemma nonneg {w : ℚ} (p : 0 ≤ w) : 0 ≤ b.width w := by
  intro c
  by_cases m : c ∈ F
  · exact (b.width_val w ⟨c, m⟩).symm ▸ mul_nonneg p (h ⟨c, m⟩).le
  · exact (b.supports w c m).ge

lemma mono : Monotone b.width := by
  intro u v le
  obtain ⟨e, rfl⟩ := exists_add_of_le le
  rw [b.width_add]
  exact le_add_of_nonneg_right (h.nonneg (by linarith))

lemma val {w : ℚ} (p : 0 < w) (c : F) : 0 < b.width w c :=
  b.width_val w c ▸ mul_pos p (h c)

lemma white {w : ℚ} (p : 0 < w) : F.White (b.width w) where
  supports := b.supports _
  nonneg := h.nonneg p.le
  positive i m := by
    obtain ⟨c, n, rfl⟩ := Finset.mem_image.mp m
    exact ⟨c.2, h.val p ⟨c, n⟩⟩

lemma lot {s : ℕ → ℕ} {d : ℕ} (e : F.light s = d) : (b.lot d).Ok F s := by
  have w : b.width 1 = F.extend b.ray := one_smul ℚ _
  constructor
  · intro _
    change F.Sunray (F.extend b.ray)
    rw [← w]
    exact ⟨b.supports _, h.nonneg zero_le_one, fun n => (h.val one_pos b.hub).ne'
      (congrFun n _)⟩
  · intro _
    change Qty.height (F.extend b.ray) _ = _
    rw [← w, Qty.height, Qty.lit_white (h.white one_pos)]
    exact e

end Positive
end Beam

/-- Parameters constant over a campaign (not necessarily over all
secondary pricing missions). The tariff card also governs positivity,
where the secondary donor wants a higher bound; hence the card is
kept even over secondary missions. -/
structure Thermo (t : Twin) where
  X : Beam t.fx
  Y : Beam t.fy
  d : ℕ
  card : TariffCard

namespace Thermo

variable {t : Twin}

structure Ready (o : Thermo t) (s : ℕ → ℕ) : Prop where
  twin : t.Good
  x : o.X.Positive
  y : o.Y.Positive
  dx : t.fx.light s = o.d
  dy : t.fy.light s = o.d
  g : 0 < o.card.g
  C : 0 < o.card.C
  cash : o.card.g < o.card.C * o.Y.ray o.Y.hub

def threshold (o : Thermo t) (a : ℚ) := o.card.g * a

variable {Z : Type}

def High (o : Thermo t) (τ : Task Z) (y : ℚ) : Prop :=
  τ.label + o.card.bar * τ.a ≤ y

def moon (o : Thermo t) (τ : Task Z) : Qty := o.Y.width (-τ.label)

lemma width_add_moon (o : Thermo t) (τ : Task Z) (y : ℚ) :
    o.Y.width y + o.moon τ = o.Y.width (y - τ.label) :=
  by rw [sub_eq_add_neg, o.Y.width_add]; rfl

namespace Ready

variable {s : ℕ → ℕ} {o : Thermo t} (h : o.Ready s)
include h

lemma x_ok : (o.X.lot o.d).Ok t.fx s := h.x.lot h.dx
lemma y_ok : (o.Y.lot o.d).Ok t.fy s := h.y.lot h.dy

lemma C_lt_bar : o.card.C < o.card.bar :=
  show _ < 2 * o.card.C + 1 by linarith [h.C]

lemma bar : 0 < o.card.bar := h.C.trans h.C_lt_bar

lemma threshold_pos {a : ℚ} (p : 0 < a) : 0 < o.threshold a :=
  mul_pos h.g p

lemma high {τ : Task Z} {y} (p : 0 < τ.a) (hy : o.High τ y) :
    t.fy.White (o.Y.width (y - τ.label)) ∧
    o.threshold τ.a < o.Y.width (y - τ.label) o.Y.hub := by
  have le : o.card.bar * τ.a ≤ y - τ.label := le_sub_iff_add_le'.mpr hy
  refine ⟨h.y.white ((mul_pos h.bar p).trans_le le), ?_⟩
  rw [o.Y.width_val]
  refine (mul_lt_mul_of_pos_right h.cash p).trans_le ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((mul_lt_mul_of_pos_right h.C_lt_bar p).le.trans le)
    (h.y _).le

end Ready
end Thermo
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
