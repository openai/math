module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Afford
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.Model
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReading

/-!
# Narrow readings lift to all broad section readings

Hours here are ordinary reals, not component-scale.
For a countable list of strictly weaker offers we can buy them
as actual stock at generic free extensions, and then recover
broad operations on them. Conversely a robust price bound may
be tested on all sections.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

namespace World

lemma LiveAt.via (h : w.LiveAt t X) (r) : (w.via r).LiveAt t X := h
lemma Open.via (h : w.Open X) (r) : (w.via r).Open X := h

lemma LiveAt.extend (h : u.LiveAt t X) (s : u ≤ v) : v.LiveAt t X :=
  let ⟨r⟩ := (inferInstance : Nonempty A.Route)
  (h.via r).extend (via_le s r)

lemma LiveAt.isOpen (h : w.LiveAt t X) : w.Open X :=
  let ⟨r⟩ := (inferInstance : Nonempty A.Route)
  (h.via r).isOpen

lemma Open.extend (h : u.Open X) (s : u ≤ v) : v.Open X :=
  let ⟨r⟩ := (inferInstance : Nonempty A.Route)
  (h.via r).extend (v := v.via r) (via_le s r)

lemma Open.step (h : w.Open X) {q} : w.Prepared (A.step x X b q) :=
  ⟨Eventually.mono h (fun n h => h.legal_step (f := A.frame n) (x := x) (b := b) (q := q)),
   Eventually.mono h fun n h i => Program.step (c := A.scene n i) x h b q⟩

lemma Open.full (h : w.Open X) : w.Prepared (A.full x X b) :=
  ⟨Eventually.mono h (fun n h => h.legal_full (f := A.frame n) (x := x) (b := b)),
   Eventually.mono h fun n h i => Program.span (c := A.scene n i) x h b⟩

lemma Read.extend (h : u.Read x X b) (s : u ≤ v) : v.Read x X b :=
  fun _ k q => Afford.extend (h _ k q) s

lemma Full.extend (h : u.Full x X b) (s : u ≤ v) : v.Full x X b :=
  fun _ k => Afford.extend (h _ k) s

lemma Live.extend (h : u.Live t X) (s : u ≤ v) : v.Live t X :=
  ⟨h.1.extend s, h.2.imp fun _ h => h.extend s⟩

lemma Read.of_free (h : v.Read x X b) (k : u.Open X) (s : u.Free v) :
    u.Read x X b :=
  fun _ g q => Afford.of_free (h _ g q) k.step s

lemma Full.of_free (h : v.Full x X b) (k : u.Open X) (s : u.Free v) :
    u.Full x X b :=
  fun _ g => Afford.of_free (h _ g) k.full s

variable [Process] [Helpers]

lemma Read.of_via (h : w.Open X) (k : ∀ r, (w.via r).Read x X b) :
    w.Read x X b :=
  fun _ g q => afford_of_via h.step fun r => k r _ g q

lemma Full.of_via (h : w.Open X) (k : ∀ r, (w.via r).Full x X b) :
    w.Full x X b :=
  fun _ g => afford_of_via h.full fun r => k r _ g

private lemma read_future_of_rat (h : ∀ z : ℚ, (z:ℝ) < b → ∀ q, w.Has (A.step x X z q)) :
    ∀ᶠ v in w.future, ∀ r, (v.via r).Read x X b := by
  let : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
  have l : ∀ᶠ v in w.future, ∀ i : {z : ℚ // (z : ℝ) < b} × ℚ≥0, ∀ r,
      (v.via r).Has ((A.stage r).step x X i.1 i.2) :=
    eventually_countable_forall.mpr fun i => (h _ i.1.property i.2).future
  filter_upwards [l] with v k r a ha q
  obtain ⟨z, hz, l⟩ := exists_rat_btwn ha
  exact Vertical.World.Has.step_lower (k (⟨z, l⟩, q) r) hz.le

private lemma full_future_of_rat (h : ∀ z : ℚ, (z:ℝ) < b → w.Has (A.full x X z)) :
    ∀ᶠ v in w.future, ∀ r, (v.via r).Full x X b := by
  have l : ∀ᶠ v in w.future, ∀ i : {z : ℚ // (z : ℝ) < b}, ∀ r,
      (v.via r).Has ((A.stage r).full x X i) :=
    eventually_countable_forall.mpr fun i => (h _ i.property).future
  filter_upwards [l] with v k r a ha
  obtain ⟨z, hz, l⟩ := exists_rat_btwn ha
  exact Vertical.World.Has.full_lower (k ⟨z, l⟩ r) hz.le

lemma read_back (h : w.Open X)
    (k : ∀ᶠ v in w.future, ∀ r, (v.via r).Read x X b) :
    w.Read x X b :=
  let ⟨_, s, k⟩ := attained k
  (Read.of_via (h.extend s.le) k).of_free h s

lemma full_back (h : w.Open X)
    (k : ∀ᶠ v in w.future, ∀ r, (v.via r).Full x X b) :
    w.Full x X b :=
  let ⟨_, s, k⟩ := attained k
  (Full.of_via (h.extend s.le) k).of_free h s

lemma Read.future (h : w.Read x X b) :
    ∀ᶠ v in w.future, ∀ r, (v.via r).Read x X b :=
  read_future_of_rat (fun _ => h _)

lemma read_of_rat (hx : w.Open X)
    (h : ∀ z : ℚ, (z:ℝ) < b → ∀ q, w.Has (A.step x X z q)) : w.Read x X b :=
  read_back hx (read_future_of_rat h)

lemma Full.future (h : w.Full x X b) :
    ∀ᶠ v in w.future, ∀ r, (v.via r).Full x X b :=
  full_future_of_rat (fun _ => h _)

lemma full_of_rat (hx : w.Open X)
    (h : ∀ z : ℚ, (z:ℝ) < b → w.Has (A.full x X z)) : w.Full x X b :=
  full_back hx (full_future_of_rat h)

lemma Full.read (h : w.Full x X b) (hx : w.Open X) :
    w.Read x X b :=
  read_back hx (h.future.mono fun _ h r => (h r).read)

lemma Live.future (h : w.Live t X) :
    ∀ᶠ v in w.future, ∀ r, (v.via r).Live t X := by
  obtain ⟨hx, _, k⟩ := h
  filter_upwards [k.future, future_free] with v hv s r
  exact (hv r).live ((hx.extend s.le).via r)

lemma val_iff : w.Val t X b ↔ w.LiveAt t X ∧ w.Full (0, t) X b := by
  constructor
  · rintro ⟨l, k⟩
    change w.Live _ _ at l; change w.Read _ _ _ at k
    refine ⟨l.1, full_back l.1.isOpen ?_⟩
    filter_upwards [l.future, k.future] with _ l k r
    exact (k r).full (l r)
  · rintro ⟨l, k⟩
    exact ⟨⟨l, b, k⟩, k.read l.isOpen⟩

lemma Val.future (h : w.Val t X b) :
    ∀ᶠ v in w.future, ∀ r, (v.via r).Val t X b := by
  filter_upwards [Live.future h.1, Read.future h.2] with _ l k r
  exact ⟨l r, k r⟩

lemma val_back (h : w.LiveAt t X)
    (k : ∀ᶠ v in w.future, ∀ r, (v.via r).Val t X b) :
    w.Val t X b :=
  val_iff.mpr ⟨h, full_back h.isOpen
    (k.mono fun _ k r => Vertical.World.Read.full (k r).2 (k r).1)⟩

lemma Val.of_via (k : ∀ r, (w.via r).Val t X b) : w.Val t X b :=
  let ⟨r⟩ := (inferInstance : Nonempty A.Route)
  have h : w.LiveAt t X := (k r).1.liveAt
  val_iff.mpr ⟨h, Full.of_via h.isOpen fun r =>
    Vertical.World.Read.full (k r).2 (k r).1⟩

lemma Live.lower (h : w.Live t X) : ∃ b, w.Val t X b :=
  h.2.imp fun _ k => val_iff.mpr ⟨h.1, k⟩

lemma Live.lower_le (h : w.Live t X) (a : ℝ) : ∃ b ≤ a, w.Val t X b :=
  let ⟨_, l, k⟩ := h.lower
  ⟨_, min_le_left .., l, fun _ g => k _ (g.trans_le (min_le_right ..))⟩

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
