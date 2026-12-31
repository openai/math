module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.View
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Word
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.NarrowRay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Model
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Brace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Bridge

/-!
Apartment support lifts on a broad section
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

lemma seed {P : A.World → Prop}
    (h : ∀ u, w.Free u → ∃ v, u.Free v ∧ ∀ᶠ z in v.future, P z) :
    ∀ᶠ z in w.future, P z :=
  future_iff.mpr fun _ c =>
    let ⟨v, d, k⟩ := h _ c
    let ⟨_, e, k⟩ := future_iff.mp k v Cost.refl
    ⟨_, d.trans e, k⟩

open Assembly Model
variable [Engine] [Nontrivial N] [Sound A]
variable {U : Model A.data} [Good U] {α : Apt N} {C : Cell Plane}

/-- Support in a view, generic broad value. -/
def On (w : A.World) (s : A.View) (α : Apt N) (t : ℝ) (X : Raw p Ls) (C : Cell Plane) : Prop :=
  (s.stage.model.cuts (w.seat s) t α).On C (s.stage.model.val (w.seat s) t X)

lemma Compact.on (hx : w.Compact X) (h : (U.cuts w t α).On C (U.val w t X)) :
    ∀ᶠ v in w.future, ∀ s, v.On s α t X C := by
  obtain ⟨F⟩ := Parapet.frame_exists C
  rw [Good.on_val hx t α C F.walls F.normal F.region_eq F.gap] at h
  filter_upwards [hx.future, Live.convoy (hx.live t) α] with _ k g s
  refine (Good.on_val (s.compact (k s.route)) t α C F.walls F.normal F.region_eq F.gap).mpr ?_
  intro f hf; obtain ⟨_, r⟩ := h f hf
  exact ⟨_, fun _ hz => s.read (g s.route _ (r _ hz))⟩

private lemma on_band_across (hx : w.Live t X) (h : (U.cuts w t α).On C (U.val w t X)) (n) :
    ∀ᶠ v in w.future, ∀ s : A.View, (s.stage.model.cuts (v.seat s) t α).On C
      ((s.stage.model.cuts (v.seat s) t α).proj (band n)
        (s.stage.model.val (v.seat s) t X)) := by
  obtain ⟨b, g⟩ := hx.lower
  refine seed fun _ hu => ?_
  obtain ⟨_, k, Y, r, l⟩ := CoreLaw.vertical (g.extend hu.le) (neg_ne_zero.mpr (radius_pos n).ne')
  obtain ⟨v, m, Z, r', l'⟩ := CoreLaw.vertical l.val (radius_pos n).ne'
  have r := r.extend (BaseLaw.cost_le m)
  have l := l.extend (BaseLaw.cost_le m)
  have c := Free.trans k m
  have d := (hu.trans c).le
  have j := hx.extend d
  have word : Word X (U.val v t X) := ⟨j, rfl⟩
  obtain ⟨wd, cp⟩ := word.band r l r' l' α
  have on : (U.cuts v t α).On C (U.val v t Z) := by
    rw [wd.eq, ← Good.map_val d hx]
    exact (Parapet.on_map d h).proj _
  refine ⟨v, c, ?_⟩
  filter_upwards [Right.future r, Left.future l, Right.future r', Left.future l',
    j.future, Compact.on cp on] with z r l r' l' j o s
  have wx : Word X (s.stage.model.val (seat z s) t X) := ⟨s.live (j _), rfl⟩

  rw [← (wx.band (s.right (r _)) (s.left (l _)) (s.right (r' _)) (s.left (l' _)) α).1.eq]
  exact o s

lemma Live.on (hx : w.Live t X) (h : (U.cuts w t α).On C (U.val w t X)) :
    ∀ᶠ v in w.future, ∀ s, v.On s α t X C := by
  filter_upwards [eventually_countable_forall.mpr (on_band_across hx h)] with _ k s
  exact (Good.on_band _ _ _).mpr fun n => k n s

omit [Sound A] in
lemma Null.across (hx : w.Null t X) :
    ∀ᶠ v in w.future, ∀ s, (v.seat s).Null t X := by
  filter_upwards [eventually_countable_forall.mpr fun n : ℕ => Val.future (hx n)] with _ k s b
  obtain ⟨n, h⟩ := exists_nat_gt b
  exact Data.Val.mono (s.val (k n _)) h.le

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
