module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Append
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit.KitOrder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Robust

/-!
Arrangement of desks and renaming in the narrow semantics.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L M : Type}


variable {c : LocalScene p N} {K J H : Kit c.s p N L}
variable {B : Set Var} {P : Policy c L} {e : Equiv.Perm Var} {S : Set (Offer c.s p N L)}
variable {d : Desk c L}

lemma Pins.refl : Pins B (.refl _) := fun _ _ => rfl

lemma Pins.trans (h : Pins B e) {f} (k : Pins B f) : Pins B (e.trans f) :=
  fun v hv => by rw [Equiv.trans_apply,h v hv,k v hv]

namespace Desk

lemma image_good (d : Desk c L) (h : K.Good) : (d.image K).Good := (h.rename _).pull _

lemma image_sub (d : Desk c L) (h : K.Sub J) :
    (d.image K).Sub (d.image J) := (h.rename _).pull _

lemma image_apart (d : Desk c L) (h : K.Apart H J) :
    (d.image K).Apart (d.image H) (d.image J) := (h.rename _).pull _

lemma image_append (d : Desk c L) (h : Append c K J) (hj : J.Good) :
    Append c (d.image K) (d.image J) :=
  (h.rename hj d.e).pull _

lemma image_union (d : Desk c L) :
    d.image (K.union J) = (d.image K).union (d.image J) := by
  rw [image,image,image,Kit.rename_union,Kit.pull_union]

lemma image_after (d : Desk c L) :
    (d.after J).image K = d.image K := rfl

lemma after_after (d : Desk c L) : (d.after K).after J = d.after (K.union J) := by
  unfold after
  congr 1
  change (d.H.union _).union _ = _
  rw [Kit.union_assoc,image_union]; rfl

lemma Tests.mono (h : d.Tests P B J) (s : K.Sub J) : d.Tests P B K :=
  { h with sub := (d.image_sub s).trans h.sub }

lemma Tests.after_eq (h : d.Tests P B K) : d.after K = d := by
  unfold after; rw [h.sub.union_right]

lemma Tests.after_union (h : d.Tests P B K) : d.after (K.union J) = d.after J := by
  rw [← after_after,h.after_eq]

lemma Tests.compat (h : d.Tests P B K) (s : K.Sub J) (a : d.Open K J) :
    d.H.Compat (d.image J) :=
  Kit.Apart.compat a h.sub (d.image_sub s)

lemma Tests.after (h : d.Tests P B K) (s : K.Sub J) (hj : J.Good)
    (g : Append c K J) (a : d.Open K J) :
    (d.after J).Tests P B J := by
  have gg := d.image_good hj
  have k := h.compat s a
  have ok := h.good.union gg k
  exact
    ⟨h.pins,P.closed h.good h.legal Kit.sub_union_left ok
      ((d.image_append g hj).union h.sub h.good gg k) h.allows,
      ok,Kit.sub_union_left.legal_stamp h.good ok h.legal,k.sub_union_right⟩

lemma Open.refl : d.Open K K := Kit.apart_self_right _ _

lemma Open.left (h : d.Open K J) (s : K.Sub H) :
    d.Open H J := Kit.Apart.mono h (d.image_sub s) (.refl _) (.refl _)

lemma Open.right (h : d.Open K J) (s : H.Sub J) :
    d.Open K H := Kit.Apart.mono h (.refl _) (.refl _) (d.image_sub s)

lemma Open.after (h : d.Open K J) :
    (d.after K).Open K J :=
  Kit.Apart.union_left h (Kit.apart_self_left _ _)

/-- Precompose the renaming. -/
abbrev before (d : Desk c L) (e : Equiv.Perm Var) : Desk c L :=
  { d with e := e.trans d.e }

lemma image_before :
    (d.before e).image K = d.image (K.rename e) := by
  change ((K.rename (e.trans d.e)).pull _) = _
  rw [Kit.rename_trans]; rfl

lemma before_after :
    (d.before e).after J = (d.after (J.rename e)).before e := by
  unfold after
  rw [image_before]

lemma Tests.before (h : d.Tests P B (K.rename e)) (he : Pins B e) :
    (d.before e).Tests P B K :=
  ⟨he.trans h.pins,h.allows,h.good,h.legal,by rw [image_before]; exact h.sub⟩

lemma open_before :
    (d.before e).Open K J ↔ d.Open (K.rename e) (J.rename e) := by
  simp only [Open,image_before]

lemma base_before : (d.before e).base = d.base := rfl

lemma payment_before [Finite L] (x) : (d.before e).payment x = d.payment x := rfl

lemma Tests.fresh (h : d.Tests P B K) (hk : K.Good)
    (hb : B ⊆ K.osc.dom) (J : Kit c.s p N L) :
    ∃ e, K.Fixes e ∧ (d.before e).Tests P B K ∧ (d.before e).Open K J := by
  obtain ⟨e,he,a⟩ := (K.pull d.g).exists_apart (J.pull d.g) (d.H.rename d.e.symm)
  change K.Fixes e at he
  refine ⟨e,he,Tests.before (by rw [he.rename_eq hk]; exact h)
    (fun i hi => he i (hb hi)), open_before.mpr ?_⟩
  rw [he.rename_eq hk]
  simpa only [Open,image,Kit.pull_rename,Kit.rename_symm'] using a.symm.rename d.e

end Desk

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
