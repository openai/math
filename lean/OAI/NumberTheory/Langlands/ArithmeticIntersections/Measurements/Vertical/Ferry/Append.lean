module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Cost

/-!
# Appending fresh sales
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L M : Type}

variable [Finite L]
variable {c : LocalScene p N} {S T : Sale o c.s p N L}
variable {z x : Probe c.D.data L} {d : ℝ}
variable [Process] [Helpers]

/-- Comparison persists if a sale is extended: extension on page kit,
residual sleeve paired to pin (up to reindexing). -/
lemma Compares.extend (h : Compares c S z x d)
    (hs : (S.kit c.frame).Sub (T.kit c.frame)) {V}
    (hv : Extra o (T.kit c.frame).osc V)
    (he : T.pin.Same (S.pin.pair V)) :
    Compares c T z x d := by
  intro M _ g H hg hs' hp U hu
  have hv' := (hv.pull g).extend hs'.osc ((T.kit_good _).pull g).toValid hg.toValid
  have he' := he.pull g
  rw [Stamp.pull_pair] at he'
  have same := (he'.pair (.refl U)).trans (.assoc ..)
  dsimp only
  rw [bill_same hg ((Sale.extra_pin hg hs').legal.pair hu.legal) same]
  exact h g hg ((hs.pull g).trans hs') hp (hv'.pair hu)

omit [Process] [Helpers] [Finite L] in
private lemma parts (f : Frame s) {S T : Sale o s p N L} (hf : S.Fresh T) :
    (S.kit f).Sub ((S.append T hf).kit f) ∧
    (T.kit f).Sub ((S.append T hf).kit f) := by
  rw [Sale.kit_append]
  exact ⟨Kit.sub_union_left, Kit.Compat.sub_union_right (Osc.compat_of_disjoint hf)⟩

omit [Process] [Helpers] [Finite L] in
private lemma extra_kit {f : Frame s} {S T : Sale o s p N L}
    (hs : (S.kit f).Sub (T.kit f)) :
    Extra o (T.kit f).osc S.pin :=
  S.extra.extend hs.osc S.good.valid.toValid T.good.valid.toValid

lemma Compares.append_left (h : Compares c S z x d) (hf : S.Fresh T) :
    Compares c (S.append T hf) z x d :=
  h.extend (parts _ hf).1 (extra_kit (parts _ hf).2) (.refl _)

lemma Compares.append_right (h : Compares c T z x d) (hf : S.Fresh T) :
    Compares c (S.append T hf) z x d :=
  h.extend (parts _ hf).2 (extra_kit (parts _ hf).1) (.comm _ _)

lemma landed_append (hf : S.Fresh T) :
    landed c (S.append T hf) = landed c S * landed c T := by
  simp only [landed]
  rw [Sale.kit_append,
    show (S.append T hf).pin = S.pin.pair T.pin from rfl,
    show (S.append T hf).norm = S.norm + T.norm from rfl,
    bill_union (S.kit_good _) (T.kit_good _) hf (S.legal _) (T.legal _),
    EReal.coe_add, Probe.mul_shift, Probe.shift_mul, Probe.shift_shift]

lemma Carries.append {x y : State c.D.data L} {e : ℝ}
    (h : Carries c S x d) (k : Carries c T y e) (hf : S.Fresh T) :
    Carries c (S.append T hf) (x ⊔ y) (d+e) where
  upper := by
    rw [landed_append, State.val_sup, EReal.coe_add]
    exact Probe.le_shift_mul h.upper k.upper
  lower := by
    rw [landed_append, State.val_sup, EReal.coe_add]
    exact Probe.le_shift_mul h.lower k.lower
  absorbs := by
    simpa only [Absorbs, State.val_sup, one_mul] using
      (Compares.append_left h.absorbs hf).mul (Compares.append_right k.absorbs hf)

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
