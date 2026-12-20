module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Retag
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.PinProducts

/-!
# Transport between and along installation pairs

Consequences of the PP laws. Includes the left-amplification
calculus needed for pin exits.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Ob Arr

variable {s : Kit} {I I' : Type} [Fintype I] [Fintype I']
  {P : Pins I} {P' : Pins I'}
  {X Y : s.N.Ob} {U V : Term s P X}

namespace Term

/-! ## Left amplification -/

theorem lamp_mono (h : U ≤ V) (W : s.N.Ob) : U.lamp W ≤ V.lamp W :=
  map_mono (amp_mono h W) _ _

@[simp] theorem lamp_bot (W : s.N.Ob) : (⊥ : Term s P X).lamp W = ⊥ := by
  rw [lamp, amp_bot, map_bot]

@[simp] theorem lamp_top (W : s.N.Ob) : (⊤ : Term s P X).lamp W = ⊤ := by
  rw [lamp, amp_top, map_top_of_epi (swap_on ..) (epi_swap ..)]

theorem lamp_sup (U V : Term s P X) (W : s.N.Ob) :
    (U ⊔ V).lamp W = U.lamp W ⊔ V.lamp W := by
  rw [lamp, amp_sup, map_sup]
  rfl

theorem lamp_inf (U V : Term s P X) (W : s.N.Ob) :
    (U ⊓ V).lamp W = U.lamp W ⊓ V.lamp W := by
  rw [lamp, amp_inf, map_inf_of_mono _ _ (swap_on ..) (mono_swap ..)]
  rfl

@[simp] theorem lift_lamp (U : Term s P X) (W : s.N.Ob) (e : PinEmb P P') :
    (U.lamp W).lift e = (U.lift e).lamp W := rfl

theorem lamp_map (U : Term s P X) {f : s.N.Arr} (hf : f :ₒ X ⟶ Y) (W : s.N.Ob) :
    (U.map Y f).lamp W = (U.lamp W).map (W * Y) (W.id * f) := by
  rwₒ [lamp, amp_map U hf, lamp,
    map_map (Y := Y * W), map_map (Y := W * X), swap_nat_on hf (show W.id :ₒ W ⟶ W by wt)]

theorem map_mul_id_lamp_of_epi (U : Term s P X)
    {V W : s.N.Ob} {f : s.N.Arr} (hf : f :ₒ V ⟶ W) (he : f.Epi) :
    (U.lamp V).map (W * X) (f * X.id) = U.lamp W := by
  rwₒ [lamp, map_map (Y := V * X), ← swap_nat_on (show X.id :ₒ X ⟶ X by wt) hf,
    ← map_map (Y := X * W), U.map_id_mul_amp_of_epi hf he]
  rfl

theorem amp_lamp (U : Term s P X) (W V : s.N.Ob) :
    (U.lamp W).amp V = ((U.amp V).lamp W).cast (mul_assoc ..).symm := by
  rw [lamp, amp_map _ (swap_on ..), lamp,
    amp_amp, amp_amp, map_cast, map_cast, cast_map, swap_mul_left]
  rwₒ [← map_map (Y := X * (W * V)),
    U.map_id_mul_amp_of_epi (swap_on ..) (epi_swap ..)]

theorem lamp_lamp (U : Term s P X) (V W : s.N.Ob) :
    (U.lamp V).lamp W = (U.lamp (W * V)).cast (mul_assoc ..) := by
  rw [show U.lamp V = (U.amp V).map _ (X.swap V) from rfl, lamp_map _ (swap_on ..), lamp, lamp,
    amp_amp, map_cast, cast_map, swap_mul_left, swap_mul_right X]
  rwₒ [← map_map (Y := X * (W * V)) (g := X.swap W * V.id),
    U.map_id_mul_amp_of_epi (swap_on ..) (epi_swap ..),
    map_map (Y := W * (X * V))]

theorem eval_lamp (U : Term s P X) {W : s.N.Ob} {c : Ctx P}
    (h : (c.board s).Apart W) :
    (U.lamp W).eval c = W.full * U.eval c := by
  have sw := swap_mul_left (c.board s) X W
  rwₒ [h.swap, ← id_mul, id_comp] at sw
  rw [lamp, eval_map _ _ (swap_on ..), eval_amp, ← sw,
    Rectangle.map_swap (U.eval_le_full c) le_rfl]

theorem lamp_image_le (U : Term s P X)
    {V W : s.N.Ob} {f : s.N.Arr} (hf : f :ₒ V ⟶ W) :
    (U.lamp V).map (W * X) (f * X.id) ≤ U.lamp W := by
  rwₒ [lamp, lamp, map_map (Y := V * X),
    ← swap_nat_on (show X.id :ₒ X ⟶ X by wt) hf, ← map_map (Y := X * W)]
  apply map_mono
  intro c
  have hu := U.eval_le_full c
  rwₒ [eval_map, eval_amp, eval_amp, ← mul_assoc, ← id_mul, map_id_mul]
  exact PP.rectangle_mono le_rfl (by wt)

/-! ## Comparing at colored contexts -/

section

variable [s.PPLaw]

/-- To prove an inequality of terms, may restrict context up to isomorphism. -/
theorem le_of_iso (h : ∀ c : Ctx P, ∃ d, Nonempty (c.Iso d) ∧ U.eval d ≤ V.eval d) :
    U ≤ V := by
  intro c
  obtain ⟨d, ⟨e⟩, h⟩ := h c
  rw [U.equivariant e.symm, V.equivariant e.symm]
  exact Arr.map_mono _ h

theorem eq_of_iso (h : ∀ c : Ctx P, ∃ d, Nonempty (c.Iso d) ∧ U.eval d = V.eval d) :
    U = V := by
  apply ext; intro c
  obtain ⟨d, ⟨e⟩, h⟩ := h c
  rw [U.equivariant e.symm, V.equivariant e.symm, h]

variable {R Q : Pins I}

theorem le_of_pair_left (t : PinSplit P R Q) (α : R.J ↪ ℕ)
    (h : ∀ {c d}, t.Pair α c d → U.eval c ≤ V.eval c) :
    U ≤ V := by
  apply le_of_iso; intro c
  obtain ⟨a, _, ⟨j⟩, e⟩ := t.exists_pair_iso_left α c
  exact ⟨a, e, h j⟩

theorem le_of_pair_right (t : PinSplit Q R P) (α : R.J ↪ ℕ)
    (h : ∀ {c d}, t.Pair α c d → U.eval d ≤ V.eval d) :
    U ≤ V := by
  apply le_of_iso; intro d
  obtain ⟨_, b, ⟨j⟩, e⟩ := t.exists_pair_iso_right α d
  exact ⟨b, e, h j⟩

theorem ext_pair_left (t : PinSplit P R Q) (α : R.J ↪ ℕ)
    (h : ∀ {c d}, t.Pair α c d → U.eval c = V.eval c) :
    U = V := by
  apply eq_of_iso; intro c
  obtain ⟨a, _, ⟨j⟩, e⟩ := t.exists_pair_iso_left α c
  exact ⟨a, e, h j⟩

theorem ext_pair_right (t : PinSplit Q R P) (α : R.J ↪ ℕ)
    (h : ∀ {c d}, t.Pair α c d → U.eval d = V.eval d) :
    U = V := by
  apply eq_of_iso; intro d
  obtain ⟨_, b, ⟨j⟩, e⟩ := t.exists_pair_iso_right α d
  exact ⟨b, e, h j⟩

end

/-! ## Demotion and exits -/

section

variable [s.PPLaw] {R Q : Pins I} (t : PinSplit P R Q) (α : R.J ↪ ℕ)

theorem demote_mono {M N : Term s Q X} (h : M ≤ N) :
    M.demote t α ≤ N.demote t α := by
  apply le_of_pair_left t α; intro c d j
  rw [j.eval_demote, j.eval_demote]; exact h d

theorem demote_inf (M N : Term s Q X) :
    (M ⊓ N).demote t α = M.demote t α ⊓ N.demote t α := by
  apply ext_pair_left t α; intro c d j
  rw [eval_inf, j.eval_demote, j.eval_demote, j.eval_demote, eval_inf]

theorem demote_sup (M N : Term s Q X) :
    (M ⊔ N).demote t α = M.demote t α ⊔ N.demote t α := by
  apply ext_pair_left t α; intro c d j
  rw [eval_sup, j.eval_demote, j.eval_demote, j.eval_demote, eval_sup]

theorem exit_mono {M N : Term s Q X} (h : M ≤ N) (W : s.N.Ob) (p : s.N.Arr) :
    M.exit t α W p ≤ N.exit t α W p :=
  map_mono (demote_mono _ _ h) _ _

theorem exit_sup (M N : Term s Q X) (W : s.N.Ob) (p : s.N.Arr) :
    (M ⊔ N).exit t α W p = M.exit t α W p ⊔ N.exit t α W p := by
  rw [exit, demote_sup, map_sup]
  rfl

variable [s.PlugLaw]

theorem demote_lift_le (U : Term s P X) :
    (U.lift t.left).demote t α ≤ U.lamp (s.plate R (pinTint α)) := by
  apply le_of_pair_left t α; intro c d j
  rw [j.eval_demote, U.eval_lamp (j.apart s)]
  exact j.eval_lift_le U

theorem exit_lift_le (U : Term s P X)
    {W : s.N.Ob} {p : s.N.Arr} (hp : p :ₒ s.plate R (pinTint α) ⟶ W) :
    (U.lift t.left).exit t α W p ≤ U.lamp W :=
  (map_mono (demote_lift_le _ _ _) _ _).trans (lamp_image_le _ hp)

end
end Term

/-! ## Squares -/

namespace PinSplit.Square

variable {R Q : Pins I} {t : PinSplit P R Q} {α : R.J ↪ ℕ}
    {R' Q' : Pins I'} {t' : PinSplit P' R' Q'} {β : R'.J ↪ ℕ}
    {e : PinEmb P P'} {f : PinEmb Q Q'} [s.PlugLaw]
    (k : t.Square t' e f) (h : α = k.right.pin.trans β)

include h
variable (s)

theorem plate :
    s.plate R (pinTint α) = s.plate R' (pinTint β) := by
  rw [s.plate_surj (pinTint β) k.right k.surj, h]
  rfl

variable {s} [s.PPLaw]

theorem lift_demote (M : Term s Q X) :
    ((M.demote t α).lift e).cast (congrArg (· * X) (k.plate s h)) =
      (M.lift f).demote t' β := by
  apply Term.ext_pair_left t' β
  intro c d j
  rw [j.eval_demote, Term.eval_cast, Term.eval_lift, Term.eval_lift,
    (k.restrict j h).eval_demote]

theorem lift_promote (M : Term s P (s.plate R (pinTint α) * X)) :
    (t.promote α M).lift f =
      t'.promote β ((M.lift e).cast (congrArg (· * X) (k.plate s h))) := by
  apply Term.ext_pair_right t' β
  intro c d j
  rw [j.eval_promote, Term.eval_lift, Term.eval_cast, Term.eval_lift,
    (k.restrict j h).eval_promote]
  rfl

theorem lift_ker (M : Term s Q X) (p : s.N.Arr) :
    (M.ker t α p).lift f = (M.lift f).ker t' β p := by
  rw [Term.ker, Term.ker, Term.lift_inf, k.lift_promote h, Term.lift_comap,
    Term.lift_bot, Term.cast_comap]

theorem lift_exit (M : Term s Q X) (W : s.N.Ob) (p : s.N.Arr) :
    (M.exit t α W p).lift e = (M.lift f).exit t' β W p := by
  rw [Term.exit, Term.exit, Term.lift_map, ← k.lift_demote h M, Term.map_cast]

end PinSplit.Square

/-! ## Exits and exterior operations -/

namespace Term

variable [s.PPLaw] {R Q : Pins I} (t : PinSplit P R Q) (α : R.J ↪ ℕ)

theorem demote_le_demote_iff {M N : Term s Q X} :
    M.demote t α ≤ N.demote t α ↔ M ≤ N := by
  refine ⟨fun h => le_of_pair_right t α ?_, demote_mono _ _⟩
  intro c d j
  rw [← j.eval_demote, ← j.eval_demote]
  exact h c

theorem demote_injective :
    Function.Injective (fun M : Term s Q X => M.demote t α) := by
  intro M N h
  exact le_antisymm ((demote_le_demote_iff t α).mp h.le)
    ((demote_le_demote_iff t α).mp h.ge)

theorem demote_amp (M : Term s Q X) (Z : s.N.Ob) :
    (M.amp Z).demote t α = ((M.demote t α).amp Z).cast (mul_assoc ..) := by
  apply ext_pair_left t α
  intro c d j
  rw [j.eval_demote, eval_cast, eval_amp, eval_amp, j.eval_demote]

theorem exit_amp (M : Term s Q X) (Z : s.N.Ob) {W : s.N.Ob} {p : s.N.Arr}
    (hp : p :ₒ s.plate R (pinTint α) ⟶ W) :
    (M.amp Z).exit t α W p = ((M.exit t α W p).amp Z).cast (mul_assoc ..) := by
  rwₒ [exit, exit, demote_amp, amp_map, map_cast, cast_map, id_mul, mul_assoc p]

variable [s.PlugLaw]

theorem demote_map (M : Term s Q X) {f : s.N.Arr} (hf : f :ₒ X ⟶ Y) :
    (M.map Y f).demote t α =
      (M.demote t α).map _ ((s.plate R (pinTint α)).id * f) := by
  apply ext_pair_left t α
  intro c d j
  rwₒ [j.eval_demote, eval_map, eval_map, j.eval_demote, j.board s, id_mul, mul_assoc]

theorem exit_map (M : Term s Q X) {f : s.N.Arr} (hf : f :ₒ X ⟶ Y)
    {W : s.N.Ob} {p : s.N.Arr} (hp : p :ₒ s.plate R (pinTint α) ⟶ W) :
    (M.map Y f).exit t α W p = (M.exit t α W p).map _ (W.id * f) := by
  rwₒ [exit, exit, demote_map _ _ _ hf, map_map, map_map,
    ← comp_mul_comp, ← comp_mul_comp, comp_id, id_comp, id_comp, comp_id]

end Term

end OAI.NumberTheory.BSD.RADCOM.C10
