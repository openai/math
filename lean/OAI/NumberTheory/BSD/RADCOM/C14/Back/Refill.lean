module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local

/-!
# Refill a bar up to a suffix allowance

`refill` inside specialization with arbitrary cut as limit on the suffix.
Tail projection exactly the intersection; front preimage whole prefix.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} (v : W.Place)

/-- Refill in the specialized cut X; suffix allowance V. -/
def refill (T d : ℝ) (A : W.C.Ob) (X : W.G.Back.Cut) (V : W.C.Back.Cut) : W.C.Back.Cut :=
  v.bar (T+d) A X ⊓ v.tailPre T (T+d) A V

variable {A B : W.C.Ob} {T d : ℝ} {X Y : W.G.Back.Cut} {U V : W.C.Back.Cut}

theorem refill_bar (T d A X V) : v.refill T d A X V ≤ v.bar (T+d) A X := inf_le_left

@[wt] theorem refill_le [BackAPI] (T d A X V) : v.refill T d A X V ≤ (v.bred (T+d) A).full :=
  (v.refill_bar ..).trans (v.bar_le ..)

variable [W.Strict] [BackLocal]

namespace Refill
-- auxiliary lemmas for modularity of suffix/front
variable {s h : ℝ}

theorem im_le_pre (hs : 0 ≤ s) (l : s ≤ h) (a : W.Bundle A) (V) :
    (v.paste s h A).im ≤ v.tailPre s h A V := by
  rw [(v.shortExact_paste hs l a).eq]
  exact Arr.ker_le_comap ..

theorem tail_inf (hs : 0 ≤ s) (l : s ≤ h) (a : W.Bundle A)
    (hu : U ≤ (v.bred h A).full) (hv : V ≤ (v.bred (h-s) A).full) :
    v.tailPart s h A (U ⊓ v.tailPre s h A V) = v.tailPart s h A U ⊓ V := by
  have hx : U ⊓ v.tailPre s h A V ≤ (v.bred h A).full := inf_le_left.trans hu
  apply le_antisymm
  · exact le_inf (v.tailPart_mono _ _ _ inf_le_left)
      ((v.tailPart_le_iff hs l hx hv).mpr inf_le_right)
  have hy := le_trans (inf_le_right (a := v.tailPart s h A U)) hv
  have hz := v.tailPart_le hs l A (U ⊓ v.tailPre s h A V)
  rw [← v.tailPart_tailPre hs l a hy,
    v.tailPart_le_iff hs l (by wt) hz, v.tailPre_tailPart hs l a hx,
    ← sup_inf_assoc_of_le _ (im_le_pre v hs l a V),
    ← v.tailPre_tailPart hs l a hu]
  exact le_inf (v.tailPre_mono _ _ _ inf_le_left) (v.tailPre_mono _ _ _ inf_le_right)

theorem front_inf (hs : 0 ≤ s) (l : s ≤ h) (a : W.Bundle A) (U V) :
    v.frontPart s h A (U ⊓ v.tailPre s h A V) = v.frontPart s h A U := by
  rw [frontPart, Arr.comap_inf]
  exact inf_eq_left.mpr ((Arr.map_le_iff_le_comap (by wt)).mp
    ((Arr.map_le_im ..).trans (im_le_pre v hs l a V)))

theorem im_eq_pre_bot (hs : 0 ≤ s) (l : s ≤ h) (a : W.Bundle A) :
    (v.paste s h A).im = v.tailPre s h A ⊥ := by
  apply le_antisymm (im_le_pre v hs l a _)
  simpa using (v.tailPre_mono _ _ _ bot_le).trans_eq (v.tailPre_tailPart hs l a bot_le)

end Refill

variable [BackAPI]

theorem le_refill_iff (hT : 0 ≤ T) (hd : 0 ≤ d) (hv : V ≤ (v.bred d A).full) :
    U ≤ v.refill T d A X V ↔ U ≤ v.bar (T+d) A X ∧ v.tailPart T (T+d) A U ≤ V := by
  rw [refill, le_inf_iff]
  exact and_congr_right fun l =>
    (v.tailPart_le_iff hT (le_add_of_nonneg_right hd) (l.trans (v.bar_le ..))
      (by simpa using hv)).symm

omit [BackAPI] in
theorem refill_mono (T d A X) : Monotone (v.refill T d A X) :=
  fun _ _ h => inf_le_inf le_rfl (v.tailPre_mono _ _ _ h)

variable {v}

namespace Extended

omit [BackLocal] [W.Strict] in
theorem bar_inf_refill (e : v.Extended) (h : 0 ≤ T+d)
    (x : W.BHost A X) (l : Y ≤ X) (V) :
    v.bar (T+d) A Y ⊓ v.refill T d A X V = v.refill T d A Y V := by
  rw [refill, ← inf_assoc, inf_eq_left.mpr (e.bar_mono h x l), refill]

theorem tail_refill (e : v.Extended) (hT : 0 ≤ T) (hd : 0 ≤ d)
    (x : W.BHost A X) (hv : V ≤ (v.bred d A).full) :
    v.tailPart T (T+d) A (v.refill T d A X V) = v.bar d A X ⊓ V := by
  have l : T ≤ T+d := le_add_of_nonneg_right hd
  rw [refill, Refill.tail_inf v hT l x.bundle (v.bar_le ..) (by simpa using hv),
    e.tailPart_bar hT l x, add_sub_cancel_left]

omit [BackAPI] in
theorem front_refill (e : v.Extended) (hT : 0 ≤ T) (hd : 0 ≤ d)
    (x : W.BHost A X) (V) :
    v.frontPart T (T+d) A (v.refill T d A X V) = v.bar T A X := by
  have l : T ≤ T+d := le_add_of_nonneg_right hd
  rw [refill, Refill.front_inf v hT l x.bundle, e.frontPart_bar hT l x]

end Extended

theorem Normal.mass_refill (n : v.Normal) (hT : 0 ≤ T) (hd : 0 ≤ d)
    (x : W.BHost A X) (hv : V ≤ (v.bred d A).full) :
    W.bmass (v.refill T d A X V) = T * len X + W.bmass (v.bar d A X ⊓ V) := by
  rw [← v.bmass_split hT (le_add_of_nonneg_right hd) x.bundle (by wt),
    n.front_refill hT hd x, n.tail_refill hT hd x hv, n.bmass_bar hT x]

variable (v)

theorem refill_le_of (hT : 0 ≤ T) (hd : 0 ≤ d) (a : W.Bundle A)
    (front : v.refill T d A X ⊥ ≤ U)
    (tail : V ≤ v.tailPart T (T+d) A (v.bar (T+d) A X ⊓ U)) :
    v.refill T d A X V ≤ U := by
  have l := le_add_of_nonneg_right (a := T) hd
  calc
    _ ≤ _ := v.refill_mono _ _ _ _ tail
    _ = v.refill T d A X ⊥ ⊔ (v.bar (T+d) A X ⊓ U) := by
      rw [refill, v.tailPre_tailPart hT l a (by wt),
        Refill.im_eq_pre_bot v hT l a, refill, ← inf_sup_assoc_of_le _ inf_le_left]
    _ ≤ U := sup_le front inf_le_right

variable {v}

/-- The gap between the refilled part of X and all of Y≤X.
Used with the common suffix allowance V regardless of T. -/
theorem Normal.gap_refill (n : v.Normal) (hT : 0 ≤ T) (hd : 0 ≤ d)
    (x : W.BHost A X) (l : Y ≤ X) (hv : V ≤ (v.bred d A).full) :
    W.bmass.gap (v.refill T d A X V) (v.bar (T+d) A Y) =
      T * (len X - len Y) + (W.bmass (v.bar d A X ⊓ V) - W.bmass (v.bar d A Y ⊓ V)) := by
  rw [Charge.gap, inf_comm, n.bar_inf_refill (add_nonneg hT hd) x l,
    n.mass_refill hT hd x hv, n.mass_refill hT hd ⟨x.bundle,l.trans x.le⟩ hv]
  ring

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
