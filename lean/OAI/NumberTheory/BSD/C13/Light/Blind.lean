module

public import OAI.NumberTheory.BSD.C13.Light.Secant
public import OAI.NumberTheory.BSD.C06.LexCut.Length
public import OAI.NumberTheory.BSD.Cat.Qlen
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
# Blindness of rank

In a split scope, if a width module is good at all widths positive on
the marker block, its volume at any valid width depends only on the
marker block. And whenever volume has this property, so do lengths
of compatible cuts.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped ComplexOrder

variable {E : Geo} {J : Scope} {C : Stage} {S : Split J} {x y p : Width}

lemma EStep.toSquareStep (h : EStep J p) : SquareStep J p := by
  obtain ⟨_, _, hx, hq, rfl⟩ := h
  exact .smul_outer hx hq

namespace LexMod

abbrev Blind (F : LexMod (widthChart E J) C) (S : Split J) :=
  S.Blind (fun x => (F.eval x).vol)

lemma Blind.vol_eq {F : LexMod (widthChart E J) C} (h : F.Blind S)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (e : S.mm x = S.mm y) :
    (F.eval x).vol = (F.eval y).vol :=
  h hx hy e

variable [LexLength]
variable (F : LexMod (widthChart E J) C)

lemma wideMono_vol : WideMono J (fun x => (F.eval x).vol) :=
  fun _ _ hx hp => F.vol_mono hx (hx.add hp.good) (le_add_of_nonneg_right hp.nonneg)

lemma wideConvex_vol : WideConvex J (fun x => (F.eval x).vol) :=
  fun _ _ hx hp => F.vol_convex hx hp.toSquareStep

lemma blind_of_good (S : Split J) (h : ∀ ⦃x⦄, S.pos x → F.Good x) : F.Blind S :=
  S.blind_of_affine (fun _ _ => (F.eval _).vol_nonneg) F.wideConvex_vol F.wideMono_vol
    (fun _ _ hx hp => (h hx).vol_affine hp.toSquareStep)

variable {F}

namespace Cut

variable (X : F.Cut)

lemma wideMono_len : WideMono J (fun x => len (X.eval x)) :=
  fun _ _ hx hp => X.len_mono_psd hx (hx.add hp.good) (le_add_of_nonneg_right hp.nonneg)

lemma wideConvex_len : WideConvex J (fun x => len (X.eval x)) :=
  fun _ _ hx hp => X.len_convex hx hp.toSquareStep

lemma qlen_mono_psd
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : x ≤ y) :
    qlen (X.eval x) ≤ qlen (X.eval y) :=
  len_interval_mono (X := X) le_top hx hy h

lemma wideMono_qlen : WideMono J (fun x => qlen (X.eval x)) :=
  fun _ _ hx hp => X.qlen_mono_psd hx (hx.add hp.good) (le_add_of_nonneg_right hp.nonneg)

lemma blind_len (h : F.Blind S) : S.Blind (fun x => len (X.eval x)) := by
  apply S.blind_of_mono F.wideConvex_vol h X.wideMono_len
  change WideMono J (fun x => (F.eval x).vol - len (X.eval x))
  simpa only [qlen, Obj.len_top] using X.wideMono_qlen

lemma blind_qlen (h : F.Blind S) : S.Blind (fun x => qlen (X.eval x)) := by
  simp only [qlen, Obj.len_top]
  exact h.sub (X.blind_len h)

lemma blind_sub (h : F.Blind S) : X.sub.Blind S := by
  simpa only [Blind, sub_eval_vol] using X.blind_len h

lemma blind_gap (Y : F.Cut) (h : F.Blind S) : S.Blind (fun x => gap (X.eval x) (Y.eval x)) := by
  simp only [gap_eq]
  exact (X.blind_len h).sub ((X ⊓ Y).blind_len h)

lemma gap_eq_of_blind (Y : F.Cut) (h : F.Blind S)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (e : S.mm x = S.mm y) :
    gap (X.eval x) (Y.eval x) = gap (X.eval y) (Y.eval y) :=
  X.blind_gap Y h hx hy e

lemma len_eq_of_blind (h : F.Blind S)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (e : S.mm x = S.mm y) :
    len (X.eval x) = len (X.eval y) :=
  X.blind_len h hx hy e

lemma qlen_eq_of_blind (h : F.Blind S)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (e : S.mm x = S.mm y) :
    qlen (X.eval x) = qlen (X.eval y) :=
  X.blind_qlen h hx hy e

lemma eval_le_iff_of_blind [C.Strict] (Y : F.Cut) (h : F.Blind S)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (e : S.mm x = S.mm y) :
    X.eval x ≤ Y.eval x ↔ X.eval y ≤ Y.eval y := by
  rw [← gap_eq_zero, ← gap_eq_zero, X.gap_eq_of_blind Y h hx hy e]

end Cut
end LexMod
end OAI.NumberTheory.BSD
