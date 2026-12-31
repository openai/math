module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Shorten
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ExactSends

/-!
## Retightening along a rail

An iso-respecting path of equal-fare meals at long width also
gives one at short width. Hence shortening-respects-mask can be
tested at either end.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open LatticeModifications Supply PIT Emission Cuisine Filter

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

open scoped Ac

variable {P : PairYears K S} {r : ℝ} {s : P.Slides}
  (h : P.Regular U r s) {volw voln : Qty → ℝ}
  {a b : Batch (P.yr.machine m).N}

variable {Z : Type}
  (c : Recipe U (P.wide.lamp m) Z)
  (d : Recipe U (P.yr.lamp m) Z)

def Carries (q : Qty) (z : Z) (a : Batch (P.yr.machine m).N) :=
  (shorten h m a).push (c.k q a z) ≤ h.incl.sub (d.k q a z)

variable {c d} {q : Qty} {z : Z}

omit [Serre.Available] in
private lemma reflects_iso {C D : Ac} [Abel C] [Abel D] [Measured D]
    (F : AF D C) (hf : F.Faithful)
    {X Y : C} {A B : D} (f : Mor X Y) (g : Mor A B)
    (i : f.IsIso) {s : Mor X (F A)} (t : Mor Y (F B)) (e : t.Epic)
    (w : f ≫ₐ t = s ≫ₐ F.map g)
    (l : len D A = len D B) : g.IsIso := by
  have he := i.epic.seq e
  rw [w] at he
  have hr := (len D).rk_epic (hf.of_map_epic he.of_seq)
  have u : (len D).Faithful := Measured.faithful
  exact u.isIso_iff.mpr ⟨hr.trans l.symm,hr⟩

lemma carries_edge [GeneralizedBooleanAlgebra Z]
    (vw : Worthy (m.station U F) (P.wide.lamp m) volw)
    (vn : Worthy (m.station U F) (P.yr.lamp m) voln)
    {wide : Qty → Prop} {α β}
    (hc : c.Good (m.station U F) wide α)
    (hd : d.Good (m.station U F) wide β)
    (w : wide q) {y y' k k' n}
    (sa : Swell (P.yr.machine m) (m.station U F) q a y k n)
    (sb : Swell (P.yr.machine m) (m.station U F) q b y' k' n)
    (l : ∀ᶠ i in U.f, y i ≤ y' i)
    (f : Tape (P.yr.machine m) a b)
    (hi : (mealMap U (P.wide.lamp m) f).IsIso) :
    Carries h c d q z a ↔ Carries h c d q z b := by
  have wa : Fair U P m a := ⟨vw.fits sa,vn.fits sa⟩
  have wb : Fair U P m b := ⟨vw.fits sb,vn.fits sb⟩
  have sq := shorten_natural h wa wb f
  have ki := reflects_iso h.incl (h.scales.faithful h.1) _ _
    hi _ (shorten_epic h wb) sq ((vn.price sa).trans (vn.price sb).symm)
  have x := h.scales.exact
  unfold Carries
  have A : (mealMap U (P.wide.lamp m) f).push (c.k q a z) = c.k q b z :=
    hc.sends_exact w sa sb l f hi z
  have B : (mealMap U (P.yr.lamp m) f).push (d.k q a z) = d.k q b z :=
    hd.sends_exact w sa sb l f ki z
  rw [← A, ← B, ← Mor.seq_push, sq, Mor.seq_push, x.sub_push,
    (x.map_monic ki.monic).push_le_push]

omit [Serre.Available] in
private lemma null_arrow {C : Ac} [Abel C] [Measured C]
    {X Y : C} (f : Mor X Y) (hl : len C X ≤ 0) : f = 0 := by
  have u : (len C).Faithful := Measured.faithful
  have z := u.eq_zero.mp (le_antisymm hl ((len C).nonneg X))
  exact z.eq_from _

lemma carries_nonpos
    (vw : Worthy (m.station U F) (P.wide.lamp m) volw)
    {y k n} (sa : Swell (P.yr.machine m) (m.station U F) q a y k n)
    (hn : n ≤ 0) (hq : 0 ≤ volw q) : Carries h c d q z a := by
  have hz : shorten h m a = 0 := null_arrow _
    ((vw.price sa).le.trans (mul_nonpos_of_nonpos_of_nonneg hn hq))
  rw [Carries, hz, Mor.zero_push]
  exact bot_le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
