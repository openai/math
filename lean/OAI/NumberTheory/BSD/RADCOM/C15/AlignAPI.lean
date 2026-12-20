module
public import OAI.NumberTheory.BSD.RADCOM.C15.Align
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Bracket
public import OAI.NumberTheory.BSD.RADCOM.Mix.Transfer
public import OAI.NumberTheory.BSD.RADCOM.Mix.Action

/-!
# Alignment API
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)

/-- Specialized coordinate-label test. -/
abbrev redTest (v : W.Place) (h : ℝ) (p : Post a) (A : HMat ℕ)
    (d : Coord) (x : Option KB) (r : ℚ) :=
  M.redShort v h p.fr A (d.width p.z r) (d.ell T.E p.z x r)

class Alignment [W.Zonal] : Prop where
  /-- Two labels: jointly injective. -/
  test_inf_ker {p : Post a} {A w} {d : Coord} {x y} {r s : ℚ} :
    p.OK A w → 0 ≤ r → 0 ≤ s → d.deg * (r+s) < w → x ≠ y →
    (M.test p A d x r).ker ⊓ (M.test p A d y s).ker = ⊥
  /-- Joint injectivity on good reductions. -/
  redTest_inf_ker {q h} {p : Post a} {A w} {d : Coord} {r s : ℚ} :
    T.E.Good q → 0 ≤ h → p.OK A w → 0 ≤ r → 0 ≤ s → d.deg * (r+s) < w →
    (M.redTest (W.place (some q)) h p A d (basic false) r).ker ⊓
      (M.redTest (W.place (some q)) h p A d (basic true) s).ker = ⊥

  /-- Label test kills the packet. -/
  bpacket_le_test {p : Post a} {A w} {d : Coord} {r : ℚ} {P : T.E.dyadic} :
    p.OK A w → 0 ≤ r → d.deg * r < w →
    M.bpacket p.fr A p.z P r ≤ (M.test p A d (d.label P.val) r).ker
  /-- Alignment persists on shortening the left cut. -/
  align_short {p q A B U V e} {r : ℚ} {m w w'} :
    M.Align p q A B U V e →
    p.OK A w → q.OK B w' → 0 ≤ e → 0 ≤ r → 2*e+r < w → 2*e < w' →
    Adm (r • p.sq) m →
    M.Align p q (A - r • p.sq) B ((M.short p.fr A (r • p.sq) m).map U) V e
  /-- Alignment forces support on a label, even from one deep cut. -/
  align_force {p q A B U V e} {d : Coord} {x} {r : ℚ} {w w'} :
    M.Align p q A B U V e →
    U ≠ ⊥ → U ≤ (M.test p A d x r).ker →
    p.OK A w → q.OK B w' → 0 < e → 0 ≤ r → 10*e+d.deg*r < w → 10*e < w' →
    V ≤ (M.test q B d x (2*e)).ker
  /-- Alignment is symmetric. -/
  align_symm {p q A B U V e w w'} :
    M.Align p q A B U V e →
    p.OK A w → q.OK B w' → 0 ≤ e → 2*e < w → 2*e < w' →
    M.Align q p B A V U e


  /-- A bracket kills the aligned product. -/
  align_bracket {p q A B U V e} {d : Coord} {w w'} :
    M.Align p q A B U V e →
    p.OK A w → q.OK B w' → 0 ≤ e → d.deg*e < w → d.deg*e < w' →
    U * V ≤ (M.short (p.fr ⊔ q.fr) (A+B) (d.brWidth p.z q.z 1 e)
      (d.bracket T.E p.z q.z 1 e)).ker

/-- The alignment theorem. -/
class AlignAPI : Prop where
  alignment {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)
    [W.Zonal] [M.Laws] [M.Action] [M.Transfer] : M.Alignment

attribute [instance] AlignAPI.alignment

variable [W.Zonal] [M.Alignment]

lemma test_inf_ker {p : Post a} {A w} {d : Coord} {x y} {r s : ℚ} :
    p.OK A w → 0 ≤ r → 0 ≤ s → d.deg * (r+s) < w → x ≠ y →
    (M.test p A d x r).ker ⊓ (M.test p A d y s).ker = ⊥ :=
  Alignment.test_inf_ker (M := M)

lemma redTest_inf_ker {q h} {p : Post a} {A w} {d : Coord} {r s : ℚ} :
    T.E.Good q → 0 ≤ h → p.OK A w → 0 ≤ r → 0 ≤ s → d.deg * (r+s) < w →
    (M.redTest (W.place (some q)) h p A d (basic false) r).ker ⊓
      (M.redTest (W.place (some q)) h p A d (basic true) s).ker = ⊥ :=
  Alignment.redTest_inf_ker (M := M)

lemma bpacket_le_test {p : Post a} {A w} {d : Coord} {r : ℚ} {P : T.E.dyadic} :
    p.OK A w → 0 ≤ r → d.deg * r < w →
    M.bpacket p.fr A p.z P r ≤ (M.test p A d (d.label P.val) r).ker :=
  Alignment.bpacket_le_test (M := M)

variable {M}

lemma Align.short {p q A B U V e} {r : ℚ} {m w w'} :
    M.Align p q A B U V e →
    p.OK A w → q.OK B w' → 0 ≤ e → 0 ≤ r → 2*e+r < w → 2*e < w' →
    Adm (r • p.sq) m →
    M.Align p q (A - r • p.sq) B ((M.short p.fr A (r • p.sq) m).map U) V e :=
  Alignment.align_short (M := M)

lemma Align.force {p q A B U V e} {d : Coord} {x} {r : ℚ} {w w'} :
    M.Align p q A B U V e →
    U ≠ ⊥ → U ≤ (M.test p A d x r).ker →
    p.OK A w → q.OK B w' → 0 < e → 0 ≤ r → 10*e+d.deg*r < w → 10*e < w' →
    V ≤ (M.test q B d x (2*e)).ker :=
  Alignment.align_force (M := M)

lemma Align.symm {p q A B U V e w w'} :
    M.Align p q A B U V e →
    p.OK A w → q.OK B w' → 0 ≤ e → 2*e < w → 2*e < w' →
    M.Align q p B A V U e :=
  Alignment.align_symm (M := M)

lemma Align.bracket {p q A B U V e} {d : Coord} {w w'} :
    M.Align p q A B U V e →
    p.OK A w → q.OK B w' → 0 ≤ e → d.deg*e < w → d.deg*e < w' →
    U * V ≤ (M.short (p.fr ⊔ q.fr) (A+B) (d.brWidth p.z q.z 1 e)
      (d.bracket T.E p.z q.z 1 e)).ker :=
  Alignment.align_bracket (M := M)

end OAI.NumberTheory.BSD.RADCOM.Mix
