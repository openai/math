module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic

/-!
# Multiplicative action laws

Common properties of `W.act` and `W.actAt` used to form wall systems.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet LitMult Filter

/-- Multiplicative action on positive definite widths. -/
structure HorizontalActs (E : Curve) {C : Sheet} (X : HMat ℕ → C.Ob)
    (d : HMat ℕ → HMat ℕ → LitMult E → C.Arr) : Prop where
  on (A B m) : d A B m :ₒ X A ⟶ X B
  congr {s A B m n} : HMat.PD A s → HMat.PD B s → Adm (B-A) m →
    m =ᶠ[divFilter] n → d A B m = d A B n
  one {s A} : HMat.PD A s → d A A 1 = (X A).id
  comp {s A B T m n} : HMat.PD A s → HMat.PD B s → HMat.PD T s →
    Adm (B-A) m → Adm (T-B) n →
    d B T n ⊚ d A B m = d A T (n * m)

lemma HorizontalActs.central {E : Curve} {C : Sheet} {X : HMat ℕ → C.Ob}
    {d : HMat ℕ → HMat ℕ → LitMult E → C.Arr}
    {s : Finset ℕ} {A B S T : HMat ℕ} {m n : LitMult E}
    (h : HorizontalActs E X d)
    (a : A.PD s) (b : B.PD s) (u : S.PD s) (t : T.PD s)
    (eq : T-B = S-A) (hm : Adm (B-A) m) (hn : Adm (S-A) n) :
    d B T n ⊚ d A B m = d S T m ⊚ d A S n := by
  have eq' : T-S = B-A := by
    rw [sub_eq_iff_eq_add.mp eq]; abel
  rw [h.comp a b t hm (eq.symm ▸ hn), h.comp a u t hn (eq'.symm ▸ hm), mul_comm n]

namespace Coh

variable (W : Coh) [W.Coords] [HorizontalAPI] (E : Curve) (p : Nat.Primes)
    {s : Finset ℕ} {A B S T : HMat ℕ} {h : ℝ}

lemma actAt_congr {E : Curve} {m n : LitMult E} (h : ℝ)
    (a : A.PD s) (b : B.PD s) (hm : Adm (B-A) m) (e : m =ᶠ[divFilter] n) :
    W.actAt E p h A B m = W.actAt E p h A B n := by
  rw [actAt, actAt, W.act_congr a b hm e]

lemma actAt_one (hh : 0 ≤ h) (a : A.PD s) :
    W.actAt E p h A A 1 = ((W.place p).red h (W.horiz E A)).id := by
  rw [actAt, W.act_one E a]
  exact ((W.place p).specializes_id hh (W.neutral_horiz E a).bundle).shadow

lemma actAt_comp {E : Curve} {m n : LitMult E} (hh : 0 ≤ h)
    (a : A.PD s) (b : B.PD s) (t : T.PD s) (hm : Adm (B-A) m) (hn : Adm (T-B) n) :
    W.actAt E p h B T n ⊚ W.actAt E p h A B m = W.actAt E p h A T (n * m) := by
  have z := (W.spec_act p hh b t hn).comp (W.spec_act p hh a b hm) (W.extended _)
  rw [W.act_comp a b t hm hn] at z
  exact z.shadow.symm

lemma hActs : HorizontalActs E (fun A => W.η.ob (W.horiz E A)) (W.act E) where
  on := W.act_on E
  congr := W.act_congr
  one := W.act_one E
  comp := W.act_comp

lemma hActsAt (hh : 0 ≤ h) :
    HorizontalActs E (fun A => (W.place p).red h (W.horiz E A)) (W.actAt E p h) where
  on := W.actAt_on E p h
  congr := W.actAt_congr p h
  one := W.actAt_one E p hh
  comp := W.actAt_comp p hh

variable {E} {m n : LitMult E}

lemma act_central (a : A.PD s) (b : B.PD s) (u : S.PD s) (t : T.PD s)
    (eq : T-B = S-A) (hm : Adm (B-A) m) (hn : Adm (S-A) n) :
    W.act E B T n ⊚ W.act E A B m = W.act E S T m ⊚ W.act E A S n :=
  (W.hActs E).central a b u t eq hm hn

lemma actAt_central (hh : 0 ≤ h) (a : A.PD s) (b : B.PD s) (u : S.PD s) (t : T.PD s)
    (eq : T-B = S-A) (hm : Adm (B-A) m) (hn : Adm (S-A) n) :
    W.actAt E p h B T n ⊚ W.actAt E p h A B m =
      W.actAt E p h S T m ⊚ W.actAt E p h A S n :=
  (W.hActsAt E p hh).central a b u t eq hm hn

end Coh
end OAI.NumberTheory.BSD.RADCOM
