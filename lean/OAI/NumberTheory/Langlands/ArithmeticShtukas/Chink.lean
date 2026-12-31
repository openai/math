module

public import OAI.NumberTheory.Langlands.Dome

/-!
# Narrowing defect in the narrow category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
open Filter LatticeModifications
open scoped Ac

open Cloud Depths
variable [Wires.ExtensionKit.{0,0}]
variable (A : Cloud)
variable {d e : Width} (h : d ≤ e)

def descend (X : A.N) (q : Sb (A.W.aperture e X)) : Sb (A.W.aperture d X) :=
  (A.spread d X).symm ((A.W.down h X).push (A.spread e X q))

lemma descend_refl (X : A.N) (q : Sb (A.W.aperture d X)) :
    descend A (le_rfl : d ≤ d) X q = q := by
  rw [descend, Wires.down_refl, Mor.aid_push, OrderIso.symm_apply_apply]

variable [QLinear A.C]

lemma descend_broaden (X : A.N) (q : Sb (A.W.aperture e X)) :
    (A.broaden h).sub (descend A h X q) = (A.reduce h X).push q := by
  apply (Aperture.faithful A.C e).sub_injective
  rw [← (A.broaden_exact h).seq_sub]
  refine Eq.trans ?_ ((Aperture.exact A.C e).sub_push (A.reduce h X) q).symm
  exact (A.spread d X).apply_symm_apply _

lemma broaden_rk {X} (q : Sb ((A.W.aperture d).obj X)) :
    ((e : ℝ) / d) * rk ((A.broaden h).sub q) = rk q := by
  let b := A.broaden h
  let s := b.sub q
  have l : rk s = len _ (b q.obj) :=
    (len _).iso (s.incl_monic.iso ((A.broaden_exact h).map_monic q.incl_monic) s.range_incl)
  rw [l]
  exact A.broaden_len h _

lemma descend_gap (X : A.N) (s : Sb (A.W.aperture d X)) (q : Sb (A.W.aperture e X)) :
    gap s (descend A h X q) =
      ((e : ℝ) / d) * gap ((A.broaden h).sub s) ((A.reduce h X).push q) := by
  rw [← descend_broaden, gap, gap, ← (A.broaden_exact h).sub_inf,
    mul_sub, broaden_rk, broaden_rk]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.RawD
open Filter LatticeModifications
open scoped Ac _root_.Topology

open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Timbral Vista


variable {rd : x.RawD s r} {Y : I → PIT.Grade} {z : x.Pose v}
variable {u : I → {x : ℝ // 0 < x}}

lemma Still.chink (h : rd.Still Y z j U u)
    {k : x.Season} (w : k.level ≤ j.level) :
    Tendsto (fun i => (z.dome k U).factor i *
        gap (rd.rime Y z i (k.level i))
          (descend z.lens.A (w i) _ (rd.rime Y z i (j.level i))) / (u i)) U.f (𝓝 0) := by
  apply (h k.level w).congr'
  filter_upwards [(z.high U w).factor] with i e
  have e' : (z.dome k U).factor i * ((j.level i).1 / (k.level i).1) =
      (z.dome j U).factor i := by
    rw [← mul_div_assoc, ← div_mul_eq_mul_div, ← e, div_mul_cancel₀ _ (j.level i).2.ne']
  erw [descend_gap z.lens.A (w i), ← mul_assoc, e']
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.RawD
