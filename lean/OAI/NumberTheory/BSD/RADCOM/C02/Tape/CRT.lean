module
import OAI.NumberTheory.HeckeWeil.AR.Shift
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.ImageRate
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Product
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Carry

/-!
# CRT on emitters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil Ent AR

variable [MapAPI] {M : WeightPlan}
variable {F : Type} [Field F] [NumberField F] {d : Dim M}
variable {G : Geo M.scale} [GroupLaw G] [EA G]


omit [MapAPI] in
lemma mono_digit_pair {N : Modulus} {p q : Nat.Primes} (hpq : p ≠ q)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : N.width ≤ u + v) :
    MonoMap ((digit F d N p u).pair (digit F d N q v)) := by
  let L := radix p u
  let R := radix q v
  let j := crtMap F d L R
  have h : MonoMap j.val := j.quasi.monoMap fun _ =>
    crtMap_injective (coprime_radix hpq ..)
  have he : j.val ∘ₑ (Op.id F d).eval N (L.times R) =
      (digit F d N p u).pair (digit F d N q v) :=
    funext fun _ => funext fun _ => crtMap_encode _ _ _
  rw [← he]
  refine h.comp (mono_eval_id ?_)
  rw [Modulus.width_times, width_radix p hu, width_radix q hv]
  exact hw


lemma sup_digit {N : Modulus} {p q : Nat.Primes} (hpq : p ≠ q)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : N.width ≤ u + v)
    {t : ℝ} (ht : 0 ≤ t) :
    pull 0 (digit F d N p u) (anchor t) ⊔ pull 0 (digit F d N q v) (anchor t)
      = (anchor t : Em G (label F d N)) := by
  have he (P Q : Reg M.scale) :
      (anchor t : Em G P) ⊞ₑ (anchor t : Em G Q) = anchor t := by
    apply Em.ext
    rw [Em.val_box, Em.val_anchor, Em.val_anchor, Em.val_anchor]
    exact G.cross_anchor P Q t
  rw [← Quasi.pull_pair (quasi_digit ..) (quasi_digit ..), he]
  exact pull_anchor_monoMap (mono_digit_pair hpq hu hv hw) ht

omit [MapAPI] in
lemma onto_digit {N : Modulus} (p : Nat.Primes)
    {u : ℝ} (hu : 0 ≤ u) (hw : u ≤ N.width) :
    Onto (digit F d N p u) :=
  onto_eval_id ((width_radix p hu).le.trans hw)


lemma len_pull_digit {N : Modulus} (p : Nat.Primes)
    {u : ℝ} (hu : 0 ≤ u) (hw : u ≤ N.width) {t : ℝ} (ht : 0 ≤ t) :
    len (pull 0 (digit F d N p u) (anchor t) : Em G (label F d N))
      = d.ratio * absDeg F * u * t := by
  rw [(onto_digit p hu hw).len_inflate_zero, len_anchor, Em.rate_eq,
    rate_label, width_radix p hu]
  rw [← anchor_zero]; exact anchor_mono ht

end OAI.NumberTheory.BSD.RADCOM.Tape
