module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.MotionDefs
public import Mathlib.RingTheory.Ideal.Prime

import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Local tests for rational identities

* `detect`: to force divisibility by x up to a p-power in a noncommutative ring,
  test at primes (containing x but avoiding p) of the central scalar ring.
* `Charge.exists_map`: mapping motions by formally inverting winding fees.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.LegTest
universe u

section Detect
open OreLocalization
variable {A : Type*} [CommRing A] {C : Type u} [Ring C]

private lemma clear_denominators (W : A →+* C) (central : ∀ x y, Commute (W x) y)
    (P : Submonoid A) (b : C)
    (h : ∀ (T : Type u) [Ring T] (φ : C →+* T),
      (∀ x ∈ P, IsUnit (φ (W x))) → φ b = 0) :
    ∃ x ∈ P, W x * b = 0 := by
  let S := P.map W
  have cen (s : S) (c : C) : s.val * c = c * s.val := by
    obtain ⟨_, x, _, rfl⟩ := s
    exact (central x c).eq
  let : OreSet S := {
    ore_right_cancel := fun a b s eq => ⟨s, (cen s a).trans (eq.trans (cen s b).symm)⟩
    oreNum := fun a _ => a
    oreDenom := fun _ s => s
    ore_eq := fun a s => cen s a }
  have z := h (OreLocalization S C) numeratorRingHom fun x hx =>
    numerator_isUnit (S := S) ⟨W x, x, hx, rfl⟩
  change numeratorHom b = (0 : OreLocalization S C) at z
  rw [numeratorHom_apply, OreLocalization.zero_def] at z
  obtain ⟨u, v, hz, -⟩ := oreDiv_eq_iff.mp z.symm
  obtain ⟨_, x, hx, rfl⟩ := u
  exact ⟨x, hx, hz.trans (mul_zero _)⟩

/-- Test central divisibility away from one denominator. -/
public lemma detect (W : A →+* C) (central : ∀ x y, Commute (W x) y)
    (p x : A) (b : C)
    (h : ∀ (Q : Ideal A), Q.IsPrime → x ∈ Q → p ∉ Q →
      ∀ (T : Type u) [Ring T] (φ : C →+* T),
        φ (W x) = 0 → (∀ a, a ∉ Q → IsUnit (φ (W a))) → φ b = 0) :
    ∃ n : ℕ, W x ∣ W (p^n) * b := by
  let J : Ideal C := {
    carrier := {c | W x ∣ c}
    zero_mem' := dvd_zero _
    add_mem' := by
      rintro _ _ ⟨a, rfl⟩ ⟨d, rfl⟩
      exact ⟨a+d, (mul_add ..).symm⟩
    smul_mem' := by
      rintro c _ ⟨d, rfl⟩
      exact ⟨c*d, ((central x c).symm.left_comm d)⟩ }
  have : J.IsTwoSided := ⟨fun c ha => dvd_mul_of_dvd_left ha c⟩
  let π := Ideal.Quotient.mk J
  have zx : π (W x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (dvd_refl _)
  let I : Ideal A := {
    carrier := {a | π (W a) * π b = 0}
    zero_mem' := by simp
    add_mem' := by simp +contextual [add_mul]
    smul_mem' := by simp +contextual [mul_assoc] }
  by_contra hn
  have hd : Disjoint (I : Set A) ↑(Submonoid.powers p) := by
    rw [Set.disjoint_left]
    rintro _ hI ⟨n, rfl⟩
    exact hn ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp ((map_mul π _ _).trans hI)⟩
  obtain ⟨Q, hQ, le, disj⟩ := I.exists_le_prime_disjoint _ hd
  have hx := le (show x ∈ I by change π (W x) * π b = 0; rw [zx, zero_mul])
  have hp : p ∉ Q := Set.disjoint_right.mp disj (Submonoid.mem_powers _)
  have hc (a c) : Commute ((π.comp W) a) c := by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact (central a c).map π
  obtain ⟨a, ha, za⟩ := clear_denominators (π.comp W) hc Q.primeCompl (π b)
    (fun T _ φ hu => h Q hQ hx hp T (φ.comp π)
      (by rw [RingHom.comp_apply, zx, map_zero]) hu)
  exact ha (le za)

end Detect

open CategoryTheory SharedCat

variable {D T : Type*} [Category* D] [Preadditive D]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [IsDirectedOrder T]
variable {X : T ⥤ D}

/-- Charging a shift for every fee paid. -/
public structure Charge (X : T ⥤ D) (C : Type*) [Ring C] where
  shift (d : T) (h : 0 ≤ d) : C
  shift_zero : shift 0 le_rfl = 1
  shift_add {d e} (h : 0 ≤ d) (k : 0 ≤ e) : shift (d+e) (add_nonneg h k) = shift d h * shift e k
  central (d h x) : Commute (shift d h) x
  pay {d} (f : Sat X X d) : C
  pay_id : pay (Sat.id X) = 1
  pay_add {d} (f g : Sat X X d) : pay (f+g) = pay f + pay g
  pay_comp {d e} (f : Sat X X d) (g : Sat X X e) :
    pay (f.comp g) = pay g * pay f
  pay_relax {d e} (p : d ≤ e) (f : Sat X X d) :
    pay (f.relax p) = shift (e-d) (sub_nonneg.mpr p) * pay f

namespace Charge
variable {C : Type*} [Ring C] (F : Charge X C)
variable {B : Type*} [Ring B] (φ : C →+* B)

omit [Preadditive D] in
private lemma two (x y : Motion X X) :
    ∃ d, 0 ≤ d ∧ ∃ f g : Sat X X d, f.motion = x ∧ g.motion = y := by
  induction x, y using Motion.inductionOn₂ with | motion d f g =>
  obtain ⟨e,p,q⟩ := exists_ge_ge 0 d
  exact ⟨e, p, f.relax q, g.relax q, by simp, by simp⟩

variable (hu : ∀ d h, IsUnit (φ (F.shift d h)))
include hu

omit [IsDirectedOrder T] in
private lemma compat {d e} (h : 0 ≤ d) (p : d ≤ e) (f : Sat X X d) (x : B) :
    φ (F.pay (f.relax p)) = φ (F.shift e (h.trans p)) * x ↔
    φ (F.pay f) = φ (F.shift d h) * x := by
  have hs := F.shift_add (sub_nonneg.mpr p) h
  simp only [sub_add_cancel] at hs
  rw [F.pay_relax p f, hs, map_mul, map_mul, mul_assoc]
  exact ⟨(hu _ _).mul_left_cancel, congrArg _⟩

private lemma each (x : Motion X X) :
    ∃ y : B, ∀ {d} (h : 0 ≤ d) (f : Sat X X d), f.motion = x →
      φ (F.pay f) = φ (F.shift d h) * y := by
  obtain ⟨d,h,f,-,hf,-⟩ := two x x
  obtain ⟨u, hu'⟩ := (hu d h).exists_right_inv
  let y := u * φ (F.pay f)
  have t : φ (F.pay f) = φ (F.shift d h) * y := by
    unfold y
    rw [← mul_assoc, hu', one_mul]
  refine ⟨y, fun {e} he g hg => ?_⟩
  obtain ⟨a,p,q,m⟩ := (Sat.motion_eq f g).mp (hf.trans hg.symm)
  apply (F.compat φ hu he q g y).mp
  simpa only [m] using (F.compat φ hu h p f y).mpr t

@[expose] public def Settled (ψ : Motion X X →+* B) : Prop :=
  ∀ {d} (h : 0 ≤ d) (f : Sat X X d),
    φ (F.pay f) = φ (F.shift d h) * ψ f.motion

public lemma exists_map : ∃ ψ, F.Settled φ ψ := by
  choose r hr using F.each φ hu
  have add (x y : Motion X X) : r (x+y) = r x + r y := by
    obtain ⟨d,h,f,g,hf,hg⟩ := two x y
    have eq : (f+g).motion = x+y := by rw [Motion.motion_add, hf,hg]
    apply (hu d h).mul_left_cancel
    rw [mul_add, ← hr _ h _ eq, ← hr _ h _ hf, ← hr _ h _ hg, ← map_add, ← F.pay_add]
  have one : r 1 = 1 := by
    simpa [F.shift_zero, F.pay_id] using (hr 1 le_rfl (Sat.id _) rfl).symm
  have mul (x y : Motion X X) : r (x*y) = r x * r y := by
    obtain ⟨d,h,f,g,hf,hg⟩ := two x y
    have eq : (g.comp f).motion = x*y := by rw [Motion.motion_comp',hf,hg]
    apply (hu _ (add_nonneg h h)).mul_left_cancel
    have cm : Commute (φ (F.shift d h)) (φ (F.pay f)) :=
      (F.central ..).map φ
    rw [← hr _ _ _ eq, F.shift_add h h, map_mul, mul_assoc, ← mul_assoc _ (r x),
      ← hr _ h _ hf, cm.left_comm, ← hr _ h _ hg, ← map_mul, ← F.pay_comp]
  refine ⟨{ toFun := r
            map_one' := one
            map_mul' := mul
            map_zero' := by simpa using (add 0 0).symm
            map_add' := add }, ?_⟩
  exact fun h f => hr _ h f rfl

public lemma settled_zero {ψ} (hs : F.Settled φ ψ)
    {d} (f : Sat X X d)
    (h : ψ f.motion = 0) : φ (F.pay f) = 0 := by
  obtain ⟨e,p,q⟩ := exists_ge_ge 0 d
  have he := hs p (f.relax q)
  rw [F.pay_relax, map_mul] at he
  apply (hu _ (sub_nonneg.mpr q)).mul_left_cancel
  simpa [h] using he

public lemma settled_commute {ψ} (hs : F.Settled φ ψ)
    (b) (hb : ∀ c, Commute b (φ c)) (x : Motion X X) :
    Commute b (ψ x) := by
  obtain ⟨d,h,f,-,hf,-⟩ := two x x
  subst x
  apply (hu _ h).mul_left_cancel
  rw [(hb _).symm.left_comm, ← mul_assoc _ _ b, ← hs h]
  exact hb _

end Charge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.LegTest
