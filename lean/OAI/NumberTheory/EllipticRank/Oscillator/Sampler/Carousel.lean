module
public import OAI.NumberTheory.EllipticRank.Oscillator.Sampler.Draw
import Mathlib.Logic.Equiv.Fintype

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Carousel
open Equiv

variable {m n w : ℕ}

private def spot (h : w*n ≤ m) (a : Fin w) (j : Fin n) : Fin m :=
  ⟨a.val + w*j.val, by
    have e := Nat.mul_le_mul_left w (Nat.succ_le_iff.mpr j.isLt)
    rw [Nat.mul_succ] at e; omega⟩

private def twice (h : w*n ≤ m) (a b : Fin w) : (Bool × Fin n) → Fin m :=
  fun z => spot h (if z.1 then b else a) z.2

private theorem inj (h : w*n ≤ m) {a b : Fin w} (d : a ≠ b) :
    Function.Injective (twice h a b) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ p
  let u := if x then b else a
  let v := if y then b else a
  have e : u.val+w*i.val = v.val+w*j.val := congrArg Fin.val p
  have g : u = v := Fin.ext (by
    simpa [Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] using
      congrArg (· % w) e)
  rw [g] at e
  refine Prod.ext ?_ (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel e)))
  cases x <;> cases y <;> simp_all [u,v]

variable {P C D : Type} [Finite C] [Nonempty C]

def onSlip (s : P × C → D) (i : ℕ) (x : P × (Fin m → C)) : D :=
  s (x.1, if h : i < m then x.2 ⟨i,h⟩ else Classical.choice inferInstance)

theorem align (h : w*n ≤ m) (w1 : 1 < w) {a b : ℕ} (ha : a < w) (hb : b < w) (e : a ≠ b)
    {s t : P × C → D} (z : ∀ x, law (fun u => s (x,u)) = law (fun u => t (x,u))) :
    ∃ p : Perm (P × (Fin m → C)), ∀ i < n, ∀ x,
      onSlip s (0+w*i) (p x) = onSlip s (a+w*i) x ∧
      onSlip s (1+w*i) (p x) = onSlip t (b+w*i) x := by
  obtain ⟨g,k⟩ := Perm.exists_extending_pair (twice h ⟨0,by omega⟩ ⟨1,w1⟩)
    (twice h ⟨a,ha⟩ ⟨b,hb⟩) (inj h (by simp)) (inj h (by simpa))
  choose f hf using fun x => perm_of_law (z x)
  let r x (i : Fin m) := if i.val % w = 1 then f x else Equiv.refl _
  let p : Perm (P × (Fin m → C)) :=
    { toFun := fun x => (x.1,fun i => r x.1 i (x.2 (g i)))
      invFun := fun x => (x.1,fun i => (r x.1 (g.symm i)).symm (x.2 (g.symm i)))
      left_inv := by intro; simp
      right_inv := by intro; simp }
  refine ⟨p,fun i hi x => ?_⟩

  have l j (hj : j < w) : j+w*i < m := (spot h ⟨j,hj⟩ ⟨i,hi⟩).isLt
  have o : 0 < w := by omega
  have g₀ : g ⟨_,l _ o⟩ = ⟨_,l _ ha⟩ := k (false,⟨i,hi⟩)
  have g₁ : g ⟨_,l _ w1⟩ = ⟨_,l _ hb⟩ := k (true,⟨i,hi⟩)
  simp only [onSlip,p,dite_eq_left (l _ o),dite_eq_left (l _ w1),dite_eq_left (l _ ha),dite_eq_left (l _ hb),
    Equiv.coe_fn_mk,g₀,g₁,r]
  simp [Nat.mod_eq_of_lt w1,hf]

end Carousel

variable {E : EC.Env} {B : Obj.{0}} {s t : Draw E B} {k a b : ℕˢ}

theorem hAlign (hk : k ≤ spool) (k1 : (1:ℕˢ) < 2^k) (ha : a < 2^k) (hb : b < 2^k) (ne : a ≠ b)
    (z : Twin s t) (x : WideArrow s) (y : WideArrow t) :
    ∃ p : HPerm (Feed E), Broad p ∧ ∀ i < 2^(spool-k), ∀ r,
      coupons s (0+2^k*i) (p r) = coupons s (a+2^k*i) r ∧
      coupons s (1+2^k*i) (p r) = coupons t (b+2^k*i) r := by
  have e : ∃ p : HPerm (Feed E), ∀ i < 2^(spool-k), ∀ r,
      coupons s (0+2^k*i) (p r) = coupons s (a+2^k*i) r ∧
      coupons s (1+2^k*i) (p r) = coupons t (b+2^k*i) r := by
    have m := spool_count
    standardize with hk k1 ha hb ne z m
    exact Carousel.align (by rw [← pow_add,show k+(_-k)=_ from Nat.add_sub_of_le hk]; exact m.ge)
      k1 ha hb ne z
  have u := hk.trans spool_full
  have ta := leaf_terse u ha; have tb := leaf_terse u hb; have tk := level_terse u
  exact ⟨★(Classical.choose e),by brief,★(Classical.choose_spec e)⟩
