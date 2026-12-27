module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Bin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathBand.Voyage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Additive label shortening and patch-tag transfer

On abstract spines. The mask order here is A B C. In particular
A only uses eligible entries, but is equipped with contrasts
for the full table A.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie
open P4.Hol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Real Swatch

variable {p : Nat.Primes} {O : Ops p} {s : Log.Shape}
  {M : Type*} [Ring M] {S : Spine O M s}
  {I : Type} {σ : Bool}

namespace Spine

variable [O.Laws] [O.Complete] [S.Laws] {n : I → ℕ} {d : ℕ} {α : I → Type}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {b : ∀ i, Bin M (α i)}

lemma Cool.full_pace (h : S.Cool d (fun i => (b i).dye S)) (u : I → ℝ) :
    S.Pace u d (fun i => (b i).ink 1) :=
  h.pace (x := fun _ => 1) (w := fun _ => 0)
    (fun _ _ _ => by simp) (.const ..)

lemma Cool.cheap_hue (h : S.Cool d (fun i => (b i).dye S))
    {φ : ∀ i, Cards (α i) ℝ} (hφ : ∀ i j γ, |φ i j γ| ≤ 1) :
    O.Cheap n (fun i => (b i).hue S (φ i)) :=
  (h.hue_weight (x := φ) (w := fun _ => 0)
    (fun i j γ => (hφ i j γ).trans_eq exp_zero.symm) _).cheap n (.refl _)

lemma Chill.transfer {L : I → Bridge}
    {v : ∀ i, (L i).Cloud (n i) σ} {e : ∀ i, Dyad M (L i) σ}
    (h : S.Chill v e)
    (φ : ∀ i, Sec ((v i).tag → ℝ))
    (f : ∀ i, Cards ((L i).E σ) ℝ)
    (g : ∀ i, Cards (L i).J ℝ)
    (hp : ∀ i γ t, |φ i γ t| ≤ 1)
    (hf : ∀ i j γ, f i j γ = φ i γ ((v i).tagA j.val γ))
    (hg : ∀ i j γ, g i j γ = φ i γ ((v i).tagB j γ)) :
    O.Ultra n (fun i => (e i).eligible.hue S (f i) -
      (e i).eligible.hue S 1 * (e i).b.hue S (g i)) := by
  let x i : Cards (v i).tag ℝ := fun j => (φ i).map (fun c => c j)
  have h1 : O.Cheap n (fun i => (e i).eligible.hue S 1) :=
    h.eligible.cheap_hue (by simp)
  have h2 := h.bleak.hue_ultra (x := x) (w := 0)
    (fun i j γ => (hp i γ j).trans_eq exp_zero.symm) (.const ..)
  refine (h1.heavy.mul_ultra h2).eqn (fun i => ?_)
  change _ * ((e i).a.hue S (tag (v i).tagA (x i)) -
    (e i).b.hue S (tag (v i).tagB (x i))) = _
  have ge : g i = tag (v i).tagB (x i) := by ext j γ : 2; exact hg i j γ
  rw [mul_sub, Dyad.eligible,Bin.hue_restrict_mul,one_mul,ge]
  congr 2
  ext j γ : 2
  exact (hf i j γ).symm

end Spine

namespace PathBand.Voyage

variable {V : Shape} {rules : LabelRules V} {x : V → ℤ}
  {k : ℕ} {F : Finset (Place ℚ)}

section
variable {n : ℕ} (v : Voyage V n) (e : Dyad M v.B σ)

def term (i) (j) := e.eligible.at' i * e.b.at' j * e.c

/-- The long and short sector vectors on the two tables. -/
structure Colors (σ : Bool) where
  uA : v.B.E σ → Sect (V → ℤ)
  uB : v.B.J → Sect (V → ℤ)

variable {v} (w : v.Colors σ)

namespace Colors

def u (i : v.B.E σ) (j : v.B.J) := w.uB j - w.uA i

def label (i : v.B.E σ) (j : v.B.J) (l : V) : Sect ℤ :=
  (w.u i j).map (fun x => x l)

def A (l : V) : Cards (v.B.E σ) ℤ :=
  fun i => (w.uA i).map (fun x => x l)

def B' (l : V) : Cards v.B.J ℤ :=
  fun j => (w.uB j).map (fun x => x l)

def lot (l : V) : Sec M :=
  ∑ i, ∑ j, daub (w.label i j l) (v.term e i j)

lemma formula (l) : w.lot e l =
    (e.eligible.ink 1 * e.b.ink (w.B' l) -
      e.eligible.ink (w.A l)) * e.last := by
  have m : e.eligible.ink (w.A l) =
      e.eligible.ink (w.A l) * e.b.ink 1 := by rw [e.b.ink_one e.sum_b,mul_one]
  rw [m]
  ext γ
  simp only [lot,LC.sum_apply,daub_apply,LocallyConstant.mul_apply,LocallyConstant.sub_apply,
    Bin.ink_apply]
  simp_rw [Finset.sum_mul,Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show w.label i j l γ = w.B' l j γ - w.A l i γ from rfl,
    sub_smul]
  simp only [Pi.one_apply, LocallyConstant.one_apply, one_smul,sub_mul,mul_smul_comm,smul_mul_assoc]
  rfl

end Colors

def cargo (e : ∀ σ, Dyad M v.B σ) (w : ∀ σ, v.Colors σ) (l : V) : Sec M :=
  ∑ σ, (w σ).lot (e σ) l

variable (v)

def full (σ) : v.Colors σ := ⟨v.longA σ, v.longB σ⟩

def trim (σ) : v.Colors σ where
  uA i := v.longA σ i - ((v.c σ).tagA i.val).map (v.offset σ)
  uB j := v.longB σ j - ((v.c σ).tagB j).map (v.offset σ)

lemma trim_same (i j γ) (h : (v.c σ).tagA i.val γ = (v.c σ).tagB j γ) :
    (v.trim σ).u i j γ = v.longB σ j γ - v.longA σ i γ := by
  change (_ - v.offset σ ((v.c σ).tagB j γ)) - (_ - v.offset σ ((v.c σ).tagA i.val γ)) = _
  rw [h, sub_sub_sub_cancel_right]

def C (σ) (l : V) : Cards (v.c σ).tag ℤ :=
  fun t => .const _ (v.offset σ t l)

/-- Changing the labels: a common-tag contrast term. -/
lemma parcel (S : Spine O M s) [S.Laws] (l) :
    (v.trim σ).lot e l - (v.full σ).lot e l =
      e.eligible.ink 1 * (e.contrast S (v.c σ)).ink (v.C σ l) * e.last := by
  let a := tag (v.c σ).tagA (v.C σ l)
  let b := tag (v.c σ).tagB (v.C σ l)
  have ha : (v.trim σ).A l = (v.full σ).A l - a ∘ (fun i : v.B.E σ => i.val) := rfl
  have hb : (v.trim σ).B' l = (v.full σ).B' l - b := rfl
  change _ = e.eligible.ink 1 * (e.a.ink a - e.b.ink b) * _
  rw [Colors.formula, Colors.formula, ← sub_mul, ha, hb, map_sub, map_sub,
    mul_sub, mul_sub, Dyad.eligible, Bin.ink_restrict_mul, one_mul]
  congr 1
  abel

variable {v}

lemma Good.boundA (h : v.Good rules p x k F) (σ i γ l) :
    |((v.trim σ).uA i γ l : ℝ)| ≤ stencil n := by
  dsimp only [trim]
  rw [LocallyConstant.sub_apply, Pi.sub_apply, Int.cast_sub]; exact h.shortA σ i γ l

lemma Good.boundB (h : v.Good rules p x k F) (σ j γ l) :
    |((v.trim σ).uB j γ l : ℝ)| ≤ stencil n := by
  dsimp only [trim]
  rw [LocallyConstant.sub_apply, Pi.sub_apply, Int.cast_sub]; exact h.shortB σ j γ l

lemma grown (p : Nat.Primes) : ∀ᶠ n in atTop, Grown p n := by
  have hp : 0 < Real.log p.val := log_pos (by exact_mod_cast p.prop.one_lt)
  have h := Ops.event_polylog_add id 0 4
  have hh := Ops.event_polylog_sq id 5 (div_pos hp (by norm_num : (0:ℝ) < 4410))
  rw [comap_id] at h hh
  filter_upwards [h,hh] with n a b
  have s : 1 + Real.log n ^ 4 ≤ Real.log p.val / 4410 * (n : ℝ)^2 := by
    simpa [Ops.polylog] using a.trans b
  apply le_trans (b := (exp 1 * stencil n)^10)
  · have := stencil_ge n
    gcongr; linarith [Real.add_one_le_exp 1]
  rw [stencil, ← exp_nat_mul, ← exp_add, ← exp_nat_mul,
    mord, Nat.cast_pow, ← exp_log (show (0:ℝ) < p.val by exact_mod_cast p.prop.pos),
    ← exp_nat_mul, exp_le_exp]
  push_cast
  linarith

end

variable [O.Laws] [O.Complete] [S.Laws] {n : I → ℕ}
  {v : ∀ i, Voyage V (n i)}

private lemma stencil_poly (n : I → ℕ) :
    Poly (fun i => pc (n i)) (fun i => ↑(441:ℕ) * (Real.log (n i) ^ 4)) := by
  refine Poly.mul (.const ..) (Poly.pow ((Poly.refl _).of_le' fun i => ?_) _)
  rw [abs_of_nonneg (log_natCast_nonneg _)]
  unfold pc ell
  by_cases h : n i = 0
  · simp [h]
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h)
    (le_add_of_nonneg_left zero_le_one)

lemma lot_pace {e : ∀ i, Dyad M (v i).B σ}
    (h : S.Chill (fun i => (v i).c σ) e)
    (g : ∀ i, (v i).Good rules p x k F) (l) :
    S.Pace (fun i => pc (n i)) 3 (fun i => ((v i).trim σ).lot (e i) l) := by
  simp_rw [Colors.formula]
  have a := h.eligible.pace (x := fun i => ((v i).trim σ).A l)
    (fun i z γ => ((g i).boundA σ z γ l).trans_eq (exp_nat_mul _ _).symm) (stencil_poly n)
  have b := h.b.pace (x := fun i => ((v i).trim σ).B' l)
    (fun i z γ => ((g i).boundB σ z γ l).trans_eq (exp_nat_mul _ _).symm) (stencil_poly n)
  exact (((h.eligible.full_pace _).mul b).sub (a.up (by decide))).mul (h.c.mono (.const ..))

lemma trim_pace {e : ∀ i σ, Dyad M (v i).B σ}
    (h : ∀ σ, S.Chill (fun i => (v i).c σ) (fun i => e i σ))
    (g : ∀ i, (v i).Good rules p x k F) (l) :
    S.Pace (fun i => pc (n i)) 3 (fun i => cargo (e i) (v i).trim l) :=
  Spine.Pace.sum _ fun σ _ => lot_pace (h σ) g l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathBand.Voyage
