module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Book
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Sprig
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Cost.MCost

/-!
# Thin planks in literal books
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial MPoly Filter

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField} {p q : Pin} {a : μ → ℝ}

def Ruler (r : ℝ) := ∃ q : ℚ, (q : ℝ) = r

def ticks (n : ℕ) (r : ℝ) : ℕ := ⌊n.factorial * r⌋₊

theorem ticks_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : ticks n r ≤ n.factorial * r :=
  Nat.floor_le (by positivity)

theorem Ruler.div_nat {r} (h : Ruler r) (n : ℕ) : Ruler (r/n) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨q/n, by simp⟩

theorem Ruler.ticks {r} (h : Ruler r) (hr : 0 ≤ r) :
    ∀ᶠ n in atTop, ticks n r = n.factorial * r := by
  obtain ⟨q,rfl⟩ := h
  filter_upwards [eventually_ge_atTop q.den] with n hn
  obtain ⟨k,hk⟩ := Nat.dvd_factorial q.den_pos hn
  have eq : (q.den : ℝ) * q = q.num := by exact_mod_cast Rat.den_mul_eq_num q
  obtain ⟨l,hl⟩ : ∃ l : ℕ, (q.num : ℝ) = l := by
    have h : 0 ≤ (q.num : ℝ) := eq ▸ by positivity
    exact ⟨_, by exact_mod_cast (Int.toNat_of_nonneg (a:=q.num) (by exact_mod_cast h)).symm⟩
  rw [Ramp.ticks, hk, mul_comm _ k, Nat.cast_mul, mul_assoc, eq, hl,
    ← Nat.cast_mul, Nat.floor_natCast]

structure Plank (a : μ → ℝ) where
  i : μ
  m : ℕ
  many : 0 < m
  pos (j : μ) : 0 < a j
  ruler : Ruler (a i)

namespace Plank

variable (P : Plank a)

def η : ℝ := a P.i / P.m

theorem thin : 0 < P.η := div_pos (P.pos _) (Nat.cast_pos.mpr P.many)

theorem thin_ruler : Ruler P.η := P.ruler.div_nat _

theorem thick : P.m * P.η = a P.i := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr P.many.ne')

def d (n : ℕ) := ticks n P.η

def Late (n : ℕ) : Prop := P.d n = n.factorial * P.η

theorem eventually_late : ∀ᶠ n in atTop, P.Late n := P.thin_ruler.ticks P.thin.le

def wood (u : Ultrafilter ℕ) (x : K) (s : ℝ) : Word μ u :=
  row u (fun n f => factor P.i P.m x (ticks n s) ∣ f)
    (fun _ => dvd_zero _) dvd_add (fun h => dvd_neg.mpr h)

variable {P} {n : ℕ} {f : Poly μ}

theorem mem_wood {f : ℕ → Poly μ} {x s} :
    (↑f : Raw μ u) ∈ P.wood u x s ↔
      ∀ᶠ n in u, factor P.i P.m x (ticks n s) ∣ f n := Iff.rfl

theorem Late.eq (h : P.Late n) : P.d n = n.factorial * P.η := h

theorem Late.thick (h : P.Late n) : (↑(P.m * P.d n) : ℝ) = n.factorial * a P.i := by
  rw [Nat.cast_mul,h.eq,mul_left_comm,P.thick]

theorem Late.pos (h : P.Late n) : 0 < P.d n := by
  have : 0 < (P.d n : ℝ) := h.eq ▸ mul_pos (fac_pos _) P.thin
  exact_mod_cast this

theorem degree_iff_rect (ha : ∀ j, 0 < a j) :
    (∀ j, (degreeOf j f : ℝ) < n.factorial * a j) ↔ rectAt n 0 a f := by
  constructor
  · exact fun h e he j => ⟨by simp, (Nat.cast_le.mpr (degreeOf_le_iff.mp le_rfl _ he)).trans_lt (h j)⟩
  · intro h j
    by_cases e : f = 0
    · simpa [e] using mul_pos (fac_pos n) (ha j)
    · exact h.degree e j

theorem Late.deg (h : P.Late n) (hf : rectAt n 0 a f) :
    degreeOf P.i f < P.m * P.d n :=
  Nat.cast_lt.mp (h.thick.symm ▸ (degree_iff_rect P.pos).mpr hf _)

end Plank

def desk (F : GField) : Cost K where
  w := 0
  w0 := le_rfl
  allows x _ := x ∈ F.subfield
  weaken h _ := h
  zero := F.subfield.zero_mem
  neg := F.subfield.neg_mem
  mul := F.subfield.mul_mem
  add := F.subfield.add_mem

def ink (v : PinPoint) : Cost K where
  w := Pin.H v
  w0 := Pin.H_nonneg v
  allows x c := v.abv x ≤ Real.exp c
  weaken h le := h.trans (Real.exp_le_exp.mpr le)
  zero := by rw [map_zero]; exact (Real.exp_pos _).le
  neg h := by rw [v.abv.map_neg]; exact h
  mul h k := by rw [map_mul,Real.exp_add]; exact mul_le_mul h k (v.abv.nonneg _) (Real.exp_pos _).le
  add {x y c} h k := by
    by_cases hv : v.rational = noon
    · have : Pin.H v = 1 := by simp [Pin.H,hv,noon]
      rw [this, Real.exp_add]
      refine (v.abv.add_le x y).trans ((add_le_add h k).trans ?_)
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    · exact (finite_nonarch hv _ _).trans ((max_le h k).trans
        (Real.exp_le_exp.mpr (le_add_of_nonneg_right (Pin.H_nonneg v))))

theorem ink_w (v : PinPoint) : (ink v).w = Pin.H v := rfl

theorem bound_iff {n ε} {f : Poly μ} :
    boundAt n p ε f ↔ ∀ v, (ink v).MBound f (n.factorial * (p v + ε * speck v)) := Iff.rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
