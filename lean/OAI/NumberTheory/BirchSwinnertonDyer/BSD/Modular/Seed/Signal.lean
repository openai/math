module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Coset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex

/-!
Between seed construction and symbol extraction:
a weight-two congruence at Γ₀ level, with Hecke eigenvalues modulo p^n.
No integral extension, saturation or lifting is required.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Seed

open Common UpperHalfPlane Filter CongruenceSubgroup
open Auto (PMod)

variable (p : Nat.Primes) (n : ℕ)

/-- Fixed choice of embedding. -/
def archQ : ℚ_[p] →+* ℂ := @algebraMap _ _ _ _ (padicComplex p)
def arch : ℤ_[p] →+* ℂ := (archQ p).comp (algebraMap _ _)

abbrev Coeff := ZMod (p.val ^ n)
abbrev red : ℤ_[p] →+* Coeff p n := PadicInt.toZModPow n

def Res (f : ℍ → ℂ) (a : ℕ → Coeff p n) : Prop :=
  ∃ b : ℕ → ℤ_[p], QSeries 1 f (arch p ∘ b) ∧ ∀ m, red p n (b m) = a m


def T (q : Nat.Primes) : (ℕ → Coeff p n) →ₗ[Coeff p n] (ℕ → Coeff p n) where
  toFun a m := a (q*m) + (q.val : Coeff p n) * (if q.val ∣ m then a (m/q) else 0)
  map_add' a b := by
    funext m
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' r a := by
    funext m
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> ring

def Eigen (ρ : GRep Gℚ ℤ_[p]) (a : ℕ → Coeff p n) : Prop :=
  ∀ᶠ q in cofinite, T p n q a = red p n (ρ.tr (Frob q)) • a

def Signal (N : ℕ) (ρ : GRep Gℚ ℤ_[p]) : Prop :=
  ∃ f a, IsCuspForm (Gamma0 N) 2 f ∧ Res p n f a ∧ a 1 = 1 ∧ Eigen p n ρ a

variable {p n}

namespace Res

variable {f g : ℍ → ℂ} {a b : ℕ → Coeff p n}


theorem of_int {a : ℕ → ℤ} (h : QSeries 1 f (fun m => (a m : ℂ))) :
    Res p n f (fun m => (a m : Coeff p n)) := by
  exact ⟨fun m => a m, by simpa [Function.comp_def], fun m => map_intCast ..⟩

theorem zero : Res p n 0 0 :=
  ⟨0, by simpa [Function.comp_def] using! (QSeries.zero (w:=1)),
    fun _ => map_zero _⟩

theorem add (h : Res p n f a) (h' : Res p n g b) :
    Res p n (f+g) (a+b) := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := h'
  exact ⟨x+y, by simpa [Function.comp_def] using! hx.add hy,
    fun m => by simp [ex,ey]⟩

theorem smul (h : Res p n f a) (c : ℤ_[p]) :
    Res p n (arch p c • f) (red p n c • a) := by
  obtain ⟨x,hx,ex⟩ := h
  exact ⟨c • x, by simpa [Function.comp_def] using! hx.smul (arch p c),
    fun m => by simp [ex]⟩

theorem neg (h : Res p n f a) : Res p n (-f) (-a) := by simpa using h.smul (-1)

theorem sub (h : Res p n f a) (h' : Res p n g b) : Res p n (f-g) (a-b) :=
  sub_eq_add_neg f g ▸ sub_eq_add_neg a b ▸ h.add h'.neg

theorem sum {ι : Type*} {s : Finset ι} {F : ι → ℍ → ℂ} {A : ι → ℕ → Coeff p n}
    (h : ∀ i ∈ s, Res p n (F i) (A i)) :
    Res p n (∑ i ∈ s, F i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

theorem hecke (h : Res p n f a) (q : Nat.Primes) :
    Res p n (Hecke.T q f) (T p n q a) := by
  obtain ⟨x,hx,ex⟩ := h
  refine ⟨fun m => x (q*m) + (q.val : ℤ_[p]) * (if q.val ∣ m then x (m/q) else 0), ?_,?_⟩
  · simpa [Function.comp_def,apply_ite] using hx.heckeT q
  · intro m
    by_cases e : q.val ∣ m <;> simp [T,e,ex]

theorem mul (h : Res p n f a) (h' : Res p n g b) :
    Res p n (f*g) (fun m => ∑ i ∈ Finset.antidiagonal m, a i.1 * b i.2) := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := h'
  exact ⟨fun m => ∑ i ∈ Finset.antidiagonal m, x i.1 * y i.2,
    by simpa [Function.comp_def] using hx.mul hy,
    fun m => by simp [ex,ey]⟩

theorem slice (h : Res p n f a) (r : Coeff p n) :
    Res p n (slice 1 r f) (fun m => if (m : Coeff p n) = r then a m else 0) := by
  obtain ⟨x,hx,ex⟩ := h
  exact ⟨fun m => if (m : Coeff p n) = r then x m else 0,
    by simpa [Function.comp_def,apply_ite] using hx.slice one_ne_zero r,
    fun m => by by_cases e : (m : Coeff p n) = r <;> simp [e,ex]⟩

end Res


theorem signal {X : Start p} {ρ : GRep Gℚ ℤ_[p]} {N : ℕ} [NeZero N]
    {f : ℍ → ℂ} {a : ℕ → Coeff p n}
    (hρ : X.Restore ρ) (hf : IsForm (Gamma0 N) 2 f) (hr : Res p n f a)
    (ha : a 1 = 1) (he : Eigen p n ρ a) : Signal p n N ρ := by
  obtain ⟨q,⟨hq,hq',hne⟩,h⟩ := ((X.nonEis (NeZero.pos N)).and_eventually he).exists
  have hc : (q.val : ZMod N) = 1 := by
    rw [← Nat.cast_one,ZMod.natCast_eq_natCast_iff]; exact hq
  let c : ℤ_[p] := q.val + 1
  have hu : IsUnit (ρ.tr (Frob q) - c) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    rw [← red_eq_zero,map_sub, sub_eq_zero,← ρ.extend_tr (ZMod p),hρ.red]
    simpa [c,hq',← one_add_one_eq_two] using hne

  obtain ⟨d, hd⟩ : ∃ d, d * (ρ.tr (Frob q) - c) = 1 := by
    exact ⟨↑hu.unit⁻¹, hu.unit.inv_mul⟩
  have hh := ((hr.hecke q).sub (hr.smul c)).smul d
  rw [h, ← sub_smul, smul_smul, ← map_sub, ← map_mul, hd,map_one,one_smul] at hh
  refine ⟨_,a,?_,hh,ha,he⟩
  apply IsCuspForm.smul
  simpa [c] using Hecke.split_cusp hf hc

/-- Extend reduction modulo `p^n` to a torsion-valued functional on ℂ. -/
theorem exists_test (p : Nat.Primes) (n : ℕ) :
    ∃ φ : ℂ →+ PMod p, (∀ c, φ (arch p c) = PMod.ι p n (red p n c)) ∧
      ∀ c z, φ (arch p c * z) = c • φ z := by
  let := padicComplex p
  let a := Algebra.linearMap ℚ_[p] ℂ
  obtain ⟨s,hs⟩ := a.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (archQ p).injective)
  let φ : ℂ →+ PMod p :=
    AddMonoidHom.mk' (fun z => PMod.proj p (s z / p.val^n)) (by
      intro _ _; simp [add_div])

  refine ⟨φ, fun c => ?_, fun c z => ?_⟩
  · have e : s (arch p c) = (c : ℚ_[p]) := LinearMap.congr_fun hs c
    change PMod.proj p (_ / _) = _
    rw [red, PMod.ι_apply,PMod.smul_gen,e]
  · change PMod.proj p (s (algebraMap ℚ_[p] ℂ (c:ℚ_[p]) * z) / _) =
      c • PMod.proj p (_ / _)
    rw [← Algebra.smul_def, map_smul, smul_eq_mul,← map_smul, mul_div_assoc]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Seed
