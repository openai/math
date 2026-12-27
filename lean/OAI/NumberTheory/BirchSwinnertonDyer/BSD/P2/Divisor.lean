module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeometryPoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Unary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Jet

/-!
# Univariate divisors and affine fibers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
variable {P : Pencil}

namespace Sec

/-- Divisor of zeros of a nonzero pure section. -/
def zeros (s : P.USec) : P.Point →₀ ℕ :=
  Classical.epsilon fun D => ∀ x, ↑(D x) = s.order () x

namespace Pure

variable {s : P.USec} {n : ℕ}

private lemma zeros_spec (hs : s.Pure (fun _ => n)) (hne : s ≠ 0) :
    (∀ x, ↑(s.zeros x) = s.order () x) ∧
    s.zeros.sum (fun _ k => k) = n * P.deg := by
  obtain ⟨D,hD,hsum⟩ := P.good.divisor s.uni n ((s.pure_uni_iff n).mpr hs)
    (mt (uni_eq_zero s).mp hne)
  have h (x) : ↑(D x) = s.order () x := by
    rw [P.order_unit, P.uExpansion_apply, hD]
  have h' : ∀ x, ↑(s.zeros x) = s.order () x :=
    Classical.epsilon_spec (show ∃ D : P.Point →₀ ℕ, ∀ x, ↑(D x) = s.order () x from ⟨D,h⟩)
  refine ⟨h',?_⟩
  have : s.zeros = D := Finsupp.ext fun x => by exact_mod_cast (h' x).trans (h x).symm
  rw [this, hsum]

lemma zeros_eq (hs : s.Pure (fun _ => n)) (hne : s ≠ 0) (x : P.Point) :
    ↑(s.zeros x) = s.order () x :=
  (hs.zeros_spec hne).1 x

lemma zeros_sum (hs : s.Pure (fun _ => n)) (hne : s ≠ 0) :
    s.zeros.sum (fun _ k => k) = n * P.deg :=
  (hs.zeros_spec hne).2

lemma zeros_card_le (hs : s.Pure (fun _ => n)) (hne : s ≠ 0) :
    s.zeros.support.card ≤ n * P.deg := by
  rw [← hs.zeros_sum hne]
  rw [show s.zeros.support.card = ∑ _x ∈ s.zeros.support, 1 by simp]
  apply Finset.sum_le_sum
  intro x hx
  exact Nat.one_le_iff_ne_zero.mpr <| Finsupp.mem_support_iff.mp hx

lemma zeros_support_nonempty (hs : s.Pure (fun _ => n)) (hne : s ≠ 0) (hn : 0 < n) :
    s.zeros.support.Nonempty := by
  by_contra! h
  have : 0 < s.zeros.sum (fun _ k => k) := by
    rw [hs.zeros_sum hne]; exact mul_pos hn P.deg_pos
  simp [Finsupp.sum, h] at this

lemma zeros_simple (hs : s.Pure (fun _ => n)) (hne : s ≠ 0)
    (h : s.zeros.support.card = n * P.deg) :
    ∀ x ∈ s.zeros.support, s.zeros x = 1 := by
  have hle : ∀ x ∈ s.zeros.support, 1 ≤ s.zeros x :=
    fun _ hx => Nat.one_le_iff_ne_zero.mpr <| Finsupp.mem_support_iff.mp hx
  have heq : ∑ _x ∈ s.zeros.support, 1 = ∑ x ∈ s.zeros.support, s.zeros x := by
    simpa [Finsupp.sum,h] using (hs.zeros_sum hne).symm
  exact fun x hx => ((Finset.sum_eq_sum_iff_of_le hle).mp heq x hx).symm

lemma zeros_smul (hs : s.Pure (fun _ => n)) (hne : s ≠ 0) {a : Qbar} (ha : a ≠ 0) :
    (a • s).zeros = s.zeros := by
  ext x
  suffices ↑((a • s).zeros x) = (s.zeros x : ℕ∞) by exact_mod_cast this
  rw [hs.zeros_eq hne, (hs.smul a).zeros_eq (smul_ne_zero ha hne), s.order_smul ha]

lemma zeros_mul (hs : s.Pure (fun _ => n)) (hne : s ≠ 0)
    {t : P.USec} {m : ℕ} (ht : t.Pure (fun _ => m)) (htne : t ≠ 0) :
    (s * t).zeros = s.zeros + t.zeros := by
  ext x
  have hp : (s * t).Pure (fun _ => n + m) := hs.mul ht
  suffices ↑((s * t).zeros x) = (s.zeros x : ℕ∞) + ↑(t.zeros x) by
    rw [Finsupp.add_apply]
    exact_mod_cast this
  rw [hp.zeros_eq (mul_ne_zero hne htne), s.order_mul, hs.zeros_eq hne, ht.zeros_eq htne]

end Pure
end Sec

namespace Pencil

variable (P)

/-- Value in the chosen frame. -/
def uVal (x : P.Point) : P.USec →ₐ[Qbar] Qbar :=
  AlgHom.comp { PowerSeries.constantCoeff with commutes' := by simp } (P.uExpansion x)

lemma order_ne_zero_iff (x : P.Point) (s : P.USec) : s.order () x ≠ 0 ↔ P.uVal x s = 0 := by
  rw [P.order_unit, PowerSeries.order_ne_zero_iff_constCoeff_eq_zero]
  rfl

lemma uVal_eq (x : P.Point) (s : P.USec) :
    P.uVal x s = (P.uExpansion x s).constantCoeff := rfl

lemma uVal_uMon (x : P.Point) (m : P.Mon) :
    P.uVal x (P.uMon m) = P.g0 x m.gen * P.x0 x ^ m.x * P.y0 x ^ m.y := by
  simp [uVal_eq, PencilData.term, g0, x0, y0]

@[simp] lemma uVal_uX (x : P.Point) : P.uVal x P.uX = P.x0 x := by simp [uVal_eq, uX, x0]
@[simp] lemma uVal_uY (x : P.Point) : P.uVal x P.uY = P.y0 x := by simp [uVal_eq, uY, y0]
@[simp] lemma uVal_uGen (x : P.Point) (g : P.Gen) : P.uVal x (P.uGen g) = P.g0 x g := by
  simp [uVal_eq, uGen, g0]

lemma pure_uX : P.uX.Pure (fun _ => 1) := by simpa [uX] using P.pure_uMon P.mX
lemma pure_uY : P.uY.Pure (fun _ => 1) := by simpa [uY] using P.pure_uMon P.mY
lemma pure_uGen (g : P.Gen) : (P.uGen g).Pure (fun _ => P.start g) := P.pure_uMon (P.mGen g)

def linearForm (z : Qbar) : P.USec := P.uX - z • P.uY

lemma pure_linearForm (z : Qbar) : (P.linearForm z).Pure (fun _ => 1) :=
  P.pure_uX.sub (P.pure_uY.smul z)

@[simp] lemma linearForm_ne_zero (z : Qbar) : P.linearForm z ≠ 0 := by
  intro hz
  have h : P.mY ≠ P.mX := by simp [PencilData.mX,PencilData.mY]
  have h' := congrArg (fun s => s.uni P.mX) hz
  simp [linearForm, uX, uY, h] at h'

lemma order_linearForm_ne_zero (z : Qbar) (x : P.Point) :
    (P.linearForm z).order () x ≠ 0 ↔ x ∈ P.affineFiber z := by
  rw [P.order_ne_zero_iff, mem_affineFiber]
  rcases P.y0_cases x with h | ⟨h1,h2⟩
  · simp [linearForm,h,sub_eq_zero]
  · simp [linearForm,h1,h2]

end Pencil

lemma Sec.Pure.mem_zeros {s : P.USec} {n} (hs : s.Pure (fun _ => n)) (hne : s ≠ 0)
    (x : P.Point) :
    x ∈ s.zeros.support ↔ s.order () x ≠ 0 := by
  rw [Finsupp.mem_support_iff, ← hs.zeros_eq hne]
  simp

namespace Pencil

variable (P)

lemma zeros_linearForm_support (z : Qbar) :
    ↑(P.linearForm z).zeros.support = P.affineFiber z :=
  Set.ext fun x =>
    ((P.pure_linearForm z).mem_zeros (P.linearForm_ne_zero z) x).trans (P.order_linearForm_ne_zero z x)

lemma finite_affineFiber (z : Qbar) : (P.affineFiber z).Finite :=
  P.zeros_linearForm_support z ▸ Finset.finite_toSet _

lemma affineFiber_nonempty (z : Qbar) : (P.affineFiber z).Nonempty := by
  rw [← P.zeros_linearForm_support]
  exact Finset.coe_nonempty.mpr <|
    (P.pure_linearForm z).zeros_support_nonempty (P.linearForm_ne_zero z) Nat.one_pos

lemma ncard_affineFiber_le (z : Qbar) : (P.affineFiber z).ncard ≤ P.deg := by
  rw [← P.zeros_linearForm_support, Set.ncard_coe_finset]
  simpa using (P.pure_linearForm z).zeros_card_le (P.linearForm_ne_zero z)

lemma Clean.order_linearForm {P : Pencil} {z : Qbar} (h : P.Clean z) {x : P.Point}
    (hx : x ∈ P.affineFiber z) : (P.linearForm z).order () x = 1 := by
  rw [← P.zeros_linearForm_support] at hx
  rw [Clean, ← P.zeros_linearForm_support, Set.ncard_coe_finset] at h
  have hp := P.pure_linearForm z
  have hn := P.linearForm_ne_zero z
  rw [← hp.zeros_eq hn, hp.zeros_simple hn (by rw [h,one_mul]) x hx]
  simp

lemma y0_eq_one_iff (x : P.Point) : P.y0 x = 1 ↔ P.y0 x ≠ 0 := by
  rcases P.y0_cases x with h | ⟨_,h⟩ <;> simp [h]

lemma finite_y0_ne_one : Set.Finite {x | P.y0 x ≠ 1} := by
  refine P.uY.zeros.support.finite_toSet.subset ?_
  intro x hx
  rw [_root_.Set.mem_ofPred_eq, Ne, y0_eq_one_iff, not_not] at hx
  simpa [P.pure_uY.mem_zeros P.uY_ne_zero, P.order_ne_zero_iff]

end Pencil
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
