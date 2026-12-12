module

public import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.WeightCost
public import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.Support

/-!
# Minimizing instability, unique filtration
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.U

open Matrix
open OAI.NumberTheory.Transcendence Groups
open ClassNumber

variable {n : Type} [DecidableEq n] [Fintype n]
variable {d c : n → ℤ} {q r : GL n ℂ}
variable {G : Subgroup (GL n ℂ)} (P : OrbitPresentation G) (v : n → ℂ) {k m : ℤ}

structure Good (m : ℤ) (d : n → ℤ) (q : GL n ℂ) : Prop where
  clean : Clean P d q
  high : v ∈ flag d q m

structure Best (m : ℤ) (d : n → ℤ) (q : GL n ℂ) : Prop where
  pos : 0 < m
  good : Good P v m d q
  least {k : ℤ} {c : n → ℤ} {r : GL n ℂ} : 0 < k → Good P v k c r → cost d * k ≤ cost c * m

private def debts (m : ℤ) (d : n → ℤ) :=
  (fun i => (weight P.e i d).toNat,
   fun i a b => (P.splittingWeight i a b d).toNat,
   fun i => (d i - m).toNat)

variable {P v}

lemma Good.congr (h : Good P v m d q) (hf : flag d q = flag c r) :
    Good P v m c r := ⟨h.clean.congr hf, hf ▸ h.high⟩

private lemma choose_neg {a b : ℤ} (s : b.toNat ≤ a.toNat)
    (n : a - b < 0) : a < 0 := by omega

private lemma Good.sub (h : Good P v m d q)
    (le : debts P k c ≤ debts P m d) :
    Good P v (m-k) (d-c) q := by
  unfold debts at le
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rw [map_sub] at hi
    exact h.clean.vec i (choose_neg (le.1 i) hi)
  · intro i a b hi
    rw [map_sub] at hi
    exact h.clean.mat i a b (choose_neg (le.2.1 i a b) hi)
  · refine inFlag.mpr (fun i hi => inFlag.mp h.high i ?_)
    rw [Pi.sub_apply] at hi
    apply sub_neg.mp
    exact choose_neg (le.2.2 i) (by omega)

theorem optimize (hm : 0 < m) (init : Good P v m d q) :
    ∃ k c r, Best P v k c r := by
  obtain ⟨k, c, pos, ⟨r, g⟩, least⟩ := attain (debts P)
    (fun m d => ∃ q, Good P v m d q)
    ⟨_, _, hm, _, init⟩ (by rintro _ _ _ _ le ⟨_, h⟩; exact ⟨_, h.sub le⟩)
  exact ⟨k, c, r, pos, g, fun h g => least _ _ h ⟨_, g⟩⟩

lemma Best.congr (h : Best P v m d q) (hf : flag d q = flag c r) :
    Best P v m c r := by
  refine ⟨h.pos, h.good.congr hf, fun hk g => ?_⟩
  obtain ⟨e, he⟩ := flag_perm hf.symm
  rw [← he, cost_perm]
  exact h.least hk g

lemma Good.add (h : Good P v m d q) (g : Good P v k c q) :
    Good P v (m+k) (d+c) q := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rw [map_add] at hi
    by_cases hx : weight P.e i d < 0
    · exact h.clean.vec i hx
    exact g.clean.vec i (by omega)
  · intro i a b hi
    rw [map_add] at hi
    by_cases hx : P.splittingWeight i a b d < 0
    · exact h.clean.mat i a b hx
    exact g.clean.mat i a b (by omega)
  · refine inFlag.mpr (fun i hi => ?_)
    rw [Pi.add_apply] at hi
    by_cases hx : d i < m
    · exact inFlag.mp h.high i hx
    exact inFlag.mp g.high i (by omega)

private lemma same_basis (h : Best P v m d q) (g : Good P v m c q)
    (e : Equiv.Perm n) (he : d ∘ e = c) : d = c := by
  by_contra ne
  have le := h.least (add_pos h.pos h.pos) (h.good.add g)
  exact (cost_strict d c e he ne).not_ge (by
    apply le_of_mul_le_mul_right _ h.pos
    rwa [show cost c = cost d by rw [← he, cost_perm], add_mul, ← mul_add])

lemma Best.unique (h : Best P v m d q) (g : Good P v m d r) :
    flag d q = flag d r := by
  obtain ⟨x, y, s, hx, hy⟩ := flag_pair d q d r
  obtain ⟨e, he⟩ := flag_perm hx.symm
  obtain ⟨f, hf⟩ := flag_perm hy
  have comp : x ∘ (f.trans e) = y := by
    change (x ∘ e) ∘ f = _
    rw [he, hf]
  have xy := same_basis (h.congr hx.symm) (g.congr hy.symm) _ comp
  rw [← hx, ← hy, xy]

lemma Best.right (h : Best P v m d q) (g : G)
    (a : ℂ) (hg : g.val.val *ᵥ v = a • v) :
    flag d q = flag d (q * g.val) := by
  refine h.unique ⟨h.good.clean.right g, inFlag.mpr fun i hi => ?_⟩
  rw [Units.val_mul, ← mulVec_mulVec, hg, mulVec_smul, Pi.smul_apply,
    inFlag.mp h.good.high i hi, smul_zero]

lemma Best.correct (h : Best P v m d q) (hv : IsRationalPoint ℚ v) :
    ∃ c r, Best P v m c r ∧ TrueGrade G c r ∧ IsRationalPoint ℚ r := by
  have inv (σ : GalC) : flag d (twist σ q) = flag d q :=
    (h.unique ⟨h.good.clean.twisted σ,
      (hv σ (.rat _)) ▸ twist_inFlag h.good.high σ⟩).symm
  obtain ⟨c, r, f, rat⟩ := flag_rat inv
  have hr := h.congr f.symm
  exact ⟨c, P.correction c r * r, hr.congr (flag_corr ..).symm, hr.good.clean.grade,
    fun σ hσ => by rw [twist_mul, P.correction_twist, rat σ hσ]⟩

end OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.U
