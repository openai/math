module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Expand
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Detecting finite level trace identities

Suppose we must prove a virtual trace identity for exact additive functors of
finite representations of a finite group. It suffices to verify it on the regular
representation with right translations, allowing extra precision to absorb the
order of the group.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open FRep

abbrev Tests (ℓ : ℕ) (G : Type) [Group G] :=
  (k : ℕ) → (M : FRep G) → M.Hom M → ZMod (ℓ^k)

variable {ℓ : ℕ} {G : Type} [Group G] [Fintype G]

def Probe.tests (D : Probe G) (ℓ : ℕ) : Tests ℓ G :=
  fun k A f => ztr (ℓ^k) ((D.map f).comp (D.phi A))

/-- Trace expansion to arbitrarily high level. -/
def Expandable (t : Tests ℓ G) :=
  ∀ (N : ℕ), 0 < N → ∃ c : G → ℤ, ∀ {k : ℕ}, 0 < k → k ≤ N →
    ∀ {M : FRep G}, ZFree (ℓ^k) M → ∀ f : M.Hom M,
    t k M f = ∑ g, (c g : ZMod (ℓ^k)) * ztr (ℓ^k) (f.hom.comp (M.act g))

lemma Probe.expandable (D : Probe G) [Fact ℓ.Prime]
    (h : ∀ k : ℕ, 0 < k → D.Good (ℓ^k)) :
    Expandable (D.tests ℓ) := by
  intro N hN
  obtain ⟨c, hc⟩ := D.expansion (h _ hN) ℓ
  exact ⟨c, fun hk hk' _ => hc hk (pow_dvd_pow _ hk') _⟩


namespace Expandable

variable {t u : Tests ℓ G}

lemma zero : Expandable (0 : Tests ℓ G) := fun _ _ => ⟨0, fun _ _ _ _ => by simp⟩

lemma add (ht : Expandable t) (hu : Expandable u) : Expandable (t + u) := by
  intro N hN
  obtain ⟨c,hc⟩ := ht N hN
  obtain ⟨d,hd⟩ := hu N hN
  exact ⟨c+d, fun hk hk' _ hM _ => by
    simp [hc hk hk' hM, hd hk hk' hM, add_mul, Finset.sum_add_distrib]⟩

lemma neg (ht : Expandable t) : Expandable (-t) := by
  intro N hN
  obtain ⟨c,hc⟩ := ht N hN
  exact ⟨-c, fun hk hk' _ hM _ => by simp [hc hk hk' hM]⟩

lemma sub (ht : Expandable t) (hu : Expandable u) : Expandable (t - u) :=
  sub_eq_add_neg t u ▸ ht.add hu.neg

lemma sum {I : Type*} (s : Finset I) {t : I → Tests ℓ G} (h : ∀ i, Expandable (t i)) :
    Expandable (∑ i ∈ s, t i) :=
  Finset.sum_induction t Expandable (fun _ _ => add) zero (fun i _ => h i)

omit [Fintype G] in
/-- Twisted character is a class function. -/
private lemma char_conj {n : ℕ} {M : FRep G} (hM : ZFree n M) (f : M.Hom M)
    (x h : G) :
    ztr n (f.hom.comp (M.act (x*h*x⁻¹))) = ztr n (f.hom.comp (M.act h)) := by

  have e : f.hom.comp (M.act (x*h*x⁻¹)) = (M.act x).comp (f.hom.comp (M.act (h*x⁻¹))) := by
    ext y
    rw [mul_assoc, AddMonoidHom.comp_apply, M.mul, f.comm]; rfl
  rw [e, ztr_comp_comm hM hM]
  congr 1
  ext y
  simp [← M.mul]


/-- Schur orthogonality calculation in a form avoiding division. -/
private lemma trace_reg (n : ℕ) [NeZero n] (w : G → ZMod n)
    (hw : ∀ x h, w (x*h*x⁻¹) = w h) (g : G) :
    ∑ h, ztr n ((right h).hom.comp ((reg G n).act g)) * w h =
    (Fintype.card G : ZMod n) * w g := by
  classical
  have e (h : G) : ztr n ((right h).hom.comp ((reg G n).act g)) =
      ∑ x, if h = x⁻¹ * g * x then (1 : ZMod n) else 0 := by
    apply (ztr_pi n ((right h).hom.comp ((reg G n).act g))).trans
    refine Finset.sum_congr rfl fun x _ => ?_
    change (Pi.single x 1 : G → ZMod n) (g⁻¹ * (x*h)) = _
    simp only [Pi.single_apply, mul_assoc, inv_mul_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  simp_rw [e, Finset.sum_mul]
  rw [Finset.sum_comm]
  have w' (x : G) : w (x⁻¹ * g * x) = w g := by simpa using hw x⁻¹ g
  simp [ite_mul, w']


variable [Fact ℓ.Prime]

private lemma cancel {k : ℕ} {a b : ℤ} (ha : a ≠ 0)
    (h : ((a*b : ℤ) : ZMod (ℓ^(padicValInt ℓ a+k))) = 0) :
    (b : ZMod (ℓ^k)) = 0 := by
  by_cases hb : b = 0
  · simp [hb]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, padicValInt_dvd_iff] at h ⊢
  exact Or.inr (by
    have h := h.resolve_left (mul_ne_zero ha hb)
    rwa [padicValInt.mul ha hb, add_le_add_iff_left] at h)

/-- Detection theorem. -/
theorem detect (ht : Expandable t)
    (test : ∀ j : ℕ, 0 < j → ∀ h : G, t j (reg G (ℓ^j)) (right h) = 0)
    {k : ℕ} (hk : 0 < k) {M : FRep G} (hm : ZFree (ℓ^k) M) (f : M.Hom M) :
    t k M f = 0 := by
  let a : ℤ := Fintype.card G
  let N := padicValInt ℓ a + k
  have hN : 0 < N := hk.trans_le (Nat.le_add_left _ _)
  obtain ⟨c,hc⟩ := ht N hN
  let w (g) : ℤ := (ztr (ℓ^k) (f.hom.comp (M.act g))).val
  let b : ℤ := ∑ g, c g * w g
  have e : t k M f = (b : ZMod (ℓ^k)) := by
    rw [hc hk (Nat.le_add_left _ _) hm]
    simp [b,w]
  rw [e]
  apply cancel (a := a) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

  let W (g) : ZMod (ℓ^N) := w g
  have hw (x g) : W (x*g*x⁻¹) = W g := by
    unfold W w
    rw [char_conj hm]
  have H : ∑ h : G, t N (reg G (ℓ^N)) (right h) * W h = 0 := by simp [test N hN]
  simp_rw [hc hN le_rfl reg_zfree, Finset.sum_mul] at H
  rw [Finset.sum_comm] at H
  apply Eq.trans _ H
  change ((a*b : ℤ) : ZMod (ℓ^N)) = _
  rw [Int.cast_mul, show (b : ZMod (ℓ^N)) = ∑ g, c g * W g from by simp [b,W], Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, trace_reg _ _ hw, mul_left_comm]
  simp [a]

theorem agree (ht : Expandable t) (hu : Expandable u)
    (test : ∀ j : ℕ, 0 < j → ∀ h : G,
      t j (reg G (ℓ^j)) (right h) = u j (reg G (ℓ^j)) (right h))
    {k : ℕ} (hk : 0 < k) {M : FRep G} (hm : ZFree (ℓ^k) M) (f : M.Hom M) :
    t k M f = u k M f :=
  sub_eq_zero.mp ((ht.sub hu).detect (fun j hj h => sub_eq_zero.mpr (test j hj h)) hk hm f)

end Expandable
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
