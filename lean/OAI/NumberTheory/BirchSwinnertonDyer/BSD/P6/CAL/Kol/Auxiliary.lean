module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Axes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Differential

/-!
# Axes on the auxiliary curve

Two smooth models. At admissible primes keep the equation over ℚ.
For the inertia test (which includes the prime 7) use a change of scale
by a fourth root of `-7`. Only its square needs to be Galois-invariant
(on the positive-sign subgroup).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common Cubic _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open scoped LocalNorm
variable {r ℓ p : Nat.Primes}

lemma int_unit (n : ℕ) (h : ¬ r.val ∣ n) : IsUnit (n : O r) := by
  rw [← isUnit_map_iff (IsLocalRing.residue (O r)), map_natCast]
  exact isUnit_iff_ne_zero.mpr (Integral.cast_nonzero h)

lemma unit_two (h : r.val ≠ 2) : IsUnit (2 : O r) := by
  simpa using int_unit 2 (not_dvd (ℓ := r) (p := ⟨2, Nat.prime_two⟩)
    (fun e ↦ h (congrArg _ e)))

lemma unit_seven (h : r.val ≠ 7) : IsUnit (7 : O r) := by
  have hd : ¬ r.val ∣ seven.val := not_dvd (fun e ↦ h (congrArg _ e))
  simpa using int_unit 7 hd

def auxiliary (h : Admissible p ℓ) : Plain (auxCurve ℚ) ℓ where
  I := {
    W := auxCurve (O ℓ)
    ell := by
      constructor
      rw [aux_discr]
      exact (((unit_two h.ne_two).pow _).mul ((unit_seven h.ne_seven).pow _)).neg }
  eqn := by
    generalize algebraMap (O ℓ) (closureOf ℓ) = i
    ext <;> simp [auxCurve, map_ofNat]

private def scaled (d : O r) : WeierstrassCurve (O r) := ⟨0,-3*d,0,-1,3*d⟩

open WeierstrassCurve in
private lemma smooth (hr : r.val ≠ 2) (d : O r) (hd : d^2 = -7) :
    (scaled d).IsElliptic := by
  have e : (scaled d).Δ = 2^18 := by
    calc
      _ = 2^6 * (1 - 9*d^2)^2 := by
        unfold Δ b₂ b₄ b₆ b₈ scaled
        ring
      _ = _ := by rw [hd]; ring
  exact ⟨e.symm ▸ (unit_two hr).pow 18⟩

open WeierstrassCurve in
private lemma change_curve (d : O r) (z : closureOf r) (hd : algebraMap _ _ d = z)
    (hz : z^2 = -7) (w : (closureOf r)ˣ) (hw : w.val^2 = z) :
    scale w⁻¹ • (scaled d).map (algebraMap _ (closureOf r)) =
      (auxCurve ℚ).map (algebraMap _ (closureOf r)) := by
  generalize algebraMap (O r) (closureOf r) = i at hd ⊢
  ext <;> simp [scale,scaled,auxCurve,variableChange_a₁,variableChange_a₂,variableChange_a₃,
    variableChange_a₄,variableChange_a₆, hd, hw, map_ofNat]
  · linear_combination -3 * hz
  · rw [show 4 = 2*2 from rfl, pow_mul, hw, hz, neg_neg]
  · rw [show 6 = 2*3 from rfl, pow_mul, hw]
    linear_combination 3 * (z^2 - 7) * hz

private lemma scaled_model (hr : r.val ≠ 2) (δ : Ω) (hδ : δ^2 = -7) :
    ∃ (I : Integral r) (j : C.pts Ω →+ I.fiber), Function.Injective j ∧
      ∀ p, x (j p) = inc r (δ⁻¹ * x p) := by
  let z := inc r δ
  have hz : z^2 = -7 := by unfold z; rw [← map_pow, hδ, map_neg, map_ofNat]
  have hn : ‖z‖ ≤ 1 := by
    apply le_of_not_gt
    intro h
    have he : 1 < ‖z^2‖ := by rw [norm_pow]; exact one_lt_pow₀ h (by decide)
    rw [hz,norm_neg] at he
    refine not_lt_of_ge ?_ he
    rw [← map_ofNat (algebraMap (O r) (closureOf r)) 7]
    exact (7 : O r).property
  let d : O r := ⟨z,hn⟩
  have hd : d^2 = -7 := by
    apply (show Function.Injective (algebraMap (O r) (closureOf r)) from Subtype.val_injective)
    rw [map_pow,map_neg,map_ofNat]
    exact hz
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  have ne : w ≠ 0 := by
    intro he
    rw [← hw, he] at hz
    norm_num at hz
  have := smooth hr d hd
  let I : Integral r := ⟨scaled d⟩
  have e := change_curve d z rfl hz (Units.mk0 w ne) hw
  let f : C.pts (closureOf r) ≃+ I.fiber :=
    GS.isoPt (Change.iso _ e) (.id _)
  refine ⟨I, f.toAddMonoidHom.comp (C.mapPts (inc r)),
    f.injective.comp (C.mapPts_injective _), fun p ↦ ?_⟩
  refine (xy_scale _ e (.id _) (C.mapPts (inc r) p)).1.trans ?_
  change (w⁻¹)^2 * x (C.mapPts (inc r) p) = _
  rw [inv_pow, hw, x_mapPts, map_mul, map_inv₀]

private lemma inertia_pm (hr : r.val ≠ 2) (hne : r ≠ ℓ)
    (δ : Ω) (hδ : δ^2 = -7) (g : Γ) (hg : g ∈ (ratPlace r).inertia) (fix : g δ = δ)
    (P : C.pts Ω) (ht : ℓ.val • P = 0) :
    g • P = P ∨ g • P = -P := by
  obtain ⟨I,j,inj,scale⟩ := scaled_model hr δ hδ
  let red := I.reduce.comp j
  have zero (Q) (hQ : ℓ.val • Q = 0) (he : red Q = 0) : Q = 0 :=
    inj ((I.inject (not_dvd hne) (by rw [← map_nsmul, hQ, map_zero]) he).trans (map_zero _).symm)
  have read (Q) (hQ : red Q ≠ 0) : Down (δ⁻¹ * x Q) (x (red Q)) := by
    unfold Down
    rw [← scale]
    exact (I.coords hQ).1
  rcases eq_or_ne P 0 with rfl|hp
  · exact .inl (smul_zero _)
  have ht' : ℓ.val • g • P = 0 := by rw [smul_comm, ht, smul_zero]
  have h : red P ≠ 0 := fun e ↦ hp (zero P ht e)
  have h' : red (g • P) ≠ 0 := fun e ↦ hp (by
    simpa only [smul_eq_zero_iff_eq] using zero _ ht' e)
  have ex := (read _ h).inertia hg
  rw [map_mul, map_inv₀, fix, ← x_smul] at ex
  rcases (x_eq_iff h' h).mp ((read _ h').unique ex) with he|he
  · exact .inl (sub_eq_zero.mp (zero _ (by rw [smul_sub, ht', ht, sub_self])
      (by rw [map_sub, he, sub_self])))
  · exact .inr (eq_neg_of_add_eq_zero_left (zero _ (by rw [smul_add, ht', ht, add_zero])
      (by rw [map_add, he, neg_add_cancel])))

structure MinusSeven (S : Scenario) where
  δ : Ω
  sq : δ^2 = -7
  fixed (g : Γ) (hg : S.χ g = 1) : g δ = δ
  cm : CM C S.χ (-7)

lemma MinusSeven.frame {S : Scenario} (D : MinusSeven S) (hp : 2 < p.val) (h : Admissible p ℓ) :
    Nonempty (Frame C S p ℓ) :=
  Frame.exists_frame D.cm hp h ((auxiliary h).transit D.cm h)
    fun _ hr hne g hg plus ↦ inertia_pm hr hne D.δ D.sq g hg (D.fixed g plus)

lemma MinusSeven.singular {S : Scenario} (D : MinusSeven S) (h : Admissible p ℓ)
    {P : C.pts Ω} (ht : ℓ.val • P = 0) :
    (auxiliary h).red P = 0 :=
  (auxiliary h).reduction.singular D.cm h ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
