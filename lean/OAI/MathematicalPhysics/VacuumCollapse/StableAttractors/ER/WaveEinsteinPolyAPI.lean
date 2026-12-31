module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinNumerator
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Weight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice

-- internal

/-!
# Polynomial formulas and homogeneity

* Adjugate and denominator clearing. In particular `num_eq_F`
  (the numerator is F times the denominator) and `exists_of_den`
  (inverting this denominator suffices).
* Flat case by weight.
* Polynomial identity giving subprincipal symmetry for the densitized
  Einstein tensor; see First.TaylorSym for its interpretation/use.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open scoped Tensor Weight

variable {R : Type*} [CommRing R] [Algebra ℚ R]

open Raw

lemma Raw.unpack_adj (g : Ten R) (i j : Fin 4) :
    unpack (adj g) i j = (matrix g).adjugate i j := /-impl-/ by
  have h : (matrix g).IsSymm := by ext; apply unpack_swap
  rw [adj, unpack_pack_eq (fun k l => h.adjugate.apply l k)]

lemma Raw.mul_adj (g : Ten R) (i j : Fin 4) :
    ∑ k, unpack g i k * unpack (adj g) k j =
      det g * (if i = j then 1 else 0) := /-impl-/ by
  simp_rw [unpack_adj]
  have h := congrArg (fun A => A i j) (matrix g).mul_adjugate
  simpa [Matrix.mul_apply, Matrix.one_apply, matrix, det] using h

lemma Raw.adj_eq {g u : Ten R} (hu : IsInv g u) :
    adj g = det g • u := /-impl-/ by
  apply ext_ten
  intro i j
  calc
    _ = ∑ k, ∑ l, unpack u i k * unpack g k l * unpack (adj g) l j := by
      ein_tensor with [hu]
    _ = _ := by ein_tensor with [mul_adj g]

lemma Raw.isInv_of_det (g : Ten R) {s : R} (hs : det g * s = 1) :
    IsInv g (s • adj g) := /-impl-/ by
  ein_tensor with [mul_adj g, hs]

namespace Inp

lemma homogen_spec (j : Inp R) (u : Ten R) (d : R) :
    j.homogen (d • u) d = (d*d) • j.reduced u := /-impl-/ by
  have hQ (p : Four (Ten R)) (s : R) :
      quadratic (s • u) p = (s^2) • quadratic u p := by
    have h : ∀ i, (Weight.scaling s).rel 1 (fun _ => (s • u) i) (u i) := by
      simp [Weight.scaling]
    apply Weight.smul2
    poly_scaling
  have hC (s : R) : Raw.C j.g (s • u) j.p j.a =
      (1-s) • Raw.C j.g 0 j.p j.a + s • Raw.C j.g u j.p j.a := by
    ein_tensor [Raw.C, lorenz, gSource, mv, gSourceUpper, tr]
  let dg (i : Fin 4) := mv j.g (fun k => tr (raiseBoth u (j.p i)) (conn j.a k))
  have hD (s : R) : dGSource j.g (s • u) j.p j.a j.da =
      (1-s) • dGSource j.g 0 j.p j.a j.da +
      s • dGSource j.g u j.p j.a j.da +
      (s*s-s) • dg := by
    unfold dg
    ein_tensor [dGSource, gSource, mv, gSourceUpper, tr, raiseBoth_pair]
  -- At s•u instead of u, reduced is now transparently quadratic in s.
  unfold homogen
  dsimp only
  rw [← zero_smul R u, ← neg_smul]
  ein_tensor [reduced, Raw.reduced, low, wave, hC, hD, hQ, rev, tr, symMul]

lemma num_eq_reduced {j : Inp R} {u : Ten R} (hu : IsInv j.g u) :
    j.num = (det j.g ^ 2) • j.reduced u := /-impl-/ by
  rw [num, adj_eq hu, homogen_spec, sq]

lemma num_eq_F {j : Inp R} {u : Ten R} (hu : IsInv j.g u)
    {r : R} (hr : unpack u 0 0 * r = 1) :
    j.num = j.den • j.F u r := /-impl-/ by
  rw [num_eq_reduced hu, den, adj_eq hu]
  ein_tensor [F] with [hr]

lemma num_scale (j : Inp R) (s : R) :
    (j.scale s).num = (s^2) • j.num := /-impl-/ by
  apply Weight.smul2; poly_scaling

lemma den_scale (j : Inp R) (s : R) :
    (j.scale s).den = j.den := /-impl-/ by
  rw [den, den, scale_g]

lemma den_ne_zero {j : Inp ℝ} (hg : Temporal (unpack j.g)) :
    j.den ≠ 0 := /-impl-/ by
  have hd : det j.g ≠ 0 := hg.lorentz.det
  rw [den, adj_eq (invTen_isInv_temporal hg)]
  change det j.g * (det j.g * unpack (invTen j.g) 0 0) ≠ 0
  rw [invTen_unpack]
  exact mul_ne_zero hd (mul_ne_zero hd hg.inv_zero_neg.ne)

lemma num_eq {j : Inp ℝ} (hg : Temporal (unpack j.g)) :
    j.num = j.den • j.F j.u j.r := /-impl-/
  num_eq_F (invTen_isInv_temporal hg) (mul_normalizer hg)

lemma exists_of_den (j : Inp R) (h : IsUnit j.den) :
    ∃ u r, IsInv j.g u ∧ unpack u 0 0 * r = 1 := /-impl-/ by
  rw [den, IsUnit.mul_iff, isUnit_iff_exists_inv, isUnit_iff_exists_inv] at h
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := h
  refine ⟨_, det j.g * t, isInv_of_det j.g hs, ?_⟩
  ein_tensor with [hs, ht]

end Inp

lemma Raw.mv_mv_adj (g : Ten R) (v : Four R) :
    mv g (mv (adj g) v) = det g • v := /-impl-/ by
  ein_tensor [mv] with [mul_adj g]

lemma Raw.quad_raiseBoth (u h : Ten R) (ξ : Four R) :
    quad (raiseBoth u h) ξ = quad h (mv u ξ) := /-impl-/ by
  ein_tensor [quad, bil, mv, raiseBoth_pair]

/-! ## Flat background

Vanishings by weight. -/

-- begin internal

private lemma vanish {ι : Type*} {a : ι → R} (n : ℕ)
    (ha : ∀ i, (Weight.scaling 0).rel (n+1) (fun _ => a i) (a i)) :
    a = 0 := by
  funext i
  simpa using (ha i).1

-- end internal

lemma Raw.eFirst_flat (g u : Ten R) (p : Four (Ten R)) :
    eFirst g u 0 0 p = 0 := /-impl-/ by
  apply vanish 0; poly_scaling

lemma Inp.F_flat (g u : Ten R) (r : R) :
    (mk g 0 0 0).F u r = 0 := /-impl-/ by
  apply vanish 1; poly_scaling

lemma Inp.linF_flat (g u : Ten R) (r : R)
    (h : Ten R) (p : Four (Ten R)) (q : Four (Four (Ten R))) :
    (mk g 0 0 0).linF u r (mk h p q 0) = r • wave u q := /-impl-/ by
  have e : mk h p q 0 = mk h 0 0 0 + mk 0 p 0 0 + mk 0 0 q 0 := by
    funext i
    cases i <;> simp [mk]
  rw [e, linF_add_q, (linF_linear ..).map_add]
  have h1 : (mk g 0 0 0).linF u r (mk h 0 0 0) = 0 := by
    apply vanish 1; poly_scaling
  have h2 : (mk g 0 0 0).linF u r (mk 0 p 0 0) = 0 := by
    apply vanish 0; poly_scaling
  rw [h1, h2, zero_add, zero_add]

/-! ## Subprincipal polynomial for Einstein (V A2, D1) -/

namespace Raw

/-- Test Einstein symbol on h twice. (Multiply by the density to test
the densitized contravariant symbol.) -/
def psi (u : Ten R) (ξ : Four R) (h : Ten R) : R :=
  half * quad u ξ * deWitt u h h - quad u (symC u ξ h)

/-- Variation in u. -/
def dPsi (u v : Ten R) (ξ : Four R) (h : Ten R) : R :=
  half * quad v ξ * deWitt u h h +
    half * quad u ξ * (deWitt (u+v) h h - deWitt u h h - deWitt v h h) -
    quad v (symC u ξ h) - 2 * bil u (symC u ξ h) (symC v ξ h)

lemma ric_first (u : Ten R) (p : Four (Ten R)) (i j : Fin 4) :
    ric u p 0 s(i, j) =
      half * pair u (p i) (p j) -
      (∑ k, lorenz u p k * unpack (gamma u p k) i j) -
      ∑ k, ∑ l, unpack (gamma u p k) i l * unpack (gamma u p l) k j := /-impl-/ by
  ein_tensor [ric, dLorenz, wave, quadratic, lorenz, pair, tr, raiseBoth_pair]

-- begin internal

private lemma ric_polar (u h : Ten R) (p q : Four (Ten R)) :
    let s p := deWitt u h (ric u p 0)
    s (p+q) - s p - s q =
      ∑ i, ∑ j, unpack (raiseBoth u h - (half * tr u h) • u) i j *
        (pair u (p i) (q j) -
        (∑ k, (lorenz u p k * unpack (gamma u q k) i j +
          lorenz u q k * unpack (gamma u p k) i j)) -
        2 * ∑ k, ∑ l, unpack (gamma u p k) i l * unpack (gamma u q l) k j) := by
  let D := raiseBoth u h - (half * tr u h) • u
  have hd (k : Ten R) : deWitt u h k = tr D k := by
    unfold D
    ein_tensor [deWitt, pair, tr]
  dsimp only
  rw [hd, hd, hd]
  change _ = ∑ i, ∑ j, unpack D i j * _
  ein_tensor [tr, ric_first, lorenz_add, gamma_add, pair, raiseBoth_pair]

private lemma psi_polar (u v h : Ten R) (η ξ : Four R) (a : R) :
    let f ζ := dPsi u v ζ h + a * psi u ζ h
    f (η+ξ) - f η - f ξ =
      bil v η ξ * deWitt u h h +
      bil u η ξ * (deWitt (u+v) h h - deWitt u h h - deWitt v h h) -
      2 * bil v (symC u η h) (symC u ξ h) -
      2 * (bil u (symC u η h) (symC v ξ h) + bil u (symC u ξ h) (symC v η h)) +
      a * (bil u η ξ * deWitt u h h - 2 * bil u (symC u η h) (symC u ξ h)) := by
  have ha (w : Ten R) : symC w (η+ξ) h = symC w η h + symC w ξ h := by
    ein_tensor [symC, mv]
  ein_tensor [dPsi, psi, quad, bil, ha]

-- end internal

/-- Subprincipal compatibility expressing formal self-adjointness through
first order, tested on h. Given pure background metric gradient η⊗k, compare:
* linear-in-gradient term from linearizing Ricci, trace reversing,
  raising and pairing with h, evaluated on variation gradient ξ⊗h,
* negative metric derivative of the polarized principal form at (η, ξ),
  including variation of density.

Common density factor stripped from both sides. -/
lemma subprincipal (u k h : Ten R) (η ξ : Four R) :
    let p := fun i => η i • k
    let q := fun i => ξ i • h
    let s p := deWitt u h (ric u p 0)
    let f ζ := dPsi u (-raiseBoth u k) ζ h + half * tr u k * psi u ζ h
    s (p+q) - s p - s q = -half * (f (η+ξ) - f η - f ξ) := /-impl-/ by
  -- Polarize both sides first; then it's a tensor-ring identity.
  dsimp only
  rw [ric_polar, psi_polar]
  ein_tensor [lorenz, gamma_pair, bil, symC, mv, deWitt, pair, tr, raiseBoth_pair]

end Raw

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
