module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ordinary

/-!
# Projection on the Fontaine ring

Ordinary Witt projection is integral, and its mod p rule commutes
with stage Frobenius and dilation. So it gives projections on Witt
over the tilt. Every Fontaine ghost component satisfies the projection
law, by approximating by ordinary ghost components.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open WittVector Filter

variable {p : Nat.Primes}

namespace Font

variable {A : Type*} [NormedCommRing A] [WNice A] [WPrime p A]

/-- An integral lift of stage h. -/
def liftBall (h : ℕ) (x : Font p A) : WittVector p (BallRing A) :=
  mk p fun i => Tilt.sharpPlus (Tilt.phi (i - (h:ℤ)) (x.digit i))

def liftW (h : ℕ) (x : Font p A) : WittVector p A :=
  map (ballRing A).subtype (liftBall h x)

lemma coeff_liftW (h : ℕ) (x : Font p A) (i : ℕ) :
    (liftW h x).coeff i = Tilt.sharp (Tilt.phi (i - (h:ℤ)) (x.digit i)) := rfl

lemma map_liftBall (h : ℕ) (x : Font p A) :
    map (Ideal.Quotient.mk _) (liftBall h x) = stage h x :=
  WittVector.ext fun i => by rw [coeff_stage]; exact Tilt.mk_sharpPlus _

lemma ghost_lift_bound (x : Font p A) (j : ℤ) (n h : ℕ) (hn : (n:ℤ) = j + h)
    (z : WittVector p (BallRing A)) (hz : map (Ideal.Quotient.mk _) z = stage h x) :
    Deep ((n+1 : ℕ) * Real.log p)
      (ghost j x - ghostComponent n (map (ballRing A).subtype z)) := by
  have hg := ghost_approx x j n h hn
  rw [← hz, ghostComponentModPPow_map_mk, Ideal.Quotient.eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton, BallRing.p_pow_dvd] at hg
  rw [ghost_map, Deep, neg_mul_eq_mul_neg, Real.exp_nat_mul, Ink.exp_neg_logp]
  exact hg

end Font

/-- Stage dilation p^{-h}. -/
def wScale (p : Nat.Primes) (h : ℕ) : ℝ := ((p:ℝ)^h)⁻¹

lemma wScale_pos (p : Nat.Primes) (h : ℕ) : 0 < wScale p h :=
  inv_pos.mpr (pow_pos (Ink.p_pos _) _)

lemma wScale_mul (p : Nat.Primes) (h i : ℕ) :
    (p:ℝ)^i * wScale p h = (p:ℝ)^(i - (h:ℤ)) := by
  rw [wScale, sub_eq_add_neg, zpow_add₀ (Ink.p_pos p).ne', zpow_neg,
    zpow_natCast, zpow_natCast]

lemma wScale_succ (p : Nat.Primes) (h : ℕ) :
    (p:ℝ) * wScale p (h+1) = wScale p h := by
  rw [wScale, pow_succ, mul_inv_rev, mul_inv_cancel_left₀ (Ink.p_pos p).ne', wScale]

/-- The stage is precise enough for k digits through depth b. -/
def wPrecise (p : Nat.Primes) (h k : ℕ) (b : ℝ) : Prop :=
  ∀ i < k, ((p:ℝ)^i * wScale p h) * b ≤ Real.log p

lemma wPrecise.mono {h k m : ℕ} {a b : ℝ} (h' : wPrecise p h k b)
    (le : m ≤ k) (hab : a ≤ b) :
    wPrecise p h m a := fun _ hi =>
  (mul_le_mul_of_nonneg_left hab (mul_pos (pow_pos (Ink.p_pos _) _) (wScale_pos ..)).le).trans
    (h' _ (hi.trans_le le))

lemma eventually_wPrecise (p : Nat.Primes) (k : ℕ) (b : ℝ) :
    ∀ᶠ h in atTop, wPrecise p h k b := by
  simp only [wPrecise, ← Finset.mem_range, eventually_all_finset]
  intro i _
  have hz : Tendsto (fun h => (p:ℝ)^i * wScale p h * b) atTop (nhds 0) := by
    simpa [wScale] using ((WPrime.tendsto_pow p).const_mul ((p:ℝ)^i)).mul_const b
  exact hz.eventually_le_const (Ink.logp_pos _)

lemma exists_wPrecise (p : Nat.Primes) (k : ℕ) (b : ℝ) : ∃ h, wPrecise p h k b :=
  (eventually_wPrecise ..).exists

lemma Font.deep_lift {A : Type*} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
    (x : Font p A) (h : ℕ) (z : WittVector p (BallRing A))
    (hz : map (Ideal.Quotient.mk _) z = stage h x)
    (i : ℕ) {b : ℝ} (hb : ((p:ℝ)^i * wScale p h) * b ≤ Real.log p) :
    Deep (((p:ℝ)^i * wScale p h) * b) ((map (ballRing A).subtype z).coeff i) ↔
      Deep b (x.digit i) := by
  rw [← map_liftBall] at hz
  have he := congrArg (fun s => s.coeff i) hz
  rw [map_coeff, map_coeff, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    ← pow_one (p : BallRing A), BallRing.p_pow_dvd, pow_one, ← Ink.exp_neg_logp] at he
  change Deep (Real.log p) ((map (ballRing A).subtype z).coeff i - (liftW h x).coeff i) at he
  rw [(he.mono hb).iff_of_sub, coeff_liftW, wScale_mul, Deep, Tilt.norm_sharp,
    ← Deep, Tilt.deep_phi]

namespace BandAlg

open Font

variable (A : BandAlg (CPlus p)) (P : Page) (U : Cell)

def ProjectsStages (x y : Font p A) : Prop :=
  ∀ h, map (Ideal.Quotient.mk _) (A.wbProj P (U.dilate (wScale p h)) (liftBall h x)) =
    stage h y

lemma projectsStages_exists (x : Font p A) :
    ∃ y, A.ProjectsStages P U x y := by
  let f (h : ℕ) : WittVector p (ModP (BallRing A) p) :=
    map (Ideal.Quotient.mk _) (A.wbProj P (U.dilate (wScale p h)) (liftBall h x))
  have compat (h) : WittVector.frobenius (f (h+1)) = f h := by
    unfold f
    rw [← (frobenius_isPoly p).map, frobenius_wbProj, ← Cell.dilate_mul, wScale_succ]
    apply A.wbProj_residue
    rw [(frobenius_isPoly p).map, map_liftBall, map_liftBall, stage_compat]
  obtain ⟨y,hy⟩ := stageSurj f compat
  exact ⟨y,fun h => (hy h).symm⟩

lemma projectsStages_ghost {x y : Font p A} (hy : A.ProjectsStages P U x y) (j : ℤ) :
    ghost j y = A.pr.proj P (U.dilate ((p:ℝ)^j)) (ghost j x) := by
  apply Deep.eq; intro b
  obtain ⟨k,hk⟩ := exists_nat_gt (b / Real.log p)
  let n := k + j.toNat
  let h := k + (-j).toNat
  have hn : (n : ℤ) = j + h := by unfold n h; omega
  have hb : b ≤ ((n+1 : ℕ) : ℝ) * Real.log p :=
    (div_le_iff₀ (Ink.logp_pos _)).mp (hk.le.trans (Nat.cast_le.mpr (by unfold n; omega)))
  have fy := ghost_lift_bound y j n h hn _ (hy h)
  have fx := A.deep_proj P (U.dilate ((p:ℝ)^j))
    (ghost_lift_bound x j n h hn _ (map_liftBall ..))
  rw [map_wbProj, ghost_wProj, ← Cell.dilate_mul, wScale_mul,
    show (n : ℤ) - h = j by omega] at fy
  rw [map_sub] at fx
  simpa using (fy.sub fx).mono hb

theorem exists_font_proj_impl (x : Font p A) :
    ∃ y : Font p A, ∀ j, ghost j y = A.pr.proj P (U.dilate ((p:ℝ)^j)) (ghost j x) :=
  (A.projectsStages_exists P U x).imp fun _ => A.projectsStages_ghost P U

lemma deep_wProj_aux {x y : Font p A}
    (hy : ∀ j, ghost j y = A.pr.proj P (U.dilate ((p:ℝ)^j)) (ghost j x))
    (h i : ℕ) {b : ℝ} (hb : ((p:ℝ)^i * wScale p h) * b ≤ Real.log p) :
    Deep (((p:ℝ)^i * wScale p h) * b)
      ((A.wProj P (U.dilate (wScale p h)) (liftW h x)).coeff i) ↔
      Deep b (y.digit i) := by
  obtain ⟨z,hz⟩ := A.projectsStages_exists P U x
  have e : y = z := ext_ghost fun j => (hy j).trans (A.projectsStages_ghost P U hz j).symm
  rw [e, liftW, ← map_wbProj]
  exact deep_lift z h _ (hz h) i hb

end BandAlg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
