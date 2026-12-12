module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Polygon
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.FixedCenter

/-!
# Travel to a fixed basepoint
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

namespace Trail

open Set Real
open scoped unitInterval

private lemma reverse {x u a} (h : ∀ i : I, x + ((i:ℝ)*a:ℂ) • u ∈ B.face.good)
    {S : Set B.D.Mark} {z} (hz : z ∈ S) (e : center B z = x + a • u) :
    ∃ y ∈ legs B S, center B y = x ∧ leg B y u a = z := by
  have go : corridor B z u (-a) := by
    intro i
    have h1 := h (unitInterval.symm i)
    simp only [unitInterval.coe_symm_eq, Complex.ofReal_sub, Complex.ofReal_one,sub_mul,one_mul] at h1
    rwa [e,mul_neg,add_assoc,← add_smul,← sub_eq_add_neg]
  let y := leg B z u (-a)
  have cy : center B y = x := by
    rw [center_leg B _ _ _ go,e,neg_smul]; abel
  obtain ⟨p,hp⟩ := leg_point B _ _ _ go
  refine ⟨y,⟨z,hz,_,_,go,rfl⟩,cy,leg_eq B _ _ _ _ p.symm (fun i => ?_)⟩
  rw [Path.symm_apply,Function.comp_apply,hp,e,cy,add_assoc,← add_smul,unitInterval.coe_symm_eq,
    Complex.ofReal_sub,Complex.ofReal_one]
  ring_nf

/-- Travel to some point among a fixed finite set, uniformly for all LocalDensityRule,
at logarithmic-in-base-depth cost (times the Reed's stride budget).
The travel uses the same face endpoint for the different LocalDensityRule. -/

theorem travel (b : NearbyMark B) {S : Set B.D.Mark} (w : Window S) :
    ∃ (Z : Set B.D.Mark) (T K : ℝ), Z.Finite ∧ 0 ≤ K ∧
      ∀ y ∈ S, ∀ d t : ℝ, 1 ≤ d → bulk B y ≤ exp d → T*d ≤ t →
        ∃ z ∈ Z, ∀ {n : Type} [DecidableEq n] [Fintype n] {V : PeriodVariation B n}, V.Good →
          Step V (b.seat y (logRay t)) (b.seat z (logRay t))
            ((K * cap V.vine.pair) * log (2*d)) := by
  let x := center B B.D.zero
  have xn (x) : ‖x‖ ≤ size B x :=
    (norm_splice_zero (x := x)).ge.trans
      ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans (norm_add_le_mass B _).1)
  let N := span B + span B
  obtain ⟨c,hc,k⟩ := angles (N + N)
  obtain ⟨T,K,hK,half⟩ := course b hc
  obtain ⟨l,hl,lift⟩ := pad (size B x + 1)
  obtain ⟨C,hC,bill⟩ := log_bill hl
  refine ⟨_,T*l,K*(C+C),w.walk.walk.fixed x,by positivity,?_⟩
  intro y hy d t hd bd ht
  let y₀ := center B y
  let u := x-y₀
  obtain ⟨a,f,g⟩ := k (obstacles B y₀ u t) (obstacles B x (-u) t)
    (Nat.add_le_add (obstacle_count ..) (obstacle_count ..))
  have zp z := (norm_nonneg _).trans (xn z)
  have bp : size B y₀ + size B x ≤ exp (l*d) := by
    apply le_trans _ (lift d hd)
    have q := le_mul_of_one_le_right (zp x) (one_le_exp_iff.mpr (zero_le_one.trans hd))
    change size B y₀ ≤ _ at bd
    linarith
  have up : ‖u‖ ≤ exp (l*d) := (norm_sub_le ..).trans
    ((add_comm _ _).le.trans ((add_le_add (xn _) (xn _)).trans bp))
  have ld := one_le_mul_of_one_le_of_one_le hl hd
  rw [mul_assoc] at ht
  have A := half (B.face.good_coord _) ld ht
    ((le_add_of_nonneg_right (zp _)).trans bp) up f
  have D := half (x := x) (B.face.good_coord _) ld ht
    ((le_add_of_nonneg_left (zp _)).trans bp) ((norm_neg _).le.trans up) g
  obtain ⟨z,zl,zc,eq⟩ := reverse D.safe (z := leg B y u a)
    (S := legs B S) ⟨y,hy,_,_,A.safe,rfl⟩ (by
      rw [center_leg B _ _ _ A.safe, sub_smul, one_smul, smul_neg]
      unfold u y₀; abel)
  refine ⟨z,⟨zl,zc⟩,?_⟩
  intro n _ _ V hv
  have part := D.paid z zc hv
  rw [eq] at part
  apply ((A.paid y rfl hv).trans part.symm).mono
  have logp : log (2*(l*d)) ≤ C * log (2*d) :=
    (log_le_log (by positivity) (by linarith)).trans (bill d hd).2
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left logp hK)
    (zero_le_one.trans cap_ge_one : 0 ≤ cap V.vine.pair)]

end Trail
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
