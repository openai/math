module

public import OAI.NumberTheory.EllipticRank.Housing.Cert
public import OAI.NumberTheory.EllipticRank.Housing.Weight

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank Wind Apex ACT

variable {e : Env} {S : Stock e.d}

namespace Panel

/-- Contribution per ACT input box, with vertical width omitted. -/
def value (A : Panel e S) :=
  dens (Axis e.d) (Frame.radius e A.z) * ∏ i, A.width (some i)

theorem prod_width (A : Panel e S) :
    ∏ i, A.width (some i) =
      (1 - e.s^4)^(e.d+6) * ((∏ i, A.w i) * e.eps^6) := by
  simp [Axis, Fintype.prod_sum_type, width, Tag, Finset.prod_mul_distrib, mul_pow, pow_add]
  ring

/-- Even with trimming, nearly enough to cover these slots. -/
theorem Valid.load {P : Piece S} {A : Panel e S} (ha : A.Valid P) (v : e.Valid)
    (i : A.I) (j : A.J) :
    Up (e.s^2) (e.factor * S.weight (A.X i j)) A.value := by
  have hw := (ha.room i j).mul_left v.factor_pos.le
  rw [payload, factor_eq] at hw
  unfold value; rw [prod_width]
  have hd := (Frame.dens v (ha.z_pos v).le).down
  have hs : Close (2 * e.s^4) (1 - e.s^4) 1 := by
    apply Close.of_unit (by housing v)
    cash only [v.s_pos]
  have hp := hs.down.pow (e.d+6)
  rw [one_pow] at hp
  have h := hd.mul (hp.mul_right (mul_nonneg
    (Finset.prod_nonneg (s:=Finset.univ) (fun i _ => (ha.w_pos v i).le)) (pow_nonneg v.eps_pos.le 6)))
  rw [one_mul] at h
  exact (hw.trans h).widen (by housing v)

end Panel
namespace Pack

variable (M : Pack e S) {U : Type} [Finite U] (h : U → ℝ)

abbrev Key := (k : M.K) × (M.A k).T

abbrev Ix := (b : M.Key) × ((M.A b.1).I × (M.A b.1).Pairs b.2)

def X (i : M.Ix) := (M.A i.1.1).X i.2.1 i.2.2.val

theorem claim_eq :
    ∑ᶠ i : M.Ix, Nat.card U * (M.A i.1.1).value =
      ∑ᶠ b : M.Key, ((M.cert h).B b).claim := by
  rw [FS.sigma]
  apply finsum_congr
  intro b
  rw [FS.prod]
  dsimp
  simp only [FS.const,cert,Block.claim,block,Panel.value,Nat.card_prod,Nat.cast_mul]
  ring

variable (v : e.Valid) (hf : Fits e S)
include v hf

/-- Total block claims nearly cover the repeated input mass on `M.out.xs`,
measured nominally. -/
theorem load :
    Up (e.s^2) (Nat.card U * (e.factor * S.weight M.out.xs))
      (∑ᶠ b : M.Key, ((M.cert h).B b).claim) := by
  rw [←M.claim_eq h]
  have hc : S.weight M.out.xs ≤ ∑ᶠ i, S.weight (M.X i) := by
    apply hf.weight_cover v
    intro x hx
    obtain ⟨k,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨i,j,hx⟩ := (M.valid k).full x hx
    exact ⟨⟨⟨k,(M.A k).tile j⟩,i,j,rfl⟩,hx⟩
  rw [←mul_finsum]
  apply Up.mul_left _ (by positivity)
  refine Up.of_left ?_ (mul_nonneg v.factor_pos.le (hf.weight_nonneg v _))
    (mul_le_mul_of_nonneg_left hc v.factor_pos.le)
  rw [mul_finsum]
  exact Up.fsum fun i => (M.valid i.1.1).load v i.2.1 i.2.2.val

theorem mass (hh : ∀ d, |h d| ≤ 1) :
    Up (e.s^498) (activationMass e S h)
      (Nat.card U * (e.factor * S.weight Set.univ)) := by
  unfold activationMass
  rw [FS.prod, FS.comm, ←FS.const]
  apply Up.fsum
  intro d
  rw [Stock.weight_univ, mul_finsum]
  exact Up.fsum fun x => ((hf.good v (hh d) x).mass_close v).up

theorem claim (hh : ∀ d, |h d| ≤ 1) {tol : ℝ}
    (ht : e.s ≤ tol)
    (hw : Up (tol/2) (S.weight Set.univ) (S.weight M.out.xs)) :
    (1 - tol) * Real.log 2 * activationMass e S h ≤ (M.cert h).claim := by
  have hl := ((mass h v hf hh).trans ((hw.mul_left v.factor_pos.le).mul_left
    (Nat.cast_nonneg (α:=ℝ) (Nat.card U)))).trans (M.load h v hf)
  have hl := hl.widen (b:=3*tol/4) (by
    have : e.s^498 + e.s^2 ≤ tol/4 := by housing v [ht]
    cash only [this])
  unfold Cert.claim
  change _ ≤ (1 - 10^4 * e.s^2) * _
    * (∑ᶠ b : M.Key, ((M.cert h).B b).claim)
  have ht' : 10^4 * e.s^2 ≤ tol/4 := by housing v [ht]
  have hs : 10^4 * e.s^2 ≤ 1 := by housing v
  have hb : 1-tol ≤ (1-10^4*e.s^2) * (1-3*tol/4) := by cash only [ht']
  rw [mul_right_comm, mul_right_comm (1-10^4*e.s^2)]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply (mul_le_mul_of_nonneg_right hb hl.left).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl.lower (sub_nonneg.mpr hs)

end Pack

/-- **Panel activation.** If a packed piece leaves sufficiently little
nominal mass of inputs out, its gate meets the activation criterion. -/
theorem Piece.Packed.ready {P : Piece S} (hp : P.Packed e) (v : e.Valid) (hf : Fits e S)
    {tol : ℝ} (ht : e.s ≤ tol)
    (hw : Up (tol/2) (S.weight Set.univ) (S.weight P.xs)) :
    Ready e S tol P.table where
  gate := hp.good.gate
  nonneg z x y := by unfold table; split <;> decide
  activates := by
    obtain ⟨M,rfl⟩ := hp
    intro U _ h N hh hn hc
    exact ⟨M.cert h, M.cert_valid h v hf hh hn hc, M.claim h v hf hh ht hw⟩

end OAI.NumberTheory.EllipticRank.Housing
