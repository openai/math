module

public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.GaloisMap
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.GaloisDense
import OAI.NumberTheory.Langlands.FinPlace.StrongApprox
import OAI.NumberTheory.Langlands.VisibleCp
import OAI.NumberTheory.Langlands.LFieldCountable

/-!
## Density of global integers and their root towers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R


variable {p : ℕ} [Fact p.Prime]

section

variable (α : ClosureHom ℚ ℚ_[p])

def includeCp : AlgClosure ℚ →+* Cp p :=
  (algebraMap (QpBar p) (Cp p)).comp α.bar

lemma denseRange_includeCp : DenseRange (includeCp α) :=
  (Cp.denseRange p).comp (α.denseRange_bar (by
    rw [show α.base = Rat.castHom ℚ_[p] from Subsingleton.elim ..]
    exact Padic.denseRange_ratCast p)) (continuous_algebraMap _ _)

lemma approx_integer (x : Cp p) (hx : ‖x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : AlgClosure ℚ, IsIntegral ℤ a ∧ dist x (includeCp α a) < ε := by
  obtain ⟨b,hb⟩ := (Metric.denseRange_iff.mp (denseRange_includeCp α)) x
    (min (ε/2) 1) (by positivity)
  rw [lt_min_iff] at hb
  have hnorm : ‖includeCp α b‖ ≤ 1 := by
    rw [← sub_add_cancel (includeCp α b) x]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ hx)
    rw [← dist_eq_norm, dist_comm]
    exact hb.2.le
  obtain ⟨K,c,rfl⟩ := LField.exists_emb b
  let v := K.visible α
  have hi (z : K) : ‖algebraMap K v.Comp z‖ = ‖includeCp α (K.emb z)‖ :=
    (Place.norm_algebraMap _ _).trans (K.norm_localCp α z).symm
  let z : integers v.Comp := ⟨algebraMap K v.Comp c, (hi c).trans_le hnorm⟩
  obtain ⟨a,ha⟩ := (Metric.denseRange_iff.mp v.denseRange_int) z (ε/2) (by positivity)
  refine ⟨K.emb a, IsIntegral.map K.emb.toIntAlgHom a.property, ?_⟩
  have ht : dist (includeCp α (K.emb c)) (includeCp α (K.emb a)) < ε/2 := by
    rw [dist_eq_norm, ← map_sub, ← map_sub, ← hi, map_sub, ← dist_eq_norm]
    exact ha
  exact (dist_triangle ..).trans_lt ((add_lt_add hb.1 ht).trans_le (add_halves ε).le)

end

open IntermediateField in
lemma global_integer (α : ClosureHom ℚ ℚ_[p]) (x : Cp p) (hx : IsIntegral ℤ x) :
    ∃ a, IsIntegral ℤ a ∧ includeCp α a = x := by
  let := (includeCp α).toAlgebra
  have hx' : IsIntegral (AlgClosure ℚ) x := hx.tower_top
  have := adjoin.finiteDimensional hx'
  have h : x ∈ (⊥ : IntermediateField (AlgClosure ℚ) (Cp p)) := by
    rw [← eq_bot_of_isAlgClosed_of_isAlgebraic (AlgClosure ℚ)⟮x⟯]
    exact mem_adjoin_simple_self _ _
  obtain ⟨a,rfl⟩ := h
  exact ⟨a, (isIntegral_algebraMap_iff (B := Cp p)).mp hx, rfl⟩

local notation "O" => unitBall (Tilt p (Cp p))

def Root (a : O) : Prop := IsIntegral ℤ a.val.sharp

lemma root_pFlat : Root (Tilt.pFlat p) := by
  rw [Root, Tilt.sharp_pFlat]
  exact isIntegral_natCast p

lemma Root.val {a : O} (h : Root a) (n : ℕ) :
    IsIntegral ℤ (a.val.val n) := by
  have hp := (Fact.out : p.Prime).pos
  apply IsIntegral.of_pow (show 0 < p^n by positivity)
  rw [show a.val.val n ^ (p^n) = a.val.val 0 by
    simpa only [zero_add] using a.val.val_pow_p_pow n 0]
  exact h

private lemma approx₀ (a : O) (n : ℕ) :
    ∃ b : O, Root b ∧ dist a b ≤ (p : ℝ)⁻¹ ^ (p^n) := by
  let α := ClosureHom.of (Rat.castHom ℚ_[p])
  have hp := (Fact.out : p.Prime).pos
  have ha : ‖a.val.val n‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n := p^n) (by positivity) (by positivity)
    rw [Tilt.norm_val_pow_eq_norm, one_pow]
    exact a.2
  obtain ⟨c,hc,h⟩ := approx_integer α _ ha (ε := (p : ℝ)⁻¹) (by positivity)
  obtain ⟨z,hz⟩ := Tilt.surjective_sharp (p := p) (includeCp α c)
  let y := z ^ (p^n)
  have hy : y.val n = includeCp α c := by
    rw [← hz, show y = _ from rfl, Tilt.val_pow]
    change _ = z.val 0
    simpa only [zero_add] using z.val_pow_p_pow n 0
  have hd : dist y a.val ≤ (p : ℝ)⁻¹ ^ (p^n) := by
    simpa only [mul_one] using (Tilt.coord_close_iff y a.val n ha).mp (by
      rw [hy, ← dist_eq_norm, dist_comm, mul_one]
      exact h.le)
  have hnorm : ‖y‖ ≤ 1 := by
    rw [← sub_add_cancel y a.val]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ a.2)
    rw [← dist_eq_norm]
    exact hd.trans (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast hp)))
  refine ⟨⟨y,hnorm⟩, ?_, by rw [dist_comm]; exact hd⟩
  change IsIntegral ℤ (z ^ (p^n)).sharp
  rw [map_pow, hz]
  exact (hc.map (includeCp α).toIntAlgHom).pow _

open Filter in
lemma root_dense : Dense {a : O | Root a} := by
  rw [Metric.dense_iff]
  intro a ε hε
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ hp)).comp (tendsto_pow_atTop_atTop_of_one_lt
      (Fact.out : p.Prime).one_lt)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨b,hb,h⟩ := approx₀ a n
  exact ⟨b,Metric.mem_ball'.mpr (h.trans_lt hn),hb⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
