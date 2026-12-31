module
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Expand
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.FactorMotion

/-!
# Functional equation and GCD upper bound for pivot tests

Analytic deformation to tempered representations.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open _root_.MeasureTheory Filter BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {ψ : AddCharacter K}

abbrev sgn (x y : Irr K) : MerUnits :=
  MerUnits.const (y.central (-1) ^ (x.rank - 1))

lemma fe_normal {x y : Irr K} {I J : Mer} :
    (pairL x y).val⁻¹ * I =
      (sgn x y).val⁻¹ * ((pairEpsilon ψ x y).val⁻¹ * ((starL x y).val⁻¹ * J)) ↔
      J = (signedGamma ψ x y).val * I := by
  have ne (u : MerUnits) : u.val ≠ 0 := Units.ne_zero u
  rw [eq_comm,inv_mul_eq_iff_eq_mul₀ (ne _),
    inv_mul_eq_iff_eq_mul₀ (ne _), inv_mul_eq_iff_eq_mul₀ (ne _),
    signedGamma,pairGamma_eq]
  simp [sgn,starL,div_eq_mul_inv]
  ring_nf


variable [MeasurableSpace K] [BorelSpace K] [CrossingInput] [Theory] [PairTheory]
  {m d : ℕ} {μ : Measure (MGL m K)}
  {π : SmRep (MGL (m+d) K)} {τ : SmRep (MGL m K)}
  {x y : Irr K} {W : MGL (m+d) K → ℂ} {W' : MGL m K → ℂ} {Φ : (Fin m → K) → ℂ}


theorem upper (hm : 0 < m) (hx : Standard π x) (hy : Standard τ y)
    (hψ : ψ ≠ 1) (hμ : IsMeasure μ) (t : Tests ψ π τ W W' Φ) :
    dualZ ψ μ W W' (ψ.fourierVec Φ) = (signedGamma ψ x y).val * primalZ μ W W' Φ ∧
    primalZ μ W W' Φ / (pairL x y).val ∈ Laurent (resCard K) := by
  obtain ⟨l,hl,_,i⟩ := id hx
  obtain ⟨l',hl',ds,i'⟩ := id hy
  obtain ⟨V,v,rfl⟩ := motion i hψ t.hw
  obtain ⟨V',v',rfl⟩ := motion i' (inv_ne_one.mpr hψ) t.hw'
  have px : path l 1 = x := by rw [path_one,← hl,x.ofBlocks_blocks]
  have py : path l' 1 = y := by rw [path_one,← hl',y.ofBlocks_blocks]
  have I := mult_L l l' (expand_primal hx hy hψ hμ t v v')
  have sign : Multiplier (resCard K) (fun _ => (sgn x y).val⁻¹) := by
    simpa [sgn] using Multiplier.const (resCard K)
      (((y.central (-1) ^ (x.rank - 1) : ℂˣ) : ℂ)⁻¹)
  have J := sign (mult_eps hψ l l' (mult_star l l' (expand_dual hx hy hψ hμ (t.hat hψ) v v')))
  obtain ⟨eq,mem⟩ := meet (one_lt_resCard K) I J (by
    intro z hz
    obtain ⟨a,w⟩ := v.tempered z hz
    obtain ⟨b,w'⟩ := v'.tempered z hz
    have es : sgn (path l z) (path l' z) = sgn x y := by
      rw [sgn,sgn,a,hx.rank,path_sign ds hz, ← hl', y.ofBlocks_blocks]
    simp only [Pi.mul_apply]
    rw [← es,fe_normal]
    exact ((Theory.pivot hψ (path_tempered l hz).generic (path_tempered l' hz).generic
      hm a b hμ).results w w' t.sb).fe)
  simp only [Pi.mul_apply,px,py] at eq mem
  exact ⟨fe_normal.mp eq, by rwa [div_eq_inv_mul]⟩

end OAI.NumberTheory.Langlands.FiniteRS.GCD
