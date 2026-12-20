module
public import OAI.NumberTheory.BSD.RADCOM.HasOrder
public import OAI.NumberTheory.BSD.Statement
import OAI.NumberTheory.RankCircuits.Analytic.HW.Model

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM

open WeierstrassCurve

theorem reduce_short (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (W : Curve) (c : VariableChange ℚ), c • E = W.weier ℚ := by
  obtain ⟨W, ⟨h1,h2,h3,hd⟩, c, hc⟩ := OAI.NumberTheory.RankCircuits.HW.exists_short E
  have he : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
    simp [Δ, b₂, b₄, b₆, b₈, h1, h2, h3]
    ring
  let W' : Curve := ⟨W.a₄, W.a₆, fun h => hd (by rw [he, h, mul_zero])⟩
  have : W = W'.integral := by
    ext <;> first | assumption | rfl
  refine ⟨W', c, ?_⟩
  rw [hc, this]; rfl

theorem torsion_indep {G ι : Type*} [AddCommGroup G] [Fintype ι] (p : ι → G) :
    (∀ v : ι → ℤ, IsOfFinAddOrder (∑ i, v i • p i) → v = 0) ↔
      LinearIndependent ℤ p := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h v e i
    exact congrFun (h v (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, by decide, by simp [e]⟩)) i
  · intro h v e
    obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp e
    funext i
    have hz' : ∑ i, ((n:ℤ)*v i) • p i = 0 := by
      simp_rw [mul_smul, natCast_zsmul]
      rwa [← Finset.smul_sum]
    exact (mul_eq_zero.mp (h _ hz' i)).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

public theorem independent_of_short (upper : OAI.NumberTheory.EllipticRank.Upper) (short : LowerShort)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    (L : ℂ → ℂ) (hL : OAI.NumberTheory.EllipticRank.IsLFunction E L)
    (m : ℕ) (hm : (m : ℕ∞) ≤ analyticOrderAt L 1) :
    ∃ P : Fin m → E.toAffine.Point,
      ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · exact ⟨0, fun v _ => Subsingleton.elim ..⟩
  obtain ⟨a, ha, _⟩ := ((upper E hE).2 L hL).2
  have le : m ≤ a := by exact_mod_cast hm.trans_eq ha
  obtain ⟨W, c, hc⟩ := reduce_short E
  obtain ⟨P, hP⟩ := short W a (pos.trans_le le) ⟨E,hE,c,hc,L,hL,ha⟩
  have li : LinearIndependent ℤ P :=
    Fintype.linearIndependent_iff.mpr fun v hv => congrFun (hP v hv)
  let e : W.Point ℚ ≃+ E.toAffine.Point :=
    (W.pointEquiv ℚ).trans (hc ▸ OAI.NumberTheory.RankCircuits.HW.VC.equiv E c)
  have li' := li.map' e.toIntLinearEquiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr e.injective)
  exact ⟨_, (torsion_indep _).mpr
    (li'.comp (Fin.castLEEmb le) (Fin.castLEEmb le).injective)⟩

public theorem lower_of_short (upper : OAI.NumberTheory.EllipticRank.Upper) (short : LowerShort) : Lower := by
  intro E hE L hL m hm
  obtain ⟨P, hP⟩ := independent_of_short upper short E hE L hL m hm
  exact Module.le_rank_iff.mpr ⟨P, (torsion_indep _).mp hP⟩

end OAI.NumberTheory.BSD.RADCOM
