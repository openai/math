module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Conductor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Dup.Primitive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Mod


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor

open Complex Filter Set Topology
open scoped ComplexOrder

open Three89 Elliptic BSD.P6.Three89.Dup WeierstrassCurve.Affine

private theorem mod8 (a d : ZMod 8) :
    (g a d = 0 ∨ m a d = d * g a d) → 4*a = 0 ∧ 4*d = 0 := by
  revert a d; decide

private theorem primitive (a d : ℤ) (h : IsCoprime a d) :
    g a d ≠ 0 ∧ m a d ≠ d * g a d := by
  rw [← not_or]
  intro h'
  let i := Int.castRingHom (ZMod 8)
  obtain ⟨ha,hd⟩ := mod8 (i a) (i d) (by
    rcases h' with h'|h' <;> apply_fun i at h' <;>
      simp only [g,m,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] at * <;> tauto)
  obtain ⟨u,v,e⟩ := h.map i
  have : (4 : ZMod 8) = 0 := by linear_combination u*ha + v*hd - 4*e
  exact (by decide : (4 : ZMod 8) ≠ 0) this

private theorem double {x y : ℚ} (h : E.toAffine.Nonsingular x y) :
    ∃ u v k, 2 • Point.some x y h = Point.some u v k ∧ 0 < u ∧ u ≠ 1 := by
  have s : Shape E.toAffine 1 := by constructor <;> norm_num [E]
  have e : x * x.den = 1 * (x.num : ℚ) := by rw [one_mul,x.mul_den_eq_num]
  have g' : g x 1 * x.den^3 = g (x.num:ℚ) x.den := by simpa using g_scale e
  have m' : m x 1 * x.den^4 = m (x.num:ℚ) x.den := by simpa using m_scale e
  obtain ⟨ng,nm⟩ : g (x.num : ℚ) x.den ≠ 0 ∧
      m (x.num : ℚ) x.den ≠ x.den * g (x.num : ℚ) x.den := by
    have := primitive _ _ x.isCoprime_num_den
    unfold g m at this ⊢
    exact_mod_cast this
  rw [←g'] at ng
  obtain ⟨u,v,k,dup,frac⟩ := s.dbl h (left_ne_zero_of_mul ng)
  refine ⟨u,v,k, by rw [two_smul,dup],?_,?_⟩
  · have : 0 < m x 1 := by
      unfold m; nlinarith [sq_nonneg (x-1),sq_nonneg (x^2)]
    exact pos_of_mul_pos_left (frac.symm ▸ this) (by rw [← s.eqn h]; positivity)
  · rintro rfl
    exact nm (by rw [← m',←frac,←g']; ring)

private theorem not_double {x y : ℚ} (h : E.toAffine.Nonsingular x y)
    (R : MW E) (e : Point.some x y h = 2 • R) (hx : x ≤ 0 ∨ x = 1) : False := by
  cases R with
  | zero => cases e.trans (smul_zero (2 : ℕ) : _ = (0 : MW E))
  | some _ _ k =>
    obtain ⟨_,_,_,d,hp,hn⟩ := double k
    obtain rfl := (Point.some.inj (e.trans d)).1
    exact hx.elim hp.not_ge hn

theorem test : Test E ![P,Q] ⟨2,Nat.prime_two⟩ := by
  constructor
  · rintro (_|⟨_,_,h⟩) e
    · rfl
    obtain ⟨_,_,_,d,-⟩ := double h
    cases d.symm.trans e
  · intro c R e i
    rw [Fin.sum_univ_two] at e
    change (c 0).val • P + (c 1).val • Q = 2 • R at e
    have h (i) : (c i).val = 0 ∨ (c i).val = 1 := by have : (c i).val < 2 := (c i).isLt; omega
    rcases h 0 with a|a <;> rcases h 1 with b|b <;> simp [a,b] at e
    · fin_cases i <;> assumption
    · exact (not_double _ _ e (.inr rfl)).elim
    · exact (not_double _ _ e (.inl le_rfl)).elim
    rw [P,Q, Point.add_of_X_ne zero_ne_one] at e
    exact (not_double _ _ e (.inl (by
      rw [addX,slope_of_X_ne zero_ne_one]
      norm_num [E]))).elim

theorem certificate (r : Result) : ConductorResult := by
  refine ⟨fun _ _ => Records.conductor, fun E _ => inertia_dimension E, ?_⟩
  intro X h
  let _ := h.elliptic
  have n : X.N = 389 := by
    rw [h.page,BSD.Common.EC.page_N]
    exact BSD.P6.Three89.conductorE
  have a := r.arithmetic E X h
  have row := r.row X ⟨_,h⟩ n.le
  exact ⟨n,row.rank.antisymm (a.necessary _ (a.sufficient _ _ test)).1⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor
