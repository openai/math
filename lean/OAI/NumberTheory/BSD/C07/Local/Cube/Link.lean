module

public import OAI.NumberTheory.BSD.C07.Local.Cube.Separate
public import OAI.NumberTheory.BSD.C07.Local.Cube.Mixed
public import OAI.NumberTheory.BSD.Prob.Label.Joint

/-!
# From separation to matching labels by rotation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open MeasureTheory Set
open scoped Quaternion


theorem Mixed.matching {x z : Axis} {p : ℝ} {c : ℍ} {H : QPair}
    (h : Mixed x z p c H) (hp : H.Pos)
    {a b : Phase} (hrow : H.diag (row x z a b) = 0) :
    a.mark * c = b.mark ∧ ‖c‖^2 = p := by
  have he := hp.eq_of_diag_sub (x := a.mark • x.qrow) (y := b.mark • z.qrow) hrow
  have e : a.mark * c = b.mark := by
    have := he z.qrow
    rwa [QPair.smul_left, QPair.smul_left, h.off, H.self_eq_diag, h.diagZ,
      Quaternion.coe_one, mul_one] at this
  have he' : H.diag (a.mark • x.qrow) = H.diag (b.mark • z.qrow) := by
    unfold QPair.diag
    rw [he, ← H.herm, he, H.herm]
  rw [QPair.diag_smul, QPair.diag_smul, h.diagX, h.diagZ,
    ← e, norm_mul, mul_pow, mul_one] at he'
  exact ⟨e, mul_left_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (Z.mark_ne _))) he'.symm⟩

private theorem mark_injective : Function.Injective (Z.mark : Phase → ℍ) := by
  intro a b h
  have e := congrArg norm h
  rw [Z.norm_mark, Z.norm_mark] at e
  refine Z.ext ?_ (Subtype.ext (UQuat.ext ?_))
  · have : a.t / 2 = b.t / 2 := Real.exp_injective e
    linarith
  · unfold Z.mark at h
    rw [e] at h
    exact smul_right_injective _ b.rho_ne h

open HeckeWeil.AR

variable {D : Type*} [RankLat D]

structure Matches (L U : Label D Phase) (c : ℍ) (p : ℝ) : Prop where
  norm (h : 0 < total D) : ‖c‖^2 = p
  map (g : Phase) (h : g.mark = c) : L.map (· * g) = U

theorem Prices.matches
    {y x z : Axis} {p : ℝ} {c : ℍ} {H : QPair}
    {K : Set Phase → Set Phase → QPair} (k : Prices y x z K)
    {L U : Label D Phase} (comm : L.Comm U)
    (d : Dominates K x z (L.pair U).mass H) (hp : H.Pos)
    (m : Mixed x z p c H) :
    Matches L U c p := by
  have ae := (k.ae_zero d hp).mono fun _ => m.matching hp
  constructor
  · intro h
    have hn : (L.pair U).mass ≠ 0 := by
      apply Measure.measure_univ_ne_zero.mp
      rw [Label.mass_univ]
      exact (ENNReal.ofReal_pos.mpr h).ne'
    have := ae_neBot.mpr hn
    obtain ⟨_,_,norm⟩ := ae.exists
    exact norm
  · intro g hg
    suffices eq : ((L.pair U).map Prod.fst).map (· * g) = (L.pair U).map Prod.snd by
      rwa [comm.fst, comm.snd] at eq
    rw [Label.map_map _ (by fun_prop) measurable_fst]
    refine Label.map_congr _ ((by fun_prop : Measurable (fun p : Phase × Phase =>
      p.1 * g))).aemeasurable ?_
    filter_upwards [ae] with q h
    apply mark_injective
    rw [Z.mark_mul, hg, h.1]

abbrev Spin := ↥(⊤ : PhaseGroup)

theorem mark_log {p : ℝ} (hp : 0 < p) (g : Spin) :
    (Z.mk (Real.log p) g).mark = Real.sqrt p • (g : ℍ) := by
  rw [Z.mark, Z.rho, Z.t_mk, Z.g_mk, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, mul_one_div]

theorem exists_spin {p : ℝ} (hp : 0 < p) {c : ℍ} (hc : ‖c‖^2 = p) :
    ∃ g : Spin, (Z.mk (Real.log p) g).mark = c := by
  have hn : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have h : ‖(Real.sqrt p)⁻¹ • c‖ = 1 := by
    have ht : Real.sqrt p = ‖c‖ := by rw [← hc, Real.sqrt_sq (norm_nonneg _)]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← ht, inv_mul_cancel₀ hn]
  refine ⟨⟨UQuat.mk _ h, trivial⟩, ?_⟩
  rw [mark_log hp]
  exact smul_inv_smul₀ hn c

end OAI.NumberTheory.BSD.C07.Local
