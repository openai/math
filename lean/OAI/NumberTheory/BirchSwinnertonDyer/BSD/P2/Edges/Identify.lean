module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification.Bounds.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.CoreDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Mixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Affine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Boost.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GoodAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory

namespace BSD.P2.Edges

open Amplification

variable {p : Profile}

private theorem nu_limit (hp : p.Compact)
    {p' : ℕ → Profile} (hs : ∃ R, ∀ n z, p' n z ≠ 0 → |z.t| ≤ R)
    (hm : Tendsto (fun n => |p' n - p|.mu) atTop (𝓝 0)) :
    Tendsto (fun n => (p' n).nu) atTop (𝓝 p.nu) := by
  obtain ⟨L,hL⟩ := hp
  obtain ⟨R,hR⟩ := hs
  have h := hm.const_mul (Real.exp (max R L))
  rw [mul_zero] at h
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro n
  rw [Real.dist_eq, ← Profile.nu_sub]
  refine (Profile.abs_nu_le _).trans (Profile.nu_le_of_support (abs_nonneg _) ?_)
  intro z hz
  by_cases e : p z = 0
  · exact ((le_abs_self _).trans (hR n z (by simpa [e] using hz))).trans (le_max_left ..)
  · exact ((le_abs_self _).trans (hL z e)).trans (le_max_right ..)

open SharedCat

variable {A : H.Arith}

/-- The affine law with excess `e`, and accompanying results. -/
structure Formula (T : Tape A) (p : Profile) (e : ℝ) : Prop where
  rational {w : ℝ} : H.Rational (T.kernel w p)
  cost {w : ℝ} (hw : p.mu < w) :
    -H.cutDeg (T.kernel w p) = (w - p.mu) * p.nu + e
  lower {a w : ℝ} (ha : p.nu ≤ a) (hw : p.mu ≤ w) :
    (a - p.nu) * (w - p.mu) - e ≤ size (T.diag a w p)
  upper {a w : ℝ} :
    size (T.diag a w p) ≤ (a - p.nu)⁺ * (w - p.mu)⁺
  left {w : ℝ} (hw : p.mu < w) :
    Tendsto (fun a => (a - p.nu) * (w - p.mu) - size (T.diag a w p)) atTop (𝓝 e)
  right {a : ℝ} (ha : p.nu < a) :
    Tendsto (fun w => (a - p.nu) * (w - p.mu) - size (T.diag a w p)) atTop (𝓝 e)

open Opp

variable [H.Shifts A] [H.Good A] (T : Tape A) [T.Good]

/-- Existence of an energy function giving the kernel excess, with
all the bounds needed by amplification. -/
theorem exists_bounds (F : Level) :
    ∃ E, Bounds F {l | F.Unram l} E ∧ ∀ p : Profile, p.Phase F → Formula T p (E p) := by
  have := H.Good.frameCompat A
  have := H.FrameCompat.tensorSlope A
  let r : Nat.Primes := ⟨2,Nat.prime_two⟩
  let S := stage T F r
  have : S.Local := local_of_compare T F r (Opp.compare T F r)
  obtain ⟨_⟩ : Nonempty (Gigs A) :=
    Boost.gigs ⟨fun a _ => S.T a, fun a ha => by
      rw [← dim_mass,Stage.dim_T,posPart_of_nonneg ha.le]⟩
  have := S.affine
  change ∃ E, Bounds S.F {l | S.F.Unram l} E ∧
    ∀ p : Profile, p.Phase S.F → Formula T p (E p)
  have law (p : Profile) (hp : p.Phase S.F) : Formula T p (S.E p) := by
    have diag (a b) : size (T.diag a b p) = cod (S.tri a b p) := (cod_pr (S.tri a b p)).symm
    exact {
      rational := S.rat_slot _ hp
      cost hw := S.cost_slot hp hw
      lower ha hw := by rw [diag]; exact S.cod_tri_lower hp ha hw
      upper {_ _} := by rw [diag]; exact S.cod_tri_le hp ..
      left hw := by simpa only [diag] using S.tendsto_phi_left hp hw
      right ha := by simpa only [diag] using S.tendsto_phi_right hp ha
    }
  refine ⟨S.E, ?_, law⟩
  exact {
    cofinite := S.F.eventually_unram
    nonneg := S.E_nonneg
    scale hp hc := S.E_scale hp hc
    timeShift hp _ := S.E_U hp _
    transpose := S.E_transpose
    lsc hp hq hs ht _ hr := (S.E_lsc hp (Eventually.of_forall hq)
      ht (nu_limit hp.compact hs ht) hr).mono fun _ h => h.le
    restrict hf hg hk := Stage.restriction hf hg hk
    toSavings := T.savings (fun hp => {
      nonneg := hp.nonneg
      rational _ := (law _ hp).rational
      affine := (law _ hp).cost
    })
  }

theorem formula (hp : 0 ≤ p) (hc : p.Compact) (hb : p.BV) : Formula T p p.energy := by
  obtain ⟨F,hF⟩ := p.level
  have h : p.Phase F := ⟨hp,hc,hF,hb⟩
  obtain ⟨E,b,law⟩ := exists_bounds T F
  rw [← b.eq_energy h]
  exact law p h

end BSD.P2.Edges

end OAI.NumberTheory.BirchSwinnertonDyer
