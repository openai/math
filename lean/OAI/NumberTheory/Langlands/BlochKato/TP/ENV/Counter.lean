module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Cushion
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Axle

/-!
# Quantitative cartwheels of lattice matrices

We bound both lever fees by a constant times the effective radius and exponent.
We also use that both levers are monic on guarded single-pin caps when slots are
radially regular.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Studio Local Fabric DC BKF Function

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

namespace Shader

open ArithmeticGeometry.Langlands

variable (S : Shader p I)

def budget : ℝ := (S.n + (S.w : ℝ)) * ((p : ℝ)^2 / (p - 1))

private theorem pm_pos : 0 < (p : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem budget_nonneg : 0 ≤ S.budget := by
  have h : 0 < (p : ℝ) - 1 := pm_pos
  exact mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) h.le)

private theorem fast (A C : ℝ) {z : ℝ} {n : ℕ} {f : Light p}
    (hn : (n : ℝ) ≤ S.n + (S.w : ℝ)) (hcut : n ≠ 0 → z ≤ S.radius A C)
    (hf : ∀ r : Ray p, Depth p (Light.red f r) (n * (hz p (ix p z r) / (p - 1)))) :
    Light.Fast f (S.budget * S.radius A C) := by
  have nn := mul_nonneg S.budget_nonneg (S.radius_nonneg A C)
  refine ⟨nn, fun r => (hf r).ne_zero, fun r => ?_⟩
  apply le_trans (mul_le_of_le_one_left (tv_nonneg _) r.h_le_one)
  rw [tv_eq (hf r)]
  rcases eq_or_ne n 0 with rfl|h
  · simpa using nn
  rw [budget, mul_assoc, div_mul_eq_mul_div]
  have hp : 0 < (p : ℝ) - 1 := pm_pos
  apply mul_le_mul_of_nonneg_right hn (div_nonneg
    (mul_nonneg (sq_nonneg _) (S.radius_nonneg ..)) hp.le) |>.trans' ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  exact div_le_div_of_nonneg_right ((ix_hz r z).trans
    (mul_le_mul_of_nonneg_left (max_le (hcut h) (S.radius_nonneg ..)) (sq_nonneg _))) hp.le

theorem fast_Q (A C) : Light.Fast (S.Q C) (S.budget * S.radius A C) :=
  fast S A C (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (fun h => by rw [radius, ite_eq_right h]; exact le_max_right ..) (S.depth_red_Q C)

theorem Good.fast_B {S : Shader p I} (g : S.Good) (A C) :
    Light.Fast (S.B A) (S.budget * S.radius A C) :=
  fast S A C (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (fun h => by
      rw [radius, ite_eq_right (mt g.w_idle h)]
      exact (le_max_right ..).trans (le_max_left ..))
    (S.depth_red_B A)

end Shader

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}

structure Counter (S : Shader p I) (ρ : AbsGal ℚ →* Matrix I I ℤ_[p])
    (_g : Gleam p X (tack K)) : Prop where
  good : S.Good
  cont : Continuous ρ
  flat : X.Flat p

namespace Counter

variable {S : Shader p I} {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  {g : Gleam p X (tack K)}
  (c : Counter S ρ g) {x : ℕ} {A C : ℝ} {m : ℕ} {L : Set (Paint K)} {d : Paint K}

local notation "e" => timer p (tack K x)
local notation "s" => Fabric.powSpokes (X.F m) I
local notation "cold" => Lit.capOne (Gleam.lit g m x)

include c

omit c in
theorem inv (σ) : ρ σ * ρ σ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

private theorem kill (x m L d) :
    (p : End ((X.F m).cap [timer p (tack K x)] L d)) ^ m = 0 :=
  c.flat.cap_kills (RingHom.id _)

theorem red_inj (h : (X.F m).RadReg e L)
    {f : Light p} (k : ∀ r, Light.red f r ≠ 0) (d) :
    Injective (cold L d f).f :=
  ((g.clock m).speed x).red_injective (S := []) (fun _ _ => h) _ k (c.kill x m L d)

theorem Q_inj (h : (X.F m).RadReg e L) (C d) :
    Injective (cold L d (S.Q C)).f :=
  c.red_inj h (S.red_Q_ne_zero C) d

theorem B_inj (h : (X.F m).RadReg e L) (A d) :
    Injective (cold L d (S.B A)).f :=
  c.red_inj h (S.red_B_ne_zero A) d

theorem steep_inj (h : (X.F m).RadReg e L) (A d) :
    Injective (glide (cold L d) (S.steep ρ A m)) :=
  c.good.glide_steep_inj c.cont inv (c.flat.cap_kills _) (c.B_inj h _ _)

theorem rollP_inj (h : (X.F m).RadReg e L) (A d) :
    Injective ((S.rollP ρ g x A m).cap L d).f := by
  intro y z hz
  apply ((s).capCol_bij [e] L d).1
  apply c.steep_inj h A d
  let g₀ := (X.F m).capGuard_one e L
  exact (S.rollP_extend _ _ _ _ _ g₀ d y).symm.trans
    ((congrArg ((s).capCol [e] L d) hz).trans (S.rollP_extend _ _ _ _ _ g₀ d z))

theorem rollQ_inj (h : (X.F m).RadReg e L) (C d) :
    Injective ((S.rollQ g x C m).cap L d).f := by
  intro y z hz
  apply ((s).capCol_bij [e] L d).1
  apply across_inj _ (c.Q_inj h C d)
  let g₀ := (X.F m).capGuard_one e L
  exact (S.rollQ_extend _ _ _ _ g₀ d y).symm.trans
    ((congrArg ((s).capCol [e] L d) hz).trans (S.rollQ_extend _ _ _ _ g₀ d z))

variable {t : Paint K}

theorem cover_fast (h : (X.F m).RadReg e L)
    {b : ℝ} {f : Light p} (fast : Light.Fast f b) (i : d ≤ t)
    (k : d + e (m*b) ≤ t) (z) :
    ∃ y, (cold L t f).f y = ((X.F m).capUp [e] L i).f z := by
  apply ((g.clock m).speed x).fast_image (S := []) (fun _ _ => h) _ fast (c.kill ..)
  rw [capRes_up]
  exact ((X.F m).guard_mem (Set.mem_insert ..) (map_nonneg e
    (mul_nonneg (Nat.cast_nonneg m) fast.nonneg))).cap_zero _ _ k _

variable {u : ℝ}

theorem B_div (h : (X.F m).RadReg e L)
    (large : S.budget ≤ u) (i : d ≤ t) (k : d + e (S.cost u A C m) ≤ t) :
    ∃ f, (cold L t (S.B A)).comp f = (X.F m).capUp [e] L i := by
  have b := (c.good.fast_B A C).mono (mul_le_mul_of_nonneg_right large (S.radius_nonneg A C))
  rw [Shader.cost, mul_comm _ (m : ℝ)] at k
  obtain ⟨f,hf⟩ := lift_dc _ _ (c.B_inj h A t) (c.cover_fast h b i k)
  exact ⟨f, Hom.ext_apply hf⟩

theorem rollP_cover (h : (X.F m).RadReg e L)
    (large : S.budget ≤ u) (i : d ≤ t) (k : d + e (S.cost u A C m) ≤ t) (z) :
    ∃ y, ((S.rollP ρ g x A m).cap L t).f y =
      (((X.F m).pow I).capUp [e] L i).f z := by
  obtain ⟨f,hf⟩ := c.B_div h large i k
  let g₀ := (X.F m).capGuard_one e L
  let w := across f ((s).capCol [e] L d z)
  obtain ⟨y,hy⟩ := ((s).capCol_bij [e] L t).2 (glide (cold L t) (S.descent ρ A m) w)
  refine ⟨y, ((s).capCol_bij [e] L t).1 ?_⟩
  rw [(s).capCol_up]
  refine (S.rollP_extend ρ g x A m g₀ t y).trans ?_
  change glide (cold L t) _ _ = _
  rw [hy, c.good.glide_steep_descent c.cont inv (c.flat.cap_kills _)]
  rw [← hf, across_comp]

theorem rollQ_cover (h : (X.F m).RadReg e L)
    (large : S.budget ≤ u) (i : d ≤ t) (k : d + e (S.cost u A C m) ≤ t) (z) :
    ∃ y, ((S.rollQ g x C m).cap L t).f y =
      (((X.F m).pow I).capUp [e] L i).f z := by
  have b := (S.fast_Q A C).mono (mul_le_mul_of_nonneg_right large (S.radius_nonneg A C))
  rw [Shader.cost, mul_comm _ (m : ℝ)] at k
  let g₀ := (X.F m).capGuard_one e L
  choose w hw using fun j => c.cover_fast h b i k ((s).capCol [e] L d z j)
  obtain ⟨y,hy⟩ := ((s).capCol_bij [e] L t).2 w
  refine ⟨y, ((s).capCol_bij [e] L t).1 ?_⟩
  rw [(s).capCol_up]
  refine (S.rollQ_extend g x C m g₀ t y).trans ?_
  rw [hy]
  exact funext hw

theorem leverP (large : S.budget ≤ u) (x A C) :
    (S.rollP ρ g x A).Lever (S.cost u A C) where
  ok := S.rollP_OK ρ g x A c.cont c.flat
  level _ := {
    nonneg := mul_nonneg (mul_nonneg (S.budget_nonneg.trans large) (S.radius_nonneg ..))
      (Nat.cast_nonneg _)
    inj := c.rollP_inj (radReg_empty _ _) A
    cover _ := c.rollP_cover (radReg_empty _ _) large _ le_rfl
  }

theorem leverQ (large : S.budget ≤ u) (x A C) :
    (S.rollQ g x C).Lever (S.cost u A C) where
  ok := S.rollQ_OK g x C c.flat
  level _ := {
    nonneg := mul_nonneg (mul_nonneg (S.budget_nonneg.trans large) (S.radius_nonneg ..))
      (Nat.cast_nonneg _)
    inj := c.rollQ_inj (radReg_empty _ _) C
    cover _ := c.rollQ_cover (radReg_empty _ _) large _ le_rfl
  }

end Counter
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
