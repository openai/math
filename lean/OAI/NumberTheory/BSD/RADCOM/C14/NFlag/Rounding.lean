module

public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Rounding
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Basic
public import OAI.NumberTheory.BSD.RADCOM.C14.Param

/-! # Finite rounding for centered normalized flags -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag

open C14 OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Real MeasureTheory ProbabilityTheory
open scoped NNReal

variable {C : Sheet} [C.Length] [C.Complete] {x y : C.NFlag}

/-- Finite rounding and then centering. -/
def rnd (g : Levels) (x : C.NFlag) : C.NFlag :=
  ⟨_, Rounding.rnd g x.val⟩

@[simp, wt] lemma host_rnd (g : Levels) (x : C.NFlag) : (x.rnd g).host = x.host := rfl

lemma mean_rnd (g : Levels) (h : 0 < x.host.rk) : (x.rnd g).mean = 0 :=
  Rounding.rnd_len (NC.rate_one h) g x.val

lemma simple_rnd (g : Levels) (x : C.NFlag) : (x.rnd g).Simple :=
  Rounding.rnd_simple g x.val

lemma cap_rnd (g : Levels) (h : 0 < x.host.rk)
    {r : ℝ} (hg : g.hi - g.lo ≤ r) : (x.rnd g).InCap (-r) r :=
  Rounding.rnd_cap (NC.rate_one h) g x.val hg

lemma cut_rnd (g : Levels) (x : C.NFlag) (t : ℝ) :
    (x.rnd g).cut t = ⊥ ∨ (x.rnd g).cut t = x.host.full ∨ ∃ u, (x.rnd g).cut t = x.cut u := by
  let P (a : NC x.host) := a.val = ⊥ ∨ a.val = x.host.full ∨ ∃ u, a.val = x.cut u
  change P (OAI.NumberTheory.HeckeWeil.AR.cut (Rounding.rnd g x.val) t)
  rw [Rounding.rnd, Rounding.center, OAI.NumberTheory.HeckeWeil.AR.cut_shift]
  refine (g.supports_round x.val).cases_cut (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ _
  intro i
  rw [g.cut_round]
  exact Or.inr (Or.inr ⟨_, rfl⟩)

lemma d₂_rnd (x : C.NFlag) (g : Levels) :
    x.d₂ (x.rnd g) = dist x.val (Rounding.rnd g x.val) := by
  rw [d₂, rnd, valAt_mk]

lemma gauss_mean {v : ℝ≥0} (hl : x.law = gaussianReal 0 v) : x.mean = 0 :=
  Rounding.gauss_len (x := x.val) hl

lemma exists_rnd (h : 0 < x.host.rk) (hx : x.mean = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Levels, x.d₂ (x.rnd g) < ε := by
  have ht := (tendsto_const_nhds (x := x.val)).dist (Levels.tendsto_round_approx x.val)
  rw [dist_self] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨Levels.approx n, ?_⟩
  rw [d₂_rnd]
  have he' := Rounding.center_dist (NC.rate_one h) x.val ((Levels.approx n).round x.val)
  rw [show Rounding.center x.val = x.val by unfold mean at hx; simp [Rounding.center, hx]] at he'
  exact he'.trans_lt hn

variable (p : Param)

lemma caps_exists :
    ∃ g : Levels, g.lo = -(p.L^2/4) ∧ g.hi = p.L^2/4 ∧ g.mesh ≤ 1/p.P^60000 := by
  obtain ⟨g,h₁,h₂,h₃,-⟩ := Levels.exists_uniform (a := -(p.L^2/4)) (b := p.L^2/4)
    (ε := 1/p.P^60000) (by money) (by money)
  exact ⟨g,h₁,h₂,h₃⟩

/-- Grid for rounding at outer scale. -/
def caps : Levels := (caps_exists p).choose

lemma caps_in (h : 0 < x.host.rk) :
    (x.rnd (caps p)).InCap (-(p.L^2/2)) (p.L^2/2) := by
  apply cap_rnd _ h
  rw [caps, (caps_exists p).choose_spec.1, (caps_exists p).choose_spec.2.1]
  linarith

lemma caps_error (h : 0 < x.host.rk)
    {v : ℝ≥0} (hl : x.law = gaussianReal 0 v) (hv : (v:ℝ) ≤ 400e6*p.L) :
    x.d₂ (x.rnd (caps p)) ≤ 1/p.P^50000 := by
  obtain ⟨hlow,hhigh,hm⟩ := (caps_exists p).choose_spec
  rw [d₂_rnd]
  refine (Rounding.rnd_error_exp (NC.rate_one h) _ (by positivity) hlow hhigh hl).trans ?_
  have ht : ((v:ℝ)/2 - p.L^2/4)/2 ≤ -(60000*p.L) := by
    have : 1e10 ≤ p.L := by money
    nlinarith
  have hz := Real.exp_le_exp.mpr ht
  have he : exp (-(60000*p.L)) = 1/p.P^60000 := by
    rw [Real.exp_neg, ← p.log_P,
      show (60000:ℝ) = ((60000:ℕ):ℝ) by norm_num,
      exp_nat_mul, exp_log p.P_pos, one_div]
  rw [he] at hz
  refine (add_le_add (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2)) hm).trans ?_
  money

lemma rnd_tiny (h : 0 < x.host.rk) (g : Levels)
    (hl : g.lo = -(1/2)) (hu : g.hi = 1/2) (hm : g.mesh ≤ 1e-27)
    {v : ℝ≥0} (hx : x.law = gaussianReal 0 v) (hv : (v:ℝ) ≤ 1e-16) :
    x.d₂ (x.rnd g) ≤ 1e-26 := by
  rw [d₂_rnd]
  exact Rounding.rnd_error_tiny (NC.rate_one h) g hl hu hm hx hv

lemma call_rnd (h : 0 < x.host.rk) (hxy : x.host = y.host) (g : Levels)
    {v : ℝ≥0} (hx : x.displ y = gaussianReal 0 v)
    {σ : ℝ} (hσ : 0 < σ) (hv : (v:ℝ) ≤ σ^2) (hd : x.d₂ y ≤ σ) (hm : g.mesh ≤ σ)
    {u : ℝ} (hu : 0 ≤ u) :
    (x.rnd g).call (y.rnd g) (16*σ*u) ≤ 16*σ * exp (-u) := by
  obtain ⟨A,x⟩ := x
  obtain ⟨B,y⟩ := y
  obtain rfl : A = B := hxy
  rw [displ, valAt_mk] at hx
  rw [d₂, valAt_mk] at hd
  rw [rnd, rnd, call, valAt_mk]
  exact Rounding.rnd_call_gaussian (NC.rate_one h) g x y hx hσ hv hd hm hu

end OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag
