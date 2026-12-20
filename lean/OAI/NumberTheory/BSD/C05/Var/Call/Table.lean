module

public import OAI.NumberTheory.BSD.C05.Var.Call.Game

/-!
# Tables for the near-zero shear game

Admissibility and rescaling of the spectator parameters.
Table validity and sequences with controlled limits.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
open Filter hiding map_inf map_sup map_bot
open scoped Matrix Topology

namespace OAI.NumberTheory.BSD.C05.Variation

open Paints

variable {P : Paint}

open Tick Canvas

namespace Game

variable {C : Canvas P} (G : Game C) {i : P.I}

/-! ### Small parameters -/

lemma solve_bound {X : P.Swatch} (hX : P.PD X) {x : P.axis i → ℝ} (hx : P.probe i x ≤ X) :
    ∃ z, (X i).mat *ᵥ z = x ∧ z ⬝ᵥ ((X i).mat *ᵥ z) ≤ 1 := by
  classical
  obtain ⟨z,hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    (Herm.pd_iff.mp (hX i)).isUnit x
  refine ⟨z,hz,?_⟩
  have h := P.le_iff_probe.mp hx i z
  simp only [Paint.probe_dot, Paint.probe_self, Herm.quad_eq, star_trivial, hz,
    Herm.mat_outer, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul,
    smul_eq_mul, dotProduct_comm x z] at h
  rw [hz]
  nlinarith only [h]

lemma continuous_probe : Continuous (P.probe i) :=
  (P.ink i).continuous_of_finiteDimensional.comp Herm.continuous_outer

lemma jump_lim {α : Type*} {l : Filter α} {p : α → Param P i} {p₀}
    (hp : Tendsto p l (𝓝 p₀)) (h : 0 < p₀.2) :
    Tendsto (fun t => jump (p t)) l (𝓝 (jump p₀)) :=
  (hp.snd_nhds.inv₀ h.ne').smul ((continuous_probe.tendsto _).comp hp.fst_nhds)

lemma jump_dot {p : Param P i} (h : 0 < p.2) (m : P.Swatch) :
    p.2 * (jump p ⬝ₘ m) = P.probe i p.1 ⬝ₘ m := by
  rw [jump, Paint.dot_smul_left, mul_inv_cancel_left₀ h.ne']

def plus (p : Param P i) := G.D + jump p

structure Good (p : Param P i) : Prop where
  pos : 0 < p.2
  half : p.2 < 1/2
  pd_sub : P.PD (G.D - jump p)
  probe : P.probe i (p.2⁻¹ • p.1) ≤ G.D

lemma good_near : {p | G.Good p} ∈ 𝓝 ((0,1/4) : Param P i) := by
  have hl := tendsto_id (x := 𝓝 ((0,1/4) : Param P i))
  have hs : Tendsto (fun p => p.2) (𝓝 ((0,1/4) : Param P i)) (𝓝 (1/4 : ℝ)) :=
    hl.snd_nhds
  have hj := (jump_lim hl (by norm_num)).const_sub G.D
  have hv := (continuous_probe.tendsto _).comp ((hs.inv₀ (by norm_num)).smul hl.fst_nhds)
  have hp := hv.const_sub G.D
  simp only [jump, smul_zero, Paint.probe_zero, sub_zero] at hp hj
  filter_upwards [hs.eventually (Ioo_mem_nhds (show (0:ℝ) < 1/4 by norm_num)
      (show (1:ℝ)/4 < 1/2 by norm_num)),
    hj.eventually G.pd.eventually, hp.eventually G.pd.eventually] with p h h₁ h₂
  exact ⟨h.1,h.2,h₁,sub_nonneg.mp h₂.nonneg⟩

/-! ### Scale the parameters by √s. Shear computes an advance. -/

def scale (τ : Tick) (p : Param P i) : Param P i :=
  (Real.sqrt τ.s • p.1, p.2)

lemma jump_scale (τ) (p : Param P i) : jump (scale τ p) = τ.s • jump p := by
  simp only [jump, scale, Paint.probe_smul, Real.sq_sqrt τ.pos.le]
  exact smul_comm ..

lemma plus_scale (τ) (p : Param P i) :
    τ.s • G.D + jump (scale τ p) = τ.s • G.plus p := by
  rw [jump_scale, plus, smul_add]

def drive (b : P.axis i → ℝ) := (G.D i).mat *ᵥ b

def cost (b : P.axis i → ℝ) := b ⬝ᵥ G.drive b

/-- The step direction of the parameter shift under scaled shear. -/
def step (b : P.axis i → ℝ) (τ : Tick) : Param P i := (-G.drive b, τ.s * G.cost b)

lemma step_lim (b : P.axis i → ℝ) : G.step b ⇝ (-G.drive b, 0) := by
  unfold step
  simpa using (tconst (-G.drive b)).prodMk_nhds (s_lim.mul_const (G.cost b))

def advance (b : P.axis i → ℝ) (τ : Tick) (p : Param P i) : Param P i :=
  p + τ.s • G.step b τ

lemma advance_fst (b τ) (p : Param P i) :
    (G.advance b τ p).1 = p.1 - τ.s • G.drive b := by simp [advance, step, sub_eq_add_neg]

lemma advance_snd (b τ) (p : Param P i) :
    (G.advance b τ p).2 = p.2 + τ.s^2 * G.cost b := by simp [advance, step, sq, mul_assoc]

lemma advance_zero (τ) (p : Param P i) : G.advance 0 τ p = p := by
  apply Prod.ext
  · simp [advance_fst, drive]
  · simp [advance_snd, cost]

lemma shear_scale (τ) (p : Param P i) (b) :
    shear (scale τ p) (τ.s • G.D) (Real.sqrt τ.s • b) = scale τ (G.advance b τ p) := by
  apply Prod.ext
  · simp only [shear, scale, Pi.smul_apply, Herm.mat_smul, advance_fst, smul_sub, drive]
    rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
  · simp only [shear, scale, Pi.smul_apply, Herm.mat_smul, advance_snd, cost, drive]
    rw [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt τ.pos.le, ← mul_assoc, sq]

variable {G}

namespace Good

variable {p : Param P i}

lemma jump_nn (h : G.Good p) : 0 ≤ jump p :=
  P.smul_nonneg (inv_pos.mpr h.pos).le (P.probe_nonneg _ _)

lemma pd (h : G.Good p) : P.PD (G.plus p) := G.pd.add_nonneg h.jump_nn

lemma room (h : G.Good p) {τ : Tick} (h₀ : C.Small (τ.s • jump p))
    (h₁ : C.Small (τ.s • G.D)) (h₂ : C.Small (τ.s • G.plus p)) :
    C.Room (scale τ p) (τ.s • G.D) := by
  have hb := h.half.le.trans (show (1:ℝ)/2 ≤ 3/4 by norm_num)
  refine ⟨C.small_zero.fits (by rwa [zero_add, jump_scale]) h.pos hb,
    h₁.fits (by rwa [plus_scale]) h.pos hb, ?_⟩
  rw [plus_scale]
  have hv : P.probe i (p.2⁻¹ • (scale τ p).1) ≤ τ.s • G.plus p := by
    change P.probe i (p.2⁻¹ • Real.sqrt τ.s • p.1) ≤ _
    rw [smul_comm, Paint.probe_smul, Real.sq_sqrt τ.pos.le]
    exact P.smul_mono_right τ.pos.le (h.probe.trans (le_add_of_nonneg_right h.jump_nn))
  obtain ⟨z,hz,hb⟩ := solve_bound (h.pd.smul τ.pos) hv
  have hinv := one_div_lt_one_div_of_lt h.pos h.half
  norm_num [one_div] at hinv
  refine ⟨z,hz,?_⟩
  change 1 < p.2⁻¹ - _
  linarith only [hinv,hb]

end Good

/-! ### Parameter paths -/

structure Track (G : Game C) (K : Tick → Set (Param P i)) (p : Tick → Param P i)
    (p₀ : Param P i) : Prop where
  mem : ∀ᶠ τ in ν, p τ ∈ K τ
  lim : p ⇝ p₀
  good : G.Good p₀
  ev : ∀ᶠ τ in ν, G.Good (p τ)

variable {R : Rail} {K : Tick → Set (Param P i)} {p : Tick → Param P i} {p₀ : Param P i}

namespace Track

lemma pos (h : G.Track K p p₀) : ∀ᶠ τ in ν, 0 ≤ (p τ).2 :=
  h.ev.mono fun _ h => h.pos.le

lemma dir₀ (h : G.Track K p p₀) : Dir (fun τ => jump (p τ)) (jump p₀) :=
  ⟨jump_lim h.lim h.good.pos,h.ev.mono fun _ h => h.jump_nn⟩

lemma dir₁ (h : G.Track K p p₀) : Dir (fun τ => G.plus (p τ)) (G.plus p₀) :=
  ⟨h.dir₀.lim.const_add _,h.ev.mono fun _ h => h.pd.nonneg⟩

lemma room (h : G.Track K p p₀) : ∀ᶠ τ in ν, C.Room (scale τ (p τ)) (τ.s • G.D) := by
  filter_upwards [h.ev, h.dir₀.small C, G.dir.small C, h.dir₁.small C] with τ g h₀ h₁ h₂
  exact g.room h₀ h₁ h₂

end Track

structure Playable (G : Game C) (K : Tick → Set (Param P i)) : Prop where
  finite (τ) : (K τ).Finite
  track {p : Tick → Param P i} : (∀ᶠ τ in ν, p τ ∈ K τ) → ∃ p₀, G.Track K p p₀

lemma playable {S : Set (Param P i)} (hc : IsCompact S) (hg : S ⊆ {p | G.Good p})
    (h : ∀ τ, (K τ).Finite) (hsub : ∀ τ, K τ ⊆ S) : G.Playable K := by
  refine ⟨h, fun {p} hp => ?_⟩
  have hs := hp.mono fun τ h => hsub τ h
  obtain ⟨p₀,h₀,hl⟩ := has_lim hc hs
  exact ⟨p₀,hp,hl,hg h₀,hs.mono fun _ h => hg h⟩

lemma Playable.of_lim (h : G.Playable K) (hp : ∀ᶠ τ in ν, p τ ∈ K τ) (hl : p ⇝ p₀) :
    G.Track K p p₀ := by
  obtain ⟨p',hp'⟩ := h.track hp
  exact tendsto_nhds_unique hp'.lim hl ▸ hp'

lemma Playable.room (h : G.Playable K) :
    ∀ᶠ τ in ν, ∀ q ∈ scale τ '' K τ, C.Room q (τ.s • G.D) := by
  have hr : ∀ᶠ τ in ν, ∀ p ∈ K τ, C.Room (scale τ p) (τ.s • G.D) := by
    apply ev_all
    intro p hp
    obtain ⟨p₀,h₀⟩ := h.track hp
    exact h₀.room
  exact hr.mono fun τ ht => by rintro _ ⟨p,hp,rfl⟩; exact ht p hp

/-! ### Finite tables -/

namespace Strategy

variable (σ : G.Strategy R)

def cuts (τ : Tick) : Set C.Cut :=
  {⊤} ∪ Set.range (G.gift τ) ∪ σ.u τ '' Set.Iic τ.n ∪
    Set.image2 (fun j i => σ.u τ j ⊓ G.gift τ i) (Set.Iic τ.n) Set.univ

lemma finite_cuts (τ) : (σ.cuts τ).Finite := by
  unfold cuts
  exact ((((Set.finite_singleton _).union (Set.finite_range _)).union
    ((Set.finite_Iic _).image _)).union ((Set.finite_Iic _).image2 _ Set.finite_univ))

lemma top_cuts (τ) : ⊤ ∈ σ.cuts τ := .inl (.inl (.inl rfl))

lemma gift_cuts (τ i) : G.gift τ i ∈ σ.cuts τ := .inl (.inl (.inr ⟨i,rfl⟩))

lemma u_cuts {τ : Tick} {j} (h : j ≤ τ.n) : σ.u τ j ∈ σ.cuts τ :=
  .inl (.inr ⟨j,h,rfl⟩)

lemma meet_cuts {τ : Tick} {j} (h : j ≤ τ.n) (i) :
    σ.u τ j ⊓ G.gift τ i ∈ σ.cuts τ := .inr ⟨j,h,i,trivial,rfl⟩

end Strategy

/-- Tables extracted by Tilt at scaled parameters. -/
structure Table (σ : G.Strategy R) (K : Tick → Set (Param P i)) where
  start : Tick → Param P i → C.Cut → ℝ
  finish : Tick → Param P i → C.Cut → ℝ
  spec : ∀ᶠ τ in ν, C.TiltSpec (τ.s • G.D) (scale τ '' K τ) (σ.cuts τ) (start τ) (finish τ)

lemma Playable.table (h : G.Playable K) (σ : G.Strategy R) : Nonempty (Table σ K) := by
  have he : ∀ᶠ τ in ν, ∃ m₀ m₁, C.TiltSpec (τ.s • G.D) (scale τ '' K τ)
      (σ.cuts τ) m₀ m₁ := by
    filter_upwards [h.room, G.dir.small C] with τ hr hs
    exact G.tilt hs.dom ((h.finite τ).image _) (σ.finite_cuts τ) (σ.top_cuts τ) hr
  obtain ⟨m₀,h₀⟩ := ev_choose he
  obtain ⟨m₁,h₁⟩ := ev_choose h₀
  exact ⟨⟨m₀,m₁,h₁⟩⟩

namespace Table

variable {σ : G.Strategy R} (T : Table σ K)

abbrev Valid (τ : Tick) :=
  C.TiltSpec (τ.s • G.D) (scale τ '' K τ) (σ.cuts τ) (T.start τ) (T.finish τ)

/-- First-order gains in the start and finish tables. -/
def Δ₀ (τ : Tick) (p : Param P i) (U : C.Cut) :=
  (T.start τ (scale τ p) U - p.2 * len (C.cut U)) / τ.s

def Δ₁ (τ : Tick) (p : Param P i) (U : C.Cut) :=
  (T.finish τ (scale τ p) U - p.2 * G.mass τ U) / τ.s

section

variable {τ : Tick} (h : T.Valid τ) {z : Param P i} (hz : z ∈ K τ)
include h hz

lemma floor₀ {U} (hu : U ∈ σ.cuts τ) :
    z.2 * C.dq τ (jump z) U ≤ T.Δ₀ τ z U := by
  rw [dq, Δ₀, ← mul_div_assoc, mul_sub]
  refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) τ.pos.le
  rw [← jump_scale]
  exact h.lower₀ ⟨z,hz,rfl⟩ hu

lemma floor₁ {U} (hu : U ∈ σ.cuts τ) :
    z.2 * (C.dq τ (G.plus z) U - G.d τ U) ≤ T.Δ₁ τ z U := by
  rw [d, dq, dq, ← sub_div, sub_sub_sub_cancel_right, Δ₁, ← mul_div_assoc, mul_sub]
  refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) τ.pos.le
  rw [← plus_scale]
  exact h.lower₁ ⟨z,hz,rfl⟩ hu

lemma ceiling {U} (hu : U ∈ σ.cuts τ) :
    ∃ V, C.cut V = C.cut U ∧ T.Δ₁ τ z U ≤ z.2 * (C.dq τ (G.plus z) V - G.d τ U) := by
  obtain ⟨V,hv,hb⟩ := h.reverse ⟨z,hz,rfl⟩ hu
  refine ⟨V,hv,?_⟩
  rw [d, dq, dq, hv, ← sub_div, sub_sub_sub_cancel_right, Δ₁, ← mul_div_assoc, mul_sub]
  rw [plus_scale] at hb
  exact div_le_div_of_nonneg_right (sub_le_sub_right hb _) τ.pos.le

lemma exact₀ :
    T.Δ₀ τ z ⊤ = z.2 * (C.r (τ.s • jump z) ⊤ - C.r 0 ⊤) / τ.s := by
  rw [Δ₀, len_cut, h.top₀ ⟨z,hz,rfl⟩, jump_scale, mul_sub]
  rfl

lemma exact₁ :
    T.Δ₁ τ z ⊤ = z.2 * (C.r (τ.s • G.plus z) ⊤ - C.r (τ.s • G.D) ⊤) / τ.s := by
  rw [Δ₁, h.top₁ ⟨z,hz,rfl⟩, plus_scale, mul_sub]
  rfl

end

/-! ### Asymptotics of the tables along tracks -/

variable (hp : G.Track K p p₀)
include hp

lemma ceiling_path {U : Tick → C.Cut} (hu : ∀ᶠ τ in ν, U τ ∈ σ.cuts τ) :
    ∃ V : Tick → C.Cut, ((fun τ => C.cut (V τ)) =ᶠ[ν] (fun τ => C.cut (U τ))) ∧
      ∀ᶠ τ in ν, T.Δ₁ τ (p τ) (U τ) ≤ (p τ).2 *
        (C.dq τ (G.plus (p τ)) (V τ) - G.d τ (U τ)) := by
  simp only [EventuallyEq, ← eventually_and]
  exact ev_choose ((hu.and (hp.mem.and T.spec)).mono fun τ ⟨h,hz,hτ⟩ => T.ceiling hτ hz h)

lemma scaled_ub {U : Tick → C.Cut} (hu : ∀ᶠ τ in ν, U τ ∈ σ.cuts τ) (ht : G.Tame U)
    {w : Tick → ℝ} (hw : w ⇝ 0) (hw₀ : ∀ᶠ τ in ν, 0 ≤ w τ) :
    UB (fun τ => w τ * T.Δ₁ τ (p τ) (U τ)) 0 := by
  obtain ⟨V,_,hv⟩ := T.ceiling_path hp hu
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb⟩ := C.dq_bdd hp.dir₁ V
  have hb' : UB (fun τ => C.dq τ (G.plus (p τ)) (V τ)) b := (UB.const b).mono hb
  have hc : UB (fun τ => T.Δ₁ τ (p τ) (U τ)) (p₀.2 * (b-a)) :=
    ((hb'.sub ha).mul hp.lim.snd_nhds hp.pos).mono hv
  simpa only [zero_mul] using hc.mul hw hw₀

lemma gift_lb (j) : UB (fun τ => -T.Δ₁ τ (p τ) (G.gift τ j)) (-(P.probe i p₀.1 ⬝ₘ G.m j)) := by
  have h := (hp.lim.snd_nhds.mul
    ((G.gift_dq_lim hp.dir₁ hp.good.pd j).sub (G.gift_d_lim j))).neg
  rw [← Paint.dot_sub_left, plus, add_sub_cancel_left, jump_dot hp.good.pos] at h
  refine (UB.of_lim h).mono ?_
  filter_upwards [hp.mem, T.spec] with τ hz hτ
  exact neg_le_neg (T.floor₁ hτ hz (σ.gift_cuts ..))

variable {t : ℝ} {j : Tick → ℕ}
  (hj : ∀ᶠ τ in ν, j τ ≤ τ.n) (ht : (fun τ => R.t τ (j τ)) ⇝ t)
include hj ht

/-- Bounding the finish-table gain by a call increment. -/
lemma flow_ub :
    UB (fun τ => T.Δ₁ τ (p τ) (σ.u τ (j τ))) (p₀.2 * (G.H (G.plus p₀) t - G.H G.D t)) := by
  obtain ⟨V,hv,hce⟩ := T.ceiling_path hp (hj.mono fun τ h => σ.u_cuts h)
  have h := (G.dq_award_ub hp.dir₁ hp.good.pd t V).sub (σ.converges ht).1
  refine (h.mul hp.lim.snd_nhds hp.pos).mono ?_
  filter_upwards [hv, hce] with τ he hb
  rwa [he, add_sub_add_right_eq_sub]

variable {w : C.L} {m : P.Swatch}

/-- At an exposure, a sharper bound on finish-table gain. -/
lemma exposure_ub (he : G.Exposes t w m) :
    UB (fun τ => T.Δ₁ τ (p τ) (σ.u τ (j τ))) (P.probe i p₀.1 ⬝ₘ m) := by
  obtain ⟨V,hv,hce⟩ := T.ceiling_path hp (hj.mono fun τ h => σ.u_cuts h)
  obtain ⟨hw,hd⟩ := σ.exposure he ht
  have hw' : (fun τ => C.cut (V τ)) ⇝ w := hw.congr' hv.symm
  have h := ((he.dq_ub hp.dir₁ hp.good.pd hw').sub hd).mul hp.lim.snd_nhds hp.pos
  rw [← Paint.dot_sub_left, plus, add_sub_cancel_left, jump_dot hp.good.pos] at h
  exact h.mono hce

/-- The same quantity bounds start-table gain from below. -/
lemma exposure_lb (he : G.Exposes t w m) :
    UB (fun τ => -T.Δ₀ τ (p τ) (σ.u τ (j τ))) (-(P.probe i p₀.1 ⬝ₘ m)) := by
  obtain ⟨hw,hd⟩ := σ.exposure he ht
  have h := ((he.diff_ub hp.dir₀ G.dir hp.good.pd_sub (σ.tame ht) hw).sub hd).mul
    hp.lim.snd_nhds hp.pos
  rw [Paint.dot_sub_left, sub_sub_cancel_left, mul_neg, jump_dot hp.good.pos] at h
  refine h.mono ?_
  filter_upwards [T.spec, hp.mem, hj] with τ hτ hz hj
  rw [d, sub_sub_cancel_left, mul_neg]
  exact neg_le_neg (T.floor₀ hτ hz (σ.u_cuts hj))

end Table
end Game
end OAI.NumberTheory.BSD.C05.Variation
