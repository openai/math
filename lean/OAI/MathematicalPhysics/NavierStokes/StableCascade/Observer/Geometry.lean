module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Observer.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Estimates
import OAI.Analysis.AsymptoticField.Piola
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# The aperture setting for the observer

Working in our setting `Venue` of a controlled aperture motion:
combining and integrating the dynamics; wide testing of the
diffusion fields and kernel interactions.

`Admissible` closure will let us combine probes at a fine cluster
into a single probe with good dynamics, or add to a dot probe a multiple
of the nominal probe. `Evolves.advance` and `telescope` will let us
integrate dynamics in spite of the errors allowed even on arbitrarily
short steps.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Observer

open Analysis.AsymptoticField MaterialKernel Filter Set Metric
open Real (exp)
open scoped Matrix Matrix.Norms.Elementwise Topology
open scoped FastNormed FastCol FastMatrix

variable [Scale]

section Linear

variable {a : Aperture} {m : Motion} {x y : AsymptoticVector3} {M N C : ℝ} {γ c : 𝓡}
  {L R : 𝓡 → Probe} {tx : Prop}

/-! ## Recentering -/

lemma BallJet.move {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] {v : AsymptoticVector3 → E} {r}
    (h : BallJet x r v N) (hy : y ∈ closedBall x r) :
    BallJet y r v N := by
  constructor
  · exact h.pos
  · rw [← IsUltrametricDist.closedBall_eq_of_mem hy]
    exact h.reg
  · rw [← IsUltrametricDist.closedBall_eq_of_mem hy]
    exact h.jet

lemma Sol.move {v} (h : Sol a x v) (hy : y ∈ closedBall x (wide a)) :
    Sol a y v := by
  rw [Sol, ← IsUltrametricDist.closedBall_eq_of_mem hy]
  exact h

lemma Admissible.move (h : Admissible a m γ tx M y L) (hy : y ∈ closedBall x (fine a)) :
    Admissible a m γ tx M x L := by
  obtain ⟨B, h⟩ := h
  have hy' := closedBall_subset_closedBall fine_le_wide hy
  exact ⟨B, h.nonneg, fun hv => h.loc (hv.move hy), fun hu hv => h.bound (hu.move hy) (hv.move hy),
    fun hv hs => h.evolves (hv.move hy') (fun t => (hs t).move hy'), h.symm, fun t hu hv su sv =>
      h.source t (hu.move hy') (hv.move hy') (su.move hy') (sv.move hy')⟩

/-! ## Linear combinations -/

namespace Evolves

variable {s t f g : 𝓡 → AsymptoticVector3}

lemma add (hs : Evolves a m s f C) (ht : Evolves a m t g C) :
    Evolves a m (s + t) (f + g) C where
  ni := hs.ni.add ht.ni
  step hx hy small := by
    simp only [Pi.add_apply, add_sub_add_comm, smul_add]
    exact um_add (hs.step hx hy small) (ht.step hx hy small)

lemma smul (hs : Evolves a m s f M) (hm : ‖c‖ * M ≤ C) :
    Evolves a m (c • s) (c • f) C where
  ni := (NearlyInternalOn.const c).smul hs.ni
  step hx hy small := by
    simp only [Pi.smul_apply]
    rw [smul_comm _ c, ← smul_sub, ← smul_sub]
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (hs.step hx hy small) (norm_nonneg c)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hm vpos.le

end Evolves

namespace Admissible

lemma add (hL : Admissible a m γ tx C x L) (hR : Admissible a m γ tx C x R) :
    Admissible a m γ tx C x (L + R) := by
  obtain ⟨A, hL⟩ := hL
  obtain ⟨B, hR⟩ := hR
  exact ⟨A + B, {
    nonneg := hL.nonneg
    loc hv := um_add (hL.loc hv) (hR.loc hv)
    bound hu hv := um_add (hL.bound hu hv) (hR.bound hu hv)
    evolves {v _} hv hs := by
      have eq : heatRate m (A + B) v = heatRate m A v + heatRate m B v := by
        funext t
        simp only [heatRate, Pi.add_apply, LinearMap.add_apply, Finset.sum_add_distrib]
      rw [eq]
      exact (hL.evolves hv hs).add (hR.evolves hv hs)
    symm h u v := congrArg₂ (· + ·) (hL.symm h u v) (hR.symm h u v)
    source h hu hv su sv := by
      simp only [Pi.add_apply, LinearMap.add_apply,
        hL.source h hu hv su sv, hR.source h hu hv su sv, smul_add]
  }⟩

lemma smul (hL : Admissible a m γ tx M x L) (hc : ‖c‖ * M ≤ C) :
    Admissible a m γ tx C x (c • L) := by
  obtain ⟨A, hL⟩ := hL
  exact ⟨c • A, {
    nonneg := (mul_nonneg (norm_nonneg _) hL.nonneg).trans hc
    loc {v _} hv := by
      change ‖c • L m.star v‖ ≤ _
      trop [hL.loc hv, hc, hL.nonneg, hv.nonneg]
    bound {u v _ _} hu hv := by
      change ‖c • A u v‖ ≤ _
      trop [hL.bound hu hv, hc, hL.nonneg, hu.nonneg, hv.nonneg]
    evolves {v _} hv hs := by
      have eq : heatRate m (c • A) v = c • heatRate m A v := by
        funext t
        rw [Pi.smul_apply, heatRate, heatRate, Finset.smul_sum]
        rfl
      rw [eq]
      exact (hL.evolves hv hs).smul (by trop [hL.nonneg, hc, hv.nonneg])
    symm h u v := congrArg (c • ·) (hL.symm h u v)
    source h hu hv su sv :=
      (congrArg (c • ·) (hL.source h hu hv su sv)).trans (smul_comm ..)
  }⟩

lemma sum {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → 𝓡 → Probe}
    (h : ∀ i, Admissible a m γ tx M x (F i)) : Admissible a m γ tx M x (∑ i, F i) :=
  Finset.sum_induction_nonempty _ _ (fun _ _ h k => h.add k)
    Finset.univ_nonempty (fun i _ => h i)

end Admissible

/-! ## Integration of rate errors -/

/-- Common geometry and heat assumptions for endpoints. -/
structure Venue (a : Aperture) (m : Motion) (γ : 𝓡) : Prop extends Controls a m where
  viscosity : ‖γ‖ ≤ vpow a (-1.999)

namespace Venue

variable (h : Venue a m γ) {s t : 𝓡}
include h

lemma interval : uIcc m.t₀ m.t₁ = m.I := uIcc_of_le h.time.le

lemma left : m.t₀ ∈ m.I := ⟨le_rfl, h.time.le⟩
lemma right : m.t₁ ∈ m.I := ⟨h.time.le, le_rfl⟩

lemma short (hs : s ∈ m.I) (ht : t ∈ m.I) : ‖t - s‖ ≤ 1 := by
  refine (col_span ?_).trans h.length
  rw [h.interval]
  exact uIcc_subset_Icc hs ht

lemma integral_le {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {f : 𝓡 → E} {v}
    (hs : s ∈ m.I) (ht : t ∈ m.I) (hf : HasCI s t f v)
    (hb : ∀ u ∈ m.I, ‖f u‖ ≤ C) : ‖v‖ ≤ C :=
  hf.bound_short (h.short hs ht) fun _ hu => hb _ (uIcc_subset_Icc hs ht hu)

end Venue

variable {s t : 𝓡}

open Deletion (seam)

/-- Splitting a tiny step. -/
private lemma Tiny.split {z} (h : Tiny a s t) (hz : z ∈ uIcc s t) :
    Tiny a s z ∧ Tiny a z t := by
  obtain ⟨l, r⟩ := uIcc_of_le h.le ▸ hz
  exact ⟨⟨l, h.slab.imp_left (r.trans ·), (col_step hz).trans h.small⟩,
    ⟨r, h.slab.imp_right (·.trans l), (col_span (uIcc_subset_uIcc_right hz)).trans h.small⟩⟩

/-- Extend uniform increment bounds across the seam. -/
private lemma across {f : 𝓡 → AsymptoticVector3} {S : Set 𝓡} (hs : S.OrdConnected)
    (inc : ∀ x ∈ S, ∀ y ∈ S, Tiny a x y → ‖f y - f x‖ ≤ C)
    (x) (hx : x ∈ S) (y) (hy : y ∈ S) (small : ‖y - x‖ ≤ stepSize a) :
    ‖f y - f x‖ ≤ C := by
  wlog h : x ≤ y
  · exact um_symm (this hs inc _ hy _ hx (by rwa [norm_sub_rev]) (le_of_not_ge h))
  by_cases e : y ≤ seam ∨ seam ≤ x
  · exact inc _ hx _ hy ⟨h, e, small⟩
  push Not at e
  have hz : seam ∈ uIcc x y := mem_uIcc_of_le e.2.le e.1.le
  have hm := hs.uIcc_subset hx hy hz
  exact um_trans (inc _ hm _ hy
    ⟨e.1.le, .inr le_rfl, (col_span (uIcc_subset_uIcc_right hz)).trans small⟩)
    (inc _ hx _ hm ⟨e.2.le, .inl le_rfl, (col_step hz).trans small⟩)

/-- From uniform tiny increments to total increments. -/
lemma telescope {f : 𝓡 → AsymptoticVector3} (hf : NearlyInternalOn f (uIcc s t)) (len : ‖t - s‖ ≤ 1)
    (inc : ∀ x ∈ uIcc s t, ∀ y ∈ uIcc s t, Tiny a x y →
      ‖f y - f x‖ ≤ stepSize a * C) : ‖f t - f s‖ ≤ C := by
  -- Take a subdivision of norm reciprocal to stepSize.
  obtain ⟨n, hn', hn, nw⟩ := exists_int_norm (vpow a 600) (by trop [lin% a.p_pos])
  let d := (t - s) / n
  have small : ‖d‖ ≤ stepSize a := by
    unfold d
    trop [len, nw]
  let p k := s + d * k
  have p0 : p 0 = s := by simp [p]
  have pn : p n = t := by unfold p d; rw [div_mul_cancel₀ _ hn.ne', add_sub_cancel]
  have maps : MapsTo p (Icc 0 n) (uIcc s t) := by
    rw [← uIcc_of_le hn.le, ← p0, ← pn]
    rcases le_total 0 d with h | h
    · exact Monotone.mapsTo_uIcc fun _ _ H => add_le_add le_rfl (mul_le_mul_of_nonneg_left H h)
    · exact Antitone.mapsTo_uIcc fun _ _ H => add_le_add le_rfl (mul_le_mul_of_nonpos_left H h)
  have ni : NearlyInternalOn (fun k => f (p k)) (irange 0 n) :=
    hf.comp ((NearlyInternalOn.const _).add
      ((NearlyInternalOn.const _).mul NearlyInternalOn.id)) fun _ hk => maps hk.2

  have jump k (hk : k ∈ irange 0 (n - 1)) : ‖f (p (k + 1)) - f (p k)‖ ≤ stepSize a * C :=
    across ordConnected_uIcc inc _ (maps (irange_here hk).2) _ (maps (irange_succ hk).2)
      (by simpa [p, mul_add] using small)
  have tel := norm_sub_le_of_forall_succ_le (zero_mem _) hn' hn.le ni jump
  rwa [p0, pn, sub_zero, nw, ← mul_assoc, show vpow a 600 * stepSize a = 1
    from le_antisymm (by trop []) (by trop []), one_mul] at tel

namespace Evolves
variable {f g k : 𝓡 → AsymptoticVector3}

private lemma intervalIntegral_step (he : Evolves a m f g M) (hs : s ∈ m.I) (ht : t ∈ m.I)
    (tiny : Tiny a s t)
    (hk : NearlyInternalOn k (uIcc s t)) (hd : ∀ z ∈ m.I, ‖g z - k z‖ ≤ N) (hm : M ≤ N) :
    ‖f t - f s - intervalIntegral s t k‖ ≤ stepSize a * N := by
  have step {x y} (hx : x ∈ m.I) (hy : y ∈ m.I) (h : Tiny a x y) :
      ‖f y - f x - (y - x) • k x‖ ≤ stepSize a * N := by
    refine um_trans ((he.step hx hy h).trans
      (mul_le_mul_of_nonneg_left hm vpos.le)) ?_
    rw [← smul_sub]
    exact norm_smul_le_of_le h.small (hd x hx)
  refine um_trans (step hs ht tiny)
    (((HasCI.const s t (k s)).sub hk.hasCI).bound_center t ?_)
  intro z hz
  -- Compare the steps s → t and s → z → t:
  -- (t - z) times the rate oscillation between s and z is small.
  obtain ⟨l, r⟩ := tiny.split hz
  have hm' := uIcc_subset_Icc hs ht hz
  rw [norm_sub_rev, ← norm_smul, smul_sub]
  refine um_trans ?_ (step hm' ht r)
  apply um_symm
  rw [← sub_sub_sub_cancel_right t z s, sub_smul,
    ← sub_sub_sub_cancel_right (f t) (f z) (f s), sub_sub_sub_comm]
  exact um_sub (step hs ht tiny) (step hs hm' l)

/-- Recover increments by integrating a nearly-internal nearby rate. -/
lemma advance {v w} (he : Evolves a m f g M)
    (h : Venue a m γ) (ht : t ∈ m.I) (ha : ‖f m.star - v‖ ≤ N)
    (hk : HasCI m.star t k w) (hd : ∀ z ∈ m.I, ‖g z - k z‖ ≤ N) (hm : M ≤ N) :
    ‖f t - (v + w)‖ ≤ N := by
  have hp : NearlyInternalOn (fun x => intervalIntegral m.star x k) (uIcc m.star t) :=
    hk.ni.intervalIntegral_right ordConnected_uIcc left_mem_uIcc
  have sub := uIcc_subset_Icc h.star ht
  -- Telescope the residual after subtracting the integral of the nearby rate.
  rw [add_comm v, ← sub_sub]
  refine um_trans ?_ ha
  rw [← hk.eq, ← sub_zero (f m.star), ← intervalIntegral_same _ k]
  refine telescope (f := fun x => f x - intervalIntegral m.star x k) (a := a)
    ((he.ni.mono sub).sub hp) (h.short h.star ht) ?_
  intro x hx y hy small
  have ky := hk.ni.mono (ordConnected_uIcc.uIcc_subset hx hy)
  rw [sub_sub_sub_comm,
    hk.ni.intervalIntegral_sub_intervalIntegral ordConnected_uIcc left_mem_uIcc hx hy]
  exact he.intervalIntegral_step (sub hx) (sub hy) small ky hd hm

end Evolves

end Linear

/-! ## Geometry on the wide balls -/

variable {a : Aperture} {m : Motion} {γ t : 𝓡} {x y : AsymptoticVector3} {N C : ℝ} {u v : Velocity}

lemma into_box {l s r} (hl : r ≤ exp l) (hs : r ≤ exp s) :
    {v | ‖v‖ ≤ r} ⊆ box l s :=
  fun _ hv => ⟨le_trans hv hs, (norm_le_pi_norm ..).trans (le_trans hv hl)⟩

lemma ball_into_box {l s r} (hl : r ≤ exp l) (hs : r ≤ exp s) :
    closedBall 0 r ⊆ box l s :=
  fun _ hv => into_box hl hs (mem_closedBall_zero_iff.mp hv)

lemma domain_wide (hx : x ∈ a.domain) : closedBall x (wide a) ⊆ a.domain := by
  intro z hz
  rw [← sub_add_cancel z x]
  refine add_mem_box (into_box ?_ ?_ (mem_closedBall_iff_norm.mp hz)) hx <;> trop [a.budget]

lemma box_br {Q : Set AsymptoticVector3} {r} (hr : 0 < r) (hb : closedBall 0 r ⊆ Q)
    (hu : JetBound Q u x C) (hv : JetBound Q v x N) :
    JetBound Q (br u v) x (C * N / r) :=
  (((hv.cjac hr hb).mulVec hu).sub ((hu.cjac hr hb).mulVec hv)).mono (by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm N C, max_self])

lemma reg_br {S : Set AsymptoticVector3} (hs : IsOpen S) (hu : RegularOn u S) (hv : RegularOn v S) :
    RegularOn (br u v) S :=
  ((hv.jacobianWithin_univ hs).mulVec hu).sub ((hu.jacobianWithin_univ hs).mulVec hv)

lemma BallJet.bracket {r} (hu : BallJet x r u C) (hv : BallJet x r v N) :
    BallJet x r (br u v) (C * N / r) :=
  ⟨hu.pos, reg_br (test_open hu.pos) hu.reg hv.reg, fun z hz =>
    box_br hu.pos (fun _ => mem_closedBall_zero_iff.mp) (hu.jet z hz) (hv.jet z hz)⟩

lemma cdiv_br (hu : RegularAt u x) (hv : RegularAt v x) :
    cdiv univ (br u v) x =
    dirDerivWithin univ (u x) (cdiv univ v) x - dirDerivWithin univ (v x) (cdiv univ u) x := by
  unfold br
  rw [(hv.cjac.mulVec hu).cdiv_sub (hu.cjac.mulVec hv),
    cdiv_mulVec hv.cjac hu, cdiv_mulVec hu.cjac hv,
    Matrix.trace_mul_comm, add_sub_add_right_eq_sub, hu.dirDerivWithin_cdiv, hv.dirDerivWithin_cdiv]
  simp_rw [jacobianWithin_mulVec]

lemma Sol.bracket (hu : Sol a x u) (hv : Sol a x v)
    (ru : RegularOn u (closedBall x (wide a))) (rv : RegularOn v (closedBall x (wide a))) :
    Sol a x (br u v) := by
  intro z hz
  have hn := (test_open vpos).mem_nhds hz
  have vanish (w : Velocity) (hw : Sol a x w) (d) : dirDerivWithin univ d (cdiv univ w) z = 0 := by
    have : cdiv univ w =ᶠ[𝓝 z] fun _ => 0 := eventually_of_mem hn hw
    rw [dirDerivWithin, fderivWithin_univ, this.fderiv_eq, fderiv_fun_const]
    rfl
  rw [cdiv_br (ru.regAt hn) (rv.regAt hn), vanish _ hv, vanish _ hu, sub_self]

section
variable {X : Type}

/-- Fiber openness, for spatial differentiation (on the right). -/
def Bundle (s : Set (X × AsymptoticVector3)) : Prop :=
  ∀ p ∈ s, ∀ᶠ z in 𝓝 p.2, (p.1, z) ∈ s

namespace Bundle

lemma univ : Bundle (Set.univ : Set (X × AsymptoticVector3)) :=
  fun _ _ => Eventually.of_forall (fun _ => trivial)

lemma prod (s : Set X) {r : Set AsymptoticVector3} (hr : IsOpen r) : Bundle (s ×ˢ r) :=
  fun _ hp => eventually_of_mem (hr.mem_nhds hp.2) fun _ hz => ⟨hp.1, hz⟩

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] {X₀ : ℕ → Type} [Model X X₀]
  {s : Set (X × AsymptoticVector3)} (d : Bundle s) {f g : X → Velocity}
include d

lemma diff {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {E₀ : ℕ → Type} [Model E E₀] {k : X → AsymptoticVector3 → E}
    (hk : RegularOn (Function.uncurry k) s) (v : AsymptoticVector3) :
    RegularOn (fun p => dirDerivWithin Set.univ v (k p.1) p.2) s := by
  simpa only [Function.uncurry, cds_singleton] using
    hk.sliceCds_right d [v]

lemma jac (hf : RegularOn (Function.uncurry f) s) :
    RegularOn (fun p => jacobianWithin Set.univ (f p.1) p.2) s := by
  have h : RegularOn (fun p => fun j => dirDerivWithin Set.univ
    (asymptoticUnitVec j) (f p.1) p.2) s :=
    .pi fun j => d.diff hf (asymptoticUnitVec j)
  exact h.matrix_of.transpose

lemma bracket (hf : RegularOn (Function.uncurry f) s) (hg : RegularOn (Function.uncurry g) s) :
    RegularOn (fun p => br (f p.1) (g p.1) p.2) s :=
  ((d.jac hg).mulVec hf).sub ((d.jac hf).mulVec hg)

end Bundle
end

namespace Venue
variable (h : Venue a m γ)
include h

lemma regular_b (i) : Analysis.AsymptoticField.Regular
    (fun p : 𝓡 × AsymptoticVector3 => b m p.1 i p.2) :=
  h.A_regular.adjugate.col i

lemma sol_b (i) : Sol a x (b m t i) := by
  have r : Analysis.AsymptoticField.Regular (m.F t) :=
    h.regular_F.comp ((RegularOn.const t).prod .id) (mapsTo_univ ..)
  exact fun _ _ => cdiv_piola_col (r.regAt univ_mem) i

lemma reg_diffuse {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {X₀ : ℕ → Type} [Model X X₀] {s : Set (X × AsymptoticVector3)} (d : Bundle s)
    {θ : X → 𝓡} {f : X → Velocity}
    (ht : RegularOn (fun p => θ p.1) s) (hf : RegularOn (Function.uncurry f) s) :
    RegularOn (fun p => diffuse m (θ p.1) (f p.1) p.2) s := by
  simp only [diffuse, Finset.sum_apply]
  refine .sum fun i _ => ?_
  let g (x) := b m (θ x) i
  have hg : RegularOn (Function.uncurry g) s := without_expected_type
    (h.regular_b i).comp (ht.prod RegularOn.id.snd) (mapsTo_univ ..)
  exact without_expected_type d.bracket (f := fun x => br (f x) (g x)) (d.bracket hf hg) hg

lemma jet_b (ht : t ∈ m.I) (hx : x ∈ a.domain) (i) :
    JetBound (a.dirs a.q) (b m t i) x (exp (3 * a.q)) := by
  obtain ⟨k, hk⟩ := h.stretch t ht
  have hj := (hk.jet_A hx).adjugate.col i
  exact (hj.mono_set (box_subset (by linarith [hk.le]) le_rfl)).mono (by
    change (exp _) ^ 2 ≤ _
    trop [a.budget, lin% hk.le])

/-- Diffusion fields are good wide tests throughout the aperture domain. -/
lemma test_b (ht : t ∈ m.I) (hx : x ∈ a.domain) (i) :
    BallJet x (wide a) (b m t i) (vpow a 0.0001) := by
  refine ⟨vpos, ?_, fun z hz => ?_⟩
  · have e := (h.regular_b i).comp (S := closedBall x (wide a))
      ((RegularOn.const t).prod .id) (mapsTo_univ ..)
    exact e
  · refine ((h.jet_b ht (domain_wide hx hz) i).mono_set ?_).mono (by trop [a.budget])
    apply into_box <;> trop [a.budget]

lemma test_br (ht : t ∈ m.I) (hx : x ∈ a.domain) (hv : BallJet x (wide a) v N) (i) :
    BallJet x (wide a) (br v (b m t i)) (vpow a 0.0002 * N) :=
  (hv.bracket (h.test_b ht hx i)).mono (by trop [hv.nonneg])

lemma test_diffuse (ht : t ∈ m.I) (hx : x ∈ a.domain) (hv : BallJet x (wide a) v N) :
    BallJet x (wide a) (diffuse m t v) (vpow a 0.0004 * N) := by
  have hn := hv.nonneg
  unfold diffuse
  refine .sum vpos (by trop) fun i _ => ?_
  have hb := h.test_b ht hx i
  exact ((hv.bracket hb).bracket hb).mono (by trop)

end Venue

/-! ## Kernel interaction between sites -/

/-- Separation of sites; persists on either ball. -/
abbrev Far (a : Aperture) (x y : AsymptoticVector3) : Prop :=
  a.Gap x y (-2 * a.q) (-2 * a.q)

lemma far_sites {R S : Grid} (hr : R.Valid a 1) (hs : S.Valid a (-1))
    (hx : x ∈ R.sites) (hy : y ∈ S.sites) : Far a x y := by
  refine ⟨hr.subset hx, hs.subset hy, le_rfl, le_rfl, ?_, .inl rfl⟩
  have h₁ : 0 < x 1 := by simpa using hr.sign_pos _ hx
  have h₂ : y 1 < 0 := by simpa using hs.sign_pos _ hy
  have he : |x 1| ≤ |x 1 - y 1| := by
    rw [abs_of_pos h₁]
    exact (le_sub_iff_add_le.mpr (add_le_of_nonpos_right h₂.le)).trans (le_abs_self _)
  exact le_trans (by trop [a.budget]) ((hr.depth _ hx).trans (norm_le_norm_of_abs_le_abs he))

lemma Far.left {z} (f : Far a x y) (hz : z ∈ closedBall x (wide a)) : Far a z y := by
  refine ⟨domain_wide f.rx hz, f.tx, le_rfl, le_rfl, ?_, .inl rfl⟩
  rw [mem_closedBall', dist_eq_norm] at hz
  have he := IsUltrametricDist.norm_add_le_max (x 1 - z 1) (z 1 - y 1)
  rw [sub_add_sub_cancel] at he
  exact (le_max_iff.mp (f.normal.trans he)).resolve_left <|
    not_le.mpr ((norm_le_pi_norm (x - z) 1).trans hz |>.trans_lt (by trop [a.budget]))

lemma Far.right {z} (f : Far a x y) (hz : z ∈ closedBall y (wide a)) : Far a x z :=
  (Far.left f.symm hz).symm

lemma BallJet.right {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
      {f : AsymptoticVector3 × AsymptoticVector3 → E} {z : AsymptoticVector3} {r}
    (h : BallJet (x, y) r f N) (hz : z ∈ closedBall x r) :
    BallJet y r (fun w => f (z, w)) N := by
  have hm : MapsTo (fun w => (z, w)) (closedBall y r) (closedBall (x, y) r) := by
    rw [← closedBall_prod_same]
    exact fun _ hw => ⟨hz, hw⟩
  exact ⟨h.pos, h.reg.comp ((RegularOn.const z).prod .id) hm, fun w hw =>
    (h.jet _ (hm hw)).right fun _ hv => by
      show ‖_‖ ≤ r
      rw [Prod.norm_def]
      exact max_le (norm_zero.trans_le h.pos.le) hv⟩

lemma BallJet.transpose {r} {A : AsymptoticVector3 → AsymptoticMatrix3} (h : BallJet x r A N) :
    BallJet x r (fun z => (A z)ᵀ) N :=
  ⟨h.pos, h.reg.transpose, fun _ hz => (h.jet _ hz).transpose⟩

abbrev boxAt (a : Aperture) (l s : ℝ) := box (l - 100 * a.α) (s - 100 * a.α)

lemma wide_box : {v | ‖v‖ ≤ wide a} ⊆ boxAt a (-2 * a.q) (-2 * a.q) := by
  apply into_box <;> trop [a.budget]

open Function

lemma both_wide : {v | ‖v‖ ≤ wide a} ⊆ a.pairDirs (-2 * a.q) (-2 * a.q) :=
  fun v hv => by
    change ‖v‖ ≤ _ at hv
    rw [Prod.norm_def, max_le_iff] at hv
    exact ⟨wide_box hv.1, wide_box hv.2⟩

lemma Far.both {p} (f : Far a x y) (hp : p ∈ closedBall (x, y) (wide a)) :
    Far a p.1 p.2 := by
  rw [← closedBall_prod_same] at hp
  exact (f.left hp.1).right hp.2

namespace Venue
variable (h : Venue a m γ)
include h

lemma box_K (ht : t ∈ m.I) {l s} (f : a.Gap x y l s) :
    JetBound (a.pairDirs l s) (uncurry (m.K t)) (x, y) (exp (7 * a.q)) :=
  (h.jet_pair f ht).1.mono (by trop [a.budget, lin% f.le, lin% f.lower])

lemma pair_K (ht : t ∈ m.I) (f : Far a x y) :
    BallJet (x, y) (wide a) (uncurry (m.K t)) (exp (7 * a.q)) := by
  have r := h.reg_K.comp (S := closedBall (x, y) (wide a))
    (RegularOn.id.prod (.const t)) (fun _ hp => ⟨(f.both hp).pairs, ht⟩)
  exact ⟨vpos, r, fun _ hp => (h.box_K ht (f.both hp)).mono_set both_wide⟩

lemma pair_dK (ht : t ∈ m.I) (f : Far a x y) :
    BallJet (x, y) (wide a) (uncurry (m.dK t)) (exp (100 * a.q)) := by
  have r := h.reg_dK.comp (S := closedBall (x, y) (wide a))
    (RegularOn.id.prod (.const t)) (fun _ hp => ⟨(f.both hp).pairs, ht⟩)
  exact ⟨vpos, r, fun _ hp => (h.jet_pair (f.both hp) ht).2.mono_set both_wide⟩

lemma pair_J (ht : t ∈ m.I) (f : Far a x y) :
    BallJet (x, y) (wide a) (uncurry (J m t)) (exp (100 * a.q)) := by
  have j := (h.pair_dK ht f).add ((h.pair_K ht f).const_smul (m.clock t))
  exact j.mono (by trop [a.budget, h.clock t ht])

lemma test_K (ht : t ∈ m.I) (f : Far a x y) :
    BallJet y (wide a) (m.K t x) (exp (7 * a.q)) :=
  (h.pair_K ht f).right (center vpos)

lemma test_K_left (ht : t ∈ m.I) (f : Far a x y) :
    BallJet x (wide a) (fun z => m.K t z y) (exp (7 * a.q)) := by
  simpa only [Motion.symm_K] using (h.test_K ht f.symm).transpose

lemma test_J (ht : t ∈ m.I) (f : Far a x y) :
    BallJet y (wide a) (J m t x) (exp (100 * a.q)) :=
  (h.pair_J ht f).right (center vpos)

lemma sol_K_left (ht : t ∈ m.I) (f : Far a x y) (i) :
    Sol a x (fun z => (m.K t z y).col i) :=
  fun _ hz => h.div_K ht (f.left hz).pairs i

lemma sol_K (ht : t ∈ m.I) (f : Far a x y) (i) :
    Sol a y (fun z => (m.K t x z).row i) := by
  change Sol _ _ (fun z => (m.K t x z)ᵀ.col i)
  simp_rw [Motion.symm_K]
  exact h.sol_K_left ht f.symm i

lemma sol_dK (ht : t ∈ m.I) (f : Far a x y) (i) :
    Sol a y (fun z => (m.dK t x z).row i) := by
  intro z hz
  refine (cdiv_congr ?_).trans (h.div_dK ht (f.right hz).symm.pairs i)
  exact eventually_of_mem ((test_open vpos).mem_nhds hz) fun w hw =>
    congrArg (fun A : AsymptoticMatrix3 => A.col i) (h.symm_dK ht (f.right hw).pairs)

lemma sol_J (ht : t ∈ m.I) (f : Far a x y) (i) :
    Sol a y (fun z => (J m t x z).row i) := by
  intro z hz
  have hn := (test_open vpos).mem_nhds hz
  have k := ((h.test_K ht f).row i).reg.regAt hn
  have d : RegularAt (fun z => (m.dK t x z).row i) z :=
    (((h.pair_dK ht f).row i).right (center vpos)).reg.regAt hn
  refine (d.cdiv_add ((RegularAt.const (m.clock t)).smul k)).trans ?_
  rw [cdiv_smul_post, h.sol_K ht f i z hz, h.sol_dK ht f i z hz, smul_zero, add_zero]

end Venue

end StableCascade.Observer

end

end OAI.MathematicalPhysics.NavierStokes
