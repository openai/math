module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.Window
import OAI.NumberTheory.BSD.C05.Energy.Grad.Forcing
import OAI.NumberTheory.BSD.C05.Energy.PD
import OAI.NumberTheory.RankCircuits.Cash

public section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

namespace OAI.NumberTheory.BSD

variable {L : Type*} [RankLat L] {g : Grading L}

/-! ## Grading as limit of prefix fees -/

namespace Degree

variable {D : Degree L} (hg : D.GradingRegular g)

private lemma ordered_obj_le (h : D.Finite)
    {x : F g.Gr} (hx : (D.graded hg).Simple x) (ho : g.OrderedF x) :
    (D.graded hg).obj x ≤ D.energy := by
  rw [← g.gradeF_concatF ho, D.obj_grade (g.alignedF_concatF ho)]
  apply h.bound
  rwa [← D.simple_grade_iff (hg := hg) (g.alignedF_concatF ho), g.gradeF_concatF ho]

private lemma prefix_spread (t : ℝ) :
    (pi (D.cell hg)).spread (LatPi.central (t • g.prefixScore)) =
      ∑ i, t * D.d (g.hi i) := by
  rw [spread_central]
  simp only [Pi.smul_apply, smul_eq_mul, d_cell_top]
  simpa only [d_bot, sub_zero] using g.sum_prefixScore D.d t

private lemma prefix_tilt {t : ℝ} (ht : 0 ≤ t) :
    (D.prefixFee g t).graded hg =
      (pi (D.cell hg)).tilt (LatPi.central (t • g.prefixScore)) := by
  rw [D.graded_prefixFee ht, tilt_central]
  rfl

private noncomputable def prefixCost (g : Grading L) (t : ℝ) : ℝ :=
  size (LatPi.central (t • g.prefixScore) : F g.Gr) ^ 2 / 2

private lemma prefix_upper (h : (D.graded hg).Finite) {t : ℝ} (ht : 0 ≤ t) :
    (D.prefixFee g t).energy ≤
      (D.graded hg).energy + ((∑ i, t * D.d (g.hi i)) + prefixCost g t) := by
  have hh : ((D.prefixFee g t).graded hg).Finite := by
    rw [prefix_tilt hg ht]
    exact h.tilt _
  apply le_of_le_of_eq ((D.prefixFee g t).energy_le_grade hh)
  rw [prefix_tilt hg ht, energy_tilt_central _ h, prefix_spread]
  rfl

private lemma prefix_lower {x : F g.Gr} (hx : (D.graded hg).Simple x) :
    ∀ᶠ t in atTop, (D.prefixFee g t).Finite →
      (D.graded hg).obj x + ((∑ i, t * D.d (g.hi i)) + prefixCost g t) ≤
        (D.prefixFee g t).energy := by
  filter_upwards [eventually_ge_atTop 0,
    g.eventually_orderedF_slide g.strictAnti_prefixScore hx.simple] with t ht ho hf
  have hs : ((D.prefixFee g t).graded hg).Simple (LatPi.slide (t • g.prefixScore) x) := by
    rw [prefix_tilt hg ht, simple_tilt]
    exact simple_slide _ hx _
  apply le_of_eq_of_le _ (ordered_obj_le _ hf hs ho)
  rw [prefix_tilt hg ht, obj_tilt_central _ hx, prefix_spread]
  rfl

end Degree

namespace Paints.MatrixDegree

variable {P : Paint} {D : MatrixDegree P L} {e : P.Euler}
variable {J : Type} [Fintype J] {extra : P.Extra J}

private lemma prefix_finite (hf : D.Finite) {X : P.Swatch} (hX : 0 ≤ X)
    {t : ℝ} (ht : 0 ≤ t) : ((D.view X).prefixFee g t).Finite := by
  have ha : 0 ≤ (fun _ : g.I => t) := fun _ => ht
  have eq : D.channel (bid X g.hi (fun _ => t)) = (D.view X).prefixFee g t := by
    refine Degree.ext _ _ (fun _ => Iff.rfl) fun _ h => ?_
    rw [D.d_channel_bid hX _ ha h, Degree.prefixFee,
      (D.view X).d_fee _ ha h, D.d_view hX]
  rw [← eq]
  exact (hf.ok (bid_nonneg _ hX ha)).finite

/-- Energy comparison on any grading; assuming only finiteness at the sum. -/
theorem stairs_comparison
    (hs : D.Stairs e extra) (hc : D.Closed) (hf : D.Finite)
    (hg : D.GradingRegular g)
    (i : P.I) (x y : P.axis i → ℝ) {X : P.Swatch}
    (hp : P.PD X) (hx : P.probe i x ≤ X) :
    let Y := P.probe i y
    let G := D.graded hg
    G.OK (bare (X+Y)) →
      G.OK (bare X) ∧ G.energy (bare X) + (e X Y + D.stairBonus extra g i x y)
        ≤ G.energy (bare (X+Y)) := by
  have hX := hp.nonneg
  obtain ⟨B,hB,comp⟩ := hs.prefixFee hg i x y X hp hx (hc.view hp)
    (fun a z _ hr ht hb Y => P.tendsto_dot tendsto_const_nhds
      (hc.tendsto_pd ht (.of_forall hr) hp tendsto_const_nhds
        (fun _ hh => .of_forall fun n => hh.le.trans (hb n))))
  intro Y
  have hXY := add_nonneg hX (P.probe_nonneg i y)
  dsimp only
  rw [ok_bare _ hXY, ok_bare _ hX, energy_bare, energy_bare,
    D.view_graded hXY, D.view_graded hX]
  intro he
  rw [← le_sub_iff_add_le, ← Degree.bound_iff]
  intro z hz
  let Z := ((D.view X).graded hg).obj z
  change Z ≤ _
  rw [le_sub_iff_add_le]
  apply le_of_tendsto ((hB.const_add (e X Y)).const_add Z)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Degree.prefix_lower _ hz)] with n hl
  have hn : 0 ≤ (n:ℝ)+1 := by positivity
  specialize hl (prefix_finite hf hX hn)
  have hu := (comp n).trans (Degree.prefix_upper _ he hn)
  simp only [D.d_view hXY, Paint.dot_add_left, mul_add, Finset.sum_add_distrib] at hu
  simp only [D.d_view hX] at hl
  cash only [hu,hl]

/-! ## Finiteness from a weak comparison -/

/-- A PD comparison, adding probes, suffices for finiteness at all tests. -/
theorem usable_promote (hu : D.Usable) (e : P.Euler)
    (gain : ∀ i y, ∀ X, P.PD X →
      let Y := P.probe i y
      D.OK (bare (X+Y)) →
        D.OK (bare X) ∧ D.energy (bare X) + e X Y ≤ D.energy (bare (X+Y))) :
    D.Finite := by
  have many (Y) (hy : 0 ≤ Y) :
      ∃ c : ℝ, ∀ X, P.PD X → D.OK (bare (X+Y)) →
        D.OK (bare X) ∧ D.energy (bare X) + (e X Y + c) ≤ D.energy (bare (X+Y)) := by
    induction Y, hy using P.test_induction with
    | probe i y =>
      refine ⟨0, fun X hp => ?_⟩
      rw [add_zero]
      exact gain i y X hp
    | add Y Z hy _ ih ik =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := ik
      refine ⟨a+b+e Y Z, fun X hp => ?_⟩
      rw [← add_assoc]
      intro h
      obtain ⟨h,h₂⟩ := hb _ (hp.add_nonneg hy) h
      obtain ⟨h,h₁⟩ := ha _ hp h
      rw [Biform.add_left] at h₂
      rw [Biform.add_right]
      exact ⟨h,by cash only [h₁,h₂]⟩
  obtain ⟨W,hp,hw⟩ := hu
  have hw := (D.ok_bare hp.nonneg).mpr hw
  intro X hX
  obtain ⟨a,ha,hle⟩ := hp.le_smul X
  let Y := a • W - X
  obtain ⟨c,hc⟩ := many Y (sub_nonneg.mpr hle)
  suffices D.OK (bare X) ∧ D.energy (bare X) ≤ a^2 * D.energy (bare W) - (e X Y + c) from
    this.1.view
  rw [ok_energy_le_iff _ (bare_nonneg hX)]
  intro z hz
  let B (t : ℝ) :=
    (t+a)^2 * D.energy (bare W) - (t * e W Y + e X Y + c) - t * D.eval (bare W) z
  have ht : Continuous B := by unfold B; fun_prop
  have h0 : B 0 = a^2 * D.energy (bare W) - (e X Y + c) := by simp [B]
  rw [← h0]
  apply ge_of_tendsto (ht.continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  specialize hc (t • W + X) ((hp.smul ht).add_nonneg hX)
  have hh := (add_pos ht ha).le
  rw [add_assoc, show X+Y = a • W from add_sub_cancel .., ← add_smul, bare_smul] at hc
  obtain ⟨h,h₁⟩ := hc (hw.smul hh)
  have h₂ := h.obj_le hz.regular
  rw [Biform.add_left, Biform.smul_left, hw.energy_smul hh] at h₁
  have eq : D.obj (bare (t • W + X)) z = t * D.eval (bare W) z + D.obj (bare X) z := by
    rw [obj, obj, bare_add, bare_smul, eval_add, eval_smul, add_sub_assoc]
  rw [eq] at h₂
  dsimp only [B]
  cash only [h₁,h₂]

/-! ## The residual bound -/

/-- Setting for the chain criterion, aiming for Euler `e'` at the grading. -/
structure StairAim (D : MatrixDegree P L) (hg : D.GradingRegular g)
    (e : P.Euler) (extra : P.Extra J) (e' : P.Euler) : Prop where
  stairs : D.Stairs e extra
  closedRoot : D.Closed
  finiteRoot : D.Finite
  usable : (D.graded hg).Usable
  cover : D.Covered e extra g e'
  symm (X Y) : e X Y = e Y X
  symm' (X Y) : e' X Y = e' Y X

namespace StairAim

variable {hg : D.GradingRegular g} {e' : P.Euler}

/-- Second probe (same block as first, or other block). -/
@[expose] def Second (P : Paint) (i : P.I) (y : P.axis i → ℝ) (Z : P.Swatch) : Prop :=
  Z = P.probe i y ∨
    (y = 0 ∧ ∃ (j : P.I) (_ : j ≠ i) (z : P.axis j → ℝ), Z = P.probe j z)

variable {i : P.I} {y : P.axis i → ℝ} {Z : P.Swatch}

lemma Second.le (h : Second P i y Z) : P.probe i y ≤ Z := by
  rcases h with rfl|⟨rfl,j,_,z,rfl⟩
  · exact le_rfl
  · rw [Paint.probe_zero]
    exact P.probe_nonneg _ _

lemma Second.nonneg (h : Second P i y Z) : 0 ≤ Z :=
  (P.probe_nonneg _ _).trans h.le

lemma Second.smul (h : Second P i y Z) {t : ℝ} (ht : 0 ≤ t) :
    Second P i (√t • y) (t • Z) := by
  rcases h with rfl|⟨rfl,j,hj,z,rfl⟩
  · exact .inl (by rw [Paint.probe_smul, Real.sq_sqrt ht])
  · exact .inr ⟨smul_zero _, j,hj,√t • z,by rw [Paint.probe_smul, Real.sq_sqrt ht]⟩

variable (a : D.StairAim hg e extra e')
include a

lemma refine {h : Grading L} (r : g.Refinement h) {hh : D.GradingRegular h}
    (hu : (D.graded hh).Usable) :
    D.StairAim hh e extra e' :=
  ⟨a.stairs,a.closedRoot,a.finiteRoot,hu,a.cover.refine r,a.symm,a.symm'⟩

lemma closed : (D.graded hg).Closed := a.closedRoot.graded hg

lemma finite : (D.graded hg).Finite := by
  apply usable_promote a.usable e
  intro i z X hp _ h
  obtain ⟨hk,hb⟩ := stairs_comparison a.stairs a.closedRoot a.finiteRoot hg i 0 z hp
    (by simpa using hp.nonneg) h
  exact ⟨hk,(add_le_add le_rfl (le_add_of_nonneg_right (D.stairBonus_nonneg ..))).trans hb⟩

private lemma le_cover (hy : Second P i y Z) (x) :
    e' Z (P.probe i x) ≤ e Z (P.probe i x) + D.extraBonus extra g i y x := by
  rcases hy with rfl|⟨_,j,hj,z,rfl⟩
  · exact a.cover.same ..
  · exact (a.cover.other hj z x).trans (le_add_of_nonneg_right (D.extraBonus_nonneg ..))

private lemma gain (x) (hy : Second P i y Z) {R : P.Swatch} (hp : P.PD R) :
    let X := P.probe i x
    let G := D.graded hg
    G.energy (bare (Z+R)) +
      (e' X Z + e X R + P.k i * D.squareMean g (P.mix i x y)) ≤
      G.energy (bare (Z+R) + bare X) := by
  dsimp only
  rw [← bare_add, a.symm, a.symm']
  have hY := hp.nonneg_add hy.nonneg
  have h := (stairs_comparison a.stairs a.closedRoot a.finiteRoot hg i y x hY
    (hy.le.trans (le_add_of_nonneg_right hp.nonneg))
    (a.finite.ok (bare_nonneg (add_nonneg hY.nonneg (P.probe_nonneg i x))))).2
  rw [Biform.add_left, stairBonus, P.mix_comm i y x] at h
  cash only [a.le_cover hy x,h]

lemma flat (x) (hy : Second P i y Z) {R : P.Swatch} (hp : P.PD R) :
    let X := P.probe i x
    let Y := Z+R
    let M := P.mix i x y
    let C := piCov (D.cell hg)
    e' X Z + e X R - (C (bare X) (bare Y) - P.k i * C (bare M) (bare M))
      ≤ piResidual (D.cell hg) (bare X + bare Y) := by
  intro X Y M
  dsimp only
  have hY := a.finite.ok (bare_nonneg (add_nonneg hy.nonneg hp.nonneg))
  have hX := a.finite.ok (bare_nonneg (P.probe_nonneg i x))
  rw [piCov_comm _ (bare X), piCov_bare_cell D hg M M, cellCov_self,
    add_comm (bare X), sub_sub_eq_add_sub]
  refine le_trans (sub_le_sub (le_add_of_nonneg_left (piResidual_nonneg _ hY)) le_rfl)
    (piResidual_gain _ hY (hY.add hX) ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h := a.gain (√t • x) hy hp
  dsimp only at h
  rw [Paint.probe_smul, Paint.mix_smul_left, squareMean_smul, Real.sq_sqrt ht.le, bare_smul,
    Biform.smul_left, Biform.smul_left, ← mul_add, mul_left_comm (P.k i) t, ← mul_add] at h
  exact h

end StairAim

end Paints.MatrixDegree
end OAI.NumberTheory.BSD
