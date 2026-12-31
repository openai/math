module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra
import OAI.Analysis.IncompressibleFlow.Vorticity.Equations

/-! # Emitting and concatenating disclosure paths -/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity
open scoped FastNormed FastVector Finance

variable {c : Caps} {E : ℝ} {S T : MotionSchedule} {e e' : Env} {J J' K : ℝ → VF}

/-! ## Exact trajectories -/

section Exact
variable [c.Funds]

theorem Trajectory.of_pde (hl : c.Length (S.b - S.a))
    (hj : CxPer ∞ c.L J S.I)
    (hp : VorticityEquation e.ν (induced c.L (S.drift e) J) 0 J S.I)
    (hd : ∀ t ∈ S.I, coordDivergence (J t) = 0) : Trajectory c S e J := by
  have hab := sub_pos.mp hl.pos
  have hb := right_mem_Icc.mpr hab.le
  have hL : 0 < c.L := by pay []
  have reg (k : ℕ) := hj.of_le (nat_le_infty k)
  have hc : 2 ≤ (S.b - S.a) * c.V ^ (10000 : ℝ) := by pay [hl.1]
  refine ⟨hab, hj.cxRPer hL isCompact_Icc, hd, fun x => hj.continuousOn_apply x _ hb,
    ?_, J, hj, hd, rfl, ?_, ?_, ?_⟩
  · intro t ht
    have hm := Ioc_subset_Icc_self ht
    exact ⟨_, hj.slice _ hm, fun k => ((reg k).tendsto hL t hm).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT_of_mem ht))⟩
  · simpa only [Pi.zero_apply, add_zero] using hp.hasDtR
  · intro t _ x
    rw [sub_self, Pi.zero_apply, norm_zero]
    exact mul_nonneg (by pay []) (sub_nonneg.mpr (one_le_two.trans hc))
  · intro k A g t ht
    have gt : Jets k A (J t) := by
      have cl : closure S.J = S.I := closure_Ico hab.ne
      refine (((reg k).slice _ ht).jetOn hL).weaken ?_
      exact le_on_closure (fun _ hs => (g _ hs).sup_le univ_nonempty)
        (cl.symm ▸ (reg k).continuousOn_bcNorm hL) continuousOn_const (cl.symm ▸ ht)
    have ga := g S.a ⟨le_rfl, hab⟩
    exact (gt.sub ga).weaken (by
      rw [← mul_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left hc (gt.nonneg univ_nonempty))

theorem Trajectory.of_plays {f} (hl : c.Length (S.b - S.a))
    (h : Plays c.toRoom S e f) : Trajectory c S e (run c.toRoom S e f) :=
  .of_pde hl h.reg h.pde h.sol

theorem Trajectory.zero (hl : c.Length (S.b - S.a)) : Trajectory c S e 0 :=
  .of_pde hl .zero .zero (fun _ _ => coordDivergence_op.zero)

theorem Radiant.zero [KernelTheory] (hl : c.Length (S.b - S.a)) (he : 0 ≤ E) :
    Radiant c E S e 0 := by
  refine ⟨.zero hl, fun _ _ =>
    (Through.zero (by pay [])).mono (by pay [he]) (by pay [he]) (by pay [he]), ?_⟩
  intro _ _ x _ _
  simpa using (Real.exp_pos (-(c.V ^ (0.01 : ℝ)))).le

theorem Radiant.Plain.zero [KernelTheory] (hl : c.Length (S.b - S.a)) (he : 0 ≤ E) :
    Plain c E S e 0 := by
  have z : SupLe 0 (c.Q ^ (-0.45 : ℝ)) := SupLe.zero.mono (by pay [])
  exact ⟨.zero hl he, z, z⟩

end Exact

/-! ## Congruence and gluing -/

/-- The right derivative in the equation for a continuation. -/
private def kick (c : Caps) (S : MotionSchedule) (e : Env) (J : ℝ → VF) (t : ℝ) (x : R3) :=
  e.ν t • coordLaplacian (J t) x - lieTwo (induced c.L (S.drift e) J t) (J t) x

private theorem kick_eq {t} (hH : T.H t = S.H t)
    (hv : e'.ν t = e.ν t) (hw : e'.w t = e.w t) (hj : J' t = J t) :
    kick c T e' J' t = kick c S e J t := by
  funext x
  have hm : induced c.L (T.drift e') J' t = induced c.L (S.drift e) J t := by
    funext y; simp [induced, MotionSchedule.drift, hH, hw, hj]
  rw [kick, kick, hv, hm, hj]

private theorem Trajectory.lim_of_eq (h : Trajectory c S e J) (hj : EqOn J' J S.J)
    {t} (ht : t ∈ Ioc S.a S.b) :
    ∃ g : VF, SpatiallyPeriodic ∞ c.L g ∧ ∀ k, Tendsto
      (fun s => bcNorm k (J' s - g)) (𝓝[<] t) (𝓝 0) := by
  obtain ⟨g, hg, lim⟩ := h.limit t ht
  refine ⟨g, hg, fun k => (lim k).congr' ?_⟩
  filter_upwards [Ico_mem_nhdsLT_of_mem ht] with s hs
  rw [hj hs]

theorem Trajectory.change (h : Trajectory c S e J) (ha : T.a = S.a) (hb : T.b = S.b)
    (hH : EqOn T.H S.H S.J)
    (hv : EqOn e'.ν e.ν S.J) (hw : EqOn e'.w e.w S.J) (hj : EqOn J' J S.I) :
    Trajectory c T e' J' := by
  -- Reduce to definitionally equal endpoints.
  cases S; cases T; cases ha; cases hb

  have ha := left_mem_Icc.mpr h.span.le
  have hb := right_mem_Icc.mpr h.span.le
  obtain ⟨K, hk⟩ := h.continues
  refine ⟨h.span, h.reg.congr hj, fun _ ht => by rw [hj ht]; exact h.div _ ht, ?_, ?_,
    K, hk.reg, hk.div, hk.start.trans (hj ha).symm, ?_, ?_, ?_⟩
  · intro x
    exact (h.left x).congr (fun _ ht => congrFun (hj ht) _) (congrFun (hj hb) _)
  · exact fun _ ht => h.lim_of_eq (hj.mono Ico_subset_Icc_self) ht
  · exact hk.pde.congr_Ico (eqOn_refl ..) fun _ ht =>
      kick_eq (hH ht) (hv ht) (hw ht) (hj (Ico_subset_Icc_self ht))
  · intro t ht; rw [hj ht]; exact hk.correction t ht
  · intro k A g; exact hk.increment (g.congr (hj.symm.mono Ico_subset_Icc_self))

theorem Radiant.change (h : Radiant c E S e J) (ha : T.a = S.a) (hb : T.b = S.b)
    (hH : EqOn T.H S.H S.J)
    (hv : EqOn e'.ν e.ν S.J) (hw : EqOn e'.w e.w S.J) (hj : EqOn J' J S.I) :
    Radiant c E T e' J' := by
  have hi : T.I ⊆ S.I := by simp [MotionSchedule.I, ha, hb]
  exact ⟨h.toTrajectory.change ha hb hH hv hw hj,
    fun t ht => hj (hi ht) ▸ h.through t (hi ht),
    fun t ht => hj (hi ht) ▸ h.tail t (hi ht)⟩

theorem Radiant.Plain.change (h : Plain c E S e J) (ha : T.a = S.a) (hb : T.b = S.b)
    (hH : EqOn T.H S.H S.J)
    (hv : EqOn e'.ν e.ν S.J) (hw : EqOn e'.w e.w S.J) (hj : EqOn J' J S.I) :
    Plain c E T e' J' := by
  refine ⟨h.toRadiant.change ha hb hH hv hw hj, ?_, ?_⟩
  · rw [ha, hj (left_mem_Icc.mpr h.span.le)]
    exact h.start
  · rw [hb, hj (right_mem_Icc.mpr h.span.le)]
    exact h.finish

theorem Trajectory.congr (h : Trajectory c S e J)
    (hv : EqOn e'.ν e.ν S.J) (hw : EqOn e'.w e.w S.J) (hj : EqOn J' J S.I) :
    Trajectory c S e' J' :=
  h.change rfl rfl (eqOn_refl ..) hv hw hj

theorem Radiant.congr (h : Radiant c E S e J)
    (hv : EqOn e'.ν e.ν S.J) (hw : EqOn e'.w e.w S.J) (hj : EqOn J' J S.I) :
    Radiant c E S e' J' :=
  h.change rfl rfl (eqOn_refl ..) hv hw hj

theorem Radiant.Plain.congr (h : Plain c E S e J)
    (hv : EqOn e'.ν e.ν S.J) (hw : EqOn e'.w e.w S.J) (hj : EqOn J' J S.I) :
    Plain c E S e' J' :=
  h.change rfl rfl (eqOn_refl ..) hv hw hj

theorem Continuation.sol (h : Continuation c S e J K) {t} (ht : t ∈ S.I) : Sol (K t) :=
  ⟨(h.reg.slice t ht).smooth, h.div t ht⟩

/-- How continuability is kept up after jumps. The continuations
are integrals of the derivative along the paths, so the second
continuation stays valid after the constant adjustment needed to
attach to the first. We pay for a jump by charging the combined length.
-/
theorem Trajectory.seq [c.Funds] (h : Trajectory c S e J) (h' : Trajectory c T e J')
    (he : S.b = T.a) (jump : SupLe (J S.b - J' T.a) (c.Q ^ (-0.4 : ℝ))) :
    Trajectory c (S.seq T) e (splice S.b J J') := by
  have ab := left_mem_Icc.mpr h.span.le
  have bd := left_mem_Icc.mpr h'.span.le
  have bb := right_mem_Icc.mpr h.span.le
  have eb : S.b < T.b := he.trans_lt h'.span
  have ea : S.a < T.a := h.span.trans_eq he
  have JL : EqOn (splice S.b J J') J S.J := fun _ ht => ite_eq_left ht.2
  have JR : EqOn (splice S.b J J') J' T.I :=
    fun _ ht => ite_eq_right (he.trans_le ht.1).not_gt
  refine ⟨ea.trans h'.span, splice_reg he h.reg h'.reg,
    splice_all he (fun _ f => coordDivergence f = 0) h.div h'.div, ?_, ?_, ?_⟩
  · intro x
    refine ((h'.left x).congr (fun _ ht => congrFun (JR ht) x)
      (congrFun (JR (right_mem_Icc.mpr h'.span.le)) x)).mono_of_mem_nhdsWithin ?_
    exact nhdsWithin_mono _ (fun _ ht => ht.2) (Icc_mem_nhdsLE h'.span)
  · intro t ht
    rcases le_or_gt t S.b with le | gt
    · exact h.lim_of_eq JL ⟨ht.1, le⟩
    · exact h'.lim_of_eq (JR.mono Ico_subset_Icc_self) ⟨he.symm.trans_lt gt, ht.2⟩

  -- Assemble the new continuation
  obtain ⟨K, u⟩ := h.continues
  obtain ⟨K', v⟩ := h'.continues
  let d := K S.b - K' T.a
  let Y := splice S.b K (fun t => K' t + d)
  have R (t) (ht : t ∈ T.I) : Y t = K' t + d := ite_eq_right (he.trans_le ht.1).not_gt
  have L (t) (ht : t ∈ S.I) : Y t = K t := by
    rcases ht.2.lt_or_eq with lt | rfl
    · exact ite_eq_left lt
    · rw [he, R _ bd]
      dsimp [d]
      rw [he, add_sub_cancel]
  have init : Y (S.seq T).a = K S.a := L _ ab
  have union : (S.seq T).I = S.I ∪ T.I := by
    change Icc S.a T.b = Icc _ _ ∪ Icc _ _
    rw [← he, Icc_union_Icc_eq_Icc h.span.le eb.le]
  have reg : CxPer ∞ c.L Y (S.seq T).I := by
    rw [union]
    refine (u.reg.congr (fun t ht => L t ht)).union_closed ?_ isClosed_Icc isClosed_Icc
    exact (v.reg.add ((u.reg.slice _ bb).cxPer.sub
      (v.reg.slice _ bd).cxPer)).congr (fun t ht => R t ht)
  have len : (S.seq T).b - (S.seq T).a = (T.b - T.a) + (S.b - S.a) := by
    rw [he, sub_add_sub_cancel]; rfl
  have short : S.b - S.a ≤ (S.seq T).b - (S.seq T).a := sub_le_sub_right eb.le _

  refine ⟨Y, reg, splice_all he (fun _ f => coordDivergence f = 0) u.div (fun t ht =>
      ((v.sol ht).add ((u.sol bb).sub (v.sol bd))).div),
    (init.trans u.start).trans (ite_eq_left h.span).symm, ?_, ?_, ?_⟩
  -- The derivative rule
  · change HasDtR Y (kick c (S.seq T) e (splice S.b J J')) (Icc S.a T.b)
    refine HasDtR.join
      (u.pde.congr_Ico (fun t ht => L t ht)
        (fun t ht => kick_eq (ite_eq_left ht.2) rfl rfl (JL ht))) ?_
    rw [show Icc S.b T.b = T.I by rw [he]; rfl]
    refine (v.pde.add (HasDtR.const d _)).congr_Ico (fun t ht => R t ht) (fun t ht => ?_)
    rw [Pi.add_apply, Pi.zero_apply, add_zero]
    exact kick_eq (ite_eq_right (he.trans_le ht.1).not_gt) rfl rfl (JR (Ico_subset_Icc_self ht))
  -- How far the continuation can get from the spliced path
  · intro t ht
    rcases lt_or_ge t S.b with lt | ge
    · have hj : t ∈ S.J := ⟨ht.1, lt⟩
      have hi := Ico_subset_Icc_self hj
      rw [L t hi, JL hj]
      refine (u.correction _ hi).mono ?_
      gcongr
      · pay []
      · pay []
    · have hi : t ∈ T.I := ⟨he.symm.trans_le ge, ht.2⟩
      have cost := (v.correction _ hi).add ((u.correction _ bb).trans jump)
      rw [R t hi, JR hi]
      rw [← v.start] at cost
      rw [add_sub_right_comm, len]
      exact cost.mono (le_of_eq (by ring))
  -- Increment bound by adding the two bounds
  · intro k A g t ht
    rw [init]
    have f : Pace S.J k A J :=
      (g.mono (Ico_subset_Ico le_rfl eb.le)).congr JL.symm
    have hn : 0 ≤ A := (f S.a ⟨le_rfl, h.span⟩).nonneg univ_nonempty
    rw [union] at ht
    rcases ht with l | r
    · rw [L _ l]
      refine (u.increment f _ l).weaken ?_
      gcongr; pay []
    · have g' : Pace T.J k A J' :=
        (g.mono (Ico_subset_Ico ea.le le_rfl)).congr (JR.symm.mono Ico_subset_Icc_self)
      rw [R _ r, len, show K' t + d - K S.a = (K' t - K' T.a) + (K S.b - K S.a) by
        dsimp [d]; abel]
      rw [mul_add, add_mul]
      exact (v.increment g' _ r).add (u.increment f _ bb)

theorem Radiant.seq [c.Funds] (h : Radiant c E S e J) (h' : Radiant c E T e J')
    (he : S.b = T.a) (jump : SupLe (J S.b - J' T.a) (c.Q ^ (-0.4 : ℝ))) :
    Radiant c E (S.seq T) e (splice S.b J J') where
  toTrajectory := h.toTrajectory.seq h'.toTrajectory he jump
  through := splice_all he (fun _ => c.Light E) h.through h'.through
  tail := splice_all he (fun _ => c.Tail) h.tail h'.tail

theorem Radiant.Plain.seq [c.Funds] (h : Plain c E S e J) (h' : Plain c E T e J')
    (he : S.b = T.a) : Plain c E (S.seq T) e (splice S.b J J') where
  toRadiant := h.toRadiant.seq h'.toRadiant he ((h.finish.sub h'.start).mono (by finance))
  start := by simpa! only [splice, MotionSchedule.seq, ite_eq_left h.span] using h.start
  finish := by
    simpa! only [splice, MotionSchedule.seq, ite_eq_right
      (he.trans_lt h'.span).not_gt] using h'.finish

variable {E' : ℝ}

theorem Caps.Light.weaken [c.Funds] {f} (h : c.Light E f) (hp : 0 < E') (hle : E' ≤ E) :
    c.Light E' f :=
  h.mono (by pay [hp, hle]) (by pay [hp, hle]) (by pay [hp, hle])

theorem Radiant.weaken [c.Funds] (h : Radiant c E S e J) (hp : 0 < E') (hle : E' ≤ E) :
    Radiant c E' S e J :=
  { h with through := fun t ht => (h.through t ht).weaken hp hle }

theorem Radiant.Plain.weaken [c.Funds] (h : Plain c E S e J) (hp : 0 < E') (hle : E' ≤ E) :
    Plain c E' S e J :=
  { h with toRadiant := h.toRadiant.weaken hp hle }

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
