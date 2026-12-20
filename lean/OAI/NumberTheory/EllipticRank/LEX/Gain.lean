module

public import OAI.NumberTheory.EllipticRank.LEX.Enlarge

/-! Gap stabilization and transaction earnings. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

attribute [local instance] Kit.flow_laws

lemma manifest_fee (E : Env) {F : Type} [Finite F] [Nonempty F] (X : Exact F) :
    E.C.fees.total (manifest E.S E.K X) = 0 := by
  induction X using Test.plain_induction with
  | zero => rw [map_zero]; rfl
  | exact => rw [manifest_exact]; rfl
  | add _ _ i j => rw [map_add,fees_add,i,j,add_zero]

namespace Chart

variable (c : E.Chart)

abbrev reel := Kit.rig c.ctx 0

lemma reel_ready : c.reel.Ready := Kit.rig_ready _

def manifestAt (u) (X : Exact E.Ω) :=
  manifest E.S E.K (((X.dil E.D).pull c.emb).shift (-(E.D * u)))

lemma up (v : E.Mode) (u) (X : Exact E.Ω) :
    c.q v u (widen X) =
      c.reel.up (flavor v) (c.manifestAt u X) / E.Z := by
  rw [q,Test.widen_dil,Test.widen_pull,
    ← c.ctx.Q_shift _ _ _ (-(E.D * u)),
    show (fun _ : c.ctx.I => E.D*u + -(E.D*u)) = 0 from funext fun _ => add_neg_cancel _,
    Test.widen_shift,Kit.Q_widen]
  rfl

lemma cold (u) (X : Exact E.Ω) :
    c.q none u X = c.reel.price .cold (c.manifestAt u X) / E.Z := by
  simpa [flavor, c.reel_ready.roll.up_cold] using c.up none u X

lemma bounded (v : E.Mode) : ∃ b, ∀ u X, c.q none u X - c.q v u (widen X) ≤ b := by
  refine ⟨(Fintype.card (Arch E.K) * E.C.fees.total (c.reel.shot 0).cfg +
    c.reel.price (flavor v) 0) / E.Z, fun u X => ?_⟩
  have g : (c.manifestAt u X).Good := good_manifest _ _ _
  have i := c.reel_ready.roll.lower (flavor v) g
  have no : E.C.fees.total (Config.pull c.reel.port (c.manifestAt u X)) = 0 := by
    rw [manifestAt, ← manifest_pull, manifest_fee]
  rw [Reel.trial_cfg, fees_add, no, add_zero] at i
  rw [cold,up,← sub_div,Reel.up]
  exact div_le_div_of_nonneg_right (by linarith only [i]) E.Z_pos.le

end Chart

namespace Trace
variable {τ : E.Trace} {A : Exact E.Ω} {v : E.Mode}

lemma Good.gap_zero (g : τ.Good A) (v) : τ.gap (A.stamp 0) v = 0 := by
  rw [gap,g.zero,g.at_zero,sub_self]

lemma Good.gap_grows (g : τ.Good A) (v) :
    MonotoneOn (fun s => τ.gap (A.dil s) v) (Set.Ici 0) := by
  intro a ha b hb l
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le l
  have i := ((g.dil (a+t)).valid (some v)).stitch
    ((g.dil a).valid _) ((g.dil t).cold) (Test.stitch_widen_dil ..)
  unfold gap
  dsimp only
  rw [g.scale ha,g.scale hb,add_mul]
  rw [g.scale ht] at i
  linarith only [i]

lemma Good.gap_bounded (g : τ.Good A) (v) :
    ∃ b, ∀ s, τ.gap (A.dil s) v ≤ b := by
  obtain ⟨c,r,m⟩ := (g.supported.charts.and g.based.charts).exists
  obtain ⟨b,h⟩ := c.bounded (some v)
  refine ⟨b - τ.earned v, fun s => ?_⟩
  have u : Scoped c (A.dil s) := Scoped.dil_iff.mpr m
  refine le_of_tendsto (((g.dil s).cold.tendsto r u).sub
    (((g.dil s).valid (some v)).tendsto r (Scoped.widen_iff.mpr u))) ?_
  refine .of_forall fun κ => ?_
  rw [bill_cold, bill_eq, ← map_add,credit_some]
  linarith only [h (τ.origin κ) (τ.prolog c κ + A.dil s)]

lemma Good.gap_nonneg (g : τ.Good A) (v) : 0 ≤ τ.gap A v := by
  simpa [g.gap_zero] using g.gap_grows v (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one

lemma Good.cold_bound (g : τ.Good A) (v) : τ.q v (widen A) ≤ τ.p A := by
  cases v
  · simp [p]
  · exact sub_nonneg.mp (g.gap_nonneg _)

lemma Good.gain_limit (g : τ.Good A) (v) :
    Tendsto (fun s => τ.gap (A.dil s) v) atTop (𝓝 (τ.gain A v)) := by
  let f (s) := τ.gap (A.dil (max 0 s)) v
  have m : Monotone f := fun _ _ l =>
    g.gap_grows v (Set.mem_Ici.mpr (le_max_left ..)) (Set.mem_Ici.mpr (le_max_left ..)) (max_le_max le_rfl l)
  have bd : BddAbove (Set.range f) := by
    obtain ⟨b,h⟩ := g.gap_bounded v
    exact ⟨b, Set.forall_mem_range.mpr (fun _ => h _)⟩
  have l : Tendsto (fun s => τ.gap (A.dil s) v) atTop (𝓝 (⨆ s, f s)) := by
    apply (tendsto_atTop_ciSup m bd).congr'
    filter_upwards [eventually_ge_atTop 0] with s hs
    simp [f,max_eq_right hs]
  rwa [gain,l.limUnder_eq]

lemma Good.le_gain (g : τ.Good A) (v) {r : ℝ} (h : 0 ≤ r) :
    τ.gap (A.dil r) v ≤ τ.gain A v :=
  ge_of_tendsto (g.gain_limit v) ((eventually_ge_atTop r).mono fun _ l =>
    g.gap_grows v h (h.trans l) l)

lemma Good.gain_nonneg (g : τ.Good A) (v) : 0 ≤ τ.gain A v := by
  simpa [g.gap_zero] using g.le_gain v le_rfl

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
