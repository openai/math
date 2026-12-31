module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit.Supply
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CorePrep
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Consequences for escape and correction hypotheses

In particular we use the compact stock hypotheses and take shadows.
-/

set_option autoImplicit false

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Cyl Filter Set SmoothBranching.Rig.Zoom Bench Placement
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise Topology
sb_fix_matrix

lemma bounded_x {l : ℕ} {x : Hy (V 4)} (hx : rad x ≐[Budget.level l] 1) :
    ∃ D : Hy (Set (V 4)), Std l D ∧ Ev (IsCompact D ∧ D ⊆ X ∧ x ∈ D) := by
  obtain ⟨A,stdA,_,hA⟩ := Budget.bound_level_iff.mp hx.1
  obtain ⟨B,stdB,b,hB⟩ := Budget.bound_level_iff.mp hx.2
  refine ⟨{z | rad z ≤ A} ∩ {z | B⁻¹ ≤ rad z}, by ustd [stdA,stdB], ?_⟩
  filter_upwards [b,hA,hB] with _ b hA hB
  rw [abs_of_nonneg (rad_nonneg _), abs_one, mul_one] at hA
  rw [abs_one, abs_of_nonneg (rad_nonneg _)] at hB
  exact ⟨(isCompact_rad_le _).inter_right (isClosed_le continuous_const continuous_rad),
    fun _ h => rad_pos_iff.mp ((inv_pos.mpr b).trans_le h.2),
    hA, (inv_le_iff_one_le_mul₀' b).mpr hB⟩

lemma shadow_tracks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l j : ℕ} {K : Hy (Set Param)} {a b : Hy Param}
    {f : Hy (Param → V 4 → E)}
    (sK : Std l K) (sf : Std l f) (sb : Std l b)
    (n : NearAt l (𝓝 b) a) (ha : Ev (a ∈ K)) (hb : Ev (b ∈ K))
    (t : Ev (Tracks j K f)) (g : Hy (V 4 → E)) (e : Ev (g = f a))
    {x : Hy (V 4)} (hx : rad x ≐[Budget.level l] 1) :
    jnorm j (g - f b) x ≺[Budget.level l] 1 := by
  obtain ⟨D,sD,hD⟩ := bounded_x hx
  apply Budget.infinitesimal_level_iff.mpr
  intro ε se p
  have h : Ev (∀ᶠ a' in 𝓝 b, a' ∈ K → ∀ᶠ x in 𝓝ˢ D, |jnorm j (f a' - f b) x| < ε) := by
    filter_upwards [p,hD,t,hb] with _ p hD t hb
    have u := TendsCOn.tendsto_jnorm_sub (fun x h => t _ hb x (hD.2.1 h)) hD.1 le_rfl
    exact eventually_nhdsWithin_iff.mp ((u.abs.eventually_lt_const (by rwa [abs_zero])).curry)
  filter_upwards [n.ev (by ustd [sK,sD,sf,sb,se]) h,hD,ha,e] with _ g hD ha e
  rw [e]
  exact subset_of_mem_nhdsSet (g ha) hD.2.2

section
variable [Zoom] [Depth] [Bench]

lemma Post.clockMirror {d : Hy Kit} (h : Post d) (hs : weak = false) :
    ∃ p g Y, Exit.ClockMirror d p g Y := by
  have r := h.rung
  rw [Rung, ite_eq_right (by simp [hs])] at r
  obtain ⟨u,s,g,info⟩ := r
  obtain ⟨t,ht⟩ := ev_exists.mp info.right
  have sK := s.map Basis.K
  obtain ⟨v,sv,hv,n⟩ := nearAt_of_isCompact sK ((g 1).mono Basis.Good.compact) ht.left
  have reg : Ev (Render.Reg u.hall.cap0 u.hall.period (u.g v)) := by
    filter_upwards [g 1,hv] with _ g hv using g.reg _ hv
  refine ⟨u.hall.period,u.g v,u.Y v,{
    stem := by ustd [s]
    std := by ustd [s,sv]
    period := ?_
    ma := ?_
    echo := reg.mono Render.Reg.echo
    cd := fun j => ?_
    old_echo := ?_
    near := fun j _ hx => shadow_tracks sK (s.map Basis.g) sv n ht.left hv
      ((g j).mono Basis.Good.g) _ ht.right.left hx
    Ystd := by ustd [s,sv]
    clock := ?_
    short := ?_
    Ycd := fun j => ?_
    old_Ycd := fun j => ?_
    old_Yecho := ?_
    Ynear := fun j _ hx => shadow_tracks sK (s.map Basis.Y) sv n ht.left hv
      ((g j).mono Basis.Good.Y) _ ht.right.right hx
  }⟩
  · filter_upwards [info.left,reg,h.period_eq] with _ a rg e using ⟨rg.hp,e.symm ▸ a⟩
  · filter_upwards [g 1,hv] with _ g hv using g.damped _ hv
  · filter_upwards [g j,hv] with _ g hv _ hx using (g.g _ hv _ hx).contDiffAt
  · filter_upwards [g 1,ht] with _ g h
    rw [h.2.1]; exact (g.reg _ h.1).echo
  · filter_upwards [g 1,hv] with _ g hv using g.clock _ hv
  · filter_upwards [g 1,hv] with _ g hv ε pos
    obtain ⟨δ,p,k⟩ := g.short ε pos
    exact ⟨δ,p,k _ hv⟩
  · filter_upwards [g j,hv] with _ g hv using (g.clock _ hv).cd
  · filter_upwards [g j,ht] with _ g h
    rw [h.2.2]; exact (g.clock _ h.1).cd
  · filter_upwards [g 1,ht] with _ g h
    rw [h.2.2]; exact (g.clock _ h.1).echo

public lemma Post.exit_strong [Early] [Brief] {d : Hy Kit} (h : Post d)
    (hs : weak = false) : Exit.Input.Strong d where
  toStrongBase := h.strongBase hs
  mirror := h.clockMirror hs
  cavity := (h.strongTests hs).mono Kit.StrongTests.cavity
  clock := (h.strongTests hs).mono Kit.StrongTests.clock
  amp hi := by tempoB [h.amplitude hi]
  sparse_charge := by
    obtain ⟨B,hB⟩ := ev_exists.mp (h.charge_bound hs)
    have g : Ev (1 ≤ B ∧ B ≤ budget) := hB.left
    exact ⟨B, by tempoB [g,budget_tick], g.left.and hB.right⟩

public lemma Post.exit_weak [Brief] {d : Hy Kit} (h : Post d)
    (hw : weak = true) : Exit.Input.Weak d where
  toWeakBase := h.weakBase hw
  mirror := by
    have r := h.rung
    rw [Rung, ite_eq_left hw] at r
    obtain ⟨a,s,w,u⟩ := r
    obtain ⟨t,ht⟩ := ev_exists.mp u
    have sK := s.map KitFamily.K
    obtain ⟨v,sv,hv,n⟩ := nearAt_of_isCompact sK ((w 0).mono fun h => h.steady.compact) ht.left
    refine ⟨period,(a.d v).g,{
      stem := period_std
      std := by ustd [s,sv]
      period := period_pos.and (h.period_eq.mono fun e => dvd_of_eq e.symm)
      ma := ?_
      echo := ?_
      cd := fun j => ?_
      old_echo := h.period_eq.and h.echo |>.mono fun z => z.1 ▸ z.2
      near := fun j _ hx => shadow_tracks sK (s.map (fun a t => (a.d t).g)) sv n ht.left hv
        ((w j).mono fun h => h.steady.g) _ (ht.right.mono fun e => congrArg _ e) hx
    }⟩
    · filter_upwards [w 0,hv] with _ g hv using (g.weak _ hv).damped
    · filter_upwards [w 0,hv] with _ g hv
      have e : (a.d v).period = period := (g.inside _ hv).period
      exact e ▸ (g.weak _ hv).reg.echo
    · filter_upwards [w j,hv] with _ g hv _ hx using (g.steady.g _ hv _ hx).contDiffAt

/-! ## Ground families -/

omit [Zoom] [Depth] in
lemma sameCaps [Brief] : Ev (Render.SameCutKind cap cap0) :=
  caps.mono fun z => by
    obtain ⟨p, h, u|u⟩ := z
    · exact Or.inl ⟨⟨p, h.trans u⟩, p.trans h, u⟩
    · exact Or.inr ⟨u, u.trans h⟩

public lemma Sweep.ground [Brief] {a : Hy Lot} (h : Sweep a) :
    Solve.Ground period cap a.K (fun t => (a.d t).g) (fun t => panelField (a.d t)) where
  p_std := period_std
  α_std := cap_std
  hp := period_pos
  hα := sameCaps.mono Render.SameCutKind.left
  compact := h.compact
  g_cont := by
    apply Solve.slickOn_of_tracks (fun n => (h.steady n).mono KitFamily.Steady.g) period_pos
    · apply ev_forall.mpr
      intro t
      apply ev_imp.mpr
      intro ht
      have g := h.spot ht
      filter_upwards [g.echo,g.period_eq] with _ ech e using e ▸ ech
    · exact ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
        (h.spot ht).reg.mono fun g => g.cd.at_zero
  b_cont := Solve.slickOn_of_tracks h.blocks period_pos
    (ev_forall.mpr fun _ => ev_imp.mpr fun ht => (h.spot ht).block_good.left)
    (ev_forall.mpr fun _ => ev_imp.mpr fun ht => (h.spot ht).block_good.right.left)
  station n := by
    obtain ⟨C,s,g⟩ := h.grove n
    refine ⟨C,s,?_⟩
    filter_upwards [g,caps,sameCaps] with _ g caps same
    refine ⟨g.1,fun x hx => ?_,g.2.2⟩
    obtain ⟨r,m,e,p,b⟩ := g.2.1 _ hx
    exact ⟨r.mono same caps.2.1.le,m,e,p,b⟩

end

/-! ## Geometric vacuum identity -/

public lemma Optic.ricFlat_of_reg [EAlg.GeometryAPI] {c : ℝ} {p : ℕ} {g : Fabric}
    (h : Render.Reg c p g) : Optic.RicFlat c g := by
  intro z hz hlt
  have le : 2 ≤ Render.coreLevel := by
    rw [Render.coreLevel_eq, Render.baseLevel_eq]
    decide
  have cd : ContDiffAt ℝ 2 g z := (h.cd.contDiffAt hz).of_le (by exact_mod_cast le)
  have v := h.vac _ ⟨hz,hlt⟩
  have nz : rad z ^ 2 ≠ 0 := pow_ne_zero _ (rad_pos_iff.mpr hz).ne'
  rw [Render.grav_physical hz, smul_eq_zero, or_iff_right nz] at v
  have eq := (EAlg.ein_zero cd (h.good _ hz).det_ne 0).mp v
  rwa [zero_smul] at eq

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
