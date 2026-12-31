module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ShootTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot.Approx
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.MerGlobal

/-!
# Existence from shooting

Angular approximation, shooting and the global estimates followed by
compactness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot

set_option autoImplicit false

@[expose] public section

section
open scoped VacuumCollapse.Extensions.Matrix

open Ax Filter Chart Engine Ultra Ell.Reg
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {α p R M : ℝ} {k : Rank}

section

private lemma high : Near atTop UIdx.index := near_atTop.mpr ev_index

private lemma exhaust {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Exhaust (r UIdx.index) := Or.inr (high.map hr)

private lemma pass {𝕜 : Type} [RCLike 𝕜] {g : V 4 → Reduced.Mx (Fin 4) 𝕜} {s : Set (V 4)}
    {u f : ℕ → V 4 → k.Ten 𝕜} {v F : V 4 → k.Ten 𝕜}
    (h : NearState s (u UIdx.index) v)
    (eq : ∀ N, Set.EqOn (L k g (u N)) (f N) s)
    (t : ∀ x ∈ s, Tendsto (fun N => f N x) atTop (𝓝 (F x))) :
    Set.EqOn (L k g v) F s := by
  intro x hx
  rw [L_eq]
  have d := h x hx x (.of_forall hx) (.refl _)
  have j := ((halo_std _ _).mp d).map ((LC k (jetTwo g x)).continuous.tendsto _)
  exact tendsto_nhds_unique j ((high.map (t x hx)).tendsto.congr fun _ => (eq _ hx).symm)

end

namespace Screen

open Face

variable {f : V 4 → k.R} {d : Door k}

private lemma domain : screenDom R ⊆ screenDom 0 := fun _ hx => ⟨hx.1, .inl rfl⟩

private lemma cut (h : SOK k 0 f) : SOK k R f where
  symm _ hx := h.symm _ (domain hx)
  near_cd _ hx := h.near_cd _ (domain hx)
  time _ hx := h.time _ (domain hx)
  parity _ hx := h.parity _ (domain hx)

private lemma cutY (b : SBdY α p 0 M f) : SBdY α p R M f where
  bound _ hx := b.bound _ (domain hx)
  holder _ hx _ hy := b.holder _ (domain hx) _ (domain hy)

/-- Global estimate as needed here. -/
def Estimate (k : Rank) (α p R M : ℝ) : Prop :=
  ∀ {C} {u f : V 4 → k.R} {c},
    0 ≤ C → SOK k 0 u → SEq k 0 u f → Outer R u → SBdY α p 0 C f →
    Face.Bound k α C (bc k u c) →
    SBdX α p (R/2) (M*C) u ∧ ‖c‖ ≤ M*C

lemma estimate (k : Rank) [GlobalTheory] (ha : Goodα α) (hp : GoodP p) :
    ∃ M R₀ : ℝ, 20 ≤ R₀ ∧ ∀ R ≥ R₀, Estimate k α p R M := by
  obtain ⟨M, R₀, _, q, h⟩ := GlobalTheory.screen k ha hp
  exact ⟨M, R₀, q, fun R qr {_ _ _ _} pos u e o b =>
    h (.inr qr) pos (cut u) o (by intro; exfalso; linarith)
      (fun _ hx => e (domain hx)) (cutY b)⟩

lemma no_kernel [BoundaryAlgebra] (q : 20 ≤ R) (est : Estimate k α p R M) : NoKernel k R := by
  intro u a h e o z
  have b : Face.Bound k α 0 (bc k u a) := z.symm ▸ Face.Bound.zero ..
  have t := est le_rfl h e o Zone.BdY.zero b
  rw [mul_zero] at t
  refine ⟨fun x hx => ?_, norm_le_zero_iff.mp t.2⟩
  have hb := t.1.bound x ⟨hx.1, .inr (le_trans hx.2 (by linarith))⟩
  have z' : srad x ^ p • u x = 0 := congrArg Prod.fst (norm_le_zero_iff.mp hb)
  exact (smul_eq_zero.mp z').resolve_left
    (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) hx.1) _).ne'

lemma lim_y (h : SOK k 0 f) (x) (hx : x ∈ screenDom 0) :
    Tendsto (fun N => realApprox k N f x) atTop (𝓝 (f x)) :=
  smooth_lim _ fun g => (h.cd _ (g.maps_screen hx)).continuousAt

lemma to_near {p : Hy (Door k)} (h : NearDoor p d) : Near (𝓝 d) p := by
  have h' n := h.2 n n (.refl _)
  refine (Prod.tendsto_iff ..).mpr ⟨tendsto_pi_nhds.mpr fun n => ?_,
    (Prod.tendsto_iff ..).mpr ⟨tendsto_pi_nhds.mpr fun n => ?_,
    (Prod.tendsto_iff ..).mpr ⟨tendsto_pi_nhds.mpr fun n => ?_, (halo_std ..).mp h.1⟩⟩⟩
  · exact (halo_std ..).mp (h' n).1
  · exact (halo_std ..).mp (h' n).2.1
  · exact (halo_std ..).mp (h' n).2.2

lemma shadow_aux {a : Hy Aux} (ha : Ev (‖a‖ ≤ M)) : ∃ b : Aux, Halo b a := by
  have h : Ev (a ∈ Metric.closedBall 0 M) := by simpa
  obtain ⟨b, _, t⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds' (ultra.map @a) h
  exact ⟨b, (halo_std b a).mpr t⟩

lemma match_door [BoundaryTheory] {u : ℕ → V 4 → k.R} {v : V 4 → k.R} {a : ℕ → Aux}
    (hd : OK k d) (h : ∀ N, SOK k 0 (u N))
    (hb : ∀ N, ‖a N‖ ≤ M)
    (e : ∀ N, bc k (u N) (a N) = approxDoor N d)
    (hv : SWeak k 0 v)
    (t : NearState (screenDom 0) (u UIdx.index) v) :
    ∃ b, bc k v b = d := by
  obtain ⟨b, h'⟩ := shadow_aux (a := a UIdx.index) (.of_forall (hb _))
  have nb : Near (𝓝 (bc k v b)) (bc k (u UIdx.index) (a UIdx.index)) :=
    to_near (BoundaryTheory.bc_near (.of_forall (.inl rfl))
      (.of_forall (h _).weak) hv
      (fun x hx y ny hy => t x ⟨hx.ge, .inl rfl⟩ y (hy.mono fun hr => ⟨hr.ge, .inl rfl⟩) ny)
      _ _ h')
  exact ⟨b, tendsto_nhds_unique (nb.tendsto.congr fun _ => e _) (high.map (approx_door_lim hd))⟩

/-- Solution at one level with a bound. -/
lemma solve_at [BoundaryAlgebra] [Kerr.BLTheory] [ReductionTheory]
    (h : SOK k 0 f) (hd : OK k d) (q : 20 ≤ R) (est : Estimate k α p R M)
    (N : ℕ) {C : ℝ} (pos : 0 ≤ C) (b : SBdY α p 0 C (realApprox k N f))
    (c : Face.Bound k α C (approxDoor N d)) :
    ∃ u a, SOK k 0 u ∧ SEq k 0 u (realApprox k N f) ∧ bc k u a = approxDoor N d ∧
      SBdX α p (R/2) (M*C) u ∧ ‖a‖ ≤ M*C := by
  obtain ⟨g, gg, gc⟩ := ((fine_good N).and fine_captures).exists
  obtain ⟨u, a, hu, e, o, m⟩ := truncated ((show (3:ℝ) ≤ 20 by norm_num).trans q)
    (no_kernel q est) gc (angular_screen h gg) (approx_band hd gg)
  exact ⟨_, _, hu, e, m, est pos hu e o b (m.symm ▸ c)⟩

theorem solution [BoundaryAlgebra] [BoundaryTheory] [Kerr.BLTheory]
    [ReductionTheory] [GlobalTheory] [CompactTheory]
    (ha : Goodα α) (hp : GoodP p) (h : SOK k 0 f) (bd : ∃ C, SBdY α p 0 C f) (hd : OK k d) :
    ∃ u a, SOK k 0 u ∧ SEq k 0 u f ∧ bc k u a = d ∧ ∃ C, SBdX α p 0 C u := by
  obtain ⟨M, R₀, q, est⟩ := estimate k ha hp
  obtain ⟨_, bd⟩ := bd
  obtain ⟨D, b⟩ := approx_bd_screen h ha hp bd
  obtain ⟨C, c, pos, le⟩ := ((approx_door_bound ha hd).and
    ((eventually_ge_atTop 0).and (eventually_ge_atTop D))).exists
  have qr (N : ℕ) : R₀ ≤ R₀+N := le_add_of_nonneg_right (by positivity)
  choose u a hu e m bx hb using fun N =>
    solve_at h hd (q.trans (qr N)) (est _ (qr N)) N pos ((b N).mono le) (c N)
  obtain ⟨v, hv, bv, t⟩ := CompactTheory.screen ha hp
    (exhaust ((tendsto_atTop_add_const_left _ R₀ tendsto_natCast_atTop_atTop).atTop_div_const
      (show (0:ℝ) < 2 by norm_num)))
    (u := u UIdx.index) (.of_forall (cut (hu _)).weak) (.of_forall (bx _))
  have E : SEq k 0 v f := pass t e (lim_y h)
  obtain ⟨a', m'⟩ := match_door hd hu hb m hv t
  obtain ⟨w, hw, _, bw, ew, mw⟩ := BoundaryTheory.upgrade ha hp hv bv h E
    (a := a') (m'.symm ▸ hd.polished)
  exact ⟨w, a', hw, ew, mw.trans m', _, bw⟩

end Screen

namespace Bolt

private lemma domain : boltDom R ⊆ boltDom 0 := fun _ hx => ⟨hx.1, .inl rfl⟩
private lemma trim : boltTrim R ⊆ boltTrim 0 := fun _ hx => ⟨hx.1, .inl rfl⟩

private lemma cut {f} (h : BOK k 0 f) : BOK k R f :=
  { h with symm := fun _ hx => h.symm _ (domain hx)
           near_cd := fun _ hx => h.near_cd _ (domain hx)
           both := fun _ hx => h.both _ (domain hx) }

private lemma cutY {f : Pair k} (b : BBdY α 1 0 M f) : BBdY α 1 R M f where
  fst := ⟨fun _ hx => b.fst.bound _ (trim hx),
    fun _ hx _ hy => b.fst.holder _ (trim hx) _ (trim hy)⟩
  snd := b.snd

lemma estimate [GlobalTheory] (ha : Goodα α) :
    ∃ M R₀ : ℝ, 0 < M ∧ 20 ≤ R₀ ∧ ∀ R ≥ R₀, Estimate α R M := by
  obtain ⟨M, R₀, pm, q, h⟩ := GlobalTheory.bolt .m ha
  exact ⟨M, R₀, pm, q, fun R qr {_ _ _} pos _ u e o b =>
    h (.inr qr) ⟨one_pos, le_rfl⟩ pos (cut u) o (by intro; exfalso; linarith)
      ⟨fun _ hx => e.1 (domain hx), e.2⟩ (cutY b)⟩

variable {ε : ℕ → ℝ}

lemma lim_err {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Zone} {r : ℕ → V 4 → E} {x : V 4}
    (z : Z.OK) (t : Tendsto ε atTop (𝓝 0)) (b : ∀ N, Z.BdY α (ε N) (r N)) (hx : x ∈ Z.set) :
    Tendsto (fun N => r N x) atTop (𝓝 0) := by
  have p := z.top_pos hx
  refine squeeze_zero_norm (a := fun N => ε N / Z.top x) (fun N => (le_div_iff₀' p).mpr ?_)
    (by simpa using t.div_const (Z.top x))
  simpa [Zone.yQty, norm_smul, abs_of_pos p] using (b N).bound x hx

/-- The vanishing error on trimmed charts vanishes on both charts. -/
lemma lim_err_pair {r : ℕ → Pair k} (t : Tendsto ε atTop (𝓝 0))
    (b : ∀ N, BBdY α 1 0 (ε N) (r N)) (h : ∀ N, Linked (r N)) :
    (∀ x ∈ boltDom 0, Tendsto (fun N => (r N).1 x) atTop (𝓝 0)) ∧
    (∀ y ∈ wickDom, Tendsto (fun N => (r N).2 y) atTop (𝓝 0)) := by
  have w y (hy : y ∈ wickTrim) := lim_err wickZ_ok t (fun N => (b N).snd) hy
  suffices a : ∀ x ∈ boltDom 0, Tendsto (fun N => (r N).1 x) atTop (𝓝 0) by
    refine ⟨a, fun y hy => ?_⟩
    rcases le_or_gt (rho y) 0.15 with l|l
    · exact w _ l
    obtain ⟨x, hx, rfl⟩ := whirl_surj hy (lt_trans (by norm_num) l)
    rw [← show viaReal k x 0 = 0 from Linked.zero.viaReal hx]
    exact ((cd_viaReal k hx 0).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (a x ⟨hx.1, .inl rfl⟩))).congr
      fun N => (h N).viaReal hx
  intro x hx
  rcases le_or_gt 2.1 (srad x) with l|l
  · exact lim_err (boltZ_ok one_pos) t (fun N => (b N).fst) ⟨l, hx.2⟩
  have o : x ∈ overlap := ⟨hx.1, lt_trans l (by norm_num)⟩
  have m : rho (whirl x) ≤ 0.15 := by rw [rho_whirl o]; linarith
  rw [← show viaWick k x 0 = 0 from Linked.zero.viaWick o]
  exact ((cd_viaWick k o 0).continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (w _ m))).congr fun N => (h N).viaWick o

lemma pass_pair {r u : ℕ → Pair k} {f v : Pair k}
    (hf : BOK k 0 f)
    (h : ∀ N, Engine.BEq k 0 (u N) (approxBolt N f - r N))
    (t : Tendsto ε atTop (𝓝 0))
    (b : ∀ N, BBdY α 1 0 (ε N) (r N)) (hr : ∀ N, Linked (r N))
    (t₁ : NearState (boltDom 0) (u UIdx.index).1 v.1)
    (t₂ : NearState wickDom (u UIdx.index).2 v.2) :
    Engine.BEq k 0 v f := by
  obtain ⟨z₁, z₂⟩ := lim_err_pair t b hr
  refine ⟨pass (u := fun N => (u N).1) t₁ (fun N => (h N).1) (fun x hx => ?_),
    pass (u := fun N => (u N).2) t₂ (fun N => (h N).2) (fun x hx => ?_)⟩
  · exact sub_zero (f.1 x) ▸ (smooth_lim (real k) (bolt_cont hf _ hx.1)).sub (z₁ x hx)
  · exact sub_zero (f.2 x) ▸ (smooth_lim (cplx k) (wick_cont hf _ hx)).sub (z₂ x hx)

theorem solution [Kerr.BLTheory] [ReductionTheory] [ChartTheory] [GlobalTheory] [CompactTheory]
    (ha : Goodα α) {f} (hf : BOK .m 0 f) (bd : ∃ C, BBdY α 1 0 C f) :
    ∃ v, BOK .m 0 v ∧ Engine.BEq .m 0 v f ∧ ∃ C, BBdX α 1 0 C v := by
  obtain ⟨M, R₀, pm, q, est⟩ := estimate ha
  obtain ⟨_, bd⟩ := bd
  obtain ⟨D, b⟩ := approx_bd_bolt hf ha bd
  choose g gg using fun N => (fine_good N).exists
  have s N : Stage (g N) (approxBolt N f) := ⟨angular_bolt hf (gg N), approx_ok hf N⟩
  have qr (N : ℕ) : R₀ ≤ R₀+N := le_add_of_nonneg_right (by positivity)
  have pe (N : ℕ) : (0:ℝ) < 1 / (N+1) := by positivity
  choose u r hu hr br e b' using fun N =>
    truncated ha (abs_nonneg D) pm (lt_of_lt_of_le (by norm_num) (q.trans (qr N)))
      (est _ (qr N)) (s N) ((b N).mono (le_abs_self _)) (pe N)
  have bx N : BBdX α 1 ((R₀+(N:ℕ))/2) (M*(|D|+1)) (u N) := by
    refine (b' N).mono ?_
    gcongr
    exact one_div_le_one_div_of_le zero_lt_one (le_add_of_nonneg_left (by positivity))
      |>.trans (one_div_one ..).le
  obtain ⟨v, hv, bv, t₁, t₂⟩ := CompactTheory.bolt ha
    (exhaust ((tendsto_atTop_add_const_left _ R₀ tendsto_natCast_atTop_atTop).atTop_div_const
      (show (0:ℝ) < 2 by norm_num)))
    (u := u UIdx.index) (.of_forall (cut (hu _)).weak) (.of_forall (bx _))
  have E := pass_pair hf e tendsto_one_div_add_atTop_nhds_zero_nat br (fun N => (hr N).linked) t₁ t₂
  exact ⟨v, CompactTheory.bolt_smooth ha hv bv hf E, E, _, bv⟩

end Bolt

theorem supply [ReductionTheory] [ChartTheory] [BoundaryAlgebra] [BoundaryTheory]
    [Kerr.BLTheory] [GlobalTheory] [CompactTheory] : ShootTheory where
  bolt ha := Bolt.solution ha
  screen := Screen.solution

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Shoot.supply

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot
