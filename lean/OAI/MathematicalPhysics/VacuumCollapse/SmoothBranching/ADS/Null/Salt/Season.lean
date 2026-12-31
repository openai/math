module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt.Stencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyExtra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BudgetPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsBra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum

/-!
# Transfer properties under superposition

* `Seed` describes an elementary estimate with parameters including
  time location and a sharp frequency ceiling.
* We deduce a list of properties not referring to these parameters
  (`Pass`), and show this list is sum-stable.
* This gives `TieAtomAPI` and (conditional on the exact
  implementation below) `TieTransferAPI`
  and `ShortTie`, via a criterion on the blocks: `Garden`.
* Finally we establish `Garden`, using Stencil for the key coefficients
  and bandwidths; the other main ingredient is time-locality, proved
  using compact windows inserted near the kernel support.

Compare ADS Xflat (quantization, estimates on T), Y setup
(bandwidth commutations). For bandwidth transfer our approach
has been to work directly with vector field words and Fréchet
bandwidth criteria; cf. `T_pour_width`, `Recipe.bw`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.Auction Ultra.Grow
local notation "R" => SmoothBranching.ADS.Action.reflectState (SmoothBranching.ADS.Reflection.wall)

section

open Ultra RM Years Action Micro Filter Leak
open scoped FastInstances FastInstances.Normed
open scoped Years.TimePrice RM.BudgetPrice

section
variable {F G : Block}

theorem bil_zero : IsBilinearMap ℂ (0 : Block) := by
  constructor <;> intros <;> simp only [Pi.zero_apply, add_zero, smul_zero]

theorem bil_add (h : IsBilinearMap ℂ F) (g : IsBilinearMap ℂ G) : IsBilinearMap ℂ (F + G) := by
  constructor <;> intros <;>
    simp only [Pi.add_apply, h.add_left, h.add_right, h.smul_left, h.smul_right,
      g.add_left, g.add_right, g.smul_left, g.smul_right, smul_add]
  all_goals exact add_add_add_comm ..

theorem bil_smul (h : IsBilinearMap ℂ F) (c : ℂ) : IsBilinearMap ℂ (c • F) := by
  constructor <;> intros <;>
    simp only [Pi.smul_apply, h.add_left, h.add_right, h.smul_left, h.smul_right, smul_add]
  all_goals exact smul_comm ..

end

def reflect (F : Block) : Block :=
  let r := reflectState .wall
  fun x y => r (F (r x) (r y))

theorem reflect_bilinear {F : Block} (h : IsBilinearMap ℂ F) :
    IsBilinearMap ℂ (reflect F) := by
  constructor <;> intros <;>
    simp only [reflect, map_add, map_smul, h.add_left, h.add_right, h.smul_left, h.smul_right]

section
variable [Period] [MirrorOK]

theorem wall_lam {j i} (h : (R).get j i ≠ 0) : lam j.1 ≤ 7 * lam i.1 := by
  obtain ⟨ht,hd,-⟩ := MirrorOK.state.support _ h
  have hd' : (S3.deg j.1.2 : ℝ) ≤ S3.deg i.1.2 + 6 := by exact_mod_cast hd
  have gs : slam j.1.2 ≤ 7 * slam i.1.2 := by
    unfold slam; linarith only [hd', Nat.cast_nonneg (α := ℝ) (S3.deg i.1.2)]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (lam_pos _).le)
  rw [mul_pow, lam_sq, lam_sq, ht]
  linarith only [pow_le_pow_left₀ (slam_pos _).le gs 2, sq_nonneg (tau i.1.1)]

theorem wall_pane [GalaxyAPI] (i : Pane) (x : StateField) :
    pane i (R x) = R (pane i x) := by
  have he : R ⊚ pane i = pane i ⊚ R :=
    MirrorOK.state.scalar _ (pane_narrow i).memLp
  rw [← (pane_narrow i).rowFin.mul_ap R, ← he, (MirrorOK.state.rowFin _).mul_ap]

end

section
variable [Request] [Design] [Scene]
variable {x y : Hy StateField} {a t : Hy ℝ} {i : HPane}

section
variable [MirrorOK]

omit [Request] [Design] [Scene] in
theorem wall_omb (b : Budget) : OMB b 1 1 R 1 :=
  RMB.of_mbd (.of_forall (MirrorOK.state.mbd _))

omit [Request] [Design] [Scene] in
theorem wall_ap {b : Budget} (hx : OBall b 1 x a) : OBall b 1 (R x) a :=
  (wall_omb b).rbd.ap₁ hx

theorem wall_moot (hx : Moot x) : Moot (R x) := by
  simpa only [one_mul] using (wall_omb coarse).rbd.ap_right hx

theorem wall_agree [GalaxyAPI] (hx : Agree x 0 i) : Agree (R x) 0 i := by
  rw [agree_zero_iff] at *
  intro j h
  simp only [wall_pane]
  exact wall_moot (hx j h)

theorem Lid.wall (hx : Lid a x) : Lid a (R x) := by
  obtain ⟨q,hq,hx⟩ := hx
  refine ⟨7 * q, by ugrow [hq], ?_⟩
  filter_upwards [hx] with _ hx j hj
  obtain ⟨i,he,hi⟩ := exists_of_ap_ne hj
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 7)]
  exact (wall_lam he).trans (mul_le_mul_of_nonneg_left (hx _ hi) (by norm_num))

end

theorem moot_pane [GalaxyAPI] (hx : Moot x) (j : HPane) : Moot (pane j x) :=
  agree_zero_iff.mp (agree_of_moot hx) _ .rfl

theorem axes_pp {l p : Hy ℝ} (h : Axes l p) : Axes p p :=
  ⟨h.p_lo, h.p_hi, h.p_lo, h.p_hi⟩

/-! ## Properties -/

def Low (F : Hy Block) : Prop :=
  ∀ {x y : Hy StateField} {l p : Hy ℝ}, Seasoned x → Bw l p y → FullBw p p (F x y)

variable [Pace] [Span]

/-- Properties of a local block, with center time `t`. -/
structure Seed (t : Hy ℝ) (F : Hy Block) : Prop where
  bil : Ev (IsBilinearMap ℂ F)
  lid (x y : Hy StateField) : Lid (P t) (F x y)
  cost {x y : Hy StateField} {a b : Hy ℝ} (hx : OBall faint 1 x a) (hy : OBall faint 1 y b) :
    OBall faint 1 (F x y) (a * b * P t ^ 7)
  low : Low F
  bw {x y : Hy StateField} {l p : Hy ℝ} (hx : Bw l p x) (hy : Bw l p y) :
    FullBw l p (F x y)
  far {x y : Hy StateField} {i : HPane} (hx : Seasoned x) (hy : Seasoned y)
      (hi : FarArc (mark i) t) :
    Moot (pane i (F x y))
  miss {x y : Hy StateField} {i : HPane} (hx : Seasoned x) (hy : Seasoned y)
      (hi : ¬ FarArc (mark i) t) (h : Agree x 0 i ∨ Agree y 0 i) :
    Moot (F x y)

/-- Properties to be preserved by sums. -/
structure Pass (F : Hy Block) : Prop extends Transfer F where
  low : Low F
  short (h : Ev (∀ t, P t ≤ m ^ (-0.01 : ℝ))) {x y : Hy StateField} {a b : Hy ℝ}
      (hx : OBall faint 1 x a) (hy : OBall faint 1 y b) :
    OBall faint 1 (F x y) (m ^ (-0.07 : ℝ) * a * b)

variable {F G : Hy Block}

namespace Seed

theorem zero : Seed t 0 where
  bil := .of_forall bil_zero
  lid _ _ := .zero
  cost _ _ := .zero
  low _ hy := .zero (axes_pp hy.axes)
  bw hx _ := .zero hx.axes
  far _ _ _ := by simp only [Pi.zero_apply, map_zero]; exact .zero
  miss _ _ _ _ := .zero

theorem add (h : Seed t F) (g : Seed t G) : Seed t (F + G) where
  bil := (h.bil.and g.bil).mono fun e => bil_add e.1 e.2
  lid x y := (h.lid x y).add (g.lid x y)
  cost hx hy := (h.cost hx hy).add (g.cost hx hy)
  low hx hy := (h.low hx hy).add (g.low hx hy)
  bw hx hy := (h.bw hx hy).add (g.bw hx hy)
  far hx hy hi := by
    simp only [Pi.add_apply, map_add]
    exact (h.far hx hy hi).add (g.far hx hy hi)
  miss hx hy hi ha := (h.miss hx hy hi ha).add (g.miss hx hy hi ha)

theorem smul (h : Seed t F) (c : ℂ) : Seed t (c • F) where
  bil := h.bil.mono fun e => bil_smul e c
  lid x y := (h.lid x y).smul c
  cost hx hy := by simpa only [one_mul, Pi.smul_apply] using ((h.cost hx hy).smul (a := c) (.const _))
  low hx hy := (h.low hx hy).smul_const c
  bw hx hy := (h.bw hx hy).smul_const c
  far hx hy hi := by
    simp only [Pi.smul_apply, map_smul]
    simpa only [one_mul] using (h.far hx hy hi).smul (a := c) (.const _)
  miss hx hy hi ha := by
    simpa only [one_mul, Pi.smul_apply] using (h.miss hx hy hi ha).smul (a := c) (.const _)

theorem reflect [GalaxyAPI] [BandAPI] [RoughAPI] [MirrorOK] (h : Seed t F) :
    Seed t (reflect F) where
  bil := h.bil.mono fun e => reflect_bilinear e
  lid _ _ := (h.lid _ _).wall
  cost hx hy := wall_ap (h.cost (wall_ap hx) (wall_ap hy))
  low hx hy := (h.low (wall_ap hx) (hy.wall MirrorOK.state)).wall MirrorOK.state
  bw hx hy := (h.bw (hx.wall MirrorOK.state) (hy.wall MirrorOK.state)).wall MirrorOK.state
  far hx hy hi := by
    simp only [Salt.reflect, wall_pane]
    exact wall_moot (h.far (wall_ap hx) (wall_ap hy) hi)
  miss hx hy hi ha :=
    wall_moot (h.miss (wall_ap hx) (wall_ap hy) hi (ha.imp wall_agree wall_agree))

theorem congr (h : Seed t F) (e : Ev (F = G)) : Seed t G := by
  have q (x y : Hy StateField) : Ev (F x y = G x y) := e.mono fun e => congrFun (congrFun e _) _
  exact {
    bil := by filter_upwards [e, h.bil]; rintro _ e; rw [e]; exact id
    lid x y := (h.lid x y).congr (q _ _)
    cost hx hy := (h.cost hx hy).congr (q _ _)
    low hx hy := (h.low hx hy).congr (q _ _)
    bw hx hy := (h.bw hx hy).congr (q _ _)
    far hx hy hi := (h.far hx hy hi).congr ((q _ _).mono fun e => congrArg _ e)
    miss hx hy hi ha := (h.miss hx hy hi ha).congr (q _ _)
  }

end Seed

section
variable [Timing] [GoodSpan]

theorem p_lo (t : Hy ℝ) : 1 ≲ P t := by price [Timing.P_lower t]
theorem p_hi (t : Hy ℝ) : P t ≲[coarse] 1 := by price [Timing.P_upper t]
theorem p_axes (t : Hy ℝ) : Axes (P t) (P t) :=
  ⟨faint.of_bound (p_lo t), p_hi t, faint.of_bound (p_lo t), p_hi t⟩

end

section
variable [BandAPI] [Timing] [GoodSpan]

/-- Sum over a potentially growing family. -/
theorem pass_sum {J : Type} {s : Hy (Finset J)} (f : Hy (J → Block)) (hs : s.card ≲[faint] 1)
    (h : ∀ j : Hy J, Ev (j ∈ s) → Pass (f j)) :
    Pass (fun x y => ∑ j ∈ s, f j x y) := by
  have hc := hs.mono subf
  exact {
    bound hx hy := rball_sum hs fun j hj => (h j hj).bound hx hy
    motif hx hy k := motif_sum hc fun j hj => (h j hj).motif hx hy k
    moot hx hy hm := rball_sum hc fun j hj => (h j hj).moot hx hy hm
    near hx hy hn i hi := by
      simp only [map_sum]
      exact rball_sum hc fun j hj => (h j hj).near hx hy hn i hi
    around hx hy hn i hi := by
      simp only [map_sum]
      exact rball_sum hc fun j hj => (h j hj).around hx hy hn i hi
    agree hx hy hx' hy' ax ay i hi := by
      simp only [← Finset.sum_sub_distrib, map_sum]
      exact rball_sum hc fun j hj => (h j hj).agree hx hy hx' hy' ax ay i hi
    crude hx hy ha hb hn k := motif_sum hs fun j hj => (h j hj).crude hx hy ha hb hn k
    local_bw hx hy hn := band_sum hs (p_axes _) fun j hj => (h j hj).local_bw hx hy hn
    tail hx hy hn _ hr u := by
      simp only [map_sum]
      exact rball_sum hc fun j hj => (h j hj).tail hx hy hn hr u
    bw hx hy := band_sum hs hx.axes fun j hj => (h j hj).bw hx hy
    low hx hy := band_sum hs (axes_pp hy.axes) fun j hj => (h j hj).low hx hy
    short ht _ _ _ _ hx hy := rball_sum hs fun j hj => (h j hj).short ht hx hy
  }

end

omit [Pace] [Span] in
theorem motif_change {b : Budget} {k : ℕ} {c : Hy ℝ} (h : MotifOver k b a x)
    (e : Ev (x = y)) (ha : a ≲[b] c) : MotifOver k b c y where
  conorm w := by
    filter_upwards [h.conorm w, e] with _ h e
    rwa [← e]
  bound w hw := ((h.bound w hw).congr (e.mono fun e => congrArg _ e)).trans ha

theorem Pass.congr [GalaxyAPI] (h : Pass F) (e : Ev (F = G)) : Pass G := by
  have q (x y : Hy StateField) : Ev (F x y = G x y) := e.mono fun e => congrFun (congrFun e _) _
  exact {
    bound hx hy := (h.bound hx hy).congr (q _ _)
    motif hx hy k := motif_change (h.motif hx hy k) (q _ _) .rfl
    moot hx hy g := (h.moot hx hy g).congr (q _ _)
    near hx hy g := (h.near hx hy g).congr (q _ _)
    around hx hy g := (h.around hx hy g).congr (q _ _)
    agree hx hy hx' hy' ax ay := (h.agree hx hy hx' hy' ax ay).congr (q _ _) (q _ _)
    crude hx hy ha hb g k := motif_change (h.crude hx hy ha hb g k) (q _ _) .rfl
    local_bw hx hy g := (h.local_bw hx hy g).congr (q _ _)
    tail hx hy g _ hr u := (h.tail hx hy g hr u).congr ((q _ _).mono fun e => congrArg _ e)
    bw hx hy := (h.bw hx hy).congr (q _ _)
    low hx hy := (h.low hx hy).congr (q _ _)
    short ht _ _ _ _ hx hy := (h.short ht hx hy).congr (q _ _)
  }

/-! ## Deriving the transfer properties -/

namespace Seed

variable {x' y' : Hy StateField}
variable (h : Seed t F)
include h

section
variable [GalaxyAPI]

theorem miss_pane (hx : Seasoned x) (hy : Seasoned y) (g : Agree x 0 i ∨ Agree y 0 i) :
    Moot (pane i (F x y)) := by
  by_cases hi : FarArc (mark i) t
  · exact h.far hx hy hi
  · exact moot_pane (h.miss hx hy hi g) _

theorem agree (hx : Seasoned x) (hy : Seasoned y) (hx' : Seasoned x') (hy' : Seasoned y')
    (ax : Agree x x' i) (ay : Agree y y' i) :
    Agree (F x y) (F x' y') i := by
  intro j hj
  refine ((h.miss_pane (hx.sub hx') hy (.inl (ax.sub_zero_right.center hj))).add
    (h.miss_pane hx' (hy.sub hy') (.inr (ay.sub_zero_right.center hj)))).congr ?_
  filter_upwards [h.bil] with _ hb
  rw [← map_add]
  exact congrArg _ (eq_sub_of_add_eq <| by
    rw [add_assoc, ← hb.add_right, sub_add_cancel, ← hb.add_left, sub_add_cancel])

end

variable [Timing] [GoodSpan]

theorem seasoned (hx : Seasoned x) (hy : Seasoned y) : Seasoned (F x y) := by
  obtain ⟨_, ha, hx⟩ := seasoned_price hx
  obtain ⟨_, hb, hy⟩ := seasoned_price hy
  exact ((h.cost hx hy).mono subf).trans (by aprice [p_hi t, ha, hb])

variable [PaneAPI]

theorem near_price (hx : Seasoned x) (hy : Seasoned y) (g : Around x i ∨ Around y i) :
    P t ≲ P (mark i) ∨ Moot (F x y) := by
  let j : HPane := (mark_near t).choose
  have hj : Ev (arc t (mark j) ≤ 1) :=
    .of_forall ((mark_near t).choose_spec.trans
      ((div_le_self paneStep_pos.le one_le_two).trans paneStep_le))
  have hj' : ¬ FarArc (mark j) t := by
    intro e
    obtain ⟨_,he,hg⟩ := ((e.symm.large 1).and hj).exists_point
    exact he.not_ge hg
  by_cases hn : Halo i j
  · left
    have ht : Ev (arc t (mark i) ≤ d ^ (-4 : ℝ)) := by
      have hh := show arc (mark j) (mark i) ≲ d ^ (-2 : ℝ) from hn.symm
      have : Ev (arc t (mark i) ≤ 1 + arc (mark j) (mark i)) :=
        hj.mono fun e => (arc_triangle _ (mark j) _).trans (by gcongr)
      price [this, hh]
    exact (.trans (.of_le (.of_forall (P_pos _).le) (Timing.drift _ _ ht).left)
      (by ugrow []))
  · exact .inr (h.miss hx hy hj' (g.imp (fun k => k.away hn) (fun k => k.away hn)))

theorem tail (hx : Seasoned x) (hy : Seasoned y) (g : Around x i ∨ Around y i)
    (hr : P (mark i) ≺ a) (s : ℝ) :
    RBall coarse.Little (full s) (projOp {j | |a| ≤ lam j.1} (F x y)) 1 := by
  rcases h.near_price hx hy g with hp | hm
  · exact (RBall.zero).congr (((h.lid x y).widen hp).tail hr |>.mono fun e => e.symm)
  · obtain ⟨_,hg,hb⟩ := (h.lid x y).mote (p_hi _) hm s
    exact ⟨_, hg.mono (fun h => h.proj _), hb⟩

variable [BandAPI]

theorem local_bw (hx : Seasoned x) (hy : Seasoned y) (g : Around x i ∨ Around y i) :
    FullBw (P (mark i)) (P (mark i)) (F x y) :=
  (h.near_price hx hy g).elim
    (fun hp => (h.lid x y).bw (h.seasoned hx hy) (p_axes _) (faint.of_bound hp))
    (fun hm => (h.lid x y).bw_moot (p_hi _) hm (p_axes _))

theorem crude {b : Hy ℝ} (hx : OBall faint 1 x a) (hy : OBall faint 1 y b)
    (ha : a ≐[coarse] 1) (hb : b ≐[coarse] 1) (g : Around x i ∨ Around y i) (k : ℕ) :
    MotifOver k faint (a * b * P (mark i) ^ (20 + k)) (F x y) := by
  have sx := (hx.mono subf).trans ha.1
  have sy := (hy.mono subf).trans hb.1
  have sc : 1 ≲[coarse] a * b * P (mark i) ^ 20 := by aprice [ha,hb,p_lo (mark i)]
  have sz : OBall faint 1 (F x y) (a * b * P (mark i) ^ 20) := by
    rcases h.near_price sx sy g with hp | hm
    · exact (h.cost hx hy).trans (by aprice [hp,p_lo (mark i)])
    · exact RBall.iff.mpr ⟨hm.fits, by aprice [sc,hm.norm]⟩
  simpa only [pow_add, mul_comm, mul_left_comm, mul_assoc] using
    (h.local_bw sx sy g).bw.motif_amp sz sc k

variable [GalaxyAPI]

theorem pass : Pass F where
  bound hx hy := (h.cost hx hy).trans (by price [Timing.P_upper t])
  motif hx hy k := ((h.lid _ _).bw (h.seasoned hx hy) (p_axes _) .rfl).bw.motif k
  moot hx hy hm := moot_of_agree_zero fun _ =>
    agree_zero_iff.mpr fun _ _ => h.miss_pane hx hy (hm.imp agree_of_moot agree_of_moot)
  near hx hy hn j hj := h.miss_pane hx hy (hn.imp (fun g => g.away hj) (fun g => g.away hj))
  around hx hy hn j hj := h.miss_pane hx hy (hn.imp (fun g => g.away hj) (fun g => g.away hj))
  agree := h.agree
  crude := h.crude
  local_bw := h.local_bw
  tail hx hy hn _ := h.tail hx hy hn
  bw := h.bw
  low := h.low
  short ht _ _ _ _ hx hy := (h.cost hx hy).trans (by price [ht.all t])

theorem stamp : TieStamp t F :=
  { h.pass.toTransfer with far hx hy _ hi := h.far hx hy hi }

end Seed

/-! ## Two final consequences -/

theorem Pass.short_bound (h : Pass F) (g : Ev (∀ t, P t ≤ m ^ (-0.01 : ℝ))) :
    Ev (∀ (x y : StateField) (a b : ℝ), Ball 1 x a → Ball 1 y b →
      Ball 1 (F x y) (m ^ (-0.5 : ℝ) * a * b)) := by
  simp only [ev_forall, ev_imp]
  intro x y a b hx hy
  obtain ⟨c,hc,hp⟩ := h.short g (.of_ball hx) (.of_ball hy)
  have ha : Ev (0 ≤ a) := hx.mono fun h => h.nonneg
  have hb : Ev (0 ≤ b) := hy.mono fun h => h.nonneg
  have hl : Ev (c ≤ m ^ (-0.5 : ℝ) * a * b) := by price [ha,hb,hp]
  exact (hc.and hl).mono fun h => h.1.mono h.2

theorem Pass.moot_gap [Tie] [TieAPI] [BandAPI] (h : Pass (fun x y => tie x y))
    {l p r : Hy ℝ} (hx : Bw l p x) (hy : Seasoned y)
    (hr : p ≺[faint] r) (hm : Moot (projOp {i | |tau i.1.1| ≤ |r|} y)) :
    Moot (tie x y) := by
  let u : Hy ℝ := |r| / 2 ^ 40
  let x' : Hy StateField := projOp {i | u ≤ 1 + |tau i.1.1|} x
  let y' : Hy StateField := projOp {i | |tau i.1.1| ≤ |r|} y
  have hm' : Moot x' := by
    refine time_moot hx (a := u/2) (by unfold u; aprice [hr]) (.of_forall fun i hi => ?_)
    change u ≤ 1 + |tau i.1.1| at hi
    rw [abs_of_nonneg (by unfold u; positivity)]
    linarith only [hi, abs_tau_le i.1.1, one_le_tlam i.1.1]
  change Moot y' at hm
  have g : Moot (tie (x - x') y' + tie x' y) :=
    (h.moot (hx.oball.sub hm'.bound) hm.bound (.inr hm)).add
      (h.moot hm'.bound hy (.inl hm'))
  refine g.congr (.of_forall ?_)
  intro i
  have he : tie (x - x') (y - y') = 0 := by
    refine TieAPI.separate u (fun j hj => sub_eq_zero.mpr (projOp_mem _ ?_).symm)
      (fun j hj => sub_eq_zero.mpr (projOp_mem _ ?_).symm)
    · exact hj
    change |tau j.1.1| ≤ |r|
    unfold u at hj
    linarith only [hj]
  rw [map_sub, sub_eq_zero] at he
  rw [← he, ← LinearMap.add_apply, ← map_add, sub_add_cancel]

end

/-! ## The accompanying transposed block

We set up formulas, with both the direct and transposed operators built
from the same template. For now we also give an assembly-reduction:
everything about transfer follows from

* `PairFormula`: that the tie and its transpose are assembled this way;
* `Garden`: that the blocks are seeds;
* `TieAPI`: exact support and symmetry.

These inputs are proved separately.
-/

section
variable [Period]

def mix (A B C : SaltOp) (K L : TieTensor) : Block :=
  (2 : ℂ)⁻¹ • (pack true A B C K + pack false A B C L)

theorem mix_bilinear (A B C : SaltOp) (K L : TieTensor) :
    IsBilinearMap ℂ (mix A B C K L) :=
  bil_smul (bil_add (pack_bilinear ..) (pack_bilinear ..)) _

end

variable [Request] [Design]

section
variable [Moment] [Horizon] [StagePt] [TieSym]

def coBlock (s : Tile) (k p q : ℝ) : Block := by
  classical
  exact if s.Ties k p q then
      mix (cutT p) (cut k) (cutT q)
        (turn (tieKernel s k q)) (turn (turn (tieKernel s k p)))
    else 0

attribute [irreducible] coBlock

theorem coBlock_bilinear (s : Tile) (k p q : ℝ) :
    IsBilinearMap ℂ (coBlock s k p q) := by
  rw [coBlock]
  split
  · exact mix_bilinear ..
  · exact bil_zero

variable {s : Tile} {k p q : ℝ}

theorem block_pos (h : s.Ties k p q) :
    tieBlock s k p q =
      mix (cut k) (cutT p) (cutT q)
        (tieKernel s k p) (tieKernel s k q) := by
  funext x y
  rw [tieBlock, ite_eq_left h]
  rfl

theorem co_pos (h : s.Ties k p q) :
    coBlock s k p q =
      mix (cutT p) (cut k) (cutT q)
        (turn (tieKernel s k q)) (turn (turn (tieKernel s k p))) := by
  rw [coBlock, ite_eq_left h]

theorem block_neg (h : ¬ s.Ties k p q) : tieBlock s k p q = 0 :=
  funext fun _ => funext fun _ => tieBlock_zero (.inl h) _ _

theorem co_neg (h : ¬ s.Ties k p q) : coBlock s k p q = 0 := by
  rw [coBlock, ite_eq_right h]

end

abbrev Stock := Tile → ℝ → ℝ → ℝ → Block

variable [Scene] [Mosaic]

section
variable [UIdx]

/-- Sum all the blocks and their reflections. -/
def collect (f : Stock) : Block :=
  ∑ k ∈ dyads, ∑ p ∈ dyads, ∑ q ∈ dyads, ∑ s ∈ tiles k,
    (f s k p q + reflect (f s k p q))

theorem collect_apply (f : Stock) (x y : StateField) :
    collect f x y =
      ∑ k ∈ dyads, ∑ p ∈ dyads, ∑ q ∈ dyads, ∑ s ∈ tiles k,
        (f s k p q + reflect (f s k p q)) x y := by
  simp only [collect, Finset.sum_apply]

end

/-- Both formulas simultaneously. -/
class PairFormula [Stage] [TieSym] [Tie] : Prop where
  exact : Ev (∀ [Horizon],
    (fun x y => tie x y) = collect tieBlock ∧
    (fun x y => coTie x y) = collect coBlock)

/-- Seed condition on an elementary family. -/
def Plant [Pace] [Span] (f : Hy Stock) : Prop :=
  ∀ {s : Hy Tile} {k p q : Hy ℝ}, Ev (1 ≤ k ∧ 1 ≤ p ∧ 1 ≤ q ∧ s ∈ tiles k) →
    Seed s.center.1 (f s k p q)

/-- Both seed conditions. -/
class Garden [Stage] [TieSym] [Pace] : Prop where
  both [Span] [GoodSpan] : Plant tieBlock ∧ Plant coBlock

theorem formula [Stage] [TieSym] [Tie] [PairFormula] : TieFormula where
  tie_eq := PairFormula.exact.mono fun h _ x y =>
    (congrFun (congrFun h.1 x) y).trans (collect_apply ..)

variable [Pace]

theorem atom [Stage] [TieSym] [Garden]
    [Timing] [BandAPI] [GalaxyAPI] [PaneAPI] : TieAtomAPI where
  block_stamp h := (Garden.both.1 h).stamp

variable [Sparse] [MosaicOK]

theorem tile_count {k : Hy ℝ} (hk : Ev (1 ≤ k)) : (tiles k).card ≲[faint] 1 := by
  have hc : Ev ((tiles k).card ≤ Yperiod * d⁻¹) :=
    (MosaicOK.count.and hk).mono fun h => h.1 _ h.2
  have ha : Ev (0 ≤ ((tiles k).card : ℝ)) := .of_forall (Nat.cast_nonneg _)
  have hy : Yperiod ≲[faint] 1 := period_cost
  price [hc, ha, hy, Yperiod_bounds]

variable [Timing] [BandAPI] [GalaxyAPI] [PaneAPI] [RoughAPI] [MirrorOK]
  [DyadAPI] [CutAPI]

theorem pass_collect [Span] [GoodSpan] {f : Hy Stock} (h : Plant f) :
    Pass (collect f) := by
  refine Pass.congr
    (F := fun x y => ∑ k ∈ dyads, ∑ p ∈ dyads, ∑ q ∈ dyads, ∑ s ∈ tiles k,
      (f s k p q + reflect (f s k p q)) x y)
    ?_ (.of_forall (funext fun _ => funext fun _ => (collect_apply ..).symm))
  refine pass_sum _ dyads_card fun k hk =>
    pass_sum _ dyads_card fun p hp =>
    pass_sum _ dyads_card fun q hq => ?_
  have kg := hk.mono fun h => (dyads_size h).1
  refine pass_sum _ (tile_count kg) fun s hs => ?_
  have hi : Ev (1 ≤ k ∧ 1 ≤ p ∧ 1 ≤ q ∧ s ∈ tiles k) :=
    kg.and ((hp.mono fun h => (dyads_size h).1).and ((hq.mono fun h => (dyads_size h).1).and hs))
  exact ((h hi).add (h hi).reflect).pass

variable [Stage] [TieSym] [Tie] [Garden] [PairFormula]

theorem pass_candidate [Span] [GoodSpan] :
    Pass (fun x y => tie x y) ∧ Pass (fun x y => coTie x y) :=
  ⟨(pass_collect Garden.both.1).congr (PairFormula.exact.mono fun h => h.1.symm),
    (pass_collect Garden.both.2).congr (PairFormula.exact.mono fun h => h.2.symm)⟩

theorem transfer [TieAPI] : TieTransferAPI where
  tie_transfer := pass_candidate.1.toTransfer
  coTie_transfer := pass_candidate.2.toTransfer
  tie_low hx hy := (pass_candidate.1.low hy hx).congr (.of_forall (TieAPI.tie_comm ..))
  tie_moot hx hy hr hm := pass_candidate.1.moot_gap hx hy hr hm

theorem short : ShortTie where
  bound := pass_candidate.1.short_bound

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Null.Salt.formula SmoothBranching.ADS.Null.Salt.atom
  SmoothBranching.ADS.Null.Salt.transfer SmoothBranching.ADS.Null.Salt.short

section
open scoped Extensions.Matrix

open Ultra RM Years Action Micro Filter Leak Matrix
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## Kernel localization -/

section
variable [Period]

def Local (t : ℝ) (K : TieTensor) : Prop :=
  ∀ x y z, K x y z ≠ 0 → arc t x.1 ≤ 8 ∧ arc t y.1 ≤ 8 ∧ arc t z.1 ≤ 8

theorem Local.turn {t : ℝ} {K : TieTensor} (h : Local t K) : Local t (turn K) := by
  intro x y z he
  have ⟨hz,hx,hy⟩ := h z x y fun e => he (by rw [turn_at, e, map_zero])
  exact ⟨hx,hy,hz⟩

/-- Tiles within distance 10 of the center. -/
def seats (t : ℝ) : Finset Pane := Finset.univ.filter fun i => arc t (mark i) ≤ 10

def fence (t : ℝ) : SaltOp := quilt (seats t)

variable [BaseAPI] [GalaxyAPI]

theorem fence_near {u : StateField} (hu : Fits 1 u) (cu : Continuous (toFn u))
    {t : ℝ} {x : ESU} (hx : arc t x.1 ≤ 8) :
    toFn (fence t u) x = toFn u x := by
  have h := quilt_shutter (seats t)
  have hh := ((CRep.to_fn hu).scalar h.per h.memLp).toFn_eq
    ((Complex.continuous_ofReal.comp (h.smooth.continuous.comp continuous_fst)).smul cu)
  have he : quiltFn (seats t) x.1 = 1 := quiltFn_one fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (arc_triangle _ x.1 _).trans
      ((add_le_add hx hi.le).trans (by norm_num))⟩
  rw [fence, h.eq_scalar]
  simpa only [he, Complex.ofReal_one, one_smul] using congrFun hh x

/-- Insert a compact window. On the support of the kernel none of
the inputs change. -/
theorem fence_eq {K : TieTensor} {t : ℝ} (h : Local t K)
    {u v w : StateField} (hu : Fits 1 u) (hv : Fits 1 v) (hw : Fits 1 w)
    (cu : Continuous (toFn u)) (cv : Continuous (toFn v)) (cw : Continuous (toFn w)) :
    triHat K (fence t u) (fence t v) (fence t w) = triHat K u v w := by
  unfold triHat tri crumb
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => hnt_congr fun x => hnt_congr fun y => hnt_congr fun z => ?_
  rcases eq_or_ne (K x y z) 0 with e|e
  · simp only [e, Pi.zero_apply, Matrix.zero_apply, zero_mul, mul_zero]
  · obtain ⟨hx,hy,hz⟩ := h x y z e
    simp only [Pi.star_apply, fence_near hu cu hx, fence_near hv cv hy, fence_near hw cw hz]

end

section
variable [Request] [Design] [Scene] [GalaxyAPI]
  {x y z : Hy StateField} {t : Hy ℝ}

theorem fence_ball (t : Hy ℝ) (hx : Seasoned x) : Seasoned (fence t x) :=
  have hg : OMB coarse 1 1 (fence t) 1 :=
    RMB.of_mbd (.of_forall (quilt_shutter _).mbd)
  hg.rbd.ap₁ hx

theorem fence_moot (h : ∀ i : HPane, ¬ FarArc (mark i) t → Moot (tile i x)) :
    Moot (fence t x) := by
  have hc : (seats t).card ≲[coarse] 1 :=
    Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _))
      (.of_forall (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)))))
      paneCount_coarse
  simp only [fence, quilt_sum, MatOp.sum_ap]
  refine (RBall.hsum_const (r := 1) (fun i hi => h i ?_)).trans (hc.mul_left .rfl)
  intro e
  obtain ⟨_,hi,he⟩ := (hi.and (e.symm.large 10)).exists_point
  exact he.not_ge (Finset.mem_filter.mp hi).2

section
variable [BrightSky] {T : Hy SaltOp} {a : Hy ℝ} {i : HPane}

theorem Sieve.fence_miss (h : Sieve a T) (hi : ¬ FarArc (mark i) t)
    (hx : Seasoned x) (ax : Agree x 0 i) :
    Moot (fence t (T x)) := by
  refine fence_moot fun j hj => ?_
  have hg : Galaxy i j := by
    by_contra hn
    exact hj ((FarArc.split (distant_of_not_galaxy hn) t).resolve_left hi).symm
  have ag : Agree (T x) 0 j := by
    simpa only [map_zero] using
      (ax.center hg).op h.deep (h.omb _) (by simpa only [sub_zero])
  simpa only [sub_zero] using ag.moot_tile (by simpa only [sub_zero] using (h.ap hx).fits)

theorem Sieve.fence_far [GalaxyExtraAPI] (h : Sieve a T) (hi : FarArc (mark i) t)
    (hx : Seasoned x) : Moot (fence t (T (pane i x))) :=
  fence_moot fun j hj =>
    GalaxyExtraAPI.moot_tile_pane h.deep (h.omb _) hx ((hi.split (mark j)).resolve_right hj)

end

variable [RoughAPI]

theorem fence_full (t : Hy ℝ) (hx : Full x) : Full (fence t x) :=
  (smooth_quilt coarse _).ready.ap hx

variable [BaseAPI] [Sparse] {K : Hy TieTensor} {fee : Hy ℝ}

theorem tri_moot (h : PriceTag fee K) (hp : fee ≲[coarse] 1) (hl : Ev (Local t K))
    (hx : Full x) (hy : Full y) (hz : Full z)
    (sx : Seasoned x) (sy : Seasoned y) (sz : Seasoned z)
    (hm : Moot (fence t x) ∨ Moot (fence t y) ∨ Moot (fence t z)) :
    ‖triHat K x y z‖ ≺₀[coarse] 1 := by
  have he : ‖triHat K x y z‖ ≲[coarse] ‖triHat K (fence t x) (fence t y) (fence t z)‖ := by
    refine .of_abs_le ?_
    filter_upwards [hl,hx.l2,hy.l2,hz.l2,fullCont hx,fullCont hy,fullCont hz]
      with _ hl hx hy hz cx cy cz
    exact le_of_eq (by rw [fence_eq hl hx hy hz cx cy cz])
  have hb := he.trans
    ((tri_price h (fence_full t hx) (fence_full t hy) (fence_full t hz)).mono subf)
  rcases hm with hm|hm|hm
  · aprice [hb, hp, hm.norm, (fence_ball t sy).norm, (fence_ball t sz).norm]
  · aprice [hb, hp, hm.norm, (fence_ball t sx).norm, (fence_ball t sz).norm]
  · aprice [hb, hp, hm.norm, (fence_ball t sx).norm, (fence_ball t sy).norm]

variable {a b c : Hy ℝ} {A B C : Hy SaltOp}

theorem forge_moot (h : PriceTag fee K) (hp : fee ≲[coarse] 1) (hl : Ev (Local t K))
    (ha : Sieve a A) (hb : Sieve b B) (hc : Sieve c C)
    (sx : Seasoned x) (sy : Seasoned y) (sz : Seasoned z)
    (hm : Moot (fence t (A x)) ∨ Moot (fence t (B y)) ∨ Moot (fence t (C z))) :
    ‖pair x (tieForge A B C K y z)‖ ≺₀[coarse] 1 := by
  refine GRel.pre (.of_abs_le ?_) (tri_moot h hp hl (ha.full _) (hb.full _) (hc.full _)
    (ha.ap sx) (hb.ap sy) (hc.ap sz) hm)
  filter_upwards [ha.cut, pour_pair h.polish (ha.full x) (hb.full y) (hc.full z)]
    with _ ha he
  exact le_of_eq (by rw [← he, ha.pair]; rfl)

namespace Recipe

variable (h : Recipe a b c fee A B C K) (d : Bool) (hl : Ev (Local t K))
include h hl

theorem test (sx : Seasoned x) (sy : Seasoned y) (sz : Seasoned z)
    (hm : Moot (fence t (A x)) ∨ Moot (fence t (B y)) ∨ Moot (fence t (C z))) :
    ‖pair x (pack d A B C K y z)‖ ≺₀[coarse] 1 := by
  cases d
  · exact forge_moot h.stencil.tag h.price hl h.out h.left h.right.toSieve sx sy sz hm
  · exact forge_moot h.stencil.tag h.price hl h.out h.right.toSieve h.left sx sz sy
      (hm.imp_right Or.symm)

variable [BrightSky] {i : HPane}

theorem miss (sy : Seasoned y) (sz : Seasoned z)
    (hi : ¬ FarArc (mark i) t) (ha : Agree y 0 i ∨ Agree z 0 i) :
    Moot (pack d A B C K y z) :=
  dualTest fun _ _ hx => h.test d hl (RBall.of_ball hx) sy sz
    (.inr (ha.imp (h.left.fence_miss hi sy) (h.right.fence_miss hi sz)))

variable [GalaxyExtraAPI]

theorem far (sy : Seasoned y) (sz : Seasoned z) (hi : FarArc (mark i) t) :
    Moot (pane i (pack d A B C K y z)) := by
  refine dualTest fun x hf hx => ?_
  have hb : OMB coarse 1 1 (pane (I := Ix.State) i) 1 :=
    RMB.of_mbd (.of_forall (pane_narrow _).mbd)
  have sx : Seasoned x := RBall.of_ball hx
  refine GRel.pre (.of_abs_le ?_) (h.test d hl (hb.rbd.ap₁ sx) sy sz (.inl (h.out.fence_far hi sx)))
  filter_upwards [hf] with _ hf
  exact le_of_eq (by rw [MatOp.pair_finSupp hf, (pane_narrow _).dag])

theorem seed [BandAPI] [ZAPI] [Pace] [Span] (ha : a ≲ P t) (hp : fee ≲ P t ^ 7) :
    Seed t (pack d A B C K) where
  bil := .of_forall (pack_bilinear ..)
  lid _ _ := (h.lid d _ _).widen ha
  cost hx hy := (h.cost d hx hy).trans (Budget.Bound.rfl.mul (faint.of_bound hp))
  low hx hy := h.low d hx hy
  bw hx hy := h.bw d hx hy
  far := h.far d hl
  miss := h.miss d hl

end Recipe

end

/-! ## From blocks to seeds -/

section
variable [Period]

theorem forge_zero (A B C : SaltOp) : tieForge A B C 0 = 0 := by
  have e (v w : StateFn) : tieAct 0 v w = 0 := by
    funext x i
    have e : hintegral cylVol (fun _ => 0) = 0 := map_zero _
    simp only [tieAct, Pi.zero_apply, zero_mulVec, dotProduct_zero, e]
  funext x y
  simp only [tieForge, e, map_zero, Pi.zero_apply]

theorem mix_zero (A B C : SaltOp) : mix A B C 0 0 = 0 := by
  simp only [mix, pack, ite_true, Bool.false_eq_true, ite_false, forge_zero]
  exact (by change _ • (0 + (0 : Block)) = 0; rw [add_zero, smul_zero])

theorem deck_arc {c : Patch} {x : ESU} (hx : ‖c.focus x‖ ≤ 0.25) :
    arc x.1 c.t ≤ 2 := by
  have h : |fold (x.1 - c.t) / 8| ≤ 0.25 := (norm_le_pi_norm (c.focus x) 0).trans hx
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8)] at h
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 8)).mp h |>.trans (by norm_num)

end

variable [Request] [Design]

section
variable [Moment] [Horizon] [StagePt] [TieSym] {s : Tile} {k p : ℝ}

theorem kernel_local [LocalGeoAPI] (hs : s.Shape k) (h : KernelExact s k p) :
    Local s.center.1 (tieKernel s k p) := by
  have hc := deck_arc ((hs.chart s.center (by rw [cdist_self]; norm_num)).2.trans
    (by norm_num))
  have g {x} (hx : OnDeck s.chart x) : arc s.center.1 x.1 ≤ 8 := by
    have hd := deck_arc hx.2
    rw [arc_comm] at hd
    exact (arc_triangle _ s.chart.t _).trans ((add_le_add hc hd).trans (by norm_num))
  intro x y z he
  obtain ⟨-,hx,hy,hz⟩ := h.support he
  exact ⟨g hx, g hy, g hz⟩

theorem kernel_zero (h : KernelExact s k p) (he : s.factor tT = 0) : tieKernel s k p = 0 := by
  funext x y z
  by_contra hn
  exact (h.support hn).1 (by rw [Tile.weight, he, zero_mul, zero_mul])

end

structure Link (k p q g : ℝ) : Prop where
  kp₀ : 2^20 * k ≤ p
  kp : k ≤ p
  kq : k ≤ q
  pq : p ≤ 2^16 * q
  qp : q ≤ 2^16 * p
  pg : p ≤ g
  qg : q ≤ g

theorem link [Moment] {s : Tile} {k p q : ℝ} (hk : 1 ≤ k) (h : s.Ties k p q) :
    Link k p q s.G := by
  obtain ⟨-,h₁,h₂,h₃⟩ := h
  have h₀ : k ≤ min p q := (le_mul_of_one_le_left
    (zero_le_one.trans hk) (one_le_pow₀ one_le_two)).trans h₁
  rw [le_min_iff] at h₀ h₁
  rw [max_le_iff] at h₂ h₃
  exact ⟨h₁.1,h₀.1,h₀.2,
    h₃.1.trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)),
    h₃.2.trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)), h₂.1,h₂.2⟩

variable [Scene] [Pace] [Span]

structure Pod (t : Hy ℝ) (K : Hy TieTensor) : Prop where
  trail : Trail (P t ^ 7) K
  supp : Ev (Local t K)

theorem Pod.turn {t : Hy ℝ} {K : Hy TieTensor} (h : Pod t K) : Pod t (turn K) :=
  ⟨h.trail.turn, h.supp.mono fun h => h.turn⟩

section

variable [Sparse] [GalaxyAPI] [BrightSky] [GalaxyExtraAPI] [RoughAPI] [BaseAPI]
         [BandAPI] [ZAPI] [Rays.Stripe] [Timing] [GoodSpan]

theorem mix_seed {a b c t : Hy ℝ} {K L : Hy TieTensor} {A B C : Hy SaltOp}
    (ha : Sieve a A) (hb : Sieve b B) (hc : High c C)
    (gap : a ≲ c) (hp : a ≲ P t) (hk : Pod t K) (hl : Pod t L) :
    Seed t (mix A B C K L) := by
  have H (d : Bool) {M : Hy TieTensor} (hm : Pod t M) : Seed t (pack d A B C M) := by
    have r : Recipe a b c (P t ^ 7) A B C M :=
      ⟨ha,hb,hc,gap,(coarse.of_bound hp).trans (p_hi t),
        by simpa only [one_pow] using (p_hi t).pow 7, hm.trail.stencil⟩
    exact r.seed d hm.supp hp .rfl
  exact ((H true hk).add (H false hl)).smul _

end

variable [Mosaic] [SiteAPI] [LocalGeoAPI] [Rays.Stripe] [MosaicOK] [Stage] [TieSym]
         [TieKernelAPI] [PhysicalBeamAPI]
variable {s : Hy Tile} {k p q : Hy ℝ}

theorem pod (h : Here s k) (hp : Ev (k ≤ p)) (hc : k ≲ P s.center.1)
    (hd : p ≲ P s.center.1) : Pod s.center.1 (tieKernel s k p) where
  supp := (h.shape.and (kernel_exact (h.one.and (hp.and h.tiles)))).mono
    fun h => kernel_local h.1 h.2
  trail := {
    polish := (h.trail hp).polish
    jet g x y z := ((h.trail hp).jet g x y z).mono (by aprice [hc,hd])
  }

variable [Sparse] [GalaxyAPI] [BrightSky] [GalaxyExtraAPI] [RoughAPI] [BaseAPI]
         [BandAPI] [ZAPI] [Timing] [CutAPI] [BandsAPI] [GoodSpan]

theorem seed_pair (h : Ev (1 ≤ k ∧ 1 ≤ p ∧ 1 ≤ q ∧ s ∈ tiles k)) :
    Seed s.center.1 (tieBlock s k p q) ∧ Seed s.center.1 (coBlock s k p q) := by
  by_cases hn : Ev (¬ s.Ties k p q)
  · exact ⟨Seed.zero.congr (hn.mono fun h => (block_neg h).symm),
      Seed.zero.congr (hn.mono fun h => (co_neg h).symm)⟩
  rw [ev_not, not_not] at hn
  have hp := hn.mono fun h => (block_pos h).symm
  have hq := hn.mono fun h => (co_pos h).symm
  have hh : Here s k := ⟨h.left,h.right.right.right⟩
  have hl := (hh.one.and hn).mono fun h => link h.1 h.2
  have hkp := hl.mono fun h => h.kp
  have hkq := hl.mono fun h => h.kq
  by_cases he : Ev (s.factor tT = 0)
  · have ep := kernel_exact (hh.one.and (hkp.and hh.tiles))
    have eq := kernel_exact (hh.one.and (hkq.and hh.tiles))
    refine ⟨Seed.zero.congr ?_, Seed.zero.congr ?_⟩
    · filter_upwards [hp,ep,eq,he] with _ hp ep eq he
      rw [← hp, kernel_zero ep he, kernel_zero eq he, mix_zero]
    · filter_upwards [hq,ep,eq,he] with _ hq ep eq he
      rw [← hq, kernel_zero ep he, kernel_zero eq he, show turn 0 = 0 from rfl,
        show turn 0 = 0 from rfl, mix_zero]
  have hg := (MosaicOK.gear hh.one hh.tiles (ev_not.mpr he)).1
  have k₀ := hh.one.mono fun h => zero_le_one.trans h
  have p₁ := h.right.left
  have q₁ := h.right.right.left
  have p₀ := p₁.mono fun h => zero_le_one.trans h
  have q₀ := q₁.mono fun h => zero_le_one.trans h
  have pc : p ≲ P s.center.1 := .trans (.of_le p₀ (hl.mono fun h => h.pg)) hg
  have qc : q ≲ P s.center.1 := .trans (.of_le q₀ (hl.mono fun h => h.qg)) hg
  have kq := Bound.of_le k₀ hkq
  have kc := kq.trans qc
  have pq : p ≲ q := .trans (.of_le p₀ (hl.mono fun h => h.pq)) (by ugrow [])
  have v := pod hh hkp kc pc
  have w := pod hh hkq kc qc
  have a := sieve_cut hh.one
  have b := (high_cut p₁).toSieve
  have c := high_cut q₁
  exact ⟨(mix_seed a b c kq kc v w).congr hp, (mix_seed b a c pq pc w.turn v.turn.turn).congr hq⟩

omit [Span] [GoodSpan] in
theorem garden : Garden where
  both := ⟨fun h => (seed_pair h).1, fun h => (seed_pair h).2⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Salt.garden

/-!
# Exact change of variables

Here we finish the construction of the quadratic correction (`Tie`) and of
the inverse of the quadratic substitution. This part concerns *exact*
statements, not estimates. The formula summed above is valid eventually.
At bad indices we simply set both operators to zero. Thus exact algebraic,
frequency support and continuity properties are valid at all indices.
-/

section

open Ultra RM Years Action Micro Filter
open scoped FastInstances FastInstances.Normed Topology

abbrev Idx := CIdx × Ix.State

/-! ## Exact transpose and reality -/

section
variable [Period]

theorem mix_eq (A B C : SaltOp) (K L : TieTensor) (x y) :
    mix A B C K L x y = (2 : ℂ)⁻¹ •
      (tieForge A C B K y x + tieForge A B C L x y) :=
  rfl

theorem mix_range (A B C : SaltOp) (K L : TieTensor) (x y) :
    ∃ v, A v = mix A B C K L x y := by
  rw [mix_eq, tieForge, tieForge, ← map_add, ← map_smul]
  exact ⟨_,rfl⟩

variable [BaseAPI] {a b c : ℝ} {A B C : SaltOp} {K L : TieTensor}

theorem continuous_cut (ha : ThinCut a A) (x) : Continuous (toFn (A x)) :=
  continuous_toFn ((ha.finite.ap x).fits _)

theorem star_cut (ha : ThinCut a A) (x) :
    toFn (A (cbar x)) = star (toFn (A x)) := by
  rw [ha.bar_ap, cbar_eq]
  exact funext (toFn_barOp ((ha.finite.ap x).fits _))

variable (ha : ThinCut a A) (hb : ThinCut b B) (hc : ThinCut c C)
include ha hb hc

theorem cbra_forge (h : Smooth K) (x y z) :
    cbra z (tieForge A B C K x y) =
      tri K (toFn (A z)) (toFn (B x)) (toFn (C y)) := by
  rw [tieForge, ← ha.cbra, ← cbra_tri h (continuous_cut ha z)
    (continuous_cut hb x) (continuous_cut hc y),
    coeff_toFn ((ha.finite.ap z).fits _)]

theorem cbra_mix (h : Smooth K) (g : Smooth L) (x y z) :
    cbra x (mix B A C (turn L) (turn (turn K)) z y) =
      cbra z (mix A B C K L x y) := by
  simp only [mix_eq, cbra_smul_right, cbra_add_right]
  have ca := continuous_cut ha z
  have cb := continuous_cut hb x
  have cc := continuous_cut hc y
  rw [cbra_forge hb hc ha g.turn, cbra_forge hb ha hc (Smooth.turn h.turn),
    cbra_forge ha hc hb h, cbra_forge ha hb hc g,
    tri_turn g ca cb cc, tri_turn h ca cc cb, tri_turn h.turn cc cb ca, add_comm]

theorem bar_forge (h : RealKernel K) (x y) :
    cbar (tieForge A B C K x y) = tieForge A B C K (cbar x) (cbar y) := by
  rw [tieForge, tieForge, ← ha.bar_ap, cbar_eq, barOp_coeff, star_cut hb,
    star_cut hc, ← tieAct_star h]
  rfl

theorem bar_mix (h : RealKernel K) (g : RealKernel L) (x y) :
    cbar (mix A B C K L x y) = mix A B C K L (cbar x) (cbar y) := by
  rw [mix_eq, mix_eq, map_smulₛₗ, map_inv₀, map_ofNat, map_add,
    bar_forge ha hc hb h, bar_forge ha hb hc g]

end

def bil {F : Block} (h : IsBilinearMap ℂ F) :=
  LinearMap.mk₂ ℂ F h.add_left h.smul_left h.add_right h.smul_right

theorem r_cbra [BaseAPI] [MirrorOK] {y : StateField} (hy : FinSupp y) (x : StateField) :
    cbra x (R y) = cbra (R x) y := by
  rw [← ((MirrorOK.state.colFin _).ap hy).cbra_comm, hy.cbraLaw,
    MirrorOK.state.dag, MirrorOK.state.bar, hy.cbra_comm]

/-! ## Models -/

abbrev Chain := ℝ → Block

section
variable [Period]

/-- Temporal size. -/
def tick (i : Idx) := 1 + |tau i.1.1|

structure Hit (a b c : Idx) : Prop where
  drop : 8 * lam a.1 ≤ tick b
  comparable : tick c ≤ 2^40 * tick b
  comparable' : lam b.1 ≤ 2^40 * tick c

def coHit (b a c : Idx) : Prop := Hit a b c

/-- Laws of a continuous family of upper triangular bilinear operations. -/
structure Net (d : ℝ) (r : Idx → Idx → Idx → Prop) (F : Chain) : Prop where
  bilinear (t) : IsBilinearMap ℂ (F t)
  bar (t x y) : cbar (F t x y) = F t (cbar x) (cbar y)
  mirror (t x y) : R (F t x y) = F t (R x) (R y)
  cont (x y) : Continuous (fun t => F t x y)
  support {t x y i} (h : F t x y i ≠ 0) :
    lam i.1 < d ∧ ∃ j k, x j ≠ 0 ∧ y k ≠ 0 ∧ lam j.1 < d ∧ lam k.1 < d ∧ r i j k

structure PairNet (d : ℝ) (F G : Chain) : Prop where
  net : Net d Hit F
  co : Net d coHit G
  transpose (t x y z) : cbra x (G t z y) = cbra z (F t x y)

structure Model (d : ℝ) (F G : Chain) : Prop extends PairNet d F G where
  symm (t x y) : F t x y = F t y x

variable {d : ℝ} {r : Idx → Idx → Idx → Prop} {F G F' G' : Chain}

theorem Net.zero : Net d r 0 where
  bilinear _ := bil_zero
  bar _ _ _ := map_zero _
  mirror _ _ _ := map_zero _
  cont _ _ := continuous_const
  support h := (h rfl).elim

theorem Net.add (h : Net d r F) (g : Net d r G) : Net d r (F + G) where
  bilinear t := bil_add (h.bilinear t) (g.bilinear t)
  bar t x y := by simp only [Pi.add_apply, map_add, h.bar, g.bar]
  mirror t x y := by simp only [Pi.add_apply, map_add, h.mirror, g.mirror]
  cont x y := (h.cont x y).add (g.cont x y)
  support {t x y i} e := by
    by_cases c : F t x y i = 0
    · apply g.support (t := t)
      simpa only [Pi.add_apply, c, zero_add] using e
    · exact h.support c

theorem PairNet.zero : PairNet d 0 0 where
  net := .zero
  co := .zero
  transpose _ _ _ _ := (cbra_zero_right _).trans (cbra_zero_right _).symm

theorem PairNet.add (h : PairNet d F G) (g : PairNet d F' G') :
    PairNet d (F + F') (G + G') where
  net := h.net.add g.net
  co := h.co.add g.co
  transpose _ _ _ _ := by simp only [Pi.add_apply, cbra_add_right, h.transpose, g.transpose]

theorem PairNet.sum {ι : Type} (s : Finset ι) (f g : ι → Chain)
    (h : ∀ i ∈ s, PairNet d (f i) (g i)) :
    PairNet d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add <| ih fun _ hj =>
      h _ (Finset.mem_insert_of_mem hj)

theorem Model.zero : Model d 0 0 :=
  ⟨.zero,fun _ _ _ => rfl⟩

end

/-! ## A block plus its reflection -/

def twin (F : Block) := F + reflect F

theorem twin_zero : twin 0 = 0 := by
  funext x y
  change 0 + R 0 = 0
  rw [map_zero, zero_add]

section

def Band (A : SaltOp) (j : Idx) : Prop := ∃ i, A.get i j ≠ 0

theorem band {A : SaltOp} {x : StateField} (h : A x ≠ 0) : ∃ j, x j ≠ 0 ∧ Band A j := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  obtain ⟨j, ha, hx⟩ := exists_of_ap_ne hi
  exact ⟨j,hx,i,ha⟩

variable [Period] [MirrorOK]
variable {a b c d : ℝ} {A B C : SaltOp}

theorem cut_wall (ha : ThinCut a A) (x) : A (R x) = R (A x) := by
  rw [← ha.rowFin.mul_ap, ha.mirror, (MirrorOK.state.rowFin _).mul_ap]

variable (ha : ThinCut a A) (hb : ThinCut b B) (hc : ThinCut c C)

include hb hc in
theorem twin_congr (A : SaltOp) (K L : TieTensor) {x x' y y' : StateField}
    (hx : B x = B x') (hy : C y = C y') :
    twin (mix A B C K L) x y = twin (mix A B C K L) x' y' := by
  simp only [twin, Pi.add_apply, reflect, mix_eq, tieForge, cut_wall hb, cut_wall hc, hx, hy]

include ha hb hc

theorem twin_band {K L : TieTensor} {x y : StateField} {i : Idx}
    (h : twin (mix A B C K L) x y i ≠ 0) :
    Band A i ∧ (∃ j, x j ≠ 0 ∧ Band B j) ∧ (∃ k, y k ≠ 0 ∧ Band C k) := by
  have hm := mix_bilinear A B C K L
  let T := bil (bil_add hm (reflect_bilinear hm))
  refine ⟨?_, band (A := B) ?_, band (A := C) ?_⟩
  · obtain ⟨v,hv⟩ := mix_range A B C K L x y
    obtain ⟨w,hw⟩ := mix_range A B C K L (R x) (R y)
    change (mix A B C K L x y + R (mix A B C K L (R x) (R y))) i ≠ 0 at h
    rw [← hv, ← hw, ← cut_wall ha, ← map_add] at h
    obtain ⟨j,hj,-⟩ := exists_of_ap_ne h
    exact ⟨j,ha.symm hj⟩
  · intro hx
    apply h
    rw [twin_congr hb hc A K L (hx.trans (map_zero _).symm) rfl]
    change T 0 y i = 0
    rw [map_zero]
    rfl
  · intro hy
    apply h
    rw [twin_congr hb hc A K L rfl (hy.trans (map_zero _).symm)]
    change T x 0 i = 0
    rw [map_zero]
    rfl

end

structure Firm (K : ℝ → TieTensor) : Prop where
  smooth (t) : Smooth (K t)
  real (t) : RealKernel (K t)
  scalar : ∃ (f : ℝ → ℂ) (L : TieTensor), Continuous f ∧ ∀ t, K t = f t • L

theorem Firm.turn {K : ℝ → TieTensor} (h : Firm K) : Firm (fun t => turn (K t)) where
  smooth t := Smooth.turn (h.smooth t)
  real t := RealKernel.turn (h.real t)
  scalar := by
    obtain ⟨f,L,hf,hL⟩ := h.scalar
    exact ⟨f,Salt.turn L,hf,fun t => by rw [hL]; rfl⟩

section
variable [Period]

open Matrix in
theorem act_smul (c : ℂ) (K : TieTensor) (u v : StateFn) :
    tieAct (c • K) u v = c • tieAct K u v := by
  funext x i
  simp only [Pi.smul_apply, tieAct, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [← hnt_mul]
  exact hnt_congr fun y => hnt_mul c _

theorem cont_forge {K : ℝ → TieTensor} (h : Firm K) (A B C : SaltOp) (x y) :
    Continuous (fun t => tieForge A B C (K t) x y) := by
  obtain ⟨f,L,hf,hL⟩ := h.scalar
  simp only [hL, tieForge, act_smul, map_smul]
  exact hf.smul continuous_const

variable [BaseAPI] [MirrorOK]
variable {a b c d : ℝ} {A B C : SaltOp} {K L : ℝ → TieTensor}
variable (ha : ThinCut a A) (hb : ThinCut b B) (hc : ThinCut c C)
variable (h : Firm K) (g : Firm L)
include ha hb hc h g

theorem net_mix {r : Idx → Idx → Idx → Prop}
    (hr : ∀ {i j k}, Band A i → Band B j → Band C k →
      lam i.1 < d ∧ lam j.1 < d ∧ lam k.1 < d ∧ r i j k) :
    Net d r (fun t => twin (mix A B C (K t) (L t))) where
  bilinear _ := bil_add (mix_bilinear ..) (reflect_bilinear (mix_bilinear ..))
  bar t x y := by
    simp only [twin, Pi.add_apply, reflect, map_add, MirrorOK.state.cbar_ap,
      bar_mix ha hb hc (h.real t) (g.real t)]
  mirror t x y := by
    simp only [twin, Pi.add_apply, reflect, map_add, MirrorOK.state.inv]
    exact add_comm ..
  cont x y := by
    have hm (x y) : Continuous (fun t => mix A B C (K t) (L t) x y) := by
      simp only [mix_eq]
      exact (continuous_const (y := (2 : ℂ)⁻¹)).smul ((cont_forge h ..).add (cont_forge g ..))
    exact (hm x y).add ((MirrorOK.state.rowFin _).continuous.comp (hm (R x) (R y)))
  support he := by
    obtain ⟨hi,⟨j,hx,hj⟩,k,hy,hk⟩ := twin_band ha hb hc he
    exact ⟨(hr hi hj hk).1,j,k,hx,hy,(hr hi hj hk).2⟩

omit h g ha hb hc [MirrorOK] [BaseAPI] in
theorem mix_fin (ha : ThinCut a A) (B C : SaltOp) (K L : TieTensor) (x y) :
    FinSupp (mix A B C K L x y) := by
  obtain ⟨w,hw⟩ := mix_range A B C K L x y
  exact hw ▸ ha.finite.ap w

theorem pair_mix
    (hr : ∀ {i j k}, Band A i → Band B j → Band C k →
      lam i.1 < d ∧ lam j.1 < d ∧ lam k.1 < d ∧ Hit i j k) :
    PairNet d (fun t => twin (mix A B C (K t) (L t)))
      (fun t => twin (mix B A C (turn (L t)) (turn (turn (K t))))) where
  net := net_mix ha hb hc h g hr
  co := net_mix hb ha hc g.turn h.turn.turn fun hj hi hk =>
    let e := hr hi hj hk
    ⟨e.2.1,e.1,e.2.2⟩
  transpose t x y z := by
    simp only [twin, Pi.add_apply, reflect, cbra_add_right]
    rw [r_cbra (mix_fin hb ..), r_cbra (mix_fin ha ..)]
    simp only [cbra_mix ha hb hc (h.smooth t) (g.smooth t)]

end

/-! ## Candidate sum -/

section

theorem hit_band [Period] [CutAPI] {k p q g d : ℝ}
    (hk : 1 ≤ k) (h : Link k p q g) (hd : 16 * g < d)
    {a b c : Idx} (ha : Band (cut k) a) (hb : Band (cutT p) b) (hc : Band (cutT q) c) :
    lam a.1 < d ∧ lam b.1 < d ∧ lam c.1 < d ∧ Hit a b c := by
  have hp := hk.trans h.kp
  have hq := hk.trans h.kq
  obtain ⟨_,ha⟩ := ha
  obtain ⟨_,hb⟩ := hb
  obtain ⟨_,hc⟩ := hc
  have L {x y : ℝ} (hx : x ≤ 16 * y) (hy : y ≤ g) : x < d :=
    lt_of_le_of_lt (hx.trans (mul_le_mul_of_nonneg_left hy (by norm_num))) hd
  have B := (cutT_laws hp).upper hb
  have A := (cut_laws hk).upper ha
  refine ⟨L A (h.kp.trans h.pg), L B h.pg, L ((cutT_laws hq).upper hc) h.qg, ?_⟩
  have lo := cutT_time hp hb
  constructor <;> unfold tick
  · linarith only [hk,A,h.kp₀,lo]
  · linarith only [(cutT_laws hq).time_le hc, h.qp, lo, hp]
  · linarith only [cutT_time hq hc, B, h.pq, hq]

variable [Request] [Design] [Scene] [Stage] [TieSym]

section
variable [UIdx]

def ingredient (s : Tile) (k p t : ℝ) : TieTensor :=
  letI : Horizon := ⟨t⟩
  tieKernel s k p

def packet (s : Tile) (k p q : ℝ) : Chain := fun t =>
  letI : Horizon := ⟨t⟩
  twin (tieBlock s k p q)

def coPacket (s : Tile) (k p q : ℝ) : Chain := fun t =>
  letI : Horizon := ⟨t⟩
  twin (coBlock s k p q)

theorem packet_net [BaseAPI] [MirrorOK] [CutAPI] {d : ℝ} {s : Tile} {k : ℝ}
    (hk : 1 ≤ k) (hd : 16 * s.G < d)
    (h : ∀ p, k ≤ p → Firm (ingredient s k p)) (p q : ℝ) :
    PairNet d (packet s k p q) (coPacket s k p q) := by
  unfold packet coPacket
  by_cases c : s.Ties k p q
  · have r := link hk c
    simp only [fun [Horizon] => block_pos c, fun [Horizon] => co_pos c]
    exact pair_mix (cut_laws hk) (cutT_laws (hk.trans r.kp)) (cutT_laws (hk.trans r.kq))
      (h _ r.kp) (h _ r.kq) (hit_band hk r hd)
  · simp only [fun [Horizon] => block_neg c, fun [Horizon] => co_neg c, twin_zero]
    exact PairNet.zero

theorem packet_swap (s : Tile) (k p q t : ℝ) (x y) :
    packet s k p q t x y = packet s k q p t y x := by
  let : Horizon := ⟨t⟩
  simp only [packet, twin, Pi.add_apply, reflect]
  rw [tieBlock_swap s k p q x, tieBlock_swap s k p q (R x)]

variable [Mosaic]

def candidate : Chain :=
  ∑ k ∈ dyads, ∑ p ∈ dyads, ∑ q ∈ dyads, ∑ s ∈ tiles k, packet s k p q

def coCandidate : Chain :=
  ∑ k ∈ dyads, ∑ p ∈ dyads, ∑ q ∈ dyads, ∑ s ∈ tiles k, coPacket s k p q

theorem candidate_formula [Horizon] :
    candidate tT = collect tieBlock ∧ coCandidate tT = collect coBlock := by
  simp only [candidate, coCandidate, Finset.sum_apply]
  exact ⟨rfl,rfl⟩

theorem candidate_swap (t : ℝ) (x y) : candidate t x y = candidate t y x := by
  simp only [candidate, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun s _ => packet_swap ..

theorem candidate_model [BaseAPI] [MirrorOK] [CutAPI] {d : ℝ}
    (h : ∀ s k, 1 ≤ k → s ∈ tiles k →
      16 * s.G < d ∧ ∀ p, k ≤ p → Firm (ingredient s k p)) :
    Model d candidate coCandidate := by
  refine ⟨?_,candidate_swap⟩
  unfold candidate coCandidate
  refine PairNet.sum _ _ _ fun k hk => PairNet.sum _ _ _ fun p _ =>
    PairNet.sum _ _ _ fun q _ => PairNet.sum _ _ _ fun s hs => ?_
  have h₁ := (dyads_size hk).1
  obtain ⟨hd,g⟩ := h s k h₁ hs
  exact packet_net h₁ hd g p q

end

variable [Pace] [Mosaic] [SiteAPI] [StageDuo] [BeamAPI] [PhysicalBeamAPI] [LocalGeoAPI]

theorem Here.firm {s : Hy Tile} {k p : Hy ℝ} (h : Here s k) (hp : Ev (k ≤ p)) :
    Ev (Firm (ingredient s k p)) := by
  have good : Ev (∀ t, Smooth (ingredient s k p t) ∧ RealKernel (ingredient s k p t)) := by
    apply ev_forall.mpr
    intro t
    let : Span := ⟨⟨t⟩⟩
    exact (h.smooth hp).and (h.realKernel p)
  filter_upwards [good,h.shape] with i g hs
  refine ⟨fun t => (g t).1, fun t => (g t).2, ?_⟩
  obtain ⟨K,hK⟩ := kernel_factor s k p
  refine ⟨_, K, Complex.continuous_ofReal.comp hs.factor_cont, fun t => ?_⟩
  simpa only [Function.comp_apply, Complex.coe_smul, ingredient] using @hK ⟨t⟩

theorem candidate_ok [BaseAPI] [MirrorOK] [CutAPI] :
    Ev (Model (m ^ (-2 : ℝ)) candidate coCandidate) := by
  suffices h : Ev (∀ s k, 1 ≤ k → s ∈ tiles k →
      16 * s.G < m ^ (-2 : ℝ) ∧ ∀ p, k ≤ p → Firm (ingredient s k p)) from
    h.mono fun g => candidate_model g
  refine ev_forall.mpr fun s => ev_forall.mpr fun k => ev_imp.mpr fun hk => ev_imp.mpr fun hs => ?_
  have g : Here s k := ⟨hk,hs⟩
  have h : 16 * m ^ (-1.5 : ℝ) ≺ m ^ (-2 : ℝ) := by price []
  have hf : Ev (∀ p, k ≤ p → Firm (ingredient s k p)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hp => g.firm hp
  filter_upwards [g.shape,h.lt,hf] with i shape lt hf
  refine ⟨?_,hf⟩
  rw [abs_of_pos (Real.rpow_pos_of_pos m_pos _)] at lt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left shape.G_hi (by norm_num))
    ((le_abs_self _).trans_lt lt)

end

/-! ## Finite-dimensional continuity -/

section
variable [Period]

namespace Net

variable {d : ℝ} {r : Idx → Idx → Idx → Prop} {F : Chain} (h : Net d r F)
include h

theorem high (t x y i) (hi : d ≤ lam i.1) : F t x y i = 0 :=
  not_ne_iff.mp fun he => (h.support he).1.not_ge hi

theorem expand (s : Finset Idx) (hs : ∀ i : Idx, lam i.1 < d → i ∈ s)
    (t : ℝ) (x y : StateField) :
    F t x y = ∑ j ∈ s, x j • ∑ k ∈ s, y k • F t (unit j) (unit k) := by
  classical
  let T := bil (h.bilinear t)
  let P := projOp (s : Set Idx)
  have z (v : StateField) (i : Idx) (hi : lam i.1 < d) : (v - P v) i = 0 := by
    rw [Pi.sub_apply, projOp_apply, ite_eq_left (show i ∈ (s : Set Idx) from hs i hi), sub_self]
  calc
    T x y = T (P x) y := by
      rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
      funext i
      by_contra he
      obtain ⟨-,j,_,hj,-,dj,-⟩ := h.support he
      exact hj (z x j dj)
    _ = T (P x) (P y) := by
      rw [← sub_eq_zero, ← map_sub]
      funext i
      by_contra he
      obtain ⟨-,_,k,-,hk,-,dk,-⟩ := h.support he
      exact hk (z y k dk)
    _ = _ := by
      unfold P
      rw [← sum_unit s x, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, LinearMap.smul_apply, ← sum_unit s y, map_sum]
      simp only [map_smul]
      rfl

variable [BaseAPI]

theorem finite (t x y) : FinSupp (F t x y) :=
  (finite_full_le d).subset fun _ hi => (h.support hi).1.le

theorem tendsto {α : Type} {l : Filter α} {u : α → ℝ} {t : ℝ}
    {g g' : α → StateField} {x y : StateField}
    (hu : Tendsto u l (𝓝 t)) (hg : Tendsto g l (𝓝 x)) (hg' : Tendsto g' l (𝓝 y))
    (w : Wt Idx) :
    WTendsto w (fun i => F (u i) (g i) (g' i)) l (F t x y) := by
  let s : Finset Idx := (finite_full_le d).toFinset
  have hs (i : Idx) (hi : lam i.1 < d) : i ∈ s :=
    (finite_full_le d).mem_toFinset.mpr hi.le
  have he : Tendsto (fun i => F (u i) (g i) (g' i)) l (𝓝 (F t x y)) := by
    -- expand only once
    conv => arg 1; ext i; rw [h.expand s hs]
    rw [h.expand s hs t x y]
    exact tendsto_finsetSum s fun j _ => (tendsto_pi_nhds.mp hg j).smul
      (tendsto_finsetSum s fun k _ => (tendsto_pi_nhds.mp hg' k).smul
        (((h.cont _ _).tendsto t).comp hu))

  have fix (t x y) : projOp s (F t x y) = F t x y :=
    projOp_eq _ fun i hi => not_ne_iff.mp fun hn => hi (hs i (h.support hn).1)
  simpa only [fix] using WTendsto.proj_of_tendsto w s he

end Net

/-! ## Frequency support and inversion -/

theorem tick_le (i : Idx) : tick i ≤ 2 * lam i.1 := by
  rw [tick, two_mul]
  exact add_le_add (one_le_lam _) ((abs_tau_le _).trans (tlam_le_lam _))

def SmallTime (r : ℝ) (x : StateField) : Prop := ∀ i, r ≤ tick i → x i = 0

def stepBack (F : Chain) (t : ℝ) (y x : StateField) : StateField :=
  y - F t x x

def steps (d : ℝ) := (pow_unbounded_of_one_lt d one_lt_two).choose + 1

def undo (d : ℝ) (F : Chain) (t : ℝ) (y : StateField) :=
  (stepBack F t y)^[steps d] y

namespace Model

variable {d : ℝ} {F G : Chain} (h : Model d F G) (t : ℝ)
include h

theorem triangle {x : StateField} (y) {r : ℝ} (hx : SmallTime r x)
    (i : Idx) (hi : r / 8 ≤ lam i.1) : F t x y i = 0 := by
  by_contra he
  obtain ⟨-,j,_,hj,-,-,-,rj⟩ := h.net.support he
  exact hj (hx j (by linarith only [hi,rj.drop]))

theorem co_triangle (x) {y : StateField} {r : ℝ} (hy : SmallTime r y)
    (i : Idx) (hi : 2^40 * r ≤ lam i.1) : G t x y i = 0 := by
  by_contra he
  obtain ⟨-,_,k,-,hk,-,-,rk⟩ := h.co.support he
  exact hk (hy k (by linarith only [hi,rk.comparable']))

theorem separate {x y : StateField} {r : ℝ} (hx : SmallTime r x)
    (hy : ∀ i, tick i ≤ 2^40 * r → y i = 0) : F t x y = 0 := by
  funext i
  by_contra he
  obtain ⟨-,j,k,hj,hk,-,-,rj⟩ := h.net.support he
  have : tick j ≤ r := le_of_not_ge fun g => hj (hx j g)
  exact hk (hy k (rj.comparable.trans (mul_le_mul_of_nonneg_left this (by positivity))))

theorem delta (y x x' : StateField) :
    stepBack F t y x - stepBack F t y x' = F t (x' - x) (x' + x) := by
  let T := bil (h.net.bilinear t)
  have he : T x' x = T x x' := h.symm t x' x
  change y - T x x - (y - T x' x') = T (x' - x) (x' + x)
  rw [map_sub, LinearMap.sub_apply, map_add, map_add, he]
  abel

theorem shrink (y : StateField) (n : ℕ) (x x' : StateField) (i : Idx)
    (hi : ((stepBack F t y)^[n+1] x - (stepBack F t y)^[n+1] x') i ≠ 0) :
    2^n * lam i.1 < d := by
  induction n generalizing x x' i with
  | zero =>
    rw [Function.iterate_one, h.delta] at hi
    rw [pow_zero, one_mul]
    exact (h.net.support hi).1
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ _ x', h.delta] at hi
    obtain ⟨-,j,_,hj,-,-,-,rj⟩ := h.net.support hi

    have g : 2 * lam i.1 ≤ lam j.1 := by
      linarith only [one_le_lam i.1,rj.drop,tick_le j]
    rw [pow_succ, mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left g (by positivity)) (ih _ _ _ hj)

theorem reset (y x : StateField) : undo d F t y = (stepBack F t y)^[steps d] x := by
  rw [undo, ← sub_eq_zero]
  funext i
  by_contra hi
  have e := h.shrink _ _ _ _ _ _ hi
  exact e.not_ge ((pow_unbounded_of_one_lt d one_lt_two).choose_spec.le.trans
    (le_mul_of_one_le_right (by positivity) (one_le_lam i.1)))

theorem undo_add (x) : undo d F t (x + F t x x) = x := by
  have g : stepBack F t (x + F t x x) x = x := add_sub_cancel_right ..
  rw [h.reset t _ x]
  exact Function.iterate_fixed g _

theorem undo_eq (y) : undo d F t y + F t (undo d F t y) (undo d F t y) = y := by
  apply eq_sub_iff_add_eq.mp
  change undo d F t y = stepBack F t y ((stepBack F t y)^[steps d] y)
  rw [← Function.iterate_succ_apply' (stepBack F t y), Function.iterate_succ_apply]
  exact h.reset ..

theorem undo_bar (y) : cbar (undo d F t y) = undo d F t (cbar y) := by
  have e := congrArg cbar (h.undo_eq t y)
  rw [map_add, h.net.bar] at e
  rw [← e, h.undo_add]

theorem undo_mirror (y) : R (undo d F t y) = undo d F t (R y) := by
  have e := congrArg (fun z => R z) (h.undo_eq t y)
  rw [map_add, h.net.mirror] at e
  rw [← e, h.undo_add]

theorem undo_sub (y) :
    undo d F t y - y = - F t (undo d F t y) (undo d F t y) := by
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_add_neg]
  exact eq_sub_iff_add_eq.mpr (h.undo_eq ..)

theorem undo_tendsto [BaseAPI] {α : Type} {l : Filter α} {u : α → ℝ}
    {g : α → StateField} {x : StateField} (hu : Tendsto u l (𝓝 t)) (hg : Tendsto g l (𝓝 x))
    (w : Wt Idx) :
    WTendsto w (fun i => undo d F (u i) (g i) - g i) l (undo d F t x - x) := by
  have he : Tendsto (fun i => undo d F (u i) (g i)) l (𝓝 (undo d F t x)) := by
    unfold undo
    induction steps d with
    | zero => exact hg
    | succ n ih =>
      simp only [Function.iterate_succ_apply' _ n]
      exact hg.sub (h.net.tendsto hu ih ih w).tendsto
  simp only [h.undo_sub]
  exact (h.net.tendsto hu he he w).neg

end Model
end

/-! ## The actual operators -/

structure KitPair [Period] (d : ℝ) where
  f : Chain
  g : Chain
  model : Model d f g

variable [Request] [Design] [Scene] [Stage] [TieSym] [Mosaic]

def pick [UIdx] : KitPair (m ^ (-2 : ℝ)) := by
  classical
  exact if h : Model (m ^ (-2 : ℝ)) candidate coCandidate then ⟨_,_,h⟩
    else ⟨0,0,.zero⟩

attribute [irreducible] pick

@[instance_reducible] def makeTie : Tie where
  tie := bil (pick.model.net.bilinear tT)
  coTie := bil (pick.model.co.bilinear tT)
  untie := undo (m ^ (-2 : ℝ)) pick.f tT

attribute [local instance] makeTie

theorem tieAPI [BaseAPI] : TieAPI where
  untie_add := pick.model.undo_add tT
  untie_eq := pick.model.undo_eq tT
  tie_comm := pick.model.symm tT
  coTie_pair x y z := (pick.model.transpose tT x y z).trans
    ((pick.model.net.finite tT x y).cbra_comm z).symm
  bar_tie := pick.model.net.bar tT
  bar_coTie := pick.model.co.bar tT
  bar_untie := pick.model.undo_bar tT
  reflect_tie := pick.model.net.mirror tT
  reflect_coTie := pick.model.co.mirror tT
  reflect_untie := pick.model.undo_mirror tT
  triangle y _ hx := pick.model.triangle tT y hx
  separate _ hx hy := pick.model.separate tT hx hy
  co_triangle x _ _ hy := pick.model.co_triangle tT x hy
  tie_finite := pick.model.net.finite tT
  coTie_finite := pick.model.co.finite tT
  tie_high := pick.model.net.high tT
  coTie_high := pick.model.co.high tT
  tie_tendsto hf hg hh w := pick.model.net.tendsto hf hg hh w
  coTie_tendsto hf hg hh w := pick.model.co.tendsto hf hg hh w
  untie_tendsto hf hg w := pick.model.undo_tendsto tT hf hg w

theorem pairFormula [Pace] [SiteAPI] [StageDuo] [BeamAPI] [PhysicalBeamAPI] [LocalGeoAPI]
    [BaseAPI] [MirrorOK] [CutAPI] : PairFormula where
  exact := by
    filter_upwards [candidate_ok] with i h
    intro _
    change pick.f tT = _ ∧ pick.g tT = _
    rw [pick, dite_eq_left h]
    exact candidate_formula

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Salt.makeTie SmoothBranching.ADS.Null.Salt.tieAPI
  SmoothBranching.ADS.Null.Salt.pairFormula

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt
