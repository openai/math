module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Dye
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.AAll
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip.Cost
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Columns

After the extension construction of `Column.Tower`, `Column.Dye`,
we check path safety and symplecticity, then assemble
`columnSpec`.

## Safety of columns

Tubes in which we control all compositions, radii fixed or given by
a power of τ according to the coordinates and estimate required.

In **depth** coordinates (`u,v`), we use a radius of order τ. This
lets us concatenate the `Trip.Fee` estimates for links (physical safety
for the prefixes).

In **unscaled** coordinates (`u,X`), we get analytic control of the
column itself (final reduced map) with radius independent of depth.

In each case the key is that when moving up the column, the leading
model already respects the desired radii. The extra factor in the
Lipschitz bound is at most `1 + O(τ)`.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Set Filter Metric
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

namespace Column
section Safety
variable {d D : ℕ} {S : Stage d}

/-! ## Tubes -/

/-- Propagate a complex ball at a suitable radius at each depth.
Radius at least a fixed multiple of `t` (τ or 1). -/
private def Tubes (t : ℕ → ℝ) (s : ℕ → Set (Loc d)) (g : ℕ → Loc d → Loc d) : Prop :=
  ∀ ρ > 0, ∃ r > 0, ∃ R : ℕ → ℝ,
    (∀ i, 0 < R i) ∧ (∀ i, r * t i ≤ R i) ∧ (∀ i, R i ≤ ρ) ∧
    (∀ i, R (i+1) ≤ R i) ∧
    ∀ i, ∀ x ∈ s i, ABound (R (i+1)) (fun y => g i y - g i x) x (R i)

private theorem tubes_of_move (h : 2 ≤ S.M)
    {m : ℝ} (hm : 1 ≤ m) {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Ioc 0 1)
    (ht' : ∀ i, m * t (i+1) = t i)
    {s : ℕ → Set (Loc d)} {g : ℕ → Loc d → Loc d} {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (move : ∀ a ∈ Ioc 0 r, ∀ i, ∀ x ∈ s i,
      ABound a (fun y => g i y - g i x) x ((m + C * S.τ i) * a)) :
    Tubes t s g := by
  intro ρ hρ
  let δ := min ρ r
  have hδ := lt_min hρ hr
  let w i := 2*C * (S.τ i - 1)
  let R i := δ * t i * Real.exp (w i)
  have pos i : 0 < R i := mul_pos (mul_pos hδ (ht i).1) (Real.exp_pos _)
  have hi i : R i ≤ δ :=
    (mul_le_of_le_one_right (mul_pos hδ (ht i).1).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
        (mul_pos zero_lt_two hC).le (sub_nonpos.mpr (S.τ_le_one i))))).trans
      (mul_le_of_le_one_right hδ.le (ht i).2)
  have step i : (m + C * S.τ i) * R (i+1) ≤ R i := by
    have hw : C * S.τ i + 1 ≤ Real.exp (w i - w (i+1)) := by
      unfold w
      rw [S.τ_succ]
      apply le_trans _ (Real.add_one_le_exp _)
      est [h, hC, S.τ_pos i]
    calc
      _ ≤ (m * Real.exp (w i - w (i+1))) * R (i+1) :=
        mul_le_mul_of_nonneg_right (by est [hw, hm, hC, S.τ_pos i]) (pos _).le
      _ = δ * (m * t (i+1)) * (Real.exp (w i - w (i+1)) * Real.exp (w (i+1))) := by
        unfold R; ac_rfl
      _ = R i := by rw [ht', ← Real.exp_add, sub_add_cancel]
  refine ⟨δ * Real.exp (-(2*C)), mul_pos hδ (Real.exp_pos _),
    R, pos, fun i => ?_, fun i => (hi i).trans (min_le_left ..),
    fun i => le_trans ?_ (step i), fun i x hx => ?_⟩
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by unfold w; est [hC, S.τ_pos i])) (mul_pos hδ (ht i).1).le
  · exact le_mul_of_one_le_left (pos _).le
      (hm.trans (le_add_of_nonneg_right (mul_pos hC (S.τ_pos i)).le))
  · exact (move _ ⟨pos _, (hi _).trans (min_le_right ..)⟩ i x hx).mono (step i)

private theorem tubes (h : 2 ≤ S.M) (hD : 2 ≤ D)
    {m : ℝ} (hm : 1 ≤ m) {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Ioc 0 1)
    (ht' : ∀ i, m * t (i+1) = t i)
    {s : Set (Loc d)} {f : ℕ → Loc d → PC d} {g : PC d → PC d}
    (e : AAll s (fun i x => f i x - g x.2) (fun i => S.τ i ^ D))
    (u v : ℕ → PC d →L[ℝ] PC d)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ (S.τ i)⁻¹)
    {L : PC d →L[ℝ] PC d} (hL : ‖L‖ ≤ m)
    (hmodel : ∀ i z, v i (g (u i z)) = L z) :
    Tubes t (fun i => {x | (x.1, u i x.2) ∈ s})
      (fun i x => (x.1, v i (f i (x.1, u i x.2)))) := by
  obtain ⟨r, hr, K, hK, hE⟩ := e.bound fun i => pow_nonneg (S.τ_pos i).le _
  let C := 2 * K / r
  have hC : 0 < C := div_pos (mul_pos zero_lt_two hK) hr
  apply tubes_of_move h hm ht ht' hr hC
  rintro a ⟨ha, har⟩ i x hx
  have hτ := S.τ_pos i
  let U : Loc d →L[ℝ] Loc d := (ContinuousLinearMap.id ℝ _).prodMap (u i)
  have Un : ‖U‖ ≤ 1 := Stage.op_prod_le ContinuousLinearMap.norm_id_le (hu i)
  let F y := v i (f i (U y))
  have err : ABound r (fun y => F y - L y.2) x (K * S.τ i) := by
    have pre := (hE i (U x) hx).comp_clm hr (mul_le_of_le_one_left hr.le Un)
    refine ((pre.clm (v i)).mono ?_).congr (fun y _ => ?_)
    · calc
        _ ≤ (S.τ i)⁻¹ * (K * S.τ i ^ 2) :=
          mul_le_mul (hv i) (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hτ.le (S.τ_le_one i) hD) hK.le)
            (mul_pos hK (pow_pos hτ _)).le (inv_nonneg.mpr hτ.le)
        _ = _ := by rw [mul_left_comm, pow_two, inv_mul_cancel_left₀ hτ.ne']
    · beta_reduce; rw [map_sub, ← hmodel i]; rfl
  have ctr : ABound a (fun y => y - x) x a := ABound.sub_center
  have snd : ABound a (fun y => F y - F x) x ((m + C * S.τ i) * a) := by
    refine (((ctr.snd.clm L).add (err.variation har)).mono ?_).congr (fun y _ => ?_)
    · rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hL ha.le) (by unfold C; est)
    · beta_reduce; rw [Prod.snd_sub, map_sub, sub_sub_sub_comm (F y), add_sub_cancel]
  exact (ctr.fst.prodMk snd).mono (max_le (le_mul_of_one_le_left ha.le
    (hm.trans (le_add_of_nonneg_right (mul_pos hC hτ).le))) le_rfl)

variable (h : S.Valid D 200) (hD : 2 ≤ D) {W : Paint d} (w : S.Painted W)

/-! ## Depth coordinates: physical safety -/

include h hD in
private theorem depth_tubes (b) :
    Tubes S.τ (fun _ => S.patch ×ˢ S.strip) (fun i => ((S.link b i).map b).eval) :=
  tubes h.two_le_M hD S.one_le_M (fun i => ⟨S.τ_pos i, S.τ_le_one i⟩)
    (fun i => by rw [S.τ_succ, mul_div_cancel₀ _ S.M_pos.ne'])
    (h.approx b).estimate (fun _ => .id _ _) (fun _ => .id _ _)
    (fun _ => ContinuousLinearMap.norm_id_le)
    (fun i => ContinuousLinearMap.norm_id_le.trans (S.inv_tau_ge i))
    S.linkL_le (fun _ _ => rfl)

include h in
private theorem root_hit (b) (x) (hx : x ∈ S.patch ×ˢ S.disk) :
    (S.col b 0).Hit b x (((S.col b 0).map b).eval x) := by
  rw [Stage.col, Trip.nil_map]
  exact Trip.hit_nil b (h.charts.good (some b) 0 x hx).1

include h in
private theorem root_fee (b) :
    ∃ r > 0, ∃ C > 0, ∀ x ∈ S.patch ×ˢ S.thinPlus 0,
      (S.col b 0).Fee b x r C C := by
  have mem : ∀ᶠ x in 𝓟 (S.patch ×ˢ S.thinPlus 0), x ∈ S.patch ×ˢ S.disk :=
    eventually_principal.mpr (fun _ hx => ⟨hx.1, h.thin_disk _ hx.2⟩)
  have safe := Trip.Safe.compact (x := id) (k := 0) (τ := fun _ => 1)
    (pool := fun _ => True)
    (h.compact.prod (isCompact_closedBall ..)) (root_hit h b)
    (fun _ _ => trivial) (.of_forall fun _ => ⟨one_pos, le_rfl⟩) mem
  simpa only [eventually_principal, pow_zero, inv_one, mul_one, id_eq] using safe.fee

include w in
private theorem step (b) {i x} (hx : x ∈ S.patch ×ˢ S.thinPlus (i+1)) :
    x ∈ S.patch ×ˢ S.strip ∧
      ((S.link b i).map b).eval x ∈ S.patch ×ˢ S.thinPlus i :=
  ⟨⟨hx.1, w.strip i hx.2⟩, hx.1, (w.stepLink b i _ hx.1 _ hx.2).1⟩

include h w in
private theorem column_hit (b i) (x) (hx : x ∈ S.patch ×ˢ S.thinPlus i) :
    (S.col b i).Hit b x (((S.col b i).map b).eval x) := by
  induction i generalizing x with
  | zero => exact root_hit h b x ⟨hx.1, h.thin_disk _ hx.2⟩
  | succ i ih =>
    obtain ⟨hx, hy⟩ := step w b hx
    have hit := eventually_top.mp (eventually_wide.mp (h.link b).safe.hit) i x hx
    rw [S.col_succ, Arr.eval_mul, Stage.col]
    exact hit.concat (ih _ hy) (S.join_link b i)

include h w in
private theorem column_stock (b) :
    Trip.Stock Atom.Legit (wide ⊤ (fun i => S.patch ×ˢ S.thinPlus i))
      (fun y => S.col b y.1) := by
  obtain ⟨s, hs, hp, se⟩ := (h.link b).safe.stock
  refine ⟨s, hs, hp, eventually_wide.mpr (.of_forall fun i x hx a => ?_)⟩
  change a ∈ (S.col b i).word → a ∈ s
  induction i generalizing x with
  | zero => rw [Stage.col]; exact fun h => (List.not_mem_nil h).elim
  | succ i ih =>
    obtain ⟨hx, hy⟩ := step w b hx
    rw [Stage.col, Trip.mem_concat]
    exact fun ha => ha.elim (eventually_top.mp (eventually_wide.mp se) i x hx a) (ih _ hy)

include h hD w in
/-- Prefix fee. The link scalar/length contribution at step i costs
at most a constant times τ_i^(-2); by geometric growth so does the
total through this step. -/
private theorem column_fee (sturdy : S.Sturdy) (b) :
    ∃ r > 0, ∃ C > 0, ∀ i, ∀ x ∈ S.patch ×ˢ S.thinPlus i,
      (S.col b i).Fee b x (r * S.τ i) C (C * (S.τ i ^ 2)⁻¹) := by
  obtain ⟨a, ha, A, hA, fee⟩ := root_fee h b
  obtain ⟨e, he, B, hB, link⟩ := (sturdy b).cost
  let C := max A B
  have ca : A ≤ C := le_max_left ..
  have cb : B ≤ C := le_max_right ..
  have hC : 0 < C := hA.trans_le ca
  obtain ⟨r, hr, R, pos, lo, hi, mono, move⟩ :=
    depth_tubes h hD b _ (lt_min ha he)
  refine ⟨r, hr, C, hC, fun i x hx => Trip.Fee.mono ?_ (lo i) le_rfl le_rfl⟩
  induction i generalizing x with
  | zero =>
    rw [S.τ_zero, one_pow, inv_one, mul_one]
    exact (fee x hx).mono ((hi _).trans (min_le_left ..)) ca ca
  | succ i ih =>
    obtain ⟨hx, hy⟩ := step w b hx
    have linkFee : (S.link b i).Fee b x (R (i+1)) C (B * (S.τ i ^ 2)⁻¹) :=
      (eventually_top.mp (eventually_wide.mp link) i x hx).mono
        ((hi _).trans (min_le_right ..)) cb le_rfl
    rw [Stage.col]
    refine (linkFee.concat (ih _ hy) (S.join_link b i) (pos i) (mono i)
      (move i x hx)).mono le_rfl le_rfl ?_
    rw [S.τ_succ, div_pow, inv_div, div_eq_mul_inv, ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by est [cb, hC, h.two_le_M])
      (inv_nonneg.mpr (sq_nonneg _))

private theorem concat_nonempty {T U : Trip d} {b} (ht : False ∨ T.word ≠ []) :
    (T.concat b U).word ≠ [] := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (ht.resolve_left id)
  exact List.ne_nil_of_mem (Trip.mem_concat.mpr (Or.inl ha))

include h hD w in
private theorem path_plus (sturdy : S.Sturdy) (b) :
    S.Path 200 (S.col b) b S.thinPlus (· = 0) where
  safe := by
    refine Trip.safe_of_fee (k := 2) (.of_forall fun _ => ⟨S.τ_pos _, S.τ_le_one _⟩)
      (wide_mem.mono fun _ hx => column_hit h w b _ _ hx)
      (column_stock h w b) ?_
    obtain ⟨r, hr, C, hC, fee⟩ := column_fee h hD w sturdy b
    refine ⟨r, hr, C, hC, eventually_wide.mpr (.of_forall fun i x hx => ?_)⟩
    refine (fee i x hx).mono (mul_le_mul_of_nonneg_left ?_ hr.le)
      (le_mul_of_one_le_right hC.le ?_) le_rfl
    · exact pow_le_of_le_one (S.τ_pos i).le (S.τ_le_one i) (by decide)
    · rw [← inv_pow]
      exact one_le_pow₀ (S.inv_tau_ge i)
  nontrivial
    | 0 => Or.inl rfl
    | i+1 => Or.inr (by
      rw [Stage.col]
      exact concat_nonempty ((h.link b).nontrivial i))

include h hD w

private theorem col_path (sturdy : S.Sturdy) (b) :
    S.Path 200 (S.col b) b S.thin (· = 0) where
  safe := (path_plus h hD w sturdy b).safe.comp (f := id)
    (tendsto_wide.mpr ⟨tendsto_top, wide_mem.mono fun _ hx => ⟨hx.1, w.thin _ hx.2⟩⟩)
  nontrivial := (path_plus h hD w sturdy b).nontrivial

private theorem reach_path (sturdy : S.Sturdy) (b t) (ht : t ∈ S.legs b) :
    S.Path (300*200) (S.reach b t) b (fun i => t.word.act '' S.band t i) where
  safe := by
    let l := wide ⊤ (fun i => S.patch ×ˢ (t.word.act '' S.band t i))
    let f (y : ℕ × Loc d) := (y.1, ((S.leg b t y.1).map b).eval y.2)
    have send : ∀ᶠ y in l, y.2 ∈ S.patch ×ˢ S.output t ∧
        (f y).2 ∈ S.patch ×ˢ S.thinPlus y.1 := by
      refine eventually_wide.mpr (.of_forall ?_)
      rintro i ⟨p, z⟩ ⟨hp, z, hz, rfl⟩
      obtain ⟨hx, hy, _⟩ := w.stepLeg b i t ht p hp z hz
      exact ⟨⟨hp, mem_image_of_mem _ hx⟩, hp, hy⟩
    have leg := (against h ht).path.safe.comp (f := id)
      (tendsto_wide.mpr ⟨tendsto_top, send.mono fun _ e => e.1⟩)
    have col := (path_plus h hD w sturdy b).safe.comp (f := f)
      (tendsto_wide.mpr ⟨tendsto_top, send.mono fun _ e => e.2⟩)
    simp only [Stage.reach_map, Arr.eval_mul]
    exact leg.concat col (.of_forall fun _ => S.join_leg b t _)
  nontrivial i := Or.inr (concat_nonempty ((against h ht).path.nontrivial i))

/-! ## Unscaled coordinates -/

private def walk (S : Stage d) (b : Bool) (i : ℕ) (x : Loc d) :=
  ((S.col b i).map b).f (x.1, S.narrow i x.2)

private theorem unscaled (b) :
    ∃ r > 0, ∃ C > 0, ∀ i x, (x.1, S.narrow i x.2) ∈ S.patch ×ˢ S.thinPlus i →
      ABound r (walk S b i) x C := by
  let g i (x : Loc d) :=
    (x.1, S.expand i (along S b i (x.1, S.narrow (i+1) x.2)))
  have tube : Tubes (fun _ => 1) (fun i =>
      {x | (x.1, S.narrow (i+1) x.2) ∈ S.patch ×ˢ S.strip}) g :=
    tubes h.two_le_M hD le_rfl (fun i => ⟨one_pos, le_rfl⟩) (fun i => one_mul _)
      (h.approx b).estimate _ _ (fun i => S.narrow_le (i+1)) S.expand_le S.squeeze_le
      (fun i z => by rw [S.link_narrow, S.expand_narrow])
  obtain ⟨r, hr, R, pos, lo, hi, _, move⟩ := tube 1 one_pos
  obtain ⟨K, hK⟩ := (h.compact.prod
    (isCompact_closedBall (0 : PC d) S.room)).exists_bound_of_continuousOn continuousOn_id
  refine ⟨r, hr, max K 0 + 1, add_pos_of_nonneg_of_pos (le_max_right ..) one_pos,
    fun i x hx => ABound.shrink ?_ (by simpa only [mul_one] using lo i)⟩
  induction i generalizing x with
  | zero =>
    have z (x) : S.narrow 0 x = x := by rw [Stage.narrow_apply, Stage.τ_zero, one_smul]
    have base : walk S b 0 = Prod.snd := by
      funext x
      rw [walk, Stage.col, Trip.nil_map, z]
      rfl
    rw [base]
    rw [z] at hx
    exact ABound.id.snd.mono (add_le_add
      ((hK x ⟨hx.1, h.thin_disk _ hx.2⟩).trans (le_max_left ..)) (hi _))
  | succ i ih =>
    obtain ⟨hx, hy⟩ := step w b hx
    have eq : walk S b (i+1) = fun x => walk S b i (g i x) := by
      funext x
      simp only [walk, S.col_succ, g, S.narrow_expand]
      rfl
    rw [eq]
    refine (ih (g i x) ?_).comp (move i x hx) (pos i)
    simp only [g, S.narrow_expand]
    exact hy

private theorem analytic (b) :
    AAll (S.patch ×ˢ S.box)
      (fun i x => ((S.col b i).map b).f (x.1, x.2.1, S.τ i • x.2.2)) 1 := by
  obtain ⟨r, hr, C, hC, u⟩ := unscaled h hD w b
  exact aAll_one.mpr ⟨r, hr, C, hC, fun i x hx =>
    u i x ⟨hx.1, w.thin i (S.narrow_box hx.2 i)⟩⟩

private theorem analyticLeg (b t) (ht : t ∈ S.legs b) :
    AEst (wide ⊤ (fun i =>
      S.patch ×ˢ {z ∈ S.box | (z.1, S.τ i • z.2) ∈ S.band t i})) Prod.snd 1
      (fun y x => ((S.reach b t y.1).map b).f
        (x.1, t.word.act (x.2.1, S.τ y.1 • x.2.2))) 1 := by
  let g i (x : Loc d) :=
    (x.1, S.expand i (enter S b t i (x.1, S.narrow i x.2)))
  have tube : Tubes (fun _ => 1) (fun i =>
      {x | (x.1, S.narrow i x.2) ∈ S.patch ×ˢ S.input t}) g :=
    tubes h.two_le_M hD le_rfl (fun i => ⟨one_pos, le_rfl⟩) (fun i => one_mul _)
      (g := id) (enter_estimate h ht) _ _ S.narrow_le S.expand_le
      ContinuousLinearMap.norm_id_le (fun i z => S.expand_narrow i z)
  obtain ⟨r₀, hr₀, C, hC, u⟩ := unscaled h hD w b
  obtain ⟨r, hr, R, _, lo, hi, _, move⟩ := tube r₀ hr₀
  refine ⟨.of_forall (fun _ => one_pos), r, hr, C, hC,
    eventually_wide.mpr (.of_forall fun i x hx => ?_)⟩
  obtain ⟨mem, step, _⟩ := w.stepLeg b i t ht _ hx.1 (S.narrow i x.2) hx.2.2
  have on : ((g i x).1, S.narrow i (g i x).2) ∈ S.patch ×ˢ S.thinPlus i := by
    simp only [g, S.narrow_expand]
    exact ⟨hx.1, step⟩
  have bd := (u i (g i x) on).comp
    ((move i x ⟨hx.1, mem⟩).mono (hi i)) hr₀
  have restrict := bd.shrink (lo (i+1))
  simp only [walk, g, S.narrow_expand, mul_one] at restrict
  simp only [Pi.one_apply, abs_one, S.reach_map, mul_one]
  exact restrict

end Safety

variable {d D N k : ℕ}

/-! ## Form jet

The exact pullback identity holds as a germ at every plaque point for the
**finite** column (without leg), with factor depending on depth. So we can
equate jets, then pass to the limit using the mixed convergence.
-/

section Form
variable {P : Plant d} (h : P.toStage.Valid D 200) {W : Paint d}
  (pal : Palette P.toStage W) (paint : P.Painting W)
  {x : Loc d} (hp : x.1 ∈ P.patch)

private def form (P : Plant d) (u v : PC d) (f : Loc d → PC d) (y : Loc d) : ℝ :=
  P.S 0 y.1 * std d (fderiv ℝ f y (0,u)) (fderiv ℝ f y (0,v))

private theorem std_depth (i) (p) (u v) :
    P.S i p * std d (P.depth i u) (P.depth i v) = P.factor i p * std d u v := by
  simp only [std_apply, Stage.depth, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Stage.factor, ← mul_sub]
  est [P.τ_pos i]

include h pal paint hp in
private theorem finite_jet (hx : x.2 ∈ P.box) (hy : x.2.1 = 0) (b i u v) :
    form P u v (P.co b i) =ᶠ[𝓝 x] (fun y => P.factor i y.1 * std d u v) := by
  let G : Loc d →L[ℝ] Loc d := (ContinuousLinearMap.id ℝ _).prodMap (P.depthL i)
  have narrow : P.depth i x.2 = P.narrow i x.2 := by
    rw [Stage.depth, Stage.narrow_apply, hy, smul_zero]
  have mem : (G x).2 ∈ P.thinPlus i := h.thin_plus i (show P.depth i x.2 ∈ _ from
    narrow.symm ▸ P.narrow_box hx i)
  let A := (P.col b i).map b
  have reg := (column_hit h paint.painted b i (G x) ⟨hp, mem⟩).reg_map
  rw [Stage.col_start, Stage.col_finish] at reg
  have cont := G.continuous.continuousAt (x := x)
  have eq : P.co b i =ᶠ[𝓝 x] A.f ∘ G := by
    refine (cont.eventually
      (agree h pal paint b i (x := G x) hp mem)).mono (fun y e => ?_)
    change P.co b i (y.1, P.units i (P.depth i y.2)) = A.f (G y) at e
    rwa [Stage.units_depth, Prod.mk.eta] at e
  filter_upwards [eq.fderiv (𝕜 := ℝ), cont.eventually reg.eventually] with y e r
  have use w : fderiv ℝ (P.co b i) y (0,w) =
      fderiv ℝ (A.red (G y).1) (G y).2 (P.depth i w) := by
    rw [e, fderiv_comp y r.analytic_f.differentiableAt G.differentiableAt,
      G.fderiv, r.fderiv_red]
    rfl
  rw [form, use, use, ← std_depth]
  exact r.symp (P.depth i u) (P.depth i v)

include h

private theorem conv {E F : Type} [FastBox E] [FastBox F]
    {s : Set E} {f : ℕ → E → F} {g : E → F} {a : E} (ha : a ∈ s) (hN : 0 < N)
    (hg : ContDiffAt ℝ k g a)
    (e : CEst k (wide ⊤ (fun _ => s)) Prod.snd (fun _ => 1)
      (fun y => f y.1 - g) (fun y => P.τ y.1 ^ N)) :
    CConv k atTop a f g := by
  obtain ⟨r, hr, C, _, est'⟩ := e.bound_ball
  have small := (h.tendsto_tau.pow N).abs.const_mul C
  rw [zero_pow hN.ne', abs_zero, mul_zero] at small
  refine cConv_nat.mpr ⟨hg, _, ball_mem_nhds a (mul_pos hr one_pos), fun ε hε =>
    (small.eventually (ge_mem_nhds hε)).mono fun i hi y hy => ?_⟩
  exact (cScaled_one.mp
    (eventually_top.mp (eventually_wide.mp est') i a ha y hy)).mono hi

include pal paint hp in
private theorem jet (hD : 0 < D) (hN : 0 < N) (sm : Smooth P k N)
    (hx : x.2 ∈ P.box) (hy : x.2.1 = 0) (b u v) {j} (hj : j ≤ k) :
    iteratedFDeriv ℝ j (P.plaqueForm b u v) x =
      iteratedFDeriv ℝ j (fun y => P.χ y.1 * std d u v) x := by
  have lim : ContDiffAt ℝ ↑(k+1) (P.limit b) x := by
    have ok := eventually_principal.mp (sm.bound b).jet.contDiffAt x ⟨hp, trivial⟩
    rw [← sub_add_cancel (P.limit b) Prod.snd]
    exact ContDiffAt.add ok contDiffAt_snd
  have co := conv h (a := x) (s := P.patch ×ˢ univ) (f := P.co b) ⟨hp, trivial⟩ hN lim (sm.co b).rate
  have dco (w : Loc d) :=
    (co.fderiv (k' := k) (by simp)).clm_apply
      (cConv_const (tendsto_const_nhds (x := w)))
  have root : CConv k (atTop (α := ℕ)) x.1 (fun _ => P.S 0) (P.S 0) := by
    have eq : P.S 0 = P.factor 0 := by funext p; rw [Stage.factor, P.τ_zero, one_pow, div_one]
    rw [eq]
    obtain ⟨_, r, _, _, e⟩ := h.scale.bound.one
    exact cConv_fixed (((e 0 x.1 hp).analyticAt r).eventually_analyticAt.mono
      fun _ hy => hy.contDiffAt)
  have lhs : CConv k atTop x (fun i => form P u v (P.co b i)) (P.plaqueForm b u v) :=
    (root.comp_clm (z := x) (.fst ℝ Param (PC d))).mul (((dco (0,u)).clm (std d)).clm_apply (dco (0,v)))
  have ratio := conv h hp hD (h.scale.limit _ hp).2.contDiffAt
    (f := P.factor) (h.scale.rate.cEst k)
  have rhs : CConv k atTop x (fun i y => P.factor i y.1 * std d u v)
      (fun y => P.χ y.1 * std d u v) :=
    (ratio.comp_clm (z := x) (.fst ℝ Param (PC d))).mul (cConv_const tendsto_const_nhds)
  have jle : 0 + (j : WithTop ℕ∞) ≤ k := by simpa
  refine tendsto_nhds_unique_of_eventuallyEq
    (lhs.iteratedFDeriv j jle).tendsto_center
    (rhs.iteratedFDeriv j jle).tendsto_center (.of_forall fun i => ?_)
  exact ((finite_jet h pal paint hp hx hy b i u v).iteratedFDeriv ℝ j).self_of_nhds

end Form

/-! ## Assembly -/

section Relax
variable {S : Stage d} {B C : ℕ}

private theorem relax_path (cost : B ≤ C) {T b s allow}
    (a : S.Path B T b s allow) : S.Path C T b s allow :=
  ⟨a.safe.mono cost, a.nontrivial⟩

private theorem relax_power (n : N ≤ D) (i) : S.τ i ^ D ≤ S.τ i ^ N :=
  pow_le_pow_of_le_one (S.τ_pos i).le (S.τ_le_one i) n

private theorem relax_all {E F : Type} [FastBox E] [FastBox F]
    (n : N ≤ D) {s} {f : ℕ → E → F} (a : AAll s f (fun i => S.τ i ^ D)) :
    AAll s f (fun i => S.τ i ^ N) := by
  refine a.mono (Asymptotics.isBigO_of_le _ fun y => ?_)
  simp only [norm_pow, Real.norm_of_nonneg (S.τ_pos _).le]
  exact relax_power n _

private theorem relax_bias (cost : B ≤ C) {g}
    (a : S.BiasBound B g) : S.BiasBound C g := by
  refine AEst.mono a (Asymptotics.isBigO_of_le _ fun y => ?_)
  simp only [norm_inv, norm_pow, Real.norm_of_nonneg (S.τ_pos _).le]
  exact inv_anti₀ (pow_pos (S.τ_pos _) _) (relax_power cost _)

private theorem relax_stage (h : S.Valid D B) (n : N ≤ D) (cost : B ≤ C) :
    S.Valid N C := by
  have approx {s f g} (a : S.Approx D s f g) : S.Approx N s f g :=
    ⟨relax_all n a.estimate, fun i p hp z hz => (a.small i p hp z hz).mono
      (mul_le_mul_of_nonneg_left (relax_power n i) h.positive.le)⟩
  have track {s T b w g} (a : S.Track D B s T b w g) : S.Track N C s T b w g :=
    ⟨relax_path cost a.path, approx a.approx, relax_all (by omega) a.scalar⟩
  have work {t T b g} (a : S.Works D B t T b g) : S.Works N C t T b g :=
    ⟨track a.along, track a.against⟩
  exact { h with
    scale := { h.scale with rate := relax_all n h.scale.rate }
    bias := relax_bias cost h.bias
    legBias := fun b t ht => relax_bias cost (h.legBias b t ht)
    thru := fun t ht => work (h.thru t ht)
    leg := fun b t ht => work (h.leg b t ht)
    link := fun b => relax_path cost (h.link b)
    approx := fun b => approx (h.approx b) }

end Relax

private theorem assemble {P : Plant d} (n : N ≤ D) (hD : 2 ≤ D) (hN : 1 ≤ N)
    (h : P.toStage.Valid D 200) (sturdy : P.Sturdy)
    {W} (pal : Palette P.toStage W) (paint : P.Painting W) (sm : Smooth P k N)
    (lo : P.tolerance ≤ P.error) (hi : P.error ≤ min (1/2) P.R) :
    P.Valid k N (300*200) where
  toValid := relax_stage h n (by decide)
  tolerance := lo
  error := hi
  bound := sm.bound
  close := sm.close
  jet b _ hx hy u v _ hj :=
    jet h pal paint hx.1 (by omega) hN sm hx.2 hy b u v hj
  co := sm.co
  coLeg := sm.coLeg
  col b := relax_path (by decide) (col_path h hD paint.painted sturdy b)
  reach := reach_path h hD paint.painted sturdy
  agree b i _ hx := agree h pal paint b i hx.1 (h.thin_plus i hx.2)
  agreeLeg _ i _ ht _ hx := agree_leg h pal paint i ht hx.1 hx.2
  analytic := analytic h hD paint.painted
  analyticLeg := analyticLeg h hD paint.painted

end Column

open Column

/-- Construct an installation with extended columns from a compiled stage.
We require large enough power and small enough tolerance. We use a bigger
absolute cost exponent than that of the stage, for the final concatenation
of leg and column. -/
public theorem columnSpec :
    ∀ k N : ℕ, 1 ≤ N → ∃ D ≥ 1,
    ∀ {d} {r : SyncReq d}, r.Valid →
    ∀ {radix buffer ε}, 0 < buffer → 0 < ε →
      ∃ cap > 0,
      ∀ {S : Stage d}, S.req = r → S.radix = radix → S.buffer = buffer →
        S.Valid D 200 → S.Sturdy → S.tolerance ≤ cap →
        ∃ P : Plant d, P.toStage = S ∧ P.error < ε ∧
          P.Valid k N (300*200) ∧ ∃ W, P.Painting W := by
  intro k N hN
  have boostD : 2 ≤ boost (k+2) N := by unfold boost; omega
  refine ⟨_, le_trans (by decide) boostD, ?_⟩
  intro d q hq radix buffer ε hb hε
  obtain ⟨δ, hd, hδ⟩ := exists_between (lt_min hε (lt_min
    (show (0:ℝ) < 1/2 by norm_num) hq.pos))
  obtain ⟨η, ht, hη⟩ := exists_between
    (lt_min (show (0:ℝ) < 1/100 by norm_num) (div_pos hd (show 0 < (4:ℝ) by norm_num)))
  have hm : 0 < (2:ℝ) ^ radix := pow_pos zero_lt_two _
  obtain ⟨a, ha, method⟩ := (eventually_mem_nhdsWithin.and
    (dyes (show 1 ≤ k+2 by omega) N hq hb hm ht)).exists
  refine ⟨min a (min δ (q.radius / 16)), lt_min ha (lt_min hd (by est [hq.pos])), ?_⟩
  rintro S rfl rfl rfl h sturdy htolerance
  obtain ⟨ha, lo, cap⟩ := (le_min_iff.trans (and_congr_right fun _ => le_min_iff)).mp htolerance
  obtain ⟨W, pal, l, e⟩ := method rfl rfl rfl h ha
  obtain ⟨P, rfl, rfl, paint, sm⟩ := smooth h.two_le_M hN
    ⟨ht, (lt_min_iff.mp hη).1.le⟩
    (show 4 * η < δ by est [(lt_min_iff.mp hη).2]) (painted h boostD pal cap) l e
  exact ⟨P, rfl, (lt_min_iff.mp hδ).1, Column.assemble (by unfold boost; omega) boostD hN
    h sturdy pal paint sm lo (lt_min_iff.mp hδ).2.le, W, paint⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
