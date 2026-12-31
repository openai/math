module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.Stress.Definition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Pull
public import OAI.Analysis.AsymptoticField.Flow.Lyap
public import OAI.Analysis.AsymptoticField.Flow.RoomAPI
import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds
import OAI.Analysis.AsymptoticField.Stress.Bounds

/-!
# Ambient distortion via the program gauge

Uses of Play include traversing a long, deep excursion by repeated calls
(or traversing *one* small-depth leg in the comparison scheme); here
we are concerned with stability along any ambient trajectory within
such a call, with given width budget.

The gauge recording initial (program) positions, defined globally,
shuts off first-exit issues: in that gauge there is a fixed ball
of drift strictly to spare. It also exploits curvature control on the
inverse coordinates to avoid a superpolynomial Grönwall loss; the
linear cost is just the product of endpoint costs of coordinate
changes.
-/

open OAI.Analysis.AsymptoticField Flow
open Stress OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.Asymptotic

open Set Metric Function Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Wind.Play

/-- First-order smallness condition for speed excess over the given command. -/
structure Tiny (P : Play) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (t : 𝓡) (x : AsymptoticVector3) (δ : ℝ) : Prop where
  vel : ‖v t x - P.prog t x‖ ≤ δ
  jac : ‖jacobianWithin univ (v t) x - jacobianWithin univ (P.prog t) x‖ ≤ δ

variable [HarmCol]

theorem prog_inTime (P : Play) (a b t : 𝓡) :
    (P.inTime a b).prog t = b • P.prog (a + b * t) := by
  funext x
  exact VJet.ceval_smul ..

theorem prog_cdiv (P : Play) (t x) : cdiv univ (P.prog t) x = 0 :=
  VJet.cdiv_ceval _ _

theorem prog_ccurl (P : Play) (t x) : ccurl univ (P.prog t) x = 0 :=
  VJet.ccurl_ceval _ _

theorem prog_regular (P : Play) (t : 𝓡) : Regular (P.prog t) :=
  VJet.regular_ceval_at_jetNorm _

theorem Good.regular_prog {P : Play} {W ε T L} (h : P.Good W ε T L univ) :
    Regular (uncurry P.prog) :=
  NearlyInternal.RegOn.ceval (h.regular_cmd.after RegularOn.id.fst) RegularOn.id.snd

variable {P : Play} {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
  {t : 𝓡} {x : AsymptoticVector3} {δ : ℝ} {μ : 𝓡}

theorem Tiny.of_eq {q} (e : v t = P.prog t + μ • q) (r : RegularAt q x)
    (vel : ‖μ‖ * ‖q x‖ ≤ δ)
    (jac : ‖μ‖ * ‖jacobianWithin univ q x‖ ≤ δ) :
    P.Tiny v t x δ := by
  have h := (P.prog_regular t).regAt (x := x) univ_mem
  have m : RegularAt (μ • q) x := (RegularAt.const μ).smul r
  constructor <;> rw [e]
  · rwa [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, norm_smul]
  · rwa [jacobianWithin_add h.diff m.diff, add_sub_cancel_left,
      show jacobianWithin univ (μ • q) x = _ from jacobianWithin_smul_left q μ, norm_smul]

theorem Tiny.of_vort [NearlyInternal.ColKernelTheory] {f}
    (e : v t = P.prog t + μ • NearlyInternal.cBs f)
    (r : Regular f) (supp : support f ⊆ closedBall 0 1)
    {A : ℝ} (h : ∀ x, ‖f x‖ ≤ A) (pay : ‖μ‖ * A ≤ δ) :
    P.Tiny v t x δ :=
  let b := Raw.Proof.bounded supp
  .of_eq e ((NearlyInternal.cBs_op.reg r b).regAt univ_mem)
    ((mul_le_mul_of_nonneg_left (NearlyInternal.cBs_le_unit r supp h _) (norm_nonneg _)).trans pay)
    ((mul_le_mul_of_nonneg_left (NearlyInternal.jacobianWithin_cBs_le r b h _)
      (norm_nonneg _)).trans pay)

theorem Tiny.of_vel [NearlyInternal.ColKernelTheory] {f : Raw} (e : v t = f.vel (P.prog t) μ)
    {C} (h : f.Window C)
    (vel : ‖μ‖ * ‖f.b x‖ ≤ δ)
    (jac : ‖μ‖ * ‖jacobianWithin univ f.b x‖ ≤ δ) :
    P.Tiny v t x δ :=
  .of_eq e ((Raw.Proof.induced h).reg.regAt univ_mem) vel jac

end Wind.Play

variable {v H K : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {I : Set 𝓡}
  {a b : 𝓡} {y d : 𝓡 → AsymptoticVector3} {M N W L R : ℝ}

/-! ### Room improvements by tangent bounds -/

private theorem Room.improve (r : Room v H I W 1 M)
    (hw : 1 ≤ W) (hn : 0 ≤ N)
    (bound : ∀ ⦃a b y⦄, uIcc a b ⊆ I → CTraj v y (uIcc a b) → ‖y a‖ ≤ W →
      ∀ ⦃K d⦄, (K = v ∨ K = H) → CTraj (clin K y) d (uIcc a b) →
        ‖d b‖ ≤ N * ‖d a‖) :
    Room v H I W 1 N := by
  have cheap {a b y} (i : uIcc a b ⊆ I) (hy : CTraj v y (uIcc a b)) (hx : ‖y a‖ ≤ W)
      {K} (h : K = v ∨ K = H) (m : LinStable (clin K y) a b M) :
      LinStable (clin K y) a b N := by
    refine {m with nonneg := hn, bound := ?_}
    intro s hs t ht d hd
    have l := uIcc_subset_uIcc_left hs
    have sub := (uIcc_subset_uIcc_left ht).trans (uIcc_subset_uIcc_right hs)
    exact bound (sub.trans i) (hy.mono sub) (r.stays hw (l.trans i) (hy.mono l) hx) h hd
  exact { r with
    stable := fun i hy hx => cheap i hy hx (.inl rfl) (r.stable i hy hx)
    program := fun i hy hx => cheap i hy hx (.inr rfl) (r.program i hy hx) }

/-! ### Ambient distortion -/

namespace Wind.Play.Good

variable {P : Play} {T ε δ C : ℝ} (g : P.Good W ε T L univ)
  {x : AsymptoticVector3} {t : 𝓡}

include g

private theorem dome : IsOpen (closedBall (0 : AsymptoticVector3) W) :=
  IsUltrametricDist.isOpen_closedBall _ (zero_lt_one.trans_le g.workspace).ne'

theorem gauge [HarmCol] :
    Lyap P.b P.prog (univ ×ˢ closedBall 0 W) := by
  apply Lyap.from_inv (f := P.f) isOpen_univ g.dome (g.regular_b.mono (subset_univ _))
  · exact fun t _ x _ => (P.prog_regular t).regAt univ_mem
  · intro t _
    have hf : MapsTo (P.f t) (closedBall 0 W) (closedBall 0 W) := by
      intro x hx
      rw [mem_closedBall_zero_iff] at *
      exact g.control_f.norm_le t hx g.workspace
    refine ⟨⟨hf, (g.atAll t).left.injective.injOn, ?_⟩, fun x _ => (g.atAll t).left _⟩
    exact fun x hx => ⟨_, mem_closedBall_zero_iff.mpr
      (g.control_b.norm_le t (mem_closedBall_zero_iff.mp hx) g.workspace), (g.atAll t).right _⟩
  · exact fun t _ x hx => (g.atAll t).ode (mem_closedBall_zero_iff.mp hx)

theorem b_lower (df : ‖jacobianWithin univ (P.f t) (P.b t x)‖ ≤ C) (z) :
    ‖z‖ ≤ C * ‖jacobianWithin univ (P.b t) x *ᵥ z‖ :=
  norm_le_inv_mulVec (g.jac_one _ _) df z

/-- If drift in the program gauge has speed sharply below one,
then there is no exit; gauge changes by less than one. The argument
uses NI of the gauge also outside the workspace. -/
theorem confine [HarmCol] (hy : CTraj v y (uIcc a b))
    (speed : ∀ t ∈ uIcc a b, ‖y t‖ ≤ W →
      ‖jacobianWithin univ (P.b t) (y t) *ᵥ (v t (y t) - P.prog t (y t))‖ ≤ R)
    (hR : 0 ≤ R) (gap : R * ‖b - a‖ < 1) (hx : ‖y a‖ ≤ W) :
    ‖P.b b (y b) - P.b a (y a)‖ < 1 ∧ max 1 ‖y b‖ = max 1 ‖y a‖ := by
  have ni : NearlyInternalOn (fun t => P.b t (y t) - P.b a (y a)) (uIcc a b) :=
    (g.ni_b.comp (NearlyInternalOn.id.prod hy.ni) (fun _ _ => ⟨trivial, trivial⟩)).sub (.const _)
  have rad s (h : ‖P.b s (y s) - P.b a (y a)‖ ≤ 1) :
      max 1 ‖y s‖ = max 1 ‖y a‖ := by
    rw [← g.control_b.norm s, ← g.control_b.norm a (y a), max_comm,
      um_max_eq h, max_comm]
  suffices ‖P.b b (y b) - P.b a (y a)‖ < 1 from ⟨this, rad b this.le⟩
  refine ni.bootstrap (by simp) ?_ _ right_mem_uIcc
  intro t ht h
  have sub := uIcc_subset_uIcc_left ht
  have stays s (hs : s ∈ uIcc a t) : ‖y s‖ ≤ W :=
    shell_le (rad s (h s hs)) g.workspace hx
  refine (Lyap.drift g.gauge (hy.mono sub)
    (fun s hs => ⟨trivial, mem_closedBall_zero_iff.mpr (stays s hs)⟩)
    (fun s hs => speed s (sub hs) (stays s hs))).trans_lt ?_
  exact (mul_le_mul_of_nonneg_left (norm_le_norm_of_abs_le_abs
    (abs_sub_le_of_uIcc_subset_uIcc sub)) hR).trans_lt gap

section

local notation "Q" => P.b t
local notation "F" => P.f t

variable {A D : ℝ} (price : PullBound (P.f t) (P.b t x) A D)
include price

private theorem curvature (z) :
    ‖dirDerivWithin univ z (jacobianWithin univ Q) x‖ ≤ D * ‖jacobianWithin univ Q x *ᵥ z‖ := by
  let J y := (jacobianWithin univ F y)⁻¹
  have e : jacobianWithin univ Q = fun y => J (Q y) := funext (g.back_jac t)
  have r : RegularAt J (Q x) := price.reg.cjac.matInv price.det_ne
  conv_lhs =>
    rw [e, r.cdr.dirDerivWithin_comp (g.reg_b_slice t x).cdr
      (mapsTo_univ ..), ← jacobianWithin_mulVec]
  exact price.dinv _

/-- Drift in the program gauge, including tangent level.
Both are bounded at the paired coordinate price times the excess. -/
theorem cheap_pull {H v K : AsymptoticVector3 → AsymptoticVector3}
    (b : D * ‖v x - H x‖ ≤ R) (db : D * ‖jacobianWithin univ K x - jacobianWithin univ H x‖ ≤ R) :
    ‖jacobianWithin univ Q x *ᵥ (v x - H x)‖ ≤ R ∧
      Lyap.Cheap Q H v K x R := by
  refine ⟨(norm_mulVec_le ..).trans (le_trans ?_ b),
    Lyap.cheap' (g.b_lower le_rfl) (g.curvature price) b ?_⟩
  · rw [g.back_jac]
    exact mul_le_mul_of_nonneg_right (price.inv.trans price.le) (norm_nonneg _)
  · rw [g.back_jac, mul_comm ‖_⁻¹‖]
    exact (mul_le_mul_of_nonneg_right price.prod (norm_nonneg _)).trans db

theorem cheap (tiny : P.Tiny v t x δ)
    {K} (ke : K = v t ∨ K = P.prog t) (h : D * δ ≤ R) :
    ‖jacobianWithin univ Q x *ᵥ (v t x - P.prog t x)‖ ≤ R ∧
      Lyap.Cheap Q (P.prog t) (v t) K x R := by
  have n := (norm_nonneg _).trans (price.jac.trans price.le)
  refine g.cheap_pull price ((mul_le_mul_of_nonneg_left tiny.vel n).trans h)
    ((mul_le_mul_of_nonneg_left ?_ n).trans h)
  rcases ke with rfl | rfl
  · exact tiny.jac
  · rw [sub_self, norm_zero]
    exact (norm_nonneg _).trans tiny.vel

end

variable [HarmCol]

private theorem bound (large : 1 ≤ C) (pos : 0 ≤ δ)
    (gap : C ^ 3 * δ < 1) (short : ‖b - a‖ ≤ 1)
    (hy : CTraj v y (uIcc a b))
    (ke : K = v ∨ K = P.prog)
    (hd : CTraj (clin K y) d (uIcc a b))
    (h : ∀ t ∈ uIcc a b, ‖y t‖ ≤ W ∧ P.Tiny v t (y t) δ ∧
      PullBound (P.f t) (P.b t (y t)) C (C ^ 3)) :
    ‖d b‖ ≤ C ^ 2 * ‖d a‖ := by
  have hn := zero_le_one.trans large
  have pos' := mul_nonneg (pow_nonneg hn 3) pos
  have p := h b right_mem_uIcc
  rw [sq]
  have var := g.gauge.variation hy
    (fun t ht => ⟨trivial, mem_closedBall_zero_iff.mpr (h t ht).1⟩)
    hd (fun t ht => (g.cheap (h t ht).2.2 (h t ht).2.1
      (ke.imp (congrFun · t) (congrFun · t)) le_rfl).2)
    pos' ((mul_le_of_le_one_right pos' short).trans_lt gap)
  refine Lyap.cost_bound var.1 ?_ hn (g.b_lower p.2.2.jac)
  rw [g.back_jac]
  exact (h a left_mem_uIcc).2.2.inv

/-- Ambient stability along a single path, using uniform prices. -/
theorem path
    (ht : T⁻¹ ≤ C) (hl : L⁻¹ ≤ C)
    (pos : 0 ≤ δ) (gap : C ^ 3 * δ < 1)
    (short : ‖b - a‖ ≤ 1)
    (hy : CTraj v y (uIcc a b))
    (ke : K = v ∨ K = P.prog)
    (hd : CTraj (clin K y) d (uIcc a b))
    (h : ∀ t ∈ uIcc a b, ‖y t‖ ≤ W ∧ P.Tiny v t (y t) δ) :
    ‖d b‖ ≤ C ^ 2 * ‖d a‖ := by
  have large := (one_le_inv₀ g.space_pos).mpr g.space_le |>.trans hl
  refine g.bound large pos gap short hy ke hd ?_
  intro t i
  exact ⟨(h t i).1, (h t i).2, g.priced ht hl⟩

/-- Ambient stability for a programmed call, using uniform prices
on the workspace. -/
theorem room
    (ht : T⁻¹ ≤ C) (hl : L⁻¹ ≤ C)
    (pos : 0 ≤ δ) (gap : C ^ 3 * δ < 1)
    (short : ∀ a ∈ I, ∀ b ∈ I, ‖b - a‖ ≤ 1)
    (reg : RegularOn (Function.uncurry v) (I ×ˢ univ))
    (tiny : ∀ t ∈ I, ∀ x, ‖x‖ ≤ W → P.Tiny v t x δ) :
    Room v P.prog I W 1 (C ^ 2) := by
  have large := (one_le_inv₀ g.space_pos).mpr g.space_le |>.trans hl
  have pos' := mul_nonneg (pow_nonneg (zero_le_one.trans large) 3) pos
  have same {a b y} (i : uIcc a b ⊆ I) (hy : CTraj v y (uIcc a b)) (hx : ‖y a‖ ≤ W) :
      max 1 ‖y b‖ = max 1 ‖y a‖ :=
    (g.confine hy (fun t h w =>
        (g.cheap (g.priced ht hl) (tiny t (i h) _ w) (.inl rfl) le_rfl).1) pos'
      ((mul_le_of_le_one_right pos' (short _ (i left_mem_uIcc)
        _ (i right_mem_uIcc))).trans_lt gap) hx).2
  refine Room.of_bound g.workspace (sq_nonneg _)
    (RegOn.toNIDiff reg isOpen_univ)
    (RegOn.toNIDiff (g.regular_prog.mono (subset_univ _)) isOpen_univ) @same ?_
  intro a b y i hy hx K d ke hd
  refine g.path ht hl pos gap
    (short a (i left_mem_uIcc) b (i right_mem_uIcc)) hy ke hd ?_
  intro t h
  have sub := uIcc_subset_uIcc_left h
  have hw : ‖y t‖ ≤ W :=
    shell_le (same (sub.trans i) (hy.mono sub) hx) g.workspace hx
  exact ⟨hw, tiny _ (i h) _ hw⟩

/-- Reprice tangents on the unit ball only. If inner width is better
than outer, this can give a much sharper bound. -/
theorem inside
    (coarse : Room v P.prog I W 1 M)
    (short : ∀ a ∈ I, ∀ b ∈ I, ‖b - a‖ ≤ 1)
    (pos : 0 ≤ δ) (gap : L⁻¹ ^ 3 * δ < 1)
    (tiny : ∀ t ∈ I, ∀ x, ‖x‖ ≤ 1 → P.Tiny v t x δ) :
    Room v P.prog I 1 1 (L⁻¹ ^ 2) := by
  replace coarse := coarse.shrink g.workspace
  apply Room.improve coarse le_rfl (sq_nonneg _)
  intro a b y i hy hx K d ke hd
  apply g.bound ((one_le_inv₀ g.space_pos).mpr g.space_le) pos gap
    (short a (i left_mem_uIcc) b (i right_mem_uIcc)) hy ke hd
  intro t ht
  have sub := uIcc_subset_uIcc_left ht
  have h := coarse.stays le_rfl (sub.trans i) (hy.mono sub) hx
  exact ⟨h.trans g.workspace, tiny t (i ht) _ h, g.inside_price h le_rfl⟩

/-- Reprice on the shell, allowing a different argument inside.
For example, during a long excursion, ambient stability inside can
depend exponentially on the depth without costly repetitions of a
potentially huge outer distortion bound. -/
theorem shell
    (coarse : Room v P.prog I W 1 M)
    (short : ∀ a ∈ I, ∀ b ∈ I, ‖b - a‖ ≤ 1)
    (pos : 0 ≤ δ) (gap : T⁻¹ ^ 3 * δ < 1)
    (tiny : ∀ t ∈ I, ∀ x, 1 < ‖x‖ → ‖x‖ ≤ W → P.Tiny v t x δ)
    (inside : Room v P.prog I 1 1 N) (large : T⁻¹ ^ 2 ≤ N) :
    Room v P.prog I W 1 N := by
  apply Room.improve coarse g.workspace ((sq_nonneg _).trans large)
  intro a b y i hy hx K d ke hd
  rcases le_or_gt ‖y a‖ 1 with lo | hi
  · rcases ke with rfl | rfl
    · exact (inside.stable i hy lo).bound a left_mem_uIcc b right_mem_uIcc d hd
    · exact (inside.program i hy lo).bound a left_mem_uIcc b right_mem_uIcc d hd
  · refine (g.bound ((one_le_inv₀ g.time_pos).mpr g.time_le) pos gap
      (short a (i left_mem_uIcc) b (i right_mem_uIcc)) hy ke hd ?_).trans
        (mul_le_mul_of_nonneg_right large (norm_nonneg _))
    intro t ht
    have sub := uIcc_subset_uIcc_left ht
    have hw := coarse.stays g.workspace (sub.trans i) (hy.mono sub) hx
    have h := coarse.norm (sub.trans i) (hy.mono sub) hx
    have ho := hi.trans_eq (shell_outer h hi).symm
    exact ⟨hw, tiny _ (i ht) _ ho hw, g.outside_price ho le_rfl⟩

omit g [HarmCol] in
private theorem jac_lip (g : P.Good W ε T 1 univ) {z} (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖jacobianWithin univ (P.f t) z - jacobianWithin univ (P.f t) x‖ ≤ ‖z - x‖ := by
  have h : Regular (P.f t) := g.regular_f.after ((RegularOn.const t).prod .id)
  have r := h.jacobianWithin_univ isOpen_univ
  refine (r.mono (subset_univ _)).lip_on_unit_ball ?_ hx hz
  intro x hx
  rw [um_box_eq]
  simpa only [inv_one, uncurry] using! g.control_f.inner_jac t hx (C := 1) (by simp)

omit g in
/-- Compare a transported tangent across a full inner-width leg. -/
theorem inner (g : P.Good W ε T 1 univ)
    (short : ‖b - a‖ ≤ 1)
    (start : P.f a = id)
    (hy : CTraj v y (uIcc a b)) (stays : ∀ t ∈ uIcc a b, ‖y t‖ ≤ 1)
    (pos : 0 ≤ δ) (gap : δ < 1) (tiny : ∀ t ∈ uIcc a b, P.Tiny v t (y t) δ)
    (hd : CTraj (clin v y) d (uIcc a b)) :
    ‖d b - jacobianWithin univ (P.f b) (y a) *ᵥ d a‖ ≤ δ * ‖d a‖ := by
  have hw t ht := (stays t ht).trans g.workspace
  have hm (t) (ht : t ∈ uIcc a b) : (t, y t) ∈ univ ×ˢ closedBall 0 W :=
    ⟨trivial, mem_closedBall_zero_iff.mpr (hw t ht)⟩
  have prices t ht : PullBound (P.f t) (P.b t (y t)) 1 (1 ^ 3) :=
    g.inside_price (stays t ht) (by simp)
  have sb : P.b a = id := by
    have h := (g.atAll a).left
    rw [start] at h
    exact funext h
  have cost : δ * ‖b - a‖ ≤ δ := mul_le_of_le_one_right pos short
  have easy t ht := g.cheap (prices t ht) (tiny t ht) (.inl rfl) (show 1 ^ 3 * δ ≤ δ by simp)
  have hit : ‖P.b b (y b) - y a‖ ≤ δ := by
    have dy := Lyap.drift g.gauge hy hm (fun t ht => (easy t ht).1)
    rw [sb] at dy
    exact dy.trans cost
  have dz := (Lyap.variation g.gauge hy hm hd (fun t ht => (easy t ht).2)
    pos (cost.trans_lt gap)).2
  unfold Lyap.z at dz
  rw [sb, jacobianWithin_id, Matrix.one_mulVec] at dz
  let z := P.b b (y b)
  have hz : ‖z‖ ≤ 1 := g.control_b.norm_le b (stays b right_mem_uIcc) le_rfl
  refine um_trans (y := jacobianWithin univ (P.f b) z *ᵥ d a) ?_ ?_
  · have h := norm_mulVec_le (jacobianWithin univ (P.f b) z)
      (jacobianWithin univ (P.b b) (y b) *ᵥ d b - d a)
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, g.jac_one, Matrix.one_mulVec] at h
    exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) (prices b right_mem_uIcc).jac).trans
      (dz.trans (mul_le_mul_of_nonneg_right cost (norm_nonneg _))))
  · rw [← Matrix.sub_mulVec]
    exact (norm_mulVec_le ..).trans (mul_le_mul_of_nonneg_right
      ((g.jac_lip (stays a left_mem_uIcc) hz).trans hit) (norm_nonneg _))

end Wind.Play.Good
end VorticityPreparation.Asymptotic

end

end OAI.MathematicalPhysics.NavierStokes
