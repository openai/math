module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelProfile
import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelSlow

noncomputable section

open Set Filter
open scoped Topology Real ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed

set_option maxSynthPendingDepth 3

/-! ## Charts at stages of normalization -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

open Symp

open Asymptotics

variable {α E : Type} {l : Filter α}

theorem pow_drop {f : α → ℝ} (ht : Tendsto f l (𝓝 0)) {m n : ℕ} (h : m ≤ n) :
    (fun x => f x ^ n) =O[l] fun x => f x ^ m := by
  rcases h.eq_or_lt with rfl | h
  · exact isBigO_refl ..
  exact ((isLittleO_pow_pow h).comp_tendsto ht).isBigO

private theorem cancel_smul [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → E} {g c : α → ℝ} (hc : ∀ᶠ x in l, c x ≠ 0)
    (h : (fun x => c x • f x) =O[l] fun x => c x * g x) :
    f =O[l] g := by
  obtain ⟨K,hK⟩ := isBigO_iff.mp h
  refine isBigO_iff.mpr ⟨K, ?_⟩
  filter_upwards [hK,hc] with x hx hn
  change ‖c x • f x‖ ≤ K * ‖c x * g x‖ at hx
  rw [norm_smul,norm_mul,mul_left_comm K] at hx
  exact le_of_mul_le_mul_left hx (norm_pos_iff.mpr hn)

theorem equivalent_bounds {f g : α → ℝ} (h : f ~[l] g) :
    ∀ᶠ x in l, (0 < f x ↔ 0 < g x) ∧
      (0 < g x → f x ≤ 2 * g x ∧ g x ≤ 2 * f x) := by
  filter_upwards [h.bound one_half_pos] with x hx
  change |f x - g x| ≤ 1/2 * |g x| at hx
  rcases le_or_gt (g x) 0 with hn|hp
  · rw [abs_of_nonpos hn] at hx
    have hf : f x ≤ 0 := by linarith only [(abs_le.mp hx).2, hn]
    exact ⟨iff_of_false hf.not_gt hn.not_gt, fun hg => (hn.not_gt hg).elim⟩
  rw [abs_of_pos hp] at hx
  rcases abs_le.mp hx with ⟨hl,hu⟩
  refine ⟨iff_of_true (by linarith only [hp,hl]) hp, fun _ => ⟨?_,?_⟩⟩ <;>
    linarith only [hp,hl,hu]

theorem sqrt_margin {f g : α → ℝ} (ht : Tendsto g l (𝓝 0))
    (hp : ∀ᶠ x in l, 0 < g x) (hb : f =O[l] fun x => g x ^ 2) :
    ∀ᶠ x in l, |f x| ≤ √(g x) ^ 3 := by
  have hs : Tendsto (fun x => √(g x)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero] using ht.sqrt
  have hb' : f =O[l] fun x => √(g x) ^ 4 := hb.congr' .rfl
    (hp.mono fun x hx => by dsimp only; rw [pow_mul _ 2 2,Real.sq_sqrt hx.le])
  have ho : f =o[l] fun x => √(g x) ^ 3 :=
    hb'.trans_isLittleO ((isLittleO_pow_pow (by decide : 3 < 4)).comp_tendsto hs)
  filter_upwards [ho.bound zero_lt_one] with x hx
  change |f x| ≤ 1 * |√(g x) ^ 3| at hx
  rwa [one_mul,abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)] at hx

variable {M Z : Type}
variable [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P : Problem M Z} {T : Tube P}

namespace Problem

private def collapse (x : Point M Z) : Point M Z := (x.1, ((0,x.L),x.z),0,x.h)

omit [NormedSpace ℝ M] [NormedSpace ℝ Z] in
private theorem collapse_le (x y : Point M Z) :
    ‖collapse x - collapse y‖ ≤ ‖x - y‖ :=
  max_le_max le_rfl (max_le_max (max_le_max (max_le_max (by
    change ‖(0 : ℝ) - 0‖ ≤ ‖x.θ - y.θ‖
    rw [sub_self,norm_zero]; exact norm_nonneg _) le_rfl) le_rfl)
      (max_le_max (by
        change ‖(0 : ℝ) - 0‖ ≤ ‖x.t - y.t‖
        rw [sub_self,norm_zero]; exact norm_nonneg _) le_rfl))

private def center (P : Problem M Z) : Point M Z :=
  ((P.m₀,0),((0,P.L₀),0),0,P.h₀)

private theorem center_nice (P : Problem M Z) : P.Nice P.center :=
  mem_of_mem_nhds (P.nhds_le_near P.center rfl rfl rfl rfl rfl P.eventually_nice)

variable {a b : α → Point M Z}

private theorem collapse_limit (ha : Tendsto a l P.near) :
    Tendsto (collapse ∘ a) l (𝓝 P.center) :=
  ((P.tendsto_m.prodMk_nhds P.tendsto_p).prodMk_nhds
    (((tendsto_const_nhds.prodMk_nhds P.tendsto_L).prodMk_nhds P.tendsto_z).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds P.tendsto_h))).comp ha

theorem D_sub (ha : Tendsto a l P.near) (hb : Tendsto b l P.near) :
    (fun x => P.D (a x) - P.D (b x)) =O[l] fun x => a x - b x :=
  (((P.center_nice.cd_D (n := ∞)).hasStrictFDerivAt (by decide)).isBigO_sub.comp_tendsto
    ((collapse_limit ha).prodMk_nhds (collapse_limit hb))).trans
      (isBigO_of_le _ (fun _ => collapse_le ..))

private def cross (P : Problem M Z) (z : Point M Z × Point M Z) :=
  P.D z.2 ^ 4 • P.D z.1 ^ 4 • (P.S z.1 - z.1)

private theorem collapse_spin (P : Problem M Z) (x : Point M Z) :
    P.S (collapse x) - collapse x = P.S x - x := by
  rw [S_sub,S_sub]
  rfl

private theorem cross_id (P : Problem M Z) (x y : Point M Z) :
    P.cross (collapse x,collapse y) - P.cross (collapse y,collapse x) =
      (P.D x ^ 4 * P.D y ^ 4) • ((P.S x-x) - (P.S y-y)) := by
  change P.D y ^ 4 • P.D x ^ 4 • (P.S (collapse x) - _) -
    P.D x ^ 4 • P.D y ^ 4 • (P.S (collapse y) - _) = _
  rw [collapse_spin,collapse_spin,smul_comm (P.D y ^ 4) (P.D x ^ 4),
    smul_sub (_ * _),mul_smul,mul_smul]

private theorem cross_sub (ha : Tendsto a l P.near) (hb : Tendsto b l P.near) :
    (fun x => (P.D (a x)^4 * P.D (b x)^4) •
      ((P.S (a x)-a x) - (P.S (b x)-b x))) =O[l] fun x => a x - b x := by
  have hc : ContDiffAt ℝ 1 P.cross (P.center,P.center) :=
    (((P.center_nice.cd_D).comp (f := Prod.snd) (P.center,P.center) contDiffAt_snd).pow 4).smul
      (without_expected_type (P.center_nice.cd_spin_weight 1).comp (f := Prod.fst)
        (P.center,P.center) contDiffAt_fst)
  have ta := collapse_limit ha
  have tb := collapse_limit hb
  have hh := (hc.hasStrictFDerivAt one_ne_zero).isBigO_sub.comp_tendsto
    ((ta.prodMk_nhds tb).prodMk_nhds (tb.prodMk_nhds ta))
  refine (hh.trans (isBigO_of_le _ (g := fun x => a x - b x) ?_)).congr_left
    (fun _ => P.cross_id ..)
  exact fun x => max_le (collapse_le ..)
    ((collapse_le ..).trans_eq (norm_sub_rev (b x) (a x)))

theorem S_sub_estimate (ha : Tendsto a l P.good) (hb : Tendsto b l P.good)
    {d : α → ℝ} (h₁ : d =O[l] (P.D ∘ a)) (h₂ : d =O[l] (P.D ∘ b))
    (he : ∀ n : ℕ, (fun x => a x - b x) =O[l] fun x => d x ^ n) (n : ℕ) :
    (fun x => P.S (a x) - P.S (b x)) =O[l] fun x => d x ^ n := by
  let c (x) := P.D (a x)^4 * P.D (b x)^4
  have hn : ∀ᶠ x in l, c x ≠ 0 := by
    filter_upwards [ha.eventually P.good_mem,hb.eventually P.good_mem] with x hx hy
    exact mul_ne_zero (pow_ne_zero _ hx.2.ne') (pow_ne_zero _ hy.2.ne')
  have hc : (fun x => d x ^ (8+n)) =O[l] fun x => c x * d x ^ n :=
    (((h₁.pow 4).mul (h₂.pow 4)).mul (isBigO_refl ..)).congr_left fun x => by
      rw [pow_add,pow_add (d x) 4 4]
  have hs := cancel_smul hn
    ((cross_sub (ha.mono_right P.good_le_near) (hb.mono_right P.good_le_near)).trans
      ((he (8+n)).trans hc))
  refine (hs.add (he n)).congr_left fun x => ?_
  rw [sub_sub_sub_comm, sub_add_cancel]

end Problem

/-! ### Canonical germs -/

theorem Inverse.comp {a b c d : α → α}
    (hb : Inverse l b d) (ha : Inverse l a c) (ht : Tendsto a l l) :
    Inverse l (b ∘ a) (c ∘ d) where
  tendsto := ha.tendsto.comp hb.tendsto
  left := ((ht.eventually hb.left).and ha.left).mono fun _ h =>
    (congrArg c h.1).trans h.2
  right := ((hb.tendsto.eventually ha.right).and hb.right).mono fun _ h =>
    (congrArg b h.1).trans h.2

variable {a b : Point M Z → Point M Z}

namespace Canonical

theorem comp {l} (hb : Canonical P l b) (ha : Canonical P l a) :
    Canonical P l (b ∘ a) where
  tendsto := hb.tendsto.comp ha.tendsto
  params x := (hb.params _).trans (ha.params x)
  energy := (ha.energy.and (ha.tendsto.eventually hb.energy)).mono fun _ h => h.2.trans h.1
  smooth := (ha.smooth.and (ha.tendsto.eventually hb.smooth)).mono
    fun _ h => h.2.comp _ h.1
  preserves := by
    filter_upwards [ha.smooth,ha.preserves,ha.tendsto.eventually hb.smooth,
      ha.tendsto.eventually hb.preserves] with x hf hs hg ht u v
    have e := fiberD_comp (high_diff hf) ha.params (high_diff hg)
    change P.Ω (fiberD (b ∘ a) x u) (fiberD (b ∘ a) x v) = _
    rw [e,e]
    exact (ht ..).trans (hs ..)
  periodic := (ha.periodic.and (ha.tendsto.eventually hb.periodic)).mono fun _ h n s =>
    (congrArg b (h.1 n s)).trans (h.2 ..)
  sym := (ha.sym.and (ha.tendsto.eventually hb.sym)).mono fun _ h g hg =>
    (congrArg b (h.1 g hg)).trans (h.2 g hg)
  conserved := (ha.conserved.and (ha.tendsto.eventually hb.conserved)).mono
    fun _ h J hj => (h.2 J hj).trans (h.1 J hj)

private theorem test (ha : Canonical P P.near a) (he : (P.D ∘ a) ~[P.near] P.D) :
    ∀ᶠ x in P.near, (0 ≤ (a x).p ∧ 0 < P.D (a x)) ↔ 0 ≤ x.p ∧ 0 < P.D x :=
  (equivalent_bounds he).mono fun x h =>
    and_congr (by rw [show (a x).p = x.p from congrArg Prod.snd (ha.params x)]) h.1

theorem good (ha : Canonical P P.near a) (he : (P.D ∘ a) ~[P.near] P.D) :
    Canonical P P.good a where
  tendsto := P.tendsto_good (ha.tendsto.mono_left P.good_le_near)
    ((P.good_mem.and (P.good_le_near (ha.test he))).mono fun _ h => h.2.mpr h.1)
  params := ha.params
  energy := P.good_le_near ha.energy
  smooth := P.good_le_near ha.smooth
  preserves := P.good_le_near ha.preserves
  periodic := P.good_le_near ha.periodic
  sym := P.good_le_near ha.sym
  conserved := P.good_le_near ha.conserved

theorem inverse_good (ha : Canonical P P.near a) (he : (P.D ∘ a) ~[P.near] P.D)
    (hb : Inverse P.near a b) : Inverse P.good a b where
  left := P.good_le_near hb.left
  right := P.good_le_near hb.right
  tendsto := by
    refine P.tendsto_good (hb.tendsto.mono_left P.good_le_near) ?_
    filter_upwards [P.good_le_near (hb.tendsto.eventually (ha.test he)),
      P.good_le_near hb.right, P.good_mem] with x h hr hx
    exact h.mp (hr.symm ▸ hx)

end Canonical

/-- Agreement of parameters and actions. -/
structure Aligned (x y : Point M Z) : Prop where
  m : x.m = y.m
  p : x.p = y.p
  L : x.L = y.L
  h : x.h = y.h

namespace Aligned

variable {x y : Point M Z}

theorem D (e : Aligned x y) : P.D x = P.D y := by
  simp only [Pole.D, Pole.gap, e.m,e.p,e.L,e.h]

theorem τ (e : Aligned x y) : P.τ x = P.τ y := by
  simp only [Problem.τ,e.m,e.p,e.D]

theorem φ (e : Aligned x y) : P.φ x = P.φ y := by
  simp only [Problem.φ,e.m,e.L,e.τ]

omit [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem atP (e : Aligned x y) (s : ℝ) : Aligned (x.atP s) (y.atP s) :=
  ⟨e.m,rfl,e.L,e.h⟩

end Aligned

theorem Relabeling.aligned (ha : Relabeling P a) :
    ∀ᶠ x in P.near, Aligned (a x) x :=
  (ha.action.and ha.energy).mono fun x h =>
    ⟨congrArg Prod.fst (ha.params x),congrArg Prod.snd (ha.params x),h.1,h.2⟩

theorem Relabeling.equiv (ha : Relabeling P a) : (P.D ∘ a) ~[P.near] P.D :=
  EventuallyEq.isEquivalent (ha.aligned.mono fun _ h => h.D)

/-! ### Charts -/

/-- Staged version of the two-sided chart. -/
structure Dress (P : Problem M Z) (m : ℕ) (R : Point M Z → ℝ)
    (C T U : Point M Z → Point M Z) : Prop where
  pos : 0 < m
  canonical : Canonical P P.good C
  inverse : ∃ f, Inverse P.good C f
  solves : ∀ᶠ x in P.good, Dx x pDir C (P.susp (P.full R) (C x))
  turn : ∀ᶠ x in P.good, x.p = 0 → C (P.rev (P.shear x)) = P.rev (C x)
  label : Relabeling P T
  back : Relabeling P U
  label_inv : Inverse P.near T U
  error : (fun x => C x - P.S (T x)) =O[P.good] fun x => P.D x ^ (m+1)

variable {m : ℕ} {σ : ℕ∞ω}
variable {R R' G Q : Point M Z → ℝ} {C L U : Point M Z → Point M Z}

private theorem equiv_of_quadratic {f g : α → ℝ} (ht : Tendsto g l (𝓝 0))
    (h : (fun x => f x - g x) =O[l] fun x => g x ^ 2) :
    f ~[l] g :=
  h.trans_isLittleO ((isLittleO_pow_id one_lt_two).comp_tendsto ht)

namespace Dress

theorem good_limit (P : Problem M Z) : Tendsto P.D P.good (𝓝 0) :=
  P.tendsto_D.mono_left P.good_le_near

theorem one (h : Dress P m R C L U) : Dress P 1 R C L U :=
  { h with
    pos := Nat.zero_lt_one
    error := h.error.trans (pow_drop (good_limit P) (Nat.succ_le_succ h.pos)) }

theorem D_error (h : Dress P m R C L U) :
    (fun x => P.D (C x)-P.D x) =O[P.good] fun x => P.D x ^ 2 := by
  have ht := P.canonical_S.tendsto.comp (h.label.toCanonical.good h.label.equiv).tendsto
  have he := Problem.D_sub (h.canonical.tendsto.mono_right P.good_le_near)
    (ht.mono_right P.good_le_near)
  refine (he.trans h.one.error).congr' ?_ .rfl
  exact ((h.label.aligned).filter_mono P.good_le_near).mono fun _ hx =>
    congrArg (_ - ·) hx.D

theorem equiv (h : Dress P m R C L U) : (P.D ∘ C) ~[P.good] P.D :=
  equiv_of_quadratic (good_limit P) h.D_error

theorem comparable (h : Dress P m R C L U) :
    ∀ᶠ x in P.good, P.D (C x) ≤ 2 * P.D x ∧ P.D x ≤ 2 * P.D (C x) :=
  ((equivalent_bounds h.equiv).and P.good_mem).mono fun _ hx => hx.1.2 hx.2.2

theorem D_close (h : Dress P m R C L U) :
    ∀ᶠ x in P.good, |P.D (C x)-P.D x| ≤ √(P.D x)^3 :=
  sqrt_margin (good_limit P) (P.good_mem.mono fun _ hx => hx.2) h.D_error

end Dress

variable [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]

namespace Normalizes

theorem error (h : Normalizes P σ m R R' a) :
    (fun x => a x - x) =O[P.near] fun x => P.D x ^ (m+1) :=
  h.displacement.isBigO
    ⟨h.canonical.smooth.mono (fun _ hx => hx.sub contDiffAt_id),
      Tube.Equivariant.disp (T := P.tube) (a := a) h.canonical.periodic⟩

theorem equiv (h : Normalizes P σ m R R' a) (hm : 0 < m) :
    (P.D ∘ a) ~[P.near] P.D :=
  equiv_of_quadratic P.tendsto_D
    (((Problem.D_sub h.canonical.tendsto tendsto_id).trans h.error).trans
      (pow_drop P.tendsto_D (Nat.succ_le_succ hm)))

theorem dress (h : Normalizes P σ m R R' a) (c : Dress P m R' C L U) :
    Dress P m R (a ∘ C) L U where
  pos := c.pos
  label := c.label
  back := c.back
  label_inv := c.label_inv
  canonical := (h.canonical.good (h.equiv c.pos)).comp c.canonical
  inverse :=
    let ⟨_,hb⟩ := h.inverse
    let ⟨_,hf⟩ := c.inverse
    ⟨_, (h.canonical.inverse_good (h.equiv c.pos) hb).comp hf c.canonical.tendsto⟩
  solves := by
    filter_upwards [c.solves,c.canonical.tendsto.eventually (P.good_le_near h.push),
      c.canonical.tendsto.eventually P.good_mem] with x hx hy hz
    have ha := hy hz.2.ne'
    exact Dx.comp (g := a) ha hx
  turn := by
    filter_upwards [c.turn,c.canonical.tendsto.eventually (P.good_le_near h.rev)]
      with x hx hy hp
    exact (congrArg a (hx hp)).trans hy
  error := by
    have he := h.error.comp_tendsto (c.canonical.tendsto.mono_right P.good_le_near)
    exact ((he.trans (c.equiv.isBigO.pow (m+1))).add c.error).congr_left
      (fun _ => sub_add_sub_cancel ..)

end Normalizes

namespace Peeled

theorem equiv (h : Peeled P R G Q) : (P.D ∘ P.shoot G) ~[P.near] P.D := by
  have he := Problem.D_sub h.invariant.shoot.tendsto h.label.tendsto
  refine equiv_of_quadratic P.tendsto_D ((he.trans (h.error 2)).congr' ?_ .rfl)
  exact h.label.aligned.mono fun _ hx => congrArg (_ - ·) hx.D

theorem good (h : Peeled P R G Q) : Canonical P P.good (P.shoot G) :=
  h.invariant.shoot.good h.equiv

theorem dress (h : Peeled P R G Q) (hm : 0 < m) :
    Dress P m R (P.S ∘ P.shoot G) (P.shoot Q) (P.traceBack Q) where
  pos := hm
  canonical := P.canonical_S.comp h.good
  inverse := ⟨_, P.inverse_S.comp
    (h.invariant.shoot.inverse_good h.equiv h.invariant.shoot_inverse) h.good.tendsto⟩
  label := h.label
  back := h.back
  label_inv := h.slow.shoot_inverse
  solves := by
    filter_upwards [P.good_le_near h.invariant.shoot_dx, h.good.tendsto.eventually h.push]
      with x hx hy using Dx.comp (g := P.S) hy hx
  turn := by
    filter_upwards [P.good_ok] with x hx hp
    have hr : (P.rev (P.shear x)).p = 0 := neg_eq_zero.mpr hp
    rw [Function.comp_apply, Function.comp_apply,
      Problem.shoot_zero hp, Problem.shoot_zero hr]
    exact Problem.turn_S hx hp
  error := Problem.S_sub_estimate h.good.tendsto
    (h.label.toCanonical.good h.label.equiv).tendsto
    (h.equiv.symm.isBigO.mono P.good_le_near)
    (h.label.equiv.symm.isBigO.mono P.good_le_near)
    (fun n => (h.error n).mono P.good_le_near) (m+1)

end Peeled

/-- After smooth averaging. -/
theorem Tube.Split.dress (h : T.Split ∞ m R Q) (hp : 0 < T.r) (hm : 0 < m) :
    ∃ C L U, Dress P m R C L U := by
  obtain ⟨_,_,_,_,hp,hs,ha⟩ := h.normalize_smooth hm hp
  obtain ⟨_,hg⟩ := Tube.peel hp hs
  exact ⟨_,_,_, ha.dress (hg.dress hm)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

/-! ## Escape and quasianalyticity -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

open Symp

open Asymptotics

variable {M Z : Type}
variable [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P : Problem M Z}

variable {m : ℕ} {R : Point M Z → ℝ} {C T U : Point M Z → Point M Z}

namespace Problem

def shifted (P : Problem M Z) (C : Point M Z → Point M Z) (x : Point M Z) :=
  (C x).add (-P.φ x) (-P.τ x)

def Seam (P : Problem M Z) (x : Point M Z) : Prop := 0 ≤ x.p ∧ P.D x = 0

theorem Seam.aligned {x y : Point M Z} (h : P.Seam x) (e : Aligned y x) :
    P.Seam y := ⟨e.p.symm ▸ h.1,e.D.trans h.2⟩

end Problem

namespace Dress

theorem deriv (h : Dress P m R C T U) :
    ∀ᶠ x in P.good,
      HasDerivAt (fun s => (C (x.atP s)).2) (P.field (P.full R) (C x)) x.p :=
  h.solves.mono fun x hx => (hx.comp (f := x.atP) (x.dx_atP _)).snd.hasDerivAt

private theorem shift_bound (h : Dress P m R C T U) :
    (fun x => P.shifted C x - T x) =O[P.good] fun x => P.D x ^ (m+1) := by
  refine h.error.congr' ?_ .rfl
  filter_upwards [P.good_le_near h.label.aligned] with x e
  rw [Problem.S,e.φ,e.τ]
  have he : C x = (P.shifted C x).add (P.φ x) (P.τ x) := by
    rw [Problem.shifted,Point.add_add,neg_add_cancel,neg_add_cancel,Point.add_zero]
  rw [he,Point.add_eq,Point.add_eq (T x),add_sub_add_right_eq_sub]

theorem shift_limit (h : Dress P m R C T U) {n : ℕ} (hn : n ≤ m) :
    ∀ᶠ x in P.near, P.Seam x →
      Tendsto (fun s => P.shifted C (x.atP s)) (𝓝[>] x.p) (𝓝 (T x)) ∧
      Tendsto (fun s => ((C (x.atP s)).L - x.L)/P.D (x.atP s)^n) (𝓝[>] x.p) (𝓝 0) := by
  obtain ⟨K,hK⟩ := isBigO_iff.mp h.shift_bound
  filter_upwards [P.atP_escape hK,P.eventually_nice,h.label.smooth,
    P.locally_near h.label.action] with x hb hx hs ha hd
  have ht := x.tendsto_atP.mono_left (nhdsWithin_le_nhds (s := Ioi x.p))
  have hg : Tendsto (fun s => P.D (x.atP s)) (𝓝[>] x.p) (𝓝 0) :=
    hd.2 ▸ hx.continuous_D.tendsto.comp ht
  have hh : (fun s => P.shifted C (x.atP s) - T (x.atP s)) =O[𝓝[>] x.p]
      fun s => P.D (x.atP s) ^ (m+1) :=
    isBigO_iff.mpr ⟨K,hb hd.1 hd.2⟩
  have hv := hh.trans_tendsto (by simpa only [zero_pow (Nat.succ_ne_zero m)] using hg.pow (m+1))
  constructor
  · simpa only [Function.comp_apply,sub_add_cancel,zero_add] using
      hv.add (hs.continuousAt.tendsto.comp ht)
  have hu : (fun s => (C (x.atP s)).L - x.L) =O[𝓝[>] x.p] fun s => P.D (x.atP s) ^ (m+1) := by
    refine IsBigO.trans (isBigO_iff.mpr ⟨1,?_⟩) hh
    filter_upwards [ht.eventually ha] with s he
    change ‖(C _).L - (x.atP s).L‖ ≤ _
    rw [← he, one_mul]
    exact (le_max_right ..).trans ((le_max_left ..).trans
      ((le_max_left ..).trans (le_max_right ..)))
  exact (hu.trans_isLittleO
    ((isLittleO_pow_pow (Nat.lt_succ_of_le hn)).comp_tendsto hg)).tendsto_div_nhds_zero

def profile (h : Dress P m R C T U) : Profile P R where
  C := C
  invC := Classical.choose h.inverse
  canonical := h.canonical
  inverse := Classical.choose_spec h.inverse
  comparable := h.comparable
  D_close := h.D_close
  solves := h.deriv
  turn := h.turn
  toEnd := T
  fromEnd := U
  toEnd_spec := h.label
  fromEnd_spec := h.back
  end_inverse := h.label_inv
  escape := by
    filter_upwards [h.shift_limit le_rfl,h.label.action,P.escape_τ,P.eventually_nice]
      with x he ha ht hx hp hd
    have hs := (he ⟨hp,hd⟩).1.snd_nhds
    have hi := hs.fst_nhds
    have hv := ht hp hd
    have hw : Tendsto (fun s => P.φ (x.atP s)) (𝓝[>] x.p) atTop :=
      without_expected_type hv.const_mul_atTop hx.freq_pos
    exact ⟨hi.snd_nhds, ha ▸ hi.fst_nhds.snd_nhds,
      (hi.fst_nhds.fst_nhds.add_atTop hw).congr (fun _ => neg_add_cancel_right ..),
      (hs.snd_nhds.fst_nhds.add_atTop hv).congr (fun _ => neg_add_cancel_right ..)⟩

end Dress

/-! ### Escape labels and small cuts -/

namespace Problem

def entry (P : Problem M Z) (t : ℝ × EndAux M Z) := P.endPoint t.1 t.1 t.2

theorem entry_limit (P : Problem M Z) (α) :
    Tendsto P.entry (qaNhds (P.endBase α)) P.near :=
  (P.tendsto_endPoint α).mono_left nhdsWithin_le_nhds

theorem entry_seam (P : Problem M Z) (α) :
    ∀ᶠ t in qaNhds (P.endBase α), P.Seam (P.entry t) := by
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (P.eventually_D_endPoint α)]
    with t hp hd using ⟨hp,hd⟩

theorem below_cut (P : Problem M Z) (α) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t in qaNhds (P.endBase α), t.1 < c :=
  nhdsWithin_le_nhds (continuousAt_fst.eventually (gt_mem_nhds hc))

variable {B : Point M Z → Prop}

private theorem outgoing (hb : ∀ᶠ x in P.good, B x) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ᶠ x in P.near,
      P.Seam x → ∀ p ∈ Ioc x.p c, B (x.atP p) := by
  obtain ⟨r,hr,h⟩ := P.atP_near (P.eventually_good.mp hb)
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hr)] with c hc
  filter_upwards [h] with x hx hs p hp
  have ha := hs.1.trans hp.1.le
  exact hx p ((abs_of_nonneg ha).trans_lt (hp.2.trans_lt hc))
    ⟨ha, hs.2 ▸ P.D_atP_lt x hs.1 hp.1⟩

theorem straight (hb : ∀ᶠ x in P.good, B x) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ α, ∀ᶠ t in qaNhds (P.endBase α),
      ∀ p ∈ Ioc t.1 c, B ((P.entry t).atP p) := by
  filter_upwards [outgoing hb] with c hc α
  filter_upwards [(P.entry_limit α).eventually hc,P.entry_seam α] with t ht hs using ht hs

theorem route (hu : Relabeling P U) (hb : ∀ᶠ x in P.good, B x) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ α, ∀ᶠ t in qaNhds (P.endBase α),
      ∀ p ∈ Ioc t.1 c, B ((U (P.entry t)).atP p) := by
  filter_upwards [outgoing hb] with c hc α
  have ht := P.entry_limit α
  filter_upwards [ht.eventually (hu.tendsto.eventually hc),
    P.entry_seam α, ht.eventually hu.aligned] with t hh hs e p hp
  exact hh (hs.aligned e) p ⟨e.p.trans_lt hp.1,hp.2⟩

private theorem at_base {α} {F : ℝ × EndAux M Z → Prop}
    (h : ∀ᶠ t in qaNhds (P.endBase α), F t) :
    F (0,P.endBase α) :=
  mem_of_mem_nhdsWithin (show (0 : ℝ) ≤ 0 from le_rfl) h

theorem analytic_reference [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]
    (P : Problem M Z) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ α,
      AnalyticAt ℝ (fun t => P.φ ((P.entry t).atP c)) (0,P.endBase α) := by
  filter_upwards [straight (P.good_ok.and (P.good_le_near P.eventually_nice)),
    self_mem_nhdsWithin] with c h hc α
  obtain ⟨ho,hx⟩ := at_base (h α) c ⟨hc,le_rfl⟩
  have he : ContDiffAt ℝ ω P.entry (0,P.endBase α) :=
    (P.analyticAt_endPoint α).contDiffAt
  exact ((hx.cd_freq.mul (hx.analytic_τ ho)).comp (f := fun t => (P.entry t).atP c)
    _ (Point.contDiffAt_atP he contDiffAt_const)).analyticAt

end Problem

namespace Dress

theorem escaping (h : Dress P m R C T U) (hm : 4 ≤ m) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ α, ∀ᶠ t in qaNhds (P.endBase α),
      Escaping P R c t.1 t.2
        (fun p => C ((U (P.entry t)).atP p))
        (fun p => P.φ ((P.entry t).atP p)) := by
  filter_upwards [Problem.route h.back (h.canonical.energy.and h.deriv),
    Problem.straight P.good_ok] with c h₁ h₂ α
  have ht := P.entry_limit α
  filter_upwards [h₁ α,h₂ α,P.entry_seam α,ht.eventually h.back.aligned,
    ht.eventually h.label_inv.right,
    ht.eventually (h.back.tendsto.eventually (h.shift_limit hm))]
    with t h₁ h₂ hd e hr hv
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨hh,hp'⟩ := h₁ p hp
    exact ⟨(h.canonical.params _).trans (Prod.ext e.m rfl), hh.trans e.h, hp',
      (Problem.rate_φ (h₂ p hp)).hasDerivAt⟩
  rw [hr,e.p,e.L] at hv
  obtain ⟨hs,hl⟩ := hv (hd.aligned e)
  have hi := hs.snd_nhds.fst_nhds
  refine ⟨hi.snd_nhds, hi.fst_nhds.fst_nhds.congr (fun p => ?_), hl.congr (fun p => ?_)⟩
  · exact congrArg (_ - ·) (e.atP p).φ
  · exact congrArg (fun d => _ / d^4) (e.atP p).D

variable [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]

theorem quasi (h : Dress P m R C T U) (hm : 4 ≤ m) (ha : Averaged P 10 R)
    (qa : QAEndSpec) : h.profile.Quasi := by
  filter_upwards [qa P R ha,P.analytic_reference,h.escaping hm] with c hc he hs α
  exact hc α (fun t p => C ((U (P.entry t)).atP p))
    (fun t p => P.φ ((P.entry t).atP p)) (he α) (hs α)

end Dress

/-! ### Undoing the preliminary analytic transformations -/

namespace Normalizes

private def reset (x : Point M Z) (s : ℝ) : Point M Z := (x.1,x.2.1,s,x.h)

omit [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
private theorem reset_state {a : Point M Z → Point M Z} {x : Point M Z}
    (h : ∀ (n : ℤ) b, a (x.add (2*π*n) b) = (a x).add (2*π*n) b) (s : ℝ) :
    (a (reset x s)).2.1 = (a x).2.1 := by
  have he := h 0 (s-x.t)
  simp only [Int.cast_zero,mul_zero,Point.add,add_zero,add_sub_cancel] at he
  exact without_expected_type congrArg (fun y => y.2.1) he

variable [QALaws] {a : Point M Z → Point M Z}

private theorem state_comp {α} {y : ℝ × EndAux M Z → Point M Z} (c : ℝ)
    (hq : QA 3 (fun t => (y t).2.1) (P.endBase α))
    (hy : ∀ᶠ t in qaNhds (P.endBase α),
      (y t).1 = (t.2.1.1,c) ∧ (y t).h = t.2.1.2 ∧
      ContDiffAt ℝ ω a (y t) ∧
      ∀ (n : ℤ) b, a ((y t).add (2*π*n) b) = (a (y t)).add (2*π*n) b) :
    QA 3 (fun t => (a (y t)).2.1) (P.endBase α) := by
  let s := (y (0,P.endBase α)).t
  have hf : QA 3 (fun t => reset (y t) s) (P.endBase α) := by
    have hz : QA 3 (fun t : ℝ × EndAux M Z =>
        ((t.2.1.1,c),(y t).2.1,s,t.2.1.2)) (P.endBase α) :=
      (QA.of_analyticAt (by decide)
        (contDiffAt_snd.fst.fst.prodMk contDiffAt_const).analyticAt).prodMk
        (hq.prodMk (QA.of_analyticAt (by decide)
          (contDiffAt_const.prodMk contDiffAt_snd.fst.snd).analyticAt))
    exact hz.congr (hy.mono fun _ ht =>
      Prod.ext ht.1.symm (Prod.ext rfl (Prod.ext rfl ht.2.1.symm)))
  have hg : AnalyticAt ℝ (fun x => (a x).2.1) (reset (y (0,P.endBase α)) s) :=
    (Problem.at_base hy).2.2.1.snd.fst.analyticAt
  exact (hf.analytic_comp hg).congr (hy.mono fun _ ht => reset_state ht.2.2.2 s)

variable [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]
variable {R' : Point M Z → ℝ}

theorem quasi (h : Normalizes P ω m R R' a) (d : Dress P m R' C T U)
    (hq : d.profile.Quasi) : (h.dress d).profile.Quasi := by
  have he := Problem.route d.back (d.canonical.energy.and
    (d.canonical.tendsto.eventually (P.good_le_near (h.cd.and h.canonical.periodic))))
  filter_upwards [hq,he,self_mem_nhdsWithin] with c hq he hc α
  refine state_comp (a := a) (y := fun t => C ((U (P.entry t)).atP c)) c (hq α) ?_
  filter_upwards [he α,P.below_cut α hc,(P.entry_limit α).eventually d.back.aligned]
    with t he ht ha
  obtain ⟨hh,hs⟩ := he c ⟨ht,le_rfl⟩
  exact ⟨(d.canonical.params _).trans (Prod.ext ha.m rfl), hh.trans ha.h, hs⟩

end Normalizes

/-- Abstract peeling theorem. -/
public theorem peeling [QALaws] (qa : QAEndSpec) : Spec := by
  intro M Z _ _ _ _ _ _ P R h
  obtain ⟨_, hp, hin⟩ := h.split
  -- Preliminary analytic normalization.
  obtain ⟨_,_,_, hs, ha⟩ := hin.normalize (by decide) 10
  -- Further smooth normalization, and construction of the chart.
  obtain ⟨_,_,_, d⟩ := (hs.of_le le_top).dress hp (by decide)
  -- QA in the preliminary coordinates; hence also in the original ones.
  exact ⟨_, ha.quasi d.one (d.quasi (by decide) hs.averaged qa)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel
