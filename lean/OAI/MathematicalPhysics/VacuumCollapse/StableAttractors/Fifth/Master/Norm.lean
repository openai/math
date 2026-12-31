module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Spec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover

/-!
# Weighted profile norms

Pointwise weighted derivative tests for the Xₘ discs. The intersection of
the bounds is exactly Schwartz (`Schwartz.iff`). On Schwartz profiles
agreement up to infinitesimals needs only be tested in values on limited
points: it then holds in all Xₘ norms.

The final section constructs the pilot (fixed to negligible errors),
return slope and Neumann corrector (inverse minus identity). The
latter two have smoothing and purity properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Torus
open scoped Accelerate FastAdditive

variable {G : Gauge} {a b : ℋ ℝ} {m n d : ℕ}
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-! ### Weights

Here we use weights defined for any normed space (needed later).
Compare them with the Japanese bracket used for `Rapid`.
-/

theorem one_le_wgt (n : ℕ) (x : E) : 1 ≤ wgt n x :=
  one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))

theorem wgt_zero (x : E) : wgt 0 x = 1 := pow_zero _

theorem wgt_mono (x : E) (h : n ≤ m) : wgt n x ≤ wgt m x :=
  pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) h

theorem wgt_ne (n : ℕ) (x : E) : wgt n x ≠ 0 := (wgt_pos n x).ne'

theorem wgt_add (n m : ℕ) (x : E) : wgt (n+m) x = wgt n x * wgt m x := pow_add ..

theorem dom_nn (h : Ev (0 ≤ a)) (h' : Ev (a ≤ b)) : G.Dom a b :=
  .of_le ((h.and h').mono fun h =>
    (abs_of_nonneg h.1).le.trans (h.2.trans (le_abs_self _)))

theorem wgti_dom (x : ℋ E) (h : n ≤ m) : G.Dom (wgt m x)⁻¹ (wgt n x)⁻¹ :=
  (dom_nn (Ev.all (wgt_pos ..).le) (Ev.all (wgt_mono _ h))).inv_real (Ev.all (wgt_ne _ _))

theorem wgti_one (n : ℕ) (x : ℋ E) : G.Dom (wgt n x)⁻¹ 1 := by
  simpa only [wgt_zero, inv_one] using (wgti_dom (G := G) x n.zero_le)

theorem wgt_br (x : ℋ (X d)) (n : ℕ) : G.Dom (wgt n x) (br x ^ n) :=
  ((dom_nn (Ev.all zero_le_one) (Ev.all (one_le_br _))).add
    (dom_nn (Ev.all (norm_nonneg _)) (Ev.all (norm_le_br _)))).pow n

theorem br_wgt (x : ℋ (X d)) (n : ℕ) : G.Dom (br x ^ n) (wgt n x) :=
  ((dom_nn (Ev.all (br_pos _).le) (Ev.all (br_le_norm _))).trans
    (Gauge.Dom.refl.const_mul _)).pow n

variable [NormedSpace ℝ F]

theorem rapid_iff {f : ℋ (X d → F)} :
    G.Rapid f a ↔ ∀ x : ℋ (X d), ∀ n, G.Sym ⊤ f x (fun _ => 1) (a * (wgt n x)⁻¹) :=
  ⟨fun h x n => (h x n).mono (((wgt_br x n).inv_real (.all (wgt_ne _ _))).mul_left _),
   fun h x n => (h x n).mono (((br_wgt x n).inv_real (.all (pow_pos (br_pos _) _).ne')).mul_left _)⟩

omit [NormedSpace ℝ F] in
theorem dom_wgti {x : ℋ E} {y : ℋ F} :
    G.Dom y (a * (wgt n x)⁻¹) ↔ G.Dom (wgt n x * ‖y‖) a := by
  constructor
  · intro h
    refine (h.norm.mul_left _).congr_right (Ev.all ?_)
    intro
    rw [mul_left_comm, mul_inv_cancel₀ (wgt_ne _ _), mul_one]
  · intro h
    refine .of_norm ((h.mul_right _).congr (Ev.all ?_))
    intro
    rw [mul_right_comm, mul_inv_cancel₀ (wgt_ne _ _), one_mul]

/-! ### Pointwise tests -/

variable {f g : ℋ Signal} {u v : ℋ Sheet}

private theorem xm_le (hr : Ev (0 ≤ a))
    (hc : ∀ y : ℋ (X 3), Ev (CAt m f y))
    (h : ∀ y : ℋ (X 3), ∀ w : List (Fin 3), w.length ≤ m →
      Ev (wgt (4+m) y * ‖pds w f y‖ ≤ a)) : Ev ((Xm m).le f a) :=
  hr.and ((Ev.forall_iff.mpr hc).and (Ev.forall_iff.mpr fun y => Ev.forall_words (h y)))

namespace Disc.O

theorem xm_c (hf : (Xm m).O f a) (y : ℋ (X 3)) : Ev (CAt m f y) :=
  let ⟨_, _, h⟩ := hf
  h.mono fun h => h.2.1 _

theorem xm_dom (hf : (Xm m).O f a) (y : ℋ (X 3)) (w : List (Fin 3))
    (hw : w.length ≤ m) : ordinary.Dom (wgt (4+m) y * ‖pds w f y‖) a := by
  obtain ⟨_, hr, h⟩ := hf
  exact (dom_nn (.all (mul_nonneg (wgt_pos ..).le (norm_nonneg _)))
    (h.mono fun h => h.2.2 _ _ hw)).trans hr

theorem xm_of (hc : ∀ y : ℋ (X 3), Ev (CAt m f y))
    (h : ∀ y : ℋ (X 3), ∀ w : List (Fin 3), w.length ≤ m →
      ordinary.Dom (wgt (4+m) y * ‖pds w f y‖) a) : (Xm m).O f a := by
  have test (c : ℋ ℝ) (hc' : ¬ ordinary.Dom c 1) (h1 : Ev (1 ≤ c)) :
      Ev ((Xm m).le f (c * |a|)) := by
    refine xm_le (h1.mono fun h => mul_nonneg (zero_le_one.trans h) (abs_nonneg _)) hc
      fun y w hw => ?_
    evt [(h y w hw).factor_big hc', h1] with hh h1
    rw [abs_of_pos (zero_lt_one.trans_le h1)] at hh
    exact (le_abs_self _).trans hh
  obtain ⟨c, hc, he⟩ := Gauge.Dom.underspill (p := fun c => (Xm m).le f (c * |a|)) test
  exact apply hc (he.mono fun h => h.2)

theorem xm_sym (hf : (Xm m).O f a) (y : ℋ (X 3)) :
    ordinary.Sym m f y (fun _ => 1) (a * (wgt (4+m) y)⁻¹) := by
  refine ⟨fun _ hk => (hf.xm_c y).mono fun h => h.lower hk, fun w hw _ => ?_⟩
  exact (dom_wgti.mpr (hf.xm_dom y w (by exact_mod_cast hw))).congr_right (by evt []; simp)

theorem point (hf : (Xm m).O f a) (y : ℋ (X 3)) : ordinary.Dom (f y) a := by
  simpa using (hf.xm_sym y).val.trans ((wgti_one ..).mul_left _)

theorem xm_of_sym (h : ∀ y : ℋ (X 3), ordinary.Sym m f y (fun _ => 1)
    (a * (wgt (4+m) y)⁻¹)) : (Xm m).O f a :=
  xm_of (fun y => (h y).uc m le_rfl) fun y w hw =>
    dom_wgti.mp (((h y).bound w (by exact_mod_cast hw)).congr_right (by evt []; simp))

theorem xm_mono (hf : (Xm m).O f a) (hn : n ≤ m) : (Xm n).O f a :=
  xm_of_sym fun y => ((hf.xm_sym y).lower (by exact_mod_cast hn)).mono
    ((wgti_dom y (by omega)).mul_left _)

theorem xall_mono (hu : (Xall m).O u a) (hn : n ≤ m) : (Xall n).O u a :=
  pi fun s => (hu.eval s).xm_mono hn

end Disc.O

theorem rapid_xm : ordinary.Rapid f a ↔ ∀ m, (Xm m).O f a := by
  rw [rapid_iff]
  refine ⟨fun h m => .xm_of_sym fun y => (h y _).lower le_top, fun h y n =>
    ⟨fun k _ => (h k).xm_c _, fun w _ _ => ?_⟩⟩
  exact (((h (n+w.length)).xm_sym y).mono ((wgti_dom y (by omega)).mul_left _)).bound w
    (by exact_mod_cast Nat.le_add_left _ _)

namespace Schwartz

theorem iff : Schwartz f ↔ ∀ m, (Xm m).O f 1 := rapid_xm

theorem xm (hf : Schwartz f) (m : ℕ) : (Xm m).O f 1 := iff.mp hf m

theorem of (h : ∀ m, (Xm m).O f 1) : Schwartz f := iff.mpr h

theorem rapid (hf : Schwartz f) : ordinary.Rapid f 1 := hf

theorem zero : Schwartz 0 := of fun _ => .zero

theorem sub (hf : Schwartz f) (hg : Schwartz g) : Schwartz (f - g) :=
  of fun m => (hf.xm m).sub (hg.xm m)

theorem point (hf : Schwartz f) (y : ℋ (X 3)) : ordinary.Dom (f y) 1 :=
  (hf.xm 0).point y

end Schwartz

namespace SchwartzAll

theorem xall (hu : SchwartzAll u) (m : ℕ) : (Xall m).O u 1 :=
  .pi fun s => (hu s).xm m

theorem of (h : ∀ m, (Xall m).O u 1) : SchwartzAll u :=
  fun s => .of fun m => (h m).eval s

theorem zero : SchwartzAll 0 := fun _ => .zero

end SchwartzAll

/-! ### Infinitesimals -/

theorem cv_inv_one {x : ℋ E} (hx : ¬ ordinary.Dom x 1) : Cv (1 + ‖x‖)⁻¹ 0 := by
  refine cv_zero_iff.mpr fun hn => hx ?_
  have h : ordinary.Dom (1 : ℋ ℝ) (1 + ‖x‖)⁻¹ :=
    hn.mono (by evt []; rw [Real.norm_eq_abs, abs_abs])
  exact .of_norm ((dom_nn (.all (norm_nonneg _)) (.all (le_add_of_nonneg_left zero_le_one))).trans
    (by simpa only [inv_one, inv_inv] using h.inv_real (.all one_ne_zero)))

theorem cv_far_jet {f : ℋ (X d → F)} (hf : ordinary.Rapid f 1)
    {x : ℋ (X d)} (hx : ¬ ordinary.Dom x 1) (n : ℕ) (w : List (Fin d)) :
    Cv (wgt n x * ‖pds w f x‖) 0 := by
  refine Gauge.Dom.cv_zero (dom_wgti.mp ?_) (cv_inv_one hx)
  refine ((rapid_iff.mp hf x (n+1)).bound w le_top).congr_right (Ev.all ?_)
  intro
  simp [wgt, pow_succ]

theorem cv_far {f : ℋ (X d → F)} (hf : ordinary.Rapid f 1)
    {x : ℋ (X d)} (hx : ¬ ordinary.Dom x 1) : Cv (f x) 0 := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  change Cv ‖pds [] f x‖ 0
  simpa only [wgt_zero, one_mul] using cv_far_jet hf hx 0 []

theorem cv_all_jet [ProperSpace F] {f : ℋ (X d → F)} (hf : ordinary.Rapid f 1)
    (hc : ∀ x : X d, Cv (f x) 0)
    (x : ℋ (X d)) (n : ℕ) (w : List (Fin d)) :
    Cv (wgt n x * ‖pds w f x‖) 0 := by
  by_cases hx : ordinary.Dom x 1
  · obtain ⟨y, hy⟩ := hx.exists_cv
    have hj : CvJet ⊤ f x (fun _ => 0) y := by
      refine cvJet_of_pointwise isOpen_univ (fun _ _ z _ => ?_) (fun z _ => hc z) _ trivial _ hy
      simpa using hf z 0
    have hw : Cv (wgt n x) (wgt n y) := (hy.norm.const_add 1).pow n
    simpa only [pds_zero, norm_zero, mul_zero] using hw.mul (hj.cv w le_top).norm
  · exact cv_far_jet hf hx n w

theorem Disc.Tiny.point (hf : (Xm m).Tiny f) (y : ℋ (X 3)) : Cv (f y) 0 :=
  let ⟨_, hs, h⟩ := Spillover.tiny (fun s => (Xm m).le f s) hf
  (Disc.O.point (.of_le h) y).cv_zero hs

theorem Schwartz.tiny (hf : Schwartz f) (hc : ∀ y : X 3, Cv (f y) 0) (m : ℕ) :
    (Xm m).Tiny f := fun _ hε =>
  xm_le (.all hε.le) ((hf.xm m).xm_c) fun y w _ =>
    (cv_all_jet hf.rapid hc y _ w).ev (ge_mem_nhds hε)

namespace Agrees

theorem refl : Agrees f f := fun _ _ => cv_const.congr_ev (.all (sub_self _).symm)

theorem trans {h : ℋ Signal} (h₁ : Agrees f g) (h₂ : Agrees g h) : Agrees f h :=
  fun y hy => by
    simpa only [sub_add_sub_cancel, zero_add] using (h₁ y hy).add (h₂ y hy)

theorem tiny (h : Agrees f g) (hf : Schwartz f) (hg : Schwartz g) (m : ℕ) :
    (Xm m).Tiny (f - g) :=
  (hf.sub hg).tiny (fun y => h y (.const _)) m

theorem of_tiny (h : (Xm m).Tiny (f - g)) : Agrees f g := fun y _ => h.point y

end Agrees

theorem AgreesAll.tiny (h : AgreesAll u v) (hu : SchwartzAll u) (hv : SchwartzAll v)
    (m : ℕ) : (Xall m).Tiny (u - v) :=
  .pi fun s => (h s).tiny (hu s) (hv s) _

theorem Pure.zero : Pure 0 := fun _ => rfl

theorem PureAll.zero : PureAll 0 := fun _ => .zero

theorem Pure.add {f g : Signal} (hf : Pure f) (hg : Pure g) : Pure (f + g) :=
  fun y => add_eq_zero_iff_eq_neg.mpr (by rw [hf, hg, neg_zero])

theorem PureAll.add {u v : Sheet} (hu : PureAll u) (hv : PureAll v) : PureAll (u + v) :=
  fun s => (hu s).add (hv s)

/-! ### Pilot construction

Iterate the return to replace the seed by a field solving the central
equation to all powers. Compute a Neumann inverse of identity minus
the linearized return here (including the epoch lag).

Main mechanism: smoothing then killing. Such double steps have
infinitesimal derivative in Xₘ. This works both for
Picard iteration starting at the seed (`pilot_bounds`) and for
the resulting linearized operator on X₀ (`faint`).
-/

open Ep (K)

open Neumann

/-- Number of positive powers in the Neumann series: total depth
including identity is twice (`slowSteps` + 1). -/
def orderN : ℋ ℕ := 2 * K.slowSteps + 1

def rate : ℋ ℝ := (1/2)^(K.slowSteps+1)

theorem negl_rate : K.Negl rate := K.slowSteps_negl

/-- Epoch-by-epoch data at the cuts. -/
abbrev Reel := ℤ → Sheet
abbrev Xzero : Disc Reel := (Xall 0).pi _
def PureReel (v : Reel) := ∀ i, PureAll (v i)

/-- Smoothing from limited X₀ to Schwartz; purity. -/
structure Refresh (L : ℋ (Reel →ₗ[ℝ] Reel)) : Prop where
  smooth {v : ℋ Reel} : Xzero.O v 1 → ∀ i : ℋ ℤ, SchwartzAll (L v i)
  clean : Ev (∀ v, PureReel v → PureReel (L v))

namespace Machine

/-- The pilot is close to the seed; fixed up to negligible error. -/
def pilot [Cur] (m : Machine) : Sheet :=
  (m.loop.f)^[2*(K.slowSteps+1)] m.seed

def slope [Cur] (m : Machine) : Reel →ₗ[ℝ] Reel :=
  LinearMap.pi fun i => (m.loop.d m.pilot).comp (LinearMap.proj (i - m.lag))

def goal [Cur] (m : Machine) (y : X 3) : ℂ :=
  m.send.f m.pilot y .pos

end Machine

namespace Reliable

variable [Epoch]
variable {r : ℋ Addr} {s : ℋ Socket} {t : ℋ (X 3 → ℂ)} {M : ℋ Machine}
variable (h : Reliable r s t M)
include h

private theorem kills_x (hu : SchwartzAll u) (ha : AgreesAll u M.seed)
    (hv : SchwartzAll v) (m : ℕ) : (Xall m).Tiny (M.loop.d u v) :=
  ((h.kills u v hu ha hv).tiny (h.smooth u v hu (hv.xall 0)) .zero m).congr
    (.all (sub_zero _))

theorem pilot_bounds (m : ℕ) : (Xall m).Tiny (M.pilot - M.seed) ∧
    (Xall m).O (M.loop.f M.pilot - M.pilot) rate :=
  have hx : SchwartzAll (M.loop.f M.seed) :=
    .of fun j => Op.Regular.value (h.loop_reg j) (h.seed.xall j)
  Op.Regular.picard (h.loop_reg m) (h.seed.xall m) (h.reset.tiny hx h.seed m)
    (fun v hv => h.kills_x hx h.reset (h.smooth _ v h.seed (hv.xall_mono m.zero_le)) m)
    (K.slowSteps+1)

theorem pilot : SchwartzAll M.pilot :=
  .of fun m => (h.pilot_bounds m).1.limited.of_sub .refl (h.seed.xall m)

theorem pilot_pure : Ev (PureAll M.pilot) := by
  evt [h.loop_pure, h.seed_pure] with hl hs
  suffices ∀ n : ℕ, PureAll ((M.loop.f)^[n] M.seed) from this _
  intro n
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hl _ ih).1

theorem planned : Schwartz (M.send.f M.pilot) :=
  .of fun m => Op.Regular.value (h.send_reg m) (h.pilot.xall m)

theorem planned_pure : Ev (Pure (M.send.f M.pilot)) :=
  (h.send_pure.and h.pilot_pure).mono fun h => h.1 _ h.2

theorem goal_rapid : ordinary.Rapid M.goal 1 :=
  fun x n => (h.planned.rapid x n).clm (ContinuousLinearMap.proj Hel.pos : Amp →L[ℝ] ℂ)

theorem goal_approx (hv : Valid s t) (y : ℋ (X 3)) : Cv (M.goal y - t y) 0 := by
  by_cases hy : ordinary.Dom y 1
  · have ht := Op.Regular.tiny (h.send_reg 0) (h.seed.xall 0) (h.pilot_bounds 0).1
    have hc : Cv (M.goal y - M.send.f M.seed y .pos) 0 :=
      tendsto_pi_nhds.mp (ht.point y) .pos
    simpa only [sub_add_sub_cancel, zero_add] using hc.add (h.aim y hy)
  · simpa only [sub_zero] using (cv_far h.goal_rapid hy).sub (cv_far hv.rapid hy)

theorem slope : Refresh M.slope where
  smooth hv i := h.smooth _ _ h.pilot (hv.eval (i - M.lag))
  clean := by
    evt [h.loop_pure, h.pilot_pure] with hl hp
    exact fun v hv i => (hl _ hp).2 _ (hv (i - M.lag))

private theorem faint : Xzero.Faint M.slope where
  bounded hv := .pi fun i => (h.slope.smooth hv i).xall 0
  square hv := .pi fun i =>
    h.kills_x h.pilot (fun s => .of_tiny ((h.pilot_bounds 0).1.eval s))
      (h.slope.smooth hv (i - M.lag)) _

theorem correction : Refresh (corr M.slope orderN) where
  smooth hv := h.slope.smooth (h.faint.series hv K.slowSteps).2.1
  clean := by
    evt [h.slope.clean] with hs
    intro v hv
    suffices ∀ n, PureReel (neumann M.slope n v) from hs _ (this _)
    intro n
    induction n with
    | zero => exact fun _ => .zero
    | succ n ih => exact fun i => (hv i).add (hs _ ih i)

theorem residual {v : ℋ Reel} (hv : Xzero.O v a) (ha : Ev (a ≠ 0)) :
    Xzero.O (corr M.slope (orderN + 1) v - corr M.slope orderN v) (a * rate) := by
  have hd := (h.faint.series (hv.normalize ha) (K.slowSteps+1)).2.2
  refine (hd.smul .refl).congr ?_
  evt [ha]
  change a • (neumann _ (orderN + 1 + 1) _ - neumann _ (orderN + 1) _) = _
  rw [smul_sub, ← map_smul, ← map_smul, smul_inv_smul₀ ha]
  rw [id_corr, id_corr, add_sub_add_left_eq_sub]

end Reliable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
