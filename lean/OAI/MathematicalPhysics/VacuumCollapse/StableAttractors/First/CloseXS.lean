module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar

/-!
# State norms including the operator residual and traces

`XBall` (the metric part of the state budget) forms a cost cone; `HX` its
estimate version. In particular the `Clears` test for moderate residual
is also conic. These assertions use *linearity on regular inputs*; we keep
the `Trial` context for this even in zero tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

namespace Close

attribute [local instance] Run.curr

open MeasureTheory
open DSS (dy level)

section

variable [Trial]

/-- Trace weight function, applied to a budget. -/
@[expose] def tariff (j : ℝ) (i : ℕ) (r : ℝ) : ℝ :=
  r * level i ^ (-1.505 : ℝ) / max 1 ((level i / freq) ^ (j-2))

theorem tariff_mul (j : ℝ) (i : ℕ) (r s : ℝ) :
    tariff j i (s*r) = s * tariff j i r := by unfold tariff; ring

theorem tariff_mono (j : ℝ) (i : ℕ) {r s : ℝ} (hrs : r ≤ s) :
    tariff j i r ≤ tariff j i s := by
  have : 0 < level i := by unfold level; positivity
  unfold tariff
  gcongr

end

/-- Slice through a localized dyadic piece. -/
@[expose] def slice (f : Met) (i : ℕ) (k : ℤ) (t : ℝ) : X 3 → Mat 4 :=
  fun y => DSS.loc DSS.χ k (dy i f) (X.cons t y)

theorem slice_smul (f : Met) (c : ℝ) (i : ℕ) (k : ℤ) (t : ℝ) :
    slice (c • f) i k t = c • slice f i k t := by
  unfold slice DSS.dy
  rewrite [DSS.op_smul_right, DSS.window_χ.loc_smul]
  rfl

theorem slice_zero (i : ℕ) (k : ℤ) (t : ℝ) :
    slice 0 i k t = 0 := by
  simpa only [zero_smul] using slice_smul 0 0 i k t

section
open scoped StableAttractors.Price

variable [Trial]

/-- A low regularity level for linear identities here. -/
@[expose] def Reg {Y : Type} [Gear Y] (f : Y) := Gear.Has per 10 f

namespace Reg

variable {f g : Met}

theorem cat (h : Reg f) {x : X 4} (hx : x ≠ 0) : CAt 2 f x :=
  h.2.cOn (n := 2) priced x hx

theorem L_add (h : Reg f) (hg : Reg g) (a b : Met) :
    Tay.L a b (f+g) = Tay.L a b f + Tay.L a b g := by
  funext x
  unfold Tay.L
  rw [Tay.atx_add h.cat hg.cat, (Tay.lin_linear ..).map_add, Pi.add_apply]

theorem L_smul (h : Reg f) (c : ℝ) (a b : Met) :
    Tay.L a b (c • f) = c • Tay.L a b f := by
  funext x
  unfold Tay.L
  rw [Tay.atx_smul h.cat c, (Tay.lin_linear ..).map_smul, Pi.smul_apply]

omit [Trial] in
theorem ready : DSS.Ready 4 0 10 := by unfold DSS.Ready; price

theorem dy_add (h : Reg f) (hg : Reg g) (i : ℕ) :
    dy i (f+g) = dy i f + dy i g :=
  (DSS.dy_temp i).op_add ready h.2 hg.2

theorem slice_add (h : Reg f) (hg : Reg g) (i : ℕ) (k : ℤ) (t : ℝ) :
    slice (f+g) i k t = slice f i k t + slice g i k t := by
  unfold slice
  rewrite [h.dy_add hg, DSS.window_χ.loc_add]
  rfl

theorem slice_mem (h : Reg f) (i : ℕ) (k : ℤ) (t : ℝ) :
    MemLp (slice f i k t) 2 (Torus.μ 3) := by
  have hc := ((h.2.dy ready i 0).loc DSS.window_χ k).cont
  exact Torus.memLp_μ (hc.comp (show Continuous (X.cons t) from by fun_prop)) _

variable {Y : Type} [Gear Y] [AddCommGroup Y] [Module ℝ Y] [Gear.Lawful Y]

theorem zero : Reg (0 : Y) := Gear.has_zero

theorem L_zero (a b : Met) : Tay.L a b (0 : Met) = 0 := by
  simpa only [zero_smul] using (zero (Y := Met)).L_smul 0 a b

end Reg

variable {a f : Met} {j r : ℝ}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.XBall.reg (hx : XBall a j f r) (hj : 10 ≤ j) :
    Reg f :=
  hx.metric.hi.has.lower (by price)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.XBall.tr (hx : XBall a j f r)
    {i : ℕ} (hi : level i ≤ freq^2) (k : ℤ) (t : ℝ) :
    norm2 (Torus.μ 3) (slice f i k t) ≤ tariff j i r :=
  hx.trace i hi k t

theorem cone_XBall (hj : 10 ≤ j) :
    Cone (XBall a j) where
  zero := by
    refine ⟨cone_FBall.zero, ?_, fun i hi k t => ?_⟩
    · rw [Reg.L_zero]; exact Gear.bd_zero
    change norm2 (Torus.μ 3) (slice 0 i k t) ≤ tariff j i 0
    rw [slice_zero]
    simp [tariff]
  mono h e :=
    ⟨cone_FBall.mono h.metric e, h.eqn.mono e,
      fun _ hi k t => (h.tr hi k t).trans (tariff_mono _ _ e)⟩
  add {f g r s} h g' := by
    have hf := h.reg hj
    have hg := g'.reg hj
    refine ⟨cone_FBall.add h.metric g'.metric, ?_, fun i hi k t => ?_⟩
    · rw [hf.L_add hg]; exact h.eqn.add g'.eqn
    change norm2 (Torus.μ 3) (slice (f+g) i k t) ≤ tariff j i (r+s)
    rw [hf.slice_add hg]
    refine (norm2_add_le (hf.slice_mem ..) (hg.slice_mem ..)).trans ?_
    exact (add_le_add (h.tr hi k t) (g'.tr hi k t)).trans
      (by unfold tariff; rw [add_mul, add_div])
  smul {f r} c h := by
    have hf := h.reg hj
    refine ⟨cone_FBall.smul _ h.metric, ?_, fun i hi k t => ?_⟩
    · rw [hf.L_smul]; exact h.eqn.smul c
    change norm2 (Torus.μ 3) (slice (c • f) i k t) ≤ tariff j i (|c| * r)
    rw [slice_smul, norm2_smul, tariff_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.tr hi k t) (abs_nonneg c)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.XBall.lower (hx : XBall a j f r)
    {j' : ℝ} (h₀ : 2 ≤ j') (h₁ : j' ≤ j) :
    XBall a j' f r := by
  refine ⟨hx.metric.lower (by price) h₁, hx.eqn,
    fun i hi k t => (hx.tr hi k t).trans ?_⟩
  have hp : 0 < level i := by unfold level; positivity
  show tariff _ _ _ ≤ tariff j' i r
  have hr := hx.metric.lo.nonneg
  unfold tariff
  gcongr 1
  rcases le_total 1 (level i/freq) with h | h
  · exact max_le_max le_rfl (Real.rpow_le_rpow_of_exponent_le h (by price))
  · exact max_le (le_max_left ..) ((Real.rpow_le_one (by price [freq_pos]) h (by price)).trans
      (le_max_left ..))

theorem cone_Clears [Cut] : Cone (Clears a) := by
  have htop : (10 : ℝ) ≤ baseReg + 1 := by price [m_big]
  have c := cone_XBall (a := a) htop
  constructor
  · exact ⟨_, c.zero, by rw [Reg.L_zero, sub_zero]; exact cone_FBall.zero⟩
  · rintro _ _ _ ⟨v, h, k⟩ e
    exact ⟨_, c.mono h e, cone_FBall.mono k e⟩
  · rintro _ _ _ _ ⟨v, h, k⟩ ⟨w, h', k'⟩
    refine ⟨_, c.add h h', ?_⟩
    rw [(h.reg htop).L_add (h'.reg htop), add_sub_add_comm]
    exact cone_FBall.add k k'
  · rintro _ _ _ ⟨v, h, k⟩
    refine ⟨_, c.smul _ h, ?_⟩
    rw [(h.reg htop).L_smul, ← smul_sub]
    exact cone_FBall.smul _ k

end

variable [Run]

namespace HX
open scoped EvRW

variable {a f g : ℋ Met} {j : ℝ} {r s : ℋ ℝ}

theorem mono (h : HX a j f r) (hrs : N.g.Dom r s) : HX a j f s :=
  OnBudget.mono h hrs

theorem test (h : HX a j f r) (hj : 10 ≤ j) {e : ℝ} (he : 0 < e) :
    Ev (XBall a j f (powN e * |r|)) :=
  OnBudget.test h (.all (cone_XBall hj)) _ he

theorem lower (h : HX a j f r) {j' : ℝ} (h₀ : 2 ≤ j') (h₁ : j' ≤ j) :
    HX a j' f r := by
  obtain ⟨b, hb, h⟩ := h
  exact ⟨_, hb, h.mono fun h => h.lower h₀ h₁⟩

theorem metric (h : HX a j f r) : F j 1 f r := by
  obtain ⟨b, hb, h⟩ := h
  exact .of_bd (h.mono fun h => h.metric) hb

theorem eqn (h : HX a j f r) : H (-0.465) (Tay.L a a f) r := by
  obtain ⟨b, hb, h⟩ := h
  exact .of_bd (h.mono fun h => h.eqn) hb

theorem trace (h : HX a j f r) (hj : 10 ≤ j)
    (i : ℋ ℕ) (hi : Ev (level i ≤ freq^2)) (k : ℋ ℤ) (t : ℋ ℝ) :
    N.g.Dom (norm2 (Torus.μ 3) (slice f i k t)) (tariff j i |r|) := by
  intro e he
  evt [h.test hj he, hi] with h hi
  rw [Real.norm_of_nonneg (norm2_nonneg ..)]
  refine (h.tr hi k t).trans ?_
  rw [tariff_mul]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (powN_pos _).le

theorem make (h : F j 1 f r) (hl : H (-0.465) (Tay.L a a f) r)
    (ht : ∀ (i : ℋ ℕ), Ev (level i ≤ freq^2) →
      ∀ (k : ℋ ℤ) (t : ℋ ℝ),
        N.g.Dom (norm2 (Torus.μ 3) (slice f i k t)) (tariff j i |r|)) :
    HX a j f r := by
  refine OnBudget.of_test fun e he => ?_
  have ht' : Ev (∀ i, level i ≤ freq^2 → ∀ k t,
      norm2 (Torus.μ 3) (slice f i k t) ≤ tariff j i (powN e * |r|)) := by
    refine Ev.forall_imp.mpr fun i hi =>
      Ev.forall_iff.mpr fun k => Ev.forall_iff.mpr fun t => ?_
    evt [ht i hi k t e he] with hb
    have hx : 0 ≤ tariff j i |r| := by unfold tariff DSS.level; positivity
    rw [abs_of_nonneg hx] at hb
    rw [tariff_mul]
    exact (le_abs_self _).trans hb
  evt [ht', h.test he, hl.test he] with ht h hl
  exact ⟨h, hl, ht⟩

theorem add (h : HX a j f r) (hg : HX a j g r) (hj : 10 ≤ j) :
    HX a j (f+g) r :=
  OnBudget.add (.all (cone_XBall hj)) h hg

theorem neg (h : HX a j f r) (hj : 10 ≤ j) : HX a j (-f) r := by
  obtain ⟨b, hb, h⟩ := h
  exact ⟨_, hb, h.mono fun h => (cone_XBall hj).neg h⟩

theorem congr (h : HX a j f r) (he : Ev (f = g)) : HX a j g r := by
  evrw [← he]
  exact h

theorem sub (h : HX a j f r) (hg : HX a j g r) (hj : 10 ≤ j) : HX a j (f-g) r :=
  (add h (neg hg hj) hj).congr (.all (sub_eq_add_neg ..).symm)

end HX

end Close

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
