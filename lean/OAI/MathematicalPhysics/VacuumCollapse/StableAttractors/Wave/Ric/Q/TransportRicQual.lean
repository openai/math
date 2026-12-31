module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Velocity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Joint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rough
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportWeyl
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportRicCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.TransportRicRaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.Model

/-!
# Qualitative Riccati graphs

* Input: `Control`, through 100 derivatives on coefficients. Regularize
  the raw seed; by representative calculus the resulting smooth seed
  gives good Weyl models of paraproduct acceleration (`Control.velocity`).
  Also matches desired Hamiltonian and cocycle generator (`Control.root`,
  `Control.Bmat`).
* `A`: graph symbol, taking one improvement step. Approximate invariance
  and intertwining (`Control.residual`, `Control.extractor`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.Q

set_option autoImplicit false

open scoped Accelerate FastAdditive FastMat

@[expose] public section
noncomputable section

open HF PDO Ray Torus
open scoped Matrix.Norms.Elementwise

/-! ## Qualitative regime -/

structure Window where
  I : ℋ (Set ℝ)
  op : Ev (IsOpen I)

abbrev Window.t (W : Window) := HF.clock W.I W.op

def Window.b (W : Window) : Budget where
  plan := plan
  time := W.t
  cost := rfl
  one := Ev.all le_rfl
  trade := Ev.all (show (1:ℝ)^256 ≤ 1 ^ (1/2:ℝ) by simp)
  allDepth := false

variable {W : Window}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strong bounds through time- and phase-depth k. -/
abbrev Window.Str (W : Window) (k : ℕ) (m : ℝ) (a : ℋ (TSy E)) :=
  plan.TStrong W.t 1 k k m 1 a

theorem ts_dt {a : ℋ (TSy E)} {n m} (ha : W.Str (n+1) m a) :
    plan.TS W.t 0 m 1 (dt a) := by
  simpa [Window.t, HF.clock] using! ha.ts.dt (q' := 0) (by simp)

/-- Representative pair through time-depth k and phase-depth r. -/
abbrev Window.Rep (W : Window) (k r : ℕ) (m : ℝ) (a b : ℋ (TSy E)) :=
  bridge.TRep W.t k r m 1 a b

theorem str {a : ℋ (TSy E)} {k m e} (h : W.b.Ok k m e a)
    {p : ℝ} (hp : (m:ℝ)/2 = p := by norm_num) :
    W.Str k p a := by
  subst p
  exact h.st.mono le_rfl (by change ordinary.Dom ((1:ℝ)^e) 1; simp only [one_pow]; exact .refl)

private theorem ok {a : ℋ (TSy E)} {k e} {m : ℤ} {p : ℝ}
    (h : W.Str k p a) (hp : (m:ℝ)/2 = p := by norm_num) :
    W.b.Ok k m e a := by
  subst p
  exact h.amp (by change ordinary.Dom 1 ((1:ℝ)^e); simp only [one_pow]; exact .refl)

def reg (a : TSy E) : TSy E :=
  fun t => regularize 70 sharp 0.1 1 (a t)

private theorem reg_rep [CompleteSpace E] {m} {a : ℋ (TSy E)}
    (h : Est ordinary 99 1 1 W.I m a) :
    W.Rep 20 70 m a (reg a) := by
  refine Bridge.trep_regularize (B := bridge) (Plan.TS.of_sym h.per fun t ht z => ?_)
  refine ((h.sym t ht z).lower (by decide)).cost ?_
  rintro (_ | (i|i))
  · change ordinary.Dom 1 (1 * _ ^ (0:ℝ))
    simp only [Real.rpow_zero, mul_one]; exact .refl
  · change ordinary.Dom 1 (_ ^ (0:ℝ))
    simp only [Real.rpow_zero]; exact .refl
  · change ordinary.Dom (1 / _) (_ ^ (-1:ℝ))
    simp only [Real.rpow_neg_one, one_div]; exact .refl

section
variable {k r : ℕ} {x y : ℋ (TSy ℝ)} {a b : ℋ (TSy E)} {m n p : ℝ}

theorem drop (h : W.Rep k r m a b)
    {s d} (hn : m ≤ n := by norm_num) (hr : s ≤ r := by decide) (hk : d ≤ k := by decide) :
    W.Rep d s n a b :=
  ((h.lower_time (by exact_mod_cast hk)).lower hr).order hn

private theorem sm (h : W.Rep k r m x y) (g : W.Rep k r n a b)
    (hp : m+n = p := by norm_num) :
    W.Rep k r p (fun t z => x t z • a t z) (fun t z => y t z • b t z) := by
  subst p
  simpa only [mul_one] using h.smul g

private theorem cn (x : E) : W.Rep k r 0 (fun _ _ => x) (fun _ _ => x) :=
  Bridge.Rep.ts (.refl (.const _))

theorem dx_rep (h : W.Rep k (r+1) m a b) (i) :
    W.Rep k r m (fun t => dx i (a t)) (fun t => dx i (b t)) :=
  (h.pd (.inl i)).order (by change m+0 ≤ m; simp)

private theorem dv_rep (h : W.Rep k (r+1) m a b) (i) :
    W.Rep k r (m-1) (fun t => dv i (a t)) (fun t => dv i (b t)) :=
  h.pd (.inr i)

variable {ι : Type} [Fintype ι]

private theorem j_rep {a b : ℋ (TM ι)} (h : W.Rep k (r+2) m a b) :
    W.Rep k r (m-1) (J a) (J b) := by
  simpa only [J, rebaseTerm, Finset.sum_fn] using!
    (Bridge.TRep.sum (u := Finset.univ) fun i _ => dv_rep (dx_rep h i) i).const_smul
      (-Complex.I * ↑(-(1/2):ℝ) / ((0:ℕ) + 1 : ℂ))

end

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Representatives from regularization -/

abbrev raw (L : LinearEq ι) := seed 1 L

/-- Representative seed. -/
def smooth (L : LinearEq ι) : Seed ι :=
  let s := raw L
  ⟨reg s.g, reg s.inv, reg s.h, reg s.μ, reg s.ν, reg s.low⟩

/-- Coefficient control on a window. -/
abbrev Control (W : Window) (L : ℋ (LinearEq ι)) : Prop :=
  Calm ordinary 99 1 1 1 L W.I

namespace Control
open scoped Dominance
variable {L : ℋ (LinearEq ι)} (h : Control W L)
include h

theorem g : W.Rep 20 70 1 (raw L).g (smooth L).g :=
  reg_rep (Calm.g h)

theorem inv : W.Rep 20 70 (-1) (raw L).inv (smooth L).inv :=
  reg_rep (Calm.inv h)

theorem dot : W.Rep 20 70 1 (raw L).h (smooth L).h :=
  reg_rep (Calm.shift h)

theorem μ : W.Rep 20 70 1 (raw L).μ (smooth L).μ :=
  reg_rep (Calm.μ h)

theorem ν : W.Rep 20 70 0 (raw L).ν (smooth L).ν :=
  reg_rep (Calm.ν h)

theorem low : W.Rep 20 70 0 (raw L).low (smooth L).low :=
  reg_rep (Calm.low h)

theorem root (e) : W.Rep 20 70 1 (p 1 L e) ((smooth L).root e) :=
  (h.g.const_smul (sign e)).sub h.dot

private theorem M : W.Rep 20 70 2 (raw L).M (smooth L).M :=
  sm ((sm (p := 2) h.dot h.dot).sub (sm h.g h.g)) (cn 1)

private theorem N : W.Rep 20 70 1 (raw L).N (smooth L).N :=
  (h.dot.const_smul (-2:ℝ)).map (skewL (ι := ι))

theorem sound : Sound W.b (smooth L) := by
  refine ⟨ok (h.g.strong.lower (by decide)), ok (h.inv.strong.lower (by decide)), ?_,
    ok (h.dot.strong.lower (by decide)), ok (h.μ.strong.lower (by decide)),
    ok (h.ν.strong.lower (by decide)), ok (h.low.strong.lower (by decide))⟩
  have e : W.Rep 20 70 0 (raw L).invErr (smooth L).invErr :=
    (cn (1:ℝ)).sub (sm h.g h.inv)
  have z : W.Rep 20 70 0 0 (smooth L).invErr :=
    e.congr (Calm.invErr h) (Ev.all (fun _ => rfl))
  exact ok ((z.strong_zero 10 12 (by decide)).lower_time (by decide))

theorem ml : W.Rep 20 68 2 (mLeft 1 L) (smooth L).ml := by
  have u : W.Rep 20 68 2 (raw L).ml (smooth L).ml :=
    (drop h.M).add (((drop (h.μ.const_smul Complex.I)).sub
      (drop (j_rep (r := 68) h.M))).add (drop h.low))
  exact u.congr ((Calm.left h).mono fun x => x.1) (Ev.all (fun _ => rfl))

theorem nl : W.Rep 20 68 1 (nLeft L) (smooth L).nl := by
  have u : W.Rep 20 68 1 (raw L).nl (smooth L).nl :=
    (drop h.N).add ((drop h.ν).sub (drop (j_rep (r := 68) h.N)))
  exact u.congr ((Calm.left h).mono fun x => x.2) (Ev.all (fun _ => rfl))

private theorem bracket (e) :
    W.Rep 20 69 1 (fun t => pois ((raw L).h t) ((raw L).root e t))
                  (fun t => pois ((smooth L).h t) ((smooth L).root e t)) := by
  unfold pois
  simpa only [Finset.sum_fn] using!
    Bridge.TRep.sum (u := Finset.univ) fun i _ =>
      (sm (p := 1) (dv_rep h.dot i) (dx_rep (h.root e) i)).sub
        (sm (dx_rep h.dot i) (dv_rep (h.root e) i))

theorem rhs (e) :
    W.Rep 19 69 1 ((raw L).rhs e) ((smooth L).rhs e) := by
  have u : W.Rep 19 69 1 (dt ((raw L).root e)) (dt ((smooth L).root e)) := by
    have hs := ((h.root e).lower (r' := 69) (by decide)).dt
      (q' := ((19:ℕ):ℕ∞)) (by decide)
    refine hs.mono (by change 1+0 ≤ 1; norm_num) ?_
    change ordinary.Dom (1*1) 1; rw [mul_one]; exact .refl
  exact ((drop h.μ).sub (drop (sm (p := 1) (h.root e) h.ν))).add
    (sm (u.sub (drop (h.bracket e))) (cn 1))

theorem Bmat (e) :
    W.Rep 19 69 0 (fun t => cplx (B 1 L e t)) ((smooth L).B e) := by
  have u : W.Rep 19 69 0 ((raw L).B e) ((smooth L).B e) :=
    sm ((drop (n := -1) h.inv).const_smul (-sign e / 2)) (h.rhs e)
  simpa only [raw, seed_B] using u

omit [DecidableEq ι] in
private theorem slice_coeff {t : ℋ ℝ} (ht : Ev (t ∈ W.I)) (x : ℋ (X 3)) :
    ordinary.Sym (68:ℕ) (slice L t) x (fun _ => 1) 1 := by
  have hs := h.coeff (X.cons t x) (by simpa using! ht)
  exact (hs.lower (by decide)).xslice

omit [DecidableEq ι] in
private theorem input {t : ℋ ℝ} (ht : Ev (t ∈ W.I)) (c : ℋ (ConeCover 3)) (b : ℋ ℕ)
    (cost : ∀ i, ordinary.Dom ((Mode.para c b).cost i) 1) :
    Model.Input 68 False L (.para c b) t := by
  change ∀ i, ordinary.Dom (c.cost i * (2:ℝ)^b) 1 at cost
  have hc (i) : Ev (1 ≤ c.cost i) := Ev.all (c.one_le_cost i)
  have hb : Ev (1 ≤ (2:ℝ)^b) := Ev.all (one_le_pow₀ (by norm_num))
  exact Model.input_para c b (fun i => by dominance only [cost i, hb])
    (by dominance only [cost 0, hc 0]) (by
      evt [h.backdrop, ht] with h ht
      exact h.per _ ht) (h.slice_coeff ht)

end Control

/-! ## The qualitative graphs and displacement extraction -/

/-- Symbol giving an approximate invariant graph. -/
def A (L : LinearEq ι) (e : Bool) : TM ι :=
  (smooth L).step e ((smooth L).A0 e)

def G (L : LinearEq ι) (e : Bool) : TM ι := (smooth L).n - A L (!e)

namespace Control

variable {L : ℋ (LinearEq ι)} (h : Control W L) (e : Bool)
include h

private theorem close : W.b.Ok 12 (-2) 16 (A L e - (smooth L).A0 e) :=
  (h.sound.improve e).1

private theorem err : W.b.Ok 11 (-2) 34 ((smooth L).R (A L e)) :=
  (h.sound.improve e).2

theorem tail : W.Str 12 (-1) (A L e - ((smooth L).C e + (smooth L).B e)) :=
  str (h.close e)

theorem residual : W.Str 11 (-1) ((smooth L).R (A L e)) :=
  str (h.err e)

theorem graph : W.Str 12 1 (A L e) :=
  str (h.sound.graph (h.close e))

theorem zero_order : W.Str 12 0 (A L e - (smooth L).C e) :=
  str (h.sound.graph_lead (h.close e))

theorem Linv : W.Str 20 (-1) ((smooth L).Linv e) := str (h.sound.Linv e)

open scoped WeylNotation

theorem param_rough :
    W.Str 11 (-1) (1 - (A L e - A L (!e)) ⋆ₜ (smooth L).Linv e) :=
  str (h.sound.param_rough h.close e).2

/-- Thus Linv extracts displacement on sign e, with good evolution error. -/
theorem extractor :
    W.Str 10 (-2) (inter (A L e) (G L e) ((smooth L).Linv e)) :=
  str (h.sound.intertwine h.close h.err e)

theorem g_str : W.Str 12 1 (G L e) :=
  str (h.sound.n.sub (h.sound.graph (h.close (!e))))

theorem m_str : W.Str 18 2 (smooth L).m := str h.sound.m
theorem n_str : W.Str 18 1 (smooth L).n := str h.sound.n

end Control

/-! ## Equation for the para-wave relative velocity -/

section
open HF.Weyl
open scoped WeylNotation

-- Two Weyl models from the same rough left symbol act alike to within a lower order.

omit [DecidableEq ι] in
private theorem differ {a b c : ℋ (SymbM ι)} {j k : ℝ}
    (ha : bridge.Rep 68 j 1 c a) (hb : bridge.Rep 68 j 1 c b)
    (hk : j-6 ≤ k) :
    ∃ p : ℋ (SymbM ι), Op k p ∧
      ∀ {u : ℋ (V 3 ι)} {s}, Weyl.Has s u →
        Ev (rebaseM (-(1/2)) a ⋆ₒ u = p ⋆ₒ u + rebaseM (-(1/2)) b ⋆ₒ u) := by
  have d : Op k (a-b) := (ha.unique hb).order (by
    change j - 0.1 * _ ≤ k
    norm_num
    linarith only [hk])
  have w := d.rebaseM (-(1/2))
  refine ⟨_, w, fun {u s} hu => ?_⟩
  evt [d.rebaseM_add hb.smooth (-(1/2)), w.add_act (hb.smooth.rebaseM (-(1/2))) hu] with e g
  rw [sub_add_cancel] at e; rw [e, g]

/-- Evolution of velocity relative to the graph `A L (!e)`, with driver
`G L e`, for the actual para-wave. LHS: what its derivative would be
for wave data x on this slice (homogeneous equation).
The error gains two levels in state counting
(order −1 on displacement and −2 on velocity — compare the
velocity itself, order one on displacement and zero on velocity). -/
theorem Control.velocity {L : ℋ (LinearEq ι)} (h : Control W L)
    {t : ℋ ℝ} (ht : Ev (t ∈ W.I)) (c : ℋ (ConeCover 3)) (b : ℋ ℕ)
    (cost : ∀ i, ordinary.Dom ((Mode.para c b).cost i) 1) (e : Bool) :
    ∃ p q : ℋ (SymbM ι), Op (-1) p ∧ Op (-2) q ∧
      ∀ x : ℋ (State ι), ∀ {s}, Weyl.Has s x.1 → Weyl.Has (s-1) x.2 →
        Ev ((L.gen (.para c b) t x).2 -
              (dt (A L (!e)) t ⋆ₒ x.1 + A L (!e) t ⋆ₒ x.2) =
            G L e t ⋆ₒ (x.2 - A L (!e) t ⋆ₒ x.1) - (p ⋆ₒ x.1 + q ⋆ₒ x.2)) := by
  obtain ⟨_, _, aa, ab, -, acc⟩ := Model.represent zero_lt_one (h.input ht c b cost)
  obtain ⟨a, ha, ea⟩ := differ (k := -1) (h.ml.eval t ht) aa (by norm_num)
  obtain ⟨q, hq, eq⟩ := differ (k := -2) (h.nl.eval t ht) ab (by norm_num)
  let z : SymbM ι := fun p => mass 1 p.2 • 1
  have hz : Op (-1) z :=
    (mass_fixed zero_lt_one rates (-1)).map (ContinuousLinearMap.toSpanSingleton ℝ 1)
  have ez (u) : z ⋆ₒ u = fun i => Model.massOp 1 (u i) :=
    opM_scalar_freq _ (mass 1) u

  have r := (h.residual (!e)).ts.eval t ht
  refine ⟨_, q, (r.add ha).sub hz, hq, fun x {s} hu hv => ?_⟩
  have g := h.graph (!e)
  have v := Velocity.equation t (h.m_str.ts.eval t ht) (h.n_str.ts.eval t ht) (g.ts.eval t ht)
    ((ts_dt g).eval t ht) .refl (has_plan hu) (has_plan hv)
  evt [v, ea hu, eq hv, acc s, hu, hv, (r.add ha).sub_act hz hu, r.add_act ha hu] with
    v ea eq acc hu hv sub add
  have hx : (Y ι).Has s x := Y.has_iff.mpr ⟨hu.eval, hv.eval⟩
  rw [acc x hx, G, Pi.sub_apply, v, sub, add, ez]
  simp only [Seed.R, Seed.m, Seed.n, toWeyl, ea, eq]
  abel

end

/-! ## Periodicity in time -/

open Function (Periodic)

section
variable {T : ℝ}

private theorem dt_period {x : TSy E} (h : Periodic x T) :
    Periodic (dt x) T := by
  intro t
  funext z
  change deriv _ _ = deriv _ _
  rw [← deriv_comp_add_const]
  simp only [h _]

theorem event_plus (t T : ℝ) (z : Phase 3) : event (t+T) z = event t z + X.cons T 0 := by
  simp [event, ← X.cons_add]

theorem period {L : LinearEq ι} (h : Periodic L (X.cons T 0)) (e) :
    Periodic (A L e) T := by
  let s := smooth L
  have hm (t : ℝ) (z : Phase 3) :
      mu L (t+T) z = mu L t z ∧ nu L (t+T) z = nu L t z := by
    simpa only [add_zero] using
      (shift_mu_nu (x := z.1) (ξ := z.2) (t := t) (Filter.Eventually.of_forall h))
  obtain ⟨g, i, d, u, v, l⟩ :
      Periodic s.g T ∧ Periodic s.inv T ∧ Periodic s.h T ∧
      Periodic s.μ T ∧ Periodic s.ν T ∧ Periodic s.low T := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      intro t
      simp only [s, smooth, reg, raw, seed]
      congr 1
      funext z
      simp only [gap, shiftDot, cplx, hm, low, LinearEq.prin, event_plus, h _]
  unfold Function.Periodic at g i d u v l
  have r (t) : s.root e (t+T) = s.root e t := by simp [Seed.root, g, d]
  have base (t) : s.A0 e (t+T) = s.A0 e t := by
    funext z
    simp [Seed.A0, Seed.C, Seed.B, Seed.rhs, i, r, u, v, d, dt_period r t]
  have hm (t) : s.M (t+T) = s.M t := by
    funext z; simp [Seed.M, g, d]
  intro t
  change s.step e (s.A0 e) _ = s.step e (s.A0 e) _
  simp only [Seed.step, Pi.add_apply, Pi.mul_apply,
    Seed.R, res, base, dt_period base t, Seed.m, Seed.n, toWeyl, Seed.ml, Seed.nl,
    hm, Seed.N, Seed.speed, d, Seed.lowM, Seed.lowN, J, Pi.sub_apply, Pi.smul_apply,
    u, v, l, Seed.Linv, i]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.Q
