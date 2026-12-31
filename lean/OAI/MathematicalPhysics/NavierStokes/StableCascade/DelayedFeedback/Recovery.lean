module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedback.Clamped
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.Array
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Nearly-internality for lags and delayed recovery

We do not take the whole space of histories to be internal. Instead the
predicate `CausalAutonomousOperators.Regular` just asks that on each standard finite window the
operator (with zero past before that window) is nearly-internal. Then
construct a nearly-internal recovery map by (real) Hahn–Banach and obtain
a contractive reconstruction error; see `Open.estimate`.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.DelayedFeedback

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastGL
open Real (exp)
open CausalAutonomousOperators

section
variable [Scale]

section

variable {E F G : Type} {E₀ F₀ G₀ : RepresentativeSequence Type}
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [Model E E₀]
  [NormedAddCommGroup F] [NormedSpace 𝓡 F] [Model F F₀]
  [NormedAddCommGroup G] [NormedSpace 𝓡 G] [Model G G₀]

/-- The inverse of a nearly-internal linear isomorphism is nearly-internal.
Use that bounded roots of a nearly-internal equation, if unique, are nearly-internal. -/
lemma ni_inverse [ModelVectorSpace E E₀] [ModelVectorSpace F F₀] {f : E → F} {g : F →L[𝓡] E}
    (hf : NearlyInternal f) (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : NearlyInternal g := by
  refine niOn_of_cover (fun n : ℕ => OpenRep.ball (0 : F) n) ?_ (fun n => ?_)
  · intro y _
    obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
    exact Set.mem_iUnion.mpr ⟨n, mem_ball_zero_iff.mpr hn⟩
  refine NearlyInternalOn.root_bounded (F := fun p => f p.2 - p.1) (A := ‖g‖ * n) ?_ ?_ ?_
  · exact (hf.after NearlyInternalOn.id.snd).sub NearlyInternalOn.id.fst
  · exact fun y hy => (g.le_opNorm y).trans
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy.2).le (norm_nonneg _))
  · intro y _ x
    change f x - y = 0 ↔ _
    rw [sub_eq_zero]
    exact ⟨fun h => by rw [← h, hl], fun h => by rw [h, hr]⟩

namespace CausalAutonomousOperators

/-- Nearly-internal on every standard finite window. -/
structure Regular (f : CausalAutonomousOperators E F) : Prop where
  window (d) : NearlyInternal (f.window d)

variable {f : CausalAutonomousOperators E F} {d : ℕ}

lemma ni_extend (i : ℕ) : NearlyInternal (fun v : Win E d => Hist.extend v i) := by
  simp_rw [Hist.extend_apply]
  split
  · exact NearlyInternalOn.eval _
  · exact NearlyInternalOn.const _

lemma Regular.head {X : Type} {X₀ : RepresentativeSequence Type} [Model X X₀]
    (h : f.Regular) {v : X → Hist E} (hv : ∀ i, NearlyInternal (fun x => v x i))
    (d : ℕ) (hd : ∀ x i, d < i → v x i = 0) :
    NearlyInternal (fun x => f.cur (v x)) := by
  have hw : NearlyInternal (fun x => Hist.window d (v x)) := NearlyInternalOn.pi fun i => hv i
  refine ((h.window d).after hw).congr fun x _ => ?_
  simp only [window_apply, Hist.extend_window_eq _ (hd x)]

lemma Regular.block (h : f.Regular) (d) : NearlyInternal (f.block d) := by
  apply NearlyInternalOn.pi
  intro i
  simp_rw [block_apply, run_apply]
  refine h.head (fun j => ni_extend _) d (fun v j hj => ?_)
  rw [Hist.drop_apply, Hist.extend_apply, dite_eq_right (by omega)]

lemma regular_of_block (h : ∀ d, NearlyInternal (f.block d)) : f.Regular :=
  ⟨fun d => ((h d).apply 0).congr fun _ _ => (block_window ..).symm⟩

lemma regular_zero : (0 : CausalAutonomousOperators E F).Regular :=
  ⟨fun _ => NearlyInternalOn.const _⟩

lemma Regular.add [ModelVectorSpace F F₀] {g : CausalAutonomousOperators E F} (h : f.Regular) (k : g.Regular) :
    (f + g).Regular :=
  ⟨fun d => (h.window d).add (k.window d)⟩

lemma Regular.sub [ModelVectorSpace F F₀] {g : CausalAutonomousOperators E F} (h : f.Regular) (k : g.Regular) :
    (f - g).Regular :=
  ⟨fun d => (h.window d).sub (k.window d)⟩

lemma Regular.comp {g : CausalAutonomousOperators F G} (k : g.Regular) (h : f.Regular) :
    (g ∘ᴴ f).Regular :=
  regular_of_block fun d => ((k.block d).after (h.block d)).congr fun _ _ => block_comp ..

lemma Regular.pair {g : CausalAutonomousOperators E G} (h : f.Regular) (k : g.Regular) :
    (f.pair g).Regular :=
  ⟨fun d => (h.window d).prod (k.window d)⟩

lemma regular_ofWindow {A : Win E d →L[𝓡] F} (h : NearlyInternal A) : (ofWindow A).Regular :=
  ⟨fun _ => h.after (NearlyInternalOn.pi (fun _ => ni_extend _))⟩

lemma regular_lift {A : E →L[𝓡] F} (h : NearlyInternal A) : (lift A).Regular :=
  ⟨fun d => h.after (ni_extend (E := E) (d := d) 0)⟩

lemma regular_one : (1 : CausalAutonomousOperators E E).Regular := regular_lift NearlyInternalOn.id

lemma regular_fst : (fst : CausalAutonomousOperators (E × F) _).Regular := regular_lift NearlyInternalOn.id.fst
lemma regular_snd : (snd : CausalAutonomousOperators (E × F) _).Regular := regular_lift NearlyInternalOn.id.snd
lemma regular_inl : (inl : CausalAutonomousOperators E (E × F)).Regular := regular_one.pair regular_zero

lemma Regular.past (h : f.Regular) : f.past.Regular := by
  refine ⟨fun d => h.head (v := fun v => Hist.pad (Hist.extend v)) ?_ (d + 1) ?_⟩
  · rintro (_ | i)
    · exact NearlyInternalOn.const 0
    · exact ni_extend i
  · rintro v (_ | i) hi
    · omega
    · rw [Hist.pad_succ, Hist.extend_apply, dite_eq_right (by omega)]

lemma Regular.now (h : f.Regular) : NearlyInternal (f.gain .now) := by
  refine h.head (v := fun x => Hist.spike 0 x) ?_ 0 ?_
  · intro i
    simp_rw [Hist.spike_apply]
    split
    · exact NearlyInternalOn.id
    · exact NearlyInternalOn.const _
  · intro x i hi
    rw [Hist.spike_apply, ite_eq_right (by omega)]

lemma Regular.inv [ModelVectorSpace E E₀] [ModelVectorSpace F F₀] {r : Rate} {a : ℝ}
    (h : f.Regular) (hs : f.Stable r a) :
    f.inv.Regular :=
  regular_of_block fun d => ni_inverse (h.block d) hs.block_left hs.block_right

end CausalAutonomousOperators
end

variable {S : Setup} {g : Params} {P : Plant S} {T : Sensor S}

lemma ni_take (i : S.Age) : NearlyInternal (ZPort.take i : (S.Age → S.Z) → S.Z) := by
  unfold ZPort.take ZPort.mk ZPort.k ZPort.j ZPort.b
  refine NearlyInternalOn.prod (NearlyInternalOn.pi fun a => ?_)
    (NearlyInternalOn.prod (NearlyInternalOn.pi fun a => ?_) (NearlyInternalOn.eval i).snd.snd)
  · split
    · exact (NearlyInternalOn.eval _).fst.apply a
    · exact NearlyInternalOn.const _
  · split
    · exact (NearlyInternalOn.eval _).snd.fst.apply a
    · exact NearlyInternalOn.const _

lemma ni_give : NearlyInternal (ZPort.give : (S.Age → S.Z) → S.Z) :=
  NearlyInternalOn.prod (NearlyInternalOn.pi fun a => (NearlyInternalOn.eval a.succ).fst.apply a)
    (NearlyInternalOn.prod (NearlyInternalOn.pi fun
      a => (NearlyInternalOn.eval a.castSucc).snd.fst.apply a) (NearlyInternalOn.eval 1).snd.snd)

namespace Clamp

variable (c : Clamp g P)
include c

lemma regular_drive : P.drive.Regular := by
  apply regular_ofWindow
  change NearlyInternal (fun v : S.Age → S.V => ZPort.give fun i => P.dyn (v i, 0))
  exact ni_give.after (NearlyInternalOn.pi fun i => c.dyn_ni.after
    ((NearlyInternalOn.eval i).prod (NearlyInternalOn.const _)))

lemma regular_loop : P.loop.Regular := by
  apply regular_ofWindow
  change NearlyInternal (fun z => ZPort.give fun i => P.dyn (0, ZPort.take i z))
  exact ni_give.after (NearlyInternalOn.pi fun i => c.dyn_ni.after
    ((NearlyInternalOn.const _).prod (ni_take i)))

lemma regular_rsp : P.rsp.Regular :=
  ((regular_one.sub c.regular_loop).inv c.stable).comp c.regular_drive

lemma pull_ni : NearlyInternal P.pull := by
  change NearlyInternal (fun z : S.Z => P.extract (z.1 0))
  exact c.extract_ni.after (NearlyInternalOn.id.fst.apply 0)

lemma regular_H : P.H.Regular := (regular_lift c.pull_ni).comp c.regular_rsp
lemma regular_X : P.X.Regular := (regular_lift c.embed_ni).comp c.regular_H

end Clamp

lemma Open.tap_ni (h : Open g P T) : NearlyInternal (tap T) := by
  change NearlyInternal (fun z : S.Z => T (z.1 0, z.2.2))
  exact h.sensor_ni.after ((NearlyInternalOn.id.fst.apply 0).prod NearlyInternalOn.id.snd.snd)

lemma Open.regular_Y (h : Open g P T) : (P.Y T).Regular :=
  (regular_lift h.tap_ni).comp h.clamp.some.regular_rsp

/-! ### Two-sided impulse responses -/

lemma ni_slot (j : ℤ) : NearlyInternal (fun z : ℤ → S.Z => slot z j) :=
  NearlyInternalOn.prod (NearlyInternalOn.pi fun a => (NearlyInternalOn.eval _).fst.apply a)
    (NearlyInternalOn.prod (NearlyInternalOn.pi fun a => (NearlyInternalOn.eval _).snd.fst.apply a)
      (NearlyInternalOn.eval j).snd.snd)

def slotL (j : ℤ) : (ℤ → S.Z) →L[𝓡] S.Z where
  toFun z := slot z j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by unfold slot; fun_prop

def impulse (i j : ℤ) : S.V →L[𝓡] Hist S.V :=
  Hist.assemble (fun v n => spike i v (j - n))
    (fun _ _ _ => by unfold spike; split <;> simp)
    (fun _ _ _ => by unfold spike; split <;> simp)
    1 (fun _ _ => by unfold spike; split <;> simp)

/-- NI linearity of the impulse response in slot coordinates. Although the
two-sided sequence of slot states has no endpoint, the history input to each
coordinate of this response starts at finite lag. -/
lemma Clamp.spike_map (c : Clamp g P) (i j : ℤ) :
    ∃ f : S.V →L[𝓡] S.Z, NearlyInternal f ∧ ∀ v, f v = P.resp (spike i v) j := by
  let k := ContinuousLinearMap.pi fun l => P.rsp.cur.comp (impulse i l)
  refine ⟨(slotL j).comp k, ?_, fun v => (c.resp_eq (spike_bd i v) j).symm⟩
  suffices hk : NearlyInternal k from (ni_slot j).after hk
  refine NearlyInternalOn.pi (fun l => c.regular_rsp.head (v := impulse i l) ?_ (l - i).toNat ?_)
  · intro n
    change NearlyInternal (fun v : S.V => if l - n = i then v else 0)
    split
    · exact NearlyInternalOn.id
    · exact NearlyInternalOn.const _
  · intro _ _ hn
    exact ite_eq_right (by omega)

end

/-!
## Recovering delayed state

The short-probe observation estimate gives a recovery map by Hahn–Banach,
without dimension factors despite possible ill-conditioning of the sensor.
Construct this on internal real normed spaces so as to obtain a nearly-internal
linear map.

We then estimate the reconstruction error on *full histories*. It is
contractive at a slower exponential rate.
-/

section RealHB

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extend a linear map defined on a graph, with cost witnessed by a sample point. -/
private lemma real_graph [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (s : E →L[ℝ] F) {n : ℕ} (t : E →L[ℝ] Fin n → ℝ) :
    ∃ (v : E) (p : E × F →L[ℝ] Fin n → ℝ),
      ‖v‖ ≤ 1 ∧ ‖s v‖ ≤ 1 ∧ ‖p‖ ≤ ‖t v‖ ∧ ∀ u, p (u, s u) = t u := by
  let V := s.toLinearMap.graph
  let A := t.comp <| (ContinuousLinearMap.fst ℝ E F).comp V.subtypeL
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall (0 : V) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr zero_le_one) A.continuous.norm.continuousOn
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  choose g hg he using fun i => exists_extension_norm_eq V ((ContinuousLinearMap.proj i).comp A)
  refine ⟨x.val.1, ContinuousLinearMap.pi g, (norm_fst_le _).trans hx, ?_, ?_, ?_⟩
  · have e : x.val.2 = s x.val.1 := (LinearMap.mem_graph_iff _ _).mp x.property
    rw [← e]
    exact (norm_snd_le _).trans hx
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (g i).le_of_opNorm_le ?_ y
    rw [he i]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun z hz =>
      (norm_le_pi_norm (A z) i).trans (hm ?_)
    simpa using hz.le
  · intro u
    exact funext fun i => hg i ⟨_, (LinearMap.mem_graph_iff _ _).mpr rfl⟩

end RealHB

section HB
variable [Scale]
open Module

variable {E F : Type} {E₀ F₀ : RepresentativeSequence Type} {n : RepresentativeSequence ℕ}
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [Model E E₀]
  [NormedAddCommGroup F] [NormedSpace 𝓡 F] [Model F F₀]
  [∀ i, NormedAddCommGroup (E₀ i)] [∀ i, NormedSpace ℝ (E₀ i)]
  [∀ i, NormedAddCommGroup (F₀ i)] [∀ i, NormedSpace ℝ (F₀ i)]
  [∀ i, FiniteDimensional ℝ (E₀ i)] [∀ i, FiniteDimensional ℝ (F₀ i)]
  [ModelNorm E E₀] [ModelNorm F F₀]

/-- Extend on representatives. Witness descends so the bound here really
is on the asymptotic operator norm. -/
private lemma col_graph {s : E →L[𝓡] F} {t : E →L[𝓡] Box n} {a : ℝ}
    (hdim : PolyGrowth (fun i => (finrank ℝ (E₀ i) : ℝ)))
      (hs : NearlyInternal s) (ht : NearlyInternal t)
    (h : ∀ v, ‖v‖ ≤ 1 → ‖s v‖ ≤ 1 → ‖t v‖ ≤ exp a) :
    ∃ p : E × F →L[𝓡] Box n, NearlyInternal p ∧ ‖p‖ ≤ exp a ∧ ∀ v, p (v, s v) = t v := by
  obtain ⟨S, hS⟩ := hs.exists_linear_rep hdim
  obtain ⟨T, hT⟩ := ht.exists_linear_rep hdim
  choose v P hv hw hP he using fun i => real_graph (S i) (T i)
  have h0 : v ≼ scalePower 0 := Growth.of_le (holds_of_all fun i => by simpa using hv i)
  obtain ⟨x, hx⟩ := (poly_iff_represents (X := E)).mp ⟨_, h0⟩
  have ht' : ‖t x‖ ≤ exp a := by
    apply h <;> rw [← Real.exp_zero]
    · exact hx.norm_le_exp_iff.mpr h0
    · exact (hS trivial hx).norm_le_exp_iff.mpr
        (Growth.of_le (holds_of_all fun i => by simpa using hw i))
  have hp : P ≼ scalePower a := ((hT trivial hx).norm_le_exp_iff.mp ht').mono (holds_of_all hP)
  obtain ⟨p, r⟩ := exists_CLM_repOn (X := E × F) (Y := Box n) ⟨_, hp⟩
  refine ⟨p, ⟨_, r⟩, (norm_CLM_repOn r).mpr hp, fun u => ?_⟩
  obtain ⟨w, hu⟩ := exists_represents u
  have h1 := r trivial (hu.prod (hS trivial hu))
  simp only [he] at h1
  exact h1.eq (hT trivial hu)

/-- Recovery from weak observations (finite window factorization). -/
lemma recover {s : E →L[𝓡] F} {t : E →L[𝓡] Box n} {D a : ℝ}
    (hdim : PolyGrowth (fun i => (finrank ℝ (E₀ i) : ℝ)))
      (hs : NearlyInternal s) (ht : NearlyInternal t)
    (h : ∀ v, ‖v‖ ≤ 1 → ‖s v‖ ≤ exp (-D) → ‖t v‖ ≤ exp a) :
    ∃ m : F →L[𝓡] Box n, NearlyInternal m ∧ ‖m‖ ≤ exp (a + D) ∧ ‖m.comp s - t‖ ≤ exp a := by
  -- Extend the extraction target t(v) from the graph of the scaled reading S(v).
  let c := cpowN D
  let S := c • s
  have hS : NearlyInternal S := (NearlyInternalOn.const c).smul hs
  have hh (v) (hv : ‖v‖ ≤ 1) (hw : ‖S v‖ ≤ 1) : ‖t v‖ ≤ exp a := by
    refine h v hv ?_
    rw [Real.exp_neg, ← one_div, le_div_iff₀' (Real.exp_pos _)]
    simpa [S, c, norm_smul] using hw
  obtain ⟨p, r, hp, e⟩ := col_graph hdim hS ht hh
  -- Evaluate the extension on the scaled reading alone.
  let m := p.comp ((0 : F →L[𝓡] E).prod (c • ContinuousLinearMap.id 𝓡 F))
  refine ⟨m, r.after ((NearlyInternalOn.const 0).prod
    ((NearlyInternalOn.const c).smul NearlyInternalOn.id)), ?_, ?_⟩
  · refine op_le fun {y b} hy => ?_
    rw [add_assoc]
    change ‖p (0, cpowN D • y)‖ ≤ _
    refine image_le hp (max_le (by simp [Real.exp_nonneg]) ?_)
    simp only [norm_smul, norm_cpowN, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le
  · refine op_le fun {v b} hv => ?_
    change ‖p (0, S v) - t v‖ ≤ _
    rw [← e, ← map_sub, Prod.mk_sub_mk, sub_self, zero_sub]
    exact image_le hp (max_le (by simpa) (by simp [Real.exp_nonneg]))

end HB

/-! ### Rate bookkeeping -/

namespace Params

variable (g : Params) (W : ℕ)

lemma slow_pos : 0 < g.slow W := by
  unfold slow
  have := g.rate_pos W
  have := g.η_pos
  positivity

def mid : Rate := ⟨g.slow W, (g.slow_pos W).le⟩

lemma mid_le : (g.mid W).s ≤ (g.fast W).s / 2 := min_le_left ..

lemma mid_fast : (g.mid W).s ≤ (g.fast W).s := (g.mid_le W).trans (half_le_self (g.fast W).nn)

/-- Decay from the tail after changing rate. -/
private lemma tail {x y K : ℝ} {n : ℕ} (hx : 0 < x) (hy : y ≤ x / 2)
    (hn : K / x ≤ n) : (y - x) * (n + 1) ≤ -(K / 2) := by
  calc
    _ ≤ (x / 2 - x) * (n + 1) := by gcongr
    _ ≤ _ := by linarith only [(div_le_iff₀ hx).mp hn, hx]

lemma recovery_tail : g.D + 2 * g.B +
    ((g.mid W).s - (g.fast W).s) * (g.horizon W + 1) < 0 := by
  have hn : 100 * g.D / (g.fast W).s ≤ g.horizon W := Nat.le_ceil _
  have hx : 0 < (g.fast W).s := g.rate_pos W
  linarith only [tail hx (g.mid_le W) hn, g.D_pos, g.D_ge]

lemma recovery_head : -g.η + (g.mid W).s * g.horizon W < 0 := by
  have hy : (g.mid W).s ≤ g.η / (4 * (g.horizon W + 1)) := min_le_right ..
  rw [le_div_iff₀ (by positivity)] at hy
  linarith only [hy, g.η_pos, (g.mid W).nn]

/-- Final rate. -/
def last : Rate := ⟨(g.mid W).s / 2, div_nonneg (g.mid W).nn (by norm_num)⟩

lemma last_mid : (g.last W).s ≤ (g.mid W).s := half_le_self (g.mid W).nn
lemma last_fast : (g.last W).s ≤ (g.fast W).s := (g.last_mid W).trans (g.mid_fast W)

lemma depth_tail :
    ((g.last W).s - (g.mid W).s) * (g.depth W + 1) ≤ -(500 * g.D) := by
  rw [show 500 * g.D = 1000 * g.D / 2 by ring]
  exact tail (x := (g.mid W).s) (g.slow_pos W) le_rfl (Nat.le_ceil _)

end Params

/-! ### Application to the delayed controller -/

variable [Scale] {S : Setup} {g : Params} {P : Plant S} {T : Sensor S}

/-- Reconstruction error in weighted clamp. -/
def Plant.err (P : Plant S) (T : Sensor S) (m : S.Y →L[𝓡] S.X) : CausalAutonomousOperators S.V S.X :=
  lift m ∘ᴴ (P.Y T).past - P.X

/-- Recovered map specification. -/
structure Estimate (g : Params) (P : Plant S) (T : Sensor S)
    (m : S.Y →L[𝓡] S.X) : Prop where
  ni : NearlyInternal m
  bound : ‖m‖ ≤ exp g.D
  err : ∃ a < 0, (P.err T m).Cost (g.mid S.W) a

private lemma dim_win (S : Setup) (d : ℕ) :
    PolyGrowth (fun i => (Module.finrank ℝ
      (Win ((Fin (S.nx i) → ℝ) × (Fin (S.nu i) → ℝ)) d) : ℝ)) := by
  simp [Win, Module.finrank_pi_fintype, Module.finrank_prod]
  exact (PolyGrowth.const (d + 1 : ℝ)).mul (S.nx_poly.add S.nu_poly)

lemma Open.estimate (h : Open g P T) (ho : Observe g P T) : ∃ m, Estimate g P T m := by
  let d := g.horizon S.W
  obtain ⟨c⟩ := h.clamp
  obtain ⟨m, r, b, w⟩ := recover (hdim := dim_win S d)
    (h.regular_Y.past.window d) (c.regular_X.window d) (c.observe_iff.mp ho)
  have b' : ‖m‖ ≤ exp g.D :=
    b.trans (Real.exp_le_exp.mpr (by linarith only [g.η_pos]))
  -- Small on the window, controlled globally; combine at a slower rate.
  have hw : ‖(P.err T m).window d‖ ≤ exp (-g.η) := by
    rwa [Plant.err, window_sub, window_lift_comp]
  have hc : (P.err T m).Cost (g.fast S.W) (g.D + 2 * g.B) :=
    ((cost_lift b').comp h.cost_Y.past).sub
      (c.cost_X.mono (le_add_of_nonneg_left g.D_pos.le))
  exact ⟨m, r, b', _, max_lt (g.recovery_tail _) (g.recovery_head _),
    hc.of_window (g.mid_fast _) hw⟩

end StableCascade.DelayedFeedback

end

end OAI.MathematicalPhysics.NavierStokes
