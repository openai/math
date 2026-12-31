module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve.Hessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.CutHelpers
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve

/-!
# Cap operators and smoothing

We use a cap-preserving buffer provided on local Sobolev spaces,
transferred to the weighted H spaces by interpolation. Power the
high-pass error to get any fixed number of moments. Also transfer the
cap parametrix.

Also the mollification, separation and normalization steps for the
linear pressure argument, with their joint tests. `Pressure.play`
is an internal weak separation + compactness argument; `Failure`
is a normalized witness when pressure fails (`Failure.obtain_of_not`).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Auction
  SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Render hiding Slow
open SmoothBranching.Cyl SmoothBranching.Rig.Spaces SmoothBranching.Rig.Zoom SmoothBranching.Ultra Filter Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped Quick

/-! ## Internal mollification -/

namespace Buff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation:max "ℍ " s:max => loc (n := 4) (Micro.sob s)

lemma valid (s : ℝ) : ((ℍ s : Gauge (V 4 → E))).Valid := by
  have h : (ℍ s : Gauge (V 4 → E)) = cyl (fun _ => Micro.torGauge (Micro.sob s)) := by
    ext u a
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [h]; exact cyl_valid (fun _ => Micro.torGauge_valid _)

variable [FiniteDimensional ℝ E]

section
variable [z₀ : Zoom] [Depth] [Early] [Slow] [CylAPI]

include z₀ in
lemma inbound {s : ℝ} {n : ℕ} (h : s < n) :
    Drop (cd n) (ℍ s : Gauge (V 4 → E)) :=
  ev_const.mp <| ev_drop' (.of_forall cd_valid) (.of_forall (valid _))
    fun _ _ hu =>
      let K : SpaceKit subp E := spaces le_rfl
      K.h_loc (K.cd_h hu) h

include z₀ in
lemma outbound {s : ℝ} {n : ℕ} (h : n + 2 < s) :
    Drop (ℍ s : Gauge (V 4 → E)) (cd n) :=
  ev_const.mp <| ev_drop' (.of_forall (valid _)) (.of_forall cd_valid)
    fun _ _ hu =>
      let K : SpaceKit subp E := spaces le_rfl
      K.h_cd (K.loc_h hu) h

end

/-- A fixed selection depending only on the cap. -/
def lowMap (α : ℝ) : ℝ → ((V 4 → E) →ₗ[ℝ] V 4 → E) :=
  Classical.epsilon (Cap.Buffer α)

def pump (α : ℝ) : VField →ₗ[ℝ] Tensor :=
  Classical.epsilon (Cap.Pipe α)

variable [Cap.HighAPI] {α : ℝ} (ha : IsCut α)
include ha

lemma buffer : Cap.Buffer α (lowMap (E := E) α) :=
  Classical.epsilon_spec (Cap.HighAPI.buffer_cut E ha)

lemma pipe : Cap.Pipe α (pump α) :=
  Classical.epsilon_spec (Cap.HighAPI.pipe_cut ha)

variable {p : ℕ} {z : Circle}

def low (α R : ℝ) (f : V 4 → E) := lowMap (E := E) α R f

lemma twists {u : Fin 2 → V 4 → E} (ht : Twists p z u) (R : ℝ) :
    Twists p z (fun i => low α R (u i)) :=
  ht.map (lowMap α R) (fun _ => ((buffer ha).scroll_eq ..).symm)

lemma echo {f : V 4 → E} (he : Echo p f) (R : ℝ) : Echo p (low α R f) :=
  congrFun (((buffer ha).scroll_eq R p f).symm.trans (congrArg (low α R) (funext he)))

lemma pump_twists {u : Fin 2 → VField} (ht : Twists p z u) :
    Twists p z (fun i => pump α (u i)) :=
  ht.map _ (fun _ => ((pipe ha).scroll_eq ..).symm)

lemma cap {f : V 4 → E} (hf : (cd 0).mem f) (h : Cap α f) (R : ℝ) : Cap α (low α R f) :=
  (buffer ha).cap (regular hf) h

variable [z₀ : Zoom] [Depth] [Early] [Slow] [CylAPI]

include z₀

lemma polished {R : ℝ} (hR : 1 ≤ R) {f : V 4 → E} (hf : (cd 0).mem f) :
    Polished (low α R f) := by
  intro n
  apply (outbound (show (n : ℝ)+2 < n+3 by linarith)).mem
  obtain ⟨_, hf⟩ := (inbound (by norm_num : (-1 : ℝ) < (0:ℕ))).mem hf
  obtain ⟨_, _, h⟩ := (buffer (E := E) ha).bound (-1) (n+3) (by linarith)
  exact ⟨_, (h R hR).2 hf⟩

lemma pump_polished {f : VField} (hf : Polished f) : Polished (pump α f) := by
  intro n
  apply (outbound (show (n : ℝ)+2 < n+2+1 by linarith)).mem
  obtain ⟨_, hf⟩ := (inbound (by push_cast; linarith : (n:ℝ)+2 < ((n+3:ℕ):ℝ))).mem (hf _)
  obtain ⟨_, h⟩ := (pipe ha).bound (n+2)
  exact ⟨_, h.2 hf⟩

lemma tends {n : ℕ} {f : V 4 → E} (hf : (cd (n+5)).mem f) :
    GTends (cd n) (fun R => low α R f) atTop f := by
  refine ⟨cd_mem_lower (by omega) hf, (outbound (s := n+3) (by linarith)).tendsto ?_⟩
  obtain ⟨A, hf⟩ := (inbound (by push_cast; linarith : (n:ℝ)+4 < ((n+5:ℕ):ℝ))).mem hf
  obtain ⟨C, _, h⟩ := (buffer (E := E) ha).err (n+4) (n+3) (by linarith) (by linarith)
  intro ε he
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (C*A/ε)] with R hR hl
  rw [← neg_sub]
  refine (valid _).mono ((valid _).neg ((h R hR).2 hf)) ?_
  rw [show (n : ℝ)+3-(n+4) = -1 by ring, Real.rpow_neg_one]
  have := (div_le_iff₀ he).mp hl
  have hpos := one_pos.trans_le hR
  field_simp
  linarith

/-- High-pass error after a number of steps. -/
def high (α R : ℝ) (m : ℕ) (f : V 4 → E) : V 4 → E :=
  (fun g => g - low α R g)^[m] f

/-- Repeated low-pass smoother. -/
def cut (α R : ℝ) (m : ℕ) (f : V 4 → E) := f - high α R m f

omit ha z₀ [Depth] [Early] [Slow] [CylAPI] [Cap.HighAPI] [FiniteDimensional ℝ E] in
lemma high_succ (α R : ℝ) (m : ℕ) (f : V 4 → E) :
    high α R (m+1) f = high α R m f - low α R (high α R m f) :=
  Function.iterate_succ_apply' _ _ _

omit ha z₀ [Depth] [Early] [Slow] [CylAPI] [Cap.HighAPI] [FiniteDimensional ℝ E] in
lemma cut_succ (α R : ℝ) (m : ℕ) (f : V 4 → E) :
    cut α R (m+1) f = cut α R m f + low α R (high α R m f) := by
  unfold cut
  rw [high_succ, sub_sub_eq_add_sub, add_sub_right_comm]

lemma cut_properties {R : ℝ} (hR : 1 ≤ R) (m : ℕ) {f : V 4 → E}
    (hf : (cd 0).mem f) (he : Echo p f) :
    Polished (cut α R m f) ∧ Echo p (cut α R m f) ∧ (Cap α f → Cap α (cut α R m f)) := by
  induction m with
  | zero =>
    change Polished (f - f) ∧ Echo p (f - f) ∧ (Cap α f → Cap α (f - f))
    rw [sub_self]; exact ⟨.zero, fun _ => rfl, fun _ => .zero⟩
  | succ m ih =>
    rw [cut_succ, show high α R m f = f - cut α R m f from (sub_sub_cancel ..).symm]
    have hh := cd_valid.sub_mem hf (ih.1 0)
    have hs := echo ha (show Echo p (f - cut α R m f) from
      fun x => congrArg₂ (· - ·) (he x) (ih.2.1 x)) R
    exact ⟨ih.1.add (polished ha hR hh), fun x => congrArg₂ (· + ·) (ih.2.1 x) (hs x),
      fun c => (ih.2.2 c).add (cap ha hh (c.sub (ih.2.2 c)) _)⟩

end Buff

/-! ## Weighted costs -/

structure Rim (α : Hy ℝ) : Prop where
  std : Std 2 α
  ok : Ev (IsCut α)

namespace Rim

open Buff

section

variable [Zoom] [Depth] [Early] [Slow] [Cap.HighAPI] [CylAPI]
  {α : Hy ℝ} (ha : Rim α) {s t : ℝ} {w : Hy (ℝ → ℝ)} (hw : Moderate w) {A : Hy ℝ}

local notation:max "ℍ " s:max => loc (n := 4) (Micro.sob s)

include ha hw

lemma pump_cost {f : Hy VField} (hf : f ≲g[poly, H s w] A) :
    pump α f ≲g[poly, H (s+1) w] A := by
  have h : ⇑(pump α) ≲g[poly, (H s w).op (H (s+1) w)] 1 := by
    refine (spaces subp_poly).interpolate hw _ fun d => ?_
    rw [add_right_comm s 1 d]
    have hc : Std 2 (fun C => (ℍ (s+d)).op (ℍ (s+d+1)) (pump α) C) := by ustd [ha.std]
    obtain ⟨C, hc, he⟩ := hc.ev_exists.mp (ha.ok.mono fun a => (pipe a).bound (s+d))
    exact ⟨_, he, hc.level_bound.mono (mac_subp.trans subp_poly)⟩
  simpa only [one_mul] using h.apply hf

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Hy ℝ} (hR : Ev (1 ≤ R)) {f : Hy (V 4 → E)}

include hR

omit [Cap.HighAPI] in
private lemma both (L : ℝ → ℝ → (V 4 → E) →ₗ[ℝ] V 4 → E)
    (Hloc : ∀ β : ℝ, IsCut β → ∀ d : ℝ, ∃ C > 0, ∀ r ≥ 1,
      (ℍ (s+d)).op (ℍ (t+d)) (L β r) (C * r ^ ((t+d)-(s+d))))
    (hf : f ≲g[poly, H s w] A) :
    L α R f ≲g[poly, H t w] R^(t-s)*A := by
  have h : ⇑(L α R) ≲g[poly, (H s w).op (H t w)] R^(t-s) := by
    refine (spaces subp_poly).interpolate hw _ fun d => ?_
    have hc : Std 2 (fun C => 0 < C ∧ ∀ r ≥ 1,
      (ℍ (s+d)).op (ℍ (t+d)) (L α r) (C * r ^ ((t+d)-(s+d)))) := by ustd [ha.std]
    obtain ⟨C, hc, he⟩ := hc.ev_exists.mp (ha.ok.mono fun a => Hloc α a d)
    rw [add_sub_add_right_eq_sub] at he
    exact ⟨C * R^(t-s), filter_all _ => (¡he).2 R ¡hR,
      by ugrow [hc.level_bound.mono (mac_subp.trans subp_poly)]⟩
  exact h.apply hf

lemma low_cost (hst : s ≤ t) (hf : f ≲g[poly, H s w] A) :
    low α R f ≲g[poly, H t w] R^(t-s)*A :=
  ha.both hw hR lowMap (fun _ h d => (buffer h).bound _ _ (by linarith)) hf

lemma err_cost (hts : t ≤ s) (hst : s ≤ t+1) (hf : f ≲g[poly, H s w] A) :
    f - low α R f ≲g[poly, H t w] R^(t-s)*A :=
  ha.both hw hR (fun β r => LinearMap.id - lowMap β r)
    (fun _ h d => (buffer h).err _ _ (by linarith) (by linarith)) hf

lemma high_cost (m : ℕ) (hts : t ≤ s) (hst : s ≤ t + m) (hf : f ≲g[poly, H s w] A) :
    high α R m f ≲g[poly, H t w] R^(t-s)*A := by
  induction m generalizing t with
  | zero =>
    norm_num at hst
    rw [hts.antisymm hst]
    simp only [sub_self, Real.rpow_zero, one_mul]; exact hf
  | succ m ih =>
    let u := min (t+1) s
    have h : s ≤ u + m := by unfold u; push_cast at *; cases min_cases (t+1) s <;> linarith
    exact ((ha.err_cost hw hR (le_min (by linarith) hts) (min_le_left ..)
        (ih (min_le_right ..) h)).congr (.of_forall (high_succ ..).symm)).trans
      (by aprice [hR])

lemma cut_cost (m : ℕ) (hst : s ≤ t) (hf : f ≲g[poly, H s w] A) :
    cut α R m f ≲g[poly, H t w] R^(t-s)*A := by
  induction m with
  | zero =>
    change f - f ≲g[poly, H t w] _
    simp only [sub_self]; exact h_ok.zero
  | succ m ih =>
    have e := ha.high_cost hw hR m le_rfl (by linarith) hf
    simp only [sub_self, Real.rpow_zero, one_mul] at e
    exact (h_ok.add ih (ha.low_cost hw hR hst e)).congr (.of_forall (cut_succ ..).symm)

end

end Rim

/-- A weight trade with a moment chosen for each frequency. -/
def Toll [Zoom] (moments : Set ℝ) (R : Hy ℝ) (w v : Hy (ℝ → ℝ)) (C : Hy ℝ) : Prop :=
  ∀ k : Hy ℝ, Ev (1 ≤ k) → ∃ e ∈ moments, v k ≲[poly] C * (k/R)^e * w k

namespace Toll

section

open Buff

variable [Zoom] {v w : Hy (ℝ → ℝ)} {R C A : Hy ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℝ} {f : Hy (V 4 → E)}

private lemma collect {S : Set ℝ} (hs : 0 ∈ S) (hr : Ev (1 ≤ R))
    (ht : Toll S R w v C)
    (h : ∀ e ∈ S, f ≲g[poly, H (s+e) w] R^((s+e)-s)*A) :
    f ≲g[poly, H s v] C*A := by
  obtain ⟨hf, hf'⟩ := h_iff.mp (h _ hs)
  refine h_iff.mpr ⟨hf, fun j => ?_⟩
  obtain ⟨hp,hc,_⟩ := yt_iff.mp (hf' j)
  refine yt_iff.mpr ⟨hp,hc,?_⟩
  intro k m z hz
  have hk := hz.mono Atom.k1
  obtain ⟨e,he,hw⟩ := ht k hk
  have hw' := (yt_iff.mp ((h _ he).hSpot j)).2.2 hz
  aprice [hk,hr,hw,hw']

lemma cheaper (ht : Toll (Ici 0) R w v C) (hr : Ev (1 ≤ R))
    (k : Hy ℝ) (hk : Ev (1 ≤ k)) (hle : Ev (k ≤ R)) :
    v k ≲[poly] C * w k := by
  obtain ⟨e,he,h⟩ := ht k hk
  refine h.trans ?_
  have he : 0 ≤ e := he
  aprice [hk,hr,hle,he]

lemma dearer {d : ℝ} (ht : Toll (Icc d 0) R w v C) (hr : Ev (1 ≤ R))
    (k : Hy ℝ) (hle : Ev (R ≤ k)) :
    v k ≲[poly] C * w k := by
  have hk : Ev (1 ≤ k) := filter_all _ => (¡hr).trans ¡hle
  obtain ⟨e,he,h⟩ := ht k hk
  have he : e ≤ 0 := he.2
  refine h.trans ?_
  aprice [hk,hr,hle,he]

variable [Depth] [Early] [Slow] [Cap.HighAPI] [CylAPI] [FiniteDimensional ℝ E] {α : Hy ℝ}

lemma smooth (ht : Toll (Ici 0) R w v C) (ha : Rim α) (hw : Moderate w)
    (hr : Ev (1 ≤ R)) (m : ℕ) (hf : f ≲g[poly, H s w] A) :
    cut α R m f ≲g[poly, H s v] C*A :=
  collect le_rfl hr ht fun _ he =>
    ha.cut_cost hw hr m (le_add_of_nonneg_right he) hf

lemma error {m : ℕ} (ht : Toll (Icc (-(m:ℝ)) 0) R w v C) (ha : Rim α)
    (hw : Moderate w) (hr : Ev (1 ≤ R)) (hf : f ≲g[poly, H s w] A) :
    f - cut α R m f ≲g[poly, H s v] C*A := by
  simp only [Buff.cut, sub_sub_cancel]
  exact collect (S := Icc (-(m:ℝ)) 0) ⟨by linarith, le_rfl⟩ hr ht fun _ he =>
    ha.high_cost hw hr m (add_le_of_nonpos_right he.2) (by linarith only [he.1]) hf

end
end Toll

/-! ## Two-strength smoothing of the joint system -/

section

open Buff

def BudgetPair [Zoom] (m : ℕ) (R : Hy ℝ) (w v u : Hy (ℝ → ℝ)) (C D : Hy ℝ) : Prop :=
  Moderate w ∧ Moderate v ∧ Moderate u ∧ Ev (1 ≤ R) ∧
    Toll (Ici 0) R w v C ∧ Toll (Icc (-(m:ℝ)) 0) R w u D

variable [CylAPI]

private lemma smooth_tensor {R : ℝ} {p : ℕ} (hp : 0 < p) (hr : 1 ≤ R)
    {f : Tensor} (hf : (cd 0).mem f) (he : Loops p f) :
    Polished (cylLow R f) ∧ Loops p (cylLow R f) := by
  have he' := cylLow_echo R (u := f) (congrFun he)
  have h := cylLow_smooth hr (regular hf)
  exact ⟨fun _ => he'.cd_mem hp (h.of_le (WithTop.coe_le_coe.mpr le_top)), funext he'⟩

variable [Zoom] [Depth] [Early] [Slow] [Cap.HighAPI]
  {m : ℕ} {R C D A α : Hy ℝ} {w v u : Hy (ℝ → ℝ)} (h : BudgetPair m R w v u C D)
  {g : Hy Tensor} (hg : GoodMetric (met g)) (ha : Rim α) {p : Hy ℕ} (hp : Ev (0 < p))

include h hg ha hp

lemma BudgetPair.pack {x : Hy Pack} (hc : Slick x)
    (he : Ev (Loops p x)) (hs : Ev (Cap α x.2.1))
    (hx : x ≲g[poly, controlG g w] A) :
    ∃ y : Hy Pack, Ev (Polished y ∧ Loops p y ∧ Cap α y.2.1) ∧
      y ≲g[poly, controlG g v] C*A ∧ x - y ≲g[poly, controlG g u] D*A := by
  obtain ⟨hw,hv,hu,hr,hl,hh⟩ := h
  obtain ⟨hf,h₁,h₂⟩ := control_iff.mp hx
  refine ⟨(cylLow R x.1, Buff.cut α R m x.2.1, Buff.cut α R m x.2.2), ?_, control_iff.mpr
    ⟨((spaces subp_poly).x_smooth hg hw hv).low hf hr (hl.cheaper hr),
      hl.smooth ha hw hr m h₁, hl.smooth ha hw hr m h₂⟩, control_iff.mpr
    ⟨((spaces subp_poly).x_smooth hg hw hu).high hf hr (hh.dearer hr),
      hh.error ha hw hr h₁, hh.error ha hw hr h₂⟩⟩
  filter_upwards [hp,hr,ha.ok,hc 0,he,hs] with _ hp hr ha hc he hs
  obtain ⟨a,b⟩ := smooth_tensor hp hr (mem_fst hc) he.fst
  obtain ⟨a₁,b₁,h₁⟩ :=
    cut_properties ha hr m (mem_fst (mem_snd hc)) (congrFun he.snd.fst)
  obtain ⟨a₂,b₂,_⟩ :=
    cut_properties ha hr m (mem_snd (mem_snd hc)) (congrFun he.snd.snd)
  exact ⟨a.prod (a₁.prod a₂), b.prod (.prod (funext b₁) (funext b₂)), h₁ hs⟩

lemma BudgetPair.force {x : Hy Force} (hc : Slick x)
    (he : Ev (Loops p x)) (hs : Ev (Cap α x.2))
    (hx : x ≲g[poly, forceG g w] A) :
    ∃ y : Hy Force, Ev (Polished y ∧ Loops p y ∧ Cap α y.2) ∧
      y ≲g[poly, forceG g v] C*A ∧ x - y ≲g[poly, forceG g u] D*A := by
  obtain ⟨hw,hv,hu,hr,hl,hh⟩ := h
  obtain ⟨hf,h₁⟩ := force_iff.mp hx
  refine ⟨(cylLow R x.1, Buff.cut α R m x.2), ?_, force_iff.mpr
    ⟨((spaces subp_poly).y_smooth hg hw hv).low hf hr (hl.cheaper hr),
      hl.smooth ha hw hr m h₁⟩, force_iff.mpr
    ⟨((spaces subp_poly).y_smooth hg hw hu).high hf hr (hh.dearer hr),
      hh.error ha hw hr h₁⟩⟩
  filter_upwards [hp,hr,ha.ok,hc 0,he,hs] with _ hp hr ha hc he hs
  obtain ⟨a,b⟩ := smooth_tensor hp hr (mem_fst hc) he.fst
  obtain ⟨a₁,b₁,h₁⟩ := cut_properties ha hr m (mem_snd hc) (congrFun he.snd)
  exact ⟨a.prod a₁, b.prod (funext b₁), h₁ hs⟩

end

private lemma cross {B : Budget} {z a b c d : Hy ℝ}
    (h : a ≲[B] c) (h' : b ≲[B] z*d) : a*b ≲[B] z*(c*d) := by
  simpa only [mul_left_comm] using h.mul h'

private lemma hinge {B : Budget} (m : ℕ) {p x y t : Hy ℝ}
    (hp : Ev (0 < p))
    (hx : Ev (0 < x)) (hy : Ev (0 < y)) (ht : Ev (0 < t))
    (a : x ≲[B] y) (b : x ≲[B] 1+p) (c : p ≲[B] t*y) :
    (∃ e ≥ (0:ℝ), x^((m:ℝ)+200) ≲[B] p^e * y^(m:ℝ)) ∧
    (∃ e ∈ Icc (-(m:ℝ)) 0, x^(m:ℝ) ≲[B] t^(m:ℝ) * p^e * y^(m:ℝ)) := by
  rcases ev_or.mp (.of_forall (le_total p 1)) with l|l
  · have d : x ≲[B] 1 := by ugrow [hp,l,b]
    refine ⟨⟨0, le_rfl, ?_⟩, ⟨-m, ⟨le_rfl, by linarith⟩, ?_⟩⟩
    · simp only [Real.rpow_zero, one_mul]
      have dd : x^((m:ℝ)+200) ≲[B] x^(m:ℝ) := by aprice [hx,d]
      exact dd.trans (by aprice [hx,hy,a])
    · aprice [hx,hy,hp,ht,d,c]
  · have d : x ≲[B] p := by ugrow [hp,l,b]
    refine ⟨⟨200, by norm_num, ?_⟩, ⟨0, ⟨by linarith, le_rfl⟩, ?_⟩⟩
    · aprice [hx,hy,hp,d,a]
    · aprice [hx,hy,hp,ht,d,c]

/-- The smoothing trade used in the iteration. Base index J+200,
tail index m. To obtain the trial regularity we solve after reducing J+200
to J and increasing m correspondingly. -/
lemma budget_iteration [Zoom] [Depth] [Early] [Slow]
    {n N : Hy ℝ} (hn : Ev (1 ≤ n)) (hle : Ev (n ≤ N))
    {J m : ℕ} {i j : ℝ} (h : j ≤ 200 + i) :
    BudgetPair m (N/r)
      (wt r n (J+200:ℕ) m i)
      (wt r N J (m+200:ℕ) j)
      (wt r N (J+200:ℕ) m i)
      1 ((n/N)^(m:ℝ)) := by
  have hN : Ev (1 ≤ N) := filter_all _ => (¡hn).trans ¡hle
  have aux (k : Hy ℝ) (hk : Ev (1 ≤ k)) :=
    hinge (B := poly) m (p := k/(N/r)) (x := 1 + r/N*k) (y := 1 + r/n*k) (t := n/N)
      (by filter_upwards [hk,hN,r_pos]; intros; positivity)
      (by filter_upwards [hk,hN,r_pos]; intros; positivity)
      (by filter_upwards [hk,hn,r_pos]; intros; positivity)
      (by filter_upwards [hn,hN]; intros; positivity)
      (by ugrow [hk,r_pos,hn,hle,hN])
      (by ugrow [hk,r_pos,hN])
      (by ugrow [hk,r_pos,hn,hN])
  refine ⟨moderate_wt hn .., moderate_wt hN .., moderate_wt hN ..,
    filter_all _ => (one_le_div ¡r_pos).mpr ((¡r_lt).le.trans ¡hN), ?_, ?_⟩
  · intro k hk
    obtain ⟨e,he,hb⟩ := (aux k hk).1
    refine ⟨e,he,?_⟩
    unfold wt
    push_cast
    simp only [one_mul]
    exact cross (loses_tw (by linarith) k hk) hb
  · intro k hk
    obtain ⟨e,he,hb⟩ := (aux k hk).2
    exact ⟨e, he, cross (.refl _) hb⟩

/-- Comparing the new invariant weight to the solving weight. -/
lemma solve_iteration [Zoom] [Depth] [Early]
    {N : Hy ℝ} (hN : Ev (1 ≤ N)) (J m : ℕ) (k : Hy ℝ) (hk : Ev (1 ≤ k)) :
    wt r N (J+200:ℕ) m 0 k ≲[poly] N^(200:ℝ) * wt r N J (m+200:ℕ) 0 k := by
  unfold wt
  push_cast
  simp only [add_zero, tw]
  have hr := r_pos
  have x : Ev (0 < tau r k) := by
    unfold tau; filter_upwards [hk,hr]; intros; positivity
  have y : Ev (0 < tau (r/N) k) := by
    unfold tau; filter_upwards [hk,hr,hN]; intros; positivity
  have c : tau r k ≲[poly] N*tau (r/N) k := by unfold tau; ugrow [hk,hr,hN]
  aprice [x,y,hN,c]

/-! ## Uses for pressure -/

namespace Rim

open Buff

variable [Zoom] [Early]

private lemma interval {M : Hy ℝ} (hp : Ev (0 < M)) (hm : 1 ≺[poly] M) :
    ∃ R : Hy ℝ, Ev (1 ≤ R) ∧ 1 ≺[poly] R ∧ ∀ s : ℝ, Ev (R^s ≤ M) := by
  let p : Hy (ℕ → ℝ → Prop) := fun n R => b⁻¹^n ≤ R ∧ R^n ≤ M
  have h (n : ℕ) : Ev (∃ R, ∀ k ≤ n, p k R) := by
    filter_upwards [hp,b_huge.one_lt,b_huge.strict_poly_iff.mp hm _ (.const ((n*n:ℕ):ℝ))]
      with _ hp hb h
    rw [abs_one,mul_one,abs_of_pos hp,Real.rpow_natCast,pow_mul] at h
    exact ⟨_, fun k hk => ⟨pow_le_pow_right₀ hb.le hk,
      (pow_le_pow_right₀ (one_le_pow₀ hb.le) hk).trans h.le⟩⟩
  obtain ⟨R,h⟩ := sat p h
  have hr : Ev (1 ≤ R) := (h 0).mono fun e => by simpa only [pow_zero] using e.1
  refine ⟨R, hr, b_huge.strict_poly_iff.mpr fun d hd => ?_, fun s => ?_⟩
  · obtain ⟨a, hd⟩ := std_zero_iff.mp hd
    obtain ⟨n, hn⟩ := exists_nat_gt a
    filter_upwards [hd,b_huge.one_lt,h n] with _ hd hb h
    rw [hd, abs_one,mul_one]
    exact (Real.rpow_lt_rpow_of_exponent_lt hb hn).trans_le
      ((Real.rpow_natCast ..).le.trans (h.1.trans (le_abs_self _)))
  · obtain ⟨n,hn⟩ := exists_nat_gt s
    filter_upwards [hr,h n] with _ hr h
    exact (Real.rpow_le_rpow_of_exponent_le hr hn.le).trans
      ((Real.rpow_natCast ..).le.trans h.2)

variable [Depth] [Slow] {q : Key}

omit [Slow] in
lemma basic {i : ℝ} (hi : -500 ≤ i) : Loses poly 1 (q.w i) := by
  intro k hk
  simpa only [Pi.one_apply,tw,Real.rpow_zero] using
    q.low' (B := poly) (by norm_num : (0 : ℝ) ≤ 400) hi k hk

lemma vectorCompare (k : Hy ℝ) (hk : Ev (1 ≤ k)) :
    k^(-3/2:ℝ)*q.w 4.8 k ≲[poly] k^(-0.7:ℝ)*q.w 4 k := by
  have e := q.twist k hk 4.8 4
  unfold tw tau at e
  ugrow [hk,r_pos,r_lt,e]

variable [CylAPI] [Cap.HighAPI] {α : Hy ℝ}

lemma vector (ha : Rim α) {M : Hy ℝ} (hp : Ev (0 < M)) (hm : 1 ≺[poly] M)
    {p : Hy ℕ} {z : Hy Circle} {f : Hy (Fin 2 → VField)}
    (ht : Ev (Twists p z f)) (hc : Slick f) (hs : Ev (∀ i, Cap α (f i)))
    (hf : ∀ i : Fin 2, f i ≲g[poly, H (-1/2) (q.w 4)] 1) :
    ∃ g : Hy (Fin 2 → VField), Ev (Twists p z g) ∧ Ev (Polished g) ∧
      Ev (∀ i, Cap α (g i)) ∧ (∀ n, g ≲g[poly, cd n] M) ∧
      ∃ ε : Hy ℝ, ε ≺[poly] 1 ∧ ∀ i : Fin 2,
        f i - g i ≲g[poly, H (-3/2) (q.w 4.8)] ε := by
  obtain ⟨R, hr, hr', hfit⟩ := interval hp hm
  refine ⟨fun i => Buff.low α R (f i), filter_all _ => twists ¡ha.ok ¡ht R,
    filter_all _ => .two (fun i => polished ¡ha.ok ¡hr (cd_mem_two.mp ¡(hc 0) i)),
    filter_all _ => fun i => cap ¡ha.ok (cd_mem_two.mp ¡(hc 0) i) ((¡hs) i) R, ?_,
    R^(-0.2:ℝ), by ugrow [hr',hr], ?_⟩
  · intro n
    refine cd_two_iff.mpr fun i => (spaces subp_poly).h_cd (s := n+3) ?_ (by linarith)
    refine GBound.hMono ?_ (basic (q := q) (i := 4) (by norm_num))
    refine (ha.low_cost (q.mod _) hr (by linarith) (hf i)).trans ?_
    have b := hfit (n+3-(-1/2))
    aprice [b,hr]
  · intro i
    refine GBound.hWeaken ?_ vectorCompare
    refine (ha.err_cost (q.mod _) hr (by norm_num) (by norm_num) (hf i)).trans ?_
    ugrow [hr]

omit [Depth] [Slow] [CylAPI] in
private lemma pump_fee (ha : Rim α) {s t : ℝ} {f : Hy VField} {A : Hy ℝ}
    (hf : Ev ((loc (Micro.sob 4)).mem f)) (h : f ≲g[poly, loc (Micro.sob s)] A) :
    divert 0 (pump α f) - f ≲g[poly, loc (Micro.sob t)] A := by
  have hc : Std 2 (fun C => 0 < C ∧ ∀ ⦃f : VField⦄, (loc (Micro.sob 4)).mem f →
      ∀ ⦃r⦄, loc (Micro.sob s) f r →
        loc (Micro.sob t) (divert 0 (pump α f) - f) (C*r)) := by ustd [ha.std]
  obtain ⟨C, hc, he⟩ := hc.ev_exists.mp (ha.ok.mono fun e => (pipe e).smoothing s t)
  obtain ⟨a, h, h'⟩ := h
  exact ⟨C*a, filter_all _ => (¡he).2 ¡hf ¡h, by ugrow [hc.level_bound,h',mac_subp,subp_poly]⟩

lemma pump_error (ha : Rim α) {A : Hy ℝ} {f : Hy VField} (hc : Slick f)
    (hf : f ≲g[poly, H (-3/2) (q.w 4.8)] A) (n : ℕ) :
    divert 0 (pump α f) - f ≲g[poly, cd n] A := by
  have he := (spaces subp_poly).h_loc (hf.hMono (basic (by norm_num))) (t := -2) (by norm_num)
  exact (outbound (s := n+3) (by linarith)).gbound
    (ha.pump_fee ((hc 5).mono fun e => (inbound (by norm_num)).mem e) he)

end Rim

/-! ## Separation criterion -/

/-- A separator on a product space depends on only finitely many coordinates. -/
private lemma finite_dual {ι : Type} (L : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ (s : Finset ι) (a : ι → ℝ), ∀ x, L x = ∑ i ∈ s, a i * x i := by
  classical
  have h : L ⁻¹' Iio 1 ∈ 𝓝 (0 : ι → ℝ) :=
    L.continuous.continuousAt.preimage_mem_nhds (gt_mem_nhds (by simp))
  rw [nhds_pi] at h
  obtain ⟨s,t,h₀,h⟩ := Filter.mem_pi'.mp h
  have ker (x : ι → ℝ) (hx : ∀ i ∈ s, x i = 0) : L x = 0 := by
    by_contra ne
    have h' : L ((L x)⁻¹ • x) < 1 :=
      h (fun i hi => by rw [Pi.smul_apply, hx i hi, smul_zero]; exact mem_of_mem_nhds (h₀ i))
    simp [ne] at h'
  refine ⟨s, fun i => L (Pi.single i 1), fun x => ?_⟩
  let y := ∑ i ∈ s, x i • Pi.single i (1:ℝ)
  have h : L (x - y) = 0 := by
    apply ker
    intro i hi
    simp [y, Finset.sum_apply, Pi.single_apply, hi]
  rw [map_sub, sub_eq_zero] at h
  rw [h]
  simp only [y, map_sum, map_smul, smul_eq_mul, mul_comm]

/-- Approximate satisfaction in weak pairings, from one-sided tests. -/
lemma weak_separation {T ι : Type} (D : T → (ι → ℝ))
    (hcv : Convex ℝ (range D))
    (hz : ∃ i, ∀ x, D x i = 0)
    (hl : ∀ i j a, ∃ k, ∀ x, D x k = a * D x i + D x j)
    (hp : ∀ i, ∃ x, 0 ≤ D x i) :
    ∃ l : Ultrafilter T, ∀ i, Tendsto (fun x => D x i) l (𝓝 0) := by
  classical
  have hc : (0 : ι → ℝ) ∈ closure (range D) := by
    by_contra he
    obtain ⟨L, u, h, hu⟩ := geometric_hahn_banach_closed_point hcv.closure isClosed_closure he
    rw [map_zero] at hu
    obtain ⟨s,a,ha⟩ := finite_dual L
    have hh : ∃ j, ∀ x, D x j = ∑ i ∈ s, a i * D x i := by
      clear ha
      induction s using Finset.induction with
      | empty => simpa only [Finset.sum_empty] using hz
      | @insert i t hi ih =>
        obtain ⟨j, hj⟩ := ih
        simpa only [hj, Finset.sum_insert hi] using hl i j (a i)
    obtain ⟨j,hj⟩ := hh
    obtain ⟨x,hx⟩ := hp j
    rw [hj, ← ha] at hx
    exact (lt_irrefl _) ((h _ (subset_closure (mem_range_self x))).trans
      (hu.trans_le hx))
  have : (comap D (𝓝 0)).NeBot := comap_neBot_iff.mpr fun t ht =>
    let ⟨_,h,x,h'⟩ := mem_closure_iff_nhds.mp hc t ht
    ⟨x, h'.symm ▸ h⟩
  exact ⟨Ultrafilter.of _, tendsto_pi_nhds.mp
    (tendsto_iff_comap.mpr (Ultrafilter.of_le (comap D (𝓝 0))))⟩

section

lemma cost_pInt (p : ℕ) : ∃ C > 0, ∀ (f : V 4 → ℝ) a, cd 0 f a → ‖pInt p f‖ ≤ C*a := by
  let t : V 4 → ℝ := periodTile p
  refine ⟨|cInt t|+1, by positivity, fun f a hf => ?_⟩
  have ha := cd_valid.nonneg hf
  have ht : CCpt t := ccpt_periodTile _
  have hft : CCpt (t • f) := ht.smul (regular ⟨a,hf⟩)
  rw [pInt_tile p (regular ⟨a,hf⟩)]
  calc
    _ ≤ _ := norm_cInt_le _
    _ ≤ cInt (a • t) := by
      refine cInt_mono hft.norm ?_ (fun x => ?_)
      · exact ⟨ht.annular.smul_right (fun _ => a), ht.isCd.const_smul a⟩
      · have ht₀ : 0 ≤ t x := periodTile_nonneg ..
        change ‖t x • f x‖ ≤ a*t x
        rw [norm_smul, Real.norm_of_nonneg ht₀, mul_comm a]
        exact mul_le_mul_of_nonneg_left (CdBall.eval hf _) ht₀
    _ ≤ _ := by
      rw [cInt_smul, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self (cInt t)]) ha

lemma GTends.integrate {ι : Type} {l : Filter ι} {f : V 4 → ℝ} {F : ι → V 4 → ℝ}
    (hf : GTends (cd 0) F l f) (p : ℕ) :
    Tendsto (fun i => pInt p (F i)) l (𝓝 (pInt p f)) := by
  obtain ⟨C,hC,h⟩ := cost_pInt p
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hf.tendsto _ (div_pos (half_pos he) hC)] with i hi
  have eq := pInt_add p (regular ⟨_,hi⟩) hf.isCd
  rw [sub_add_cancel] at eq
  rw [dist_eq_norm, eq, add_sub_cancel_right]
  exact (h _ _ hi).trans_lt (by rw [mul_div_cancel₀ _ hC.ne']; exact half_lt_self he)

variable {I : Type} [Fintype I]

def chime (p : ℕ) (u v : Fin 2 → V 4 → I → ℝ) : ℝ :=
  pInt p (fun x => ∑ i, u i x ⬝ᵥ v i x)

namespace chime
open SmoothBranching.Extensions

variable (p : ℕ) {u v w : Fin 2 → V 4 → I → ℝ}

private lemma reg (hu : (cd 0).mem u) (hv : (cd 0).mem v) (i : Fin 2) :
    IsCd 0 (fun x => u i x ⬝ᵥ v i x) :=
  IsCd.bilinear (dotProductB (n := I)) (regular (cd_mem_two.mp hu i)) (regular (cd_mem_two.mp hv i))

private lemma sheet_sum (hu : (cd 0).mem u) (hv : (cd 0).mem v) :
    IsCd 0 (fun x => ∑ i, u i x ⬝ᵥ v i x) := by
  simp only [Fin.sum_univ_two]
  exact (reg hu hv 0).add (reg hu hv 1)

lemma two (hu : (cd 0).mem u) (hv : (cd 0).mem v) :
    chime p u v =
      pInt p (fun x => u 0 x ⬝ᵥ v 0 x) + pInt p (fun x => u 1 x ⬝ᵥ v 1 x) := by
  simp only [chime, Fin.sum_univ_two]
  exact pInt_add p (reg hu hv 0) (reg hu hv 1)

lemma zero (u : Fin 2 → V 4 → I → ℝ) : chime p u 0 = 0 := by
  simp only [chime, Pi.zero_apply, dotProduct_zero, Finset.sum_const_zero]
  exact pInt_zero _

lemma swap (u v : Fin 2 → V 4 → I → ℝ) : chime p u v = chime p v u := by
  simp only [chime, dotProduct_comm]

lemma add (hu : (cd 0).mem u) (hv : (cd 0).mem v) (hw : (cd 0).mem w) :
    chime p u (v + w) = chime p u v + chime p u w := by
  simp only [chime,Pi.add_apply,dotProduct_add,Finset.sum_add_distrib]
  exact pInt_add p (sheet_sum hu hv) (sheet_sum hu hw)

lemma sub (hu : (cd 0).mem u) (hv : (cd 0).mem v) (hw : (cd 0).mem w) :
    chime p u (v - w) = chime p u v - chime p u w := by
  rw [eq_sub_iff_add_eq, ← add p hu (cd_valid.sub_mem hv hw) hw, sub_add_cancel]

lemma scale (a : ℝ) (u v : Fin 2 → V 4 → I → ℝ) :
    chime p u (a • v) = a * chime p u v := by
  simp only [chime, Pi.smul_apply, dotProduct_smul, ← Finset.smul_sum]
  exact pInt_smul p a (fun x => ∑ i, u i x ⬝ᵥ v i x)

private lemma dotProduct_self_nonneg {x : I → ℝ} : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma nonneg (u : Fin 2 → V 4 → I → ℝ) : 0 ≤ chime p u u :=
  pInt_nonneg _ fun _ => Finset.sum_nonneg fun _ _ => dotProduct_self_nonneg

lemma definite {p : ℕ} (hp : 0 < p) {z : Circle} (ht : Twists p z u)
    (hu : (cd 0).mem u) (h : chime p u u ≤ 0) : u = 0 := by
  funext i x
  apply dotProduct_self_eq_zero.mp
  by_contra hn
  have hnx : 0 < ∑ j, u j x ⬝ᵥ u j x :=
    Finset.sum_pos' (fun _ _ => dotProduct_self_nonneg)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne dotProduct_self_nonneg (Ne.symm hn)⟩
  refine (pInt_pos hp ?_ (sheet_sum hu hu)
    (fun _ => Finset.sum_nonneg fun _ _ => dotProduct_self_nonneg) hnx.ne').not_ge h
  exact ht.pair ht (dotProductBilin ℝ ℝ)

lemma tends {ι : Type} {l : Filter ι} {U V : ι → Fin 2 → V 4 → I → ℝ}
    (hu : GTends (cd 0) U l u) (hv : GTends (cd 0) V l v) :
    Tendsto (fun t => chime p (U t) (V t)) l (𝓝 (chime p u v)) := by
  simp only [chime, Fin.sum_univ_two]
  have e (i) := ((hu.two_apply i).pair (hv.two_apply i)).mapSmooth (fun z => z.1 ⬝ᵥ z.2)
    (contDiff_fst.dotProduct contDiff_snd) (by simp)
  exact ((e 0).add cd_valid (e 1)).integrate p
end chime
end

abbrev Duo (E : Type) := Fin 2 → E

section

variable {E F : Type}

abbrev left (f : Duo (E × F)) : Duo E := fun i => (f i).1
abbrev right (f : Duo (E × F)) : Duo F := fun i => (f i).2
abbrev zip (f : Duo E) (g : Duo F) : Duo (E × F) := fun i => (f i,g i)

lemma unzip {p : Gauge E} {q : Gauge F} {f : Duo (E × F)} {a : ℝ} :
    two (p.prod q) f a ↔ two p (left f) a ∧ two q (right f) a :=
  forall_and

variable [AddCommGroup E] [Module ℝ E] [CdScale E]
  [AddCommGroup F] [Module ℝ F] [CdScale F] {f : Duo (E × F)} {n : ℕ}

lemma left_mem (h : (cd n).mem f) : (cd n).mem (left f) :=
  cd_mem_two.mpr fun i => mem_fst (mem_two h i)

lemma right_mem (h : (cd n).mem f) : (cd n).mem (right f) :=
  cd_mem_two.mpr fun i => mem_snd (mem_two h i)

lemma Polished.left' (h : Polished f) : Polished (left f) := fun n => left_mem (h n)
lemma Polished.right' (h : Polished f) : Polished (right f) := fun n => right_mem (h n)

lemma Polished.zip' {f : Duo E} {g : Duo F} (h : Polished f) (k : Polished g) :
    Polished (zip f g) := .two fun i => (h.sheet i).prod (k.sheet i)

end

/-- No cap on the sensor. -/
structure Sensor (p : ℕ) (z : Circle) (s : Duo Force) : Prop where
  tw : LoopTwist p z s
  polish : Polished s

namespace Sensor

variable {p : ℕ} {z : Circle} {s t : Duo Force}

protected lemma zero : Sensor p z 0 := ⟨.zero,.zero⟩

protected lemma add (hs : Sensor p z s) (ht : Sensor p z t) :
    Sensor p z (s+t) := ⟨hs.tw.add ht.tw, hs.polish.add ht.polish⟩
protected lemma smul (hs : Sensor p z s) (a : ℝ) : Sensor p z (a • s) :=
  ⟨hs.tw.smul _, hs.polish.smul _⟩
end Sensor

def ping (p : ℕ) (s f : Duo Force) : ℝ :=
  chime p (left s) (left f) + chime p (right s) (right f)

namespace ping

variable (p : ℕ) {s f g : Duo Force}

lemma swap (s f : Duo Force) : ping p s f = ping p f s := by simp only [ping,chime.swap]
lemma zero (s : Duo Force) : ping p s 0 = 0 :=
  (congrArg₂ (· + ·) (chime.zero p (left s)) (chime.zero p (right s))).trans (add_zero _)
lemma scale (s f : Duo Force) (a : ℝ) : ping p s (a • f) = a * ping p s f :=
  (congrArg₂ (· + ·) (chime.scale p a (left s) (left f))
    (chime.scale p a (right s) (right f))).trans (mul_add ..).symm

lemma add (hs : (cd 0).mem s) (hf : (cd 0).mem f) (hg : (cd 0).mem g) :
    ping p s (f+g) = ping p s f + ping p s g :=
  (congrArg₂ (· + ·) (chime.add p (left_mem hs) (left_mem hf) (left_mem hg))
    (chime.add p (right_mem hs) (right_mem hf) (right_mem hg))).trans (add_add_add_comm ..)

lemma sub (hs : (cd 0).mem s) (hf : (cd 0).mem f) (hg : (cd 0).mem g) :
    ping p s (f-g) = ping p s f - ping p s g := by
  rw [eq_sub_iff_add_eq, ← add p hs (cd_valid.sub_mem hf hg) hg, sub_add_cancel]

lemma tends {ι : Type} {l : Filter ι} {g : ι → Duo Force}
    (hs : (cd 0).mem s) (hg : GTends (cd 0) g l f) :
    Tendsto (fun t => ping p s (g t)) l (𝓝 (ping p s f)) :=
  (chime.tends p (.const cd_valid (left_mem hs)) (V := fun t => left (g t))
    (.two_mk cd_valid fun i => (hg.two_apply i).fst)).add
      (chime.tends p (.const cd_valid (right_mem hs)) (V := fun t => right (g t))
        (.two_mk cd_valid fun i => (hg.two_apply i).snd))

lemma detects [z₀ : Zoom] [Depth] [Early] [Slow] [Cap.HighAPI] [CylAPI]
    (hp : 0 < p) {z : Circle} (ht : LoopTwist p z f) (hf : (cd 5).mem f)
    (h : ∀ s, Sensor p z s → ping p s f = 0) :
    f = 0 := by
  have hc := cd_mem_lower (by decide : 0 ≤ 5) hf
  have hz : ping p f f = 0 := by
    have ha : IsCut 0.5 := .inl (by norm_num)
    let g (R : ℝ) : Duo Force := fun i =>
      (Buff.low 0.5 R (f i).1, Buff.low 0.5 R (f i).2)
    have hg : GTends (cd 0) g atTop f :=
      .two_mk cd_valid fun i => cd_tends_prod.mpr
        ⟨Buff.tends ha (mem_fst (mem_two hf i)), Buff.tends ha (mem_snd (mem_two hf i))⟩
    refine tendsto_nhds_unique_of_eventuallyEq (tends p hc hg) tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop 1] with R hr
    exact (swap ..).trans <| h _ ⟨LoopTwist.prod (Buff.twists ha ht.fst R)
      (Buff.twists ha ht.snd R), .two fun i =>
        (Buff.polished ha hr (mem_fst (mem_two hc i))).prod
          (Buff.polished ha hr (mem_snd (mem_two hc i)))⟩
  obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg (chime.nonneg p (left f))
    (chime.nonneg p (right f))).mp hz
  exact congrArg₂ zip (chime.definite hp ht.fst (left_mem hc) a.le)
    (chime.definite hp ht.snd (right_mem hc) b.le)

end ping

section

variable {B : BlockField} {x : Pack} {n : ℕ}

def beat (B : BlockField) (x : Pack) (v : Duo Pack) : Duo Force :=
  fun i => lin B x (v i)

lemma beat_add (hB : IsCd 2 B) {v w : Duo Pack}
    (hv : (cd 2).mem v) (hw : (cd 2).mem w) :
    beat B x (v+w) = beat B x v + beat B x w :=
  funext fun i => lin_add hB (CanAdd.of_mem (mem_two hv i)) (CanAdd.of_mem (mem_two hw i))

lemma beat_scale (a : ℝ) (v : Duo Pack) : beat B x (a • v) = a • beat B x v :=
  funext fun _ => lin_smul ..

lemma beat_zero : beat B x 0 = 0 := by
  simpa using beat_scale (B := B) (x := x) 0 0

lemma beat_tends (hB : (cd (n+2)).mem B) (hx : (cd (n+2)).mem x) (hst : Stable x.1)
    {ι : Type} {l : Filter ι} {v : ι → Duo Pack} {w : Duo Pack}
    (hv : GTends (cd (n+2)) v l w) :
    GTends (cd n) (fun t => beat B x (v t)) l (beat B x w) :=
  .two_mk cd_valid fun i =>
    .lin (.const cd_valid hB) (.const cd_valid hx) (hv.two_apply i) hst

lemma beat_mem (hB : (cd (n+2)).mem B) (hx : (cd (n+2)).mem x) (hst : Stable x.1)
    {v : Duo Pack} (hv : (cd (n+2)).mem v) : (cd n).mem (beat B x v) :=
  (beat_tends hB hx hst (l := pure ()) (.const cd_valid hv)).mem

end

/-- Pressure on each smooth twisted target. -/
def Pressure (p : ℕ) (α : ℝ) (B : BlockField) (x : Pack)
    (P : Gauge Pack) (Q : Gauge Force) (M : ℝ) : Prop :=
  ∀ z f, TestForce p α z f → two Q f 1 → ∀ s, Sensor p z s →
    ∃ v, TestPack p α z v ∧ two P v M ∧ ping p s f ≤ ping p s (beat B x v)

/-- Approximate solvability with bounds. -/
def Play (p : ℕ) (α : ℝ) (B : BlockField) (x : Pack)
    (P : Gauge Pack) (Q : Gauge Force) (M : ℝ) (n : ℕ) : Prop :=
  ∀ z f, TestForce p α z f → ∀ a > 0, two Q f a → ∀ ε > 0,
    ∃ v, TestPack p α z v ∧ two P v (M*a) ∧ cd n (beat B x v - f) ε

namespace Pressure

variable {p : ℕ} {α : ℝ} {B : BlockField} {x : Pack} {P : Gauge Pack}
  {Q : Gauge Force} {M : ℝ} (h : Pressure p α B x P Q M)

include h

private lemma scale (hP : P.Valid) (hQ : Q.Valid) {z f} (hf : TestForce p α z f)
    {a : ℝ} (ha : 0 < a) (hn : two Q f a) {s} (hs : Sensor p z s) :
    ∃ v, TestPack p α z v ∧ two P v (M*a) ∧ ping p s f ≤ ping p s (beat B x v) := by
  have hf₁ : two Q (a⁻¹ • f) 1 := by
    simpa [abs_of_pos ha, ha.ne'] using (two_valid hQ).smul a⁻¹ hn
  obtain ⟨v,hv,b,e⟩ := h z _ (hf.smul a⁻¹) hf₁ s hs
  refine ⟨_, hv.smul a, ?_, ?_⟩
  · rw [mul_comm]; simpa only [abs_of_pos ha] using (two_valid hP).smul a b
  · rw [ping.scale] at e
    rw [beat_scale, ping.scale]
    exact (inv_mul_le_iff₀ ha).mp e

/-- Linear pressure implies bounded approximate solvability.
We approximate in the weak pairing then use compactness, taking
the limit on the input side. -/
lemma play [z₀ : Zoom] [Depth] [Early] [Slow] [Cap.HighAPI] [CylAPI]
    {n : ℕ} (hn : 5 ≤ n)
    (hp : 0 < p) (hB : (cd (n+2)).mem B) (hBe : Loops p B)
    (hx : (cd (n+2)).mem x) (hxe : Loops p x) (hst : Stable x.1)
    (hd : Drop P (cd (n+3))) (hQ : Q.Valid) :
    Play p α B x P Q M n := by
  intro z f hf a ha hfQ ε he
  let T := {v // TestPack p α z v ∧ two P v (M*a)}
  let U := {s // Sensor p z s}
  let D (v : T) (s : U) := ping p s.1 (beat B x v.1) - ping p s.1 f
  have hb := regular (cd_mem_lower (by omega : 2 ≤ n+2) hB)
  have hbv {v} (hv : TestPack p α z v) : (cd 0).mem (beat B x v) :=
    cd_mem_lower (Nat.zero_le n) (beat_mem hB hx hst (hv.polish _))
  have hcv : Convex ℝ (range D) := by
    rintro _ ⟨⟨v,hv,vb⟩,rfl⟩ _ ⟨⟨w,hw,wb⟩,rfl⟩ c d hc hd' hsum
    refine ⟨⟨_, (hv.smul c).add (hw.smul d), ?_⟩, ?_⟩
    · have hP := two_valid hd.src
      simpa only [abs_of_nonneg hc,abs_of_nonneg hd',← add_mul,hsum,one_mul] using
        hP.add (hP.smul c vb) (hP.smul d wb)
    · funext s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, D]
      rw [beat_add hb ((hv.smul c).polish _) ((hw.smul d).polish _),
        ping.add _ (s.2.polish 0) (hbv (hv.smul c)) (hbv (hw.smul d)),
        beat_scale,beat_scale,ping.scale,ping.scale]
      linear_combination ping p s.1 f * hsum
  have hz : ∃ s, ∀ v, D v s = 0 :=
    ⟨⟨0,.zero⟩, fun v => by
      change ping _ 0 _ - ping _ 0 _ = _
      rw [ping.swap _ 0, ping.swap _ 0, ping.zero, ping.zero, sub_self]⟩
  have hl : ∀ s t c, ∃ u, ∀ v, D v u = c * D v s + D v t := by
    rintro ⟨s,hs⟩ ⟨t,ht⟩ c
    refine ⟨⟨_, (hs.smul c).add ht⟩, fun v => ?_⟩
    have e (g : Duo Force) (hg : (cd 0).mem g) :
        ping p (c • s + t) g = c * ping p s g + ping p t g := by
      rw [ping.swap, ping.add _ hg ((hs.smul c).polish 0) (ht.polish 0),
        ping.scale, ping.swap p g, ping.swap p g]
    simp only [D]
    rw [e _ (hbv v.2.1), e _ (hf.polish 0)]
    ring
  have hp' (s : U) : ∃ v, 0 ≤ D v s := by
    obtain ⟨v,hv,b,e⟩ := h.scale hd.src hQ hf ha hfQ s.2
    exact ⟨⟨v,hv,b⟩, sub_nonneg.mpr e⟩
  obtain ⟨l,hl⟩ := weak_separation D hcv hz hl hp'
  obtain ⟨C,_,hC⟩ := hd.bound
  obtain ⟨w,hw,t⟩ := extract_twist (l := l) (n := n+2) (f := fun v => v.1) hp
    (.of_forall fun v => v.2.1.tw)
    (r := C * (M*a)) (.of_forall fun v i => hC _ _ (v.2.2 i))
  have tg := beat_tends hB hx hst t
  have tw : LoopTwist p z (beat B x w) :=
    lin_twist hb hBe hxe (fun i => CanAdd.of_mem
      (cd_mem_lower (by omega : 2 ≤ n+2) (mem_two t.mem i))) hw
  have eq : beat B x w = f := by
    refine sub_eq_zero.mp (ping.detects p hp (tw.sub hf.tw)
      (cd_valid.sub_mem (cd_mem_lower hn tg.mem) (hf.polish 5)) ?_)
    intro s hs
    have tg₀ := tg.lower (Nat.zero_le n)
    rw [ping.sub p (hs.polish 0) tg₀.mem (hf.polish 0)]
    exact tendsto_nhds_unique ((ping.tends p (hs.polish 0) tg₀).sub_const _) (hl ⟨s,hs⟩)
  obtain ⟨v,hv⟩ := (tg.tendsto ε he).exists
  rw [eq] at hv
  exact ⟨_, v.2.1, v.2.2, hv⟩

end Pressure

/-! ## Normalizing failure of pressure -/

section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {D D' : Gauge E}

lemma duo_drop (h : Drop D D') : Drop (two D) (two D') :=
  ⟨two_valid h.src, two_valid h.tgt, let ⟨_,hc,h⟩ := h.bound
    ⟨_,hc,fun _ _ hx i => h _ _ (hx i)⟩⟩

private lemma extend_cost (h : D.Valid)
    {T : E → Prop} (ht : ∀ x, T x → ∀ a : ℝ, T (a • x))
    {F : E → ℝ} (hF : ∀ x (a : ℝ), F (a • x) = a * F x)
    {c : ℝ} (hc : ∀ x, T x → D x 1 → |F x| ≤ c)
    {f : ℝ → E} (hf : ∀ᶠ i in atTop, T (f i)) {x : E}
    (hd : D.Tendsto f atTop x) (hfc : Tendsto (fun i => F (f i)) atTop (𝓝 (F x)))
    {r : ℝ} (hr : D x r) :
    |F x| ≤ c * r := by
  apply ge_of_tendsto (tendsto_const_nhds.mul
    (show Tendsto id (𝓝[>] r) (𝓝 r) from tendsto_id'.mpr nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with b hb
  change r < b at hb
  change |F x| ≤ c * b
  have hpos := (h.nonneg hr).trans_lt hb
  apply le_of_tendsto hfc.abs
  filter_upwards [hf, hd _ (sub_pos.mpr hb)] with i hi e
  have db := h.add e hr
  rw [sub_add_cancel, sub_add_cancel] at db
  have hc := hc _ (ht _ hi b⁻¹) (by simpa [abs_of_pos hpos,hpos.ne'] using h.smul b⁻¹ db)
  rw [hF, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos] at hc
  exact hc.trans (mul_comm ..).le

end

structure ProbeVec (p : ℕ) (α : ℝ) (z : Circle) (h : Duo VField) : Prop where
  tw : LoopTwist p z h
  polish : Polished h
  cap i : Cap α (h i)

lemma ProbeVec.smul {p : ℕ} {α : ℝ} {z : Circle} {h : Duo VField}
    (hh : ProbeVec p α z h) (a : ℝ) : ProbeVec p α z (a • h) :=
  ⟨hh.tw.smul _, hh.polish.smul _, fun i => (hh.cap i).smul _⟩

/-- The normalization uses three quantities: a norm on the metric
tester, dual probing on the vector tester, and the pairing with
the proposed target. -/
structure Height (p : ℕ) (α : ℝ) (z : Circle)
    (G : Gauge Tensor) (D : Gauge VField)
    (f s : Duo Force) (R : ℝ) : Prop where
  metric : two G (left s) R
  probe h : ProbeVec p α z h → two D h 1 → |chime p (right s) h| ≤ R
  target : ping p s f ≤ R

namespace Height

variable {p : ℕ} {α : ℝ} {z : Circle} {G : Gauge Tensor} {D : Gauge VField}
  {f s : Duo Force}

lemma scale (hG : G.Valid) {R : ℝ} (h : Height p α z G D f s R)
    {c : ℝ} (hc : 0 ≤ c) : Height p α z G D f (c • s) (c*R) where
  metric := by
    change two G (c • left s) _
    simpa only [abs_of_nonneg hc] using (two_valid hG).smul c h.metric
  probe g hg hb := by
    change |chime p (c • right s) g| ≤ _
    rw [chime.swap, chime.scale, chime.swap, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (h.probe _ hg hb) hc
  target := by
    rw [ping.swap, ping.scale, ping.swap]
    exact mul_le_mul_of_nonneg_left h.target hc

lemma finite (hs : Sensor p z s) (hG : G.Valid) (hsg : (two G).mem (left s))
    (hd : Drop D (cd 0)) : ∃ R, Height p α z G D f s R := by
  have hv := two_valid hd.src
  have ht : Tendsto (chime p (right s)) ((two D).around 0) (𝓝 0) := by
    rw [← chime.zero p (right s)]
    exact chime.tends _ (.const cd_valid (right_mem (hs.polish 0)))
      ⟨cd_valid.zero_mem, (duo_drop hd).tendsto (Gauge.tendsto_around_iff.mp tendsto_id)⟩
  obtain ⟨δ,hδ,hw⟩ := hv.around_iff.mp (ht.abs.eventually_le_const (by norm_num : |(0:ℝ)| < 1))
  obtain ⟨B,hb⟩ := hsg
  refine ⟨max (max B (1/δ)) (ping p s f), (two_valid hG).mono hb (le_max_of_le_left
    (le_max_left ..)), fun g _ hg => le_max_of_le_left (le_max_of_le_right ?_), le_max_right ..⟩
  have h : |chime p (right s) (δ • g)| ≤ 1 :=
    hw _ (by rw [sub_zero]; simpa only [abs_of_pos hδ,mul_one] using hv.smul δ hg)
  rw [chime.scale, abs_mul, abs_of_pos hδ, mul_comm] at h
  exact (le_div_iff₀ hδ).mpr h

lemma tighten (hG : G.Valid) (ht : 0 < ping p s f)
    (h : ∃ R, Height p α z G D f s R) :
    ∃ c : ℝ, 0 < c ∧ Height p α z G D f (c • s) 1 ∧ ¬ Height p α z G D f (c • s) (1/2) := by
  let S := {R | Height p α z G D f s R}
  have hl : ping p s f ∈ lowerBounds S := fun _ hr => hr.target
  have hi : ping p s f ≤ sInf S := le_csInf h hl
  obtain ⟨R, hr, hR⟩ := exists_lt_of_csInf_lt (s := S) h (b := 2*sInf S) (by linarith)
  have hp := ht.trans_le (hl hr)
  refine ⟨R⁻¹, inv_pos.mpr hp, ?_, fun h => ?_⟩
  · simpa [hp.ne'] using Height.scale hG hr (inv_nonneg.mpr hp.le)
  · have h' := Height.scale hG h hp.le
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul] at h'
    have e := csInf_le (s := S) ⟨_, hl⟩ h'
    linarith

lemma readback [Zoom] [Depth] [Early] [Slow] [CylAPI] [Cap.HighAPI]
    (hs : Sensor p z s) (ha : IsCut α)
    (h : Height p α z G D f s 1)
    {n : ℕ} (hd : Drop (cd n) D)
    {g : Duo VField} (hc : (cd (n+5)).mem g) (ht : LoopTwist p z g)
    (hk : ∀ i, Cap α (g i)) {a : ℝ} (hb : two D g a) :
    |chime p (right s) g| ≤ a := by
  let v (R : ℝ) (i) := Buff.low α R (g i)
  have tv : GTends (cd n) v atTop g := .two_mk cd_valid fun i => Buff.tends ha (mem_two hc i)
  have pv : ∀ᶠ R in atTop, ProbeVec p α z (v R) := by
    have gc := mem_two (cd_mem_lower (Nat.zero_le _) hc)
    filter_upwards [eventually_ge_atTop 1] with R hr
    exact ⟨Buff.twists ha ht R, .two (fun i => Buff.polished ha hr (gc i)),
      fun i => Buff.cap ha (gc i) (hk i) R⟩
  simpa only [one_mul] using extend_cost (two_valid hd.tgt)
    (fun _ => ProbeVec.smul)
    (fun _ _ => chime.scale ..) h.probe pv ((duo_drop hd).tendsto tv.tendsto)
    (chime.tends _ (.const cd_valid (right_mem (hs.polish 0))) (tv.lower (Nat.zero_le _))) hb

end Height

structure Failure (p : ℕ) (α : ℝ) (B : BlockField) (x : Pack)
    (P : Gauge Pack) (Q : Gauge Force) (M : ℝ) (G : Gauge Tensor) (D : Gauge VField)
    (z : Circle) (f s : Duo Force) : Prop where
  test : TestForce p α z f
  unit : two Q f 1
  sensor : Sensor p z s
  size : Height p α z G D f s 1
  high : ¬ Height p α z G D f s (1/2)
  quiet v : TestPack p α z v → two P v 1 → |ping p s (beat B x v)| ≤ M⁻¹

namespace Failure

variable {p : ℕ} {α : ℝ} {B : BlockField} {x : Pack} {P : Gauge Pack}
  {Q : Gauge Force} {M : ℝ} {G : Gauge Tensor} {D : Gauge VField}

lemma obtain_of_not (h : ¬ Pressure p α B x P Q M) (hP : P.Valid)
    (hG : G.Valid) (hc : ∀ t, Polished t → G.mem t)
    (hd : Drop D (cd 0)) (hm : 0 < M) :
    ∃ z f s, Failure p α B x P Q M G D z f s := by
  unfold Pressure at h
  push Not at h
  obtain ⟨z,f,hf,hu,s,hs,h⟩ := h
  have hP := two_valid hP
  have ht := h 0 .zero (hP.zero_of_nonneg hm.le)
  rw [beat_zero,ping.zero] at ht
  obtain ⟨c,hc',he,hn⟩ := Height.tighten hG ht
    (Height.finite hs hG ((mem_two_iff hG).mpr (fun i => hc _ (hs.polish.left'.sheet i))) hd)
  refine ⟨z, f, c • s, hf, hu, hs.smul _, he, hn, fun v hv hb => ?_⟩
  have scale (g : Duo Force) : ping p (c • s) g = c * ping p s g := by
    rw [ping.swap,ping.scale,ping.swap p g]
  rw [scale, ← one_div, le_div_iff₀ hm, ← abs_of_pos hm, ← abs_mul]
  have tar := he.target
  rw [scale] at tar
  have hh (b : ℝ) (habs : |b| = M) : c * (b * ping p s (beat B x v)) ≤ 1 := by
    have e := h _ (hv.smul b) (by simpa only [habs,mul_one] using hP.smul b hb)
    rw [beat_scale,ping.scale] at e
    exact (mul_le_mul_of_nonneg_left e.le hc'.le).trans tar
  exact abs_le.mpr ⟨by linarith [hh (-M) (by simp [abs_of_pos hm])],
    by linarith [hh M (abs_of_pos hm)]⟩

lemma tested [Zoom] [Depth] [Early] [Slow] [CylAPI] [Cap.HighAPI]
    (ha : IsCut α)
    {z f s} (h : Failure p α B x P Q M G D z f s)
    (hB : (cd 2).mem B) (hx : (cd 2).mem x) (hst : Stable x.1)
    {n : ℕ} (hn : 2 ≤ n) (hd : Drop (cd n) P)
    {v : Duo Pack} (hc : (cd (n+5)).mem v) (ht : LoopTwist p z v)
    (hk : ∀ i, Cap α (v i).2.1) {a : ℝ} (hb : two P v a) :
    |ping p s (beat B x v)| ≤ M⁻¹ * a := by
  let w (R : ℝ) (i) : Pack := (Buff.low α R (v i).1,
    Buff.low α R (v i).2.1, Buff.low α R (v i).2.2)
  have tw : GTends (cd n) w atTop v :=
    .two_mk cd_valid fun i =>
      let e := mem_two hc i
      cd_tends_prod.mpr ⟨Buff.tends ha (mem_fst e), cd_tends_prod.mpr
        ⟨Buff.tends ha (mem_fst (mem_snd e)), Buff.tends ha (mem_snd (mem_snd e))⟩⟩
  have pv : ∀ᶠ R in atTop, TestPack p α z (w R) := by
    filter_upwards [eventually_ge_atTop 1] with R hr
    have gc := mem_two (cd_mem_lower (Nat.zero_le _) hc)
    exact ⟨LoopTwist.prod (Buff.twists ha ht.fst R) (LoopTwist.prod
      (Buff.twists ha ht.snd.fst R) (Buff.twists ha ht.snd.snd R)), .two (fun i =>
        (Buff.polished ha hr (mem_fst (gc i))).prod
          ((Buff.polished ha hr (mem_fst (mem_snd (gc i)))).prod
            (Buff.polished ha hr (mem_snd (mem_snd (gc i)))))),
      fun i => Buff.cap ha (mem_fst (mem_snd (gc i))) (hk i) R⟩
  exact extend_cost (two_valid hd.tgt) (fun _ => TestPack.smul)
    (fun _ _ => by rw [beat_scale,ping.scale]) h.quiet pv ((duo_drop hd).tendsto tw.tendsto)
    (ping.tends _ (h.sensor.polish 0) (beat_tends hB hx hst (tw.lower hn))) hb

end Failure

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve
