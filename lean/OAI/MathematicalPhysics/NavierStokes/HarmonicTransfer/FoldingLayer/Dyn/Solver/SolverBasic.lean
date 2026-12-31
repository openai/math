module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Dyn.Kinetics
public import OAI.Analysis.AsymptoticField.Signature.Sig.Panel
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FoldingLayer.Dyn.Solver
open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

/-! ## The linear structures in the boxes -/

section

abbrev D (i : Fin 3) (f : Lab → 𝓡) := cv (fun _ => asymptoticUnitVec i) f

section
variable {f g : Lab → 𝓡}

theorem diff (h : Regular f) {x} : DifferentiableAt 𝓡 f x :=
  (h.regAt Filter.univ_mem).diff

private theorem D_zero (i) : D i 0 = 0 := by
  ext
  simp [D, cv]

theorem D_add (hf : Regular f) (hg : Regular g) (i) : D i (f + g) = D i f + D i g := by
  ext
  simp [D, cv, fderiv_add (diff hf) (diff hg)]

theorem D_smul (a : 𝓡) (i) : D i (a • f) = a • D i f := by
  funext x
  simpa only [dirDerivWithin_univ] using! dirDerivWithin_smul_post f a x (asymptoticUnitVec i)

end

section
variable {u v : State}

theorem regular_alpha (hm : Regular (u.get .mer)) (ha : Regular (u.get .ang)) : Regular u.alpha := by
  apply RegularOn.pi
  intro j
  fin_cases j
  · exact hm
  · exact ha
  · exact RegularOn.const 0

theorem curl_alpha (hm : Regular (u.get .mer)) (ha : Regular (u.get .ang)) (x) :
    ccurl univ u.alpha x = ![-vv (u.get .ang) x, vv (u.get .mer) x,
      D 0 (u.get .ang) x - D 1 (u.get .mer) x] := by
  have r (j) : Regular (fun y => u.alpha y j) := (regular_alpha hm ha).apply j
  have d : ∀ v, dirDerivWithin univ v u.alpha x =
    fun j => dirDerivWithin univ v (fun y => u.alpha y j) x :=
    CDR.dirDerivWithin_pi (f := u.alpha) (x := x)
      (fun j => ((r j).regAt Filter.univ_mem).cdr)
  simp only [ccurl, d]
  unfold State.get
  simp [State.alpha, dirDerivWithin, D, vv, cv]

theorem curl_flat (hf : u.Flat) (hm : Regular (u.get .mer)) (x) :
    ccurl univ u.alpha x = vv (u.get .mer) x • asymptoticUnitVec 1 := by
  have e : D 1 (u.get .mer) x = 0 := (hf.axis .mer).dv_angle hm x
  have ha : Regular (u.get .ang) := by rw [hf.zero .ang rfl]; exact RegularOn.const 0
  rw [curl_alpha hm ha, hf.zero .ang rfl, e, D_zero]
  ext i
  fin_cases i <;> simp [vv, cv, asymptoticUnitVec]

def Vacant (u : State) (x : Lab) : Prop :=
  D 2 (u.get .ang) x = 0 ∧ D 2 (u.get .mer) x = 0 ∧
    D 0 (u.get .ang) x = D 1 (u.get .mer) x

theorem vacant_iff (hr : ∀ k, Regular (u.get k)) {x} :
    Vacant u x ↔ ccurl univ u.alpha x = 0 := by
  rw [curl_alpha (hr _) (hr _), funext_iff]
  simp [Vacant, Fin.forall_fin_succ, sub_eq_zero, D, vv]

private theorem flat_zero : State.Flat 0 :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem get_add (u v : State) (k) : State.get (u + v) k = u.get k + v.get k := rfl
theorem get_smul (a : 𝓡) (u : State) (k) : State.get (a • u) k = a • u.get k := rfl

private theorem flat_add (hu : u.Flat) (hv : v.Flat) : State.Flat (u + v) where
  axis k x θ := congrArg₂ (· + ·) (hu.axis k x θ) (hv.axis k x θ)
  zero k hk := by rw [get_add, hu.zero k hk, hv.zero k hk, add_zero]

theorem flat_smul (hu : u.Flat) (a : 𝓡) : State.Flat (a • u) where
  axis k x θ := congrArg (a • ·) (hu.axis k x θ)
  zero k hk := by rw [get_smul, hu.zero k hk, smul_zero]

theorem flat_sub (hu : u.Flat) (hv : v.Flat) : State.Flat (u - v) := by
  rw [sub_eq_add_neg, ← neg_one_smul 𝓡 v]
  exact flat_add hu (flat_smul hv _)

end

section

variable [Params] [Setup] {i : 𝓡} {c : Var → ℝ} {A : ℝ} {u v : State}

theorem reg (h : Box i c A u) (k) : Regular (u.get k) := (h.con k).reg
theorem ni (h : Box i c A u) : NearlyInternal u := NearlyInternalOn.pi fun k => (reg h k).ni

theorem vacant (h : Box i c A u) {x} (hx : route.level i x < 60) : Vacant u x :=
  (vacant_iff (reg h)).mpr (h.vacancy hx)

theorem mass_free (i) : mass (fun _ => 0) ≤ ‖route.q i‖ * quiet := by
  rw [mass_const, norm_zero]
  exact mul_nonneg (norm_nonneg _) quiet_pos.le

private theorem box_zero (hc : ∀ k, 0 ≤ c k) (hA : 0 ≤ A) : Box i c A 0 := by
  have con (k : Var) : tube.Layer i (State.get 0 k) (c k) := Con.zero.mono (hc k)
  refine ⟨con, ?_, ?_, fun _ => rfl, fun _ _ => rfl, ?_, mass_free i, mass_free i⟩
  · change tube.Layer i (D 2 0) A
    rw [D_zero]
    exact Con.zero.mono hA
  · simp
  · intro x _
    apply (vacant_iff (fun k => (con k).reg)).mp
    have e (k) : State.get 0 k = 0 := rfl
    simp [Vacant, e, D_zero]

private theorem box_add (hu : Box i c A u) (hv : Box i c A v) : Box i c A (u + v) := by
  have con (k : Var) : tube.Layer i (State.get (u + v) k) (c k) :=
    (hu.con k).add_same (hv.con k)
  have m (k) := mass_add (reg hu k).ni (reg hv k).ni
  refine ⟨con, ?_, ?_, ?_, ?_, ?_, (m _).trans (max_le hu.mass_mer hv.mass_mer),
    (m _).trans (max_le hu.mass_ang hv.mass_ang)⟩
  · rw [get_add]
    change tube.Layer i (D 2 _) A
    rw [D_add (reg hu _) (reg hv _)]
    exact hu.eta_v.add_same hv.eta_v
  · intro x k
    simp only [Pi.add_apply, hu.blink, hv.blink, mul_add]
  · intro x hx
    simp [hu.supp_eta hx, hv.supp_eta hx]
  · intro x hx p
    simp [hu.supp_ink hx, hv.supp_ink hx]
  · intro x hx
    obtain ⟨a, b, d⟩ := vacant hu hx
    obtain ⟨a', b', d'⟩ := vacant hv hx
    apply (vacant_iff (fun k => (con k).reg)).mp
    simp [Vacant, get_add, D_add (reg hu _) (reg hv _), a, b, d, a', b', d']

theorem box_scale (hu : Box i c A u) {c' : Var → ℝ} {A' : ℝ} {a : 𝓡}
    (ha : ‖a‖ ≤ 1) (hc : ∀ k, ‖a‖ * c k ≤ c' k) (hA : ‖a‖ * A ≤ A') :
    Box i c' A' (a • u) := by
  have con (k : Var) : tube.Layer i (State.get (a • u) k) (c' k) :=
    ((hu.con k).const_smul a).mono (hc k)
  have m (k) : mass (State.get (a • u) k) ≤ mass (u.get k) :=
    (mass_const_mul (u.get k) a).le.trans (mul_le_of_le_one_left (mass_nonneg _) ha)
  refine ⟨con, ?_, ?_, ?_, ?_, ?_, (m _).trans hu.mass_mer, (m _).trans hu.mass_ang⟩
  · rw [get_smul]
    change tube.Layer i (D 2 _) A'
    rw [D_smul]
    exact (hu.eta_v.const_smul a).mono hA
  · intro x k
    simp only [Pi.smul_apply, smul_eq_mul, hu.blink]
    rw [mul_left_comm]
  · intro x hx
    simp [hu.supp_eta hx]
  · intro x hx p
    simp [hu.supp_ink hx]
  · intro x hx
    obtain ⟨b, d, e⟩ := vacant hu hx
    apply (vacant_iff (fun k => (con k).reg)).mp
    simp [Vacant, get_smul, D_smul, b, d, e]

private theorem box_smul (hu : Box i c A u) {a : 𝓡} (ha : ‖a‖ ≤ 1) : Box i c A (a • u) :=
  box_scale hu ha (fun k => mul_le_of_le_one_left (hu.con k).nonneg ha)
    (mul_le_of_le_one_left hu.eta_v.nonneg ha)

theorem narrow_bound (hi : i ∈ route.nodes) : Sig.BoxBound univ (Narrow i) 1 :=
  fun _ h x _ => (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    fun k => (h.con k).le x |>.trans (cost_le hi k)

/-- What a flat state says about the meridional sample. -/
theorem profile (h : Narrow i u) (hf : u.Flat) :
    (u.sample i).Profile route i (tube.b i) (speed i) 60 ‖route.q i‖⁻¹ σ where
  eta := h.con _
  eta_v := h.eta_v
  alpha := ((h.con .mer).const_smul _).mono (by simp [cost])
  a := h.con _
  g := h.con _
  ax_eta := hf.axis _
  ax_alpha := (hf.axis .mer).map ((route.q i)⁻¹ • ·)
  ax_a := hf.axis _
  ax_g := hf.axis _
  odd_eta x := by simp [State.sample, State.get, h.blink, Var.merOdd]
  odd_alpha x := by simp [State.sample, State.get, h.blink, Var.merOdd]
  even_a x := by simp [State.sample, State.get, h.blink, Var.merOdd]
  even_g x := by simp [State.sample, State.get, h.blink, Var.merOdd]
  supp_eta hx := h.supp_eta hx
  supp_alpha {x} hx := by
    change D 2 ((route.q i)⁻¹ • u.get .mer) x = 0
    rw [D_smul, Pi.smul_apply, (vacant h hx).2.1, smul_zero]
  supp_a hx := h.supp_ink hx .a
  supp_g hx := h.supp_ink hx .g

theorem sample_plot {u : 𝓡 → State} (h : ∀ x, Disc fun z => u z x) (i) :
    Sample.Plot fun z => (u z).sample i where
  eta x := (h x).apply .eta
  alpha x := (Disc.const (route.q i)⁻¹).smul ((h x).apply .mer)
  a x := (h x).apply (.ink .a)
  g x := (h x).apply (.ink .g)

end

/-! ## Closure of the boxes

Average and limit use conormal closure and differentiation under the
operation.
-/

open Filter
open scoped Topology

section Average

def avg (w : 𝓡 → State) : State := fun x => intervalIntegral 0 1 fun t => w t x

variable {w : 𝓡 → State}

theorem ni_slice {T} (hn : NearlyInternalOn (Function.uncurry w) (T ×ˢ univ)) (x) :
    NearlyInternalOn (fun t => w t x) T :=
  hn.comp (NearlyInternalOn.id.prod (NearlyInternalOn.const x)) fun _ ht => ⟨ht, trivial⟩

private theorem avg_get (hn : NearlyInternalOn (Function.uncurry w) (uIcc 0 1 ×ˢ univ)) (k) :
    (avg w).get k = fun x => intervalIntegral 0 1 fun t => (w t).get k x :=
  funext fun x => (intervalIntegral_clm (ni_slice hn x) (.proj k)).symm

private theorem flat_avg (hw : ∀ t ∈ Icc 0 1, (w t).Flat)
    (hn : NearlyInternalOn (Function.uncurry w) (Icc 0 1 ×ˢ univ)) : (avg w).Flat := by
  rw [← uIcc_of_le zero_le_one] at hw hn
  constructor
  · intro k x θ
    rw [avg_get hn]
    exact intervalIntegral_congr fun t ht => (hw t ht).axis k x θ
  · intro k hk
    rw [avg_get hn]
    exact funext fun x => intervalIntegral_eq_zero_of_uIcc fun t ht => congrFun
      ((hw t ht).zero k hk) x

variable [Params] [Setup] {i : 𝓡} {c : Var → ℝ} {A : ℝ}

theorem box_avg (hi : i ∈ route.nodes) (hw : ∀ t ∈ Icc 0 1, Box i c A (w t))
    (hn : NearlyInternalOn (Function.uncurry w) (Icc 0 1 ×ˢ univ)) : Box i c A (avg w) := by
  rw [← uIcc_of_le zero_le_one] at hw hn
  let f k x t := (w t).get k x
  have hf k t (ht : t ∈ uIcc 0 1) : tube.Layer i (fun x => f k x t) (c k) := (hw t ht).con k
  have nf k : NearlyInternalOn (Function.uncurry (f k)) (univ ×ˢ uIcc 0 1) :=
    (hn.apply k).comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) fun _ h => ⟨h.2, h.1⟩
  have con k : tube.Layer i ((avg w).get k) (c k) := by
    rw [avg_get hn]
    exact (con_intervalIntegral (frame hi) (hf k) (nf k)).mono (by simp)
  have d k j : D j ((avg w).get k) = fun x => intervalIntegral 0 1 fun t => D j ((w t).get k) x := by
    rw [avg_get hn]
    exact funext (cv_intervalIntegral (frame hi) (hf k) (nf k) _)
  have e x k : avg w x k = intervalIntegral 0 1 fun t => w t x k := congrFun (avg_get hn k) x
  refine ⟨con, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change tube.Layer i (D 2 _) A
    rw [d]
    exact (con_intervalIntegral (f := fun x t => vv ((w t).get .eta) x)
      (frame hi) (fun t ht => (hw t ht).eta_v)
      (ni_cv (frame hi) (hf .eta) (nf .eta) _)).mono (by simp)
  · intro x k
    rw [e, e, ← smul_eq_mul, ← intervalIntegral_smul ((ni_slice hn x).apply k)]
    exact intervalIntegral_congr fun t ht => (hw t ht).blink x k
  · intro x hx
    rw [e]
    exact intervalIntegral_eq_zero_of_uIcc fun t ht => (hw t ht).supp_eta hx
  · intro x hx p
    rw [e]
    exact intervalIntegral_eq_zero_of_uIcc fun t ht => (hw t ht).supp_ink hx p
  · intro x hx
    apply (vacant_iff (fun k => (con k).reg)).mp
    simp only [Vacant, d]
    exact ⟨intervalIntegral_eq_zero_of_uIcc fun t ht => (vacant (hw t ht) hx).1,
      intervalIntegral_eq_zero_of_uIcc fun t ht => (vacant (hw t ht) hx).2.1,
      intervalIntegral_congr fun t ht => (vacant (hw t ht) hx).2.2⟩
  · rw [avg_get hn]
    exact (mass_intervalIntegral (g := f .mer) (nf _)
      (fun t ht => (hw t ht).mass_mer)).trans (by simp)
  · rw [avg_get hn]
    exact (mass_intervalIntegral (g := f .ang) (nf _)
      (fun t ht => (hw t ht).mass_ang)).trans (by simp)

end Average

section Limit

variable {w : ℕ → State} {u : State}

private theorem lim_get (ht : TendstoUniformlyOn w u atTop univ) (k) :
    TendstoUniformlyOn (fun n => (w n).get k) (u.get k) atTop univ :=
  let L : (Var → 𝓡) →L[𝓡] 𝓡 := .proj k
  L.uniformContinuous.comp_tendstoUniformlyOn ht

private theorem lim_eq {a b : 𝓡} {f g : ℕ → 𝓡}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (h : ∀ n, f n = g n) : a = b :=
  tendsto_nhds_unique (hf.congr h) hg

private theorem flat_closed (hw : ∀ n, (w n).Flat) (ht : TendstoUniformlyOn w u atTop univ) :
    u.Flat := by
  have t k x := (lim_get ht k).tendsto_at (mem_univ x)
  constructor
  · exact fun k x θ => lim_eq (t k _) (t k _) fun n => (hw n).axis k x θ
  · exact fun k hk => funext fun x => lim_eq (t k x) tendsto_const_nhds
      fun n => congrFun ((hw n).zero k hk) x

variable [Params] [Setup] {i : 𝓡} {c : Var → ℝ} {A : ℝ}

private theorem box_closed (hi : i ∈ route.nodes) (hw : ∀ n, Box i c A (w n))
    (ht : TendstoUniformlyOn w u atTop univ) : Box i c A u := by
  have l k := con_limit (frame hi) (fun n => (hw n).con k) (lim_get ht k)
  have t x k : Tendsto (fun n => w n x k) atTop (𝓝 (u x k)) :=
    (lim_get ht k).tendsto_at (mem_univ x)
  refine ⟨fun k => (l k).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (con_limit (frame hi) (fun n => (hw n).eta_v) ((l .eta).2 _)).1
  · intro x k
    exact lim_eq (t _ k) ((t x k).const_mul _) fun n => (hw n).blink x k
  · intro x hx
    exact lim_eq (t x _) tendsto_const_nhds fun n => (hw n).supp_eta hx
  · intro x hx p
    exact lim_eq (t x _) tendsto_const_nhds fun n => (hw n).supp_ink hx p
  · intro x hx
    apply (vacant_iff (fun k => (l k).1.reg)).mp
    have d k j : Tendsto (fun n => D j ((w n).get k) x) atTop (𝓝 (D j (u.get k) x)) :=
      ((l k).2 _).tendsto_at (mem_univ x)
    exact ⟨lim_eq (d _ _) tendsto_const_nhds fun n => (vacant (hw n) hx).1,
      lim_eq (d _ _) tendsto_const_nhds fun n => (vacant (hw n) hx).2.1,
      lim_eq (d _ _) (d _ _) fun n => (vacant (hw n) hx).2.2⟩
  · exact mass_limit (fun n => (reg (hw n) _).ni) (l _).1.reg.ni (lim_get ht _)
      fun n => (hw n).mass_mer
  · exact mass_limit (fun n => (reg (hw n) _).ni) (l _).1.reg.ni (lim_get ht _)
      fun n => (hw n).mass_ang

end Limit

variable [Params] [Setup] {i : 𝓡}

/-- Narrow flat states (the box at step seams). -/
def Shelf (i : 𝓡) (u : State) : Prop := Narrow i u ∧ u.Flat

theorem narrow_box (hi : i ∈ route.nodes) : Sig.LocalBox univ (Narrow i) where
  zero := box_zero (fun k => (cost_pos hi k).le) sigma_pos.le
  add _ _ := box_add
  smul _ _ ha hu := box_smul hu ha
  bound := ⟨1, narrow_bound hi⟩
  closed _ _ := box_closed hi
  ni _ := ni
  avg _ hw hn := box_avg hi hw hn

theorem shelf_box (hi : i ∈ route.nodes) : Sig.LocalBox univ (Shelf i) where
  zero := ⟨(narrow_box hi).zero, flat_zero⟩
  add _ _ hu hv := ⟨box_add hu.1 hv.1, flat_add hu.2 hv.2⟩
  smul _ _ ha hu := ⟨box_smul hu.1 ha, flat_smul hu.2 _⟩
  bound := ⟨1, fun _ hu => narrow_bound hi hu.1⟩
  closed _ _ hw ht :=
    ⟨box_closed hi (fun n => (hw n).1) ht, flat_closed (fun n => (hw n).2) ht⟩
  ni _ hu := ni hu.1
  avg _ hw hn :=
    ⟨box_avg hi (fun t ht => (hw t ht).1) hn, flat_avg (fun t ht => (hw t ht).2) hn⟩

end

/-!
## Propagation between step seams (Paper II A5.2)

Label gauges rescale the vertical shift η, while the normalized
primitive and all other state are simply pulled along. For flat
states we can do this directly to *any later* stage, preserving
the sharp boxes. This is what allows an all-stage retarded correction.
-/

open Filter
open scoped Topology

variable [Params] [Setup] {i j k : 𝓡} {u v : State}

theorem pass_get (i j) (u : State) (p) :
    (pass i j u).get p = factor i j p • ((u.get p) ∘ tube.pull i j) :=
  rfl

theorem pull_fwd (hi : i ∈ route.steps) (x) : tube.pull i (i + 1) (route.fwd i x) = x := by
  rw [← Setup.good.pull_succ hi, Setup.good.comp (Route.src hi) (Route.dst hi) (Route.src hi),
    Setup.good.self (Route.src hi)]

theorem fwd_pull (hi : i ∈ route.steps) (x) : route.fwd i (tube.pull i (i + 1) x) = x := by
  rw [← Setup.good.pull_succ hi, Setup.good.comp (Route.dst hi) (Route.src hi) (Route.dst hi),
    Setup.good.self (Route.dst hi)]

theorem pass_fwd (hi : i ∈ route.steps) (u : State) (x k) :
    pass i (i + 1) u (route.fwd i x) k = factor i (i + 1) k * u x k := by
  rw [pass, pull_fwd hi]

theorem pass_self (hi : i ∈ route.nodes) (u : State) : pass i i u = u := by
  funext x p
  simp [pass, factor, speed_ne hi, Setup.good.self hi]

private theorem pass_pass (hi : i ∈ route.nodes) (hj : j ∈ route.nodes) (hk : k ∈ route.nodes)
    (u : State) : pass j k (pass i j u) = pass i k u := by
  funext x p
  unfold pass
  rw [Setup.good.comp hi hj hk, ← mul_assoc]
  congr 1
  by_cases hp : p = .eta
  · simp only [factor, ite_eq_left hp]
    rw [mul_comm, div_mul_div_cancel₀ (speed_ne hj)]
  · simp [factor, hp]

private theorem pass_add (i j) (u v : State) : pass i j (u + v) = pass i j u + pass i j v :=
  funext fun _ => funext fun _ => mul_add ..

private theorem pass_smul (i j) (a : 𝓡) (u : State) : pass i j (a • u) = a • pass i j u :=
  funext fun _ => funext fun _ => mul_left_comm ..

section

variable (hi : i ∈ route.nodes) (hj : j ∈ route.nodes) (hij : i ≤ j)
include hi hj hij

private theorem vv_comp {f : Lab → 𝓡} (hf : Regular f)
    (hz : ∀ x, route.level i x < 2 → vv f x = 0) (x) :
    vv (f ∘ tube.pull i j) x = speed j / speed i * vv f (tube.pull i j x) := by
  have d : DifferentiableAt 𝓡 (tube.pull i j) x :=
    ((Setup.good.reg hi hj).regAt univ_mem).diff
  have aux (a) (ha : vv (tube.pull i j) x = a • asymptoticUnitVec 2) :
      vv (f ∘ tube.pull i j) x = a * vv f (tube.pull i j x) := by
    unfold vv cv at *
    rw [fderiv_comp x (diff hf) d, ContinuousLinearMap.comp_apply, ha, map_smul]
    rfl
  rcases lt_or_ge (route.level i (tube.pull i j x)) 2 with hx | hx
  · obtain ⟨a, ha⟩ := Setup.good.vertical hi hj x
    rw [aux a ha, hz _ hx, mul_zero, mul_zero]
  · exact aux _ (Setup.good.vertical_clear hi hj hij hx)

theorem vertical_mer (h : Narrow i u) (x) :
    vv ((pass i j u).get .mer) x = speed j / speed i * vv (u.get .mer) (tube.pull i j x) := by
  simp only [pass_get, factor, reduceCtorEq, ite_false, one_smul]
  exact vv_comp hi hj hij (reg h _) (fun _ hy => (vacant h (hy.trans (by norm_num))).2.1) x

theorem vertical_eta (h : Narrow i u) (x) :
    vv ((pass i j u).get .eta) x = vv (u.get .eta) (tube.pull i j x) := by
  have z y (hy : route.level i y < 2) : vv (u.get .eta) y = 0 := by
    have c : ContinuousAt (route.level i) y :=
      ((routeGood.node hi).regular_level.regAt univ_mem).diff.continuousAt
    have e : u.get .eta =ᶠ[𝓝 y] (fun _ => 0) :=
      (c.eventually (gt_mem_nhds (hy.trans (by norm_num : (2 : 𝓡) < 8)))).mono
        fun _ hz => h.supp_eta hz
    simp [vv, cv, e.fderiv_eq]
  rw [pass_get, factor, ite_eq_left rfl]
  change D 2 (_ • _) _ = _
  rw [D_smul, Pi.smul_apply, smul_eq_mul]
  change _ * vv _ x = _
  rw [vv_comp hi hj hij (reg h _) z, ← mul_assoc, div_mul_div_cancel₀ (speed_ne hj),
    div_self (speed_ne hi), one_mul]

omit hij in
private theorem ratio (p) : ‖factor i j p‖ * cost i p = cost j p := by
  have h : ‖speed i / speed j‖ * (σ * ‖route.q i‖⁻¹) = σ * ‖route.q j‖⁻¹ := by
    rw [norm_div, norm_speed hi, norm_speed hj, mul_div_mul_right _ _ (Real.exp_pos _).ne']
    field_simp [(routeGood.node hi).norm_q_pos.ne']
  cases p <;> simp [factor, cost, -norm_div, h]

/-- Preservation along the tube. In particular this works for the *vacancy*
support, even where the propagation map through the holes need not be
vertically affine. -/
private theorem shelf_pass (hu : Shelf i u) : Shelf j (pass i j u) := by
  obtain ⟨h, hf⟩ := hu
  have flat : (pass i j u).Flat := by
    constructor
    · intro p x θ
      simp only [pass_get, Pi.smul_apply, Function.comp_apply, Setup.good.theta hi hj]
      rw [hf.axis p _ θ]
    · intro p hp
      simp [pass_get, hf.zero p hp]
  have con p : tube.Layer j ((pass i j u).get p) (cost j p) := by
    rw [pass_get, ← ratio hi hj p]
    exact (Setup.good.con hi hj hij (h.con p)).const_smul _
  have low {s x} (hs : s ∈ Icc 2 100) (hx : route.level j x < s) :
      route.level i (tube.pull i j x) < s :=
    lt_of_not_ge fun he => hx.not_ge (Setup.good.clear hi hj hij hs he)
  have m (p) (hp : p ≠ .eta) (hm : mass (u.get p) ≤ ‖route.q i‖ * quiet) :
      mass ((pass i j u).get p) ≤ ‖route.q j‖ * quiet := by
    rw [pass_get, factor, ite_eq_right hp, one_smul]
    refine (Setup.good.mass_le hi hj hij (h.con p)).trans
      ((mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ (routeGood.node hi).norm_q_pos.ne']
  refine ⟨⟨con, ?_, ?_, ?_, ?_, ?_, m _ (by decide) h.mass_mer, m _ (by decide) h.mass_ang⟩, flat⟩
  · rw [funext (vertical_eta hi hj hij h)]
    exact Setup.good.con hi hj hij h.eta_v
  · intro x p
    rw [pass, pass, Setup.good.neg hi hj, h.blink, mul_left_comm]
  · intro x hx
    rw [pass, h.supp_eta (low (by constructor <;> norm_num) hx), mul_zero]
  · intro x hx p
    rw [pass, h.supp_ink (low (by constructor <;> norm_num) hx), mul_zero]
  · intro x hx
    have z : vv (u.get .mer) (tube.pull i j x) = 0 :=
      (vacant h (low (by constructor <;> norm_num) hx)).2.1
    rw [curl_flat flat (con _).reg, vertical_mer hi hj hij h, z]
    simp

end

/-! ## Retarded propagator

This will feed into a simultaneous solver at all seams. Play the
dynamics with tentative data at every seam. Inject the verified
incoming datum once; sum the responses to the changes from playing,
propagated over all later seams. At a fixed point of this *retarded*
update we have the correct transfers.

Here we prove mapping properties and the seam identity for the
propagator. The sums have subpower length so they preserve the
boxes by `Sig.LocalBox.avg_isum`.
-/

abbrev StackData := 𝓡 → State

structure Stack (S : Set 𝓡) (w : StackData) : Prop where
  mem ⦃i : 𝓡⦄ : i ∈ S → Shelf i (w i)
  ni : NearlyInternalOn (Function.uncurry w) (S ×ˢ univ)

/-- The response to the incoming state. -/
def seed (u : State) : StackData := fun j => pass 0 j u

/-- Sum the propagated responses. -/
def roll (w : StackData) : StackData := fun j x =>
  isum 0 (j - 1) fun i => pass i j (w i) x

abbrev earlier (j : 𝓡) := irange 0 (j - 1)

theorem earlier_steps (hj : j ∈ route.nodes) : earlier j ⊆ route.steps :=
  fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.trans (sub_le_sub_right hj.2.2 _)⟩

omit [Params] [Setup] in
private theorem earlier_le (hi : i ∈ earlier j) : i ≤ j :=
  hi.2.2.trans (sub_le_self _ zero_le_one)

variable {w : StackData}

private theorem ni_pass {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S U}
    (nw : NearlyInternalOn (Function.uncurry w) (S ×ˢ univ)) (hs : S ⊆ route.nodes)
    {i j : X → 𝓡} {x : X → Lab} (ni : NearlyInternalOn i U)
      (nj : NearlyInternalOn j U) (nx : NearlyInternalOn x U)
    (mi : MapsTo i U S) (mj : MapsTo j U route.nodes) :
    NearlyInternalOn (fun z => pass (i z) (j z) (w (i z)) (x z)) U := by
  have np := Setup.good.pull_ni.comp ((ni.prod nj).prod nx)
    fun _ hz => ⟨⟨hs (mi hz), mj hz⟩, trivial⟩
  apply NearlyInternalOn.pi
  intro p
  have nf : NearlyInternalOn (fun z => factor (i z) (j z) p) U := by
    by_cases hp : p = .eta
    · simp only [factor, ite_eq_left hp]
      have ns := routeGood.ni_rate (ps 1)
      exact (ns.comp ni (fun _ hz => hs (mi hz))).div (ns.comp nj mj)
        fun _ hz => speed_ne (mj hz)
    · simp only [factor, ite_eq_right hp]
      exact NearlyInternalOn.const _
  exact nf.mul ((nw.comp (ni.prod np) fun _ hz => ⟨mi hz, trivial⟩).apply p)

theorem seed_stack (hu : Shelf 0 u) : Stack route.nodes (seed u) where
  mem _ hj := shelf_pass routeGood.zero_node hj hj.2.1 hu
  ni := ni_pass (w := fun _ => u)
    ((ni hu.1).comp NearlyInternalOn.id.snd (fun _ _ => trivial)) Subset.rfl
    (NearlyInternalOn.const 0) NearlyInternalOn.id.fst NearlyInternalOn.id.snd
      (fun _ _ => routeGood.zero_node) fun _ h => h.1

private theorem ni_earlier (h : Stack route.steps w) (hj : j ∈ route.nodes) (x) :
    NearlyInternalOn (fun i => pass i j (w i) x) (earlier j) :=
  ni_pass h.ni (fun _ => Route.src) NearlyInternalOn.id
    (NearlyInternalOn.const j) (NearlyInternalOn.const x)
    (fun _ hz => earlier_steps hj hz) fun _ _ => hj

theorem roll_stack (h : Stack route.steps w) : Stack route.nodes (roll w) where
  mem j hj := by
    rw [← one_smul 𝓡 (roll w j)]
    apply (shelf_box hj).avg_isum
    · intro i hi
      refine (shelf_box hj).smul ?_ ?_
      · rw [one_mul, ← routeGood.norm_N]
        exact norm_mono hj.2.1 hj.2.2
      · have he := earlier_steps hj hi
        exact shelf_pass (Route.src he) hj (earlier_le hi) (h.mem he)
    · exact ni_pass h.ni (fun _ => Route.src) NearlyInternalOn.id.fst
        (NearlyInternalOn.const j) NearlyInternalOn.id.snd
        (fun _ hz => earlier_steps hj hz.1) fun _ _ => hj
  ni := NearlyInternalOn.isum_var
    (f := fun (p : 𝓡 × Lab) i => pass i p.1 (w i) p.2)
    (ni_pass h.ni (fun _ => Route.src) NearlyInternalOn.id.snd
      NearlyInternalOn.id.fst.fst NearlyInternalOn.id.fst.snd
      (fun _ hz => earlier_steps hz.1.1 hz.2) fun _ hz => hz.1.1)
    (NearlyInternalOn.const _)
    ((NearlyInternalOn.id.fst.sub (NearlyInternalOn.const _)).congr fun _ hz =>
      cfloor_eq_self (sub_mem hz.1.1 (one_mem _)))

theorem disc_pass {u : 𝓡 → State} (h : ∀ x, Disc fun z => u z x) (i j x) :
    Disc fun z => pass i j (u z) x :=
  Disc.pi fun p => (Disc.const (factor i j p)).mul ((h _).apply p)

theorem disc_roll {w : 𝓡 → StackData} (h : ∀ z, ‖z‖ < 1 → Stack route.steps (w z))
    (hp : ∀ i ∈ route.steps, ∀ x, Disc fun z => w z i x) (hj : j ∈ route.nodes) (x) :
    Disc fun z => roll (w z) j x :=
  Disc.isum (f := fun z i => pass i j (w z i) x)
    (fun i hi => disc_pass (hp i (earlier_steps hj hi)) _ _ _)
    (fun z hz => ni_earlier (h z hz) hj x)

theorem roll_zero (w : StackData) : roll w 0 = 0 := by
  funext x
  exact isum_empty (eq_empty_iff_forall_notMem.mpr fun _ hi =>
    (sub_lt_self (0 : 𝓡) zero_lt_one).not_ge (hi.2.1.trans hi.2.2))

private def weight (j k : 𝓡) : (Var → 𝓡) →ₗ[𝓡] (Var → 𝓡) where
  toFun v p := factor j k p * v p
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

private theorem pass_roll (h : Stack route.steps w)
    (hj : j ∈ route.nodes) (hk : k ∈ route.nodes) (x) :
    pass j k (roll w j) x = isum 0 (j - 1) fun i => pass i k (w i) x :=
  (isum_linear (ni_earlier h hj (tube.pull j k x)) (weight j k)).symm.trans
    (isum_congr fun _ hi => congrFun (pass_pass (Route.src (earlier_steps hj hi)) hj hk _) x)

private theorem roll_step (h : Stack route.steps w) (hj : j ∈ route.steps) :
    roll w (j + 1) = pass j (j + 1) (roll w j + w j) := by
  funext x
  rw [pass_add, Pi.add_apply, pass_roll h (Route.src hj) (Route.dst hj)]
  have n := ni_earlier h (Route.dst hj) x
  unfold earlier at n
  rw [add_sub_cancel_right] at n
  unfold roll
  rw [add_sub_cancel_right]
  exact isum_last hj.1 hj.2.1 n

/-- Seam identity for incoming state propagated plus scaled retarded responses. -/
theorem causal_step (h : Stack route.steps w) {n : StackData} {δ : 𝓡}
    (e : ∀ k ∈ route.nodes, n k = seed u k + δ • roll w k)
    (hj : j ∈ route.steps) : n (j + 1) = pass j (j + 1) (n j + δ • w j) := by
  rw [e _ (Route.dst hj), e _ (Route.src hj), add_assoc, ← smul_add, pass_add,
    pass_smul, roll_step h hj]
  unfold seed
  rw [pass_pass routeGood.zero_node (Route.src hj) (Route.dst hj)]

/-! The box for the fixed point. Include joint near-internality
over all seams. -/

open Sig (Panel)
open Sig.Panel

def rack : Sig.Panel StackData :=
  family route.nodes fun _ => field univ (Var → 𝓡)

theorem rack_plot {v : 𝓡 → StackData} :
    rack.plot v ↔ ∀ i ∈ route.nodes, ∀ x, Disc fun z => v z i x := by
  simp [rack, Sig.Plot]

theorem rack_same {u v : StackData} (h : rack.same u v) (hi : i ∈ route.nodes) :
    u i = v i :=
  funext fun x => h ⟨⟨i, hi⟩, ⟨x, trivial⟩⟩

theorem rack_box : rack.Box (Stack route.nodes) where
  zero := ⟨fun _ hi => (shelf_box hi).zero, NearlyInternalOn.const _⟩
  add _ _ hu hv := ⟨fun _ hi => (shelf_box hi).add (hu.mem hi) (hv.mem hi), hu.ni.add hv.ni⟩
  smul _ _ ha hu :=
    ⟨fun _ hi => (shelf_box hi).smul ha (hu.mem hi), (NearlyInternalOn.const _).smul hu.ni⟩
  bound := ⟨1, fun _ h => family_small.mpr fun _ hi =>
    field_small.mpr (narrow_bound hi (h.mem hi).1)⟩
  closed w v h ht := by
    refine ⟨?_, niOn_of_tendstoUniformlyOn (fun n => (h n).ni) ?_⟩
    · intro i hi
      exact (shelf_box hi).closed (fun n => (h n).mem hi) (field_unif.mp (ht.eval hi))
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε he
      filter_upwards [ht _ (half_pos he)] with n hn p hp
      rw [dist_comm, dist_eq_norm]
      exact (hn ⟨⟨_, hp.1⟩, ⟨_, hp.2⟩⟩).trans_lt (half_lt_self he)

end HarmonicTransfer.FoldingLayer.Dyn.Solver

end

end OAI.MathematicalPhysics.NavierStokes
