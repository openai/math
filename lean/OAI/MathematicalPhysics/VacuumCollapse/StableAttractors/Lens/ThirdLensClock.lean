module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensEnter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT

/-!
# Clock for observing a leg

One-leg optical estimates in clock coordinates (ELens.9).
Through the main shutter take a clock adapted to the ribbon phase,
blending to plain cylinder time in an outer buffer. The resulting
spacetime clock has soft derivative costs everywhere along the ray;
more importantly, as a ray coordinate it allows sharp differentiated
bounds on the launch dependence of **all** the observations in
`Resection`, including the metric, parallel transport and pose at the
given clock. The main result concluding the abstract single-leg
analysis is `survey`.

* `Tick`: local admissibility (end-time as a coordinate).
* `Signal`: optical caps in a parameter, leading to `Bright` when the
  clock also fits the caps along the ray.
* `Noon`: clock estimates for the easier case of isotropic caps; also
  handles smooth blending of clocks.
* `clockOf`: deterministic lens clock, using guide-time at uncorrected
  ribbon-null coordinate, blended to cylinder time. Along the ray,
  corrected and uncorrected coordinates differ by a very small symbol,
  giving `Inside.short_bright` from the `Inside.signal` estimates
  (corrected coordinate as parameter). In the buffer the ray has the
  easier `ClearFlight` isotropic costs, and we apply the blended `Noon`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

local infix:50 " ≲ " => StableAttractors.Ep.K.g.Dom

noncomputable section
open scoped Dominance EvRW VDom

open scoped Accelerate
public section
open scoped Est

section
open Ep Filter Topology Gauge

/-! ### Clock change of variables -/

@[expose] def adjust (T : Shot → ℝ) (q : Shot) : Shot := (T q, q.2)
abbrev ticker : Shot.Index := .inl ()

section
variable {T : Shot → ℝ} {q : Shot}

lemma adjD (d : DifferentiableAt ℝ T q) (v : Shot) :
    fderiv ℝ (adjust T) q v = (fderiv ℝ T q v, v.2) :=
  DFunLike.congr_fun (d.hasFDerivAt.prodMk
    (ContinuousLinearMap.snd ℝ ℝ Pose).hasFDerivAt).fderiv v

lemma adjD_tick (d : DifferentiableAt ℝ T q) (a : ℝ) :
    fderiv ℝ (adjust T) q (a, 0) = (a * pd ticker T q, 0) := by
  rw [adjD d, show ((a, 0) : Shot) = a • axis Shot ticker by
    change _ = a • ((1, 0) : Shot)
    simp, map_smul]
  exact Prod.ext rfl (smul_zero _)

lemma adj_bij (d : DifferentiableAt ℝ T q) (p : pd ticker T q ≠ 0) :
    Function.Bijective (fderiv ℝ (adjust T) q) := by
  have i : Function.Injective (fderiv ℝ (adjust T) q) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨a, b⟩ h
    have e := h
    rw [adjD d] at e
    have z : b = 0 := congrArg Prod.snd e
    subst b
    rw [adjD_tick d] at h
    exact Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_right p) rfl
  exact ⟨i, (LinearMap.injective_iff_surjective (f :=
    (fderiv ℝ (adjust T) q).toLinearMap)).mp i⟩
end

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma uc_inverse [FiniteDimensional ℝ E]
    {f : ℋ (E → F)} {x : ℋ E}
    (h : UCAt ⊤ f x) (d : Ev (Function.Bijective (fderiv ℝ f x))) :
    ∃ g : ℋ (F → E), UCAt ⊤ g (f x) ∧
      Ev (g (f x) = x) ∧ Ev (f ∘ g =ᶠ[𝓝 (f x)] id) := by
  have a : Ev (∃ g : F → E, g ∘ f =ᶠ[𝓝 x] id ∧ f ∘ g =ᶠ[𝓝 (f x)] id) := by
    evt [h.ev_one le_top, d] with h d
    let L := (LinearEquiv.ofBijective
      (fderiv ℝ f x).toLinearMap d).toContinuousLinearEquiv
    have e : HasFDerivAt f L.toContinuousLinearMap x := (h.diff le_rfl).hasFDerivAt
    have s := h.hasStrictFDerivAt' e (by decide)
    exact ⟨_, s.eventually_left_inverse, s.eventually_right_inverse⟩
  obtain ⟨g, b⟩ := Ev.exists_iff.mp a
  have l := b.mono (fun z => z.1)
  exact ⟨g, h.inverse le_top d l, l.mono (fun z => z.self_of_nhds), b.mono (fun z => z.2)⟩

end

/-- Usable as a coordinate in place of target time. -/
structure Tick (T : ℋ (Shot → ℝ)) (q : ℋ Shot) : Prop where
  uc : UCAt ⊤ T q
  rate : K.Mag 0 (pd ticker T q)
  pos : Ev (0 < pd ticker T q)

variable {q : ℋ Shot} {T : ℋ (Shot → ℝ)}

namespace Tick
variable (h : Tick T q)
include h

lemma adjust_uc : UCAt ⊤ (adjust T) q :=
  h.uc.prod (fun _ _ => by evt []; est)

lemma bij : Ev (Function.Bijective (fderiv ℝ (adjust T) q)) := by
  evt [h.uc.diff le_top, h.pos] with d b
  exact adj_bij d b.ne'

lemma descend_uc
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Shot → E)} (d : UCAt ⊤ (f ∘ adjust T) q) :
    UCAt ⊤ f (adjust T q) := by
  obtain ⟨g, b, e, r⟩ := uc_inverse h.adjust_uc h.bij
  have a : UCAt ⊤ (f ∘ adjust T) (g (adjust T q)) := by evrw [e]; exact d
  refine (a.comp b).congr ?_
  evt [r]
  exact r.mono fun _ x => congrArg f x.symm

lemma descend {S : ℋ (Shot → ℝ)} (s : Tick (S ∘ adjust T) q) :
    Tick S (adjust T q) := by
  have u := h.descend_uc s.uc
  have e : Ev (pd ticker (S ∘ adjust T) q = pd ticker T q * pd ticker S (adjust T q)) := by
    evt [u.diff le_top, h.adjust_uc.diff le_top, h.uc.diff le_top] with d b t
    have a : fderiv ℝ (adjust T) q (axis Shot ticker) = pd ticker T q • axis Shot ticker := by
      rw [show axis Shot ticker = (1, 0) by rfl, adjD_tick t]
      simp
    rw [pd, fderiv_comp _ d b, ContinuousLinearMap.comp_apply, a, map_smul]
    rfl
  refine ⟨u, by dominance only [e, h.rate, s.rate], ?_⟩
  evt [e, h.pos, s.pos] with e a b
  rw [e] at b
  exact pos_of_mul_pos_right b a.le

end Tick

structure Snug (A Y : ℋ ℝ) : Prop where
  ne : Ev (A ≠ 0)
  fast : Y ≲ A

variable {A Y : ℋ ℝ}

lemma self_fits : K.g.Fits ⊤ id q (Shot.rates A Y) (Shot.rates A Y) := Fits.id

lemma tick_box
    (d : K.g.Fits ⊤ (adjust T) q (Shot.rates A Y) (Shot.rates A Y))
    (h : Tick T q) {v : ℋ Shot} {r : ℋ ℝ}
    (b : K.g.Box (Shot.rates A Y) (fderiv ℝ (adjust T) q v) r) :
    K.g.Box (Shot.rates A Y) v r := by
  have a : K.g.Box (fun _ => Y) v.2 r :=
    b.snd.congr (by evt [h.uc.diff le_top] with t; rw [adjD t])
  have p := (b.sub (d.fderiv_box le_top (Box.zero.prodMk a))).fst
  have c : K.g.Box (fun _ => A) (v.1 * pd ticker T q) r := by
    refine p.congr ?_
    evt [h.uc.diff le_top] with t
    rw [← map_sub, show v - (0, v.2) = (v.1, 0) by ext <;> simp, adjD_tick t]
  refine Box.prodMk ?_ a
  intro i
  change A * v.1 ≲ r
  have e : A * (v.1 * pd ticker T q) ≲ r := c ()
  dominance only [e, h.rate]

/-- Inverting a change of clock preserves costs: triangular map and the
tick rate controls the differential in the ticking direction. -/
lemma tick_inv
    (h : Tick T q)
    (d : K.g.Fits ⊤ (adjust T) q (Shot.rates A Y) (Shot.rates A Y)) :
    ∃ g : ℋ (Shot → Shot),
      K.g.Fits ⊤ g (adjust T q) (Shot.rates A Y) (Shot.rates A Y) ∧
      Ev (g (adjust T q) = q) ∧
      Ev (adjust T ∘ g =ᶠ[𝓝 (adjust T q)] id) := by
  obtain ⟨g, u, e, r⟩ := uc_inverse h.adjust_uc h.bij
  refine ⟨g, Fits.inverse (g := adjust T) ?_ u r ?_, e, r⟩
  · evrw [e]; exact d
  · intro _ v s b
    evrw [e] at b; exact tick_box d h b

lemma Snug.bound (s : Snug A Y) (i) : Shot.rates A Y i ≲ A := by
  cases i
  · exact Dom.refl
  · exact s.fast

lemma Snug.jac (s : Snug A Y) {g : ℋ (Shot → Shot)}
    (d : K.g.Fits ⊤ g q (Shot.rates A Y) (Shot.rates A Y))
    (e : Ev (Prod.snd ∘ g =ᶠ[𝓝 q] Prod.snd)) (i) :
    K.g.Sym ⊤ (pd i g) q (Shot.rates A Y) 1 := by
  refine ((((d.fst.drift s.ne).pd i le_top).mono
    (by dominance only [s.ne, s.bound i])).prodMk
      (Sym.fixed (axis Shot i).2)).congr ?_
  evt [d.fst.uc.ev_one le_top, e] with u e
  have b : g =ᶠ[𝓝 q] adjust (Prod.fst ∘ g) :=
    e.mono fun _ he => Prod.ext rfl he
  filter_upwards [u.eventually (by decide), b.fderiv (𝕜 := ℝ)] with y uy ey
  rw [pd, ey]
  exact adjD (CAt.diff uy le_rfl) _

/-! ### Bright data from a signal -/

@[expose] def sight (g : Field) (s : ℝ) (T : Shot → ℝ) := Shot.pt g s ∘ adjust T

/-- Ray estimates in parameterized time (end time is T u z). -/
structure Signal (g : ℋ Field) (s : ℋ ℝ) (T : ℋ (Shot → ℝ)) (q : ℋ Shot)
    (A Y : ℋ ℝ) : Prop extends Traces g s (T q) q.2 where
  tick : Tick T q
  uc : UCAt ⊤ (sight g s T) q
  jac (i) : K.g.Sym ⊤ (pd i (sight g s T)) q (Shot.rates A Y) 1
  cov : K.g.Sym ⊤ (fun y => (Shot.pose g s (adjust T y)).2) q (Shot.rates A Y) 1
  metric : K.g.Sym ⊤ (g ∘ sight g s T) q (Shot.rates A Y) 1
  par : K.g.Sym ⊤ (Shot.par g s ∘ adjust T) q (Shot.rates A Y) 1

variable {g : ℋ Field} {s : ℋ ℝ} {C : ℋ (X 4 → ℝ)}

lemma Signal.pose (h : Signal g s T q A Y) :
    UCAt ⊤ (Shot.pose g s) (adjust T q) := by
  apply h.tick.descend_uc
  refine UCAt.prod ?_ h.cov.uc
  intro n hn
  evt [h.uc n hn] with a
  have b : CAt n (fun y => X.tail (sight g s T y)) q := by est
  simpa only [sight, Function.comp_apply, Shot.pt, Ray.event, X.tail_cons] using! b

/-- When a spacetime clock also fits in these parameters, we can
reparametrize by that clock without losing the signal estimates
(in particular on the Jacobian). -/
lemma Signal.bright (h : Signal g s T q A Y)
    (a : Snug A Y)
    (t : Tick (C ∘ sight g s T) q)
    (d : K.g.Drift ⊤ (C ∘ sight g s T) q (Shot.rates A Y) A⁻¹)
    (c : ¬ K.Lo 0 (C (sight g s T q)-T q)) :
    Bright g C s (T q) q.2 A Y := by
  have u := h.tick.descend (S := Shot.read g s C) t
  refine ⟨h.toTraces, c, u.pos, u.rate, u.uc, h.pose, ?_⟩
  obtain ⟨w, f, l, r⟩ := tick_inv t (d.fits_inv.prodMk self_fits.snd)
  refine ⟨adjust T ∘ w, adjust (C ∘ sight g s T) q, ?_, ?_⟩
  · evt [l]; rw [Function.comp_apply, l]; rfl
  let p : ℋ Shot := adjust (C ∘ sight g s T) q
  have e : Ev (Prod.snd ∘ w =ᶠ[𝓝 p] Prod.snd) :=
    r.mono fun b => b.mono fun _ c => (congrArg Prod.snd c :)
  have h' : Signal g s T (w p) A Y := by unfold p; evrw [l]; exact h
  exact {
    ok := r.mono fun b => b.mono fun _ c => ⟨congrArg Prod.fst c, (congrArg Prod.snd c :)⟩
    uc := h'.tick.adjust_uc.comp f.uc
    jac := fun i => f.pd_chain h'.uc h'.jac (a.jac f e i)
    cov := f.then_sym h'.cov
    metric := f.then_sym h'.metric
    par := f.then_sym h'.par }

variable {t : ℋ ℝ} {z : ℋ Pose}

lemma fst_tick : Tick Prod.fst q := by
  have e : Ev (pd ticker Prod.fst q = 1) := by
    evt []
    exact DFunLike.congr_fun (ContinuousLinearMap.fst ℝ ℝ Pose).hasFDerivAt.fderiv _
  exact ⟨fun _ _ => by evt []; est, by evrw [e]; dominance, e.mono fun b => b.symm ▸ zero_lt_one⟩

lemma ClearFlight.event (h : ClearFlight g s t z A) (a : Ev (A ≠ 0)) :
    K.g.Drift ⊤ (Shot.pt g s) (t, z) (fun _ => A) A⁻¹ := by
  have f := (self_fits (A := A) (Y := A) (q := (t, z))).fst.drift a
  simp only [iso_rates, id] at f
  apply Drift.pi
  intro i
  cases i using Fin.cases with
  | zero => exact f
  | succ i => exact h.pose.fst.apply i

lemma ClearFlight.signal (h : ClearFlight g s t z A)
    (a : (1 : ℋ ℝ) ≲ A) :
    Signal g s Prod.fst (t, z) A A := by
  have d := h.event (by dominance)
  refine ⟨h.toTraces, fst_tick, d.uc, ?_, ?_, ?_, ?_⟩ <;> simp only [iso_rates]
  · intro i
    exact (d.pd i le_top).mono (by dominance)
  · exact (h.pose.snd.mono (by dominance)).sym
      (Dom.of_len (Scale.Bd.zero_iff.mp h.freq.1))
  · exact d.fits_inv.then_sym h.metric
  · exact h.par

lemma Bright.cost (h : Bright g C s t z A Y) {A' Y'}
    (a : A ≲ A') (b : Y ≲ Y') : Bright g C s t z A' Y' := by
  refine ⟨h.toTraces, h.clock, h.pos, h.rate, h.read, h.pose, ?_⟩
  obtain ⟨F, x, e, r⟩ := h.germ
  have c (i) : Shot.rates A Y i ≲ Shot.rates A' Y' i := by
    cases i; exact a; exact b
  exact ⟨F, x, e, r.ok, r.uc, fun i => (r.jac i).cost c,
    r.cov.cost c, r.metric.cost c, r.par.cost c⟩

lemma Bright.pt_uc (h : Bright g C s t z A Y) : UCAt ⊤ (Shot.pt g s) (t, z) := by
  intro n hn
  evt [h.pose n hn] with u
  unfold Shot.pt Ray.event
  est

lemma Bright.section_at (h : Bright g C s t z A Y)
    (e : Ev (q = (Shot.read g s C (t, z), z))) :
    ∃ F : ℋ (Shot → Shot), Ev (F q = (t, z)) ∧ Resection g C s F q A Y := by
  obtain ⟨F, w, a, k⟩ := h.germ
  have b : Ev (q = w) := by
    evt [e, a, k.ok] with e a b
    have c := b.self_of_nhds
    rw [a] at c
    exact e.trans (Prod.ext c.1 c.2)
  evrw [b]
  exact ⟨F, a, k⟩

lemma Bright.congr_clock {C' : ℋ (X 4 → ℝ)}
    (h : Bright g C s t z A Y) (c : Ev (C' =ᶠ[𝓝 (Shot.pt g s (t, z))] C)) :
    Bright g C' s t z A Y := by
  have e : Ev (Shot.read g s C' =ᶠ[𝓝 (t, z)] Shot.read g s C) := by
    evt [h.pt_uc.continuous, c] with b c
    exact b.eventually c
  have f : Ev (pd ticker (Shot.read g s C') (t, z) = pd ticker (Shot.read g s C) (t, z)) :=
    e.mono (fun x => pd_congr ticker x)
  refine ⟨h.toTraces, ?_, ?_, ?_, h.read.congr e, h.pose, ?_⟩
  · evrw [e.mono (fun x => x.self_of_nhds)]; exact h.clock
  · evt [h.pos, f] with p f; exact f.symm ▸ p
  · evrw [f]; exact h.rate
  · obtain ⟨F, q, a, b⟩ := h.germ
    refine ⟨F, q, a, { b with ok := ?_ }⟩
    evt [a, b.ok, b.uc.continuous, e] with a ok d e
    rw [← a] at e
    filter_upwards [ok, d.eventually e] with x h hx
    exact ⟨hx.trans h.1, h.2⟩

end

open scoped PD
open Gauge Ep Filter Topology

/-! ### Regular clocks and blending -/

@[expose] def dial (a b r t : ℝ) :=
  Real.smoothTransition (1 + r⁻¹ * (t-a)) * Real.smoothTransition (1 + r⁻¹ * (b-t))

/-- Blend a special clock into cylinder time on an interval of interest. -/
@[expose] def blend (C : X 4 → ℝ) (a b r : ℝ) (x : X 4) :=
  x 0 + dial a b r (x 0) * (C x - x 0)

lemma blend_inner {C : X 4 → ℝ} {a b r : ℝ} {x : X 4} (p : 0 < r)
    (h : x 0 ∈ Set.Ioo a b) : blend C a b r =ᶠ[𝓝 x] C := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually (isOpen_Ioo.mem_nhds h)]
    with y hy
  unfold blend dial
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le]
  · ring
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hy.2.le))
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hy.1.le))

lemma blend_outer {C : X 4 → ℝ} {a b r : ℝ} {x : X 4} (p : 0 < r)
    (h : x 0 ∉ Set.Icc (a-r) (b+r)) :
    blend C a b r =ᶠ[𝓝 x] fun z => z 0 := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (isClosed_Icc.isOpen_compl.mem_nhds h)] with y hy
  unfold blend dial
  rcases not_and_or.mp hy with h|h
  · rw [Real.smoothTransition.zero_of_nonpos, zero_mul, zero_mul, add_zero]
    field_simp; linarith
  · rw [Real.smoothTransition.zero_of_nonpos (x := 1 + r⁻¹ * (b-y 0)), mul_zero, zero_mul, add_zero]
    field_simp; linarith

variable {r : ℋ ℝ}

lemma dial_sym (a b t : ℋ ℝ) (p : Ev (r ≠ 0)) :
    K.g.Sym ⊤ (dial a b r) t (fun _ => r⁻¹) 1 := by
  have d : K.g.Drift ⊤ id t (fun _ => r⁻¹) (r⁻¹)⁻¹ :=
    Fits.id.drift (by dominance)
  exact ((Drift.add (Drift.const _) ((d.sub (.const a)).fits_inv.scaled ())).smoothTransition.mul
    (Drift.add (Drift.const _) (((Drift.const b).sub d).fits_inv.scaled ())).smoothTransition).mono
      (by dominance)

lemma dial_Icc (a b r t : ℝ) : dial a b r t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

/-- A regular clock along a ray (locally, at an endpoint). -/
structure Noon (C : ℋ (X 4 → ℝ)) (g : ℋ Field) (s : ℋ ℝ)
    (q : ℋ Shot) (a : ℋ ℝ) : Prop where
  drift : K.g.Drift ⊤ C (Shot.pt g s q) (fun _ => a) a⁻¹
  tick : Tick (Shot.read g s C) q
  gap : ¬ K.Lo 0 (a * (C (Shot.pt g s q) - q.1))

private lemma average_pos (u w v e : ℋ ℝ) (hu : K.Mag 0 u) (p : Ev (0 < u))
    (hw : Ev (w ∈ Set.Icc (0:ℝ) 1)) (he : ¬ K.Lo 0 e)
    (hv : Ev (v = 1 + (e + w * (u-1)))) :
    K.Mag 0 v ∧ Ev (0 < v) := by
  have b : Ev (min 1 u ≤ v - e ∧ v - e ≤ max 1 u) := by
    evt [hw, hv]
    have b : (1-w) • (1:ℝ) + w • u ∈ Set.uIcc 1 u :=
      convex_uIcc _ _ Set.left_mem_uIcc Set.right_mem_uIcc
        (sub_nonneg.mpr hw.2) hw.1 (sub_add_cancel ..)
    rwa [show v-e = (1-w) • (1:ℝ) + w • u by rw [hv]; simp only [smul_eq_mul]; ring]
  constructor <;> vdom [b, hu, p, he]

variable {C : ℋ (X 4 → ℝ)} {g : ℋ Field} {s : ℋ ℝ} {q : ℋ Shot}

/-- Blend toward cylinder time by cutoff on scale `r`. Because the
clock gap is small compared to `r`, the tick rate is to leading
order a convex combination. -/
lemma Noon.blended (h : Noon C g s q r⁻¹)
    (a b : ℋ ℝ) (p : Ev (r ≠ 0)) :
    Noon (blend C a b r) g s q r⁻¹ := by
  have d := dial_sym a b q.1 p
  constructor
  · have i : K.g.Drift ⊤ (fun x : X 4 => x 0) (Shot.pt g s q) (fun _ => r⁻¹) (r⁻¹)⁻¹ :=
      (Fits.id.drift (by dominance)).apply 0
    exact i.add (((i.fits_inv.then_sym d).mul ((h.drift.sub i).sym
      (by change _-q.1 ≲ _; dominance only [h.gap, p]))).drift.mono (by dominance))
  · change Tick (fun y => y.1 + dial a b r y.1 * (Shot.read g s C y - y.1)) q
    let v : ℋ ℝ := pd ticker
      (fun y => y.1 + dial a b r y.1 * (Shot.read g s C y - y.1)) q
    have t := h.tick
    suffices m : K.Mag 0 v ∧ Ev (0 < v) by
      refine ⟨?_, m.1, m.2⟩
      intro n hn
      evt [t.uc n hn, d.uc n hn] with x y; est
    have e := (d.pd () (l := 0) le_top).val
    refine average_pos _ (dial a b r q.1) v
      (pd () (dial a b r) q.1 * (C (Shot.pt g s q)-q.1)) t.rate t.pos
      (by evt []; exact dial_Icc ..)
      (by dominance only [p, h.gap, e]) ?_
    evt [t.uc 1 le_top, d.uc 1 le_top] with x y
    unfold v
    pdiff
    simp [Shot.read]
  · change ¬ K.Lo 0 (r⁻¹ * ((q.1 + dial a b r q.1 * (C (Shot.pt g s q)-q.1))-q.1))
    simp only [add_sub_cancel_left]
    dominance only [p, d.val, h.gap]

lemma Noon.bright (h : Noon C g s q r) {A}
    (d : ClearFlight g s q.1 q.2 A) (c : (1 : ℋ ℝ) ≲ r) (a : r ≲ A) :
    Bright g C s q.1 q.2 A A := by
  refine (d.signal (c.trans a)).bright ⟨by dominance, Dom.refl⟩ h.tick ?_ ?_
  · simp only [iso_rates]
    exact (d.event (by dominance)).fits_inv.then_drift (h.drift.raise_iso a)
  · change ¬ K.Lo 0 (C (Shot.pt g s q)-q.1)
    dominance only [c, h.gap]

lemma ClearFlight.flat {t A : ℋ ℝ} {z : ℋ Pose} (h : ClearFlight g s t z A)
    (a : (1 : ℋ ℝ) ≲ A)
    (c : Ev (C =ᶠ[𝓝 (Shot.pt g s (t, z))] fun x => x 0)) :
    Bright g C s t z A A := by
  have n : Noon (fun x => x 0) g s (t, z) A :=
    ⟨(Fits.id.drift (by dominance)).apply 0, fst_tick,
     by change ¬ K.Lo 0 (A * (t-t)); vdom []⟩
  exact (n.bright h a .refl).congr_clock c

/-! ### Clock on a leg -/

open Ribbon

variable [Epoch]

@[expose] section
open scoped Price
variable [Cur]

def tagOf (b : Tube) (t u : ℝ) := b.emb (ax u) 0 + t

def markOf (b : Tube) (t : ℝ) (x : X 4) :=
  b.back (x-X.cons t (0 : X 3)) 0

@[price_unfold] def margin := H.val ^ (-0.2:ℝ)

/-- A clock based on the original, uncorrected chart. -/
def clockOf (b : Tube) (t : ℝ) : X 4 → ℝ :=
  blend (tagOf b t ∘ markOf b t)
    (tagOf b t (-7.55*shutter)) (tagOf b t (7.55*shutter)) margin
end

end

namespace Lab
open Gauge Ep Filter Topology Ribbon

variable [Epoch]

lemma margin_pos [Cur] : 0 < margin := Real.rpow_pos_of_pos H.pos _

lemma OpenU.edge (c : ℝ) (hc : |c| < 7.7 := by norm_num) : OpenU (c * shutter) :=
  ⟨_, hc, by evt []; rw [shutter, abs_mul, abs_of_pos (Real.rpow_pos_of_pos H.pos _)]⟩

lemma early_u : OpenU (-7.55 * shutter) := OpenU.edge _
lemma late_u : OpenU (7.55 * shutter) := OpenU.edge _

variable [Lab]

section
variable [Cur]
def tag := tagOf tube design.t
def hand := markOf tube design.t
def shortHand := tag ∘ hand
def early := tag (-7.55*shutter)
def late := tag (7.55*shutter)
def clock := blend shortHand early late margin
end

variable {x : ℋ (X 4)} {u v : ℋ ℝ}

lemma tag_eq [Cur] : tag = fun u => wall u 0 := by
  funext u
  rw [wall, Focus.guide, Tube.mapX, turn_ax]
  rfl

variable [Ladder] [Ready] {t : ℋ ℝ} {z : ℋ Pose}

/-! ### Signal on the interior zone -/

def flash [Cur] := Shot.rates fire L⁻¹

namespace Inside
open Extensions
variable (h : Inside u z)
include h

lemma fits : K.g.Fits ⊤ openShot (u, z) flash rates :=
  h.toStarts.fits u fire

lemma traj :
    K.g.Drift ⊤ (showAt ∘ openShot) (u, z) flash L :=
  h.fits.then_drift h.core.traj_drift

lemma clock_rate : Ev (pd ticker now (u, z) = stride (u, enter z) 0) := by
  have d : UCAt ⊤ now (u, z) := (h.traj.apply 0).uc
  evt [d.diff le_top, h.core.traj_vel] with d v
  exact d.along_left.unique (hasDerivAt_pi.mp v 0)

lemma tick : Tick now (u, z) := by
  refine ⟨(h.traj.apply 0).uc, ?_, ?_⟩
  · evrw [h.clock_rate]; exact h.core.stepped.time_speed
  · evt [h.clock_rate, h.core.stride_positive] with a b; rwa [a]

lemma sight_eq : Ev (sight realG design.start now =ᶠ[𝓝 (u, z)] showAt ∘ openShot) := by
  evt [h.itinerary] with a
  filter_upwards [a] with p b
  unfold sight adjust Shot.pt Shot.pose now
  dsimp only [Function.comp_apply]
  rw [b.pose, emit_event]

lemma near {P : ℋ (Shot → Prop)}
    (d : ∀ x : ℋ Shot, Inside x.1 x.2 → Ev (P x)) :
    Ev (∀ᶠ x in 𝓝 (u, z), P x) := by
  apply near_ev (r := L) (by pay [])
  intro x b
  have c : x.1-u ≲ L := b.fst
  exact d x ⟨h.toStarts.shift b.snd, h.u.add _ (by pay [c])⟩

lemma tick_jac :
    Ev (pd ticker (sight realG design.start now) (u, z) = stride (openShot (u, z))) := by
  evt [h.sight_eq, h.traj.uc.diff le_top, h.core.traj_vel] with a d v
  rw [pd, a.fderiv_eq]
  exact d.along_left.unique v

lemma signal : Signal realG design.start now (u, z) fire L⁻¹ := by
  have d := h.traj.congr h.sight_eq
  refine ⟨h.traces, h.tick, d.uc, ?_, ?_, ?_, ?_⟩
  · rintro (_|i)
    · refine (h.fits.then_sym h.core.stride_symbol).congr (h.near ?_)
      exact fun _ a => a.tick_jac
    · exact (d.pd _ le_top).mono (by change L*L⁻¹ ≲ 1; pay)
  · refine (h.fits.then_sym h.core.emit_cov).congr ?_
    evt [h.itinerary] with a
    exact a.mono fun _ b => congrArg Prod.snd b.pose
  · refine (h.fits.then_sym h.core.traj_metric).congr ?_
    evt [h.sight_eq] with a
    exact a.mono fun _ b => congrArg realG b
  · refine (h.fits.then_sym h.core.via).congr ?_
    evt [h.itinerary] with a
    exact a.mono fun _ b => b.par

end Inside

/-! ### Regularity of the tag and hand -/

namespace Disk
variable (h : Disk x)
include h

lemma hand_patch : Ev (hand ∘ patch =ᶠ[𝓝 x] fun y => y 0) := by
  evt [h.gc.back] with a
  filter_upwards [a] with y b
  rw [Function.comp_apply, hand, markOf, patch, offset, add_sub_cancel_right, b]
  rfl

lemma patch_drift :
    K.g.Drift ⊤ patch x (fun _ => soft) soft⁻¹ :=
  Drift.of_pd_top h.gc.uc_patch fun i => Sym.pi fun j =>
    ((h.gc.jac_patch.apply j).apply i).mono (by pay [])

lemma patch_rank : Rank (fderiv ℝ patch x) := by
  intro v d
  simp_rw [← jac_mv]
  exact ((Scale.Bd.zero_iff.mpr h.gc.jac_patch.val).mat_inv₀ h.gc.rank.2).lo_mv
    (by dominance only [h.gc.rank]) d.2

lemma hand_drift :
    K.g.Drift ⊤ hand (patch x) (fun _ => soft) soft⁻¹ := by
  obtain ⟨i, uc, e, r⟩ := uc_inverse h.patch_drift.uc h.patch_rank.bij
  have d : K.g.Drift ⊤ i (patch x) (fun _ => soft) soft⁻¹ := by
    refine Drift.inverse (g := patch) ?_ (by pay []) uc r (fun v => ?_)
    · evrw [e]; exact h.patch_drift
    · evrw [e]; exact h.patch_rank.lower v
  refine (d.apply 0).congr ?_
  evt [uc.continuous, h.hand_patch, e, r] with c a e r
  rw [← e] at a
  filter_upwards [c.eventually a, r] with y m n
  rw [← m]; exact congrArg hand n.symm

end Disk

namespace OpenU
variable (h : OpenU u)
include h

lemma tagged :
    K.g.Drift ⊤ tag u (fun _ => soft) soft⁻¹ := by
  simp_rw [tag_eq]
  refine ((?_ : K.g.Drift ⊤ ax u (fun _ => soft) soft⁻¹).fits_inv.then_drift
    h.axis.patch_drift).apply 0
  apply Drift.pi
  intro i; cases i using Fin.cases
  · exact Fits.id.drift (by pay [])
  · exact Drift.const _

lemma tag_speed : Ev (HasDerivAt tag (walk u 0) u) := by
  evt [h.wall_rate] with r
  rw [tag_eq]
  exact hasDerivAt_pi.mp r 0

lemma tag_sub (d : OpenU v) :
    ∃ k : ℋ ℝ, K.Mag 0 k ∧ Ev (0 < k) ∧ Ev (tag v - tag u = k * (v-u)) := by
  have c : Ev (∀ x ∈ Set.uIcc u v, HasDerivAt tag (walk x 0) x) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun b => (h.between d b).tag_speed
  obtain ⟨x, e⟩ := Ev.exists_iff.mp (c.mono fun t => mvt_uIcc t)
  have dx := h.between d (e.mono fun z => z.1)
  exact ⟨_, dx.walk_size, dx.walk_pos, e.mono fun z => z.2⟩

lemma close_tag : tag u - design.t ≲ shutter := by
  simp_rw [tag_eq]
  exact h.wall_gap.coord 0
end OpenU

/-! ### The special clock on the inside zone -/

def faceTime [Cur] := sight realG design.start now
def shown [Cur] := hand ∘ faceTime

namespace Inside
variable (h : Inside u z)
include h

lemma close_tag : tag u - now (u, z) ≲ L := by
  simp_rw [tag_eq]
  exact h.core.stepped.wall_gap.switch.coord 0

lemma corrected :
    Ev (faceTime (u, z) = patch (correct (loc (step (openShot (u, z)))))) :=
  h.sight_eq.mono fun a => a.self_of_nhds

lemma hand_eq :
    Ev (shown (u, z)-u = nudge (loc (step (openShot (u, z)))) 0) := by
  evt [h.corrected, h.core.stepped.disk.corrected.hand_patch] with a b
  rw [shown, Function.comp_apply, a, ← Function.comp_apply (f := hand) (g := patch),
    openShot, b.eq_of_nhds, correct, Pi.add_apply, loc0]
  exact add_sub_cancel_left _ _

lemma hand_tiny :
    K.g.Sym ⊤ (fun y => shown y-y.1) (u, z) flash (ℓ ^ (3.498:ℝ)) :=
  ((h.fits.then_sym (h.core.step_fits.then_sym (h.core.stepped.fits.then_sym
    h.core.stepped.disk.tiny))).apply 0).congr (h.near fun _ d => d.hand_eq)

lemma hand_time : OpenU (shown (u, z)) :=
  h.u.add _ (by pay! [h.hand_tiny.val])

lemma hand_flash :
    K.g.Drift ⊤ shown (u, z) flash fire⁻¹ :=
  ((h.hand_tiny.drift.mono (by pay [])).add
    (self_fits.fst.drift (by pay []))).congr
    (by evt []; exact Eventually.of_forall fun y => (sub_add_cancel _ _).symm)

lemma hand_speed :
    ¬ K.Lo 0 (pd ticker shown (u, z)-1) := by
  have p : pd ticker shown (u, z)-1 ≲ ℓ ^ (3.498:ℝ) * fire := by
    refine (h.hand_tiny.drift.pd ticker (l := 0) le_top).val.congr ?_
    evt [h.hand_flash.uc.diff le_top] with d
    unfold pd
    exact DFunLike.congr_fun
      (d.hasFDerivAt.sub (ContinuousLinearMap.fst ℝ ℝ Pose).hasFDerivAt).fderiv _
  pay [p]

lemma short_flash :
    K.g.Drift ⊤ (shortHand ∘ faceTime) (u, z) flash fire⁻¹ :=
  h.hand_flash.fits_inv.then_drift (h.hand_time.tagged.raise_iso (by pay []))

lemma short_gap :
    shortHand (faceTime (u, z))-now (u, z) ≲ L := by
  apply Dom.via _ h.close_tag
  obtain ⟨k, m, _, e⟩ := h.u.tag_sub h.hand_time
  change tag (shown (u, z)) - _ ≲ _
  evrw [e]
  pay! [m, h.hand_tiny.val]

lemma short_world :
    K.g.Drift ⊤ shortHand (faceTime (u, z)) (fun _ => soft) soft⁻¹ := by
  refine (?_ : K.g.Drift ⊤ hand (faceTime (u, z)) (fun _ => soft) soft⁻¹).fits_inv.then_drift
    h.hand_time.tagged
  evrw [h.corrected]
  exact h.core.stepped.disk.corrected.hand_drift

lemma short_tick : Tick (shortHand ∘ faceTime) (u, z) := by
  have b := h.hand_time
  have e : Ev (pd ticker (shortHand ∘ faceTime) (u, z) =
      pd ticker shown (u, z) * walk (shown (u, z)) 0) := by
    evt [h.hand_flash.uc.diff le_top, b.tag_speed] with d w
    exact DFunLike.congr_fun (w.hasFDerivAt.comp _ d.hasFDerivAt).fderiv _
  exact ⟨h.short_flash.uc, by dominance only [e, h.hand_speed, b.walk_size],
    by vdom [e, h.hand_speed, b.walk_pos]⟩

lemma noon : Noon clock realG design.start (now (u, z), z) margin⁻¹ := by
  apply Noon.blended _ _ _ (by pay [])
  exact ⟨h.short_world.raise_iso (by pay []),
    h.tick.descend (S := Shot.read realG design.start shortHand) h.short_tick,
    by change ¬ K.Lo 0 (_ * (shortHand (faceTime (u, z)) - now (u, z))); pay [h.short_gap]⟩

lemma short_bright :
    Bright realG shortHand design.start (now (u, z)) z (H.val ^ 2) L⁻¹ :=
  (h.signal.bright ⟨by pay [], by pay []⟩ h.short_tick h.short_flash
    (by change ¬ K.Lo 0 (shortHand (faceTime (u, z))-now (u, z)); pay [h.short_gap])).cost
    (by pay []) .refl

end Inside

/-! ### Coverage with buffer and final survey -/

lemma OpenU.tag_gap (a : OpenU u) (b : OpenU v) (p : Ev (u + 0.04*shutter < v)) :
    Ev (tag u + 2*margin < tag v) := by
  obtain ⟨k, m, c, e⟩ := a.tag_sub b
  vdom [m, c, e, p]

lemma Inside.margin_gap (h : Inside u z) : Ev (|tag u-now (u, z)| < margin) := by
  pay [h.close_tag]

lemma Inside.bright (h : Inside u z) (m : Ev (|u| ≤ 7.5*shutter)) :
    Bright realG clock design.start (now (u, z)) z (H.val ^ 2) L⁻¹ := by
  have a := early_u.tag_gap h.u (by vdom [m])
  have b := h.u.tag_gap late_u (by vdom [m])
  apply h.short_bright.congr_clock
  evt [a, b, h.margin_gap] with a b c
  apply blend_inner margin_pos
  change now (u, z) ∈ Set.Ioo _ _
  unfold early late
  constructor <;> linarith [(abs_lt.mp c).1, (abs_lt.mp c).2]

/-- Support region for the special clock's cutoff. -/
def SpanClock (t : ℋ ℝ) : Prop :=
  Ev (t ∈ Set.Icc (early-margin) (late+margin))

/-- On this region we have an inside representation so can reach
`Inside.noon` (and use it in boundary clearing zones). -/
lemma Starts.fills (h : Starts z) (m : SpanClock t) :
    ∃ u : ℋ ℝ, Inside u z ∧ Ev (now (u, z) = t) := by
  let a : ℋ ℝ := -7.6 * shutter
  let b : ℋ ℝ := 7.6 * shutter
  have l : Inside a z := ⟨h, OpenU.edge _⟩
  have r : Inside b z := ⟨h, OpenU.edge _⟩
  have l' := l.u.tag_gap early_u (by unfold a; vdom [])
  have r' := late_u.tag_gap r.u (by unfold b; vdom [])
  unfold SpanClock early late at m
  have ab : Ev (a ≤ b) := by unfold a b; vdom []
  have d : Ev (t ∈ Set.Icc (now (a, z)) (now (b, z))) := by
    vdom [m, l', r', l.margin_gap, r.margin_gap]
  obtain ⟨u, hu⟩ := l.u.fills r.u h.state ab d
  exact ⟨u, ⟨h, l.u.between r.u (hu.mono fun e => Set.Icc_subset_uIcc e.1)⟩, hu.mono fun e => e.2⟩

omit [Ladder] [Ready] in
lemma clock_off (m : ¬ SpanClock (x 0)) :
    Ev (clock =ᶠ[𝓝 x] fun y => y 0) :=
  (Ev.not_iff.mpr m).mono fun d => blend_outer margin_pos d

public lemma clock_flat (m : K.Lo 0 (x 0 - design.t)) :
    Ev (clockOf tube design.t =ᶠ[𝓝 x] fun y => y 0) := by
  apply clock_off
  unfold SpanClock early late
  vdom [m, early_u.close_tag, late_u.close_tag]

lemma Outside.bright {i} (h : Outside i t z) :
    Bright realG clock design.start t z (H.val ^ 2) L⁻¹ := by
  suffices b : Bright realG clock design.start t z L⁻¹ L⁻¹ from b.cost (by pay []) .refl
  by_cases m : SpanClock t
  · obtain ⟨u, d, e⟩ := h.toStarts.fills m
    have n := d.noon
    evrw [e] at n
    exact n.bright h.clear (by pay []) (by pay [])
  · exact h.clear.flat (by pay []) (clock_off m)

lemma Starts.bright (h : Starts z) (d : Ev (t ∈ Set.Icc design.start design.stop)) :
    Bright realG clock design.start t z (H.val ^ 2) L⁻¹ := by
  rcases h.zones d with ⟨u, c, m, e⟩ | ⟨_, c⟩
  · evrw [← e]; exact c.bright m
  · exact c.bright

/-- Sweep of the entire leg with a single clock. -/
public lemma survey : Leg.Sweep design realG model L (clockOf tube design.t) where
  toMimic := mimic
  bright d := (starts_launch (Scale.Bd.zero_iff.mp d)).bright
  slow d ht gap := by
    obtain ⟨i, h⟩ := (starts_launch (Scale.Bd.zero_iff.mp d)).away ht gap
    exact ⟨h.clear, clock_flat gap⟩
  shadows := leg_shadows

end Lab

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
