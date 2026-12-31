module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Fringe
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# The outer bill and its regular component

Extract the remaining divergence from the exterior face and split
its mean into

* a regular Cartesian forcing for a through-focus mean problem;
* a potential supported at the infinitesimal focus halo,
  contributing via the linearized mean operator.

Away from the focus point the forcing is *exactly* the negative
charge. On-axis this uses a canonical filling of the outer bill
at points where the bill wave has punctured limits; we require
existence of these limits away from focus, a consequence of the
Cartesian+halo invariant of regular fields (`Glass`).
We must also be able to preserve past vanishing in this split.

Sections:
1. Vanishing in a prescribed past.
2. Report the bill.
3. Construct a regular through-source.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow

open Shop _root_.Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Cove hiding diamond
open Polar.Stream (Past)

variable {p : Pier} {d e : ℝ} {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Past vanishing -/

/-- Residual known to vanish in a prescribed past. -/
def Mute (d a : ℝ) (P : ℝ → Prop) (r : ℝ → Res) :=
  ∀ b, bOK a b → ∀ z, Polar.diamond d z → P (z 0) →
    (∀ i, (r b).1 i z = 0) ∧ ∀ θ, (r b).2 (z,θ) = 0

omit [NormedSpace ℝ E] in
lemma from_past {f : V 4 → E} {z} (hf : ContinuousAt f z)
    (h : ∀ᶠ y in 𝓝 z, y 0 < z 0 → f y = 0) : f z = 0 := by
  have c : Tendsto (fun t ↦ tx t (sp z)) (𝓝[<] (z 0)) (𝓝 z) := by
    have a : Continuous (fun t ↦ tx t (sp z)) :=
      ((contDiff_id (n := ∞)).tx contDiff_const).continuous
    simpa using a.continuousWithinAt (s := Set.Iio (z 0)) (x := z 0) |>.tendsto
  refine tendsto_nhds_unique (hf.tendsto.comp c) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,c.eventually h] with t ht h
  exact (h (by simpa using ht)).symm

namespace Cove

variable {c : Cove} {z : V 4} {b : ℝ} {u v : State}

def unlitAt (v : State) (z : V 4) :=
  v.1 z = 0 ∧ (∀ i, v.2.1 i z = 0) ∧ ∀ θ, v.2.2 (z,θ) = 0

lemma unlit_dPlates (h : ∀ᶠ x in 𝓝 (c.chart z), unlitAt v (c.toChart x))
    (b i θ) : c.dPlates i b z θ v = 0 := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact (j2_congr (h.mono fun _ a ↦ a.1)).trans jet_zero
  · exact (jCov_congr (h.mono fun _ a ↦ a.2.1 i)).trans (jCov_zero _)
  · refine (jCov_congr ?_).trans (jCov_zero _)
    filter_upwards [h] with x a
    simp [bend,blend,a.2.1]
  · exact (jFast_congr (((continuous_fst.tendsto (c.chart z,θ)).eventually h).mono
      (fun _ a ↦ a.2.2 _))).trans (jFast_zero _)

lemma Smooth.dPlates (hv : c.Smooth b z v) (hc : ContinuousAt c.chart z)
    (i θ) : ContinuousAt (fun y ↦ c.dPlates i b y θ v) z :=
  (((j2_cd hv.slow (m := 0) (by decide)).continuousAt.comp hc).prodMk
    ((reads_jCov.cd (m := 0) ((hv.fork i).of_le (by decide))).continuousAt.comp hc)).prodMk
    (((reads_jCov.cd (m := 0) (hv.bend.of_le (by decide))).continuousAt.comp hc).prodMk
      ((reads_jFast.cd (m := 0) ((hv.wave θ).of_le (by decide))).continuousAt.comp
        (f := fun y ↦ (c.chart y,θ)) (hc.prodMk continuousAt_const)))

lemma Smooth.past [Reduced.ReducedAPI] (g : c.Shell d) (hz : Polar.diamond d z) (hb : b ≠ 0)
    (hu : c.Smooth b z u) (hv : c.Smooth b z v)
    (h : ∀ y, Polar.diamond d y → y 0 < z 0 → unlitAt v y)
    {f : MeanFn} (hf : f (c.chart z) = 0) :
    (∀ i, (c.dError f b u v).1 i z = 0) ∧ ∀ θ, (c.dError f b u v).2 (z,θ) = 0 := by
  have p (i θ) : c.dPlates i b z θ v = 0 := by
    apply from_past (hv.dPlates ((g.core.chart_cd (g.dia hz)).continuousAt) i θ)
    filter_upwards [hz.eventually] with y hy hlt
    apply unlit_dPlates
    apply (g.core.lim (g.dia hy)).eventually
    filter_upwards [hy.eventually,
      ((continuous_apply 0).tendsto y).eventually (gt_mem_nhds hlt)] with x hx hlt
    exact h x hx hlt
  have q (i θ) (t : ℝ) :
      weigh i b z θ (c.error b (u+t • v)) = weigh i b z θ (c.error b u) := by
    have e : c.feed i b z θ v = 0 := by rw [feed,p,LinearMap.map_zero]; rfl
    rw [weigh_error hb,weigh_error hb,hu.tape_line g.core (g.dia hz) hb hv,e,smul_zero,add_zero]
  constructor
  · intro i
    have e : (fun t : ℝ ↦ c.eik b (u+t • v) i z) = fun _ ↦ c.eik b u i z :=
      funext fun t ↦ congrArg Prod.fst (q i 0 t)
    simp [dError,e]
  · intro θ
    have e : (fun t : ℝ ↦ c.defect b (u+t • v) (z,θ)) = fun _ ↦ c.defect b u (z,θ) :=
      funext fun t ↦ smul_right_injective _ (pow_ne_zero 2 (rho_pos hb z).ne')
        (congrArg Prod.snd (q .out θ t))
    simp [dError,e,hf]

end Cove

namespace Pier

lemma Trial.mute [Reduced.ReducedAPI] {k : Kind} {f : Hy MeanFn} {bg H : Hy Story} {P : Hy (ℝ → Prop)}
    (t : p.Trial d k f bg H) (g : p.Hall d) (a : p.Blackout d k f P H) :
    Ev (Mute d p.a P (p.c.active k f bg H)) := by
  simp only [active,ite_eq_right a.linear]
  filter_upwards [a.dark,a.past,a.force,g.shell,t.fit.reg.smooth g,
    (t.backdrop a.linear).reg.smooth g] with _ w r f g v u b hb z hz hp
  exact (u b hb z hz).past g hz hb.1 (v b hb z hz)
    (fun y hy hlt ↦ w b hb y hy (r _ _ hlt.le hp)) (f z hz hp)

end Pier

/-- Still frame vanishes in the past (globally in spatial position). -/
def Night (P : ℝ → Prop) (R : Res) :=
  ∀ z, P (z 0) → (∀ i, R.1 i z = 0) ∧ ∀ θ, R.2 (z,θ) = 0

open Pier (Reel impression still clipped signal)

private lemma impression_zero {z θ} {s : Face} {v : Reel E}
    (h : s.Site d z → ∀ᶠ b in 𝓝[≠] (0:ℝ), v b (s.path z b) θ = 0) (n ℓ) :
    impression s d n v ℓ z θ = 0 := by
  unfold impression
  split
  case isFalse => rfl
  case isTrue hz =>
    have t : Trace n (fun b ↦ v b (s.path z b) θ) (fun _ ↦ 0) :=
      Trace.zero.congr ((h hz).mono fun _ a ↦ a.symm)
    exact congrFun ((Classical.epsilon_spec ⟨_,t⟩).unique t) ℓ

lemma Mute.night {a P r} (m : Mute d a P r) (ha : 0 < a) (s l n ℓ) :
    Night P (still s d l n r ℓ) := by
  intro z hz
  have t (b) : P (s.path z b 0) := by cases s <;> simpa [Face.path]
  constructor
  · intro i
    apply impression_zero
    intro u
    filter_upwards [u.dia,eventually_bOK ha] with b h hb
    rw [clipped,(m b hb _ h (t b)).1,smul_zero]
  · intro θ
    exact smul_eq_zero_of_right _ (impression_zero (fun u ↦ by
      filter_upwards [u.dia,eventually_bOK ha] with b h hb
      rw [signal,(m b hb _ h (t b)).2,smul_zero]) n ℓ)

/-! ## Filling the axis -/

open Classical in
def permeate (g : ℝ → MeanFn) (t : ℝ) : ℝ → Ten ℝ :=
  if h : ∃ p, ∀ ℓ, Tendsto (fun v ↦ g ℓ (tx t v)) (𝓝[≠] 0) (𝓝 (p ℓ)) then h.choose
  else 0

lemma permeate_of {g : ℝ → MeanFn} {t} {p}
    (h : ∀ ℓ, Tendsto (fun v ↦ g ℓ (tx t v)) (𝓝[≠] 0) (𝓝 (p ℓ))) :
    permeate g t = p := by
  rw [permeate]
  split
  next a => exact funext fun ℓ ↦ tendsto_nhds_unique (a.choose_spec ℓ) (h ℓ)
  next a => exact (a ⟨p,h⟩).elim

def fill (S : ℝ → Res) : ℝ → Res := fun ℓ ↦
  ((S ℓ).1, fun z ↦ if 0 < rz z.1 then (S ℓ).2 z
    else permeate (fun ℓ y ↦ (S ℓ).2 (y,z.2)) (z.1 0) ℓ)

lemma fill_poly {S : ℝ → Res} (h : P1 n S) : P1 n (fill S) := by
  refine P1.prodMk h.fst (.pi ?_)
  intro z
  by_cases a : 0 < rz z.1
  · simp only [ite_eq_left a]; exact h.snd.apply z
  simp only [ite_eq_right a,permeate]
  split
  case isTrue e => exact P1.of_tendsto (.of_forall fun v ↦ h.snd.apply _) e.choose_spec
  case isFalse => exact .zero

lemma fill_punct (S : ℝ → Res) (ℓ) {z} (hz : 0 < rz z) (θ) :
    (fill S ℓ).2 (z,θ) = (S ℓ).2 (z,θ) := ite_eq_left hz

lemma fill_night {P : ℝ → Prop} {S : ℝ → Res} (h : ∀ ℓ, Night P (S ℓ)) (ℓ) :
    Night P (fill S ℓ) := by
  intro z hz
  refine ⟨(h ℓ z hz).1,fun θ ↦ ?_⟩
  have a (ℓ) (v : V 3) : (S ℓ).2 (tx (z 0) v,θ) = 0 :=
    (h ℓ _ (by simpa)).2 θ
  dsimp only [fill]
  split
  · exact (h ℓ z hz).2 θ
  · rw [permeate_of (p := fun _ ↦ 0)]
    intro ℓ; simp [a]

lemma fill_at {S : ℝ → Res} {z θ} {g : V 4 × ℝ → Ten ℝ}
    (h : ∀ᶠ y in 𝓝 z, 0 < rz y → ∀ ℓ, (S ℓ).2 (y,θ) = g (y,ℓ))
    (hc : ∀ ℓ, ContinuousAt g (z,ℓ)) (ℓ) :
    (fill S ℓ).2 (z,θ) = g (z,ℓ) := by
  dsimp only [fill]
  split
  next a => exact h.self_of_nhds a ℓ
  next a =>
    have r : sp z = 0 := by_contra fun b ↦ a (rad_pos_iff.mpr b)
    have t : Tendsto (tx (z 0)) (𝓝[≠] 0) (𝓝 z) := by
      have a : Continuous (tx (z 0) : V 3 → V 4) :=
        (show ContDiff ℝ ∞ _ from contDiff_const.tx contDiff_id).continuous
      rw [← r]
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using a.tendsto (sp z))
    rw [permeate_of (p := fun ℓ ↦ g (z,ℓ))]
    intro ℓ
    refine ((hc ℓ).tendsto.comp (t.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [t.eventually h,self_mem_nhdsWithin] with v a hv
    exact (a (rad_pos_iff.mpr (by simpa using hv)) ℓ).symm

lemma Image.fill {r S : ℝ → Res} (h : Image d .ext n r S) :
    Image d .ext n r (fill S) :=
  .full h.eik fun z θ hz ↦ (Hit.wave h z θ hz).congr' (fun _ ↦ rfl)
    fun _ ↦ (fill_punct _ _ hz.2 _).symm

namespace Pier

lemma Glass.fill_wave {r S : Hy (ℝ → Res)} {w} (h : p.Glass d n r w) (g : p.Hall d)
    (i : Ev (Image d .ext n r S)) (z : Hy (V 4)) (hz : Ev (Polar.diamond d z)) (ha : Away z) :
    Ev (∀ θ, Trace n (fun b ↦ (r b).2 (z, θ)) (fun ℓ ↦ (fill S ℓ).2 (z, θ))) := by
  by_cases a : Ev (0 < rz z)
  · filter_upwards [i,hz,a] with _ i hz a θ
    exact Hit.wave (Image.fill i) z θ ⟨hz,a⟩
  have hc : p.Cold z := fun hp ↦ (a hp).elim
  filter_upwards [g.local_cold hz ha hc
    (p := fun x ↦ ∀ θ, Trace n (fun b ↦ (r b).2 (x,θ)) (fun ℓ ↦ w (x,ℓ))) h.match_cold,
    h.grain.smooth,hz,i] with _ m u hz i θ
  refine (m.self_of_nhds θ).congr' (fun _ ↦ rfl) fun ℓ ↦
    (fill_at ?_ (fun ℓ ↦ (u z hz ℓ).continuousAt) ℓ).symm
  filter_upwards [m,hz.eventually] with y m hy h ℓ
  exact congrFun ((Hit.wave i y θ ⟨hy,h⟩).unique (m θ)) ℓ

lemma OuterSource.fill {S : Hy (ℝ → Res)} {ℓ : ℝ}
    (h : p.OuterSource d n (S ℓ)) :
    p.OuterSource d n (fill S ℓ) where
  parity := by
    filter_upwards [h.parity] with _ t
    exact ⟨t.odd,fun z θ hz ↦ by simpa only [fill_punct _ _ hz.2] using t.wave z θ hz⟩
  trig := h.trig.imp fun _ t ↦ t.mono fun t z hz ↦ by
    simp only [fill_punct _ _ hz.2]
    exact t z hz
  phase := h.phase
  wave θ := (h.wave θ).congr (.of_forall fun z hz ↦ by rw [fill_punct _ _ hz.2])
  quiet z hz hc := by
    filter_upwards [h.quiet z hz hc,hz] with _ t hz θ τ
    simpa only [fill_punct _ _ hz.2] using t θ τ

end Pier

/-! ## Properties of the sample -/

lemma cap_high {i v} (h : 1/4 ≤ aim i v) : cap i v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [h])

lemma cap_low {i v} (h : aim i v ≤ 1/8) : cap i v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [h])

lemma cap_axis (β) (i) : Axis β d (fun z ↦ cap i (sp z)) := by
  let f (y : ℝ × V 4) := Real.smoothTransition (8 * (i.sign * sp y.2 2) - 1)
  have c : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul
      (contDiff_const.mul ((contDiff_apply ℝ ℝ 2).comp (contDiff_sp.comp contDiff_snd)))).sub
        contDiff_const)
  refine Axis.of_canon (LogChart.of_base (f := f) ?_) ?_
  · intro x hx
    obtain ⟨_,y⟩ := shadow (JAt.id (axis_bound hx))
    exact .of_near (.of_forall fun _ ↦ c.contDiffAt) y
  · exact .of_forall fun z _ ↦ by simp [f,sp_sh,cap,aim,dir,rz]

lemma mean_notes [FiniteDimensional ℝ E] {f : ℝ → E} (t : Trig n f) :
    (∑ i : Trig.Index n, circleMean (Trig.wt i) • f (Trig.node i)) = circleMean f := by
  have e := circleMean_sum (s := Finset.univ)
    (h := fun i : Trig.Index n ↦ fun θ ↦ Trig.wt i θ • f (Trig.node i))
    (fun i _ ↦ (Trig.trig_wt i).continuous.smul continuous_const)
  simp only [t.reconstruct,circleMean_smul_const] at e
  exact e.symm

lemma charge_of_const {R : Res} {z v} (h : ∀ θ, R.2 (z,θ) = v) : charge R z = v := by
  simp only [charge,h,circleMean_const]

lemma Parity.wobble {m R z} (h : Parity d .ext n R) (hz : punct d z)
    (t : Trig m (fun θ ↦ R.2 (z,θ))) (i) :
    Musical m n (fun θ ↦ wobble i R (z,θ)) := by
  refine Musical.const_smul ⟨t.sub (.const (charge R z)), ?_, ?_⟩ _
  · rw [circleMean_sub t.continuous continuous_const,circleMean_const]
    exact sub_self _
  · intro θ
    rw [h.wave z θ hz, smul_sub]
    congr 1
    rcases Nat.even_or_odd n with a|a
    · rw [a.neg_one_pow,one_smul]
    · rw [charge,h.mean a hz,smul_zero]

namespace Pier

variable {R : Hy Res}

lemma OuterSource.mean (o : p.OuterSource d n R) :
    Axis p.cost d (fun z ↦ rz z ^ 2 • charge R z) := by
  obtain ⟨m,t⟩ := o.trig
  apply (Axis.sum (t := Finset.univ) (fun (i : Trig.Index m) _ ↦
    (Axis.standard (circleMean (Trig.wt i))).smul (o.wave (Trig.node i)))).congr
  filter_upwards [t] with _ t z hz
  simp only [charge, smul_comm _ (rz z ^ 2), ← Finset.smul_sum, mean_notes (t z hz)]

lemma Hall.selected (g : p.Hall d) {z : Hy (V 4)} {i}
    (hz : Ev (punct d z)) (a : p.Active i z) :
    Ev (cap .back (sp z) + cap .out (sp z) = 1 ∧ ∀ j, i ≠ j → cap j (sp z) = 0) := by
  have h : Ev (0.98 < aim i (sp z)) := g.core.active_north g.range hz a
  filter_upwards [h] with _ h
  have e : aim .out (sp z) + aim .back (sp z) = 0 := by rw [aim_out,aim_back,add_neg_cancel]
  have h' := cap_high (le_of_lt (lt_trans (by norm_num) h))
  cases i
  · have t : aim .back (sp z) ≤ 1/8 := by linarith only [h,e]
    exact ⟨by rw [h',cap_low t,zero_add], by rintro (_|_) ne; exact (ne rfl).elim; exact cap_low t⟩
  · have t : aim .out (sp z) ≤ 1/8 := by linarith only [h,e]
    exact ⟨by rw [h',cap_low t,add_zero], by rintro (_|_) ne; exact cap_low t; exact (ne rfl).elim⟩

lemma OuterSource.cold (o : p.OuterSource d n R) {z : Hy (V 4)}
    (hz : Ev (punct d z)) (hc : ¬ ∃ i, p.Active i z) :
    Ev (∀ θ, R.2 (z,θ) = charge R z) :=
  (o.quiet z hz (fun _ i a ↦ hc ⟨i,a⟩)).mono fun t θ ↦ (charge_of_const (t · θ)).symm

lemma OuterSource.split (o : p.OuterSource d n R) (g : p.Hall d) :
    Ev (∀ z, punct d z → ∀ θ, R.2 (z,θ) = charge R z +
      wobble .back R (z,θ) + wobble .out R (z,θ)) := by
  refine ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ ?_
  by_cases h : ∃ i, p.Active i z
  · obtain ⟨i,a⟩ := h
    filter_upwards [g.selected hz a] with _ t θ
    rw [wobble,wobble,add_assoc,← add_smul,t.1,one_smul,add_sub_cancel]
  · exact (o.cold hz h).mono fun a θ ↦ by simp [wobble,a]

lemma OuterSource.signal (o : p.OuterSource d n R) (g : p.Hall d) (i) :
    p.Signal i p.cost d n (wobble i R) where
  musical := by
    obtain ⟨m,t⟩ := o.trig
    use m
    filter_upwards [t,o.parity] with _ t h z hz
    exact h.wobble hz (t z hz) _
  axis θ := by
    apply ((cap_axis _ i).smul ((o.wave θ).sub o.mean)).congr
    exact .of_forall fun z _ ↦ by rw [wobble,← smul_sub,smul_comm]
  support z hz ha := by
    by_cases h : ∃ j, p.Active j z
    · obtain ⟨j,a⟩ := h
      have t : j ≠ i := by rintro rfl; exact ha a
      filter_upwards [g.selected hz a] with _ k θ
      rw [wobble,k.2 i t,zero_smul]
    · exact (o.cold hz h).mono fun a θ ↦ by simp [wobble,a]

end Pier

/-! ## Reporting -/

def reckoning (d : ℝ) (n : ℕ) (r : ℝ → Res) :=
  fill (still .ext d (1/2) n r)

lemma Mute.bill {a P r} (m : Mute d a P r) (ha : 0 < a) (n ℓ) :
    Night P (reckoning d n r ℓ) :=
  fill_night (m.night ha _ _ _) ℓ

lemma reckoning_zero (d : ℝ) (n : ℕ) : reckoning d n 0 = 0 := by
  have m : Mute d 1 (fun _ ↦ True) 0 :=
    fun _ _ _ _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  funext ℓ
  have h := m.bill one_pos n ℓ
  exact Prod.ext (funext fun i ↦ funext fun z ↦ (h z trivial).1 i)
    (funext fun ⟨z,θ⟩ ↦ (h z trivial).2 θ)

lemma Night.muted {P : ℝ → Prop} {R : Res} (h : Night P R) :
    billMuted d P R :=
  ⟨fun i z _ t ↦ (h z t).1 i,fun z _ t ↦ (h z t).2⟩

namespace Pier

variable [Transit] [Reduced.ReducedAPI]
variable {k : Kind} {s : Stage} {f : Hy MeanFn} {bg H : Hy Story} {A : Hy DomeAmp}

lemma Run.price (g : p.Hall d) (h : p.Run d k n s A f bg H) (hs : s ≠ .c)
    {S : Hy (ℝ → Res)} (i : Ev (Image d .ext n (p.c.active k f bg H) S)) {ℓ}
    (o : p.OuterSource d n (S ℓ)) :
    p.Quote d k n s A (S ℓ) := by
  have low : Ev (n = 2 → s = .a → ∀ z, punct d z →
      (∀ θ, (S ℓ).2 (z,θ) = p.c.pairCharge k A z) ∧ ∀ j, (S ℓ).1 j z = 0) := by
    refine ev_imp.mpr fun a ↦ ev_imp.mpr fun b ↦ ?_
    obtain rfl := ev_const.mp a
    obtain rfl := ev_const.mp b
    filter_upwards [i,h.pair g] with _ i j z hz
    exact ⟨fun θ ↦ congrFun ((Hit.wave i z θ hz).unique (Hit.wave j z θ hz)) ℓ,
      fun u ↦ congrFun ((i.eik u z hz).unique (j.eik u z hz)) ℓ⟩
  refine ⟨o, ?_, o.mean,o.signal g, fun a b ↦ low.mono fun t z hz ↦
    ⟨charge_of_const (t a b z hz).1,(t a b z hz).2⟩⟩
  obtain ⟨_,t⟩ := o.trig
  filter_upwards [o.parity,t,o.split g,h.progress,i,low] with _ e t sp h i low
  refine ⟨e,fun z hz ↦ (t z hz).continuous, sp, ?_, ?_⟩
  · intro b z hz
    exact ⟨((h.mid b).slack i ℓ hz).mean, fun u ↦ (h.mid b).eik_zero i ℓ u hz⟩
  · intro n z hz θ
    have : s = .a ∨ s = .b := by cases s <;> simp at hs ⊢
    rcases this with a|a
    · exact ((low n a z hz).1 θ).trans (charge_of_const (low n a z hz).1).symm
    · have x := (h.mid a).slack i ℓ hz
      exact (x.vanishes (fun h ↦ h n) θ).trans x.mean.symm

theorem Run.report (g : p.Hall d) (h : p.Run d k n s A f bg H) (hs : s ≠ .c) :
    p.Bill d k n s A f bg H (reckoning d n (p.c.active k f bg H)) := by
  have ord := h.progress.mono fun a ↦ a.order
  obtain ⟨b,u⟩ := h.valid.glass g (ord.mono fun a ↦ a _)
  obtain ⟨m,i,poly,o⟩ := h.valid.extract_outer g ord
  have j := i.mono fun a ↦ Image.fill a
  refine ⟨⟨m,poly.mono fun a ↦ fill_poly a⟩,j,
    fun ℓ ↦ h.price g hs j ((o ℓ).fill), u.fill_wave g i, fun a ↦ ?_⟩
  filter_upwards [h.mute g a,p.a_pos] with _ m t ℓ
  exact (m.bill t n ℓ).muted

end Pier

/-! ## Estimates for the low charge

At row two we will also be able to take the halo split in a very slim
budget based on the *slow scale* (exponential of the square root
of the logarithm of the frequency). To get this for
the charge, use the explicit quadratic formula. -/

def atHarm {n : ℕ} (k : ℤ) (i : Trig.Index n) : Ten ℝ →L[ℝ] Ten ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v ↦ harmon k (fun θ ↦ Trig.wt i θ • v)
    map_add' := by
      intro u v
      simp only [smul_add]
      exact harmon_add
        ((Trig.trig_wt i).continuous.smul continuous_const)
        ((Trig.trig_wt i).continuous.smul continuous_const) _
    map_smul' := by
      intro r u
      simp_rw [smul_comm _ r]
      exact harmon_smul .. }

lemma atHarm_reconstruct {f : ℝ → Ten ℝ} (h : Trig n f) (k) :
    ∑ i : Trig.Index n, atHarm k i (f (Trig.node i)) = harmon k f := by
  have t := harmon_sum (s := Finset.univ)
    (u := fun i : Trig.Index n ↦ fun θ ↦ Trig.wt i θ • f (Trig.node i))
    (fun i _ ↦ (Trig.trig_wt i).continuous.smul continuous_const) k
  simp only [h.reconstruct] at t
  exact t.symm

namespace Pier

variable {β : Budget}

lemma Broadcast.axis_first {i} {w : Hy WaveFn} (h : p.Broadcast i β d n w) :
    Axis β d (fun z ↦ rz z • firstHarmonic w z) := by
  obtain ⟨m,t⟩ := h.musical
  apply (Axis.sum (t := Finset.univ)
    (fun (i : Trig.Index m) _ ↦ (h.axis (Trig.node i)).map (atHarm 1 i))).congr
  filter_upwards [t] with _ t z hz
  simp only [map_smul,← Finset.smul_sum, firstHarmonic, atHarm_reconstruct (t z hz).trig]

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma square_coeff {g : E → F} (h : ContDiff ℝ ∞ g)
    (s : ∀ v (t : ℝ), g (t • v) = t^2 • g v) (v) :
    (2⁻¹:ℝ) • fderiv ℝ (fderiv ℝ g) 0 v v = g v := by
  have df (t) : fderiv ℝ g (t • v) v = (2*t:ℝ) • g v := by
    have a := ((h.differentiable (by simp) (t • v)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).smul_const v))
    simp only [Function.comp_def,s,one_smul] at a
    exact a.unique (by simpa using ((hasDerivAt_id' t).pow 2).smul_const (g v))
  have b := ((((h.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) ((0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0:ℝ)).smul_const v)).clm_apply (hasDerivAt_const (0:ℝ) v))
  simp only [Function.comp_apply,df] at b
  simp only [zero_smul,one_smul,map_zero,add_zero] at b
  rw [b.unique (((hasDerivAt_id' (0:ℝ)).const_mul 2).smul_const (g v)),
    mul_one,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

private lemma axis_square (g : p.Hall d) (Q : Ten ℝ → E → F)
    (cd : ∀ u v, Reduced.Good u → ContDiffAt ℝ ∞ (Function.uncurry Q) (u,v))
    (s : ∀ u v (t : ℝ), Q u (t • v) = t^2 • Q u v)
    {f : Hy (V 4 → E)} (h : Axis β d f) :
    Axis β d (fun z ↦ Q (p.c.base (p.c.chart z)) (f z)) := by
  let D u := fderiv ℝ (fderiv ℝ (Q u)) 0
  have dc (u) (hu : Reduced.Good u) : ContDiffAt ℝ ∞ D u := by
    have a : ContDiffAt ℝ ∞ (Function.uncurry (fun v ↦ fderiv ℝ (Q v))) (u,0) := by
      refine ContDiffAt.fderiv (n := ∞) (f := fun x : Ten ℝ × E ↦ Q x.1)
        ?_ contDiffAt_snd (by simp)
      exact (cd u 0 hu).comp (f := fun x ↦ (x.1.1,x.2)) ((u,(0:E)),(0:E))
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact a.fderiv contDiffAt_const (by simp)
  have hd : Axis β d (fun z ↦ D (p.c.base (p.c.chart z))) := by
    apply Axis.of_tame
    intro z hz
    have x := g.chart hz
    obtain ⟨_, a, u⟩ := g.core.base_good x
    apply (((g.chart_jet hz).comp_left (g.core.base x)).mono_budget β.base_le).comp_left
    apply JAt.of_near _ a
    filter_upwards [Reduced.isOpen_good.mem_nhds u] with v hv
    exact dc v hv
  apply ((Axis.standard (2⁻¹:ℝ)).smul ((hd.clm_apply h).clm_apply h)).congr
  filter_upwards [g.shell] with _ g z hz
  refine square_coeff ?_ (s _) _
  exact contDiff_iff_contDiffAt.mpr fun x ↦
    (cd _ x (g.good hz)).comp _ (contDiffAt_const.prodMk contDiffAt_id)

end

private lemma emit_smul (u : Ten ℝ) (ζ : V 4) (t : ℝ) :
    Reduced.emit u (t • ζ) = t^2 • Reduced.emit u ζ := by
  rw [Reduced.emit,Reduced.emit]
  have e : Matrix.vecMulVec (t • ζ) (t • ζ) = t^2 • Matrix.vecMulVec ζ ζ := by
    ext i j
    change t * _ * (t * _) = _ * (_ * _)
    ring
  rw [e,map_smul,Matrix.mulVec_smul,smul_comm]

lemma Broadcast.axis_cross {i} {w : Hy WaveFn}
    (h : p.Broadcast i β d n w) (g : p.Hall d) :
    Axis β d (fun z ↦ rz z ^ 2 • p.c.crossCost i w w z) := by
  have u := axis_square g (fun u v ↦ intensity u v v)
    (fun _ _ a ↦ intensity_cd contDiffAt_fst a contDiffAt_snd contDiffAt_snd)
    (fun _ _ _ ↦ by rw [intensity_smul_left,intensity_smul_right,pow_two,
      smul_eq_mul,mul_assoc]) h.axis_first
  have v := axis_square g Reduced.emit
    (fun _ _ a ↦ Reduced.emit_cd contDiffAt_fst contDiffAt_snd a) emit_smul
    ((g.core.axis_grad g.range i).mono_budget β.base_le)
  apply (u.smul v).congr
  refine .of_forall fun _ _ ↦ ?_
  rw [intensity_smul_left,intensity_smul_right,crossCost,pow_two,
    smul_smul,mul_assoc]

end Pier

lemma cross_zero_left (c : Cove) (i) {w : WaveFn} {z} (h : ∀ θ, w (z,θ) = 0) (v) :
    c.crossCost i w v z = 0 := by
  have e : firstHarmonic w z = 0 := by simp only [firstHarmonic,h,harmon_zero]
  rw [crossCost, e,intensity_zero_left, zero_smul]

lemma zero_from_punct {f : MeanFn} {z} (c : ContinuousAt f z)
    (h : ∀ᶠ y in 𝓝 z, 0 < rz y → f y = 0) : f z = 0 := by
  by_contra a
  have e : z ∈ closure (∅ : Set (V 4)) := Pier.Glass.punct_close (by
    filter_upwards [h,c.eventually_ne a] with y h a hy
    exact (a (h hy)).elim)
  simp at e

/-! ## Regularity of the actual charge -/

structure Tax (β : Budget) (d : ℝ) (R : Hy Res) : Prop where
  axis : Axis β d (fun z ↦ rz z ^ 2 • charge R z)
  tame (z : Hy (V 4)) : Ev (Polar.diamond d z) → Away z → TameAt β (charge R) z

lemma Tax.mk_cold (g : p.Hall d) {β} {R : Hy Res}
    (a : Axis β d (fun z ↦ rz z ^ 2 • charge R z))
    (t : ∀ z : Hy (V 4), Ev (Polar.diamond d z) → Away z → p.Cold z →
      TameAt β (charge R) z) :
    Tax β d R := by
  refine ⟨a,fun z hz ha ↦ ?_⟩
  obtain ⟨y,u⟩ := dia_center hz
  have v := u.map_nhds continuous_rz.continuousAt
  rcases (rz_nonneg y).eq_or_lt with h|h
  · rw [← h] at v
    exact t z hz ha (g.cold_near_axis hz ha v)
  have hp := hz.and (v.ev_pos h)
  have b : 1 ≲[β] rz z := by
    have hy : Ev (rz y / 2 ≤ rz z) := v.mem (le_mem_nhds (half_lt_self h))
    ugrow [hy,half_pos h]
  apply (((Axis.radius.tame hp b).pow1 2 |>.inv1 (by ugrow [b])).smul1 (a.tame hp b)).congr
  filter_upwards [hp] with _ hp
  filter_upwards [(punct.eventually hp)] with x hx
  rw [inv_smul_smul₀ (pow_ne_zero _ hx.2.ne')]

namespace Pier

variable {k : Kind} {A : Hy DomeAmp}
variable {f : Hy MeanFn} {bg H : Hy Story} {S : Hy (ℝ → Res)}

lemma Bill.tax (g : p.Hall d)
    (h : p.Run d k n .a A f bg H) (b : p.Bill d k n .a A f bg H S) (ℓ : ℝ) :
    Tax p.cost d (S ℓ) := by
  obtain ⟨w,u⟩ := h.valid.glass g (h.progress.mono fun a ↦ a.order _)
  apply Tax.mk_cold g (b.quote ℓ).mean
  intro z hz ha hc
  have t : TameAt p.cost (fun x ↦ w (x,ℓ)) z :=
    ((JAt.id (diamond_bound hz)).prodMk (.const (.const _))).comp_left
      (u.grain.tame _ le_rfl z hz ℓ (.const _))
  apply t.congr
  refine g.local_cold hz ha hc (p := fun x ↦ charge (S ℓ) x = w (x,ℓ))
    (fun x hz ha hc ↦ ?_)
  filter_upwards [u.match_cold x hz ha hc,b.wave x hz ha] with _ u v
  exact charge_of_const fun θ ↦ congrFun ((v θ).unique (u θ)) ℓ

lemma Bill.tax_low [Transit] (g : p.Hall d) {β}
    (h : p.Run d k 2 .a A f bg H) (b : p.Bill d k 2 .a A f bg H S)
    (r : p.Rune β d A) (ℓ : ℝ) : Tax β d (S ℓ) := by
  have st (i) : p.Broadcast i β d 1 (p.c.flash i A) :=
    (Transit.homogeneous i g.core g.range (r.screen i)).regular
  have l := (b.quote ℓ).low rfl rfl
  have c (z : Hy (V 4)) (hz : Ev (Polar.diamond d z)) (_ : Away z) (hc : p.Cold z) :
      Ev (0 < rz z → charge (S ℓ) z = 0) := by
    refine ev_imp.mpr fun hp ↦ ?_
    have a (i) := (st i).support z (hz.and hp) (hc hp i)
    filter_upwards [hz,hp,l,a .back,a .out] with _ hz hp l hb ho
    rw [(l z ⟨hz,hp⟩).1, pairCharge]
    split
    · dsimp only
      rw [cross_zero_left _ _ hb,cross_zero_left _ _ ho,add_zero,smul_zero]
    · rfl
  have cz (z : Hy (V 4)) (hz : Ev (Polar.diamond d z)) (ha : Away z) (hc : p.Cold z) :
      Ev (charge (S ℓ) z = 0) := by
    have e := g.local_cold hz ha hc (p := fun x ↦ 0 < rz x → charge (S ℓ) x = 0) c
    filter_upwards [((b.tax g h ℓ).tame z hz ha).sm,e] with _ t e
    exact zero_from_punct t.continuousAt e
  apply Tax.mk_cold g _ fun z hz ha hc ↦ (JAt.const (.const ‖(0 : Ten ℝ)‖)).congr
    (g.local_cold hz ha hc (p := fun x ↦ charge (S ℓ) x = 0) cz)
  by_cases t : k = .nonlinear
  · apply ((Axis.standard (-1 / 2 : ℝ)).smul
      (((st .back).axis_cross g).add ((st .out).axis_cross g))).congr
    filter_upwards [l] with _ l z hz
    rw [← smul_add,smul_comm,(l z hz).1,pairCharge,ite_eq_left t]
  · apply Axis.zero.congr
    filter_upwards [l] with _ l z hz
    rw [(l z hz).1,pairCharge,ite_eq_right t,smul_zero]

end Pier

/-! ## Deterministic through-source

For the split we want the singular solver to give a halo-supported
potential. Remove the charge at times away from the focus-time before
solving. It's smooth then by tax estimates; and the solver has a
support guarantee with respect to input *germs at axis*.
For uniform tame estimates we send the time cutoff slowly to infinity,
as follows. -/

section

def PaidFor (d K : ℝ) (n : ℕ) (f : MeanFn) :=
  ∀ z, Polar.diamond d z → ContDiffAt ℝ ∞ f z ∧
    |jnorm n f z| ≤ K ^ (1 / ((n : ℝ) + 1))

open Classical in
def stretch (d K : ℝ) (f : ℕ → MeanFn) :=
  Nat.findGreatest (fun n ↦ PaidFor d K n (f n)) ⌊K⌋₊

variable {K : Hy ℝ}

lemma paidFor (hK : Huge 0 K) {f : Hy MeanFn} (h : Clear (Budget.subpow 0 K) d f) (n) :
    Ev (PaidFor d K n f) := by
  refine ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ (h z hz).sm.and ?_
  simpa using hK.bound_subpow_iff.mp ((h z hz).jet n).bound (1 / ((n:ℝ)+1))
    (.const _) (.of_forall (by intro; positivity))

lemma stretch_ok (hK : Huge 0 K) {f : Hy (ℕ → MeanFn)}
    (h : ∀ n : ℕ, Clear (Budget.subpow 0 K) d (f n)) :
    (∀ n : ℕ, Ev (n ≤ stretch d K f)) ∧
      Clear (Budget.subpow 0 K) d (f (stretch d K f)) := by
  classical
  have t (n : ℕ) : Ev (n ≤ stretch d K f ∧ PaidFor d K (stretch d K f) (f (stretch d K f))) := by
    filter_upwards [paidFor hK (h n) n,hK n (.const _)] with _ a b
    let P (n) := PaidFor d K n (f n)
    have hn := Nat.le_floor b.le
    exact ⟨Nat.le_findGreatest (P := P) hn a,Nat.findGreatest_spec (P := P) hn a⟩
  refine ⟨fun n ↦ (t n).left,fun z hz ↦ ?_⟩
  have c := ((t 0).and hz).mono fun a ↦ (a.1.2 z a.2).1
  refine ⟨fun j ↦ ⟨c.mono (fun c ↦ c.of_le (WithTop.coe_le_coe.mpr le_top)),?_⟩,fun _ ↦ c⟩
  refine hK.bound_subpow_iff.mpr fun ε hε hp ↦ ?_
  obtain ⟨w,hw⟩ := std_zero_iff.mp hε
  have hpos : 0 < w := ev_const.mp ((hw.and hp).mono fun h ↦ h.1 ▸ h.2)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hpos
  filter_upwards [hz,t n,t j,hw,hK.one_lt] with _ hz a b e k
  rw [abs_one,mul_one,e]
  rw [abs_of_nonneg (jnorm_nonneg ..)]
  refine (jnorm_mono b.1).trans (((le_abs_self _).trans (a.2 z hz).2).trans ?_)
  exact Real.rpow_le_rpow_of_exponent_le k.le
    ((one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (by exact_mod_cast a.1) _)).trans hn.le)

end

def dusk (n : ℕ) (z : V 4) :=
  Real.smoothTransition (((n:ℝ)+1) * (z 0)^2 - 1)

def skim (R : Res) (n : ℕ) : MeanFn :=
  fun z ↦ dusk n z • charge R z

lemma Tax.skim {β d} {R : Hy Res} (t : Tax β d R) (n : ℕ) :
    Clear β d (skim R n) := by
  intro z hz
  let f (z : V 4) := (((n:ℝ)+1) * (z 0)^2 - 1)
  have cd : ContDiff ℝ ∞ f :=
    (contDiff_const.mul ((contDiff_apply ℝ ℝ _).pow _)).sub contDiff_const
  by_cases c : Near (𝓝 0) z
  · have neg : f 0 < 0 := by simp [f]
    apply (JAt.const (.const ‖(0:Ten ℝ)‖)).congr
    filter_upwards [(c.map (cd.continuous.tendsto _)).mem (gt_mem_nhds neg)] with _ h
    filter_upwards [(cd.continuous.tendsto _).eventually (gt_mem_nhds h)] with x hx
    exact smul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos hx.le) _
  · obtain ⟨w,a⟩ := dia_center hz
    have d : ContDiff ℝ ∞ (dusk n) := Real.smoothTransition.contDiff.comp cd
    have s : TameAt β (dusk n) z := .of_near (.of_forall fun _ ↦ d.contDiffAt) a
    exact s.smul1 (t.tame _ hz c)

def residue (R : Res) (n : ℕ) : MeanFn := skim R n - charge R

lemma residue_cold {z : Hy (V 4)} (hz : Ev (Polar.diamond d z)) (ha : Away (z 0))
    {n : Hy ℕ} (hn : ∀ k : ℕ, Ev (k ≤ n)) :
    Ev (∀ᶠ y in 𝓝 (tx (z 0) (0:V 3)), ∀ R, residue R n y = 0) := by
  obtain ⟨w,a⟩ := dia_center hz
  have wt := a.apply 0
  obtain ⟨k,g⟩ := exists_nat_gt (2 / (w 0)^2)
  have h : 2 < (k:ℝ) * (w 0)^2 :=
    (div_lt_iff₀ (sq_pos_of_ne_zero (ha.center wt))).mp g
  have c : Continuous (fun x : ℝ ↦ (k:ℝ) * x^2) :=
    continuous_const.mul (continuous_id.pow _)
  filter_upwards [(wt.map (c.tendsto _)).mem (lt_mem_nhds h), hn k] with _ g hk
  have g' : 2 < (k:ℝ) * ((tx (z 0) (0:V 3)) 0)^2 := by simpa
  filter_upwards [((c.comp (continuous_apply 0)).tendsto _).eventually
    (lt_mem_nhds g')] with y gy R
  have hy : dusk n y = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_sub_iff_add_le,one_add_one_eq_two]
    exact gy.le.trans (mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg (by exact_mod_cast hk) zero_le_one) (sq_nonneg _))
  simp [residue,skim,hy]

lemma residue_dim {R d P} (m : billMuted d P R)
    {z} (hz : punct d z) (hp : P (z 0)) :
    charge R z = 0 := charge_of_const (m.2 z hz hp)

lemma Cove.Shell.ghost {c : Cove} (g : c.Shell d) {v : MeanFn} {z} (hz : Polar.diamond d z)
    (h : ∀ᶠ y in 𝓝 z, v y = 0) : c.bar v z = 0 := by
  rw [Cove.bar,Cove.mean,j2_congr (f := v ∘ c.toChart) (g := 0) ((g.core.lim (g.dia hz)).eventually h)]
  exact c.mean_zero _

namespace Pier

lemma clear_cd {β d} {f : Hy MeanFn}
    (a : Clear β d f) : Ev (∀ z, Polar.diamond d z → ContDiffAt ℝ ∞ f z) :=
  ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ (a z hz).sm

lemma shim_of (g : p.Hall d)
    {β} {R : Hy Res} (t : Tax β d R) {q : Hy ThroughSource}
    (a : Clear β d q.F) (h : Halo β d q.v)
    (i : Ev (∀ z, punct d z → p.c.bar q.v z + q.F z = -charge R z)) :
    p.Shim β d R q := by
  refine ⟨a,h,i,fun z hz ha ↦ ?_⟩
  have k := local_away hz ha (p := fun x ↦ q.v x = 0) h.gone
  filter_upwards [i,hz,k,g.shell,(a z hz).sm,(t.tame z hz ha).sm] with _ i hz k g c c'
  rw [← sub_eq_zero]
  apply zero_from_punct (f := fun z ↦ q.F z - -charge R z)
    (c.continuousAt.sub c'.continuousAt.neg)
  filter_upwards [hz.eventually,k.eventually_nhds] with y hy k hr
  have e := i y ⟨hy,hr⟩
  rw [sub_eq_zero,← e,g.ghost hy k,zero_add]

lemma Shim.dark {β} {R : Hy Res} {q : Hy ThroughSource}
    (s : p.Shim β d R q) (g : p.Hall d) {P : Hy (ℝ → Prop)}
    (h : Ev (Past P)) (m : Ev (billMuted d P R)) (v : Ev (darkMean d P q.v)) :
    Ev (darkMean d P q.F ∧ darkMean d P q.v) := by
  refine Ev.and ?_ v
  filter_upwards [g.shell,s.add,clear_cd s.clear,h,m,v] with _ g i c h m v z hz pz
  apply from_past (c z hz).continuousAt
  filter_upwards [hz.eventually] with y hy hlt
  have past : ∀ᶠ x in 𝓝 y, Polar.diamond d x ∧ P (x 0) := by
    filter_upwards [hy.eventually,
      ((continuous_apply 0).tendsto y).eventually (gt_mem_nhds hlt)] with x hx hlt
    exact ⟨hx,h _ _ hlt.le pz⟩
  apply zero_from_punct (c y hy).continuousAt
  filter_upwards [past,past.eventually_nhds] with x hx k hr
  have e := i x ⟨hx.1,hr⟩
  rwa [g.ghost hx.1 (k.mono fun _ h ↦ v _ h.1 h.2),
    zero_add,residue_dim m ⟨hx.1,hr⟩ hx.2,neg_zero] at e

end Pier

lemma Tax.mono {β} {R : Hy Res} (t : Tax β d R) (hd : e ≤ d) : Tax β e R :=
  ⟨t.axis.mono hd,fun z hz ↦ t.tame z (hz.mono fun h ↦ h.mono hd)⟩

lemma billMuted.mono {R P} (m : billMuted d P R) (hd : e ≤ d) : billMuted e P R :=
  ⟨fun i z hz ↦ m.1 i z (hz.mono hd), fun z hz ↦ m.2 z (hz.mono hd)⟩

variable [JointSolver]

def Cove.wash (c : Cove) (d e K : ℝ) (R : Res) : ThroughSource :=
  let n := stretch d K (skim R)
  let vw := c.spall e d K (Real.log K)⁻¹ (residue R n)
  ⟨-skim R n - vw.2,vw.1⟩

/-- Request for the Cartesian problem and singular correction. -/
def sought (w : Bed) (slim : Bool) (d e : ℝ) : Res → ThroughSource :=
  w.c.wash d e (if slim then Real.exp (Real.log w.K ^ (1/2 : ℝ)) else w.K)

namespace Pier

variable [JointTheory]

lemma wash_ok (g : p.Tighten d e) {K : Hy ℝ} (hK : Huge 0 K)
    {R : Hy Res} (t : Tax (Budget.subpow 0 K) d R) :
    let q : Hy ThroughSource := p.c.wash d e K R
    p.Shim (Budget.subpow 0 K) e R q ∧
    ∀ P : Hy (ℝ → Prop), Ev (Past P) → Ev (billMuted d P R) →
      Ev (darkMean e P q.F ∧ darkMean e P q.v) := by
  let n : Hy ℕ := stretch d K (skim R)
  obtain ⟨a,b⟩ := stretch_ok hK t.skim
  have u : Axis (Budget.subpow 0 K) d (fun z ↦ rz z ^ 2 • residue R n z) := by
    simp only [residue,Pi.sub_apply,smul_sub]
    exact ((Axis.radius.pow 2).smul (Axis.of_tame b)).sub t.axis
  obtain ⟨v,w,i,k⟩ := g.hall.core.spall g.hall.range g.range.pos g.lt hK
    (hK.log.pos.mono fun h ↦ inv_pos.mpr h) (by simpa using hK.log_subpow) u
  intro q
  have halo : Halo (Budget.subpow 0 K) e q.v := by
    refine ⟨v,fun z hz ha ↦ ?_⟩
    by_cases hr : Near (𝓝 0) (rz z)
    · filter_upwards [k,hz,residue_cold hz (time_away hz ha hr) a] with _ k hz c
      exact (k z hz).2 (c.mono fun _ u _ _ ↦ u _)
    · obtain ⟨y,t⟩ := dia_center hz
      have l := t.map_nhds continuous_rz.continuousAt
      have yp := (rz_nonneg y).lt_of_ne (fun e ↦ hr (e ▸ l))
      filter_upwards [k,hz,hK.log ((rz y / 2)⁻¹) (.const _),
        l.mem (lt_mem_nhds (half_lt_self yp))] with _ k hz s t
      exact (k z hz).1 ((inv_lt_of_inv_lt₀ (half_pos yp) s).le.trans t.le)
  have clear : Clear (Budget.subpow 0 K) e q.F :=
    fun z hz ↦ (b z (hz.mono fun h ↦ h.mono g.lt.le)).neg.sub (w z hz)
  have s : p.Shim (Budget.subpow 0 K) e R q := by
    apply shim_of g.inner (t.mono g.lt.le) clear halo
    filter_upwards [i] with _ i z hz
    let m := (p.c.spall e d K (Real.log K)⁻¹ (residue R n)).2 z
    have a : p.c.bar q.v z = skim R n z - charge R z + m := i z hz
    rw [a]
    change _ + (-skim R n z - m) = _
    abel
  refine ⟨s,fun P h m ↦ s.dark g.inner h (m.mono fun a ↦ a.mono g.lt.le) ?_⟩
  filter_upwards [h,m,k] with _ h m k z hz hp
  refine (k z hz).2 (.of_forall fun x hx hx' ↦ ?_)
  simp [residue,skim,residue_dim m hx (h _ _ hx'.le hp)]

theorem Run.through_source [Transit] [Reduced.ReducedAPI]
    {k : Kind} {A : Hy DomeAmp} {f : Hy MeanFn} {bg H : Hy Story}
    (slim : Bool) (ℓ : ℝ)
    (g : p.Tighten d e) (h : p.Run d k n .a A f bg H)
    (sl : slim = true → n = 2 ∧ p.Rune p.ω.slim d A) :
    let R : Hy Res := reckoning d n (p.c.active k f bg H) ℓ
    let q : Hy ThroughSource := sought p.bed slim d e R
    p.Shim (p.fee slim) e R q ∧
    ∀ P : Hy (ℝ → Prop), p.Blackout d k f P H →
      Ev (darkMean e P q.F ∧ darkMean e P q.v) := by
  have b := h.report g.hall (by decide)
  cases slim
  · obtain ⟨s,v⟩ := wash_ok g p.ω.huge (b.tax g.hall h ℓ)
    exact ⟨s,fun P a ↦ v P a.past ((b.muted a).mono fun t ↦ t ℓ)⟩
  · obtain ⟨rfl,r⟩ := sl rfl
    obtain ⟨s,v⟩ := wash_ok g p.ω.L_huge (b.tax_low g.hall h r ℓ)
    exact ⟨s,fun P a ↦ v P a.past ((b.muted a).mono fun t ↦ t ℓ)⟩

end Pier

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef
