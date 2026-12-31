module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo.Crease
public import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Outcomes
public import OAI.MathematicalPhysics.NewtonianGravity.Reverse
public import OAI.MathematicalPhysics.NewtonianGravity.CAt

import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.CConvRules.AutoCConv
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import OAI.MathematicalPhysics.NewtonianGravity.Slice
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Dilation
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Planar
import OAI.MathematicalPhysics.NewtonianGravity.JoinConv

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo
open Filter Euler Symp
open scoped Topology ContDiff

/-! ### Simple zeros persist -/

private lemma root {ι : Type*} {l : Filter ι} {t : ℝ} {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (h : CConv ∞ l t F f) (hz : f t = 0) (hd : deriv f t ≠ 0) :
    ∃ τ : ι → ℝ, Tendsto τ l (𝓝 t) ∧ ∀ᶠ i in l, F i (τ i) = 0 ∧ deriv (F i) (τ i) ≠ 0 := by
  have hp : CConv ∞ l (t, t) (fun i z => F i z.2) (fun z => f z.2) := by cd [h]
  have s := hp.implicit_graph (q := fun _ => t) (by simp) continuousAt_const
    (.of_forall fun _ => hz) (fderiv_isInvertible_real hd)
  have ht := s.conv.tendsto_center
  have hd' := (h.deriv (k' := ∞) (by simp)).tendsto_apply ht
  exact ⟨_, ht,
    ((tendsto_id.prodMk tendsto_const_nhds).eventually s.solves).and
      (hd'.eventually_ne hd)⟩

public lemma Crease.persists {ι : Type*} {l : Filter ι} {t : ℝ}
    {F : ι → Pair → Quad} {f : Pair → Quad}
    (hf : Crease f t) (h : CConv ∞ l (t, 0) F f) :
    ∃ τ, Tendsto τ l (𝓝 t) ∧ ∀ᶠ i in l, Crease (F i) (τ i) := by
  have ha : CConv ∞ l t (fun i t => area (F i) (t, 0)) (fun t => area f (t, 0)) := by
    unfold area
    cd [h]
  obtain ⟨τ, hτ, he⟩ := root ha hf.zero hf.simple
  have d := (h.fderiv (k' := ∞) (by simp)).tendsto_apply
    (hτ.prodMk_nhds tendsto_const_nhds)
  have inj : ∀ᶠ i in l, Function.Injective (fderiv ℝ (F i) (τ i, 0)) :=
    d.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hf.inj)
  exact ⟨τ, hτ, (inj.and he).mono fun _ ⟨hi, hz, hs⟩ => ⟨hi, hz, hs⟩⟩

private lemma eventually_germ {ι X : Type*} [TopologicalSpace X]
    {l : Filter ι} {x : X} {c : ι → X} (hc : Tendsto c l (𝓝 x)) {P : ι × X → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, P z) : ∀ᶠ i in l, ∀ᶠ y in 𝓝 (c i), P (i, y) := by
  obtain ⟨s, hs, he⟩ := eventually_prod_uniform_right.mp h
  filter_upwards [he, hc.eventually (eventually_eventually_nhds.mpr hs)] with i hi hc'
  exact hc'.mono hi

/-! ### Preparing each side for matching -/

public abbrev base (t : ℝ) : Quad := ((t, 0), 0)

private lemma tendsto_base {ι : Type*} {l : Filter ι} {τ : ι → ℝ} {t : ℝ}
    (h : Tendsto τ l (𝓝 t)) : Tendsto (fun n => base (τ n)) l (𝓝 (base t)) :=
  (h.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds

private def bind (s : Side) (z : Quad) : ℝ :=
  match s with
  | .past => z.2.1
  | .future => z.2.2

private lemma bind_at (s : Side) (z) : AnalyticAt ℝ (bind s) z := by
  cases s <;> unfold bind <;> dsimp <;> cd

/-- A match on one side (port to cut). -/
private structure Arm (S : Station) (s : Side) (ρ j t : ℝ) (a x : Quad → Quad) : Prop where
  port : CAt ∞ x (base t)
  cut : CAt ∞ a (base t)
  safe : ∀ᶠ z in 𝓝 (base t), S.main.safe 2 S.m S.h (j, x z)
  on_cut : ∀ᶠ z in 𝓝 (base t), (Wedge.frame S.m).On (j * ρ) S.h j (a z)
  binding : ∀ᶠ z in 𝓝 (base t), (x z).2.1 = bind s z
  flow : J.Outward S s (𝓝 (base t))
    (fun z => (Wedge.frame S.m).slice s (j * ρ) S.h (j, a z))
    (fun z => S.main.shore 2 s S.m S.h (j, x z))

private abbrev Param := Quad × Quad

/-- Family of tentative cut values with transitions to the port.
Parameter `(z,d)` consists of (would-be) wrinkle parameters `z` and
mismatch parameters `d`. Any smooth substitution for the latter
converging smoothly to zero gives the required transitions. -/
private structure Skirt (S : Station) (s : Side) (σ : ℕ → ℝ) (ρ t : ℝ)
    (x : Pair × Quad → Quad) (a : ℕ → Param → Quad) : Prop where
  conv : CConv ∞ atTop (base t, 0) a (fun z => x (z.1.1, z.2))
  arm {d : ℕ → Quad → Quad} {τ : ℕ → ℝ} :
    CConv ∞ atTop (base t) d (fun _ => 0) → Tendsto τ atTop (𝓝 t) →
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∃ x,
      Arm S s ρ (σ n) (τ n) (fun z => a n (z, d n z)) x ∧
      ‖(x (base (τ n))).1‖ ^ k ≤ σ n

variable {S : Station} {s : Side} {σ : ℕ → ℝ} {ε ρ t : ℝ}

section
variable {X : Type*} [TopologicalSpace X] {x : X} {c : ℕ → Quad} {u : ℕ → Quad → X}
  {A B : ℕ × X → Triple.RPt 2}

private lemma subst_flow
    (he : Tendsto (fun n => u n (c n)) atTop (𝓝 x))
    (hu : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝 (c n), ContinuousAt (u n) z)
    (h : FlowsAlong (atTop ×ˢ 𝓝 x) (fun _ => S.m) (fun _ => S.h) A B) :
    ∀ᶠ n in atTop, FlowsAlong (𝓝 (c n)) (fun _ => S.m) (fun _ => S.h)
      (fun z => A (n, u n z)) (fun z => B (n, u n z)) := by
  obtain ⟨fee, hf⟩ := h
  filter_upwards [hu, eventually_germ he hf] with n hun hfn
  refine ⟨fun z => fee (n, u n z), ?_⟩
  filter_upwards [hun, hun.self_of_nhds.eventually hfn] with z hz ⟨hc, hp⟩
  exact ⟨hc.comp (f := fun z => (n, u n z)) (continuousAt_const.prodMk hz), hp⟩

private lemma subst_outward
    (he : Tendsto (fun n => u n (c n)) atTop (𝓝 x))
    (hu : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝 (c n), ContinuousAt (u n) z)
    (h : J.Outward S s (atTop ×ˢ 𝓝 x) A B) :
    ∀ᶠ n in atTop, J.Outward S s (𝓝 (c n))
      (fun z => A (n, u n z)) (fun z => B (n, u n z)) := by
  cases s <;> exact subst_flow (S := S) he hu h
end

private lemma arm_of_tail {z : Quad} {G A P} {u : ℕ → Quad → Quad × ℝ} {τ : ℕ → ℝ}
    (tail : J.Tail S (Wedge.frame S.m) σ s ε ρ z G A P)
    (he : Tendsto (fun n => u n (base (τ n))) atTop (𝓝 (z, 0)))
    (hu : ∀ᶠ n in atTop, CAt ∞ (u n) (base (τ n)))
    (hb : ∀ n v, (u n v).2 = bind s v) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∃ x,
      Arm S s ρ (σ n) (τ n) (fun v => A n (u n v)) x ∧
      ‖(x (base (τ n))).1‖ ^ k ≤ σ n := by
  obtain ⟨k, hk, hp⟩ := tail.port
  refine ⟨k, hk, ?_⟩
  have hf := subst_outward he (hu.mono fun _ h => h.ev.mono fun _ c => c.continuousAt)
    tail.passage
  filter_upwards [hu, hf, eventually_germ he hp,
    eventually_germ he tail.conv.eventually_contDiffAt] with n hun hfn hpn han
  have h := hun.continuousAt.eventually hpn
  have cdP : CAt ∞ (P n) (u n (base (τ n))) := hpn.mono fun _ c => c.1
  exact ⟨fun v => P n (u n v),
    ⟨cdP.comp _ hun, CAt.comp _ han hun,
      h.mono fun _ c => c.2.2.1, h.mono fun _ c => c.2.1,
      h.mono fun _ c => c.2.2.2.1.trans (hb ..), hfn⟩,
    h.self_of_nhds.2.2.2.2⟩

private lemma stays_for_matching {o : PFrame} (g : o.Good) {x}
    (h : Scattering.Stays o s ε ρ 1 x) : J.Stays o s ε ρ x := by
  intro _ _ _ hy _ hp ht
  obtain ⟨_, _, _, hh, hon, hp'⟩ := h _ ht.le
  exact (g.eq_of_hop hon hy hp' hp (by cases s <;> simp)).2 ▸ hh

private lemma skirt (g : (Wedge.frame S.m).Good)
    {x} (l : Lands (Wedge.frame S.m) s ε ρ 1 t x)
    (tails : ∀ z, ‖z‖ < ε → ∃ G A P, J.Tail S (Wedge.frame S.m) σ s ε ρ z G A P) :
    ∃ a, Skirt S s σ ρ t x a := by
  obtain ⟨G, A, P, h⟩ := tails _ l.stays.self_of_nhds.2.1
  let r : Param → Quad × ℝ := fun z => (x (z.1.1, z.2), bind s z.1)
  have r0 : r (base t, 0) = (x ((t, 0), 0), 0) := by cases s <;> rfl
  have dr : AnalyticAt ℝ r (base t, 0) := by
    dsimp [r]
    cd [l.analytic, bind_at s (base t)]
  refine ⟨fun n z => A n (r z), ?_, ?_⟩
  · have hc : CConv ∞ atTop (base t, 0) (fun n z => A n (r z)) (fun z => G (r z).1) := by
      cd [h.conv, dr]
      exact r0
    refine hc.congr (.of_forall fun _ => rfl) ?_
    have ht : Tendsto (fun z : Param => (z.1.1, z.2)) (𝓝 (base t, 0)) (𝓝 ((t, 0), 0)) :=
      continuousAt_fst.fst.prodMk continuousAt_snd
    filter_upwards [ht.eventually l.stays] with z hz
    exact (h.fix hz.2.1 (stays_for_matching g hz.2.2)).symm
  · intro d τ hd ht
    have hu : CConv ∞ atTop (base t) (fun n z => r (z, d n z)) (fun z => r (z, 0)) := by
      cd [dr, hd]
    have he := hu.tendsto_apply (tendsto_base ht)
    rw [r0] at he
    exact arm_of_tail h he (eventually_germ (tendsto_base ht) hu.eventually_contDiffAt)
      (fun _ _ => rfl)

/-! ### Solving the mismatch -/

variable {x y : Pair × Quad → Quad} {b : Vars Quad → Quad}
  {a c : ℕ → Param → Quad}

/-- Input to the bridge map. -/
private def innerData (S : Station) (j : ℝ) (w : Quad) : Vars Quad :=
  (S.m, S.h * j ^ (2 : ℕ), 1, w)

private lemma innerData_conv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (S : Station)
    (hσ : SmallSpin σ) {p : X} {F : ℕ → X → Quad} {f}
    (h : CConv ∞ atTop p F f) :
    CConv ∞ atTop p (fun n z => innerData S (σ n) (F n z)) (fun z => (S.m, 0, 1, f z)) := by
  unfold innerData
  cd [hσ.tendsto, h]
  simp

private lemma solve (hσ : SmallSpin σ)
    (cr : Crossing S.m ε ρ 1 t x y b)
    (ha : Skirt S .past σ ρ t x a) (hc : Skirt S .future σ ρ t y c) :
    ∃ d : ℕ → Quad → Quad,
      CConv ∞ atTop (base t) d (fun _ => 0) ∧
      ∀ᶠ p in atTop ×ˢ 𝓝 (base t),
        c p.1 (p.2, d p.1 p.2) = b (innerData S (σ p.1) (a p.1 (p.2, d p.1 p.2))) := by
  have hb := (innerData_conv S hσ ha.conv).post (cConv_fixed (p := b)
    (AnalyticAt.cAt cr.bridge.analytic).ev)
  have mm := hc.conv.sub hb
  have hz : ∀ᶠ z in 𝓝 (base t), y (z.1, 0) - b (S.m, 0, 1, x (z.1, 0)) = 0 :=
    (continuousAt_fst.eventually cr.agrees).mono fun _ e => sub_eq_zero.mpr e.symm
  have h := mm.implicit_graph (q := fun _ => 0) (by simp) continuousAt_const hz
    (isInvertible_of_injective cr.mismatch rfl)
  exact ⟨_, h.conv, h.solves.mono fun _ e => sub_eq_zero.mp e⟩

/-! ### Bridge in physical units -/

/-- A physical flow on radius j * ρ cuts. -/
private def Links (S : Station) (ρ j t : ℝ) (A C : Quad → Quad) : Prop :=
  FlowsAlong (𝓝 (base t)) (fun _ => S.m) (fun _ => S.h)
    (fun z => (Wedge.frame S.m).slice .past (j * ρ) S.h (j, A z))
    (fun z => (Wedge.frame S.m).slice .future (j * ρ) S.h (j, C z))

private lemma hop_scale (hg : S.Good) {j : ℝ} (hj : 0 < j) {u v : Quad} {e}
    (h : Hop S.m (S.h * j ^ (2 : ℕ))
      ((Wedge.frame S.m).slice .past ρ (S.h * j ^ (2 : ℕ)) (1, u))
      ((Wedge.frame S.m).slice .future ρ (S.h * j ^ (2 : ℕ)) (1, v)) e) :
    Hop S.m S.h ((Wedge.frame S.m).slice .past (j * ρ) S.h (j, u))
      ((Wedge.frame S.m).slice .future (j * ρ) S.h (j, v)) (j ^ (3 : ℕ) * e.1, e.2) := by
  have scaled := (hop_dilation_iff hg.pos hj).mpr h
  have hs := fun s z => (Wedge.frame S.m).slice_scale hg.pos s ρ (S.h * j ^ (2 : ℕ)) 1 z hj
  rw [show (Wedge.frame S.m).m = S.m from rfl] at hs
  rw [← hs, ← hs, mul_one, mul_div_cancel_right₀ _ (pow_ne_zero _ hj.ne')] at scaled
  exact scaled

private lemma links (hg : S.Good) (hσ : SmallSpin σ)
    {A C : ℕ → Quad → Quad} {f} {τ : ℕ → ℝ}
    (br : Bridge S.m ρ 1 (f (base t)) b)
    (hc : CConv ∞ atTop (base t) A f)
    (he : ∀ᶠ z in atTop ×ˢ 𝓝 (base t), C z.1 z.2 = b (innerData S (σ z.1) (A z.1 z.2)))
    (ht : Tendsto τ atTop (𝓝 t)) :
    ∀ᶠ n in atTop, Links S ρ (σ n) (τ n) (A n) (C n) := by
  obtain ⟨e, de, h⟩ := br.flow
  let E := fun n z => e (innerData S (σ n) (A n z))
  have hm := innerData_conv S hσ hc
  have cv : CConv ∞ atTop (base t) E (fun z => e (S.m, 0, 1, f z)) :=
    hm.post (cConv_fixed (AnalyticAt.cAt de).ev)
  have hh := ((hm.tendsto.eventually h).and he).and cv.eventually_contDiffAt
  filter_upwards [eventually_germ (tendsto_base ht) hh] with n hn
  refine ⟨fun z => ((σ n) ^ (3 : ℕ) * (E n z).1, (E n z).2), ?_⟩
  filter_upwards [hn] with z ⟨⟨⟨hp, hh⟩, hz⟩, dz⟩
  refine ⟨(continuousAt_const.mul dz.continuousAt.fst).prodMk dz.continuousAt.snd, ?_,
    mul_pos (pow_pos (hσ.pos n) _) hp⟩
  rw [hz]
  exact hop_scale hg (hσ.pos n) hh

/-! ### Assembly and crease transfer -/

section
variable {j : ℝ} {A C X Y : Quad → Quad}

/-- Pull the crease on the incoming cut back to the port. -/
private lemma Arm.pull (g : (Wedge.frame S.m).Good)
    (h : Arm S .past ρ j t A X) (ha : Crease (fun z => A (z, 0)) t) :
    Crease (fun z => X (z, 0)) t := by
  let f := fun z => A (z, 0)
  let x := fun z => X (z, 0)
  have ht : Tendsto (fun z => (z, 0)) (𝓝 (t, 0)) (𝓝 (base t)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have df : CAt ∞ f (t, 0) := by unfold f; cd [h.cut]
  have dx : CAt ∞ x (t, 0) := by unfold x; cd [h.port]
  have hf := h.flow
  simp only [J.Outward] at hf
  have hf' := hf.comp ht (.of_forall fun _ => continuousAt_id.prodMk continuousAt_const)
  have he : ∀ᶠ z in 𝓝 (t, 0), (j * ρ) * area f z = 1 * area x z ∧
      ∀ v, fderiv ℝ f z v = 0 ↔ fderiv ℝ x z v = 0 := by
    filter_upwards [ht.eventually h.safe, ht.eventually h.on_cut, df.ev, dx.ev, hf'.eventually]
      with z hs hon cf cx fl
    obtain ⟨_, e, k⟩ := fl.tangent (cx.differentiableAt (by simp)) cf.continuousAt
      (S.main.slice hs .past) (g.sliceAt .past hon)
    rw [one_mul]
    refine ⟨?_, k⟩
    have e' := congrArg (fun w : Bil Pair => w (1, 0) (0, 1)) e
    rw [pull_apply, pull_apply, PFrame.sliceForm, smul_apply, smul_apply, smul_eq_mul] at e'
    exact e'
  refine ha.transfer ?_ (h.on_cut.self_of_nhds.pos.ne') one_ne_zero (he.mono fun _ => And.left)
  rw [injective_iff_map_eq_zero]
  exact fun v hv => (injective_iff_map_eq_zero _).mp ha.inj v ((he.self_of_nhds.2 v).mpr hv)

private lemma wrinkle (g : (Wedge.frame S.m).Good) (hg : S.Good)
    (src : Arm S .past ρ j t A X) (dst : Arm S .future ρ j t C Y)
    (link : Links S ρ j t A C) (ha : Crease (fun z => A (z, 0)) t) :
    Wrinkle S j X Y t := by
  refine ⟨⟨?_, src.safe.and dst.safe, ?_⟩, src.port, dst.port,
    src.binding, dst.binding, src.pull g ha⟩
  · filter_upwards [src.port.ev, dst.port.ev] with z hx hy
    exact ⟨continuousAt_const, continuousAt_const, continuousAt_const,
      hx.continuousAt, hy.continuousAt⟩
  · have hf := src.flow
    simp only [J.Outward] at hf
    have hp : ∀ᶠ _ in 𝓝 (base t), S.m.Pos := .of_forall fun _ => hg.pos
    exact (hf.trans link hp (.inl rfl)).trans dst.flow hp (.inl rfl)
end

private lemma strict {x : Pair} {j : ℝ} {k d : ℕ} (hj : 0 < j) (hj' : j < 1)
    (h : ‖x‖ ^ k ≤ j) (hd : k < d) :
    ‖x‖ ^ d < j := by
  have hl : ‖x‖ < 1 := lt_of_not_ge fun he => hj'.not_ge ((one_le_pow₀ he).trans h)
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0, zero_pow (Nat.ne_zero_of_lt hd)]
    exact hj
  · exact (pow_lt_pow_right_of_lt_one₀ h0 hl hd).trans_le h

/-- Matching lemma: the crease in the inner crossing persists, giving
a wrinkle along the spin sequence with power-small centers. -/
public theorem persists (cross : Crosses S.m)
    (g : (Wedge.frame S.m).Good) (hg : S.Good) (hσ : SmallSpin σ)
    (late : J.Late S (Wedge.frame S.m) σ) :
    Small S σ := by
  -- Fix crossing and both tails.
  obtain ⟨ε, hε, hl⟩ := late
  obtain ⟨ρ, tails, t, x, y, b, cr⟩ := (hl.and_eventually (cross 1 one_pos ε hε)).exists
  obtain ⟨a, ha⟩ := skirt g cr.src (tails .past)
  obtain ⟨c, hc⟩ := skirt g cr.dst (tails .future)
  -- Solve mismatch and then area zero.
  obtain ⟨d, hd, he⟩ := solve hσ cr ha hc
  let A := fun n z => a n (z, d n z)
  let C := fun n z => c n (z, d n z)
  have cv : CConv ∞ atTop (base t) A (fun z => x (z.1, 0)) :=
    (cConv_id.prodMk hd).post ha.conv
  have cv' : CConv ∞ atTop (t, 0) (fun n z => A n (z, 0)) (fun z => x (z, 0)) := by
    cd [cv]
  obtain ⟨τ, ht, hcrease⟩ := cr.crease.persists cv'
  -- Transition along all three segments.
  obtain ⟨k, _, hs⟩ := ha.arm hd ht
  obtain ⟨l, _, hd⟩ := hc.arm hd ht
  have link := links (C := C) hg hσ cr.bridge cv he ht
  refine ⟨k + l + 1, Nat.succ_pos _, ?_⟩
  filter_upwards [hs, hd, link, hcrease, hσ.tendsto.eventually (gt_mem_nhds zero_lt_one)]
    with n ⟨X, hX, hXs⟩ ⟨Y, hY, hYs⟩ hn hcr hj
  exact ⟨X, Y, τ n, wrinkle g hg hX hY hn hcr,
    strict (hσ.pos n) hj hXs (by omega), strict (hσ.pos n) hj hYs (by omega)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo

open Filter
open scoped Topology ContDiff

variable {S : Station} {j t : ℝ} {x y : Quad → Port 2}

/-! ### Symmetry and reversal of wrinkles -/

/-- Fixed (zero) bindings. -/
public abbrev face (x : Quad → Port 2) (z : Pair) := x (z, 0)

/-- Reversing a wrinkle endpoint. -/
@[expose] public def back (x : Quad → Port 2) (z : Quad) :=
  Port.back 2 (x (z.1, z.2.2, z.2.1))

namespace Wrinkle
variable (w : Wrinkle S j x y t)
include w

public lemma src : CAt ∞ x (base t) := w.src_cd
public lemma dst : CAt ∞ y (base t) := w.dst_cd
public lemma face_src : CAt ∞ (face x) (t, 0) := by unfold face; cd [w.src]
public lemma face_dst : CAt ∞ (face y) (t, 0) := by unfold face; cd [w.dst]

private lemma path_face :
    PortPath S.main S.main (fun _ => S.m) (fun _ => S.h) (fun _ => j)
      (face x) (face y) (𝓝 (t, 0)) :=
  w.path.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
    (.of_forall fun _ => continuousAt_id.prodMk continuousAt_const)

public lemma same_area : area (face y) =ᶠ[𝓝 (t, 0)] area (face x) := by
  filter_upwards [w.path_face.eventually, w.face_src.ev, w.face_dst.ev] with z p dx dy
  exact p.form (dx.differentiableAt (by simp)) (dy.differentiableAt (by simp)) _ _

public lemma crease_dst : Crease (face y) t := by
  have ker := w.path_face.ker (w.face_src.differentiableAt (by simp))
    (w.face_dst.differentiableAt (by simp))
  refine w.crease.transfer ?_ one_ne_zero one_ne_zero ?_
  · rw [injective_iff_map_eq_zero]
    intro v hv
    exact (injective_iff_map_eq_zero _).mp w.crease.inj v ((ker v).mpr hv)
  · simp only [one_mul]
    exact w.same_area.symm

end Wrinkle

public lemma face_back {z} (hx : DifferentiableAt ℝ (face x) z) (v) :
    fderiv ℝ (face (back x)) z v = Port.back 2 (fderiv ℝ (face x) z v) := by
  have d := ((Port.back 2).hasFDerivAt.comp z hx.hasFDerivAt).fderiv
  exact congrArg (· v) d

public lemma area_back (hx : CAt ∞ (face x) (t, 0)) :
    ∀ᶠ z in 𝓝 (t, 0), area (face (back x)) z = - area (face x) z := by
  filter_upwards [hx.ev] with z dx
  have d := face_back (dx.differentiableAt (by simp))
  unfold area form4
  rw [d, d, ← scaledPortForm_one, Port.back_form (.inl rfl)]

public lemma norm_back (x : Quad → Port 2) (t) :
    ‖(back x (base t)).1‖ = ‖(x (base t)).1‖ :=
  Center.norm_back (d := 2) _

public lemma Wrinkle.reverse (w : Wrinkle S j x y t) :
    Wrinkle S j (back y) (back x) t := by
  let u : Quad → Quad := fun z => (z.1, z.2.2, z.2.1)
  have hu (z) : ContinuousAt u z :=
    continuousAt_fst.prodMk (continuousAt_snd.snd.prodMk continuousAt_snd.fst)
  have ht : Tendsto u (𝓝 (base t)) (𝓝 (base t)) := hu _
  have dx : CAt ∞ (back x) (base t) := by unfold back; cd [w.src]; rfl
  have dy : CAt ∞ (back y) (base t) := by unfold back; cd [w.dst]; rfl
  refine ⟨(w.path.back.comp ht (.of_forall hu)), dy, dx,
    ht.eventually w.dst_bind, ht.eventually w.src_bind, ?_⟩
  refine w.crease_dst.transfer ?_ (neg_ne_zero.mpr one_ne_zero) one_ne_zero ?_
  · change Function.Injective (fderiv ℝ (face (back y)) _)
    have d := face_back (w.face_dst.differentiableAt (by simp))
    intro a b e
    rw [d, d] at e
    exact w.crease_dst.inj (Function.LeftInverse.injective Port.back_back e)
  · simp only [neg_mul, one_mul]
    exact (area_back w.face_dst).mono fun _ h => h.symm

/-! ### Filling a link -/

private abbrev Reaches (S : Station) (j : ℝ) (A B : Set Pair) : Prop :=
  ∃ x y t, Wrinkle S j x y t ∧ (x (base t)).1 ∈ A ∧ (y (base t)).1 ∈ B

private abbrev Path (S : Station) (j : ℝ) {P : Type} [TopologicalSpace P]
    (x y : P → Port 2) (p : P) : Prop :=
  PortPath S.main S.main (fun _ => S.m) (fun _ => S.h) (fun _ => j) x y (𝓝 p)

open Wind

/-- Suppose we have two passages, connecting on-mesh. At dial zero
we only need a crease at the initial end. Then we get a wrinkle with
centers close to the ones in the zero-dial configuration. -/
private lemma fill (hg : S.Good)
    {X U V Y : Pair × Quad → Port 2}
    (left : Path S j X U (0, base t))
    (right : Path S j V Y (0, base t))
    (dx : CAt ∞ X (0, base t))
    (dy : CAt ∞ Y (0, base t))
    (bind : ∀ᶠ p in 𝓝 (0, base t), (X p).2.1 = p.2.2.1 ∧ (Y p).2.1 = p.2.2.2)
    (connect : ∀ᶠ p in 𝓝 (0, base t), IsMesh p.1 → Connects S.par (U p) (V p))
    (crease : Crease (fun z => X (0, z, 0)) t)
    {A B : Set Pair}
    (ha : A ∈ 𝓝 (X (0, base t)).1) (hb : B ∈ 𝓝 (Y (0, base t)).1) :
    Reaches S j A B := by
  have cv : CConv ∞ atTop (t, 0) (fun n z => X (mesh n, z, 0)) (fun z => X (0, z, 0)) := by
    cd [dx, tendsto_mesh]
  obtain ⟨τ, ht, hc⟩ := crease.persists cv
  have hp := tendsto_mesh.prodMk_nhds (tendsto_base ht)
  have hw : ∀ᶠ n in atTop, Wrinkle S j (fun z => X (mesh n, z)) (fun z => Y (mesh n, z))
      (τ n) := by
    filter_upwards [eventually_gt_atTop 0, hc, hp.eventually (left.eventually.and right.eventually),
      hp.eventually (dx.eventually.and dy.eventually),
      hp.eventually bind.eventually_nhds, hp.eventually connect.eventually_nhds]
      with n hn hcr ⟨l, r⟩ ⟨dx', dy'⟩ b c
    let i := fun z : Quad => (mesh n, z)
    have di : CAt ∞ i (base (τ n)) := by unfold i; cd
    have he := di.continuousAt.tendsto
    have d := di.ev.mono fun _ h => h.continuousAt
    exact ⟨(l.comp he d).join (r.comp he d) hg.seam
        ((he.eventually c).mono fun _ h => h (isMesh_mesh hn)),
      dx'.comp _ di, dy'.comp _ di,
      (he.eventually b).mono fun _ => And.left, (he.eventually b).mono fun _ => And.right, hcr⟩
  have a := (dx.continuousAt.fst.tendsto.comp hp).eventually ha
  have b := (dy.continuousAt.fst.tendsto.comp hp).eventually hb
  obtain ⟨_, w, u, v⟩ := (hw.and (a.and b)).exists
  exact ⟨_, _, _, w, u, v⟩

/-! ### Attaching a regular step -/

/-- Parameters on the wrinkle when attaching at binding b. -/
private def pre (z : Quad) (b : ℝ) : Quad := (z.1, z.2.1, b)

/-- Parameters on the regular passage. -/
private def post (y : Quad → Port 2) (z : Quad) (b : ℝ) : Quad :=
  ((y (pre z b)).1, b, z.2.2)

/-- Required phase gap. -/
private def gap (y : Quad → Port 2) (F : Cross 2) (z : Quad) (b : ℝ) : ℝ :=
  (F (post y z b)).2.1 - (y (pre z b)).2.2

private lemma solve_link (hg : S.Good) (dy : CAt ∞ y (base t))
    {F : Cross 2} (df : CAt ∞ F ((y (base t)).1, 0)) :
    ∃ b : Pair × Quad → ℝ,
      CAt ∞ b (0, base t) ∧
      (∀ z, b (0, z) = 0) ∧
      ∀ᶠ p in 𝓝 (0, base t), Matches S.par p.1 (b p) (gap y F p.2 (b p)) := by
  have dg : CAt ∞ (fun z : (Pair × Quad) × ℝ => gap y F z.1.2 z.2) ((0, base t), 0) := by
    unfold gap post pre
    cd [dy, df] <;> rfl
  have h := solveNear (x := ((0 : Pair), base t)) (k := ∞)
    (p := fun _ => S.par) (g := fun p => gap y F p.2) (by simp)
    (by cd) cAt_fst dg hg.par_pos rfl
  exact ⟨_, h.smooth, fun _ => solve_zero .., h.root.mono fun _ r => r.joins⟩

private lemma attach_step (hg : S.Good) (w : Wrinkle S j x y t)
    {z} (st : S.Step j (y (base t)).1 z) {A B : Set Pair}
    (ha : A ∈ 𝓝 (x (base t)).1) (hb : B ∈ 𝓝 z) :
    Reaches S j A B := by
  obtain ⟨F, hf, rfl⟩ := st
  have df : CAt ∞ F ((y (base t)).1, 0) := hf.smooth
  obtain ⟨b, db, b0, m⟩ := solve_link hg w.dst df
  let L := fun p : Pair × Quad => pre p.2 (b p)
  let R := fun p : Pair × Quad => post y p.2 (b p)
  have l0 : L (0, base t) = base t := by unfold L; rw [b0]; rfl
  have r0 : R (0, base t) = ((y (base t)).1, 0) := by unfold R; rw [b0]; rfl
  have dl : CAt ∞ L (0, base t) := by unfold L pre; cd [db]
  have dr : CAt ∞ R (0, base t) := by
    show CAt ∞ (fun p => ((y (L p)).1, b p, p.2.2.2)) _
    cd [w.dst, dl, db]
    exact l0
  have lt := dl.continuousAt.tendsto
  have rt := dr.continuousAt.tendsto
  rw [l0] at lt; rw [r0] at rt
  have l := w.path.comp lt (dl.ev.mono fun _ h => h.continuousAt)
  have pth : Path S j F.src F.dst ((y (base t)).1, 0) := by
    have h := hf.path
    simp only [portScale_one] at h
    exact h
  have r := pth.comp rt (dr.ev.mono fun _ h => h.continuousAt)
  refine fill hg l r ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · cd [w.src, dl]
    exact l0
  · unfold Cross.dst
    cd [df, dr]
    exact r0
  · exact (lt.eventually w.src_bind).mono fun _ h => ⟨h, rfl⟩
  · filter_upwards [m, lt.eventually w.dst_bind] with p hp bind hm
    have he : (y (L p)).2.1 = b p := bind
    refine ⟨rfl, he.symm, he.symm ▸ hp.pos hm, ?_⟩
    rw [he]
    exact hp.phase hm
  · unfold L
    simp only [b0]
    exact w.crease
  · rw [l0]
    exact ha
  · rw [r0]
    exact hb

/-! ### Transport to the ball -/

private lemma attach_one (hg : S.Good) (w : Wrinkle S j x y t) (r : ℝ)
    (step : ∃ z, ‖z‖ < r ∧ ((y (base t)).1 = z ∨ S.Step j (y (base t)).1 z))
    {A : Set Pair} (ha : A ∈ 𝓝 (x (base t)).1) :
    Reaches S j A {z | ‖z‖ < r} := by
  obtain ⟨z, hz, rfl | st⟩ := step
  · exact ⟨_, _, _, w, mem_of_mem_nhds ha, hz⟩
  · exact attach_step hg w st ha (continuous_norm.continuousAt.eventually (gt_mem_nhds hz))

private lemma attach_both (hg : S.Good) {d : ℕ} (r : ℝ)
    (wr : Wrinkled S j {z | ‖z‖ ^ d < j})
    (step : ∀ x : Pair, ‖x‖ ^ d < j → ∃ z, ‖z‖ < r ∧ (x = z ∨ S.Step j x z)) :
    Wrinkled S j {z | ‖z‖ < r} := by
  obtain ⟨_, _, _, w, a, b⟩ := wr
  -- Attach at the outgoing end, with a margin on the other end.
  obtain ⟨x, y, t, w, a, b⟩ := attach_one hg w r (step _ b) (A := {z | ‖z‖ ^ d < j})
    ((continuous_norm.continuousAt.pow d).eventually (gt_mem_nhds a))
  -- Reverse and do it again.
  refine attach_one hg w.reverse r (step _ ?_) ?_
  · rw [norm_back]
    exact a
  · refine continuous_norm.continuousAt.eventually (gt_mem_nhds ?_)
    dsimp only
    rw [norm_back]
    exact b

/-- Along the spin sequence, we can arrange wrinkles with spin-scale centers. -/
public theorem attach {σ : ℕ → ℝ} (hg : S.Good) (hσ : SmallSpin σ)
    (r : S.Relay σ) (sm : Small S σ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop, Wrinkled S (σ n) {x | ‖x‖ < R * σ n} := by
  obtain ⟨d, hd, h⟩ := sm
  obtain ⟨C, _, e⟩ := r d hd
  filter_upwards [eventually_ge_atTop C] with R hR
  filter_upwards [h, e] with n w st
  apply attach_both hg _ w
  intro x hx
  obtain ⟨_, hz, s⟩ := (st x hx.le).1
  exact ⟨_, hz.trans_le (mul_le_mul_of_nonneg_right hR (hσ.pos n).le), s⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo
