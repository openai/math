module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Session
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Approx
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Endgame.Layout
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.MathematicalPhysics.NewtonianGravity.Corner.DwellTheorem
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Endgame

open Symp Metric Set Filter Function
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

section

variable {G : GateTest 3} {δ radius : ℝ}

/-! ## Access interface -/

/-- One stage of a recording, including the true system and the playback chart. -/
structure Scene where
  token : Token
  C : E ≃ E
  n : ℕ

def Scene.S (t : Scene) := t.token.slice .space

def Scene.chart (t : Scene) (L : Layout G δ radius) : E ≃ E :=
  L.placeE.trans t.C

structure Scene.Valid (t : Scene) : Prop where
  valid : t.token.Valid
  mirror : MirrorLocal t.C
  cut : MapsTo t.C (ball 0 512) t.token.cut
  roads : Roads t.token t.C
  pos : 0 < t.n

structure Port where
  entry : E → E
  step : E → E

def cube := closedBall (0 : E) (7 / 4)

/-- Saddle coordinates: momenta first (contracting), positions second. -/
def saddle (b : Bool) (z : E) : E := center b + z.swap

def linear (z : E) : E := ((1 / 2 : ℝ) • z.1, (2 : ℝ) • z.2)

def bump : P := Pi.single 2 (5 / 4)

def ramp (L : Layout G δ radius) (z : E) : E := (bump - L.s • z.1, L.s • z.2)

/-- Entry from box coordinates and step inside/out of saddle. -/
structure Port.Ready (p : Port) (t : Scene) (L : Layout G δ radius) (b : Bool)
    (η : ℝ) : Prop where
  entry (z : E) (hz : z ∈ closedBall 0 (2 * δ)) :
    t.S.Carries b t.n (t.chart L (G.box b z)) (t.C (saddle b (p.entry z)))
  step (z : E) (hz : z ∈ cube) :
    t.S.Carries b t.n (t.C (saddle b z)) (t.C (saddle b (p.step z)))
  safe (z : E) (hz : z ∈ cube) : saddle b (p.step z) ∈ ball 0 512
  refl (z : E) (hz : z ∈ cube) : p.step (pcRefl z) = pcRefl (p.step z)
  regular (z : E) (hz : z ∈ cube) : ContDiffAt ℝ 2 p.step z
  approx (z : E) (hz : z ∈ cube) : CBound 1 (p.step - linear) z η
  strip (z : E) (hz : z ∈ closedBall 0 (2 * δ)) : CBound 1 (p.entry - ramp L) z η

/-- Access via a port of sufficient accuracy. -/
def PortAccess : Prop :=
  ∀ {G : GateTest 3} {δ radius : ℝ} (L : Layout G δ radius) (b : Bool),
    ∃ η > 0, ∀ (t : Scene), t.Valid → ∀ (p : Port), p.Ready t L b η →
      ∀ e, Aimed δ (δ / 5) e →
        t.token.Access .space b (t.chart L ∘ G.box b ∘ e) (ball 0 δ)

/-! ## Playback -/

def Scene.next (t : Scene) : E → E := t.C.symm ∘ t.S.step^[t.n] ∘ t.C

variable {L : Layout G δ radius} {t : ℕ → Scene} {k : ℕ}

/-- A sequence of scenes carrying the layout patches with convergence in test
coordinates. The domain condition is required near each patch point. -/
structure Recording (L : Layout G δ radius) (k : ℕ) (t : ℕ → Scene) : Prop where
  high : 2 ≤ k
  valid (i) : (t i).Valid
  dom (j) {x} (hx : x ∈ L.dom j) :
    ∀ᶠ z in atTop ×ˢ 𝓝 x, (t z.1).C (L.patch false j z.2) ∈ (t z.1).S.dom (t z.1).n
  conv (j) : CConvOn k atTop (L.dom j)
    (fun i => (t i).next ∘ L.patch false j) (L.patch true j)

lemma replace_outer {f : E → E} {g r : ℕ → E → E} {h : E → E} {x : E} {ε : ℕ → ℝ}
    (hf : CConv k (atTop (α := ℕ)) x (fun _ => f) f)
    (hg : CConv k atTop x (fun i => g i ∘ f) h)
    (hε : Tendsto ε atTop (𝓝 0))
    (hr : ∀ᶠ z in atTop ×ˢ 𝓝 x, CBound k (r z.1 - g z.1) (f z.2) (ε z.1)) :
    CConv k atTop x (fun i => r i ∘ f) h := by
  have hc : CConv k atTop x (fun i => (r i - g i) ∘ f) 0 := by
    obtain ⟨M, -, hb⟩ := hf.eventually_bound k le_rfl
    obtain ⟨V, hV, U, hU, hu⟩ := mem_prod_iff.mp (hr.and hb)
    have ht : Tendsto (fun i => k.factorial * ε i * max 1 M ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((hε.const_mul (k.factorial : ℝ)).mul_const (max 1 M ^ k))
    refine cConv_nat.mpr ⟨contDiffAt_const, U, hU, fun δ hδ => ?_⟩
    filter_upwards [hV, ht.eventually_le_const hδ] with i hi hε y hy
    obtain ⟨h₁, h₂⟩ := hu (a := (i, y)) ⟨hi, hy⟩
    rw [sub_zero]
    exact (h₁.comp h₂).mono hε
  exact (hc.add hg).congr (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)
    (Eventually.of_forall fun _ => (zero_add _).symm)

def working (l : Force.Script) := pcSplit ⁻¹' Force.testDomain l

lemma working_of_stage (l : Force.Script) {z} (h : z ∈ stage false)
    (k : l.testMap z ∈ stage true) : z ∈ working l := by
  have e : pcSplit (l.testMap z) = l.act (pcSplit z) := pcSplit.apply_symm_apply _
  refine ⟨(mem_ball_zero_iff.mp h.1.2).le, Ioo_subset_Icc_self h.2, ?_⟩
  rw [← e]
  exact ⟨(mem_ball_zero_iff.mp k.1.2).le, Ioo_subset_Icc_self k.2⟩

variable {av : Token → Prop}

lemma play_scene (play : Play av) (k : ℕ) (l : Force.Script) (hl : l.Valid)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t : Scene, av t.token ∧ t.Valid ∧
      MapsTo t.C (working l) (t.S.dom t.n) ∧ Small k (working l) ε (t.next - l.testMap) := by
  obtain ⟨t, ht, hv, C, hm, hcut, hroads, n, hn, hdom, hs⟩ := play k l hl ε hε
  exact ⟨⟨t, C, n⟩, ht, ⟨hv, hm, hcut, hroads, hn⟩, hdom, hs⟩

lemma patch_fixed (L : Layout G δ radius) (b j) {x} (hx : x ∈ L.dom j) :
    CConv k (atTop (α := ℕ)) x (fun _ => L.patch b j) (L.patch b j) :=
  (cConv_fixed (((L.patches b).patch j).smooth.filter_mono (nhds_le_nhdsSet hx))).of_le
    (WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞))))

theorem recording (ha : EquivApprox) (play : Play av) (L : Layout G δ radius) (hk : 2 ≤ k) :
    ∃ t, Recording L k t ∧ ∀ i, av (t i).token := by
  obtain ⟨l, hl, hc⟩ := script_approx ha flip_flip (L.patches false) (L.patches true)
    (L.patchesSym false) (L.patchesSym true)
  obtain ⟨ε, -, hε, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose t hav hv hd hs using fun i => play_scene play k (l i) (hl i) (ε i) (hε i)
  have hw (j) {x} (hx : x ∈ L.dom j) :
      ∀ᶠ z in atTop ×ˢ 𝓝 x, L.patch false j z.2 ∈ working (l z.1) := by
    have sn (b) := (stage_open b).mem_nhds (L.mem_stage b _ hx)
    filter_upwards [(patch_fixed (k := k) L false j hx).tendsto (sn false),
      (hc j x hx).tendsto (sn true)] with z h₁ h₂
    exact working_of_stage _ h₁ h₂
  refine ⟨t, ⟨hk, hv, fun j x hx => (hw j hx).mono fun z hz => hd z.1 hz,
    fun j x hx => ?_⟩, hav⟩
  have hc' := (hc j x hx).of_le (WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞))))
  exact replace_outer (patch_fixed L false j hx) hc' ht
    ((hw j hx).mono fun z hz => (hs z.1).bound hz)

/-! ## Directed transports

Directly from the recording in the forward direction. In the backward
direction, use the inverse branch furnished by smooth convergence on
the patches. Uniqueness on that branch gives symmetry.
-/

variable {b : Bool}

/-- Approximation and actual transport in the specified direction, respecting
reflection. This lets us handle both ports the same way. -/
structure Directed (L : Layout G δ radius) (k : ℕ) (t : ℕ → Scene) (b : Bool)
    (F : Slot G → ℕ → E → E) : Prop where
  conv (j) : CConvOn k atTop (L.dom j) (F j) (L.patch (!b) j)
  laws (j) {x} (hx : x ∈ L.dom j) :
    ∀ᶠ z in atTop ×ˢ 𝓝 x,
      let s := t z.1
      s.S.Carries b s.n (s.C (L.patch b j z.2)) (s.C (F j z.1 z.2)) ∧
        F (flip j) z.1 (pcRefl z.2) = pcRefl (F j z.1 z.2)

lemma Scene.from_dom {t : Scene} (ht : t.Valid) {z : E}
    (hz : t.C z ∈ t.S.dom t.n) (h : z ∈ stage false) (h' : t.next z ∈ stage true) :
    t.S.Goes t.n (t.C z) (t.C (t.next z)) ∧ t.next (pcRefl z) = pcRefl (t.next z) := by
  have eqn (y) : t.C (t.next y) = t.token.step^[t.n] (t.C y) := t.C.apply_symm_apply _
  refine ⟨⟨hz, (eqn z).symm⟩, t.C.injective ?_⟩
  rw [eqn, ← ht.mirror.refl _ h.1.1, ← ht.mirror.refl _ h'.1.1, eqn]
  exact (ht.valid.refl_dom_iterate hz).2

lemma Recording.forward (h : Recording L k t) : ∃ F, Directed L k t false F := by
  refine ⟨fun j i => (t i).next ∘ L.patch false j, h.conv, fun j x hx => ?_⟩
  have hs (b) := (stage_open b).mem_nhds (L.mem_stage b _ hx)
  filter_upwards [h.dom j hx, (patch_fixed (k := k) L false j hx).tendsto (hs false),
    (h.conv j x hx).tendsto (hs true)] with z hd h₁ h₂
  simp only [comp_apply, L.patch_refl]
  exact Scene.from_dom (h.valid z.1) hd h₁ h₂

lemma reverse_carry {S : Section 3} {n : ℕ} {x y}
    (h : S.Carries b n x y) : S.Carries (!b) n y x := by
  cases b <;> exact h

lemma Directed.reverse {F} (h : Directed L k t b F) (hk : 1 ≤ (k : ℕ∞ω)) :
    ∃ B, Directed L k t (!b) B := by
  let P j i := pullTo (F j i) (L.patch (!b) j) id
  have hu (j) {x} (hx : x ∈ L.dom j) :=
    pullTo_spec (q := id) hk (h.conv j x hx)
      ((((L.patches (!b)).patch j).preserves.self_of_nhdsSet _ hx).injective (isSymp_std 3))
      (patch_fixed L (!b) j hx) continuousAt_id (Eventually.of_forall fun _ => rfl)
  refine ⟨fun j i => L.patch b j ∘ P j i, fun j x hx => ?_, fun j x hx => ?_⟩
  · rw [Bool.not_not]
    exact (chainConv (hu j hx).1 (patch_fixed L b j hx) :)
  obtain ⟨hc, he, -⟩ := hu j hx
  have hr : Tendsto pcRefl (𝓝 x) (𝓝 (pcRefl x)) := pcRefl.continuous.continuousAt
  have ht : Tendsto (fun z => (z.1, pcRefl z.2, pcRefl (P j z.1 z.2)))
      ((atTop (α := ℕ)) ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (pcRefl x, pcRefl x)) :=
    tendsto_fst.prodMk ((hr.comp tendsto_snd).prodMk_nhds (hr.comp hc.tendsto))
  have hxr : pcRefl x ∈ L.dom (flip j) := (L.patchesSym b).mapsTo j hx
  filter_upwards [he, hc.tendsto_nhds.eventually (h.laws j hx),
    ht.eventually (hu _ hxr).2.2] with z he hbefore unique
  refine ⟨?_, ?_⟩
  · rw [← he]
    exact reverse_carry hbefore.1
  · have er : pcRefl (P j z.1 z.2) = P (flip j) z.1 (pcRefl z.2) :=
      unique (hbefore.2.trans ((congrArg pcRefl he).trans (L.patch_refl ..).symm))
    rw [comp_apply, comp_apply, ← er, L.patch_refl]

lemma Recording.directed (h : Recording L k t) (b : Bool) : ∃ F, Directed L k t b F := by
  obtain ⟨F, hf⟩ := h.forward
  cases b
  · exact ⟨F, hf⟩
  · exact hf.reverse (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) h.high))

variable {F : Slot G → ℕ → E → E}

lemma Directed.uniform (h : Directed L k t b F) (j) :
    ∀ᶠ i in atTop, ∀ x ∈ L.dom j,
      (t i).S.Carries b (t i).n ((t i).C (L.patch b j x)) ((t i).C (F j i x)) ∧
      F (flip j) i (pcRefl x) = pcRefl (F j i x) ∧
      F j i x ∈ ball 0 512 := by
  have cp := ((L.patches b).patch j).compact
  have hu : ∀ᶠ z in atTop ×ˢ 𝓝ˢ (L.dom j),
      (t z.1).S.Carries b (t z.1).n ((t z.1).C (L.patch b j z.2)) ((t z.1).C (F j z.1 z.2)) ∧
      F (flip j) z.1 (pcRefl z.2) = pcRefl (F j z.1 z.2) :=
    cp.mem_prod_nhdsSet_of_forall fun _ hx => h.laws j hx
  filter_upwards [hu.curry,
    map_open (h.conv j) cp isOpen_ball (fun _ hx => (L.mem_stage (!b) _ hx).1.1)]
    with i hi h' x hx
  have hx' := hi.self_of_nhdsSet _ hx
  exact ⟨hx'.1, hx'.2, h' hx⟩

/-! ## Extracting ports -/

lemma saddle_refl (b : Bool) (z : E) : saddle b (pcRefl z) = pcRefl (saddle b z) := by
  rw [saddle, saddle, map_add, pcRefl_center]
  rfl

lemma smooth_saddle {r : ℕ∞ω} (b : Bool) : ContDiff ℝ r (saddle b) :=
  contDiff_const.add (ContinuousLinearEquiv.prodComm ℝ P P).contDiff

def see (b : Bool) (z : E) := (z - center b).swap

lemma saddle_see (b) (z : E) : saddle b (see b z) = z :=
  add_sub_cancel ..

lemma see_saddle (b) (z : E) : see b (saddle b z) = z := by
  rw [see, saddle, add_sub_cancel_left, Prod.swap_swap]

lemma see_refl (b) (z : E) : see b (pcRefl z) = pcRefl (see b z) := by
  rw [← see_saddle b (pcRefl (see b z)), saddle_refl, saddle_see]

lemma Directed.approx (h : Directed L k t b F) (hk : (2 : ℕ∞ω) ≤ k)
    (j) {K : Set E} (cp : IsCompact K) {u q : E → E}
    (hu : ContDiff ℝ 2 u) (hm : MapsTo u K (L.dom j))
    (hq : ∀ x, L.patch (!b) j (u x) = saddle b (q x))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ x ∈ K,
      ContDiffAt ℝ 2 (see b ∘ F j i ∘ u) x ∧ CBound 1 (see b ∘ F j i ∘ u - q) x η := by
  have hs : ContDiff ℝ 2 (see b) :=
    (ContinuousLinearEquiv.prodComm ℝ P P).contDiff.comp (contDiff_id.sub contDiff_const)
  have hc : CConvOn 2 atTop K (fun i => see b ∘ F j i ∘ u) q := by
    intro x hx
    have hf := chainConv (fixed_cConv hu x) ((h.conv j _ (hm hx)).of_le hk)
    simpa only [hq, see_saddle] using! chainConv hf (fixed_cConv hs _)
  obtain ⟨_, _, hsub, _, he, hd⟩ := hc.uniform cp
  filter_upwards [he, hd 1 (by decide) η hη] with i hi h'i x hx
  exact ⟨hi _ (hsub hx), h'i _ (hsub hx)⟩

lemma offset_turn (L : Layout G δ radius) (b : Bool) (z : E) :
    offset b + turn (L.dil z) = saddle b (ramp L z) := by
  refine Prod.ext rfl ?_
  change bump + -(L.s • z.1) = Pi.single 2 0 + (bump - L.s • z.1)
  rw [Pi.single_zero, zero_add, sub_eq_add_neg]

lemma Recording.ports (h : Recording L k t) (b : Bool) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ i in atTop, ∃ p : Port, p.Ready (t i) L b η := by
  obtain ⟨F, hf⟩ := h.directed b
  let j : Slot G := .inl b
  let l : Slot G := .inr (false, .inr b)
  have j₁ (z : E) : L.patch b j z.swap = saddle b z := by
    rw [Layout.patch, ite_eq_left rfl]; rfl
  have j₂ (z : E) : L.patch (!b) j z.swap = saddle b (linear z) := by
    rw [Layout.patch, ite_eq_right (by simp)]; rfl
  have l₁ (z : E) : L.patch b l (L.dil z) = L.place (G.box b z) := by
    change L.primary b (.inr b) (L.dil z) = _
    rw [Layout.primary, ite_eq_left rfl, L.placed_dil]
  have l₂ (z : E) : L.patch (!b) l (L.dil z) = saddle b (ramp L z) := by
    change L.primary (!b) (.inr b) (L.dil z) = _
    rw [Layout.primary, ite_eq_right (by simp)]
    exact offset_turn L b z
  have jm : MapsTo Prod.swap cube (L.dom j) := by
    intro z hz
    have heq : ‖z.swap‖ = ‖z‖ := max_comm ..
    exact mem_closedBall_zero_iff.mpr (heq.trans_le (mem_closedBall_zero_iff.mp hz))
  have lm : MapsTo L.dil (closedBall 0 (2 * δ)) (L.dom l) := fun z hz => ⟨z, hz, rfl⟩
  have hk : (2 : ℕ∞ω) ≤ k := by exact_mod_cast h.high
  filter_upwards [hf.uniform j, hf.uniform l,
    hf.approx hk j (isCompact_closedBall ..) (u := Prod.swap)
      (ContinuousLinearEquiv.prodComm ℝ P P).contDiff jm j₂ η hη,
    hf.approx hk l (isCompact_closedBall ..) (u := L.dil) L.dil_chart.contDiff lm l₂ η hη]
      with i hj hl hj' hl'
  let p : Port := ⟨see b ∘ F l i ∘ L.dil, see b ∘ F j i ∘ Prod.swap⟩
  have ps (z) : saddle b (p.step z) = F j i z.swap := saddle_see ..
  have pe (z) : saddle b (p.entry z) = F l i (L.dil z) := saddle_see ..
  refine ⟨p, ?_, ?_, ?_, ?_, fun z hz => (hj' z hz).1, fun z hz => (hj' z hz).2,
    fun z hz => (hl' z hz).2⟩
  · intro z hz
    rw [pe]
    change (t i).S.Carries b _ ((t i).C (L.place _)) _
    rw [← l₁]
    exact (hl _ (lm hz)).1
  · intro z hz
    rw [ps, ← j₁]
    exact (hj _ (jm hz)).1
  · intro z hz
    rw [ps]
    exact (hj _ (jm hz)).2.2
  · intro z hz
    have href : F j i (pcRefl z.swap) = pcRefl (F j i z.swap) := (hj _ (jm hz)).2.1
    change see b (F j i (pcRefl z.swap)) = _
    rw [href, see_refl]
    rfl

/-! ## Gate return -/

lemma Scene.panel {s : Scene} (h : s.Valid) (L : Layout G δ radius) :
    Panel (closedBall 0 radius) (s.chart L) ∧
    MapsTo (s.chart L) (closedBall 0 radius) s.S.cut := by
  have hm : MapsTo L.placeE (closedBall 0 radius) (ball 0 512) := fun x hx =>
    mem_ball_zero_iff.mpr ((L.place_norm hx).trans_lt (by norm_num))
  obtain ⟨a, ha, hp⟩ := h.mirror.preserves
  have ev : ∀ᶠ x in 𝓝ˢ (closedBall 0 radius),
      CanAt ((a * L.s ^ 2) • std 3) (std 3) (s.chart L) x := by
    filter_upwards [(isOpen_ball.preimage L.place_chart.analytic.continuous).mem_nhdsSet.mpr
      hm.subset_preimage]
      with x hx
    exact CanAt.comp_scaled (f := L.placeE) (g := s.C)
      ⟨h.mirror.analytic _ hx, hp _ hx⟩ (L.place_chart.canAt x)
  exact ⟨⟨isCompact_closedBall .., convex_closedBall .., ev.mono (fun _ h => h.contDiffAt),
    (s.chart L).injective.injOn, _, mul_pos ha (pow_pos L.pos _), ev.mono fun _ h => h.preserves⟩,
    fun _ hx => h.cut (hm hx)⟩

lemma Recording.gate (h : Recording L k t) (j : G.ι) :
    CConvOn k atTop (G.K j) (fun i => ((t i).chart L).symm ∘
      (t i).S.step^[(t i).n] ∘ (t i).chart L ∘ G.g j) (G.h j) ∧
    ∀ᶠ i in atTop, MapsTo ((t i).chart L ∘ G.g j) (G.K j) ((t i).S.dom (t i).n) := by
  let l : Slot G := .inr (false, .inl j)
  have hm : MapsTo L.dil (G.K j) (L.dom l) := fun x hx => ⟨x, hx, rfl⟩
  have hl (x) : L.patch false l (L.dil x) = L.placeE (G.g j x) := L.placed_dil _ _
  have hr (x) : L.patch true l (L.dil x) = L.placeE (G.h j x) := L.placed_dil _ _
  constructor
  · intro x hx
    have hd : ContDiff ℝ k L.dil := L.dil_chart.contDiff
    have hc := chainConv (fixed_cConv hd x) (h.conv l _ (hm hx))
    simpa only [comp_apply, hl, hr, Equiv.symm_apply_apply] using!
      chainConv hc (fixed_cConv (L.place_chart.symm (isSymp_std 3)).contDiff _)
  · have ev : ∀ᶠ z in atTop ×ˢ 𝓝ˢ (L.dom l),
        (t z.1).C (L.patch false l z.2) ∈ (t z.1).S.dom (t z.1).n :=
      ((L.patches false).patch l).compact.mem_prod_nhdsSet_of_forall fun _ hx => h.dom l hx
    exact ev.curry.mono fun i hi x hx => by
      have hx' := hi.self_of_nhdsSet _ (hm hx)
      rw [hl] at hx'
      exact hx'

theorem spatial (ha : EquivApprox) (port : PortAccess)
    {av} (play : Play av) : First av .space := by
  intro G k ε δ radius hε box room
  obtain ⟨L⟩ := Layout.exists_layout box room
  obtain ⟨t, h, hav⟩ := recording ha play L (le_max_right k 2)
  have access (b : Bool) : ∀ᶠ i in atTop, ∀ e, Aimed δ (δ / 5) e →
      (t i).token.Access .space b ((t i).chart L ∘ G.box b ∘ e) (ball 0 δ) := by
    obtain ⟨η, hη, hp⟩ := port L b
    filter_upwards [h.ports b η hη] with i hi
    obtain ⟨p, hr⟩ := hi
    exact hp _ (h.valid i) p hr
  have g : ∀ᶠ i in atTop, G.Matches k ε
      (((t i).chart L).symm ∘ (t i).S.step^[(t i).n] ∘ (t i).chart L) :=
    GateTest.eventually_matches hε fun j =>
      (h.gate j).1.of_le (by exact_mod_cast le_max_left k 2)
  obtain ⟨i, hi, hd, hc⟩ := (g.and ((eventually_all.mpr fun j => (h.gate j).2).and
    (eventually_all.mpr access))).exists
  obtain ⟨hp, hcut⟩ := Scene.panel (h.valid i) L
  exact ⟨_, hav i, (h.valid i).valid, _, (t i).n, hp, hcut, (h.valid i).pos, hd, hi,
    fun b e he _ => hc b e he⟩

end

/-! ## On to the target

After the port has given us an accessible annulus disk, we connect
to the target using roads. These are promised only at planar points.
Around each such point we take the appropriate local branch
of transport (forward or backward).
-/

/-- Regular immersion germ. -/
structure Regular {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (d : X → Y) (x : X) : Prop where
  smooth : ContDiffAt ℝ 2 d x
  rank : Injective (fderiv ℝ d x)

namespace Regular

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : X → Y} {g : Y → Z} {x : X}

lemma diff (h : Regular f x) : DifferentiableAt ℝ f x := h.smooth.differentiableAt (by decide)

lemma post (hf : Regular f x) (hg : Regular g (f x)) : Regular (g ∘ f) x :=
  ⟨hg.smooth.comp x hf.smooth, by rw [fderiv_comp x hg.diff hf.diff]; exact hg.rank.comp hf.rank⟩

lemma cle (φ : X ≃L[ℝ] Y) (x : X) : Regular φ x :=
  ⟨φ.contDiff.contDiffAt, by rw [φ.fderiv]; exact φ.injective⟩

lemma times_id {x : X × Z} (h : Regular f x.1) : Regular (Prod.map f id) x := by
  refine ⟨(h.smooth.comp x contDiffAt_fst).prodMk contDiffAt_snd, ?_⟩
  rw [(h.diff.hasFDerivAt.prodMap x (hasFDerivAt_id ..)).fderiv]
  exact h.rank.prodMap injective_id

lemma inv [FiniteDimensional ℝ X] {f : X → X} (h : Regular f x) :
    ∃ g, Regular g (f x) ∧ (∀ᶠ y in 𝓝 x, g (f y) = y) ∧ ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
  obtain ⟨A, e⟩ := isInvertible_of_injective h.rank rfl
  have hd := h.diff.hasFDerivAt
  rw [← e] at hd
  have hn : (2 : ℕ∞ω) ≠ 0 := by decide
  have hs := h.smooth.hasStrictFDerivAt' hd hn
  refine ⟨hs.localInverse f A x, ⟨h.smooth.to_localInverse hd hn, ?_⟩,
    hs.eventually_left_inverse, hs.eventually_right_inverse⟩
  rw [hs.to_localInverse.hasFDerivAt.fderiv]
  exact A.symm.injective

end Regular

variable {t : Scene} {b : Bool} {n : ℕ} {x y : E}

/-- A single-valued local branch and uniqueness nearby. -/
lemma branch {S : Section 3} (hs : S.Valid) (hc : S.Carries b n x y) :
    ∃ g, Regular g x ∧ (∀ᶠ z in 𝓝 x, S.Carries b n z (g z)) ∧
      ∀ᶠ z in 𝓝 (x, y), S.Carries b n z.1 z.2 → g z.1 = z.2 := by
  have reg {z} (hz : z ∈ S.dom n) : Regular (S.step^[n]) z :=
    ⟨(hs.canAt_iterate hz).contDiffAt, (hs.preserves_iterate hz).injective (isSymp_std _)⟩
  cases b
  · refine ⟨_, reg hc.1, ?_, Eventually.of_forall fun _ hz => hz.2⟩
    filter_upwards [(hs.open_dom n).mem_nhds hc.1] with z hz
    exact ⟨hz, rfl⟩
  · obtain ⟨hy, rfl⟩ := hc
    obtain ⟨g, hg, hl, hr⟩ := (reg hy).inv
    have hd : g (S.step^[n] y) ∈ S.dom n := hl.self_of_nhds.symm ▸ hy
    refine ⟨g, hg, ?_, ?_⟩
    · filter_upwards [hg.smooth.continuousAt ((hs.open_dom n).mem_nhds hd), hr] with z hz hz'
      exact ⟨hz, hz'⟩
    · filter_upwards [continuous_snd.continuousAt.eventually hl] with z hz hc
      rw [← hc.2]
      exact hz

lemma carries_refl (ht : t.Valid) (hc : t.S.Carries b n x y) :
    t.S.Carries b n (pcRefl x) (pcRefl y) := by
  have h {x y} (h : t.S.Goes n x y) : t.S.Goes n (pcRefl x) (pcRefl y) := by
    rw [← h.2]
    exact ht.valid.refl_dom_iterate h.1
  cases b <;> exact h hc

lemma carries_cut (ht : t.Valid) (hc : t.S.Carries b n x y) : y ∈ t.S.cut := by
  cases b
  · rw [← hc.2]
    exact (ht.valid.slice .space).maps_iterate n hc.1
  · exact hc.1.1

variable {f : P → E} {A : Set P}

lemma render_branch {S : Section 3} {h : P → E} {g : E → E} {k : P → P} {z : P}
    (hr : S.Render b f A (k z) h)
    (hk : Regular k z) (hg : Regular g (h (k z)))
    (hc : ∀ᶠ x in 𝓝 (h (k z)), S.Carries b n x (g x)) :
    S.Render b f A z (g ∘ h ∘ k) := by
  obtain ⟨H, hH, U, hU, he⟩ := hr
  have hs := (hk.smooth.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)
  have ha := chainConv (cConv_fixed hs) hH
  have hb := chainConv ha (cConv_fixed ((hg.smooth.of_le (by decide)).eventually (by simp)))
  obtain ⟨I, hI, V, hV, hv⟩ := mem_prod_iff.mp (ha.tendsto.eventually hc)
  refine ⟨_, hb, _, inter_mem hs (inter_mem hV (hk.smooth.continuousAt hU)), ?_⟩
  filter_upwards [he, hI] with i hi hi'
  obtain ⟨p, m, hp⟩ := hi
  refine ⟨p ∘ k, m + n, fun x hx => ?_⟩
  obtain ⟨hs, hu, hc⟩ := hp _ hx.2.2
  exact ⟨hs.comp x hx.1, hu, hc.trans (hv (a := (i, x)) ⟨hi', hx.2.1⟩)⟩

lemma branch_refl (ht : t.Valid) (hc : t.S.Carries b n x y)
    (hx : pcRefl x = x) (hy : pcRefl y = y) :
    ∃ g, Regular g x ∧ (∀ᶠ z in 𝓝 x, t.S.Carries b n z (g z)) ∧
      (∀ᶠ z in 𝓝 (x, y), t.S.Carries b n z.1 z.2 → g z.1 = z.2) ∧
      ∀ᶠ z in 𝓝 x, g (pcRefl z) = pcRefl (g z) := by
  obtain ⟨g, hg, he, hu⟩ := branch (ht.valid.slice .space) hc
  have hw := hu.self_of_nhds hc
  have hp : Tendsto (fun z => (pcRefl z, pcRefl (g z))) (𝓝 x) (𝓝 (x, y)) := by
    have h := pcRefl.continuous.continuousAt (x := x) |>.prodMk
      (pcRefl.continuous.continuousAt.comp hg.smooth.continuousAt)
    simpa only [ContinuousAt, comp_apply, hx, hw, hy] using h
  refine ⟨g, hg, he, hu, ?_⟩
  filter_upwards [he, hp.eventually hu] with z hz hu
  exact hu (carries_refl ht hz)

def liftK (k : Rn 2 → Rn 2) : P → P := rnSplit.symm ∘ Prod.map k id ∘ rnSplit

lemma lift_regular {k : Rn 2 → Rn 2} {x} (hk : Regular k x) :
    Regular (liftK k) (rnUp x) := by
  have hk' : Regular (Prod.map k id) (rnSplit (rnUp x)) := by
    rw [rnSplit_up]
    exact Regular.times_id hk
  exact ((Regular.cle _ _).post hk').post (Regular.cle _ _)

lemma lift_up (k : Rn 2 → Rn 2) (x) : liftK k (rnUp x) = rnUp (k x) := by
  rw [liftK, comp_apply, comp_apply, rnSplit_up]
  rfl

lemma lift_refl (k : Rn 2 → Rn 2) (x) : liftK k (rnRefl x) = rnRefl (liftK k x) := by
  rw [rnRefl_apply (liftK k x), liftK]
  simp only [comp_apply, rnSplit_refl, rnSplit.apply_symm_apply]
  rfl

def flat (b : Bool) (z : P) : E := pcUp (annulusCenter b) + (z, 0)

/-- A disk in test coordinates from which roads can be taken. -/
structure Deck (b : Bool) (d : P → E) : Prop where
  safe : MapsTo d (closedBall 0 (1 / 4)) (ball 0 512)
  smooth : ∀ x ∈ closedBall 0 (1 / 4), ContDiffAt ℝ 2 d x
  refl : ∀ x ∈ closedBall 0 (1 / 4), d (rnRefl x) = pcRefl (d x)
  close : ∀ x ∈ closedBall 0 (1 / 4), CBound 1 (d - flat b) x (1 / 1024)

namespace Deck

variable {d : P → E}

lemma rn_norm (x : Rn 2) : ‖rnUp x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [rnUp_apply]
  cases i using Fin.lastCases
  · rw [rnJoin_last, norm_zero]; exact norm_nonneg _
  · rw [rnJoin_castSucc]; exact norm_le_pi_norm ..

lemma proj_norm : ‖Size.plane.proj‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have h (p : P) : ‖(rnSplit p).1‖ ≤ ‖p‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm p i.castSucc
  exact max_le_max (h _) (h _)

lemma up_mem {x : Rn 2} (hx : x ∈ closedBall 0 (1 / 4)) :
    rnUp x ∈ closedBall 0 (1 / 4) :=
  mem_closedBall_zero_iff.mpr ((rn_norm _).trans (mem_closedBall_zero_iff.mp hx))

lemma flat_proj (x : Rn 2) :
    Size.plane.proj (flat b (rnUp x)) = annulusCenter b + (x, 0) := by
  have pair : Size.plane.up (x, 0) = (rnUp x, 0) := Prod.ext rfl (map_zero rnUp)
  change Size.plane.proj (Size.plane.up (annulusCenter b) + (rnUp x, 0)) = _
  rw [← pair, ← map_add, Size.proj_up]

lemma planar_disk (h : Deck b d) :
    AnnulusDisk b (Size.plane.proj ∘ d ∘ rnUp) where
  regular x hx := Size.plane.proj.contDiff.contDiffAt.comp x
    ((h.smooth _ (up_mem hx)).comp x rnUp.contDiff.contDiffAt)
  approx x hx := by
    have hn := rnUp.opNorm_le_bound zero_le_one (fun x => by rw [one_mul]; exact rn_norm x)
    have hc := ((h.close _ (up_mem hx)).comp_clm hn).clm Size.plane.proj
    refine (hc.mono (mul_le_of_le_one_left (by norm_num) proj_norm)).congr
      (Eventually.of_forall fun y => ?_)
    simp only [comp_apply, Pi.sub_apply, map_sub, flat_proj]

lemma lift_proj (h : Deck b d) {x : Rn 2} (hx : x ∈ closedBall 0 (1 / 4)) :
    pcUp ((Size.plane.proj ∘ d ∘ rnUp) x) = d (rnUp x) :=
  Size.plane.up_proj_refl (by rw [comp_apply, ← h.refl _ (up_mem hx), rnRefl_up])

lemma physical (h : Deck b d) (ht : t.Valid) {x : P} (hx : x ∈ closedBall 0 (1 / 4)) :
    Regular (t.C ∘ d) x ∧ (t.C ∘ d) (rnRefl x) = pcRefl ((t.C ∘ d) x) := by
  have hy := h.safe hx
  obtain ⟨a, ha, hp⟩ := ht.mirror.preserves
  have hc : Regular t.C (d x) :=
    ⟨(ht.mirror.analytic _ hy).of_le le_top, (hp _ hy).injective ((isSymp_std 3).smul ha.ne')⟩
  have hd : HasFDerivAt (flat b) (ContinuousLinearMap.inl ℝ P P) x :=
    (ContinuousLinearMap.inl ℝ P P).hasFDerivAt.const_add _
  have hr : Regular d x :=
    ⟨h.smooth x hx, injective_close (g := flat b) (h.close x hx) (by norm_num) hd
      (fun _ => le_max_left ..)⟩
  exact ⟨hr.post hc, by rw [comp_apply, comp_apply, h.refl x hx, ht.mirror.refl _ hy]⟩

/-- Lift roads on an accessible annulus disk to the spatial target statement. -/
theorem access (h : Deck b d) (ht : t.Valid)
    (render : ∀ x ∈ ball 0 (1 / 4), t.S.Render b f A x (t.C ∘ d)) :
    t.token.Access .space b f A := by
  obtain ⟨e, he, k, n, hk⟩ := ht.roads b _ h.planar_disk
  refine ⟨e, he, fun x hx => ?_⟩
  let target := pcUp ∘ t.token.target b ∘ e
  let disk := t.C ∘ d
  let input := disk ∘ liftK k
  have carry {y} (hy : y ∈ ball 0 t.token.δ) :
      t.S.Carries b n (input (rnUp y)) (target y) := by
    have hcy := (hk y hy).2.2.2.2
    rw [h.lift_proj (ball_subset_closedBall (hk y hy).1)] at hcy
    rw [show input (rnUp y) = disk (rnUp (k y)) from congrArg disk (lift_up k y)]
    exact hcy
  obtain ⟨hkm, hks, hkr, htg, -⟩ := hk x hx
  have hm : liftK k (rnUp x) ∈ ball 0 (1 / 4) := by
    rw [lift_up]
    exact mem_ball_zero_iff.mpr ((rn_norm _).trans_lt (mem_ball_zero_iff.mp hkm))
  have ht' : ContinuousAt target x :=
    pcUp.continuous.continuousAt.comp htg.continuousAt
  have hkr' := lift_regular (k := k) ⟨hks, hkr⟩
  have hi : Regular input (rnUp x) := hkr'.post (h.physical ht (ball_subset_closedBall hm)).1
  have hs : ∀ᶠ y in 𝓝 (rnUp x), input (rnRefl y) = pcRefl (input y) := by
    filter_upwards [hkr'.smooth.continuousAt (isOpen_ball.mem_nhds hm)] with y hy
    exact (congrArg disk (lift_refl k y)).trans (h.physical ht (ball_subset_closedBall hy)).2
  obtain ⟨g, hg, hc, hu, hr⟩ := branch_refl ht (carry hx)
    (by rw [← hs.self_of_nhds, rnRefl_up]) (pcRefl_up _)
  have hreg := hi.post hg
  refine ⟨g ∘ input, ⟨hreg.smooth, hreg.rank, ?_⟩, carries_cut ht hc.self_of_nhds, ?_,
    render_branch (render _ hm) hkr' hg hc⟩
  · filter_upwards [hs, hi.smooth.continuousAt.eventually hr] with y hy hz
    exact (congrArg g hy).trans hz
  · have pair := (hi.smooth.continuousAt.comp rnUp.continuous.continuousAt).prodMk ht'
    filter_upwards [isOpen_ball.mem_nhds hx, pair.eventually hu] with y hy hu
    exact hu (carry hy)

end Deck
end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Endgame

/-!
## The saddle transfer

We finish `PortAccess`. After entry, the aimed test crosses the stable
graph transversely. Thus, dwelling for increasing numbers of steps,
we render the unstable graph over an exit region; one more step gives
the rendered annulus disk required by `Deck.access`.
-/


namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Endgame

open Symp Metric Set Filter Function
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

variable {G : GateTest 3} {δ radius : ℝ} {L : Layout G δ radius} {b : Bool}
  {t : Scene} {p : Port} {η : ℝ}

/-! ## Setting up dwell -/

def shrink : P →L[ℝ] P := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ P
def grow : P ≃L[ℝ] P := scaleCLE P 2 (by norm_num)

def tilt (L : Layout G δ radius) := δ * L.s / 4096

lemma tilt_pos (L : Layout G δ radius) : 0 < tilt L := by
  unfold tilt
  est [L.pos, L.box.pos]

lemma tilt_le (L : Layout G δ radius) : tilt L ≤ 1 / 65536 := by
  unfold tilt
  est [L.pos, L.small, L.box.le]

/-- A dwell with small tilt. (We take a dummy parameter.) -/
abbrev Dwell (p : Port) (L : Layout G δ radius) :=
  Corner.Dwell 2 (fun _ : ℝ => p.step) shrink grow univ (7 / 4) (3 / 4) (tilt L)

lemma get_dwell (L : Layout G δ radius) (b : Bool) :
    ∃ η ∈ Ioc 0 (tilt L), ∀ {t p}, Port.Ready p t L b η → Nonempty (Dwell p L) := by
  have hs : ‖shrink‖ < 3 / 4 := (shrink.opNorm_le_bound (show 0 ≤ (1 / 2 : ℝ) by est)
    (fun x => by change ‖(1 / 2 : ℝ) • x‖ ≤ _; est)).trans_lt (by est)
  have e : grow.symm.toContinuousLinearMap = shrink := by rw [shrink, one_div]; rfl
  obtain ⟨η, hη, hd⟩ := Corner.dwell_perturb ℝ hs (B := grow) (by rw [e]; exact hs)
    (by est) (r := 7 / 4) (by est) (tilt_pos L)
  refine ⟨min η (tilt L), ⟨lt_min hη (tilt_pos L), min_le_right ..⟩, fun {t p} hr =>
    hd (by decide) isOpen_univ ?_ ?_⟩
  · exact fun _ _ z hz => (hr.regular z (mem_closedBall_zero_iff.mpr hz)).comp _ contDiffAt_snd
  · exact fun _ _ z hz => (hr.approx z (mem_closedBall_zero_iff.mpr hz)).mono (min_le_left ..)

namespace Dwell

variable (d : Dwell p L) {z : E} {x : P}

def s := d.stable 0
def u := d.unstable 0
def pair (n : ℕ) := d.ends n 0

lemma stable_bound (hx : ‖x‖ < 7 / 4) : CBound 1 d.s x (tilt L) :=
  cBound_one
    (((d.cd_stable trivial hx).comp _ (contDiffAt_const.prodMk contDiffAt_id)).of_le (by decide))
    (d.stable_small trivial hx) (d.stable_slope trivial hx)

lemma unstable_cd (hx : ‖x‖ < 7 / 4) : ContDiffAt ℝ 2 d.u x :=
  (d.cd_unstable trivial hx).comp _ (contDiffAt_const.prodMk contDiffAt_id)

lemma unstable_bound (hx : ‖x‖ < 7 / 4) : CBound 1 d.u x (tilt L) :=
  cBound_one ((d.unstable_cd hx).of_le (by decide)) (d.unstable_small trivial hx)
    (d.unstable_slope trivial hx)

lemma conv (hz : ‖z‖ < 7 / 4) :
    CConv 1 atTop z d.pair (fun y => (d.u y.2, d.s y.1)) :=
  chainConv ((cConv_const tendsto_const_nhds).prodMk cConv_id)
    ((d.conv_ends trivial hz).of_le (by decide))

lemma unstable_refl (hr : p.Ready t L b η) (hx : ‖x‖ < 7 / 4) :
    d.u (rnRefl x) = rnRefl (d.u x) := by
  let z := (d.u x, x)
  have hy : ‖(pcRefl z).2‖ < 7 / 4 := (rnRefl_norm x).trans_lt hx
  obtain ⟨f, hf, hn, hs⟩ := (d.unstable_iff (p := 0) (z := z) trivial hx).mp rfl
  refine ((d.unstable_iff (p := 0) trivial hy).mpr ⟨pcRefl ∘ f, congrArg pcRefl hf,
    fun i => (pcRefl_norm _).trans_lt (hn i), fun i => ?_⟩).symm
  exact (hr.refl _ (mem_closedBall_zero_iff.mpr (hn (i + 1)).le)).trans (congrArg pcRefl (hs i))

end Dwell

/-! ## Crossing the stable graph -/

lemma crossing {f : P → P} (hδ : 0 < δ) (hd : δ ≤ 1)
    (h : ∀ x ∈ closedBall 0 δ, CBound 1 (fun y => f y - y) x (δ / 2)) :
    ∃ x ∈ ball 0 δ, f x = 0 ∧ (fderiv ℝ f x).IsInvertible := by
  let g x := -(f x - x)
  have hm : MapsTo g (closedBall 0 δ) (ball 0 δ) := fun x hx =>
    mem_ball_zero_iff.mpr ((h x hx).neg.norm_le.trans_lt (by est [hδ]))
  let K : NNReal := ⟨δ / 2, by est [hδ]⟩
  have hk : δ / 2 < 1 := by est [hd]
  have hl : LipschitzOnWith K g (closedBall 0 δ) :=
    (convex_closedBall ..).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx => (h x hx).neg.contDiffAt.differentiableAt (by decide))
      (fun x hx => (h x hx).neg.norm_fderiv_le le_rfl)
  obtain ⟨x, hx, he, -⟩ := ContractingWith.exists_fixedPoint' (K := K)
    isClosed_closedBall.isComplete (hm.mono_right ball_subset_closedBall)
    ⟨hk, fun x y => hl x.2 y.2⟩ (mem_closedBall_self hδ.le) (edist_ne_top _ _)
  refine ⟨x, he ▸ hm hx, ?_, isInvertible_of_injective
    (injective_close (h x hx) hk (hasFDerivAt_id _) (fun _ => le_rfl)) rfl⟩
  change -(f x - x) = x at he
  vector [he]

variable {e : P → E} {x : P}

lemma aimed_in (L : Layout G δ radius) (he : Aimed δ (δ / 5) e)
    (hx : x ∈ closedBall 0 δ) : e x ∈ closedBall 0 (2 * δ) :=
  aim_mem he (by est [L.box.pos]) hx

/-- The entry disk stays close after scaling. -/
lemma entry_est (hr : p.Ready t L b η) (hη : η ≤ tilt L)
    (he : Aimed δ (δ / 5) e) (hx : x ∈ closedBall 0 δ) :
    let z := p.entry ∘ e
    ContDiffAt ℝ 1 z x ∧
    CBound 1 (fun y => (z y).1) x (3 / 2) ∧
    CBound 1 (fun y => (z y).2 - L.s • y) x (δ * L.s / 4) := by
  intro z
  have eb := (aim_bound he hx).mono (N := 2) (by est [L.box.le])
  have err := ((hr.strip _ (aimed_in L he hx)).mono hη).comp eb
  norm_num at err
  have fst : CBound 1 (fun y => (z y).1) x (3 / 2) := by
    have hb : ‖bump‖ = 5 / 4 := by rw [bump, Pi.norm_single]; est
    refine ((err.fst.add ((CBound.const bump).sub (eb.fst.const_smul L.s))).mono
      (by est [hb, L.pos, L.small, tilt_le L])).congr ?_
    exact Eventually.of_forall fun _ => (sub_add_cancel ..).symm
  have snd : CBound 1 (fun y => (z y).2 - L.s • y) x (δ * L.s / 4) := by
    refine ((err.snd.add ((he x hx).snd.const_smul L.s)).mono
      (by unfold tilt; est [L.pos, L.box.pos])).congr (Eventually.of_forall fun y => ?_)
    change (z y).2 - L.s • y =
      ((z y).2 - L.s • (e y).2) + L.s • ((e y).2 - y)
    vector
  refine ⟨fst.contDiffAt.prodMk ?_, fst, snd⟩
  have h := snd.contDiffAt.add ((contDiffAt_const (c := L.s)).smul contDiffAt_id)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

namespace Dwell
variable (d : Dwell p L)

/-- Intersection equation after scaling. -/
def residual (z : P → E) (x : P) : P :=
  L.s⁻¹ • ((z x).2 - d.s (z x).1)

structure Transverse (z : P → E) (x : P) : Prop where
  mem : x ∈ ball 0 δ
  smooth : ContDiffAt ℝ 1 z x
  norm : ‖(z x).1‖ < 7 / 4
  solves : d.residual z x = 0
  rank : (fderiv ℝ (d.residual z) x).IsInvertible

lemma transverse (hr : p.Ready t L b η) (hη : η ≤ tilt L)
    (he : Aimed δ (δ / 5) e) :
    ∃ x, d.Transverse (p.entry ∘ e) x := by
  let z := p.entry ∘ e
  have hn {x} (hx : x ∈ closedBall 0 δ) : ‖(z x).1‖ < 7 / 4 :=
    (entry_est hr hη he hx).2.1.norm_le.trans_lt (by est)
  have hc (x) (hx : x ∈ closedBall 0 δ) :
      CBound 1 (fun y => d.residual z y - y) x (δ / 2) := by
    obtain ⟨-, hf, hs⟩ := entry_est hr hη he hx
    have hb := (d.stable_bound (hn hx)).comp (f := fun y => (z y).1) hf
    refine (((hs.sub hb).const_smul L.s⁻¹).mono ?_).congr
      (Eventually.of_forall fun y => ?_)
    · norm_num
      unfold tilt
      est [L.pos, L.box.pos]
    · change _ = L.s⁻¹ • ((z y).2 - L.s • y - d.s (z y).1)
      unfold residual
      vector [L.pos]
  obtain ⟨x, hx, h₁, h₂⟩ := crossing L.box.pos L.box.le hc
  have hx' := ball_subset_closedBall hx
  exact ⟨x, hx, (entry_est hr hη he hx').1, hn hx', h₁, h₂⟩

/-! ## From a transverse entry to rendering the unstable graph -/

def graph (u : P) : E := (d.u u, u)

variable {a : P} {v : P → P}

/-- From the entry disk, dwell and exit at prescribed position `v`. -/
lemma linger {z : P → E} (hx : d.Transverse z x)
    (hv : ContDiffAt ℝ 1 v a) (ha : ‖v a‖ < 7 / 4) :
    ∃ (k : ℕ → P → P) (out : ℕ → P → E),
      CConv 1 atTop a k (fun _ => x) ∧ CConv 1 atTop a out (d.graph ∘ v) ∧
      ∀ᶠ u in atTop ×ˢ 𝓝 a, ∃ w, Corner.Segment p.step (7 / 4) u.1 w ∧
        w 0 = z (k u.1 u.2) ∧ w u.1 = out u.1 u.2 := by
  -- Boundary data for exit parameter and entry parameter.
  let B (q : E) : E := ((z q.2).1, v q.1)
  have hn : ‖B (a, x)‖ < 7 / 4 := Corner.mk_norm_lt.mpr ⟨hx.norm, ha⟩
  have hi := cConv_id (k := 1) (l := atTop (α := ℕ)) (x := (a, x))
  have hz := chainConv hi.snd (cConv_fixed (hx.smooth.eventually (by simp)))
  have hv' := chainConv hi.fst (cConv_fixed (hv.eventually (by simp)))
  have hb : CConv 1 (atTop (α := ℕ)) (a, x) (fun _ => B) B := hz.fst.prodMk hv'
  have hp := chainConv hb (d.conv hn)
  -- Matching equation and solution germs.
  let F (n : ℕ) (q : E) := L.s⁻¹ • ((z q.2).2 - (d.pair n (B q)).2)
  have hf : CConv 1 atTop (a, x) F (fun q => d.residual z q.2) :=
    (cConv_const tendsto_const_nhds).smul (hz.snd.sub hp.snd)
  obtain ⟨k, hk, he⟩ : ∃ k, CConv 1 atTop a k (fun _ => x) ∧
      ∀ᶠ u in atTop ×ˢ 𝓝 a, F u.1 (u.2, k u.1 u.2) = 0 := by
    have h := hf.implicit_graph le_rfl continuousAt_const
      (Eventually.of_forall fun _ => hx.solves) hx.rank
    exact ⟨_, h.conv, h.solves⟩
  have hq := cConv_id.prodMk hk
  refine ⟨k, _, hk, (chainConv hq (hp.fst.prodMk hv') :), ?_⟩
  have hnorm := (chainConv hq hb).tendsto.norm.eventually (gt_mem_nhds hn)
  filter_upwards [he, hnorm] with u hu hn
  refine ⟨_, d.segment (p := 0) trivial hn u.1, ?_, d.path_last trivial hn u.1⟩
  rw [d.path_zero trivial hn]
  exact Prod.ext rfl
    (sub_eq_zero.mp ((smul_eq_zero.mp hu).resolve_left (inv_ne_zero L.pos.ne'))).symm

lemma carry (hr : p.Ready t L b η) (z : E) (hz : z ∈ closedBall 0 (2 * δ))
    {n : ℕ} {w : ℕ → E} (hw : Corner.Segment p.step (7 / 4) n w)
    (he : w 0 = p.entry z) :
    t.S.Carries b (t.n + n * t.n + t.n)
      (t.chart L (G.box b z)) (t.C (saddle b (p.step (w n)))) := by
  have step {i} (hi : i ≤ n) := hr.step (w i) (mem_closedBall_zero_iff.mpr (hw.norm i hi).le)
  have mid (i) (hi : i ≤ n) : t.S.Carries b (t.n + i * t.n)
      (t.chart L (G.box b z)) (t.C (saddle b (w i))) := by
    induction i with
    | zero => rw [zero_mul, add_zero, he]; exact hr.entry z hz
    | succ i ih =>
      rw [Nat.succ_mul, ← add_assoc, ← hw.step i hi]
      exact (ih (Nat.le_of_succ_le hi)).trans (step (Nat.le_of_succ_le hi))
  exact (mid n le_rfl).trans (step le_rfl)

lemma graph_cube {u} (hu : ‖u‖ < 7 / 4) : d.graph u ∈ cube :=
  mem_closedBall_zero_iff.mpr (Corner.mk_norm_le.mpr
    ⟨(d.unstable_bound hu).norm_le.trans (by est [tilt_le L]), hu.le⟩)

def leave (b : Bool) := saddle b ∘ p.step ∘ d.graph

lemma render (ht : t.Valid) (hr : p.Ready t L b η) (hη : η ≤ tilt L)
    (he : Aimed δ (δ / 5) e) (hv : ContDiffAt ℝ 1 v a) (ha : ‖v a‖ < 7 / 4) :
    t.S.Render b (t.chart L ∘ G.box b ∘ e) (ball 0 δ) a (t.C ∘ d.leave b ∘ v) := by
  obtain ⟨x, hx⟩ := d.transverse hr hη he
  obtain ⟨k, out, hk, ho, hw⟩ := d.linger hx hv ha
  have hc := d.graph_cube ha
  have hr' : ContDiffAt ℝ 2 (t.C ∘ saddle b ∘ p.step) ((d.graph ∘ v) a) :=
    ((ht.mirror.analytic _ (hr.safe _ hc)).of_le le_top).comp (f := saddle b ∘ p.step) _
      ((smooth_saddle b).contDiffAt.comp _ (hr.regular _ hc))
  have h := chainConv ho (cConv_fixed ((hr'.of_le (by decide)).eventually (by simp)))
  obtain ⟨I, hI, U, hU, hsub⟩ := mem_prod_iff.mp
    (hw.and (hk.tendsto.eventually (isOpen_ball.mem_nhds hx.mem)))
  obtain ⟨V, hV, -, hs, -⟩ := hk
  refine ⟨_, h, _, inter_mem hU hV, ?_⟩
  filter_upwards [hI, hs] with i hi hs
  refine ⟨k i, t.n + i * t.n + t.n, fun y hy => ?_⟩
  obtain ⟨⟨w, hw, he', ho⟩, hm⟩ := hsub (a := (i, y)) ⟨hi, hy.1⟩
  refine ⟨hs y hy.2, hm, ?_⟩
  rw [← ho]
  exact carry hr _ (aimed_in L he (ball_subset_closedBall hm)) hw he'

end Dwell

/-! ## The exit disk -/

def shift (b : Bool) : P := Pi.single 0 (annulusX b - centerX b)

lemma shift_norm (b) : ‖shift b‖ = 3 := by
  rw [shift, Pi.norm_single]
  cases b <;> norm_num [annulusX, centerX]

lemma up_single (x : ℝ) : rnUp (Pi.single 0 x) = (Pi.single 0 x : P) := by
  funext i
  rw [rnUp_apply]
  cases i using Fin.lastCases with
  | last => rw [rnJoin_last, Pi.single_eq_of_ne (by decide)]
  | cast i =>
    rw [rnJoin_castSucc]
    fin_cases i <;> rfl

lemma shift_center (b) : pcUp (annulusCenter b) = center b + (shift b, 0) := by
  refine Prod.ext ?_ ?_
  · change rnUp (Pi.single 0 _) = Pi.single 0 (centerX b) + shift b
    rw [up_single, shift, ← Pi.single_add, add_sub_cancel]
  · change rnUp 0 = Pi.single 2 0 + 0
    rw [map_zero, Pi.single_zero, add_zero]

def pre (b : Bool) (x : P) := (1 / 2 : ℝ) • (shift b + x)

lemma pre_refl (b : Bool) (x) : pre b (rnRefl x) = rnRefl (pre b x) := by
  have h : rnRefl (shift b) = shift b := by rw [shift, ← up_single, rnRefl_up]
  rw [pre, pre, map_smul, map_add, h]

lemma pre_cd (b) : ContDiff ℝ 2 (pre b) :=
  (contDiff_const (c := (1 / 2 : ℝ))).smul ((contDiff_const (c := shift b)).add contDiff_id)

lemma pre_norm (b) (hx : x ∈ closedBall 0 (1 / 4)) : ‖pre b x‖ < 7 / 4 := by
  unfold pre
  est [shift_norm b, mem_closedBall_zero_iff.mp hx]

lemma pre_bound (b) (hx : x ∈ closedBall 0 (1 / 4)) : CBound 1 (pre b) x 2 :=
  (((CBound.const _).add CBound.id).const_smul _).mono
    (by est [shift_norm b, mem_closedBall_zero_iff.mp hx])

namespace Dwell
variable (d : Dwell p L)

lemma leave_close (hr : p.Ready t L b η) (hη : η ≤ tilt L)
    (hx : x ∈ closedBall 0 (1 / 4)) :
    CBound 1 (d.leave b ∘ pre b - flat b) x (1 / 1024) := by
  have hp := pre_bound b hx
  have hn := pre_norm b hx
  have hu : CBound 1 (d.u ∘ pre b) x (2 * tilt L) :=
    ((d.unstable_bound hn).comp hp).mono (by norm_num; est)
  let z := d.graph ∘ pre b
  have hz : CBound 1 z x 2 :=
    (hu.prodMk hp).mono (by est [tilt_le L])
  have err : CBound 1 ((p.step - linear) ∘ z) x (2 * tilt L) :=
    (((hr.approx (z x) (d.graph_cube hn)).mono hη).comp hz).mono (by norm_num; est)
  refine ((err.snd.prodMk (err.fst.add (hu.const_smul (1 / 2)))).mono
    (by est [tilt_le L])).congr (Eventually.of_forall fun y => ?_)
  change center b + ((p.step (z y)).2, (p.step (z y)).1) - flat b y =
    ((p.step (z y)).2 - (2 : ℝ) • pre b y,
      (p.step (z y)).1 - (1 / 2 : ℝ) • (z y).1 + (1 / 2 : ℝ) • (z y).1)
  rw [sub_add_cancel, flat, shift_center, pre]
  vector

lemma deck (hr : p.Ready t L b η) (hη : η ≤ tilt L) : Deck b (d.leave b ∘ pre b) where
  safe _ hx := hr.safe _ (d.graph_cube (pre_norm b hx))
  smooth x hx := by
    have hn := pre_norm b hx
    have hg : ContDiffAt ℝ 2 d.graph (pre b x) :=
      (d.unstable_cd hn).prodMk contDiffAt_id
    exact ((smooth_saddle b).contDiffAt.comp _
      ((hr.regular _ (d.graph_cube hn)).comp _ hg)).comp x (pre_cd b).contDiffAt
  refl x hx := by
    have hn := pre_norm b hx
    have hg : d.graph (rnRefl (pre b x)) = pcRefl (d.graph (pre b x)) :=
      Prod.ext (d.unstable_refl hr hn) rfl
    simp only [leave, comp_apply, pre_refl, hg, hr.refl _ (d.graph_cube hn), saddle_refl]
  close _ := d.leave_close hr hη

end Dwell

theorem port_access : PortAccess := by
  intro G δ radius L b
  obtain ⟨η, hη, hd⟩ := get_dwell L b
  refine ⟨η, hη.1, fun t ht p hr e he => ?_⟩
  obtain ⟨d⟩ := hd hr
  exact (d.deck hr hη.2).access ht fun _ hx => d.render ht hr hη.2 he
    ((pre_cd b).contDiffAt.of_le (by decide)) (pre_norm b (ball_subset_closedBall hx))

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Endgame

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D

open Symp

public theorem endgame : (∀ av, Polished av → Play av) →
    ModelSupply → EquivApprox → KickApprox → Spec := by
  intro play ms ha kick
  apply Endgame.rounded kick
  intro av h d s
  have pol := Endgame.polish ha h
  cases s with
  | plane => exact Endgame.plane ms pol
  | space => exact Endgame.spatial ha Endgame.port_access (play av pol)

end OAI.MathematicalPhysics.NewtonianGravity.Two.D
