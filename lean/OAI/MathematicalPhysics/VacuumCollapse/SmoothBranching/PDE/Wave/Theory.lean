module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.ReductionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveSmoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESlabAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Resid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import Mathlib.Tactic.ScopedNS

/-!
# Transfer of existence and stability to wave equations

Here we conclude the perturbative wave theory using

* the first-order symmetric-system theory;
* the symmetric reduction and constraint propagation;
* the slab Sobolev calculus;
* (for classical convergence) uniqueness on periodic slabs.

See the APIs of the respective components. These tools ultimately provide
the local solvability / stability inputs used throughout the manuscript
(e.g., the nonlinear correction stage in Vu).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed

namespace Transfer
open SmoothBranching.Extensions

variable {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} {l : Filter ι} {m : ℕ} {I : Set ℝ} {δ : ι → ℝ}

local notation "X" => V 4
local notation "Y" => V 3

/-! ## Helpers for localized smoothness on compact ranges -/

section
variable {U : Set P} {p q : ι → X → P}

/-- Stay compactly within an open set. -/
structure Warm (U : Set P) (I : Set ℝ) (l : Filter ι) (p : ι → X → P) : Prop where
  isOpen : IsOpen U
  range : ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ᶠ i in l, MapsTo (p i) (slab I) K

omit [NormedSpace ℝ P] in
lemma Warm.inside (h : Warm U I l p) : ∀ᶠ i in l, MapsTo (p i) (slab I) U :=
  let ⟨_, _, hs, hp⟩ := h.range
  hp.mono fun _ hi => hi.mono_right hs

lemma plus_error (hδ : Tendsto δ l (𝓝 0)) (hp : Good (HFull m I) l p)
    (he : OK (HFull m I) l (fun i => q i - p i) δ) :
    Good (HFull m I) l q :=
  ((he.good hδ).add hp).congr (Eventually.of_forall fun _ => sub_add_cancel ..)

variable [FiniteDimensional ℝ E]

omit [NormedSpace ℝ P] in
lemma Warm.preimage {f : E → P} {e : ι → X → E} {V : Set E}
    (h : Warm U I l (fun i x => f (e i x))) (hf : Continuous f)
    (hv : IsOpen V) (hs : f ⁻¹' U ⊆ V)
    (hm : 10 ≤ m) (he : Good (HFull m I) l e) :
    Warm V I l e := by

  obtain ⟨K, hK, hsK, hk⟩ := h.range
  obtain ⟨L, hL, hL'⟩ := he.m_compact (by omega)
  refine ⟨hv, L ∩ f ⁻¹' K, hL.inter_right (hK.isClosed.preimage hf),
    fun _ hx => hs (hsK hx.2), ?_⟩
  filter_upwards [hL', hk] with i b a x hx
  exact ⟨b hx, a hx⟩

variable [FiniteDimensional ℝ P]

lemma Warm.more (h : Warm U I l p) (hm : 10 ≤ m) {v : ι → X → E}
    (hg : Good (HFull m I) l (fun i x => (p i x, v i x))) :
    Warm (U ×ˢ univ) I l (fun i x => (p i x, v i x)) :=
  Warm.preimage h continuous_fst (h.isOpen.prod isOpen_univ)
    (fun _ hx => ⟨hx, trivial⟩) hm hg

lemma Warm.comp (h : Warm U I l p) (hm : 10 ≤ m) (hp : Good (HFull m I) l p)
    {f : P → E} (hf : ContDiffOn ℝ ∞ f U) :
    Good (HFull m I) l (fun i x => f (p i x)) :=
  let ⟨_, hK, hs, hk⟩ := h.range
  hp.m_comp (by omega) hK (fun _ hx =>
    (hf.contDiffAt (h.isOpen.mem_nhds (hs hx))).of_le
      (WithTop.coe_le_coe.mpr le_top)) hk

lemma Warm.move (h : Warm U I l p) (hm : 10 ≤ m) (hδ : Tendsto δ l (𝓝 0))
    (he : OK (HFull m I) l (fun i => q i - p i) δ) :
    Warm U I l q :=

  let ⟨_, hK, hs, hk⟩ := h.range
  let ⟨_, hL, _, hs, hl⟩ := he.m_mapsTo hδ (by omega) hK h.isOpen hs hk
  ⟨h.isOpen, _, hL, hs, hl⟩

lemma Warm.diff (h : Warm U I l p) (hm : 10 ≤ m) (hI : IsOpen I) (hδ : Tendsto δ l (𝓝 0))
    (hp : Good (HFull m I) l p)
    (he : OK (HFull m I) l (fun i => q i - p i) δ)
    {f : P → E} (hf : ContDiffOn ℝ ∞ f U) :
    OK (HFull m I) l (fun i x => f (q i x) - f (p i x)) δ := by
  obtain ⟨_, hK, hs, hk⟩ := h.range
  obtain ⟨_, hL, hl, hs, hq⟩ := he.m_mapsTo hδ (by omega) hK h.isOpen hs hk
  exact (plus_error hδ hp he).m_comp_sub hp he hI (by omega) hL
    (fun _ hx => (hf.contDiffAt (h.isOpen.mem_nhds (hs hx))).of_le
      (WithTop.coe_le_coe.mpr le_top)) hq (hk.mono fun _ hi => hi.mono_right hl)

end

/-! ## Trial states and residuals -/

variable {W : Wave P E} (R : Reduction W)

def state (p : X → P) (v : X → E) (x : X) : State E :=
  (v x, R.enc ((p x, v x), grad v x))

lemma good_sum {f : ι → X → Fin 4 → E}
    (h : ∀ k, Good (HFull m I) l (fun i x => f i x k)) :
    Good (HFull m I) l (fun i x => ∑ k, f i x k) := by
  refine (OK.sum (s := Finset.univ) (F := fun i k x => f i x k)
      (Eventually.of_forall fun _ => zero_le_one) (fun j _ => h j)).congr ?_
  exact Eventually.of_forall fun _ => funext fun _ => Finset.sum_apply ..

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

section

variable {p : ι → X → P} {v r : ι → X → E}
    (hm : 10 ≤ m) (hI : IsOpen I)
    (warm : Warm W.dom I l (fun i x => (p i x, v i x)))

include hm hI

omit [FiniteDimensional ℝ E] in
lemma good_pack (hp : Good (HFull (m+1) I) l p) (hr : Good (HFull m I) l r) :
    Good (HFull m I) l (fun i => pack (p i) (r i)) :=
  ((hp.f_lower m.le_succ).m_prodMk (hp.f_grad hI (by omega))).m_prodMk hr

include warm

lemma good_state (hp : Good (HFull m I) l p) (hv : Good (HFull (m+1) I) l v) :
    Good (HFull m I) l (fun i => state R (p i) (v i)) :=
  let gv := hv.f_lower m.le_succ
  let g := (hp.m_prodMk gv).m_prodMk (hv.f_grad hI (by omega))
  gv.m_prodMk ((warm.more hm g).comp hm g R.enc_smooth)

lemma good_resid (hp : Good (HFull m I) l p) (hv : Good (HFull (m+2) I) l v) :
    Good (HFull m I) l (fun i => W.resid (p i) (v i)) := by
  have g := hp.m_prodMk (hv.f_lower (by omega))
  have g1 := g.m_prodMk ((hv.f_lower (m+1).le_succ).f_grad hI (by omega))
  have gf := (warm.more hm g1).comp hm g1 W.smooth_F
  let pp := fun i x => wavePrincipal (W.metric (p i) (v i) x)⁻¹ (v i) x
  suffices h : Good (HFull m I) l pp from h.sub gf
  refine good_sum fun i => good_sum fun j => ?_
  have hg : ContDiffOn ℝ ∞ (fun z => (W.g z)⁻¹ i j) W.dom := fun _ hx =>
    (((W.smooth_g.contDiffAt (W.open_dom.mem_nhds hx)).matrix_inv
      (W.sliced _ hx).det_ne).matrix_elem i j).contDiffWithinAt
  exact (warm.comp hm g hg).m_good_mul
    ((hv.f_pd hI (by omega) j).f_pd hI (by omega) i)
    (ContinuousLinearMap.lsmul ℝ ℝ) (by omega)

end

lemma regular {v : ι → X → E} (h : Good (HFull m I) l v)
    (hm : 10 ≤ m) (hI : IsOpen I) :
    ∀ᶠ i in l, PerOn I (v i) ∧ ContDiffOn ℝ 2 (v i) (slab I) ∧
      ∀ x ∈ slab I, ContDiffAt ℝ 2 (v i) x :=
  let ⟨_, _, e⟩ := h.bound
  e.mono fun _ b =>
    let cd : ContDiffOn ℝ 2 _ _ :=
      b.contDiffOn (k := 2) hI (by omega)
    ⟨b.perOn, cd, fun _ hx => cd.contDiffAt ((isOpen_slab hI).mem_nhds hx)⟩

lemma lift_resid {p : ι → X → P} {v r : ι → X → E}
    (hm : 10 ≤ m) (hI : IsOpen I)
    (warm : Warm W.dom I l (fun i x => (p i x, v i x)))
    (hp : Good (HFull m I) l p) (hv : Good (HFull m I) l v)
    (he : OK (HFull m I) l (fun i => r i - W.resid (p i) (v i)) δ) :
    OK (HFull m I) l
      (fun i => 0 - R.S.resid (pack (p i) (r i)) (state R (p i) (v i))) δ := by
  refine ((warm.comp hm (hp.m_prodMk hv) R.lift_smooth).m_good_mul he
    (.id ℝ _) (by omega)).m_congr hI ?_
  filter_upwards [regular hp hm hI, regular hv hm hI, warm.inside] with i cp cv rng x hx
  unfold state
  rw [Pi.sub_apply, Pi.zero_apply, zero_sub, R.resid _ ((cp.2.2 x hx).of_le one_le_two)
    (cv.2.2 x hx) (rng hx), ← map_neg, neg_sub]
  rfl

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
lemma below (p : ι → X → P) {v w : ι → X → E}
    (h : OK (HFull m I) l (fun i => w i - v i) δ) :
    OK (HFull m I) l (fun i x => (p i x, w i x) - (p i x, v i x)) δ := by
  have z : OK (HFull m I) l (fun i => p i - p i) δ := by
    simp only [sub_self]
    exact OK.zero h.nonneg
  exact z.m_prodMk h

/-! ## Transfer of initial data -/

def initialGrad (d e : Y → E) (x : Y) : Fin 4 → E :=
  Fin.cases (e x) (grad d x)

def initial (τ : ℝ) (p : X → P) (d e : Y → E) (x : Y) : State E :=
  (d x, R.enc ((p (tx τ x), d x), initialGrad d e x))

/-- The error in initial data transfers to the symmetric-system initial data.
Extend the data errors as stationary fields and then slice. -/
lemma initial_error {p : ι → X → P} {v : ι → X → E} {d e : ι → Y → E}
    {τ : ℝ} (hm : 10 ≤ m) (hI : IsOpen I) (hτ : τ ∈ I)
    (warm : Warm W.dom I l (fun i x => (p i x, v i x)))
    (hp : Good (HFull m I) l p) (hv : Good (HFull (m+1) I) l v)
    (hδ : Tendsto δ l (𝓝 0))
    (hd : OK (HBall (m+1)) l (fun i => d i - slice (v i) τ) δ)

    (he : OK (HBall m) l (fun i => e i - slice (pd 0 (v i)) τ) δ) :
    OK (HBall m) l (fun i =>
      initial R τ (p i) (d i) (e i) - slice (state R (p i) (v i)) τ) δ := by
  let w := fun i x => v i x + (d i (sp x) - v i (tx τ (sp x)))
  have hw : OK (HFull (m+1) I) l (fun i => w i - v i) δ :=
    (hd.m_stationary (by omega)).congr (Eventually.of_forall fun _ =>
      funext fun _ => (add_sub_cancel_left ..).symm)
  let G (i : ι) (x : X) : Fin 4 → E :=
    Fin.cases (pd 0 (v i) x + (e i (sp x) - pd 0 (v i) (tx τ (sp x))))
      (fun j => pd j.succ (w i) x)
  have hG : OK (HFull m I) l (fun i => G i - grad (v i)) δ := by
    refine OK.m_pi (Fin.cases ?_ (fun j => ?_))
    · exact (he.m_stationary (by omega)).congr (Eventually.of_forall fun _ =>
        funext fun _ => (add_sub_cancel_left ..).symm)
    · exact (hw.f_grad_sub hI (by omega) (hv.m_diff (by omega))).m_apply j.succ
  have err := hw.f_lower m.le_succ
  have g := (hp.m_prodMk (hv.f_lower m.le_succ)).m_prodMk (hv.f_grad hI (by omega))
  have change_enc := (warm.more hm g).diff (q := fun i x => ((p i x, w i x), G i x))
    hm hI hδ g ((below p err).m_prodMk hG) R.enc_smooth
  refine ((err.m_prodMk change_enc).m_slice hτ).congr ?_

  filter_upwards [(plus_error hδ hv hw).m_diff (by omega)] with i cw
  have wd (x : Y) : w i (tx τ x) = d i x := by
    unfold w
    rw [sp_tx, add_sub_cancel]
  funext x
  have Gi : G i (tx τ x) = initialGrad (d i) (e i) x := by
    refine funext (Fin.cases ?_ fun j => ?_)
    · unfold G initialGrad
      rw [Fin.cases_zero, Fin.cases_zero, sp_tx, add_sub_cancel]
    · change pd j.succ (w i) _ = pd j (d i) _
      rw [← pd_tx_right (cw (tx τ x) hτ), funext wd]
  rw [slice_apply, Gi]
  simp only [Pi.sub_apply, wd]
  rfl

/-! ## Decoding -/

def decode (p : X → P) (z : X → State E) (x : X) : Fin 4 → E :=
  R.dec ((p x, (z x).1), (z x).2)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
lemma recover {p : X → P} {r : X → E} {d e : Y → E} {z : X → State E}
    {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    (hp : ContDiffOn ℝ 1 p (slab (Ioo a b))) (hpp : PerOn (Ioo a b) p)
    (hz : ContDiffOn ℝ 2 z (slab (Ioo a b))) (hzp : PerOn (Ioo a b) z)
    (hr : ContinuousOn r (slab (Ioo a b)))
    (hw : ∀ x ∈ slab (Ioo a b), (p x, (z x).1) ∈ W.dom)
    (h0 : slice z τ = initial R τ p d e)
    (hres : EqOn (R.S.resid (pack p r) z) 0 (slab (Ioo a b))) :
    let u := fun x => (z x).1
    EqOn (decode R p z) (grad u) (slab (Ioo a b)) ∧
      slice u τ = d ∧ slice (pd 0 u) τ = e ∧
      EqOn (W.resid p u) r (slab (Ioo a b)) := by
  intro u
  have ud : slice u τ = d :=
    funext fun x => congrArg Prod.fst (congrFun h0 x)
  have gi (x : Y) : decode R p z (tx τ x) = initialGrad d e x := by
    have zi : z (tx τ x) = _ := congrFun h0 x
    have hi := hw (tx τ x) hτ
    rw [zi] at hi
    unfold decode
    rw [zi]
    exact R.dec_enc _ hi _

  have consistent (x : X) (hx : x 0 = τ) (i : Fin 3) :
      decode R p z x i.succ = pd i.succ u x := by
    rw [← tx_sp x, hx, gi]
    have cu : DifferentiableAt ℝ u (tx τ (sp x)) :=
      (hz.fst.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hτ)).differentiableAt (by norm_num)
    change pd i d _ = _
    rw [← ud]
    exact pd_tx_right cu _
  obtain ⟨g, eq⟩ := R.recover hτ hp hz hpp hzp hr hw consistent hres
  refine ⟨g, ud, funext fun x => ?_, eq⟩
  exact congrFun ((g (x := tx τ x) hτ).symm.trans (gi x)) 0

lemma decode_entry {p : ι → X → P} {v : ι → X → E} {z : ι → X → State E}
    (hm : 10 ≤ m) (hI : IsOpen I)
    (warm : Warm W.dom I l (fun i x => (p i x, v i x)))
    (hp : Good (HFull m I) l p)
    (hs : Good (HFull m I) l (fun i => state R (p i) (v i)))
    (hδ : Tendsto δ l (𝓝 0))
    (hz : OK (HFull m I) l (fun i => z i - state R (p i) (v i)) δ) :
    Warm W.dom I l (fun i x => (p i x, (z i x).1)) ∧
    OK (HFull m I) l (fun i => decode R (p i) (z i) - grad (v i)) δ := by
  have hf : OK (HFull m I) l (fun i x => (z i x).1 - v i x) δ := hz.m_fst

  have hpv := below p (w := fun i x => (z i x).1) (v := v) hf
  refine ⟨warm.move hm hδ hpv, ?_⟩
  have hv : Good (HFull m I) l v := hs.m_fst
  have g := (hp.m_prodMk hv).m_prodMk hs.m_snd
  refine ((warm.more hm g).diff (q := fun i x => ((p i x, (z i x).1), (z i x).2))
    hm hI hδ g (hpv.m_prodMk hz.m_snd) R.dec_smooth).m_congr hI ?_
  filter_upwards [warm.inside] with i hi x hx
  exact congrArg (_ - ·) (R.dec_enc _ (hi hx) _).symm

/-! ## Solving -/

include R in
lemma solve [SymAPI] {a b τ : ℝ} (hm : 10 ≤ m) (hτ : τ ∈ Ioo a b)
    {p : ι → X → P} {v r : ι → X → E} {d e : ι → Y → E}
    (warm : Warm W.dom (Ioo a b) l (fun i x => (p i x, v i x)))
    (hp : Good (HFull (m+1) (Ioo a b)) l p)
    (hv : Good (HFull (m+2) (Ioo a b)) l v)
    (hδ : Tendsto δ l (𝓝 0))
    (hd : OK (HBall (m+1)) l (fun i => d i - slice (v i) τ) δ)
    (he : OK (HBall m) l (fun i => e i - slice (pd 0 (v i)) τ) δ)
    (hr : OK (HFull m (Ioo a b)) l (fun i => r i - W.resid (p i) (v i)) δ) :
    ∃ u : ι → X → E, OK (HFull (m+1) (Ioo a b)) l (fun i => u i - v i) δ ∧
      ∀ᶠ i in l, (∀ x ∈ slab (Ioo a b), (p i x, u i x) ∈ W.dom) ∧
        slice (u i) τ = d i ∧ slice (pd 0 (u i)) τ = e i ∧
        EqOn (W.resid (p i) (u i)) (r i) (slab (Ioo a b)) := by
  have hI : IsOpen (Ioo a b) := isOpen_Ioo
  -- Boundedness of comparison
  have gp := hp.f_lower m.le_succ
  have gv := hv.f_lower (m+1).le_succ
  have gr := plus_error hδ (good_resid hm hI warm gp hv) hr
  have pk := good_pack hm hI hp gr
  have hs := good_state R (hm.trans m.le_succ) hI warm hp hv
  have gs := hs.f_lower m.le_succ
  have ws := Warm.preimage (U := W.dom) (E := (State P × E) × State E)
    (f := fun q => (q.1.1.1, q.2.1)) warm
    (continuous_fst.fst.fst.prodMk continuous_snd.fst)
    R.S.open_dom (fun _ h => (R.dom _ _).mpr h) hm (pk.m_prodMk gs)
  -- First order theory
  obtain ⟨_, hK, hKs, hpv⟩ := ws.range
  obtain ⟨z, ez, eq⟩ := SymAPI.solve R.S hm hτ hK hKs pk hs
    (hpv.mono fun _ hi _ hx => hi hx) hδ
    (initial_error R hm hI hτ warm gp gv hδ hd he)
    (lift_resid R hm hI warm gp (gv.f_lower m.le_succ) hr)
  have gz := plus_error hδ gs ez
  let u := fun i x => (z i x).1
  obtain ⟨wu, eg⟩ := decode_entry R hm hI warm gp gs hδ ez
  -- Propagate gradient constraint
  have solution : ∀ᶠ i in l, EqOn (decode R (p i) (z i)) (grad (u i)) (slab (Ioo a b)) ∧
      slice (u i) τ = d i ∧ slice (pd 0 (u i)) τ = e i ∧
      EqOn (W.resid (p i) (u i)) (r i) (slab (Ioo a b)) := by
    filter_upwards [regular gp hm hI, regular gz hm hI, regular gr hm hI, eq, wu.inside]
      with i cp cz cr q w
    exact recover R hτ (cp.2.1.of_le one_le_two) cp.1 cz.2.1 cz.1 cr.2.1.continuousOn
      (fun _ hx => w hx) q.1 q.2
  refine ⟨u, ?_, ?_⟩
  · -- Recover one more derivative
    have eu : OK (HFull m (Ioo a b)) l (fun i => u i - v i) δ := ez.m_fst
    exact eu.f_upgrade_sub hI (by omega) (hv.m_diff (by omega))
      (eg.m_congr hI (solution.mono fun _ hi _ hx => congrArg (· - _) (hi.1 hx).symm))
  · filter_upwards [solution, wu.inside] with i h hw
    exact ⟨fun _ hx => hw hx, h.2⟩

/-! ## Persistence of regularity

Here the reference state is built from an actual solution. Shrink the
slab slightly for compact range and residual bounds. -/

include R in
lemma smooth [SymAPI] (hm : 10 ≤ m)
    {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    {p : X → P} {u : X → E} {bp bu : ℝ}
    (hp : HFull (m+1) (Ioo a b) p bp)
    (hu : HFull (m+1) (Ioo a b) u bu)
    (hpu : ∀ x ∈ slab (Ioo a b), (p x, u x) ∈ W.dom)
    (hps : ContDiffOn ℝ ∞ p (slab (Ioo a b)))
    (hd : ContDiff ℝ ∞ (slice u τ))
    (he : ContDiff ℝ ∞ (slice (pd 0 u) τ))
    (hr : ContDiffOn ℝ ∞ (W.resid p u) (slab (Ioo a b))) :
    ContDiffOn ℝ ∞ u (slab (Ioo a b)) := by
  have cp (x) (hx : x ∈ slab (Ioo a b)) :=
    hps.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hx)
  have cu (x) (hx : x ∈ slab (Ioo a b)) : ContDiffAt ℝ 2 u x :=
    (hu.cBall (k := 2) isOpen_Ioo (by omega)).contDiffAt x hx
  let s := state R p u
  let r := W.resid p u
  have init : ContDiff ℝ ∞ (slice s τ) := by
    have ps : ContDiff ℝ ∞ (slice p τ) := contDiffOn_univ.mp
      (hps.comp (contDiffOn_const.tx contDiffOn_id) (fun _ _ => hτ))
    have dg : ContDiff ℝ ∞ (slice (grad u) τ) := by
      refine contDiff_pi.mpr (Fin.cases he (fun i => ?_))
      have eq : (fun x => slice (grad u) τ x i.succ) = pd i (slice u τ) :=
        funext fun x =>
          (pd_tx_right ((cu (tx τ x) hτ).differentiableAt (by norm_num)) i).symm
      rw [eq]
      exact hd.pd i le_rfl
    exact hd.prodMk (contDiffOn_univ.mp (R.enc_smooth.comp
      (((ps.prodMk hd).prodMk dg).contDiffOn) (fun x _ => ⟨hpu (tx τ x) hτ, trivial⟩)))
  intro x hx
  obtain ⟨a', ha, ha'⟩ := exists_between (lt_min hτ.1 hx.1)
  obtain ⟨b', hb', hb⟩ := exists_between (max_lt hτ.2 hx.2)
  have ht : τ ∈ Ioo a' b' := ⟨(lt_min_iff.mp ha').1, (max_lt_iff.mp hb').1⟩
  have hx' : x ∈ slab (Ioo a' b') := ⟨(lt_min_iff.mp ha').2, (max_lt_iff.mp hb').2⟩
  suffices cs : ContDiffOn ℝ ∞ s (slab (Ioo a' b')) from
    (cs.fst.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hx')).contDiffWithinAt
  have hK : Icc a' b' ⊆ Ioo a b := fun _ hz => ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩
  have sub := Ioo_subset_Icc_self.trans hK
  let l₀ : Filter Unit := pure ()
  have warm : Warm W.dom (Ioo a' b') l₀ (fun _ x => (p x, u x)) := by
    refine ⟨W.open_dom, _,
      ((hp.perOn.prodMk hu.perOn).mono hK).isCompact_image isCompact_Icc
        ((hp.continuousOn.prodMk hu.continuousOn).mono (slab_mono hK)),
      ?_, Eventually.of_forall fun _ z hz => ⟨z, Ioo_subset_Icc_self hz, rfl⟩⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hpu z (hK hz)
  obtain ⟨_, br⟩ : ∃ C, HFull m (Ioo a' b') r C :=
    ((W.perOn_resid isOpen_Ioo hp.perOn hu.perOn).mono sub).exists_hFull
      isOpen_Ioo isCompact_Icc Ioo_subset_Icc_self fun z hz =>
        (hr.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds (slab_mono hK hz))).of_le
          (WithTop.coe_le_coe.mpr le_top)
  have gp : Good (HFull (m+1) (Ioo a' b')) l₀ (fun _ => p) :=
    .of_bound (Eventually.of_forall fun _ => hp.restrict sub)
  obtain ⟨_, _, pk⟩ := good_pack hm isOpen_Ioo gp
    (.of_bound (Eventually.of_forall fun _ => br))
  obtain ⟨_, _, gs⟩ := good_state R hm isOpen_Ioo warm (gp.f_lower m.le_succ)
    (.of_bound (Eventually.of_forall fun _ => hu.restrict sub))
  refine SymAPI.smooth R.S hm ht (p := pack p r) (eventually_pure.mp pk) (eventually_pure.mp gs)
    (fun z hz => (R.dom ..).mpr (hpu z (sub hz))) ?_ init ?_
  · refine ((hps.prodMk ?_).prodMk hr).mono (slab_mono sub)
    exact fun z hz => (contDiffAt_pi.mpr (fun i => (cp z hz).pd i le_rfl)).contDiffWithinAt
  · refine (contDiffOn_const (c := 0)).congr fun z hz => ?_
    have hz := slab_mono sub hz
    exact (R.resid r ((cp z hz).of_le (WithTop.coe_le_coe.mpr le_top))
      (cu z hz) (hpu z hz)).trans (by simp only [r, sub_self, map_zero])

end Transfer

public theorem perturbation [SymAPI] [ReductionAPI] : WaveAPI where
  solve := fun W => fun hm => fun ht => fun hK hs hp hv hpv hδ hd he hr =>
    let ⟨R⟩ := ReductionAPI.exists_reduction W
    Transfer.solve R hm ht ⟨W.open_dom, _, hK, hs,
      hpv.mono fun _ hi _ hx => hi _ hx⟩ hp hv hδ hd he hr
  smooth := fun W => fun hm => fun ht => fun hp hu hpu hps hd he hr =>
    let ⟨R⟩ := ReductionAPI.exists_reduction W
    Transfer.smooth R hm ht hp hu hpu hps hd he hr

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.Wave.perturbation

/-! ## Scaled smooth convergence

Solve at each sufficiently high finite order. For infinite order,
the solutions at each finite order agree eventually by uniqueness.
-/

namespace Transfer

local notation "X" => V 4
local notation "Y" => V 3

variable {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} {l : Filter ι} {n m : ℕ∞ω} {a b τ : ℝ}

lemma warm_tends {U : Set P} (hU : IsOpen U) (hn : 10 ≤ n) {I : Set ℝ} (hs : Icc a b ⊆ I)
    {p : ι → X → P} {p₀ : X → P}
    (hp : TendsCOn n l p p₀ (slab I))
    (per : ∀ᶠ i in l, PerOn I (p i)) (inU : MapsTo p₀ (slab I) U) :
    Warm U (Ioo a b) l p := by
  rcases l.eq_or_neBot with rfl | h
  · exact ⟨hU, _, isCompact_empty, empty_subset _, eventually_bot⟩
  have w0 : Warm U (Ioo a b) l (fun _ => p₀) :=
    ⟨hU, _, ((hp.perOn per).mono hs).isCompact_image isCompact_Icc (fun x hx =>
        (hp x (hs hx)).contDiffAt.continuousAt.continuousWithinAt),
      image_subset_iff.mpr (fun _ hx => inU (hs hx)),
      Eventually.of_forall fun _ z hz => ⟨z, Ioo_subset_Icc_self hz, rfl⟩⟩
  obtain ⟨_, hδ, err⟩ := (hp.shrinks_hFull_sub (m := 10) hn
    (per.mono fun _ hi => hi.mono (Ioo_subset_Icc_self.trans hs))
    isOpen_Ioo isCompact_Icc Ioo_subset_Icc_self hs).exists_tendsto_ok
  exact w0.move le_rfl hδ err

def Correct (W : Wave P E) (I : Set ℝ) (τ : ℝ) (m : ℕ∞ω)
    (p : X → P) (r : X → E) (d e : Y → E) (u : X → E) :=
  PerOn I u ∧ ContDiffOn ℝ m u (slab I) ∧
    (∀ x ∈ slab I, (p x, u x) ∈ W.dom) ∧
    slice u τ = d ∧ slice (pd 0 u) τ = e ∧ EqOn (W.resid p u) r (slab I)

lemma eq_solution [FinitePropagation] (hτ : τ ∈ Ioo a b)
    {W : Wave P E} {p : X → P} {r u w : X → E} {d e : Y → E}
    (hp : PerOn (Ioo a b) p) (cp : ContDiffOn ℝ ∞ p (slab (Ioo a b)))
    (hu : Correct W (Ioo a b) τ ∞ p r d e u)
    (hw : Correct W (Ioo a b) τ ∞ p r d e w) :
    EqOn u w (slab (Ioo a b)) := by
  obtain ⟨pu, cu, du, ud, ue, ur⟩ := hu
  obtain ⟨-, cw, dw, wd, we, wr⟩ := hw
  have hI := isOpen_slab (isOpen_Ioo (a := a) (b := b))
  exact fun x hx => (W.slab_unique ordConnected_Ioo hτ
    (fun _ hy => (cp.contDiffAt (hI.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun _ hy => (cu.contDiffAt (hI.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun _ hy => (cw.contDiffAt (hI.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top))
    du dw hp pu (ur.trans wr.symm) (ud.trans wd.symm) (ue.trans we.symm) x hx).1

lemma all_orders [FinitePropagation] (hτ : τ ∈ Ioo a b) {W : Wave P E}
    {p : ι → X → P} {r v : ι → X → E} {d e : ι → Y → E} {t : ι → ℝ}
    (hn : 10 ≤ n) (hn' : n ≤ ∞) (hm : m = ∞ ∨ m = n)
    (hp : ∀ᶠ i in l, PerOn (Ioo a b) (p i) ∧ ContDiffOn ℝ m (p i) (slab (Ioo a b)))
    (h : ∀ k : ℕ, 10 ≤ k → ↑k ≤ n → (m = ∞ ∨ m = k) →
      ∃ u : ι → X → E, TendsCOn k l (fun i => (t i)⁻¹ • (u i - v i)) 0 (slab (Ioo a b)) ∧
        ∀ᶠ i in l, Correct W (Ioo a b) τ m (p i) (r i) (d i) (e i) (u i)) :
    ∃ u : ι → X → E, TendsCOn n l (fun i => (t i)⁻¹ • (u i - v i)) 0 (slab (Ioo a b)) ∧
      ∀ᶠ i in l, Correct W (Ioo a b) τ m (p i) (r i) (d i) (e i) (u i) := by
  cases n with
  | top => exact False.elim ((WithTop.coe_lt_top _).not_ge hn')
  | coe m' =>
    cases m' with
    | coe k =>
      change 10 ≤ (k : ℕ∞ω) at hn
      exact h k (by exact_mod_cast hn) le_rfl hm
    | top =>
      have he := or_self_iff.mp hm
      subst m
      obtain ⟨u, -, hu⟩ := h 10 le_rfl hn (.inl rfl)
      refine ⟨u, fun x hx => TendsCAt.of_forall_nat le_rfl (fun k _ => ?_), hu⟩
      obtain ⟨w, ht, hw⟩ := h (max 10 k) (le_max_left ..) (WithTop.coe_le_coe.mpr le_top) (.inl rfl)
      refine ((ht x hx).of_le (Nat.cast_le.mpr (le_max_right ..))).congr ?_ (EventuallyEq.refl ..)
      filter_upwards [tendsto_fst.eventually hp, tendsto_fst.eventually hw,
        tendsto_fst.eventually hu, tendsto_snd.eventually ((isOpen_slab isOpen_Ioo).mem_nhds hx)]
        with z p' w' u' hz
      simp only [Pi.smul_apply, Pi.sub_apply, eq_solution hτ p'.1 p'.2 w' u' hz]

end Transfer

open Transfer

public theorem smooth_perturbation [WaveAPI] [FinitePropagation] : WaveSmoothAPI where
  solve W n m hn hn' hm I hI a b τ hs hτ ι l p p₀ v r v₀ d e t hp hv hpv C ht hd he hr reg := by
    have hJ : IsOpen (Ioo a b) := isOpen_Ioo
    have s := Ioo_subset_Icc_self.trans hs
    have tI := s hτ
    have pp := reg.mono fun _ h => h.1
    have pv := reg.mono fun _ h => h.2.1
    refine all_orders hτ hn hn' hm (reg.mono fun _ h =>
      ⟨h.1.mono s, h.2.2.2.2.2.1.mono (slab_mono s)⟩) ?_
    intro k hk kn km
    -- Solve at order k+6 to recover classical convergence at k.
    have hk' : 10 ≤ k+6 := by omega
    have enough (j : ℕ) (hj : j ≤ k+10) : (j : ℕ∞ω) ≤ n+10 :=
      (Nat.cast_le.mpr hj).trans (by push_cast; gcongr)
    have gp := hp.good_hFull (enough (k+7) (by omega))
      (pp.mono fun _ h => h.mono s) hJ isCompact_Icc Ioo_subset_Icc_self hs
    have gv := hv.good_hFull (enough (k+8) (by omega))
      (pv.mono fun _ h => h.mono s) hJ isCompact_Icc Ioo_subset_Icc_self hs
    have w := warm_tends W.open_dom (hn.trans le_self_add) hs
      (p := fun i x => (p i x, v i x))
      (fun x hx => (hp x hx).prodMk (hv x hx))
      ((pp.and pv).mono fun _ h => h.1.prodMk h.2) (fun _ hx => hpv _ hx)

    -- Capture the three errors (both data, forcing) with one vanishing radius.
    have d0 := hd.shrinks_hBall (enough (k+7) (by omega)) (reg.mono fun i h =>
      (h.2.2.2.1.sub (h.2.1 _ tI)).comp ((t i)⁻¹ • ·))
    have e0 := he.shrinks_hBall (enough (k+6) (by omega)) (reg.mono fun i h =>
      (h.2.2.2.2.1.sub (h.2.1.pd hI 0 _ tI)).comp ((t i)⁻¹ • ·))
    have r0 := hr.shrinks_hFull (enough (k+6) (by omega))
      (reg.mono fun i h => ((PerOn.const (t i)⁻¹).smul
        (h.2.2.1.sub (W.perOn_resid hI h.1 h.2.1))).mono s)
      hJ isCompact_Icc Ioo_subset_Icc_self hs
    obtain ⟨ε, hε, dε, eε, rε⟩ := d0.exists_tendsto_ok₃ e0 r0
    have hδ : Tendsto (fun i => |t i| * ε i) l (𝓝 0) := by
      have bnd : Good NormBall l (fun i => |t i|) :=
        OK.of_bound (ht.mono fun i h => show ‖|t i|‖ ≤ C by
          rw [Real.norm_eq_abs, abs_abs]
          exact h.2)
      exact shrinks_normBall_iff.mp (bnd.smul_shrinks (shrinks_normBall_iff.mpr hε))
    have nz := ht.mono fun _ h => h.1
    obtain ⟨_, hK, hKs, hKp⟩ := w.range
    obtain ⟨u, err, eq⟩ := WaveAPI.solve W hk' hτ hK hKs gp gv
      (hKp.mono fun _ h _ hx => h hx) hδ (dε.of_rescale nz) (eε.of_rescale nz) (rε.of_rescale nz)

    -- Convergence after rescaling; regularity of the actual solutions
    refine ⟨u, ((err.rescale nz).shrinks hε).hFull_tendsCOn hJ (by omega), ?_⟩
    have gu := plus_error hδ (gv.f_lower (k+7).le_succ) err
    obtain ⟨_, _, bp⟩ := gp.bound
    obtain ⟨_, _, bu⟩ := gu.bound
    filter_upwards [reg, bp, bu, eq] with i h bpi bui eqi
    refine ⟨bui.perOn, ?_, eqi⟩
    rcases km with rfl | rfl
    · obtain ⟨-, -, -, -, -, cp, cr, cd, ce⟩ := h
      obtain ⟨hpu, ud, ue, ur⟩ := eqi
      exact WaveAPI.smooth W hk' hτ bpi bui hpu (cp.mono (slab_mono s))
        (ud.symm ▸ cd) (ue.symm ▸ ce) ((cr.mono (slab_mono s)).congr ur)
    · exact bui.contDiffOn hJ (by omega)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.Wave.smooth_perturbation

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave
