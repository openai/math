module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fld.SobPeriodicFld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKEval

-- internal

/-!
# Parameterized Sobolev fields from classical regularity

Currying a family `f (p, x)`, periodic in `x`, as a function of the parameter
into `Fld`. For integer `l`, joint C^l gives continuity into order-`l`
Sobolev: bound that norm by probing spatial partials on a compact cube.
When `l > d/2`, this target is Banach and we also prove a C^k statement,
given joint C^(k+l). Derivatives are computed pointwise; evaluations are
continuous and separating, so one verifies differentiability by testing
pointwise and checking continuity of the proposed derivative.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fld

set_option autoImplicit false

open scoped Accelerate FastAdditive
open Filter Topology

variable {d l : ℕ} {s : ℝ}
  {E P ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {f : P × X d → E} {p : P}

-- begin internal

variable (d E) in
private theorem norm_probe (hs : s ≤ l) :
    ∃ C : ℝ, ∀ g : X d → E, Per g → ContDiff ℝ l g →
      ∃ w : List (Fin d), w.length ≤ l ∧ ∃ x ∈ closure (cube d), Bd s g (C*‖pds w g x‖) := by
  obtain ⟨C, -, h⟩ := torus_bd_contDiff E d l
  refine ⟨C, fun g hp hg => ?_⟩
  have hc (w : List (Fin d)) (hw : w.length ≤ l) : Continuous (pds w g) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hx : CAt l g x := hg.contDiffAt
    exact (hx.pds w (l := 0) (by rw [zero_add]; exact_mod_cast hw)).continuousAt
  have hne : (closure (cube d)).Nonempty := by
    obtain ⟨_, ha⟩ := (existsUnique_cube (0 : X d)).exists
    exact ⟨_, subset_closure ha⟩
  have hw := List.finite_length_le (Fin d) l
  choose! x hx hj using fun w hw =>
    (isBounded_cube d).isCompact_closure.exists_isMaxOn hne (hc w hw).norm.continuousOn
  obtain ⟨w, hwl, hwm⟩ := Set.exists_max_image _ (fun w => ‖pds w g (x w)‖)
    hw ⟨[], Nat.zero_le _⟩
  exact ⟨w, hwl, x w, hx w hwl, (h hp hg fun v hv y hy =>
    (hj v hv (subset_closure hy)).trans (hwm v hv)).lower hs⟩

omit [FiniteDimensional ℝ E] in
private theorem slice (h : ∀ x, CAt l f (p, x)) :
    ContDiff ℝ l (fun x => f (p, x)) :=
  contDiff_iff_contDiffAt.mpr fun x => (h x).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

-- end internal

theorem has_slice {f : P × X d → E} {p : P} (hs : s ≤ l)
    (h : ∀ x, CAt l f (p, x)) (hp : Per (fun x => f (p, x))) :
    Has s (fun x => f (p, x)) := /-impl-/ by
  obtain ⟨_, H⟩ := norm_probe d E hs
  obtain ⟨_, _, _, _, b⟩ := H _ hp (slice h)
  exact b.has

-- begin internal

omit [FiniteDimensional ℝ E] in
private theorem tube (h : ∀ x, CAt l f (p, x))
    (hp : ∀ᶠ q in 𝓝 p, Per (fun x => f (q, x))) :
    ∀ᶠ q in 𝓝 p, ∀ x, CAt l f (q, x) := by
  have hc : ∀ᶠ q in 𝓝 p, ∀ x ∈ closure (cube d), CAt l f (q, x) :=
    (isBounded_cube d).isCompact_closure.eventually_forall_of_forall_eventually fun x _ =>
      (h x).ev_nat
  filter_upwards [hc, hp.eventually_nhds] with q hc hp x
  obtain ⟨k, hk⟩ := (existsUnique_cube x).exists
  let g (z : P × X d) := (z.1, z.2 + step k)
  have hg : CAt l g (q, x) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const)
  refine CAt.congr ((hc _ (subset_closure hk)).comp (q, x) hg) ?_
  filter_upwards [continuousAt_fst hp] with z hz
  exact (hz _ k).symm

-- end internal

variable [Axes P ι]

include ι in
/-- Continuity also for restricted parameters (still assuming joint ambient regularity). -/
theorem continuousOn_slice {S : Set P} (hs : s ≤ l)
    (h : ∀ q ∈ S, ∀ x, CAt l f (q, x)) (hp : ∀ q ∈ S, Per (fun x => f (q, x))) :
    ContinuousOn (fun q => bundle s (fun x => f (q, x))) S := /-impl-/ by
  obtain ⟨C, hprobe⟩ := norm_probe d E hs
  intro p hmem
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₀ := h p hmem
  have he : ∀ᶠ q in 𝓝 p, ∀ w ∈ {w : List (Fin d) | w.length ≤ l},
      ∀ x ∈ closure (cube d),
        C * ‖pds (w.map Sum.inr) f (q, x) - pds (w.map Sum.inr) f (p, x)‖ < ε := by
    rw [Filter.eventually_all_finite (List.finite_length_le (Fin d) l)]
    intro w hw
    change w.length ≤ l at hw
    apply (isBounded_cube d).isCompact_closure.eventually_forall_of_forall_eventually
    intro x _
    have hc := ((h₀ x).pds (w.map Sum.inr) (l := 0) (by simpa using hw)).continuousAt
    have hc' : ContinuousAt (fun z : P × X d => pds (w.map Sum.inr) f (p, z.2)) (p, x) :=
      hc.comp_of_eq (continuousAt_const.prodMk_nhds continuousAt_snd) rfl
    exact ((hc.sub hc').norm.const_mul C).eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with q hq he
  have dp := has_slice hs h₀ (hp p hmem)
  have dq := has_slice hs (h q hq) (hp q hq)
  rw [dist_eq_norm, norm_def, val_sub, val_bundle dq, val_bundle dp]
  obtain ⟨w, hw, x, hx, bd⟩ := hprobe _ (dq.sub dp).per ((slice (h q hq)).sub (slice h₀))
  apply lt_of_le_of_lt bd.le
  have hw' : (w.length : ℕ∞) ≤ l := by exact_mod_cast hw
  change C * ‖pds w (fun x => f (q, x) - f (p, x)) x‖ < ε
  rw [pds_sub w (CAt.lower (slice (h q hq)).contDiffAt hw')
      (CAt.lower (slice h₀).contDiffAt hw'),
    pds_right w ((h q hq x).lower hw'), pds_right w ((h₀ x).lower hw')]
  exact he _ hw _ hx

-- begin internal

omit [FiniteDimensional ℝ E] in
private theorem pd_per (hp : ∀ᶠ q in 𝓝 p, Per (fun x => f (q, x)))
    (h : ∀ x, CAt 1 f (p, x)) (i : ι) :
    Per (fun x => pd (.inl i) f (p, x)) := by
  intro x k
  dsimp only
  rw [pd_inl i (h _).diff1, pd_inl i (h _).diff1]
  exact pd_congr i (hp.mono fun _ hq => hq x k)

-- end internal

variable [Finite ι]
include ι

-- begin internal
-- Differentiating into Fld by probing with all point evaluations.

private theorem cAt_high (hd : (d : ℝ) / 2 < l) (n : ℕ)
    (h : ∀ x, CAt ((l+n : ℕ) : ℕ∞) f (p, x))
    (hp : ∀ᶠ q in 𝓝 p, Per (fun x => f (q, x))) :
    CAt n (fun q => bundle l (fun x => f (q, x))) p := by
  induction n generalizing f with
  | zero =>
    have h' : ∀ x, CAt l f (p, x) := h
    rw [CAt]
    push_cast
    exact contDiffAt_zero.mpr ⟨_, (tube h' hp).and hp,
      continuousOn_slice le_rfl (fun _ h => h.1) (fun _ h => h.2)⟩
  | succ n ih =>
    have he := tube h hp
    rw [← add_assoc, Nat.cast_add_one] at h he
    have hl : (l : ℕ∞) ≤ ((l+n : ℕ) : ℕ∞) := by rw [Nat.cast_add]; exact le_self_add
    have hp' (i : ι) : ∀ᶠ q in 𝓝 p, Per (fun x => pd (.inl i) f (q, x)) := by
      filter_upwards [he, hp.eventually_nhds] with _ he hp
      exact pd_per hp (fun x => (he x).lower le_add_self) i
    rw [Nat.cast_add_one]
    have : Fact ((d : ℝ) / 2 < l) := ⟨hd⟩
    refine CAt.of_probes (eval hd) (fun _ _ => ext)
      (fun i => ih (fun x => (h x).pd _ le_rfl) (hp' i)) ?_
    simp only [eval_apply]
    have hval : ∀ᶠ q in 𝓝 p, (bundle l (fun x => f (q, x))).val = fun x => f (q, x) := by
      filter_upwards [he, hp] with _ he hp
      exact val_bundle (has_slice le_rfl (fun x => (he x).lower (hl.trans le_self_add)) hp)
    filter_upwards [he, hval.eventually_nhds, eventually_all.mpr hp'] with q he hval hp' x
    have e := hval.mono fun _ h => congrFun h x
    constructor
    · exact (((he x).diff le_add_self).comp q
        (differentiableAt_id.prodMk (differentiableAt_const x))).congr_of_eventuallyEq e
    · intro i
      rw [pd_congr i e, ← pd_inl i ((he x).diff le_add_self)]
      exact (congrFun (val_bundle (has_slice le_rfl
        (fun y => (he y).pd _ (add_le_add_left hl 1)) (hp' i))) x).symm

omit ι [Axes P ι] [Finite ι] in
private theorem ev_lower (hs : s ≤ l) (h : ∀ x, CAt l f (p, x))
    (hp : ∀ᶠ q in 𝓝 p, Per (fun x => f (q, x))) :
    ∀ᶠ q in 𝓝 p, bundle s (fun x => f (q, x)) = lower hs (bundle l (fun x => f (q, x))) := by
  filter_upwards [tube h hp, hp] with q hc hp
  apply val_injective
  rw [val_lower, val_bundle (has_slice hs hc hp), val_bundle (has_slice le_rfl hc hp)]

-- end internal

variable {k : ℕ∞}

/-- Regularity into order `s` via the high integer order `l`. -/
theorem cAt_bundle {f : P × X d → E} {p : P} (hd : (d : ℝ) / 2 < l) (hs : s ≤ l)
    (h : ∀ x, CAt (k + l) f (p, x)) (hp : ∀ᶠ q in 𝓝 p, Per (fun x => f (q, x))) :
    CAt k (fun q => bundle s (fun x => f (q, x))) p := /-impl-/ by
  have hc : CAt k (fun q => bundle l (fun x => f (q, x))) p := CAt.of_nat fun n hn =>
    cAt_high hd n (fun x => (h x).lower (by rw [Nat.cast_add, add_comm]; gcongr)) hp
  exact (hc.clm (lower hs)).congr (ev_lower hs (fun x => (h x).lower le_add_self) hp)

theorem pds_bundle (w : List ι) (hd : (d : ℝ) / 2 < l) (hs : s ≤ l)
    (h : ∀ x, CAt (w.length + l) f (p, x)) (hp : ∀ᶠ q in 𝓝 p, Per (fun x => f (q, x))) :
    (pds w (fun q => bundle s (fun x => f (q, x))) p).val =
      fun x => pds (w.map Sum.inl) f (p, x) := /-impl-/ by
  have hc := cAt_bundle hd le_rfl h hp
  have hl (x) : CAt l f (p, x) := (h x).lower le_add_self
  rw [pds_congr w (ev_lower hs hl hp), pds_clm (lower hs) w hc, val_lower]
  funext x
  change eval hd x _ = _
  rw [← pds_clm _ w hc, ← pds_left w ((h x).lower le_self_add)]
  refine pds_congr w ?_
  filter_upwards [tube hl hp, hp] with q hq hp
  exact congrFun (val_bundle (has_slice le_rfl hq hp)) x

/-- With estimates: symbol bounds on the family (uniform in the spatial argument)
give symbol bounds for the curried function of the parameter. -/
theorem sym_bundle {G : Gauge} {f : ℋ (P × X d → E)} {p : ℋ P}
    {c : ℋ (ι → ℝ)} {b : ℋ ℝ} {m : Mask ι} (hd : (d : ℝ) / 2 < l) (hs : s ≤ l)
    (h : ∀ x : ℋ (X d), G.Sym (k + l) f (p, x) (Sum.elim c 1) b m.left)
    (hp : Ev (∀ᶠ q in 𝓝 p, Per (fun x => f (q, x)))) :
    G.Sym k (fun q => bundle s (fun x => f (q, x))) p c b m := /-impl-/ by
  have hc (n : ℕ) (hn : n ≤ k) : Ev (∀ x, CAt (n + l) f (p, x)) := by
    rw [Ev.forall_iff]
    intro x
    simpa only [Nat.cast_add] using (h x).uc (n + l) (by rw [Nat.cast_add]; gcongr)
  constructor
  · intro n hn
    evt [hc n hn, hp] with hc hp
    exact cAt_bundle hd hs hc hp
  intro w hw hwm
  obtain ⟨C, probe⟩ := norm_probe d E hs
  let U : ℋ (Fld d s E) := pds w (fun q => bundle s (fun x => f (q, x))) p
  change G.Dom U _
  let word (v : List (Fin d)) := v.map Sum.inr ++ w.map Sum.inl
  have test : Ev (∃ v ∈ {v | v.length ≤ l}, ∃ x : X d,
      ‖U‖ ≤ C * ‖pds (word v) f (p, x)‖) := by
    evt [hc w.length hw, hp] with hc hp
    have eq : U.val = _ := pds_bundle w hd hs hc hp
    have hwc (x) : CAt l (pds (w.map Sum.inl) f) (p, x) :=
      (hc x).pds _ (by rw [List.length_map, add_comm])
    obtain ⟨v, hv, x, _, b⟩ := probe U U.has.per (by rw [eq]; exact slice hwc)
    refine ⟨v, hv, x, b.le.trans ?_⟩
    unfold word
    rw [eq, pds_right v ((hwc x).lower (by exact_mod_cast hv)), pds_append]
  obtain ⟨v, hv, test'⟩ := (Ev.exists_mem_finite (List.finite_length_le (Fin d) l)).mp test
  change v.length ≤ l at hv
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp test'
  have hw' : (word v).length ≤ k + l := by
    simp only [word, List.length_append, List.length_map, Nat.cast_add]
    rw [add_comm]
    exact add_le_add hw (by exact_mod_cast hv)
  have hm : word v ∈ m.left := by
    rw [Mask.left, Mask.mem_via]
    simpa [word, List.filterMap_map, Function.comp_def] using hwm
  have hd : G.Dom (pds (word v) f (p, x)) (b * (w.map c).prod) :=
    ((h x).bound (word v) hw' hm).congr_right (by
      evt []
      simp [word, Function.comp_def])
  exact (hd.norm.const_mul C).mono_left (by evt [hx]; exact hx.trans (le_abs_self _))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fld
