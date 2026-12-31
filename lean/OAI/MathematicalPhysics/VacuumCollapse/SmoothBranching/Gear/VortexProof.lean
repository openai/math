module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Vortex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.WingPorts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.RackProof
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Aligning bridge observables for renewal

Proof of the `Vortex` contract. Manuscript: Hb5 wall; He6 (renewal
observables). We use the slot coordinates `(a, p, q)` to define
the symbols:

* `p, q` (with the two components of `q` possibly permuted),
  smooth contracting matrices in each direction,
  and the corrected wall coordinate;
* viewed as local degree-zero symbols, patched on the torus.

We obtain both convergence of symbols and exact step laws,
including in the detuned case. Then use reference DAG geometry to
check the channel hypotheses. All lift and rate inputs remain
abstract; see `Vortex`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.VortexProof

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Bichar
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.Extensions

open He Ultra
open Hb hiding Phase hop
open Hb.End
open Code (Node)

variable {θ : Turf} {P κ : ℝ} {src : Phase} {g : Met} {r : Rack} {e : Enclosure}
  {g' : Hy Met} {n : Node}

local notation "Ham" => ℝ → Phase → ℝ

/-! ## Local factorization

Along the transverse slot coordinate on either side,
factor the new value on each step smoothly by the old value.
-/

section
variable (s : End)

def pr : BP →L[ℝ] Side := (ContinuousLinearMap.snd ..).comp s.project

def inj : Side →L[ℝ] BP := s.embed.comp (ContinuousLinearMap.inr ..)

def base : BP →L[ℝ] BP := s.other.embed.comp s.other.project

lemma sub_base (u : BP) : inj s (pr s u) = u - base s u := by
  apply eq_sub_iff_add_eq.mpr
  cases s
  · exact Prod.ext (Prod.ext (zero_add _) (add_zero _)) (zero_add _)
  · exact Prod.ext (Prod.ext (zero_add _) (zero_add _)) (add_zero _)

/-- Chord across the transverse coordinate, in that component. -/
def matrix (c : Cell) (u : BP) : Block :=
  (pr s).comp ((segDeriv c.chart.step (base s u) u).comp (inj s))

lemma seg_le {u v : BP} (h : v ∈ segment ℝ (base s u) u) : ‖v‖ ≤ ‖u‖ := by
  rw [← mem_closedBall_zero_iff]
  exact (convex_closedBall ..).segment_subset (mem_closedBall_zero_iff.mpr
    ((s.other.norm_embed _).le.trans (s.other.norm_project_le u)))
    (mem_closedBall_zero_iff.mpr le_rfl) h

variable {c : Cell}

lemma factor (hc : c.Valid P g) {u : BP} (hu : ‖u‖ ≤ c.win.r) :
    matrix s c u (pr s u) = pr s (c.chart.step u) := by
  unfold matrix
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sub_base,
    segDeriv_apply_sub (fun v hv =>
      (hc.chart.reg.cd_step v ((seg_le s hv).trans hu)).of_le (by decide)),
    map_sub, sub_eq_self]
  change pr s (c.chart.step (s.other.embed (s.other.project u))) = _
  rw [hc.chart.step_wing ((s.other.norm_project_le u).trans hu)]
  cases s <;> rfl

lemma matrix_zero (hc : c.Valid P g) :
    (matrix stable c 0, matrix unstable c 0) = c.chart.blocks := by
  have h (s : End) : matrix s c 0 =
      fderiv ℝ (fun v => pr s (c.chart.step (inj s v))) 0 := by
    have hd := hc.chart.reg.cd_step _ (show ‖inj s 0‖ ≤ c.win.r by
      rw [map_zero, norm_zero]; exact hc.chart.pos.le)
    have he := ((pr s).hasFDerivAt.comp 0
      ((hd.differentiableAt (by decide)).hasFDerivAt.comp 0 (inj s).hasFDerivAt)).fderiv
    rw [map_zero] at he
    unfold matrix
    rw [map_zero, segDeriv_self]
    exact he.symm
  exact Prod.ext (h stable) (h unstable)

variable {C : Hy Cell}

lemma tends_matrix (ht : TendsBox 100000 uf @C c) {u : BP} (hu : ‖u‖ ≤ c.win.r) :
    TendsCAt 50000 uf (fun i => matrix s (@C i)) (matrix s c) u :=
  .clm_comp contDiffAt_const.tendsCAt (.clm_comp
    ((tendsCAt_id.clm (base s)).segDeriv tendsCAt_id
      (fun _ hv => ht.step _ ((seg_le s hv).trans hu)) (by decide) (by decide))
    contDiffAt_const.tendsCAt)

end

structure Fast (P L : ℝ) (c : Cell) (u : BP) : Prop where
  left : ‖matrix stable c u‖ < Real.exp (-0.8 * L * P)
  right : ‖(matrix unstable c u).inverse‖ < Real.exp (-0.8 * L * P)
  inv : (matrix unstable c u).IsInvertible

lemma fast_zero (h : WarmLaws θ P κ src g r) (hn : n ∈ r.nodes) :
    Fast P θ.Λ (r.cell g n) 0 := by
  have hv := (h.pinned _ hn).valid
  have hq := h.quick _ hn _ (interior_subset hv.chart.dynamics.tests)
  rw [← matrix_zero hv] at hq
  let M := matrix unstable (r.cell g n) 0
  have hi : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro v hv
    have h : _ ≤ ‖M v‖ := (hq v).2
    rw [hv, norm_zero] at h
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h (Real.exp_pos _))
  have hm : M.IsInvertible :=
    ⟨M.toLinearMap.linearEquivOfInjective hi rfl |>.toContinuousLinearEquiv, rfl⟩
  have ht : Real.exp (-0.9 * θ.Λ * P) < Real.exp (-0.8 * θ.Λ * P) := by
    apply Real.exp_lt_exp.mpr
    gcongr
    · exact h.pos
    · linarith only [h.large]
    · norm_num
  refine ⟨lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
    (Real.exp_pos _).le (fun v => (hq v).1)) ht,
    lt_of_le_of_lt (M.inverse.opNorm_le_bound (Real.exp_pos _).le ?_) ht, hm⟩
  intro v
  rw [neg_mul, neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
  exact (hq (M.inverse v)).2.trans_eq (congrArg norm (hm.self_apply_inverse v))

variable {L : ℝ} {c : Cell} {C : Hy Cell}

lemma fast_near (h : Fast P L c 0) (ht : TendsBox 100000 uf @C c)
    (hr : ‖(0 : BP)‖ ≤ c.win.r) {u : Hy BP} (hu : Near (𝓝 0) u) : Ev (Fast P L C u) := by
  have hq := tends_matrix unstable ht hr
  have hl := ((tends_matrix stable ht hr).tendsto_apply hu).norm.eventually
    (gt_mem_nhds h.left)
  have hr := ((hq.post h.inv.contDiffAt_map_inverse).tendsto_apply hu).norm.eventually
    (gt_mem_nhds h.right)
  have hi := (hq.tendsto_apply hu).eventually (ContinuousLinearEquiv.isOpen.mem_nhds h.inv)
  filter_upwards [hl, hr, hi] with _ hl hr hi
  exact ⟨hl, hr, hi⟩

/-! ## The local symbols and contraction laws -/

/-- Index the vanes. -/
inductive Label
  | f (i : Fin 2)
  | g (i : Fin 2)
  | l (i j : Fin 2)
  | r (i j : Fin 2)
  | w

abbrev Ink := Label → ℝ

abbrev Flip := Equiv.Perm (Fin 2)

/-- The optional wall. Omitted for renewal at just one bridge. -/
def wall : Option ℝ → BP → ℝ
  | none => 0
  | some A => wallCoord A

def entry (M : Block) (i j : Fin 2) : ℝ :=
  M (PiLp.single 2 j 1) i

/-- At a slot coordinate, the observables forming the local vanes. -/
def mark (A : Option ℝ) (σ : Flip) (c : Cell) (u : BP) : Ink
  | .f i => u.1.2 i
  | .g i => u.2 (σ i)
  | .l i j => entry (matrix stable c u) i j
  | .r i j => entry (matrix unstable c u).inverse (σ i) (σ j)
  | .w => wall A u

structure Shift (P L D : ℝ) (x y : Ink) : Prop where
  f (i) : y (.f i) = ∑ j, x (.l i j) * x (.f j)
  g (i) : x (.g i) = ∑ j, x (.r i j) * y (.g j)
  left (i j) : |x (.l i j)| ≤ Real.exp (-0.8 * L * P)
  right (i j) : |x (.r i j)| ≤ Real.exp (-0.8 * L * P)
  wall : x .w - 2 * x .w ^ 2 - D ^ 2 ≤ y .w

lemma entry_le (M : Block) (i j) : |entry M i j| ≤ ‖M‖ := by
  refine (PiLp.norm_apply_le _ i).trans ((M.le_opNorm _).trans ?_)
  rw [PiLp.norm_single, norm_one, mul_one]

lemma expansion (M : Block) (i : Fin 2) (v : Side) :
    M v i = ∑ j, entry M i j * v j := by
  have h : ∑ j : Fin 2, v j • PiLp.single 2 j (1 : ℝ) = v := by
    ext k
    fin_cases k <;> simp
  change EuclideanSpace.proj i (M v) = _
  conv => lhs; rw [← h, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul, map_smul, mul_comm]
  rfl

variable {A : Option ℝ}

lemma mark_shift (σ : Flip) {D : ℝ} (hc : c.Valid P g) {u : BP} (hu : ‖u‖ ≤ c.win.r)
    (hf : Fast P L c u)
    (hw : wall A u - 2 * wall A u ^ 2 - D ^ 2 ≤ wall A (c.chart.step u)) :
    Shift P L D (mark A σ c u) (mark A σ c (c.chart.step u)) where
  f i := by
    change pr stable (c.chart.step u) i = _
    rw [← factor stable hc hu]
    exact expansion ..
  g i := by
    let v := pr unstable (c.chart.step u)
    have hv : (matrix unstable c u).inverse v = pr unstable u :=
      hf.inv.inverse_apply_eq.mpr (factor unstable hc hu).symm
    change pr unstable u (σ i) = _
    rw [← hv, expansion]
    exact (Equiv.sum_comp σ _).symm
  left i j := (entry_le _ _ _).trans hf.left.le
  right i j := (entry_le _ _ _).trans hf.right.le
  wall := hw

lemma wall_cd (A : Option ℝ) : ContDiff ℝ 50000 (wall A) := by
  cases A
  · exact contDiff_const
  · exact contDiff_fst.fst.add (contDiff_const.mul
      ((contDiff_snd.norm_sq ℝ).sub (contDiff_fst.snd.norm_sq ℝ)))

lemma tends_mark (ht : TendsBox 100000 uf @C c) {u : BP} (hu : ‖u‖ ≤ c.win.r)
    (hi : (matrix unstable c u).IsInvertible) (A : Option ℝ) (σ : Flip) (l : Label) :
    TendsCAt 50000 uf (fun i v => mark A σ (@C i) v l) (fun v => mark A σ c v l) u := by
  cases l with
  | f i => exact tendsCAt_id.fst.snd.clm (EuclideanSpace.proj i)
  | g i => exact tendsCAt_id.snd.clm (EuclideanSpace.proj (σ i))
  | l i j =>
    exact ((tends_matrix stable ht hu).clm_apply contDiffAt_const.tendsCAt).clm
      (EuclideanSpace.proj i)
  | r i j =>
    exact (((tends_matrix unstable ht hu).post hi.contDiffAt_map_inverse).clm_apply
      contDiffAt_const.tendsCAt).clm (EuclideanSpace.proj (σ i))
  | w => exact (wall_cd A).contDiffAt.tendsCAt

/-! ## Bracket -/

open Micro (hamVF hamApply)

lemma apply_dot (f : V 3 →L[ℝ] ℝ) (x : V 3) :
    f x = x ⬝ᵥ (fun i => f (Pi.single i 1)) := by
  have h : ∑ i, x i • Pi.single i (1 : ℝ) = x := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv => lhs; rw [← h]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun _ _ => map_smul f _ _)

lemma dtaut_neg (f : Phase → ℝ) (y v : Phase) :
    dtaut (- hamVF f y) v = fderiv ℝ f y v := by
  let L := fderiv ℝ f y
  have h : L v = (L.comp (.inl ..)) v.1 + (L.comp (.inr ..)) v.2 := by
    change _ = L (v.1, 0) + L (0, v.2)
    rw [← map_add]
    exact congrArg L (Prod.ext (add_zero _).symm (zero_add _).symm)
  change - -(fun i => L (Pi.single i 1, 0)) ⬝ᵥ v.1 - v.2 ⬝ᵥ (-(hamVF f y).1) = L v
  rw [neg_neg, dotProduct_comm _ v.1, dotProduct_neg, sub_neg_eq_add, h,
    apply_dot _ v.1, apply_dot _ v.2]
  rfl

def Crosses (σ : Flip) (c : Cell) : Prop :=
  hamApply (fun y => (c.coords y).1.2 0) (fun y => (c.coords y).2 (σ 0)) (c.dir 0) ≠ 0

lemma exists_crosses [WingAPI] (hc : c.Valid P g) : ∃ σ, Crosses σ c := by
  obtain ⟨j, hj⟩ := hc.bracket 0 _ (dtaut_neg _ _)
  rw [map_neg, neg_ne_zero] at hj
  exact ⟨Equiv.swap 0 j, by unfold Crosses; rw [Equiv.swap_apply_left]; exact hj⟩

lemma hamApply_eq {f₁ f₂ g₁ g₂ : Phase → ℝ} {z}
    (hf : f₁ =ᶠ[𝓝 z] f₂) (hg : g₁ =ᶠ[𝓝 z] g₂) :
    hamApply f₁ g₁ z = hamApply f₂ g₂ z := by
  unfold Micro.hamApply Micro.hamVF
  rw [hf.fderiv_eq, hg.fderiv_eq]

/-! ## Patching symbols

The symbols on `Sky` need only be defined near the distinguished
directions. Their extensions are arbitrary away from these finitely
many centers; we use smooth cutoffs.
-/

abbrev Symbol := Sky → Ink

def vanes (s : Symbol) : Vanes where
  f i y := s (sky y) (.f i)
  g i y := s (sky y) (.g i)
  left i j y := s (sky y) (.l i j)
  right i j y := s (sky y) (.r i j)
  wall y := s (sky y) .w

def Coherent (s : Symbol) (t : Hy Symbol) (x : Sky) : Prop :=
  ∀ l, TendsCAt 50000 uf (fun i y => @t i y l) (fun y => s y l) x

def Coheres (s : Symbol) (t : Hy Symbol) : Prop := ∀ x, Coherent s t x

variable {s : Symbol} {t : Hy Symbol}

lemma Coheres.good (h : Coheres s t) : (vanes s).Good :=
  have hg (l) : Micro.HClass 50000 0 (fun y => s (sky y) l) :=
    hclass_comp_sky (fun x _ => (h x l).contDiffAt)
  ⟨fun _ => hg _, fun _ => hg _, fun _ _ => hg _, fun _ _ => hg _, hg _⟩

lemma Coheres.approx (h : Coheres s t) {z : Phase} (hz : z.2 ≠ 0) :
    (vanes s).Approx (vanes t) z :=
  have hg (l) := (contDiffAt_sky hz).tendsCAt.andThen (h _ l)
  ⟨fun _ => hg _, fun _ => hg _, fun _ _ => hg _, fun _ _ => hg _, hg _⟩

lemma Coheres.ev (h : Coheres s t) : Ev (vanes t).Good := by
  let P (l : Label) (i) := Micro.HClass 50000 0 (fun y => @t i (sky y) l)
  have hg (l) : ∀ᶠ i in uf, P l i :=
    (compact_live.eventually_all
      (p := fun i => ContDiffAt ℝ 50000 (fun y => @t i y l))
      (fun x _ => (h x l).eventually_contDiffAt le_rfl (by decide))).mono
        (fun _ => hclass_comp_sky)
  have h₁ (f : Fin 2 → Label) : ∀ᶠ i in uf, ∀ j, P (f j) i :=
    eventually_all.mpr (fun _ => hg _)
  have h₂ (f : Fin 2 → Fin 2 → Label) : ∀ᶠ i in uf, ∀ j k, P (f j k) i :=
    eventually_all.mpr (fun _ => h₁ _)
  filter_upwards [h₁ Label.f, h₁ Label.g, h₂ Label.l, h₂ Label.r, hg .w]
  exact fun _ h g l r w => ⟨h, g, l, r, w⟩

lemma cutoff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} {U : Set E} (hu : U ∈ 𝓝 x) :
    ∃ f : E → ℝ, ContDiff ℝ 50000 f ∧ tsupport f ⊆ U ∧ f =ᶠ[𝓝 x] 1 := by
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  let f : ContDiffBump x := ⟨ε/2, ε, half_pos hε, half_lt_self hε⟩
  exact ⟨f, f.contDiff, by rw [f.tsupport_eq]; exact hsub, f.eventuallyEq_one⟩

lemma patch {I : Type} [Fintype I] {x : I → Sky} (hi : Function.Injective x)
    (S : I → Symbol) (T : I → Hy Symbol)
    (hc : ∀ n, ∀ᶠ y in 𝓝 (x n), Coherent (S n) (T n) y) :
    ∃ (s : Symbol) (t : Hy Symbol), Coheres s t ∧
      ∀ n, ∀ᶠ y in 𝓝 (x n), s y = S n y ∧ ∀ i, @t i y = @T n i y := by
  have ha (n) : ∀ᶠ y in 𝓝 (x n), ∀ m, m ≠ n → y ≠ x m :=
    eventually_all.mpr fun m => by
      rcases eq_or_ne m n with h|h
      · exact Eventually.of_forall (fun _ hn => (hn h).elim)
      · exact (eventually_ne_nhds (hi.ne h.symm)).mono (fun _ h _ => h)
  choose φ hφ hs he using (fun n => cutoff ((hc n).and (ha n)))
  let B (S : I → Symbol) : Symbol := fun y l => ∑ n, φ n y * S n y l
  refine ⟨B S, B (fun n => T n), fun y l => ?_, fun n => ?_⟩
  · refine TendsCAt.sum (fun n _ => ?_)
    by_cases hy : y ∈ tsupport (φ n)
    · exact (hφ n).contDiffAt.tendsCAt.mul ((hs n hy).1 l)
    · have hz : ∀ᶠ z in 𝓝 y, φ n z = 0 := notMem_tsupport_iff_eventuallyEq.mp hy
      exact (contDiffAt_const (c := 0)).tendsCAt.congr
        ((tendsto_snd.eventually hz).mono (fun _ he => by rw [he, zero_mul]))
        (hz.mono (fun _ he => by beta_reduce; rw [he, zero_mul]))
  · have h : ∀ᶠ y in 𝓝 (x n), ∀ m, m ≠ n → φ m y = 0 :=
      eventually_all.mpr fun m => by
        rcases eq_or_ne m n with h|h
        · exact Eventually.of_forall (fun _ hn => (hn h).elim)
        · have hy : x n ∉ tsupport (φ m) := fun hy => (hs m hy).2 n h.symm rfl
          exact (notMem_tsupport_iff_eventuallyEq.mp hy).mono (fun _ hz _ => hz)
    filter_upwards [h, he n] with y hy (he : φ n y = 1)
    have hall (F) : B F y = F n y := by
      funext l
      unfold B
      rw [Finset.sum_eq_single_of_mem n (Finset.mem_univ _) (fun m _ hm => by
        rw [hy m hm, zero_mul]), he, one_mul]
    exact ⟨hall _, fun _ => hall _⟩

/-! ## Bridge germs -/

def State (z : Phase) : Prop := z ∈ seamSet 0.133

variable {z : Phase}

lemma State.nz (h : State z) : z.2 ≠ 0 :=
  rad_pos_iff.mp (h.2.symm ▸ one_pos)

lemma State.small (h : State z) : ‖z.1‖ < 1/2 :=
  (norm_le_rad _).trans_lt (h.1.trans_lt (by norm_num))

lemma State.focus (h : State z) : focus (sky z) = z :=
  (focus_sky z h.small).trans (normed_eq h.2)

lemma state_loop {k} (h : Loop P g z k) : State z :=
  ⟨show z.1 ∈ disk from interior_subset (show z.1 ∈ interior disk by
      simpa using (h.through P).start),
    by rw [← h.fixed]; exact (h.through P).lives.rad_pRay⟩

lemma state [EnclosureAPI] (h : WarmLaws θ P κ src g r)
    (hn : n ∈ r.nodes) : State (r.bridge g n) :=
  state_loop (h.enclosure.choose_spec.laws.bridge_loop _ ⟨_, hn, rfl⟩)

/-- The local symbol around the center of one cell. -/
def germ (A : Option ℝ) (σ : Flip) (c : Cell) (x : Sky) : Ink :=
  mark A σ c (c.coords (focus x))

section
variable [CellAPI]

lemma center_inside (hc : c.Valid P g) : c.inside (c.dir 0) :=
  hc.facts.inside_dir (norm_zero.trans_lt hc.chart.pos)

lemma center_value (hc : c.Valid P g) : c.coords (c.dir 0) = 0 :=
  hc.facts.coords_dir (center_small hc)

lemma coherent_germ (ht : TendsBox 100000 uf @C c) (hc : c.Valid P g)
    (hf : Fast P L c 0) (hz : State (c.dir 0)) (A : Option ℝ) (σ : Flip) :
    ∀ᶠ y in 𝓝 (sky (c.dir 0)), Coherent (germ A σ c) (germ A σ C) y := by
  have hd := contDiffAt_focus (k := 50000) hz.small
  have hy := hz.focus ▸ hd.continuousAt.tendsto
  have hin := center_inside hc
  have hu : Tendsto (fun y => c.coords (focus y)) (𝓝 (sky (c.dir 0))) (𝓝 0) := by
    have h := (hc.facts.cd_coords hin).continuousAt.tendsto.comp hy
    rwa [center_value hc] at h
  have hmu := tends_matrix unstable ht (norm_zero.trans_lt hc.chart.pos).le
  filter_upwards [hd.eventually (by decide),
    hy.eventually (hc.facts.isOpen_inside.mem_nhds hin),
    (hmu.contDiffAt.continuousAt.tendsto.comp hu).eventually
      (ContinuousLinearEquiv.isOpen.mem_nhds hf.inv)] with y hd (hin : c.inside _) hi l
  exact (hd.tendsCAt.andThen
    (((ht.convergence hc).coords hin).of_le (by decide))).andThen
      (tends_mark ht hin.2.2.le hi A σ l)

lemma germ_sky (hc : c.Valid P g) {y : Phase} (hy : y.2 ≠ 0)
    (hs : ‖y.1‖ < 1/2) (A : Option ℝ) (σ : Flip) :
    germ A σ c (sky y) = mark A σ c (c.coords y) := by
  have he : focus (sky y) = normed y := focus_sky y hs
  unfold germ
  rw [he, hc.facts.coords_normed hy]

end

/-- A symbol pair realizes the local vanes near a slot center, both
 at the reference and for actual cells. -/
structure Fitted (A : Option ℝ) (c : Cell) (C : Hy Cell) (s : Symbol) (t : Hy Symbol)
    (σ : Flip) : Prop where
  cross : Crosses σ c
  refNear : ∀ᶠ y in 𝓝 (c.dir 0), s (sky y) = mark A σ c (c.coords y)
  actual {y : Hy Phase} : Near (𝓝 (c.dir 0)) y →
    Ev (t (sky y) = mark A σ C (C.coords y))

variable {σ : Flip}

lemma Fitted.bracket (h : Fitted A c C s t σ) :
    hamApply ((vanes s).f 0) ((vanes s).g 0) (c.dir 0) ≠ 0 :=
  (hamApply_eq
    (h.refNear.mono (fun _ he => congrFun he (.f 0)))
    (h.refNear.mono (fun _ he => congrFun he (.g 0)))).trans_ne h.cross

lemma wall_zero : wall A 0 = 0 := by
  cases A
  · rfl
  · simp [wall, wallCoord]

lemma Fitted.zero [CellAPI] (h : Fitted A c C s t σ) (hc : c.Valid P g) :
    (vanes s).f 0 (c.dir 0) = 0 ∧ (vanes s).wall (c.dir 0) = 0 := by
  change s (sky (c.dir 0)) (.f 0) = 0 ∧ s (sky (c.dir 0)) .w = 0
  rw [h.refNear.self_of_nhds, center_value hc]
  exact ⟨rfl, wall_zero⟩

lemma fitted [CellAPI] (hz : State (c.dir 0)) (hc : c.Valid P g) (hv : Ev (C.Valid P g'))
    (hx : Crosses σ c)
    (he : ∀ᶠ y in 𝓝 (sky (c.dir 0)), s y = germ A σ c y ∧
      ∀ i, @t i y = germ A σ (@C i) y) :
    Fitted A c C s t σ := by
  have hnear := ((continuousAt_sky hz.nz).eventually he).and
    ((continuousAt_snd.eventually_ne hz.nz).and
      (continuousAt_fst.norm.eventually (gt_mem_nhds hz.small)))
  refine ⟨hx, hnear.mono (fun _ h =>
    h.1.1.trans (germ_sky hc h.2.1 h.2.2 ..)), fun hy => ?_⟩
  filter_upwards [Tendsto.eventually hy hnear, hv] with i h hv
  exact (h.1.2 i).trans (germ_sky hv h.2.1 h.2.2 ..)

structure Trim (A : Option ℝ) (r : Rack) (g : Met) (g' : Hy Met) (s : Symbol) (t : Hy Symbol) :
    Prop where
  cd : Coheres s t
  fit {n : Node} : n ∈ r.nodes → ∃ σ, Fitted A (r.cell g n) (r.cell g' n) s t σ

variable (h : Nearby θ P κ src g r uf @g')
include h

lemma valid (hn : n ∈ r.nodes) : Ev ((r.cell g' n).Valid P g') :=
  (h.cells hn).1.mono (fun _ => (h.laws.setting _ hn).valid)

lemma trim [CellAPI] [WingAPI] [EnclosureAPI] (A : Option ℝ) : ∃ s t, Trim A r g g' s t := by
  have hi : Function.Injective (fun n : r.nodes => sky (r.bridge g n)) := by
    obtain ⟨e, he⟩ := h.laws.enclosure
    have hd := he.dag.distinct
    rw [he.nodes] at hd
    intro i j hij
    exact Subtype.ext (hd i.2 j.2
      (((state h.laws i.2).focus.symm.trans (congrArg focus hij)).trans
        (state h.laws j.2).focus))
  have hv (i : r.nodes) := (h.laws.pinned _ i.2).valid
  choose σ hσ using (fun i => exists_crosses (hv i))
  obtain ⟨s, t, hst, he⟩ := patch hi
    (fun i => germ A (σ i) (r.cell g i)) (fun i => germ A (σ i) (r.cell g' i))
    (fun i => coherent_germ (h.cells i.2).2 (hv i) (fast_zero h.laws i.2)
      (state h.laws i.2) A (σ i))
  refine ⟨s, t, hst, fun {n} hn => ?_⟩
  exact ⟨_, fitted (state h.laws hn) (hv ⟨n, hn⟩) (valid h hn) (hσ _) (he ⟨n, hn⟩)⟩

omit h

/-! ## Wall law and detuning -/

structure Slack (A : Option ℝ) (r : Rack) (g' : Hy Met) (D : Hy ℝ) : Prop where
  nonneg : Ev (0 ≤ D)
  tiny : Near (𝓝 0) D
  wall {n : Node} (hn : n ∈ r.nodes) {u : Hy BP} (hu : Near (𝓝 0) u) :
    Ev (wall A u - 2 * wall A u ^ 2 - D ^ 2 ≤
      wall A ((r.cell g' n).chart.step u))

lemma slack_none : Slack none r g' 0 where
  nonneg := .of_forall le_rfl
  tiny := tendsto_const_nhds
  wall _ _ _ := .of_forall (by simp [wall])

include h

lemma tends_zero (hn : n ∈ r.nodes) :
    TendsCAt 2 uf (fun i => (r.cell (@g' i) n).chart.step) (r.cell g n).chart.step 0 :=
  ((h.cells hn).2.step 0 (norm_zero.trans_lt
    (h.laws.pinned _ hn).valid.chart.pos).le).of_le (by decide)

/-- Square root of the maximum absolute detuning. -/
def root (r : Rack) (g : Met) : ℝ :=
  Real.sqrt ‖fun n : r.nodes => r.detune g n‖

lemma tends_root : Near (𝓝 0) (root r g') := by
  have ht : Tendsto (fun i (n : r.nodes) => r.detune (@g' i) n) uf (𝓝 0) :=
    tendsto_pi_nhds.mpr fun n => by
      change Tendsto _ uf (𝓝 0)
      rw [← h.laws.zero _ n.2]
      exact ((tends_zero h n.2).tendsto_apply tendsto_const_nhds).fst_nhds.fst_nhds
  have hr := ht.norm.sqrt
  rwa [norm_zero, Real.sqrt_zero] at hr

lemma wall_exists [BlockAPI] (hn : n ∈ r.nodes) :
    ∀ᶠ A in (atTop : Filter ℝ), ∃ δ > 0, Ev ((r.cell g' n).chart.Wall A δ) := by
  filter_upwards [(h.laws.pinned _ hn).valid.chart.wall] with A hA
  exact hA.2 ((valid h hn).mono (fun hv => ⟨_, hv.chart⟩)) (tends_zero h hn)

omit h

lemma root_lower (hn : n ∈ r.nodes) (g : Met) :
    -(root r g ^ 2) ≤ (r.cell g n).chart.d := by
  rw [root, Real.sq_sqrt (norm_nonneg _)]
  exact (abs_le.mp (show |r.detune g n| ≤ _ from
    norm_le_pi_norm (fun i : r.nodes => r.detune g i) ⟨_, hn⟩)).1

lemma root_cap {k : ℝ} (ha : r.Admit θ P k g) :
    (k = 0 → root r g = 0) ∧ root r g * Real.log (max k 2) ≤ θ.Λ * P / 10^5 := by
  obtain ⟨D, hD, hk, hz, hd⟩ := ha
  have hr : root r g ≤ D :=
    Real.sqrt_le_iff.mpr ⟨hD, (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr
      (fun n => hd _ n.2)⟩
  refine ⟨fun h => le_antisymm (hr.trans_eq (hz h)) (Real.sqrt_nonneg _), ?_⟩
  have hl := Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right k _))
  refine (mul_le_mul_of_nonneg_right hr hl).trans ?_
  linarith only [hk, mul_nonneg hD hl]

lemma small {δ : ℝ} (hd : 0 < δ) {u : Hy BP} (hu : Near (𝓝 0) u) : Ev (‖u‖ ≤ δ) :=
  (Tendsto.norm hu).eventually (ge_mem_nhds (norm_zero.trans_lt hd))

include h

lemma slack [BlockAPI] : ∃ A : ℝ, Slack (some A) r g' (root r g') := by
  obtain ⟨A, hA⟩ := (r.nodes.finite_toSet.eventually_all.mpr
    (fun _ hn => wall_exists h hn)).exists
  refine ⟨A, .of_forall (Real.sqrt_nonneg _), tends_root h, ?_⟩
  intro n hn u hu
  obtain ⟨δ, hd, hw⟩ := hA _ hn
  filter_upwards [small hd hu, hw] with _ hu hw
  refine le_trans ?_ (hw u hu)
  simp only [wall]
  linarith only [root_lower hn g', sq_nonneg ‖u.1.2‖, sq_nonneg ‖u.2‖]

/-! ## Actual alignment -/

variable {p : Ham} {q : Hy (Ham)} {D : Hy ℝ}

section
variable [CellAPI]

/-- Actual step in a slot near its center. -/
lemma shifted (hs : Slack A r g' D) (ht : Trim A r g g' s t)
    (hn : n ∈ r.nodes) {y : Hy Phase} (hy : Near (𝓝 (r.bridge g n)) y)
    (hy' : Near (𝓝 (r.bridge g n)) (ray g' 0 y P)) :
    Ev (Shift P θ.Λ D (t (sky y)) (t (sky (ray g' 0 y P)))) := by
  let u : Hy BP := (r.cell g' n).coords y
  have hb := (h.cells hn).2
  have hv := (h.laws.pinned _ hn).valid
  have hi := center_inside hv
  have hnz : (r.bridge g n).2 ≠ 0 :=
    rad_pos_iff.mp ((hv.facts.unit 0).symm ▸ one_pos)
  have hu : Near (𝓝 0) u := by
    rw [← center_value hv]
    exact ((hb.convergence hv).coords hi).tendsto_apply hy
  have hf := fast_near (fast_zero h.laws hn) hb (norm_zero.trans_lt hv.chart.pos).le hu
  obtain ⟨_, fit⟩ := ht.fit hn
  filter_upwards [fit.actual hy, fit.actual hy', valid h hn, hf, hs.wall hn hu,
    (tendsto_id.prodMk hy).eventually ((hb.convergence hv).inside hi),
    (Tendsto.snd_nhds hy').eventually_ne hnz] with _ he he' hv hf hw hi hnz
  have heq : (r.cell g' n).coords (ray g' 0 y P) = (r.cell g' n).chart.step u :=
    (hv.facts.coords_normed hnz).symm.trans (hv.facts.step_coords hi)
  rw [he, he', heq]
  exact mark_shift _ hv hi.2.2.le hf hw

lemma aligned (hs : Slack A r g' D) (ht : Trim A r g g' s t)
    {B : Set Phase} (hb : B ⊆ r.bridges g) (hg : ∀ z ∈ B, Gust P p q g' z) :
    Aligned P p B (vanes s) θ.Λ D q (vanes t) where
  large := h.laws.large
  nonneg := hs.nonneg
  tiny := hs.tiny
  ham hn hz := by
    obtain ⟨y, hy, he⟩ := hz
    exact (hg _ hy).ham hn he.symm
  good := ht.cd.ev
  approx hn := ht.cd.approx hn
  step := by
    rintro z hn ⟨y, hy, he⟩ x hx
    obtain ⟨n, hm, rfl⟩ := hb hy
    obtain ⟨e, he, he', hx⟩ := (hg _ hy).lift hn he.symm hx
    filter_upwards [hx, shifted h hs ht hm he he'] with _ hx hw
    rw [← hx.1, ← hx.2] at hw
    exact ⟨hw.f, hw.g, hw.left, hw.right, hw.wall⟩

end

omit h

/-! ## Reference dynamics

Seam segments between two points in the mask give actual seam chains.
Use the continuous retrieval near the mask (reset frequency to unit)
to transfer ambient boxes and red block to closed tests.
-/

local notation "mask" => inflate disk

lemma chain [SeamAPI] (hw : WarmLaws θ P κ src g r) {sink}
    (hs : Spiral P p g r src sink)
    (n : ℕ) (ha : sky z ∈ mask) (hb : sky ((hop P p)^[n] z) ∈ mask) :
    ∃ v, SeamChain P 0.133 g (Icc 0 (n : ℤ)) v ∧
      sky z = sky (v 0) ∧
      ∀ i : ℕ, i ≤ n → sky ((hop P p)^[i] z) = sky (v i) := by
  obtain ⟨x, hx, he⟩ := hs.lift ha hb
  let v (i : ℤ) := pRay g 0 x (i * P)
  have hy (i : ℕ) (hi : i ≤ n) : sky ((hop P p)^[i] z) = sky (v i) := by
    unfold v
    rw [Int.cast_natCast, he i hi]
  refine ⟨v, SeamChain.of_ray hw.zephyr.period (fun i hi => ?_),
    hy 0 (Nat.zero_le _), hy⟩
  refine (hx.sub ?_).mono (fun _ hz => ⟨rad_nonneg _, hz⟩)
  exact mem_uIcc_of_le (mul_nonneg (by exact_mod_cast hi.1) hw.pos.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.2) hw.pos.le)

def retrieve : Sky → Phase := normed ∘ focus

def screen (Z : Set Phase) : Set Sky := closure (retrieve ⁻¹' Z)

variable {Z : Set Phase}

namespace State

lemma tendsto_focus (hz : State z) : Tendsto He.focus (𝓝 (sky z)) (𝓝 z) :=
  by simpa only [hz.focus] using (contDiffAt_focus (k := 0) hz.small).continuousAt.tendsto

lemma tendsto (hz : State z) : Tendsto retrieve (𝓝 (sky z)) (𝓝 z) :=
  have ht := (cd_normed (n := 0) hz.nz).continuousAt.tendsto.comp hz.tendsto_focus
  by rwa [normed_eq hz.2] at ht

lemma in_screen (hz : State z)
    (h : ∀ᶠ x in 𝓝 z, rad x.2 = 1 → x ∈ Z) :
    sky z ∈ interior (screen Z) := by
  refine mem_interior_iff_mem_nhds.mpr ?_
  have hn := hz.tendsto_focus.snd_nhds.eventually_ne hz.nz
  filter_upwards [hz.tendsto.eventually h, hn] with y h hn
  exact subset_closure (s := retrieve ⁻¹' Z) (h (rad_normed hn))

lemma red (hz : State z) (h : z ∈ interior Z) :
    sky z ∈ interior (screen Z) :=
  hz.in_screen ((eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp h)).mono
    (fun _ h _ => h))

lemma of_screen (hz : State z) (hc : IsClosed Z) (h : sky z ∈ screen Z) :
    z ∈ Z := by
  by_contra hn
  have hm := hz.tendsto.eventually (hc.isOpen_compl.eventually_mem hn)
  exact (mem_closure_iff_frequently.mp h) hm

end State

/-- Window in the ambient sky testing for slot box membership. -/
structure FrameOK (r : Rack) (g : Met) (s : Symbol) (b : ℝ) (F : Set Sky) : Prop where
  hit {z : Phase} (hz : State z) (hf : sky z ∈ F) :
    ∃ n ∈ r.nodes, (r.cell g n).Box b z ∧
      |s (sky z) .w - ((r.cell g n).coords z).1.1| ≤ b/6
  enters {z : Phase} (hz : State z) {n : Node} (hn : n ∈ r.nodes)
    (hb : (r.cell g n).StrictBox b z) : sky z ∈ interior F

lemma finite_bridges : (r.bridges g).Finite := r.nodes.finite_toSet.image _

lemma frames [BlockAPI] [EnclosureAPI] (hw : WarmLaws θ P κ src g r)
    {a : ℝ} (ht : Trim (some a) r g g' s t)
    (U : Set Sky) (hu : IsOpen U) (hb : sky '' r.bridges g ⊆ U) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∃ F, IsClosed F ∧ F ⊆ U ∧ FrameOK r g s b F := by
  obtain ⟨W, ho, hbw, hwu⟩ :=
    normal_exists_closure_subset (finite_bridges.image sky).isClosed hu hb
  let B (b : ℝ) (n : Node) := {z : Phase | rad z.2 = 1 ∧ (r.cell g n).Box b z}
  have hv n (hn : n ∈ r.nodes) := (hw.pinned n hn).valid
  have near : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ n ∈ r.nodes, IsClosed (B b n) ∧
      ∀ z ∈ B b n, sky z ∈ W ∧ s (sky z) .w = wallCoord a ((r.cell g n).coords z) := by
    refine r.nodes.finite_toSet.eventually_all.mpr (fun n hn => ?_)
    obtain ⟨_, fit⟩ := ht.fit hn
    have he := ((continuousAt_sky (state hw hn).nz).eventually (ho.eventually_mem
      (hbw ⟨_, ⟨_, hn, rfl⟩, rfl⟩))).and fit.refNear
    filter_upwards [(hv n hn).box_shrinks he, mem_nhdsWithin_of_mem_nhds
      ((gt_mem_nhds one_pos).and (gt_mem_nhds (hv n hn).chart.pos))] with b he hr
    refine ⟨((hv n hn).compact_box hr.1 hr.2).isClosed, fun z hz => ?_⟩
    exact ⟨(he z hz.1 hz.2).1, congrFun (he z hz.1 hz.2).2 _⟩
  filter_upwards [near, wall_error a] with b near he
  have hc := r.nodes.finite_toSet.isClosed_biUnion (fun n hn => (near n hn).1)
  refine ⟨closure W ∩ screen (⋃ n ∈ r.nodes, B b n), isClosed_closure.inter isClosed_closure,
    inter_subset_left.trans hwu, ⟨?_, ?_⟩⟩
  · intro z hz hf
    obtain ⟨n, hn, hb⟩ := mem_iUnion₂.mp (hz.of_screen hc hf.2)
    refine ⟨n, hn, hb.2, ?_⟩
    rw [((near n hn).2 z hb).2]
    exact he _ _ hb.2
  · intro z hz n hn hb
    rw [interior_inter]
    refine ⟨interior_maximal subset_closure ho ((near n hn).2 _ ⟨hz.2, hb.box⟩).1,
      hz.in_screen ?_⟩
    exact ((hv n hn).open_strictBox b |>.eventually_mem hb).mono (fun _ hx hu =>
      mem_iUnion₂.mpr ⟨n, hn, hu, Cell.StrictBox.box hx⟩)

section
variable (hw : WarmLaws θ P κ src g r) (he : e.OK θ P κ src g r)
    (hs : Spiral P p g r src e.sink)
include hw he hs

/-- Excursions between window points transfer to seam chains; thus
 the longitudinal signs at endpoints are separated from zero, and
 persist as wall coordinate signs. -/
lemma gap [SeamAPI] {F b} (hf : FrameOK r g s b F) (hb : 0 < b)
    (hr : BoxRule e.circuit P 0.133 g (r.cell g) b) :
    Gap P p mask F (vanes s).wall := by
  intro z _ n hn hm hz hz' hgap
  obtain ⟨v, hv, h0, hv'⟩ := chain (z := z) hw hs n (hm 0 (Nat.zero_le _)) (hm n le_rfl)
  have he' := hv' n le_rfl
  rw [h0] at hz
  rw [he'] at hz'
  have hn' : 0 ≤ (n : ℤ) := by omega
  obtain ⟨x, hx, hbx, hwx⟩ := hf.hit (hv.state (left_mem_Icc.mpr hn')) hz
  obtain ⟨y, hy, hby, hwy⟩ := hf.hit (hv.state (right_mem_Icc.mpr hn')) hz'
  have hspan := hr (by rwa [he.nodes]) (by rwa [he.nodes]) hn' hv hbx hby
  have step {k : ℤ} (hk : 0 < k) (hlt : k < n) {i} (hi : i ∈ r.nodes) :
      ¬ (r.cell g i).StrictBox b (v k) := by
    have hz := hgap k.toNat (by omega) (by omega)
    rw [hv' _ (by omega), Int.toNat_of_nonneg hk.le] at hz
    exact fun h => hz (hf.enters (hv.state ⟨hk.le, hlt.le⟩) hi h)
  change s (sky z) .w < 0 ∧ 0 < s (sky _) .w
  rw [h0, he']
  have hn1 : 0 + 1 < (n : ℤ) := by omega
  constructor
  · linarith only [hb, (abs_le.mp hwx).2, hspan.leaves hn1 (step (by decide) hn1 hx)]
  · linarith only [hb, (abs_le.mp hwy).1, hspan.enters hn1 (step (by omega) (by omega) hy)]

lemma windows [SeamAPI] [BlockAPI] [EnclosureAPI] {a} (ht : Trim (some a) r g g' s t)
    (U : Set Sky) (hu : IsOpen U) (hb : sky '' r.bridges g ⊆ U) :
    ∃ F, IsClosed F ∧ F ⊆ U ∧ sky '' r.bridges g ⊆ interior F ∧
      Gap P p mask F (vanes s).wall := by
  have hr := he.dag.box_rule (C := r.cell g) (fun n hn =>
    ⟨hw.pinned _ (he.nodes ▸ hn), rfl⟩)
  have hp : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b := self_mem_nhdsWithin
  obtain ⟨b, ⟨hp, hr⟩, F, hc, hu, hf⟩ := ((hp.and hr).and (frames hw ht U hu hb)).exists
  refine ⟨F, hc, hu, ?_, gap hw he hs hf hp hr⟩
  rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
  exact hf.enters (state hw hn) hn ((hw.pinned _ hn).valid.center_strictBox hp)

omit he in
lemma red_entry [SeamAPI] (hr : RedBlock e.circuit P 0.133 g e.sheet (r.bridge g) Z)
    (hz : sky z ∈ mask) (hz' : sky (hop P p z) ∈ mask ∩ screen Z) :
    sky z ∈ interior (screen Z) := by
  obtain ⟨v, hv, h0, hv'⟩ := chain hw hs 1 hz hz'.1
  have ha : (0 : ℤ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hb : (1 : ℤ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [h0]
  apply State.red (hv.state ha)
  apply hr.entry (hv.state ha) (hv.through ha hb)
  rw [hv.step ha hb]
  apply State.of_screen (hv.state hb) hr.closed
  have he' : sky (hop P p z) = sky (v 1) := hv' 1 le_rfl
  rw [← he']
  exact hz'.2

variable {I : Type} [Fintype I] [DecidableEq I] {f : ℝ → Phase → Matrix I I ℂ} {α : ℝ}

lemma channel [SeamAPI] [BlockAPI] [EnclosureAPI] [CellAPI]
    (hr : RedBlock e.circuit P 0.133 g e.sheet (r.bridge g) Z)
    (hp : ∀ z ∈ r.bridges g, Gust P p q g' z)
    (hi : Rate P p f α src) (hj : Rate P p f α e.sink)
    (hb : ∀ z ∈ r.bridges g, Rate P p f (3/2) z)
    {a} (ht : Trim (some a) r g g' s t) :
    Channel P p f mask (screen Z) (r.bridges g) (vanes s) α where
  compact := compact_inflate compact_disk
  redClosed := isClosed_closure
  entry _ := red_entry hw hs hr
  red := by
    refine ⟨(compact_inflate compact_disk).inter_right isClosed_closure, ?_⟩
    intro z hz
    obtain ⟨y, hy, hl⟩ := hs.lands (hz.subset inter_subset_left)
    have hr' : sky y ∈ screen Z :=
      isClosed_closure.mem_of_tendsto hl (.of_forall (fun n => (hz.forward n).2))
    refine ⟨y, ?_, hl⟩
    rcases hy with rfl | rfl | ⟨n, hn, rfl⟩
    · exact hi
    · exact hj
    · exact (hr.avoids (by rwa [he.nodes]) ((state hw hn).of_screen hr.closed hr')).elim
  lands := by
    intro z hz
    obtain ⟨y, hy, hl⟩ := hs.lands (hz.subset sdiff_subset)
    have hn : sky y ∉ interior (screen Z) :=
      isOpen_interior.isClosed_compl.mem_of_tendsto hl (.of_forall (fun n => (hz.forward n).2))
    refine ⟨y, ?_, hl⟩
    rcases hy with rfl | rfl | hy
    · exact (hn ((state_loop he.laws.source_loop).red (by
        rw [he.src_eq]; exact hr.surrounds _))).elim
    · exact (hn ((state_loop he.laws.sink_loop).red (hr.surrounds _))).elim
    · exact hy
  finite := finite_bridges
  rate hy := hb _ hy
  freq hy := congrArg Prod.snd (hp _ hy).fixed
  good := ht.cd.good
  bracket := by
    rintro _ ⟨n, hn, rfl⟩
    exact (ht.fit hn).choose_spec.bracket
  zero := by
    rintro _ ⟨n, hn, rfl⟩
    exact ((ht.fit hn).choose_spec.zero (hw.pinned _ hn).valid).1
  wall := by
    rintro _ ⟨n, hn, rfl⟩
    exact ((ht.fit hn).choose_spec.zero (hw.pinned _ hn).valid).2
  windows U hu hb := by
    obtain ⟨F, hf, hfu, hb, hg⟩ := windows hw he hs ht U hu hb
    exact ⟨F, hf, hfu, hb, hg.subset sdiff_subset⟩

end

/-! ## Assembly -/

public theorem makeVortex [Climate] [ClimateAPI] [EnclosureAPI] [BlockAPI] [SeamAPI]
    [CellAPI] [WingAPI] : VortexAPI where
  build := by
    intro I _ _ θ P κ src g r k g' hw e he p q hs hp f α hi hj hb
    obtain ⟨a, ha⟩ := slack hw.nearby
    obtain ⟨s, t, ht⟩ := trim hw.nearby (some a)
    obtain ⟨Z, -, hr, -⟩ := he.dag.red_block (fun _ => univ_mem)
    exact ⟨_, _, _, _, channel hw.warm.laws he hs hr hp hi hj hb ht,
      aligned hw.nearby ha ht (Subset.refl _) hp, hw.admit.mono root_cap⟩
  single := by
    intro I _ _ θ P κ src z g r hw hz g' ht hr p q hp f hb α
    have h : Nearby θ P κ src g r uf @g' := ⟨hw.laws, ht, hr⟩
    obtain ⟨s, t, ht⟩ := trim h none
    refine ⟨_, _, ?_, aligned h slack_none ht (singleton_subset_iff.mpr hz)
      (fun _ hz => mem_singleton_iff.mp hz ▸ hp)⟩
    obtain ⟨n, hn, rfl⟩ := hz
    obtain ⟨_, fit⟩ := ht.fit hn
    obtain ⟨hf, hz⟩ := fit.zero (hw.laws.pinned _ hn).valid
    exact Channel.singleton hb (congrArg Prod.snd hp.fixed) ht.cd.good fit.bracket hf hz

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gear.VortexProof.makeVortex

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.VortexProof
