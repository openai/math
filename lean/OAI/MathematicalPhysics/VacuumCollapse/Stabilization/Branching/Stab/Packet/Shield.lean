module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabHeGlyph
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet.Tower
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet.Signed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignUnitGrade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet

open scoped Names

open_stabilization_methods

/-!
# Microlocal packet analysis

Putting the geometry, propagation and pseudodifferential estimates
together, to

* obtain the rough-level defect estimate on adjoint data and
  rough-level ascent (`Venue.Valid.price`, `restore`), via the escape
  observable test;
* obtain four slots of conormal regularity on the signed adjoint
  packet (`MonoWave.transmission`), via the conormal generators
  (`Generators.Good`), their transport coupling, and He renewal.

Compare Hg on the packet argument.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll
section
open SmoothBranching.Ultra.Extensions
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Packet

open SmoothBranching.Micro Branching.Gear SmoothBranching.Gear SmoothBranching.Ultra Filter Set
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I J : Type} {P : ℝ}

/-! ## Homogeneous symbols and slab quantizations -/

variable [Fintype I] [Fintype J]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → Ph → E} {k : ℕ} {d : ℝ}

lemma slab_grade (h : HPath univ k d f) {t : Hy ℝ} (ht : Ev (t ∈ Slab P)) :
    UnitGrade .base k d (f t) :=
  (h.restrict (subset_univ _)).unitGrade isCompact_Icc ht

lemma slab_cont (h : HPath univ k d f) :
    ContinuousOn (Function.uncurry f) (Slab P ×ˢ freqExterior 3) :=
  fun _ hz => (h.cd (mem_univ _) (rad_pos_iff.mp (zero_lt_one.trans hz.2))).continuousAt.continuousWithinAt

end

def emit (a : ℝ → MSym 3 I J) : Fam I J :=
  fun t => requant (a t)

section

variable [QuantAPI] {a : ℝ → MSym 3 I J} {k : ℕ} {d : ℝ}

lemma emit_Q (h : HPath univ k d a) (hk : 10000 ≤ k := by decide) :
    Packet.Q P d 20 a (emit a) where
  cont := entryContinuousOn_requant (slab_cont h)
  op t ht := by
    have hg := slab_grade (h.of_le hk) ht
    apply quant_requant_of_le (hg.clean (by decide)).ext _ le_rfl le_rfl (by norm_num)
      (by norm_num)
    rw [sub_zero]; exact hg.jet

lemma emit_Q₂ (h : HPath univ k d a) (hk : 10000 ≤ k := by decide) :
    Q₂ P d a (emit a) :=
  ⟨(emit_Q h hk).gain _, fun _ ht =>
    ((slab_grade (h.of_le hk) ht).jet.of_le (by decide)).weaken (by norm_num) (by norm_num)⟩

lemma emit_deriv {m} (h : HPath univ (k+1) m a) :
    EntryDerivOn (Slab P) (emit a) (emit (hTime a)) :=
  entryDerivOn_requant isPreconnected_Icc (slab_cont h)
    (slab_cont (h.hTime uniqueDiffOn_univ))
    (fun _ _ _ hz => (h.deriv (by omega) (mem_univ _)
      (rad_pos_iff.mp (zero_lt_one.trans hz))).hasDerivWithinAt)

end

lemma pack_path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {d : ℝ} {a : I → ℝ → Ph → E} (h : ∀ i, HPath univ k d (a i)) :
    HPath univ k d (fun t z i => a i t z) where
  cd ht _ hz := contDiffAt_pi.mpr fun i => (h i).cd ht hz
  dil ht _ hz _ hr := funext fun i => (h i).dil ht hz hr
  deck ht _ hz j := funext fun i => (h i).deck ht hz j

section

private def buildDiag : (Bool → Matrix J I ℂ) →L[ℝ] Matrix (Bool × J) (Bool × I) ℂ :=
  LinearMap.toContinuousLinearMap <| LinearMap.restrictScalars ℝ
    ({ toFun := mdiag, map_add' := mdiag_add, map_smul' := mdiag_smul }
      : _ →ₗ[ℂ] _)

variable {k : ℕ} {d : ℝ} {a : ℝ → Bool → MSym 3 I J}

lemma diag_path (h : ∀ σ, HPath univ k d (fun t => a t σ)) :
    HPath univ k d (sdiag ∘ a) :=
  (pack_path h).map buildDiag

lemma diag_deriv [QuantAPI] (h : ∀ σ, HPath univ (k+1) d (fun t => a t σ)) :
    EntryDerivOn (Slab P) (emit (sdiag ∘ a)) (emit (sdiag ∘
      (fun t σ => hTime (fun s => a s σ) t))) := by
  apply entryDerivOn_requant isPreconnected_Icc (slab_cont (diag_path h))
    (slab_cont (diag_path fun σ => (h σ).hTime uniqueDiffOn_univ))
  intro t _ z hz
  have hd : HasDerivAt (fun s σ => a s σ z) (fun σ => hTime (fun s => a s σ) t z) t :=
    hasDerivAt_pi.mpr fun σ => (h σ).deriv (by omega) (mem_univ _)
      (rad_pos_iff.mp (zero_lt_one.trans hz))
  exact (buildDiag.hasFDerivAt.comp_hasDerivAt t hd).hasDerivWithinAt

end

/-! ## Robustness under nearby media -/

structure Nearby (w₀ : Medium I) (w : Hy (Medium I)) : Prop where
  base : WC.Region univ 200000 w₀
  reg : Ev (WC.Region univ 200000 w)
  tends (x) : TendsCAt 200000 uf (fun _ => Ground.uncurry w) (Ground.uncurry w₀) x

namespace Nearby
open SmoothBranching.Extensions

variable {w₀ : Medium I} {w : Hy (Medium I)}

lemma self (hw : WC.Region univ 200000 w₀) : Nearby w₀ w₀ :=
  ⟨hw,.of_forall hw,fun x => by
    rw [show x = tx (x 0) (sp x) by simp]
    exact (hw.cd (mem_univ _) _).tendsCAt⟩

variable (h : Nearby w₀ w) {t : Hy ℝ} {s : ℝ}
include h

lemma ham_tends (ht : Tendsto @t uf (𝓝 s)) (σ) :
    HTends uf 1 1 (fun _ => ham w σ t) (ham w₀ σ s) := by
  refine ⟨((h.base.path_p σ).of_le (by decide)).slice (mem_univ _),
    h.reg.mono (fun g => ((g.path_p σ).of_le (by decide)).slice (mem_univ _)), ?_⟩
  intro z hz
  exact ((tendsCAt_const (x := z) ht).prodMk tendsCAt_id).andThen <|
    (WC.tendsCAt_p (WC.tends_uncurry (h.tends (tx s z.1))).fst
      (h.base.H_pos (mem_univ s) hz) σ).of_le (by decide)

lemma dual_tends [DecidableEq I] (ht : Tendsto @t uf (𝓝 s)) (σ) (j) :
    HTends uf 0 0 (fun _ => dualRate w j σ t) (dualRate w₀ j σ s) := by
  have hd : HTends uf 0 0 (fun _ => rate w j σ t) (rate w₀ j σ s) := by
    refine ⟨((h.base.path_rate j σ).of_le (by decide)).slice (mem_univ _),
      h.reg.mono (fun g => ((g.path_rate j σ).of_le (by decide)).slice (mem_univ _)), ?_⟩
    intro z hz
    exact ((tendsCAt_const (x := z) ht).prodMk tendsCAt_id).andThen <|
      WC.tendsCAt_rate ((WC.tends_uncurry (h.tends (tx s z.1))).of_le (by decide))
        (h.base.H_pos (mem_univ s) hz) hz j σ
  simpa only [dualRate,neg_one_smul] using! hd.conjTranspose.const_smul (-1 : ℝ)

end Nearby

lemma tiny_symbol {f : Hy (MSym 3 I I)} {f₀ : MSym 3 I I}
    (hf : HTends uf 0 0 @f f₀) (zero : ∀ z, z.2 ≠ 0 → f₀ z = 0)
    {z : Hy Ph} (hz : 1 ≺ brk z.2) : ‖f z‖ ≺₀ 1 := by
  have hn : Ev (z.2 ≠ 0) := ev_not.mpr fun he =>
    hz (Bound.of_abs_le (filter_all _ => by rw [¡he, brk_zero]))
  let y : Hy Ph := fun [_] => He.liftSky 0 1 (He.sky z)
  have h : Ev (y ∈ He.reps 0 1 ∧ He.sky y = He.sky z) :=
    filter_all _ => He.liftSky_spec _ zero_lt_one (He.live (¡hn))
  obtain ⟨p,hp,hy⟩ := (He.compact_reps ..).exists_near (h.mono fun hx => hx.1)
  have hp' := He.nz_reps zero_lt_one hp
  have ht := (hf.tends hp').tendsto.comp (tendsto_id.prodMk hy.tendsto)
  rw [zero p hp'] at ht
  intro c hc
  filter_upwards [ht.norm.eventually_lt_const (show _ < c by simpa using hc),h,hn,hf.eventually]
    with i h h' hk hu
  rw [abs_norm, abs_one, mul_one, ← (He.descends_hclass hu).eq hk h'.2]
  exact h.le

lemma residual [DecidableEq I] {w₀ : Medium I} {w : Hy (Medium I)}
    (h : Nearby w₀ w) {σ : Bool} {j : ℝ} {a : ℝ → MSym 3 I I}
    (ha : HPath univ 1 0 a)
    (he : ∀ t z, z.2 ≠ 0 →
      hTime a t z + hamFlux (ham w₀ σ t) (dualRate w₀ j σ t) (a t) z = 0)
    {t : Hy ℝ} (ht : Ev (t ∈ Slab P)) (z : Hy Ph) (hz : 1 ≺ brk z.2) :
    ‖hTime a t z + hamFlux (ham w σ t) (dualRate w j σ t) (a t) z‖ ≺₀ 1 := by
  obtain ⟨s,-,hs⟩ := isCompact_Icc.exists_near ht
  have hu := ha.htends hs.tendsto (mem_univ _) (.of_forall (fun _ => mem_univ _))
  have hd := (ha.hTime uniqueDiffOn_univ).htends hs.tendsto (mem_univ _) (.of_forall (fun _ => mem_univ _))
  have hb := hu.of_le (Nat.zero_le _)
  have hl := h.dual_tends hs.tendsto σ j
  have hf := hd.add (((((h.ham_tends hs.tendsto σ).hamApply hu).order
    (show 1 + (0:ℝ) - 1 = 0+0 by norm_num)).add (hb.mmul hl) |>.add
      (hl.conjTranspose.mmul hb)).order (by norm_num))
  exact tiny_symbol hf (he s) hz

/-! ## Sign rotation -/

def rot (σ) (z : Ph) := dilPhase (pol σ) z

lemma rot_ne (σ) {z : Ph} (hz : z.2 ≠ 0) : (rot σ z).2 ≠ 0 :=
  smul_ne_zero (pol_ne σ) hz

lemma rot_rot (σ) (z) : rot σ (rot σ z) = z :=
  Prod.ext rfl (by change pol σ • pol σ • z.2 = _; cases σ <;> simp [pol])

def turn {E : Type} (σ) (a : ℝ → Ph → E) := fun t z => a t (rot σ z)

lemma turn_path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ → Ph → E}
    {k : ℕ} {d : ℝ} (ha : HPath univ k d a) (σ) : HPath univ k d (turn σ a) :=
  ha.comp_dil (pol_ne σ)

local notation "Idx" => Fin 10

namespace Venue

variable (v : Venue)

lemma ham_turn (σ t z) : ham v.w σ t z = pol σ * v.p t (rot σ z) :=
  WC.p_pol ..

lemma apply_turn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ → Ph → E) (σ t z) :
    hamApply (ham v.w σ t) (turn σ a t) z = hamApply (v.p t) (a t) (rot σ z) := by
  rw [funext (v.ham_turn σ t)]
  exact hamApply_pol ..

lemma dual_turn (j σ t z) : dualRate v.w j σ t z = v.ld j t (rot σ z) :=
  congrArg dual (WC.rate_pol ..)

lemma Valid.signal [TurnAPI] [QuantAPI] {v : Venue} (h : v.Valid)
    {j} (hj : j ∈ v.rough)
    {χ : V 3 → ℝ} (hm : HClass 120000 0 (fun z : Ph => χ z.1))
    (hn : ∀ x, 0 ≤ χ x)
    (hk : ∀ z : Ph, z.2 ≠ 0 → χ z.1 = 0 → He.sky z ∈ He.inflate disk)
    {w : Hy (Medium Idx)} (hw : Nearby v.w w) :
    SignalTest v.P χ w j := by
  obtain ⟨c,a,ha,he,hq⟩ := h.observable hj hm (fun _ => hn _) hk
  let b t σ := turn σ a t
  let d t σ := hTime (turn σ a) t
  refine ⟨c,b,d,_,_,diag_deriv (turn_path ha),
    (emit_Q (diag_path (turn_path ha))).gain _,
    (emit_Q (diag_path (fun σ => (turn_path ha σ).hTime uniqueDiffOn_univ))).gain _,
    fun t ht σ => ?_, ?_⟩
  · refine ⟨(slab_grade (turn_path ha σ) ht).jet.of_le (by decide),
      residual hw ((turn_path ha σ).of_le (by decide)) ?_ ht⟩
    intro t z hz
    rw [hamFlux, v.apply_turn, v.dual_turn]
    exact he _ _ (rot_ne σ hz)
  · intro z hz σ
    exact hq _ (rot_ne σ hz)

end Venue

namespace Nearby

variable {w₀ : Medium I} {w : Hy (Medium I)} (h : Nearby w₀ w)
include h

omit h in
private lemma jnorm_deck {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f₀ : Ground E} {f : Hy (Ground E)} {z : V 4} {t : Hy ℝ} {x y : Hy (V 3)}
    {k : Hy (Λ 3)}
    (hd : TendsCAt m uf (fun _ => Ground.uncurry f) (Ground.uncurry f₀) z)
    (hp : Ev (∀ s, TPer (f s)))
    (e : Ev (x = y + grid k)) (hq : Tendsto (fun i => tx (@t i) (@y i)) uf (𝓝 z)) :
    jnorm m (Ground.uncurry f) (tx t x) ≲[Budget.base] 1 := by
  have hg := ((hd.tendsto_jnorm le_rfl).comp
    (tendsto_id.prodMk hq)).abs.eventually_lt_const (lt_add_one _)
  refine Budget.bound_base.mpr (bound_one_iff.mpr
    ⟨|jnorm m (Ground.uncurry f₀) z| + 1, ?_⟩)
  filter_upwards [hg,e,hp] with _ hg e hp
  rw [e, ← add_zero t, tx_add, ← jnorm_comp_add_right]
  have hp : (fun z => Ground.uncurry f (z + tx 0 (grid k))) = Ground.uncurry f := by
    funext v
    rw [show v = tx (v 0) (sp v) by simp, ← tx_add, add_zero, Ground.uncurry_tx,
      Ground.uncurry_tx, hp _ _ k]
  rw [hp]
  exact hg.le

lemma compact_est {t : Hy ℝ} (ht : Ev (t ∈ Slab P)) (x : Hy (V 3)) :
    (‖(w t).a x - (w₀ t).a x‖ ≺[Budget.base] 1) ∧
    JetAt .base 200000 1 (Ground.uncurry w) (tx t x) := by
  let y : Hy (V 3) := (cell_repr x).choose
  let k : Hy (Λ 3) := (cell_repr x).choose_spec.2.choose
  have e : Ev (x = y + grid k) := .of_forall ((cell_repr x).choose_spec.2.choose_spec)
  obtain ⟨y₀,-,hy⟩ := cell_compact.exists_near (x := y)
    (.of_forall ((cell_repr x).choose_spec.1))
  obtain ⟨s,-,hs⟩ := isCompact_Icc.exists_near ht
  have hq : Tendsto (fun i => tx (@t i) (@y i)) uf (𝓝 (tx s y₀)) :=
    ((txCLE 3).continuous.tendsto _).comp (hs.tendsto.prodMk_nhds hy.tendsto)
  have hd := h.tends (tx s y₀)
  constructor
  · have he := hd.tendsto.comp (tendsto_id.prodMk hq)
    have he' := (h.base.cd (mem_univ s) y₀).continuousAt.tendsto.comp hq
    have hg := (he.fst_nhds.sub he'.fst_nhds).norm.abs
    simp only [Function.comp_def,id_eq,Ground.uncurry_tx,sub_self,norm_zero,abs_zero] at hg
    apply Budget.strict_base.mpr
    apply little_one_iff.mp
    intro c hc
    filter_upwards [hg.eventually_lt_const hc,e,h.reg] with _ hg e hr
    rw [abs_one, mul_one, e]
    change |‖(w t (y + grid k)).1 - (w₀ t (y + grid k)).1‖| ≤ _
    rw [hr.per (mem_univ _) y k, h.base.per (mem_univ _) y k]
    exact hg.le
  · refine ⟨h.reg.mono (fun hr => hr.cd (mem_univ _) x), ?_⟩
    exact jnorm_deck hd (h.reg.mono fun hr _ => hr.per (mem_univ _)) e hq

lemma limited [SignRegionAPI] : WC.Limited .base (Slab P) 200000 w where
  jet ht x := (h.compact_est ht x).2
  hyp ht :=
    (h.base.limited isCompact_Icc (subset_univ _) _).hyp_near ht
      (h.reg.mono fun hr => (hr.hyp (mem_univ _)).choose_spec.symm)
      (h.reg.mono fun hr => (hr.hyp (mem_univ _)).choose_spec.time)
      (fun x => (h.compact_est ht x).1)

end Nearby

/-! ## Spatial masks -/

structure Dye (χ : V 3 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ χ
  per : TPer χ

structure Blank (χ : V 3 → ℝ) : Prop extends Dye χ where
  clear (x) : x ∈ disk → χ x = 0

structure Target (χ : V 3 → ℝ) : Prop extends Blank χ where
  nonneg (x) : 0 ≤ χ x
  detects (z : Ph) : z.2 ≠ 0 → χ z.1 = 0 → He.sky z ∈ He.inflate disk

lemma target_exists : ∃ χ, Target χ := by
  obtain ⟨f,hs,hc,hb⟩ := IsOpen.exists_contDiff_support_eq (n := ⊤)
    (He.compact_inflate compact_disk).isClosed.isOpen_compl
  have hf y : f y = 0 ↔ y ∈ He.inflate disk := by
    rw [← not_not (a := f y = 0), ← Ne.eq_def (a := f y), ← Function.mem_support,hs,notMem_compl_iff]
  refine ⟨fun x => f (He.sky (x,1)),
    ⟨⟨?_,?_⟩, fun x hx => (hf _).mpr (He.sky_mem_inflate one_ne_zero hx)⟩,
    fun x => (hb ⟨_,rfl⟩).1, ?_⟩
  · refine hc.comp (contDiff_iff_contDiffAt.mpr fun x => ?_)
    exact (He.contDiffAt_sky (z := (x,1)) one_ne_zero).comp (f := fun y => (y,1)) x
      (contDiffAt_id.prodMk contDiffAt_const)
  · intro x k
    exact congrArg f (He.sky_deck (x,1) k)
  · intro z hz he
    obtain ⟨-,hh⟩ := He.sky_mem_inflate_iff.mp ((hf _).mp he)
    exact He.sky_mem_inflate_iff.mpr ⟨hz,hh⟩

open SmoothBranching.He (wall)

variable [DecidableEq I]

lemma wall_eq (χ : V 3 → ℝ) : (wall χ : Op3 I I) = vmulOp (fun x => χ x • 1) := by
  refine entry_ext fun i j => ?_
  rw [entry_vmulOp]
  have e : entry (wall χ) i j = unit j i • mulOp (fun x => χ x) := by
    apply LinearMap.ext
    intro v
    change mulOp _ (pr i ((inj j) v)) = unit j i • mulOp _ v
    rw [pr_inj,map_smul]
  rw [e, unit_apply]
  simp only [Matrix.smul_apply,Matrix.one_apply]
  split
  · simp
  · simp only [smul_zero,zero_smul]; exact (map_zero mulOp).symm

namespace Dye

variable {χ ψ : V 3 → ℝ} (h : Dye χ)
include h

lemma powers (n : ℕ) : Dye (χ^n) :=
  ⟨h.cd.pow _,fun x k => by simp [h.per x k]⟩

lemma pen_cd : ContDiff ℝ ∞ (fun x => χ x • (1 : Matrix I I ℂ)) :=
  h.cd.smul contDiff_const

lemma paint [SignSymbolAPI] : Paint χ (wall (I := I) χ) := by
  unfold Paint
  simp only [wall_eq, Complex.coe_smul]
  refine quant_vmulOp (f := fun x => χ x • (1 : Matrix I I ℂ)) (fun t => ?_) (99/100)
  obtain ⟨c,hc⟩ := tor_smooth_iff.mp ⟨fun x k => by rw [h.per x k], h.pen_cd (I := I)⟩ t
  exact ⟨_,.of_forall hc,Budget.base.of_bound (.const _)⟩

end Dye

lemma wall_one : (wall 1 : Op3 I I) = 1 := by
  simp [wall_eq,vmulOp_const]
  exact mmulOp_one

lemma wall_sub (χ ψ) : (wall (χ - ψ) : Op3 I I) = wall χ - wall ψ := by
  simp only [wall_eq,Pi.sub_apply,sub_smul,← map_sub]; rfl

namespace Dye

variable [SignSymbolAPI] [QuantAPI] {χ ψ : V 3 → ℝ} (h : Dye χ)
  {x : FSeq 3 I} {l : ℝ}
include h

lemma maps (l) : Maps (vsob l) (vsob l) (wall (I := I) χ) := h.paint.stable _

lemma wall_mul (g : Dye ψ) (hx : Fits (vsob l) x) :
    wall (χ * ψ) x = wall χ (wall ψ x) := by
  have k := (h.maps (I := I) l).comp (g.maps l)
  rw [wall_eq,wall_eq] at k
  rw [wall_eq,wall_eq,wall_eq,k.vmulOp_comp
    (matLp h.pen_cd.continuous _) (matLp g.pen_cd.continuous _) hx]
  simp only [smul_mul_assoc,one_mul,smul_smul,Pi.mul_apply]

lemma wall_pow (hx : Fits (vsob l) x) (n : ℕ) : wall (χ^n) x = ((wall χ)^n) x := by
  induction n with
  | zero => rw [pow_zero,pow_zero,wall_one]
  | succ n ih =>
    rw [pow_succ',h.wall_mul (h.powers n) hx, ih, pow_succ']
    rfl

lemma wall_adj (hx : Fits (vsob l) x) :
    adj (wall χ) x = wall χ x := by
  have m := h.maps (I := I) (-l)
  rw [vsob_neg,wall_eq] at m
  rw [wall_eq,m.adj_vmulOp (by rwa [inv_inv])]
  simp

end Dye

lemma Safe.fence [SignSymbolAPI] [QuantAPI] {x : FSeq 3 I} (h : Safe Blank x) {l}
    (hx : Fits (vsob l) x) {U} (ho : IsOpen U) (hs : He.inflate disk ⊆ U) (r : ℝ) :
    ∃ χ, He.Fence U χ ∧ Fits (vsob r) (x - adj (wall χ) x) := by
  obtain ⟨n,k⟩ := h.exterior r
  obtain ⟨ψ,g,hg⟩ := He.exists_fence_inflate (He.compact_inflate compact_disk).isClosed ho hs
  let ν := 1 - ψ
  have f : Blank ν :=
    ⟨⟨contDiff_const.sub g.smooth, fun x y => by simp [ν,g.per x y]⟩,
     fun x hx => sub_eq_zero.mpr (subset_of_mem_nhdsSet hg hx).symm⟩
  have h0 x : 0 ≤ ν x := sub_nonneg.mpr (g.le x)
  have h1 x : ν x ≤ 1 := sub_le_self _ (g.nonneg x)
  let χ := 1 - ν^n
  have d := f.toDye.powers n
  have dχ : Dye χ :=
    ⟨contDiff_const.sub d.cd, fun x y => by simp only [χ,Pi.sub_apply,Pi.one_apply,d.per x y]⟩
  refine ⟨χ,⟨dχ.cd,dχ.per,fun x => sub_nonneg.mpr (pow_le_one₀ (h0 x) (h1 x)),
    fun x => sub_le_self _ (pow_nonneg (h0 x) _),?_⟩,?_⟩
  · intro z hz e
    exact g.mem hz fun he => e (by simp [χ,ν,he])
  · rw [dχ.wall_adj hx, wall_sub, wall_one, LinearMap.sub_apply,Module.End.one_apply,
      sub_sub_cancel,f.toDye.wall_pow hx]
    exact k ν f _ f.toDye.paint

/-- Seam data killed by exterior masks. -/
def Sealed (x : Data I) : Prop :=
  ∀ χ, Blank χ → adj (twice (wall χ)) x = 0

lemma Sealed.covered [SignSymbolAPI] {x : Data I} (h : Sealed x) :
    Covered Blank x :=
  fun χ hb => ⟨_,hb.toDye.paint,h χ hb⟩

lemma Dye.path {χ} (h : Dye χ) : HClass 120000 0 (fun z : Ph => χ z.1) where
  cd _ := (h.cd.of_le (by decide)).contDiffAt.comp _ contDiffAt_fst
  deck _ := h.per _
  dil _ _ _ := by rw [Real.rpow_zero,one_smul]; rfl

/-! ## Rough dual estimate -/

namespace Venue.Valid

variable [TurnAPI] [SignChoice] [SignStaticAPI] [SignAPI] [QuantAPI] [EgAPI]
variable {v : Venue} (h : v.Valid) {j k : ℝ} {c : ParaCfg 3}
include h

lemma ward {w : Hy (Medium Idx)} (hw : Nearby v.w w)
    (studio : Ev (Studio v.P w c)) (hj : j ∈ v.rough)
    {χ} (g : Target χ) {z : Hy ℂ} (hz : Ev (‖z‖ = 1)) :
    Ward j (defect (lap v.P w c) z) (adj (twice (wall χ))) :=
  Room.ward_of_test ⟨studio,hw.limited⟩ g.toDye.paint hz
    (h.signal hj g.toDye.path g.nonneg g.detects hw)

lemma restore (studio : Studio v.P v.w c) (hk : k ∈ v.rough)
    {z : ℂ} (hz : ‖z‖ = 1) {x : Data Idx} (hs : Sealed x)
    (hd : Fits (D k) (defect (lap v.P v.w c) z x))
    (hx : Fits (D (v.S - 29/100)) x) : Fits (D k) x := by
  obtain ⟨χ,g⟩ := target_exists
  exact Ward.restore hk.2 (fun _ => maps_defect (studio.lap_maps _) z)
    (fun _ => (maps_twice g.toDye.paint.stable _).adj)
    (fun _ hj => h.ward (Nearby.self studio.region) (.of_forall studio)
      ⟨hk.1.trans hj.1, hj.2⟩ g (.of_forall hz))
    hx hd (hs χ g.toBlank)

lemma price {w : Hy (Medium Idx)} (hw : Nearby v.w w)
    (studio : Ev (Studio v.P w c)) (hj : j ∈ v.rough)
    {z : Hy ℂ} (hz : Ev (‖z‖ = 1)) {x : Hy (Data Idx)} (hs : Ev (Sealed x))
    (hd : Big (D j) (defect (lap v.P w c) z x)) (hk : j+1 ≤ k) (hl : Big (D k) x)
    (hx : Ev (Fits (D j) x)) : Big (D j) x := by
  obtain ⟨χ,g⟩ := target_exists
  exact (h.ward hw studio hj g hz).price hx hk hd
    (hs.mono fun h => h χ g.toBlank) hl

end Venue.Valid
end

/-! ## Wiring the conormal system -/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Packet

open SmoothBranching.Micro Branching.Gear SmoothBranching.Gear SmoothBranching.Ultra Filter Set Matrix
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def phaseLin (I : Type) [Fintype I] [DecidableEq I] : ℝ →L[ℝ] Matrix I I ℂ :=
  ContinuousLinearMap.toSpanSingleton ℝ ((-Complex.I) • 1)

lemma phaseLin_apply (x) : phaseLin I x = (-Complex.I * (x:ℂ)) • 1 := by
  change x • ((-Complex.I) • (1 : Matrix I I ℂ)) = _
  rw [smul_comm,← Complex.coe_smul,smul_smul]

variable {d : ℝ} {a : Axis} {u : Generators} {v : Venue} {σ : Bool}
  {b : ℝ → MSym 3 I I} {g : Fam I I}

lemma osc_path {k : ℕ} {p : ℝ → Ph → ℝ} (hp : HPath univ k d p) :
    HPath univ k d (fun t => oscSym (I := I) (p t)) := by
  simpa only [phaseLin_apply] using! hp.map (phaseLin I)

structure Station (v : Venue) (σ : Bool) (b : ℝ → MSym 3 I I) (g : Fam I I) : Prop where
  cont : EntryContinuousOn (Slab v.P) g
  gen (t : Hy ℝ) (ht : Ev (t ∈ Slab v.P)) :
    SingleGen .base (ham v.w σ t) (turn σ b t) (g t) true

lemma Station.quant (h : Station v σ b g) :
    Packet.Q v.P 1 (198/100) (fun t => genSym (ham v.w σ t) (turn σ b t)) g :=
  ⟨h.cont,fun t ht => (h.gen t ht).quant⟩

lemma station [QuantAPI] (σ) (hv : v.Valid) {k} (hb : HPath univ k 0 b)
    (hk : 10000 ≤ k := by decide) : ∃ g, Station v σ b g := by
  have hp := hv.rotates.region.path_p σ
  have h := (turn_path hb σ).of_le hk
  have hq := (emit_Q (P := v.P) (osc_path (I := I) hp)).gain (198/100)
  have hl := (emit_Q (P := v.P) h).gain (198/100)
  exact ⟨_,hq.cont.add hl.cont,fun t ht => ⟨(slab_grade hp ht).jet.of_le (by decide),
    (slab_grade h ht).jet.of_le (by decide), (hq.op t ht).add (hl.op t ht).order⟩⟩

namespace Generators
open SmoothBranching.Stab.Packet.Generators

def hang (I : Type) [Fintype I] [DecidableEq I] :
    (Fin 4 → ℝ) →L[ℝ] Matrix (Fin 4 × I) I ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => of fun p j => x p.1 • (1 : Matrix I I ℂ) p.2 j
    map_add' := fun x y => by ext; simp [add_smul]
    map_smul' := fun x y => by ext; simp [mul_assoc]
  }

lemma hang_apply (x) (i : Fin 4) (j k : I) :
    hang I x (i,j) k = x i * (1 : Matrix I I ℂ) j k := rfl

lemma intertwine (x y : Fin 4 → ℝ) (M N)
    (h : ∀ i, (y i : ℂ) = ∑ j, M i j * (x j : ℂ)) :
    hang I y + hang I x * N = couple M N * hang I x := by
  ext ⟨i,j⟩ k
  simp only [Matrix.add_apply,mul_apply,Fintype.sum_prod_type,couple_apply,hang_apply,h]
  simp only [add_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by simp [one_apply]
  · simp [one_apply,mul_comm]

def rack (u : Generators) (I : Type) [Fintype I] [DecidableEq I] t z :=
  hang I (fun i => u.A i t z)

def wire (u : Generators) (σ : Bool) : Rig where
  D I := emit (turn σ (u.rack I))
  D' I := emit (hTime (turn σ (u.rack I)))
  a i t z := u.A i t (rot σ z)

def augment (u : Generators) (b : ℝ → MSym 3 I I) t z :=
  couple (u.C t z) (b t z)

namespace Good
open SmoothBranching.Stab.Packet.Generators.Good

variable (h : u.Good a)
include h

lemma rack_path (σ) : HPath univ 110000 1 (turn σ (u.rack I)) :=
  turn_path ((pack_path h.path).map (hang I)) σ

lemma rack_period (σ) : Function.Periodic (turn σ (u.rack I)) a.P := by
  intro t
  funext z
  simp only [turn,rack,h.period _ t]

lemma valid [QuantAPI] (σ) : (u.wire σ).Valid a.P where
  family _ := (emit_Q (h.rack_path σ)).psi
  derivative _ := (emit_Q ((h.rack_path σ).hTime uniqueDiffOn_univ)).psi.family
  dt _ := emit_deriv (h.rack_path σ)
  seam _ := congrArg requant (h.rack_period σ).eq
  scalar i I _ _ := by
    have hc := (Q.bpr i).comp ((emit_Q (P := a.P) (h.rack_path (I := I) σ)).gain _)
    rw [zero_add] at hc
    refine hc.congr fun t _ z _ => ?_
    ext j k
    rw [row_mul]
    exact hang_apply ..

lemma rack_time (t z) (hz : z.2 ≠ 0) :
    hTime (u.rack I) t z = hang I (fun i => hTime (u.A i) t z) :=
  ((hang I).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr fun i => (h.path i).deriv (by decide) (mem_univ _) hz)).deriv

lemma rack_ham (t z) (hz : z.2 ≠ 0) :
    hamApply (a.p t) (u.rack I t) z = hang I (fun i => hamApply (a.p t) (u.A i t) z) :=
  DFunLike.congr_fun ((hang I).hasFDerivAt.comp z
    (hasFDerivAt_pi.mpr fun i =>
      (((h.path i).slice (mem_univ _)).cd hz).differentiableAt
        (by decide) |>.hasFDerivAt)).fderiv _

omit h in
lemma rack_inter (h : u.Good v.a) (σ) (b : ℝ → MSym 3 I I) (t z) (hz : z.2 ≠ 0) :
    hTime (turn σ (u.rack I)) t z + hamInter (ham v.w σ t) (turn σ b t)
      (turn σ (u.augment b) t) (turn σ (u.rack I) t) z = 0 := by
  have he : hTime (turn σ (u.rack I)) t z = _ := h.rack_time t _ (rot_ne σ hz)
  rw [hamInter, v.apply_turn, he]
  rw [show v.p = v.a.p from rfl, h.rack_ham t _ (rot_ne σ hz)]
  rw [← add_sub_assoc,sub_eq_zero,← add_assoc,← map_add]
  exact intertwine _ _ _ _ (h.advect _ _ (rot_ne σ hz))

variable [QuantAPI]

omit h in
lemma defect [SingleGenAPI] (h : u.Good v.a) (hg : Station v σ b g)
    {g'} (hg' : Station v σ (u.augment b) g') :
    Psi v.P (2/100) (fun t => (u.wire σ).D' I t + interFlux (g t) (g' t) ((u.wire σ).D I t)) := by
  have hr := h.rack_path (I := I) σ
  have hq := (emit_Q (P := v.P) hr).gain (198/100)
  have hd := (emit_Q (P := v.P) (hr.hTime uniqueDiffOn_univ)).gain (98/100)
  have hi : Packet.Q v.P 1 (98/100) (fun t => hamInter (ham v.w σ t) (turn σ b t)
      (turn σ (u.augment b) t) (turn σ (u.rack I) t))
      (fun t => interFlux (g t) (g' t) ((u.wire σ).D I t)) :=
    ⟨(hq.psi.comp hg.quant.psi).cont.sub (hg'.quant.psi.comp hq.psi).cont,
      fun t ht => (hg.gen t ht).inter (hg'.gen t ht) (hq.op t ht)
        ((slab_grade hr ht).jet.of_le (by decide))⟩
  have h0 := (hd.add hi).congr (c := 0) fun t _ => h.rack_inter σ b t
  rw [show (2:ℝ)/100 = 1 - 98/100 by norm_num]
  exact ⟨h0.cont, fun t ht => (h0.op t ht).psZero⟩

end Good
end Generators

lemma turn_turn {E : Type} (σ) (f : ℝ → Ph → E) :
    turn σ (turn σ f) = f :=
  funext fun t => funext fun z => by rw [turn,turn,rot_rot]

namespace Generators.Good
open SmoothBranching.Stab.Packet.Generators SmoothBranching.Stab.Packet.Generators.Good

variable (h : u.Good a)
include h

omit [DecidableEq I] [DecidableEq J] in
lemma split {k : ℕ} (hk : k ≤ 105000) {f : ℝ → MSym 3 I J} (hf : HPath univ (k+1) d f)
    (hz : a.Zero (turn σ f)) :
    ∃ g : Fin 4 → ℝ → MSym 3 I J, (∀ i, HPath univ k (d-1) (g i)) ∧
      (∀ t ∈ Slab a.P, ∀ z, z.2 ≠ 0 → f t z = ∑ i, (u.wire σ).a i t z • g i t z) ∧
      (a.Double (turn σ f) → ∀ i, a.Zero (turn σ (g i))) := by
  obtain ⟨g,hg,he,hd⟩ := h.divide hk (turn_path hf σ) hz
  refine ⟨_,fun i => turn_path (hg i) σ,fun t _ z hn => ?_,fun hh i => by
    rw [turn_turn]; exact hd hh i⟩
  rw [← turn_turn σ f]
  exact (he _ _ (rot_ne σ hn)).trans (Finset.sum_congr rfl fun i _ =>
    (Complex.coe_smul _ _).symm)

variable {y : TV I} {m : ℕ} {l : ℝ}

lemma scalar_path (σ i) :
    HPath univ 110000 1 (fun t z => (u.wire σ).a i t z • (1:Matrix I I ℂ)) := by
  simp only [Generators.wire, Complex.coe_smul]
  exact (turn_path (h.path i) σ).map (ContinuousLinearMap.toSpanSingleton ℝ _)

variable [QuantAPI]

omit [DecidableEq I] [DecidableEq J] in
lemma factor {f : ℝ → MSym 3 I J} (hf : HPath univ 10001 d f) (hz : a.Zero (turn σ f)) :
    (u.wire σ).Factor a.P d f := by
  obtain ⟨g,hg,he,-⟩ := h.split (by decide) hf hz
  exact ⟨_,_,fun i => (emit_Q (hg i)).gain _,he⟩

lemma one (hy : (u.wire σ).CM a.P (m+1) l y)
    {f : ℝ → MSym 3 I J} (hf : HPath univ 10001 d f)
    {A} (hq : Packet.Q a.P d (99/100) f A) (hz : a.Zero (turn σ f)) :
    (u.wire σ).CM a.P m (l-d+97/100) (instant A y) :=
  hy.one (h.valid σ) hq (h.factor hf hz)

lemma two (hy : (u.wire σ).CM a.P (m+2) l y)
    {f : ℝ → MSym 3 I I} (hf : HPath univ 10002 d f)
    {A} (hq : Packet.Q a.P d (198/100) f A) (hz : a.Double (turn σ f)) :
    (u.wire σ).CM a.P m (l-d+194/100) (instant A y) := by
  obtain ⟨g,hg,he,hd⟩ := h.split (by decide) hf hz.1
  exact hy.two (h.valid σ) hq (fun i => emit_Q₂ (h.scalar_path σ i))
    (fun i => emit_Q₂ (hg i)) he (fun i => h.factor (hg i) (hd hz i))

end Generators.Good
end

/-! ## Cooling the stack -/

open scoped SmoothBranching.RealArith
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Packet

open SmoothBranching.Micro Branching.Gear SmoothBranching.Gear SmoothBranching.Ultra Filter Set Matrix
open scoped Matrix.Norms.Elementwise Topology ContDiff Kronecker
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] [DecidableEq I]
variable {b : ℝ → MSym 3 I I} {g : Fam I I}
  {u : Generators} {v : Venue} {σ : Bool}

namespace Venue

def primal (v : Venue) (b : ℝ → MSym 3 I I) (j t) :=
  sobShift j (v.p t) (dual ∘ b t)

structure Chilled (v : Venue) (n : ℕ) (b : ℝ → MSym 3 I I) : Prop where
  path : HPath univ 100000 0 b
  growth {z q} : z ∈ v.a.fixed → Loop v.P v.g z q → ∀ j,
    Growth v.P (halfRate (j+v.S) q + n * ((2/1000) * v.κ))
      (rayAmp v.p (v.primal b j) 0 z v.P)

variable {n : ℕ} {z : Ph} {q : ℝ}

lemma Chilled.path_primal (hc : v.Chilled n b) (h : v.Valid) (j) :
    HPath univ 100000 0 (v.primal b j) :=
  (h.ham.path.of_le (by decide)).sobShift (dual_path hc.path) j

namespace Valid

variable (h : v.Valid) [TurnAPI]
include h

lemma start : v.Chilled 0 (v.ld v.S) where
  path := (h.pathd v.S).of_le (by decide)
  growth _ hl j := by
    have eq : v.primal (v.ld v.S) j = v.l (j + v.S) := by
      funext t
      rw [primal,show dual ∘ v.ld v.S t = v.l v.S t from by funext z; simp [dual,ld]]
      exact (WC.rate_add ..).symm
    rw [eq,Nat.cast_zero,zero_mul,add_zero]
    exact h.power_growth hl _

lemma scales (hl : Loop v.P v.g z q) :
    ∃ c, 0 < c ∧ dilPhase c (ray v.p 0 z v.P) = z := by
  obtain ⟨c,hc,he⟩ := Bichar.exists_rescale (ray v.p 0 z v.P)
  refine ⟨_,hc,he.symm.trans ?_⟩
  simpa only [step,seat,time_one] using h.loop_step hl 1

lemma coupling_growth (hu : u.Good v.a) (hz : z ∈ v.a.fixed) (hl : Loop v.P v.g z q) :
    Growth v.P ((2/1000)*v.κ) (rayAmp v.p (fun t => dual ∘ u.C t) 0 z v.P) := by
  have hp := h.ham.of_le (j := 105000) (by decide) (by decide)
  have hn := nz (h.loop_hull hl)
  have hd : rayAmp v.p (fun t => dual ∘ u.C t) 0 z v.P = _ :=
    hp.amp_dual hu.coupling (mem_univ _) hn (mem_univ _)
  obtain ⟨_,hc,he⟩ := h.scales hl
  rw [hd,← hp.amp_dil hu.coupling (mem_univ _)
    (hp.ray_ne (mem_univ _) hn (mem_univ _)) (mem_univ _) hc,he]
  apply Growth.conjTranspose
  rw [show (2:ℝ)/1000=0.002 by norm_num]
  exact hu.growth z hz

lemma augment (hu : u.Good v.a) (hc : v.Chilled n b) :
    v.Chilled (n+1) (u.augment b) where
  path := by
    refine (hu.coupling.of_le (by decide)).op hc.path couple ?_ (by simp)
    let L : (Matrix (Fin 4) (Fin 4) ℂ × Matrix I I ℂ) →ₗ[ℝ]
        Matrix (Fin 4 × I) (Fin 4 × I) ℂ :=
      { toFun := Function.uncurry couple
        map_add' := fun x y => by
          simp only [Function.uncurry,couple,Prod.fst_add,Prod.snd_add,
            add_kronecker,kronecker_add]
          exact add_add_add_comm ..
        map_smul' := fun r x => by
          simp [Function.uncurry,couple,smul_kronecker,kronecker_smul,smul_add] }
    exact L.toContinuousLinearMap.contDiff
  growth {z q} hz hl j := by
    have eq : v.primal (u.augment b) j = fun t z =>
        couple (dual (u.C t z)) (v.primal b j t z) := by
      funext t z
      simp only [primal,sobShift_eq, Function.comp_apply, Generators.augment, dual_couple,
        couple_add_diag]
    have kn := nz (h.loop_hull hl)
    have c₁ := (h.ham.of_le (by decide) (by decide)).cont_along (dual_path hu.coupling)
      (mem_univ 0) kn
    have c₂ := (h.ham.of_le (by decide) (by decide)).cont_along (hc.path_primal h j)
      (mem_univ 0) kn
    rw [eq,rayAmp,ampCouple (continuousOn_univ.mp c₁) (continuousOn_univ.mp c₂),
      Nat.cast_succ,add_mul,one_mul,← add_assoc,add_comm _ ((2/1000)*v.κ)]
    exact (h.coupling_growth hu hz hl).tensor (hc.growth hz hl j)

lemma rate (hc : v.Chilled n b) (hz : z ∈ v.a.fixed) (hl : Loop v.P v.g z q) (j)
    {r} (hr : halfRate (j+v.S) q + n * ((2/1000)*v.κ) < r) :
    He.Rate v.P v.p (v.primal b j) r z := by
  obtain ⟨_,hk,he⟩ := h.scales hl
  exact ⟨nz (h.loop_hull hl), (He.sky_dil _ hk).symm.trans (congrArg _ he),
    _,hr,hc.growth hz hl j⟩

end Valid

def chill (v : Venue) := -(6/100)*v.κ

structure ReadyHeat [Climate] (v : Venue) : Prop extends v.Valid where
  warm : Warm v.θ v.P v.κ v.a.source v.g v.r
  ok : v.e.OK v.θ v.P v.κ v.a.source v.g v.r

lemma ReadyHeat.channel [Climate] [TurnAPI] [CoolingAPI] (h : ReadyHeat v)
    (hc : v.Chilled n b) (hn : n ≤ 4) {j : ℝ} (hj : -(12/100) ≤ j) :
    ∃ R c a, He.Channel v.P v.p (v.primal b j) (He.inflate disk) R v.a.bridges c v.chill ∧
      He.Aligned v.P v.p v.a.bridges c v.θ.Λ 0 v.p a := by
  have hk : (n:ℝ) ≤ 4 := by exact_mod_cast hn
  have hp {q} (hq : q ∈ poleQ v.κ) :
      halfRate (j+v.S) q + n * ((2/1000)*v.κ) < v.chill := by
    rw [show j+v.S = v.S - -j by ring]
    exact h.range.renewed (by rarith [hj]) hk hq
  refine h.warm.stationary h.ok h.rotates
    (h.toValid.rate hc (.inl (.inl rfl)) h.laws.source_loop _ (hp v.a.kappa_q))
    (h.toValid.rate hc (.inl (.inr rfl)) h.laws.sink_loop _ (hp h.good.sink_q))
    (fun z hz => h.toValid.rate hc (.inr hz) (h.laws.bridge_loop z hz) _ ?_)
  rw [show j+v.S = v.S - -j by ring]
  exact (h.range.renewed_bridge _ hk).trans (by norm_num)

end Venue

lemma Venue.Valid.positive (h : v.Valid) : 0 < v.P :=
  zero_lt_one.trans_le h.zephyr.one

namespace Station

variable [EgAPI] (hg : Station v σ b g)
include hg

lemma duality : Station v σ (fun t => dual ∘ b t) (negAdj g) :=
  ⟨(cont_adj hg.cont).neg,fun t ht => (hg.gen t ht).dual⟩

lemma flat (h : v.Valid) : Flat v.P g :=
  ⟨h.positive,.of_forall hg.cont,fun t ht => (hg.gen t ht).skew⟩

lemma sign (h : v.Valid) (j) :
    He.OneSign v.P v.p (v.primal b j) σ j (negAdj g) := by
  refine ⟨fun {t} ht => ?_, .of_forall hg.duality.cont, (hg.duality.flat h).all_wp⟩
  have hi := hg.duality.gen t ht
  rw [show ham v.w σ = fun s z => pol σ * v.p s (rot σ z) from
    funext fun _ => funext (v.ham_turn σ _)] at hi
  have hi := hi.shift j
  have he (s : ℝ) : (fun z => v.primal b j s (He.turn σ z)) =
      sobShift j (fun z => pol σ * v.p s (rot σ z)) (turn σ (fun t => dual ∘ b t) s) :=
    (funext (sobShift_pol σ (v.p s) (dual ∘ b s) j)).symm
  rw [show (fun [UIdx] z => v.primal b j t (He.turn σ z)) =
    (fun [UIdx] => sobShift j (fun z => pol σ * v.p t (rot σ z)) (turn σ (fun s => dual ∘ b s) t))
    from funext fun _ => he _]
  exact ⟨hi.jp,hi.jl,hi.quant.nonneg,fun e _ => hi.quant.approx e (.inl rfl)⟩

end Station

/-! Getting honest high-pass powers from the infinite-cutoff estimate. -/

lemma high_real : ∃ x : Hy ℝ, (1 ≺[Budget.base] x) ∧ Ev (0 < x) := by
  obtain ⟨x,h⟩ := sat (fun n (x : ℝ) => (n : ℝ) < x)
    (fun n => .of_forall ⟨n+1,fun k hk => (Nat.cast_le.mpr hk).trans_lt (lt_add_one _)⟩)
  refine ⟨x,Budget.strict_base.mpr fun hb => ?_,by simpa using h 0⟩
  obtain ⟨c,hc⟩ := bound_one_iff.mp hb
  obtain ⟨n,hn⟩ := exists_nat_gt c
  exact ev_const.mp (filter_all _ => hn.not_ge ((¡(h n)).le.trans
    ((le_abs_self x).trans (¡hc))))

omit [Fintype I] [DecidableEq I] in
lemma powers {P r j : ℝ} (hp : 0 < P) (hr : r < 0) {T : Hy (Op3 I I)}
    (h : He.Growth .base P r (vsob j) (vsob (j-1/100)) T) :
    Ev (PowSum j (j-1/100) T) := by
  obtain ⟨C,-,hk⟩ := h
  have hs := summable_geometric_of_lt_one (Real.exp_pos (r*P)).le
    (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hr hp))
  filter_upwards [hk] with _ hk
  refine ⟨_,hs.mul_left C, fun n => ?_⟩
  rw [← Real.exp_nat_mul,mul_left_comm]
  exact hk n

section
omit [Fintype I] [DecidableEq I]

open SmoothBranching.He (FHP)
open SmoothBranching.He.Damp (hp)

lemma fhp_diag (x) : (FHP x : Op3 I I) = diagOp (fun p => hp x (freq p.1)) := rfl

lemma fhp_stable (x) : Stable (FHP x : Op3 I I) := by
  rw [fhp_diag]
  intro k
  refine (bd_diagOp zero_le_one fun p => ?_).maps
  rw [Complex.norm_real,Real.norm_of_nonneg (He.hp_bounds ..).1,one_mul]
  exact mul_le_of_le_one_right (Wt.pos ..).le (He.hp_bounds ..).2

lemma fhp_restore {x l} (hx : 0 < x) (hl : 0 ≤ l) :
    Maps (vsob (-1)) (vsob l) (LinearMap.id - adj (FHP x : Op3 I I)) := by
  rw [fhp_diag,adj_diagOp]
  rw [show LinearMap.id - diagOp _ = (diagOp (fun p => ↑(1 - hp x (freq p.1) : ℝ)) : Op3 I I) from
    LinearMap.ext fun _ => funext fun i => by simp [diagOp_apply,sub_mul]]
  have hp : 0 ≤ (2*x) ^ (l+1) := by positivity
  refine (bd_diagOp hp fun p => ?_).maps
  rcases le_total (2*x) (brk (freq p.1)) with hi|hi
  · rw [He.hp_high _ hx hi, sub_self,Complex.ofReal_zero,norm_zero,mul_zero]
    exact mul_nonneg hp (Wt.pos ..).le
  · rw [Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (He.hp_bounds ..).2)]
    apply (mul_le_of_le_one_right (Wt.pos ..).le (sub_le_self _ (He.hp_bounds ..).1)).trans
    rw [vsob_apply,vsob_apply,sob_apply,sob_apply,Real.rpow_neg_one,← div_eq_mul_inv,
      le_div_iff₀ (brk_pos _),← Real.rpow_add_one (brk_pos _).ne']
    exact Real.rpow_le_rpow (brk_pos _).le hi (by positivity)

end

namespace Venue

variable [Climate] [TurnAPI] [CoolingAPI] [EgAPI] [He.ExtraAPI]
  (h : ReadyHeat v) {n : ℕ}

open SmoothBranching.He (Fence inflate wall FHP)

include h in
lemma ReadyHeat.mask (hc : v.Chilled n b) (hn : n ≤ 4) (hg : Station v σ b g)
    {j} (hj : -(12/100) ≤ j) {x : Hy ℝ} (hx : Ev (0 < x)) (hk : 1 ≺[Budget.base] x) :
    ∃ U, IsOpen U ∧ inflate disk ⊆ U ∧
      ∀ {χ}, Fence U χ → Ev (Masked v.P (negAdj g) (wall χ) (FHP x) j) := by
  have hp : -2 ≤ v.chill := by unfold chill; rarith [h.range.small]
  have hq : v.chill < 0 := mul_neg_of_neg_of_pos (by norm_num) h.range.pos
  obtain ⟨_,_,_,hc',ha⟩ := h.channel hc hn hj
  obtain ⟨U,ho,hs,he⟩ := He.ExtraAPI.renew_sign h.zephyr.one (subset_univ _)
    (h.toValid.ham.of_le (by decide) (by decide)) (hc.path_primal h.toValid _)
    hp (left_mem_Icc.mpr (by norm_num)) (by rw [sub_zero]; exact hc') ha
  refine ⟨_,ho,hs, fun hf => powers h.toValid.positive hq ?_⟩
  rw [show (1:ℝ)/100=0.01 by norm_num]
  exact he (hg.sign h.toValid _) hf (.inr ⟨by simp,_,hk,hx.mono fun hh => ⟨hh,rfl⟩⟩)

def chain (v : Venue) (u : Generators) (σ : Bool) : Chain where
  rig := u.wire σ
  P := v.P
  use n g := ∃ b, v.Chilled n b ∧ Station v σ b g
  allowed := Safe Blank

variable [QuantAPI] [SignSymbolAPI]

lemma ReadyHeat.works (h : ReadyHeat v) (hu : u.Good v.a) (σ) :
    (v.chain u σ).Works where
  valid := hu.valid σ
  allowed_step _ hx :=
    Safe.apply hx (((hu.valid σ).family _).op v.P (.of_forall
      (right_mem_Icc.mpr h.toValid.positive.le)))
  orders _ hc := hc.choose_spec.2.quant.psi.family.orders
  extend _ he := by
    obtain ⟨_,hc,hg⟩ := he
    have hc' := h.toValid.augment hu hc
    obtain ⟨_,hg'⟩ := station σ h.toValid hc'.path
    exact ⟨_,⟨_,hc',hg'⟩,hu.defect hg hg'⟩
  base {I} _ _ {n g l y f} _ hn hg hl hz he hy hf hs hj := by
    obtain ⟨_,hc,hg⟩ := hg
    obtain ⟨x,hk,hx⟩ := high_real
    obtain ⟨U₁,ho₁,hs₁,h₁⟩ := h.mask hc hn hg (j := 2) (by norm_num) hx hk
    obtain ⟨U₂,ho₂,hs₂,h₂⟩ := h.mask hc hn hg (neg_le_neg hl.2) hx hk
    obtain ⟨χ,m,hm⟩ := Safe.fence hs
      (hy.fits (right_mem_Icc.mpr h.toValid.positive.le))
      (ho₁.inter ho₂) (subset_inter hs₁ hs₂) (l+1/100)
    have p : Fence U₁ χ := {m with mem := fun hz he => (m.mem hz he).1}
    have q : Fence U₂ χ := {m with mem := fun hz he => (m.mem hz he).2}
    obtain ⟨i,hx,hp,hq⟩ := (hx.and ((h₁ p).and (h₂ q))).exists
    exact renew he hg.quant.psi.family.orders (hg.flat h.toValid).regular
      (hg.duality.flat h.toValid).regular hy hl.1 hf hz hj
      (Dye.maps ⟨m.smooth,m.per⟩) (fhp_stable (@x i)) hm
      (fhp_restore hx (by rarith [hl.1])) hp hq

end Venue

/-- One sign of the adjoint orbit after conormal propagation.
The seam defect is raised to level 8; the path itself is at
level 0.12 with four conormal slots. -/
structure Transmission (v : Venue) (u : Generators) (ζ : ℂ)
    (σ : Bool) (y : TV (Fin 10)) : Prop where
  cm : (u.wire σ).CM v.P 4 (12/100) y
  law : ∃ g f, Station v σ (v.ld v.S) g ∧ Packet.Reg v.P 8 f ∧ Eqn v.P g y f
  jump : Fits (vsob 8) (y v.P - ζ • y 0)

variable [SignChoice] [SignStaticAPI] [SignAPI] [QuantAPI] [EgAPI]
variable [Climate] [TurnAPI] [CoolingAPI] [He.ExtraAPI]

lemma MonoWave.transmission (h : v.ReadyHeat) {c : ParaCfg 3} (hs : Studio v.P v.w c)
    (hu : u.Good v.a) {ζ : ℂ} (hz : ‖ζ‖ = 1)
    {y} (m : MonoWave v.P v.w v.S σ Blank ζ y) :
    Transmission v u ζ σ y := by
  obtain ⟨f,hf,he⟩ := m.force
  have hg : Station v σ (v.ld v.S) (negAdj (Packet.principal v.w v.S σ)) := by
    refine ⟨(hs.principal_family _ _).neg_adj.cont, fun t ht => ?_⟩
    rw [show turn σ (v.ld v.S) = dualRate v.w v.S σ from
      funext fun _ => funext fun _ => (v.dual_turn ..).symm]
    exact hs.dual_gen _ _ ht
  refine ⟨?_,⟨_,_,hg,hf,he⟩,m.jump⟩
  exact Chain.propagate (n := 0) (m := 4) (l := 12/100) (h.works hu σ) hs.pos.le
    (by decide) ⟨_,h.toValid.start,hg⟩ (by norm_num) le_rfl hz he
    (m.reg.mono (by norm_num)) (Rig.cm_of_reg (hu.valid σ) (hf.mono (by norm_num)))
    m.safe (m.jump.vmono (by norm_num))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet
