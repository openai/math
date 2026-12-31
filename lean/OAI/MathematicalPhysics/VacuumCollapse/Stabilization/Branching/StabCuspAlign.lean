module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.InstantAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWeylRotate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cx
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EqJet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Cond
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Finite jet variables

For the finite-dimensional formulas in the cusp engine. Spatial and
spacetime jets, using partial derivatives. Equalities with `EqJet` and
`Taylor` notation; as the base point moves infinitesimally the velocity
of these variables is given by jets one order higher.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

section
open SmoothBranching

open SmoothBranching.Taylor _root_.Filter
open scoped Topology _root_.ContDiff SmoothBranching.FastInstances

variable {ι E F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k m n : ℕ}

/-- Centered jet data, without factorials. -/
abbrev Jar (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) (E : Type*) :=
  through ι n → E

def jar (n : ℕ) (f : (ι → ℝ) → E) (x : ι → ℝ) : Jar ι n E :=
  fun s => pds s.val.toList f x

namespace Jar

variable {x : ι → ℝ} {f g : (ι → ℝ) → E}

def read : Jar ι n E →L[ℝ] E := ContinuousLinearMap.proj ⟨0, by simp⟩

@[simp] theorem read_jar : read (jar n f x) = f x := by
  simp [read, jar]

theorem jar_eq_pack : jar n f x = pack _ (fun y => f (x + y)) := by
  funext s
  simp [jar, pack, coeff, pds_translate]

theorem jar_zero_eq_pack : jar n f 0 = pack _ f := by
  rw [jar_eq_pack]
  simp

private theorem len (s : through ι n) : s.val.toList.length ≤ n :=
  by simpa using mem_through.mp s.property

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EqJet.jar_eq (h : EqJet n f g x) : jar n f x = jar n g x :=
  funext fun s => h.pds_eq (len s)

theorem eqJet_iff (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    EqJet n f g x ↔ jar n f x = jar n g x := by
  refine ⟨EqJet.jar_eq, fun he => ?_⟩
  rw [jar_eq_pack, jar_eq_pack] at he
  exact .of_center (.of_coeff_eq
    (EqJet.refl hf).center.left (EqJet.refl hg).center.left
    fun s hs => congrFun he ⟨s, mem_through.mpr hs⟩)

theorem jar_congr (he : f =ᶠ[𝓝 x] g) : jar n f x = jar n g x :=
  funext fun _ => he.pds_eq

theorem jar_add (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    jar n (fun y => f y + g y) x = jar n f x + jar n g x :=
  funext fun s => pds_fun_add (hf.of_le (by exact_mod_cast len s)) (hg.of_le (by exact_mod_cast len s))

theorem jar_smul (c : ℝ) :
    jar n (fun y => c • f y) x = c • jar n f x :=
  funext fun _ => pds_fun_const_smul _

@[simp] theorem jar_zero :
    jar n (fun _ => (0 : E)) x = 0 :=
  funext fun _ => pds_zero

theorem jar_shift (a : ι → ℝ) : jar n (fun y => f (a + y)) x = jar n f (a + x) :=
  funext fun _ => congrFun (pds_translate _ a) x

def model (a : Jar ι n E) (x : ι → ℝ) : (ι → ℝ) → E :=
  fun y => unpack a (y - x)

@[simp] theorem jar_model (a : Jar ι n E) : jar n (a.model x) x = a := by
  rw [jar_eq_pack]
  simp [model]

theorem cd_model {k : ℕ∞ω} {p : F} {a : F → Jar ι n E} {x y : F → (ι → ℝ)}
    (ha : ContDiffAt ℝ k a p) (hx : ContDiffAt ℝ k x p)
    (hy : ContDiffAt ℝ k y p) :
    ContDiffAt ℝ k (fun p => (a p).model (x p) (y p)) p := by
  unfold model
  have h := (contDiff_uncurry_unpack (ι := ι) (S := through ι n)).comp_contDiffAt p (ha.prodMk (hy.sub hx))
  exact h

theorem eqJet_model (hf : ContDiffAt ℝ n f x) :
    EqJet n ((jar n f x).model x) f x :=
  (eqJet_iff (cd_model contDiffAt_const contDiffAt_const contDiffAt_id) hf).2 (jar_model _)

/-- Truncation. -/
def low (h : m ≤ n) : Jar ι n E →L[ℝ] Jar ι m E :=
  ContinuousLinearMap.pi fun s => ContinuousLinearMap.proj ⟨s.1, through_mono h s.2⟩

@[simp] theorem low_jar (h : m ≤ n) :
    low h (jar n f x) = jar m f x := rfl

theorem cd (hf : ContDiffAt ℝ (m + n : ℕ) f x) :
    ContDiffAt ℝ m (jar n f) x :=
  contDiffAt_pi.mpr fun s => hf.pds _ (by exact_mod_cast Nat.add_le_add_left (len s) m)

theorem diff (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) :
    DifferentiableAt ℝ (jar n f) x :=
  (cd (m := 1) (by rwa [Nat.add_comm])).differentiableAt (by simp)

def up (i : ι) : Jar ι (n + 1) E →L[ℝ] Jar ι n E :=
  ContinuousLinearMap.pi fun s =>
    ContinuousLinearMap.proj ⟨i ::ₘ s.val, mem_through.mpr (by simpa using mem_through.mp s.property)⟩

theorem pd_jar (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) (i : ι) :
    pd i (jar n f) x = up i (jar (n + 1) f x) := by
  funext s
  rw [← pd_apply (diff hf)]
  change pds (i :: s.val.toList) f x = pds (i ::ₘ s.val).toList f x
  apply pds_perm
  · apply Multiset.coe_eq_coe.mp
    change i ::ₘ (s.val.toList : Multiset ι) = _
    simp
  · exact hf.of_le (by exact_mod_cast Nat.succ_le_succ (len s))

/-- Directional derivative in the basepoint. -/
def step (a : Jar ι (n + 1) E) (v : ι → ℝ) : Jar ι n E :=
  ∑ i, v i • up i a

theorem fd_jar (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) (v : ι → ℝ) :
    fderiv ℝ (jar n f) x v = step (jar (n + 1) f x) v := by
  simp [fderiv_apply_eq_sum_pd, pd_jar hf, step]

theorem cd_step {k : ℕ∞ω} {p : F} {a : F → Jar ι (n + 1) E} {v : F → (ι → ℝ)}
    (ha : ContDiffAt ℝ k a p) (hv : ContDiffAt ℝ k v p) :
    ContDiffAt ℝ k (fun p => (a p).step (v p)) p := by
  unfold step
  exact .sum fun i _ => (contDiffAt_pi.mp hv i).smul ((up (n := n) (E := E) i).contDiff.comp_contDiffAt _ ha)

theorem hdr (hf : ContDiffAt ℝ (n + 1 : ℕ) f x)
    {g : ℝ → (ι → ℝ)} {t : ℝ} {v : ι → ℝ}
    (hg : HasDerivAt g v t) (he : g t = x) :
    HasDerivAt (fun s => jar n f (g s)) ((jar (n + 1) f x).step v) t := by
  subst x
  rw [← fd_jar hf]
  exact (diff hf).hasFDerivAt.comp_hasDerivAt t hg

/-! Jets with parameters. -/

theorem cd_pds {l : List ι} {f : F → (ι → ℝ) → E} {z : F × (ι → ℝ)} {k : ℕ∞ω}
    (hf : ContDiffAt ℝ (k + l.length) (Function.uncurry f) z) :
    ContDiffAt ℝ k (fun z => pds l (f z.1) z.2) z := by
  induction l generalizing k with
  | nil => rw [List.length_nil, Nat.cast_zero, add_zero] at hf; exact hf
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℕ∞ω), ← add_assoc] at hf
    have h := ih hf
    let g := fun y : F × (ι → ℝ) => pds l (f y.1)
    have hu : ContDiffAt ℝ (k + 1) (Function.uncurry g) (z, z.2) :=
      h.comp (f := fun w => (w.1.1, w.2)) (z, z.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hfd := hu.fderiv (f := g) (contDiffAt_snd (n := k)) le_rfl
    exact hfd.clm_apply contDiffAt_const

theorem cd_param {f : F → (ι → ℝ) → E} {z : F × (ι → ℝ)} {k : ℕ∞ω}
    (hf : ContDiffAt ℝ (k + n) (Function.uncurry f) z) :
    ContDiffAt ℝ k (fun z => jar n (f z.1) z.2) z := by
  rw [contDiffAt_pi]
  intro s
  refine cd_pds (hf.of_le ?_)
  gcongr
  exact len s

end Jar

end

section
namespace Cusp
open SmoothBranching SmoothBranching.Cusp
open _root_.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg _root_.Set _root_.Filter
open SmoothBranching.PDE.Ein (Settings)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-! Local reads. A view for playback, and a lens (of variable order)
for the slot transport. -/

/-- Value read, including rates and slot values. -/
abbrev View (θ : Turf) := Rates × Slots θ × Ten ℝ

variable {θ : Turf}

-- Optional shortcuts for typeclass synthesis (use with FastInstances).

namespace Fast

@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup (Settings) := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ (Settings) := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup (Slots θ) := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ (Slots θ) := inferInstance
@[reducible] scoped instance (priority := 1002) : AddCommGroup (Input θ) := inferInstance
@[reducible] scoped instance (priority := 1002) : Module ℝ (Input θ) := inferInstance
end Fast

open scoped Cusp.Fast SmoothBranching.Weyl.Fast

namespace View

variable (w : View θ)
abbrev r : Rates := w.1
abbrev q : Slots θ := w.2.1
abbrev u : Ten ℝ := w.2.2

abbrev frame : Slot θ.a := w.q.frame

structure Fine : Prop where
  bright : Bright θ w.r
  ok : w.frame.OK
  good : Reduced.Good w.u

structure Well (cut : ℝ) : Prop extends w.Fine where
  pos : 0 < cut
  small : w.frame.X '' Metric.closedBall 0 cut ⊆ Metric.ball 0 0.12

end View

theorem Bright.eventually {r : Rates} (h : Bright θ r) :
    ∀ᶠ r' in 𝓝 r, Bright θ r' := by
  have ha := ((Rates.contDiffAt_s (k := 0) h.valid.κ_pos.ne').continuousAt.sub
    continuousAt_const).abs.eventually (gt_mem_nhds h.near)
  filter_upwards [ha, h.valid.eventually] with r' ha hv
  exact ⟨hv, ha⟩

namespace View

variable {w : View θ} {cut : ℝ}

theorem Fine.eventually (h : w.Fine) : ∀ᶠ w' in 𝓝 w, w'.Fine := by
  have id := continuousAt_id (x := w)
  have hg : ∀ᶠ u in 𝓝 w.u, Reduced.Good u := Reduced.isOpen_good.mem_nhds h.good
  filter_upwards [id.fst.eventually h.bright.eventually, id.snd.fst.fst.eventually h.ok.eventually,
    id.snd.snd.eventually hg] with _ ha hb hc
  exact ⟨ha, hb, hc⟩

theorem Well.eventually (h : w.Well cut) : ∀ᶠ w' in 𝓝 w, w'.Well cut := by
  have hx : ∀ᶠ w' in 𝓝 w, ∀ x ∈ Metric.closedBall 0 cut, w'.frame.X x ∈ Metric.ball 0 0.12 := by
    apply (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    intro y hy
    have hf : ContDiffAt ℝ 0 (fun z : View θ × V 3 => z.1.frame.X z.2) (w, y) :=
      Slot.cd_X contDiffAt_fst.snd.fst.fst contDiffAt_snd
    exact hf.continuousAt (Metric.isOpen_ball.mem_nhds (h.small ⟨y, hy, rfl⟩))
  filter_upwards [h.toFine.eventually, hx] with w' hf hx
  exact ⟨hf, h.pos, Set.image_subset_iff.mpr (fun _ hy => hx _ hy)⟩

end View

abbrev Aux := Settings × Ten ℝ
abbrev Lens (θ : Turf) (n : ℕ) := Rates × Slots θ × Jar (Fin 4) n Aux

variable {m n : ℕ}

namespace Fast

@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup (Lens θ n) := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ (Lens θ n) := inferInstance

end Fast

open scoped Cusp.Fast SmoothBranching.Weyl.Fast

namespace Lens

open ContinuousLinearMap

variable (a : Lens θ n)
abbrev r : Rates := a.1
abbrev q : Slots θ := a.2.1
abbrev g : Jar (Fin 4) n Aux := a.2.2

abbrev frame : Slot θ.a := a.q.frame

def viewL : Lens θ n →L[ℝ] View θ :=
  (ContinuousLinearMap.id ℝ Rates).prodMap ((ContinuousLinearMap.id ℝ _).prodMap ((snd ℝ _ _).comp Jar.read))

def view : View θ := viewL a

abbrev Fine : Prop := a.view.Fine

def lowL (h : m ≤ n) : Lens θ n →L[ℝ] Lens θ m :=
  (ContinuousLinearMap.id ℝ Rates).prodMap ((ContinuousLinearMap.id ℝ _).prodMap (Jar.low h))

def low (h : m ≤ n) : Lens θ m := lowL h a

/-- Static polynomial model, realizing the jet. -/
def model (t : ℝ) : Input θ :=
  let f := a.g.model (a.frame.pt t)
  (a.r, Ground.curry fun z => (f z).1, Ground.curry fun z => (f z).2, fun _ => a.q)

/-- Horizontal derivative: rates fixed, given slot velocity. -/
def step (a : Lens θ (n + 1)) (v : Slots θ) : Lens θ n :=
  (0, v, a.g.step (v.frame.pt 1))

@[simp] theorem view_low (h : m ≤ n) : (a.low h).view = a.view := rfl

theorem cd_view {k : ℕ∞ω} : ContDiff ℝ k (view (θ:=θ) (n := n)) :=
  viewL.contDiff

theorem cd_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω}
    {x : E} {a : E → Lens θ (n + 1)} {v : E → Slots θ}
    (ha : ContDiffAt ℝ k a x) (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun x => (a x).step (v x)) x :=
  contDiffAt_const.prodMk (hv.prodMk (Jar.cd_step ha.snd.snd (Slot.cd_pt hv.fst contDiffAt_const)))

end Lens

namespace Input
open SmoothBranching.Cusp.Input

variable (i : Input θ) {t : ℝ}

def g (x : V 4) : Aux := (i.s.uncurry x, i.u.uncurry x)

def view (t : ℝ) : View θ := (i.r, i.q t, i.u.uncurry (i.tip t))

def lens (n : ℕ) (t : ℝ) : Lens θ n := (i.r, i.q t, jar n i.g (i.tip t))

def dview (v : Input θ) (t : ℝ) : View θ :=
  let x := i.tip t
  (v.r, v.q t, v.u.uncurry x + fderiv ℝ i.u.uncurry x ((v.frame t).pt 0))

def dlens (v : Input θ) (n : ℕ) (t : ℝ) : Lens θ n :=
  let x := i.tip t
  (v.r, v.q t, jar n v.g x + (jar (n + 1) i.g x).step ((v.frame t).pt 0))

@[simp] theorem view_lens : (i.lens n t).view = i.view t := by
  change (_, _, (Jar.read (jar n i.g (i.tip t))).2) = _
  rw [Jar.read_jar]; rfl

@[simp] theorem low_lens (h : m ≤ n) : (i.lens n t).low h = i.lens m t := rfl

variable {i} {k : ℕ} {T : Set ℝ} {cut : ℝ}

theorem Fine.view (h : i.Fine T) (ht : t ∈ T) : (i.view t).Fine :=
  ⟨h.bright, h.ok t ht, h.good t ht⟩

theorem Well.view (h : i.Well cut T) (ht : t ∈ T) : (i.view t).Well cut :=
  ⟨h.toFine.view ht, h.pos, h.small t ht⟩

theorem Fine.lens (h : i.Fine T) (ht : t ∈ T) : (i.lens n t).Fine := by
  unfold Lens.Fine; rw [view_lens]; exact h.view ht

theorem Class.tip (h : i.Class k T) (ht : t ∈ T) :
    ContDiffAt ℝ k i.g (i.tip t) :=
  (h.s.at ht).prodMk (h.u.at ht)

theorem cd_lens (h : ContDiffAt ℝ (k + n : ℕ) i.g (i.tip t))
    (hq : ContDiffAt ℝ k i.q t) :
    ContDiffAt ℝ k (i.lens n) t :=
  contDiffAt_const.prodMk (hq.prodMk ((Jar.cd h).comp t (Slot.cd_pt hq.fst contDiffAt_id)))

theorem hdr_lens {v : Slots θ} (h : ContDiffAt ℝ (n + 1 : ℕ) i.g (i.tip t))
    (hq : HasDerivAt i.q v t) :
    HasDerivAt (i.lens n) ((i.lens (n + 1) t).step v) t := by
  have hf : HasDerivAt i.frame v.frame t :=
    (ContinuousLinearMap.fst ℝ (Slot θ.a) (WaveSlots θ)).hasFDerivAt.comp_hasDerivAt _ hq
  have htip : HasDerivAt i.tip (v.frame.pt 1) t :=
    (hasDerivAt_id' t).tx (lin_hasDerivAt (Slot.lin_X _) hf)
  exact (hasDerivAt_const t i.r).prodMk (hq.prodMk (Jar.hdr h htip rfl))

theorem tip_var (i v : Input θ) (t : ℝ) :
    HasDerivAt (fun h : ℝ => (i + h • v).tip t) ((v.frame t).pt 0) 0 :=
  have hf : HasDerivAt (fun h : ℝ => i.frame t + h • v.frame t) (v.frame t) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (v.frame t)).const_add (i.frame t)
  (hasDerivAt_const 0 t).tx (lin_hasDerivAt (Slot.lin_X _) hf)

private theorem d0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun h : ℝ => x + h • v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

private theorem d1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContinuousAt f 0) : HasDerivAt (fun h => h • f h) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  simp [slope_def_module, inv_smul_smul₀ hx]

theorem view_var {v : Input θ}
    (h : DifferentiableAt ℝ i.u.uncurry (i.tip t))
    (hv : ContinuousAt v.u.uncurry (i.tip t)) :
    HasDerivAt (fun h : ℝ => (i + h • v).view t) (i.dview v t) 0 := by
  have hx := tip_var i v t
  simp only [dview, add_comm (v.u.uncurry _)]
  refine (d0 i.r v.r).prodMk ((d0 (i.q t) (v.q t)).prodMk ?_)
  rw [show i.tip t = (i + (0 : ℝ) • v).tip t from by simp] at h hv ⊢
  exact (h.hasFDerivAt.comp_hasDerivAt 0 hx).add (d1 (hv.comp (f := fun h => (i + h • v).tip t) hx.continuousAt))

theorem lens_var {v : Input θ} (h : ContDiffAt ℝ (n + 1 : ℕ) i.g (i.tip t))
    (hv : ContDiffAt ℝ n v.g (i.tip t)) :
    HasDerivAt (fun h : ℝ => (i + h • v).lens n t) (i.dlens v n t) 0 := by
  let x (h : ℝ) := (i + h • v).tip t
  have hx : HasDerivAt x ((v.frame t).pt 0) 0 := tip_var i v t
  simp only [dlens, add_comm (jar n _ _)]
  rw [show i.tip t = x 0 from by simp [x]] at h hv ⊢
  refine (d0 i.r v.r).prodMk ((d0 (i.q t) (v.q t)).prodMk ?_)
  have hcv := (Jar.cd (m := 0) (by simpa using hv) (f := v.g) (x := x 0) (n := n)).continuousAt
  apply ((Jar.hdr h hx rfl).add (d1 (hcv.comp hx.continuousAt))).congr_of_eventuallyEq
  filter_upwards [hx.continuousAt.eventually (h.eventually (by simp)),
    hx.continuousAt.eventually (hv.eventually (by simp))] with c h hv
  exact (Jar.jar_add (h.of_le (by simp)) (contDiffAt_const.smul hv)).trans
    (congrArg (_+·) (Jar.jar_smul _))

end Input

namespace Lens

variable (a : Lens θ n) (t : ℝ)

@[simp] theorem r_model : (a.model t).r = a.r := rfl
@[simp] theorem q_model (s) : (a.model t).q s = a.q := rfl
@[simp] theorem tip_model (s) : (a.model t).tip s = a.frame.pt s := rfl

@[simp] theorem g_model : (a.model t).g = a.g.model (a.frame.pt t) := by
  ext z : 1
  simp [model, Input.g, Input.u, Input.s]

@[simp] theorem lens_model : (a.model t).lens n t = a := by
  simp only [Input.lens, tip_model, g_model, Jar.jar_model]
  rfl

@[simp] theorem view_model : (a.model t).view t = a.view := by
  rw [← Input.view_lens (n := n), lens_model]

theorem cd_model {k : ℕ∞ω} : ContDiff ℝ k (a.model t).g := by
  rw [g_model]
  exact contDiff_iff_contDiffAt.mpr fun _ => Jar.cd_model contDiffAt_const contDiffAt_const contDiffAt_id

theorem eqJet_model {i : Input θ} (h : ContDiffAt ℝ n i.g (i.tip t)) :
    EqJet n ((i.lens n t).model t).g i.g (i.tip t) := by
  rw [g_model]
  exact Jar.eqJet_model h

end Lens

end Cusp
end

/-!
# Aligned transport: API

With an aligning frame, the leading operator at the tip, in comoving
coordinates, gives a matrix-valued transport equation. This equation
is the usual ray transport in disguise, with density adjustments.

Give instantaneous formulas, and forward estimates on the cocycle.
In particular, in the damped regime:

* The transverse-traceless part has a lift back into all displacements
  which interlaces the transport equations exactly.
* After peeling off a slow mode of this form, arbitrary solutions decay
  exponentially.

See Hc4, V.F2. This API does not require flux or slot play-out.
-/

section
namespace Cusp
open SmoothBranching SmoothBranching.Cusp

open _root_.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg _root_.Set _root_.Filter SmoothBranching.WJ
open SmoothBranching.Ground (Span)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

variable {θ : Turf}

namespace View

variable (w : View θ)

def g : Ten ℝ := Reduced.body w.u

def ζ : V 4 := Bichar.wav (EAlg.mat w.g) w.frame.ray.2

def screen := w.frame.screen (EAlg.mat w.g)

def lor : Mat 4 10 := Reduced.sC w.u w.ζ

def gauge : Mat 10 4 := Reduced.sJ w.u w.ζ

def back : Mat 4 10 := Reduced.backJ w.u w.ζ

def jac : ℝ := w.frame.c * w.frame.A.det

def mixed : ℝ := (Reduced.psym w.u *ᵥ w.ζ) 0

def thick : ℝ := Real.sqrt (w.jac * (-w.mixed))

def ρ : ℝ :=
  w.thick * Real.exp (Reduced.size w.u) * Real.sqrt (dvol w.g * Reduced.den w.u)

/-- Extraction of the TT message. -/
def π : Mat 2 10 := w.ρ • (EAlg.screen w.screen * Reduced.lift w.u)

def bare : Mat 10 2 :=
  w.ρ⁻¹ • (Reduced.proj1 w.u w.ζ * (Reduced.lift w.u)⁻¹ * EAlg.polar w.g w.screen)

def Z : Mat 4 2 := Matrix.of w.q.wave.1

/-- Lift of the TT message, with gauge correction. -/
def J : Mat 10 2 := w.bare + w.gauge * w.Z

structure LiftFacts : Prop where
  mixed : w.mixed < 0
  jac : 0 < w.jac
  thick : 0 < w.thick
  rho : 0 < w.ρ
  screen : EAlg.IsScreen w.g w.ζ w.screen
  lor_gauge : w.lor * w.gauge = 0
  lor_J : w.lor * w.J = 0
  proj2_J : Reduced.proj2 w.u w.ζ * w.J = 0
  gram : w.Jᵀ * Reduced.tt w.u * w.J = (w.ρ ^ 2)⁻¹ • 1
  π_gauge : w.π * w.gauge = 0
  π_J : w.π * w.J = 1
  back_gauge : w.back * w.gauge = 1
  back_J : w.back * w.J = w.Z
  gauge_of (v : Ten ℝ) : w.lor *ᵥ v = 0 → w.π *ᵥ v = 0 → w.gauge *ᵥ (w.back *ᵥ v) = v

/-- Infinitesimal recalibration of density and spin by a pure field
scale and a frame normalization. -/
def change (c : ℝ) (d : Rates) : Mat 2 2 :=
  (c + (d.b 0 + d.b 1) / 2) • 1 - (2 * d.ω) • Rotate.J

structure DialFacts (v : View θ) (c : ℝ) (d : Rates) : Prop where
  dπ : fderiv ℝ π w v = change c d * w.π
  J_lor : w.lor * fderiv ℝ J w v = 0
  π_J : w.π * fderiv ℝ J w v = -change c d
  detect : (∀ i, d.speed i = 0) → fderiv ℝ J w v = 0 → c = 0 ∧ d.ω = 0

structure Smooth : Prop where
  cd_ζ : ContDiffAt ℝ ∞ ζ w
  cd_screen : ContDiffAt ℝ ∞ screen w
  cd_lor : ContDiffAt ℝ ∞ lor w
  cd_gauge : ContDiffAt ℝ ∞ gauge w
  cd_back : ContDiffAt ℝ ∞ back w
  cd_mixed : ContDiffAt ℝ ∞ mixed w
  cd_thick : ContDiffAt ℝ ∞ thick w
  cd_ρ : ContDiffAt ℝ ∞ ρ w
  cd_π : ContDiffAt ℝ ∞ π w
  cd_J : ContDiffAt ℝ ∞ J w

end View

/-- Linear conditions on the principal part at a slice. -/
structure Pattern {I K : Type} (a : ℕ) (r : Rates) (l : V 4 → LC I K) (t : ℝ) : Prop
    extends Targets a r (fun x => (l (tx t x)).a) where
  symm : ∀ᶠ x in 𝓝 0, (l (tx t x)).a.IsSymm

def _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Frame.Rates.spin (r : Rates) : Mat 2 2 := (2 * r.ω) • Rotate.J

def _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.WJ.LC.R {I K : Type} [DecidableEq I] [Ring K] [Algebra ℝ K]
    (l : LC I K) (r : Rates) : Matrix I I K :=
  l.redR r - r.drift • 1

namespace Input
open SmoothBranching.Cusp.Input

variable (i : Input θ)

def Framed (T : Set ℝ) : Prop :=
  ∀ t ∈ T, HasDerivAt i.frame (Frame.field i.met i.r t (i.frame t)) t

def DFramed (v : Input θ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, HasDerivAt v.frame
    (Frame.lin i.met i.r t (i.frame t) (i.dmet v) v.r (v.frame t)) t

def FClass (k : ℕ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, ContDiffAt ℝ k i.frame t

structure Base (T : Set ℝ) : Prop extends i.Fine T where
  reg : i.Class (buffer θ) T

structure Lamp (T : Set ℝ) : Prop extends i.Base T where
  fclass : i.FClass 2 T
  framed : i.Framed T

structure DLamp (v : Input θ) (T : Set ℝ) : Prop where
  reg : v.Class (buffer θ) T
  fclass : v.FClass 2 T
  dframed : i.DFramed v T

/-! ## Leading transport -/

def cw (z : V 4) : LC Ix ℝ :=
  Reduced.cw (i.env z, j1 i.u.uncurry z)

def lor (t : ℝ) := (i.view t).lor

def gauge (t : ℝ) := (i.view t).gauge

def back (t : ℝ) := (i.view t).back

def π (t : ℝ) := (i.view t).π

def J (t : ℝ) := (i.view t).J

def Z (t : ℝ) := (i.view t).Z

def dJ (v : Input θ) (t : ℝ) :=
  fderiv ℝ View.J (i.view t) (i.dview v t)

/-- Indicial rate, without the universal growth. -/
def R (t : ℝ) : Mat 10 10 := (i.alc (tx t 0)).R i.r

def redR (t : ℝ) : Mat 10 10 := (i.alc (tx t 0)).redR i.r

def cwR (t : ℝ) : Mat 4 4 := (i.al i.cw (tx t 0)).redR i.r

/-- Fundamental solution along the slot. Arguments: start, then end. -/
def K := Micro.ampAlong i.R

/-- Readout of the slow component by asymptotics as time increases. -/
def slow (s : ℝ) : Mat 2 10 :=
  limUnder atTop (fun t => i.r.rot (s-t) * i.π t * i.K s t)

/-- Gauge part of the lifting slot equation. -/
def GaugeLaw (T : Set ℝ) : Prop :=
  ∀ t ∈ T, HasDerivAt i.Z
    ((deriv i.back t + i.back t * i.R t) * i.J t - i.Z t * i.r.spin) t

/-- The same equation in invariant form. -/
def LiftLaw (T : Set ℝ) : Prop :=
  ∀ t ∈ T, HasDerivAt i.J (i.R t * i.J t - i.J t * i.r.spin) t

structure AlignedSlice (t : ℝ) : Prop where
  pattern : Pattern θ.a i.r i.alc t
  cd : ContDiffAt ℝ (50 * N θ : ℕ) (fun x => i.alc (tx t x)) 0
  mixed : (i.alc (tx t 0)).w = (i.view t).mixed
  w_neg : (i.alc (tx t 0)).w < 0
  phase : (i.view t).ζ =
    (jacmat (Frame.unchart i.frame) (i.tip t)).transpose *ᵥ Pi.single 1 1

structure DAlignedSlice (v : Input θ) (t : ℝ) : Prop where
  pattern : v.r = 0 → Pattern θ.a i.r (i.dalc v) t
  cd : ContDiffAt ℝ (50 * N θ : ℕ) (fun x => i.dalc v (tx t x)) 0

def kFactor (t : ℝ) := Real.exp t * (i.view t).thick

/-- Instantaneous identification with Eulerian half-density transport.
Allow arbitrary lower-order coefficients. -/
def RateId {I : Type} [DecidableEq I] (l : V 4 → LC I ℝ) (t : ℝ) : Prop :=
  let z := i.tip t
  LC.rate (l z).a (LC.divA l z) (l z).b (i.view t).ζ =
    (i.al l (tx t 0)).R i.r + (deriv i.kFactor t / i.kFactor t) • 1

/-- Uniform forward decay off the center. -/
structure Cool (C : ℝ) : Prop where
  cont_R : Continuous i.R
  cont_cwR : Continuous i.cwR
  K_bound (s t) : s ≤ t → ‖i.K s t‖ ≤ C
  redR_bound (s t) : s ≤ t →
    ‖Micro.ampAlong i.redR s t‖ ≤ C * Real.exp (i.r.drift * (t - s))
  cw_bound (s t) : s ≤ t →
    ‖Micro.ampAlong i.cwR s t‖ ≤ C * Real.exp (-10 * (t - s))
  lor_decay (s t) : s ≤ t →
    ‖i.lor t * i.K s t‖ ≤ C * Real.exp (-10 * (t - s))
  gauge_decay (s t) : s ≤ t →
    ‖i.K s t * i.gauge s‖ ≤ C * Real.exp (-10 * (t - s))

structure Split (C : ℝ) : Prop extends i.Cool C where
  bounded (s) : ‖i.slow s‖ ≤ C
  cont_slow : Continuous i.slow
  slow_J (s) : i.slow s * i.J s = 1
  slow_K (s t) : i.slow t * i.K s t = i.r.rot (t-s) * i.slow s
  K_J (s t) : i.K s t * i.J s = i.J t * i.r.rot (t - s)
  slow_lor (s v) : i.lor s *ᵥ v = 0 → i.slow s *ᵥ v = i.π s *ᵥ v
  K_sub (s t) : s ≤ t →
    ‖i.K s t - i.J t * i.r.rot (t - s) * i.slow s‖ ≤ C * Real.exp (-10 * (t - s))

variable {i} {v : Input θ} {k : ℕ} {T T' : Set ℝ}

lemma FClass.mono (h : i.FClass k T) (hs : T' ⊆ T) : i.FClass k T' :=
  fun _ ht => h _ (hs ht)

lemma QClass.fclass (h : i.QClass k T) : i.FClass k T :=
  fun _ ht => (h _ ht).fst

lemma Reg.baseReg {cut} (h : i.Reg cut T) : i.Base T :=
  ⟨h.toFine, h.base⟩

lemma Base.mono (h : i.Base T) (hs : T' ⊆ T) : i.Base T' :=
  ⟨h.toFine.mono hs, h.reg.mono hs⟩

lemma Lamp.mono (h : i.Lamp T) (hs : T' ⊆ T) : i.Lamp T' :=
  ⟨h.toBase.mono hs, h.fclass.mono hs, fun _ ht => h.framed _ (hs ht)⟩

lemma DLamp.mono (h : i.DLamp v T) (hs : T' ⊆ T) : i.DLamp v T' :=
  ⟨h.reg.mono hs, h.fclass.mono hs, fun _ ht => h.dframed _ (hs ht)⟩

@[simp] lemma K_self (t) : i.K t t = 1 := Micro.ampAlong_self _ _

lemma Cool.K_mul {C} (h : i.Cool C) (s t r) : i.K t r * i.K s t = i.K s r :=
  Micro.ampAlong_cocycle isPreconnected_univ h.cont_R.continuousOn (mem_univ s) (mem_univ t) (mem_univ r)

lemma Cool.K_hdr {C} (h : i.Cool C) (s t) :
    HasDerivAt (i.K s) (i.R t * i.K s t) t :=
  hasDerivWithinAt_univ.mp (Micro.ampAlong_hasDerivWithinAt isPreconnected_univ
    h.cont_R.continuousOn (mem_univ s) (mem_univ t))

end Input

/-- Depth on which to request compactness for jet reads. -/
def focus (θ : Turf) := 20 * N θ

/-! ## Recovering frame jets -/

abbrev Shot (a : ℕ) := Slot a × Slot a × Slot a

namespace Shot

variable {a : ℕ}

/-- Time zero osculating path. -/
def path (F : Shot a) (t : ℝ) : Slot a :=
  F.1 + t • F.2.1 + (t ^ 2 / 2) • F.2.2

def ofPath (f : ℝ → Slot a) (t : ℝ) : Shot a :=
  (f t, deriv f t, deriv (deriv f) t)

/-- Unchart jet along the instantaneous slice (with time moved to 0). -/
def pull (F : Shot a) (x : V 3) : Jet2 (V 4) :=
  j2 (unchart F.path) (tx 0 (F.1.X x))

end Shot

def Input.shot (i : Input θ) (t : ℝ) := Shot.ofPath i.frame t

namespace Lens

def vel (a : Lens θ θ.a) : Slot θ.a :=
  Frame.field (a.model 0).met a.r 0 a.frame

def shot (a : Lens θ (θ.a + 1)) : Shot θ.a :=
  let b := a.low (Nat.le_succ θ.a)
  (a.frame, b.vel, fderiv ℝ vel b (a.step (b.vel, 0)))

def alc {n} (a : Lens θ n) (hn : θ.a + 1 ≤ n) (x : V 3) : LC SymIx ℝ :=
  ((a.model 0).lc (tx 0 (a.frame.X x))).push ((a.low hn).shot.pull x)

def R (a : Lens θ (θ.a + 1)) : Mat 10 10 :=
  (a.alc le_rfl 0).R a.r

def cwR (a : Lens θ (θ.a + 1)) : Mat 4 4 :=
  (((a.model 0).cw (tx 0 (a.frame.X 0))).push (a.shot.pull 0)).redR a.r

end Lens

/-! ## Contracts -/

namespace Input
open SmoothBranching.Cusp.Input

structure SliceRead (i : Input θ) (t : ℝ) : Prop where
  shot : (i.lens (θ.a + 1) t).shot = i.shot t
  alc {m n : ℕ} (ha : θ.a + 1 ≤ n) (hn : n ≤ buffer θ) (hm : m + 2 ≤ n) :
    EqJet m ((i.lens n t).alc ha) (fun x => i.alc (tx t x)) 0
  R : (i.lens (θ.a + 1) t).R = i.R t
  cwR : (i.lens (θ.a + 1) t).cwR = i.cwR t

end Input

class AlignAPI : Prop where
  cd_pull {a : ℕ} {F : Shot a} (ho : F.1.OK) (x : V 3) :
    ContDiffAt ℝ ∞ (fun v : Shot a × V 3 => v.1.pull v.2) (F, x)
  unchart_jet {a : ℕ} {f : ℝ → Slot a} {t : ℝ} (ho : (f t).OK)
      (hc : ContDiffAt ℝ 2 f t) (x : V 3) :
    j2 (unchart f) (tx t ((f t).X x)) =
      let j := (Shot.ofPath f t).pull x
      ((tx t x, j.1.2), j.2)
  good_met {θ : Turf} (hθ : θ.Valid) {i : Input θ} {T} (h : i.Base T) {t} (ht : t ∈ T) :
    Frame.Good i.met t (i.frame t) ∧ Frame.Good i.bodyMet t (i.frame t)
  cd_vel {θ : Turf} (hθ : θ.Valid) {a : Lens θ θ.a} (ha : a.Fine) : ContDiffAt ℝ ∞ Lens.vel a
  vel {θ : Turf} (hθ : θ.Valid) {i : Input θ} {T} (h : i.Base T) {t} (ht : t ∈ T) :
    (i.lens θ.a t).vel = Frame.field i.met i.r t (i.frame t) ∧
    (i.lens θ.a t).vel = Frame.field i.bodyMet i.r t (i.frame t)
  dvel {θ : Turf} (hθ : θ.Valid) {i v : Input θ} {T} (h : i.Base T)
      (hv : v.Class (buffer θ) T) {t} (ht : t ∈ T) :
    fderiv ℝ Lens.vel (i.lens θ.a t) (i.dlens v θ.a t) =
      Frame.lin i.met i.r t (i.frame t) (i.dmet v) v.r (v.frame t)
  cd_shot {θ : Turf} (hθ : θ.Valid) {a : Lens θ (θ.a + 1)} (ha : a.Fine) : ContDiffAt ℝ ∞ Lens.shot a
  cd_alc {θ : Turf} (hθ : θ.Valid) {n} (hn : θ.a + 1 ≤ n) {a : Lens θ n} (ha : a.Fine) :
    ContDiffAt ℝ ∞ (fun v : Lens θ n × V 3 => v.1.alc hn v.2) (a, 0)
  lens_mixed {θ : Turf} (hθ : θ.Valid) {n} (hn : θ.a + 1 ≤ n) {a : Lens θ n} (ha : a.Fine) :
    (a.alc hn 0).w < 0
  cd_R {θ : Turf} (hθ : θ.Valid) {a : Lens θ (θ.a + 1)} (ha : a.Fine) :
    ContDiffAt ℝ ∞ Lens.R a ∧ ContDiffAt ℝ ∞ Lens.cwR a
  sliceRead {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T) {i : Input θ}
      (h : i.Lamp T) {t} (ht : t ∈ T) : i.SliceRead t
  aligned {θ : Turf} (hθ : θ.Valid) {i : Input θ} {T} (h : i.Lamp T) {t} (ht : t ∈ T) :
    i.AlignedSlice t
  daligned {θ : Turf} (hθ : θ.Valid) {i v : Input θ} {T} (h : i.Lamp T) (hv : i.DLamp v T) {t} (ht : t ∈ T) :
    i.DAlignedSlice v t

class TransportAPI : Prop where
  smooth {θ : Turf} (hθ : θ.Valid) {w : View θ} (hw : w.Fine) : w.Smooth
  facts {θ : Turf} (hθ : θ.Valid) {w : View θ} (hw : w.Fine) : w.LiftFacts
  dial {θ : Turf} (hθ : θ.Valid) {w v : View θ} (hw : w.Fine) {c : ℝ} {d : Rates}
      (hu : v.u = c • Reduced.scale)
      (hd : ∀ x, (w.frame.pre v.frame).X x = d.speed * x)
      (hs : v.frame.spin = d.ω) :
    w.DialFacts v c d
  rateId {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T) {i : Input θ}
      (h : i.Lamp T) {t} (ht : t ∈ T)
      {I : Type} [DecidableEq I] {l : V 4 → LC I ℝ}
      (ha : ∀ᶠ z in 𝓝 (i.tip t), (l z).a = (i.lc z).a) :
    i.RateId l t
  lift {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T) {i : Input θ}
      (h : i.Lamp T) : i.GaugeLaw T ↔ i.LiftLaw T
  cool {θ : Turf} (hθ : θ.Valid) {i : Input θ} (h : i.Lamp univ)
      {P} (hP : 0 < P) (hp : i.Periodic P) (hd : i.Damped P) :
    ∃ C, i.Cool C ∧ (i.LiftLaw univ → i.Split C)
  periodic {θ : Turf} (hθ : θ.Valid) {i : Input θ} (h : i.Lamp univ)
      {P} (hP : 0 < P) (hp : i.Periodic P) (hd : i.Damped P)
      (hl : i.LiftLaw univ) : Function.Periodic i.slow P
  split_near {θ : Turf} (hθ : θ.Valid) {i : Input θ} (h : i.Lamp univ)
      {P} (hP : 0 < P) (hp : i.Periodic P) (hd : i.Damped P)
      (hl : i.LiftLaw univ) (hc : Continuous i.q) :
    ∃ C, ∃ δ > 0, ∀ (j : Input θ), j.Lamp univ → j.LiftLaw univ →
      (∀ t, dist (j.lens (focus θ) t) (i.lens (focus θ) t) < δ) →
      j.Split C

/-- The error when using the leading comoving operator.
The bound is linear in a spatial norm, and no control over
the time direction is needed. -/
class RollAPI : Prop where
  zLC_leading (I K : Type) [Fintype I] [DecidableEq I]
      [NormedRing K] [NormedAlgebra ℝ K] [CompleteSpace K]
      (a : ℕ) (A : ℝ) : ∃ C > 0, ∀ (r : Rates), r.Valid a → r.κ ≤ A →
      ∀ (l : V 4 → LC I K) (p) (x : V 4),
      ‖sp x‖ ≤ A → r.d p (x 0) ≤ A → Pattern a r l (x 0) →
      ∀ M, (∀ y ∈ segment ℝ 0 (sp (r.roll p x)),
        let f z := l (tx (x 0) z)
        ContDiffAt ℝ (a + 1 : ℕ) f y ∧
        ∀ k ≤ a + 1, ‖iteratedFDeriv ℝ k f y‖ ≤ M) →
      ‖r.zLC p l x - (l (tx (x 0) 0)).leading r‖ ≤
        C * r.d p (x 0) ^ (0.47 * common a) * M

end Cusp
end

/-!
# Transport of cusp slots: classical API

A law at the level of ordinary finite-dimensional slots makes it
possible to impose coherent playback without ever posing a singular
transport problem in a function space.

The slot vector field is smooth in finite jet variables, over any
regular tip. It covers the frame vector field. The forward solver
needs no gap estimates or stability assumptions.

If a frame solution is given and periodic, under the damping assumptions
one can additionally complete the wave slots periodically. We also
state a twisted linear solver and related uniqueness results.

See Hc4 and V.F2–3.
-/

namespace Cusp
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg _root_.Set _root_.Filter Branching.WJ SmoothBranching.WJ
open SmoothBranching.Ground (Span)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

variable {θ : Turf}

def depth (θ : Turf) := 10 * N θ

abbrev Readout (θ : Turf) := Lens θ (depth θ)

/-- Evaluate the vector field using a static model. -/
def cook [Engine] (a : Readout θ) : Slots θ :=
  (a.model 0).field 0

namespace Input
open SmoothBranching.Cusp.Input

variable (i : Input θ)

/-- Replace slots. -/
def setQ (f : ℝ → Slots θ) : Input θ :=
  (i.r, i.s, i.u, f)

/-- Replace wave slots. -/
def setWave (f : ℝ → WaveSlots θ) : Input θ :=
  i.setQ fun t => (i.frame t, f t)

def wave (t) := (i.q t).wave

def shift (P : ℝ) : Input θ :=
  (i.r, fun t => i.s (t + P), fun t => i.u (t + P), fun t => i.q (t + P))

def Twist (P : ℝ) (z : ℂ) (v : Cx (Input θ)) : Prop :=
  ∀ w, (v w).shift P = v (w * z)

structure Prepared (P : ℝ) : Prop extends i.Lamp univ where
  pos : 0 < P
  periodic : i.Periodic P
  damped : i.Damped P

/-- Small exponent for unique continuation from the past. -/
def margin : ℝ := 0.001 * θ.α * i.r.κ

variable [Engine]

structure Motion (T : Set ℝ) : Prop extends i.Base T where
  law : i.Law T
  qclass : i.QClass 2 T

structure DMotion (v : Input θ) (T : Set ℝ) : Prop where
  reg : v.Class (buffer θ) T
  dlaw : i.DLaw v T
  qclass : v.QClass 2 T

def err (t) := deriv i.q t - i.field t

def derr (v : Input θ) (t) := deriv v.q t - i.dfield v t

/-- Law after supplying the wave slots, with periodicity only required
here on these slots. -/
def Casts (P : ℝ) (f : ℝ → WaveSlots θ) : Prop :=
  Function.Periodic f P ∧ (i.setWave f).Law univ

def castWave (P : ℝ) := Classical.epsilon (i.Casts P)

/-- Periodic completion. -/
def cast (P : ℝ) : Input θ := i.setWave (i.castWave P)

def DCasts (v : Input θ) (P z : ℝ) (f : ℝ → WaveSlots θ) : Prop :=
  (∀ t, f (t + P) = z • f t) ∧ i.DLaw (v.setWave f) univ

def CCasts (v : Cx (Input θ)) (P : ℝ) (z : ℂ) (f : Cx (ℝ → WaveSlots θ)) : Prop :=
  Cx.Twist P z f ∧ ∀ w, i.DLaw ((v w).setWave (f w)) univ

end Input

/-- Construction-independent description of the slot vector field. -/
class LocatorAPI [Engine] : Prop where
  field {θ : Turf} (i : Input θ) (t) : i.field t = cook (i.lens (depth θ) t)
  dfield {θ : Turf} {i v : Input θ} {t}
      (hv : ContDiffAt ℝ (depth θ) v.g (i.tip t)) :
    i.dfield v t = fderiv ℝ cook (i.lens (depth θ) t) (i.dlens v (depth θ) t)
  smooth {θ : Turf} (hθ : θ.Valid) {a : Readout θ} (ha : a.Fine) :
    ContDiffAt ℝ ∞ cook a
  frame {θ : Turf} (hθ : θ.Valid) {i : Input θ} {T} (h : i.Base T) {t} (ht : t ∈ T) :
    (i.field t).frame = Frame.field i.met i.r t (i.frame t)
  dframe {θ : Turf} (hθ : θ.Valid) {i v : Input θ} {T} (h : i.Base T)
      (hv : v.Class (buffer θ) T) {t} (ht : t ∈ T) :
    (i.dfield v t).frame = Frame.lin i.met i.r t (i.frame t) (i.dmet v) v.r (v.frame t)

class FlowAPI [Engine] : Prop where
  regular {θ : Turf} (hθ : θ.Valid) {i : Input θ} {k : ℕ} {T}
      (hf : i.Fine T) (h : i.Class (k + depth θ) T) (hl : i.Law T) :
    i.QClass (k + 1) (interior T)
  dregular {θ : Turf} (hθ : θ.Valid) {i v : Input θ} {k : ℕ} {T}
      (hf : i.Fine T) (h : i.Class (k + depth θ+1) T)
      (hq : i.QClass k T)
      (hv : v.Class (k + depth θ) T) (hl : i.DLaw v T) :
    v.QClass (k + 1) (interior T)
  linear {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T) {i v : Input θ} {k : ℕ}
      (hf : i.Fine T) (h : i.Class (k + depth θ + 1) T)
      (hq : i.QClass k T) (hv : v.Class (k + depth θ) T) {s} (hs : s ∈ T)
      (w : Slots θ) :
    ∃ f : ℝ → Slots θ, f s = w ∧ i.DLaw (v.setQ f) T ∧
      (v.setQ f).QClass (k + 1) T
  linear_unique {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T) {i v : Input θ}
      (hf : i.Fine T) (h : i.Class (depth θ + 1) T)
      (hq : i.QClass 0 T) {s} (hs : s ∈ T)
      {f g} (hf' : i.DLaw (v.setQ f) T)
      (hg : i.DLaw (v.setQ g) T) (he : f s = g s) :
    EqOn f g T
  local_motion {θ : Turf} (hθ : θ.Valid) {i : Input θ} {T} (h : i.Base T)
      {s} (hs : s ∈ interior T) :
    ∃ f : ℝ → Slots θ, f s = i.q s ∧ ∃ U ∈ 𝓝 s, (i.setQ f).Motion U
  /-- Smooth variations of exact motion. For use at closed-slab endpoints,
  record the time jets of the curve and its variation. -/
  variations {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T) {i v : Input θ} (hi : i.Motion T)
      (hv : i.DMotion v T) {t} (ht : t ∈ T) :
    ∃ f : ℝ → ℝ → Slots θ, ContDiffAt ℝ 6 (Function.uncurry f) (0, t) ∧
      EqJet 2 (f 0) i.q t ∧
      EqJet 2 (fun s => deriv (fun h => f h s) 0) v.q t ∧
      ∀ᶠ h : ℝ in 𝓝 0, f h t = i.q t + h • v.q t ∧
        ∃ U ∈ 𝓝 t, ((i + h • v).setQ (f h)).Motion (T ∩ U)

class CastAPI [Engine] : Prop where
  cast {θ : Turf} (hθ : θ.Valid) {i : Input θ} {P} (h : i.Prepared P) : ∃! f, i.Casts P f
  dcast {θ : Turf} (hθ : θ.Valid) {i v : Input θ} {P} (h : i.Prepared P)
      (hi : i.Law univ) {z : ℝ} (hz : Real.exp (-i.margin * P) ≤ |z|)
      (hv : i.DLamp v univ) (ht : v.shift P = z • v) :
    ∃! f, i.DCasts v P z f
  ccast {θ : Turf} (hθ : θ.Valid) {i : Input θ} {P} (h : i.Prepared P)
      (hi : i.Law univ) {z : ℂ} (hz : Real.exp (-i.margin * P) ≤ ‖z‖)
      {v : Cx (Input θ)} (hv : ∀ w, i.DLamp (v w) univ)
      (ht : Input.Twist P z v) :
    ∃! f, i.CCasts v P z f
  wave_source {θ : Turf} (hθ : θ.Valid) {i : Input θ} {P} (h : i.Prepared P)
      (hi : i.Law univ) {z : ℂ} (hz : Real.exp (-i.margin * P) ≤ ‖z‖)
      {e : Cx (ℝ → WaveSlots θ)} (ht : Cx.Twist P z e)
      (hc : ∀ w, Continuous (e w)) :
    ∃ f : Cx (ℝ → WaveSlots θ), Cx.Twist P z f ∧
      ∀ w t, HasDerivAt (f w)
        ((i.dfield ((0 : Input θ).setWave (f w)) t).wave + e w t) t
  ancient {θ : Turf} (hθ : θ.Valid) {i : Input θ} {P} (h : i.Prepared P)
      (hi : i.Law univ) {f : ℝ → WaveSlots θ} {t : ℝ} {C}
      (hl : i.DLaw ((0 : Input θ).setWave f) (Iic t))
      (hb : ∀ s ≤ t, ‖f s‖ ≤ C * Real.exp (-i.margin * s)) :
    f t = 0
  cd_cast {θ : Turf} (hθ : θ.Valid) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {i : E → Input θ} {P x} (h : ∀ᶠ y in 𝓝 x, (i y).Prepared P)
      {k : ℕ} (hc : ∀ t, ContDiffAt ℝ k
        (fun z : E × ℝ => (i z.1).lens (depth θ) z.2) (x, t))
      (t) :
    ContDiffAt ℝ k (fun z : E × ℝ => (i z.1).castWave P z.2) (x, t)

def Input.dR (i v : Input θ) (t : ℝ) :=
  deriv (fun h : ℝ => (i + h • v).R t) 0

class LiftAPI [Engine] : Prop where
  lift {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T) {i : Input θ}
      (h : i.Motion T) : i.LiftLaw T
  dR {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T) {i v : Input θ}
      (h : i.Motion T) (hv : i.DMotion v T) {t} (ht : t ∈ T) :
    HasDerivAt (fun c : ℝ => (i + c•v).R t) (i.dR v t) 0 ∧
    i.dR v t = fderiv ℝ Lens.R (i.lens (θ.a + 1) t) (i.dlens v (θ.a + 1) t)
  dlift {θ : Turf} (hθ : θ.Valid) {T : Set ℝ} (hT : Span T) {i v : Input θ}
      (h : i.Motion T) (hv : i.DMotion v T) {t} (ht : t ∈ T) :
    HasDerivAt (i.dJ v)
      (i.R t * i.dJ v t + i.dR v t * i.J t - i.dJ v t * i.r.spin - i.J t * v.r.spin) t

/-! ## Consequences -/

namespace Input
open SmoothBranching.Cusp.Input

variable {i v : Input θ} {T : Set ℝ} {t P : ℝ}

theorem Periodic.shift_eq (h : i.Periodic P) : i.shift P = i :=
  Prod.ext rfl (Prod.ext (funext h.s) (Prod.ext (funext h.u) (funext h.q)))

theorem periodic_iff : i.Periodic P ↔ i.shift P = i :=
  ⟨Periodic.shift_eq, fun h =>
    ⟨congrFun (congrArg s h), congrFun (congrArg u h), congrFun (congrArg Input.q h)⟩⟩

section
variable (i : Input θ) (f : ℝ → WaveSlots θ)
@[simp] theorem r_setWave : (i.setWave f).r = i.r := rfl
@[simp] theorem s_setWave : (i.setWave f).s = i.s := rfl
@[simp] theorem u_setWave : (i.setWave f).u = i.u := rfl
@[simp] theorem frame_setWave : (i.setWave f).frame = i.frame := rfl
@[simp] theorem g_setWave : (i.setWave f).g = i.g := rfl
@[simp] theorem tip_setWave : (i.setWave f).tip = i.tip := rfl
@[simp] theorem wave_setWave : (i.setWave f).wave = f := rfl
@[simp] theorem setWave_wave : i.setWave i.wave = i := rfl
@[simp] theorem setWave_setWave (g) : (i.setWave f).setWave g = i.setWave g := rfl
end

theorem Prepared.setWave (h : i.Prepared P) {f} (hf : Function.Periodic f P) :
    (i.setWave f).Prepared P :=
  ⟨⟨⟨⟨h.bright, h.ok, h.good⟩, ⟨h.reg.s, h.reg.u⟩⟩, h.fclass, h.framed⟩,
    h.pos, ⟨h.periodic.s, h.periodic.u, fun t => Prod.ext (show i.frame (t + P) = i.frame t from congrArg Prod.fst (h.periodic.q t)) (hf t)⟩, h.damped⟩

variable [Engine]

theorem Prepared.casts [CastAPI] (h : i.Prepared P) (hθ : θ.Valid) :
    i.Casts P (i.castWave P) := Classical.epsilon_spec (CastAPI.cast hθ h).exists

theorem Prepared.cast [CastAPI] (h : i.Prepared P) (hθ : θ.Valid) :
    (i.cast P).Prepared P ∧ (i.cast P).Law univ :=
  ⟨h.setWave (h.casts hθ).1, (h.casts hθ).2⟩

theorem Prepared.cast_eq [CastAPI] (h : i.Prepared P) (hθ : θ.Valid) (hl : i.Law univ) :
    i.cast P = i := by
  have hw : i.Casts P i.wave := ⟨fun t => congrArg Prod.snd (h.periodic.q t), hl⟩
  exact congrArg i.setWave ((CastAPI.cast hθ h).unique (h.casts hθ) hw)

variable [LocatorAPI]

private def proj : Slots θ →L[ℝ] Slot θ.a := ContinuousLinearMap.fst ℝ _ _

theorem Law.framed (hl : i.Law T) (hi : i.Base T) (hθ : θ.Valid) : i.Framed T := by
  intro t ht
  rw [← LocatorAPI.frame hθ hi ht]
  exact proj.hasFDerivAt.comp_hasDerivAt _ (hl t ht)

theorem DLaw.dframed (hl : i.DLaw v T) (hi : i.Base T) (hv : v.Class (buffer θ) T)
    (hθ : θ.Valid) : i.DFramed v T := by
  intro t ht
  rw [← LocatorAPI.dframe hθ hi hv ht]
  exact proj.hasFDerivAt.comp_hasDerivAt _ (hl t ht)

theorem Motion.lamp (h : i.Motion T) (hθ : θ.Valid) : i.Lamp T :=
  ⟨h.toBase, h.qclass.fclass, h.law.framed h.toBase hθ⟩

theorem DMotion.dlamp (hv : i.DMotion v T) (h : i.Base T) (hθ : θ.Valid) : i.DLamp v T :=
  ⟨hv.reg, hv.qclass.fclass, hv.dlaw.dframed h hv.reg hθ⟩

end Input

namespace Input
open SmoothBranching.Cusp.Input

section Shift
variable (i v : Input θ) (P : ℝ) (n : ℕ) (t : ℝ)

private theorem g_shift : (i.shift P).g = fun x => i.g (tx P 0 + x) := by
  funext x
  simp [g, s, u, shift, Ground.uncurry, sp_add, add_comm P]

private theorem tip_shift : tx P 0 + (i.shift P).tip t = i.tip (t + P) := by
  simp [tip, frame, Input.q, shift, Slot.pt, ← tx_add, add_comm P]

theorem lens_shift : (i.shift P).lens n t = i.lens n (t + P) := by
  rw [lens, g_shift, Jar.jar_shift, tip_shift]; rfl

theorem dlens_shift : (i.shift P).dlens (v.shift P) n t = i.dlens v n (t + P) := by
  simp only [dlens, g_shift, Jar.jar_shift, tip_shift]; rfl

theorem view_shift : (i.shift P).view t = i.view (t + P) := by
  rw [← view_lens (n := 0), lens_shift, view_lens]

theorem dview_shift : (i.shift P).dview (v.shift P) t = i.dview v (t + P) := by
  have hh (j : Input θ) : (j.shift P).u.uncurry = fun x => j.u.uncurry (tx P 0 + x) :=
    congrArg (fun f => fun z => (f z).2) (g_shift j P)
  simp only [dview, hh, fderiv_comp_add_left, tip_shift]; rfl

variable [Engine] [LocatorAPI]

theorem field_shift : (i.shift P).field t = i.field (t + P) := by
  rw [LocatorAPI.field, lens_shift, LocatorAPI.field]

theorem dfield_shift (hv : ContDiffAt ℝ (depth θ) v.g (i.tip (t + P))) :
    (i.shift P).dfield (v.shift P) t = i.dfield v (t + P) := by
  have hh : ContDiffAt ℝ (depth θ) (v.shift P).g ((i.shift P).tip t) := by
    rw [g_shift]
    rw [← tip_shift] at hv
    exact hv.comp _ (contDiffAt_const.add contDiffAt_id)
  rw [LocatorAPI.dfield hv, LocatorAPI.dfield hh, lens_shift, dlens_shift]

end Shift

variable [Engine] [LocatorAPI] {i v : Input θ} {t : ℝ}

theorem field_var (hθ : θ.Valid)
    (hf : (i.view t).Fine)
    (h : ContDiffAt ℝ (depth θ+1 : ℕ) i.g (i.tip t))
    (hv : ContDiffAt ℝ (depth θ) v.g (i.tip t)) :
    HasDerivAt (fun c : ℝ => (i + c • v).field t) (i.dfield v t) 0 := by
  have hh : (i.lens (depth θ) t).Fine := by rwa [Lens.Fine, view_lens]
  simp_rw [LocatorAPI.field]
  rw [LocatorAPI.dfield hv]
  have hd := (LocatorAPI.smooth hθ hh).differentiableAt (by simp)
  let f (c : ℝ) := (i + c • v).lens (depth θ) t
  rw [show i.lens (depth θ) t = f 0 from by simp [f]] at hd ⊢
  exact hd.hasFDerivAt.comp_hasDerivAt _ (lens_var h hv)

theorem cd_field (hθ : θ.Valid) {k T}
    (hf : i.Fine T) (h : i.Class (k + depth θ) T) (hq : i.QClass k T) (ht : t ∈ T) :
    ContDiffAt ℝ k i.field t := by
  rw [show i.field = _ from funext (LocatorAPI.field i)]
  exact ((LocatorAPI.smooth hθ (hf.lens ht)).of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.2 le_top)).comp t
    (cd_lens (h.tip ht) (hq _ ht))

end Input

end Cusp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
