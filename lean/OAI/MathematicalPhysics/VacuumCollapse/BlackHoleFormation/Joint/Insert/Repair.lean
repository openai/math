module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert.Glue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Adj
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatchFlat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSmoothGlue
import Mathlib.Analysis.Matrix.PosDef

/-!
# Tools for supported patching and gluing

Bundles the solver of `Solver.lean` for our uses.
* `solve_target`: in smooth families at a parameter germ.
* `prescribe`: specialization near flat space. Request an arbitrary residual
  on a disk; push moment imbalances to an outer buffer annulus.
* `Zipper`: sew two vacuum solutions. Interpolate on a thin shell; then
  correct on a longer shell where a witness gives unobstructed solvability.
  The same zipper works for all sufficiently small inputs (made precise
  qualitatively, via convergence), and works for smooth families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
namespace Joint.Insert
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Function _root_.Filter _root_.Set SmoothBranching.Constraint SmoothBranching.ADS.Patch
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 3

/-! ## Preliminaries -/

private theorem Witness.detects [ADS.Patch.API] {w : Data} {D : Set (V 3)}
    (h : Witness w D) (hd : ADS.Patch.Region D)
    (hw : ADS.Patch.Good (interior D) w) :
    ADS.Patch.Detects 0 w D ⊥ := by
  obtain ⟨_, o, n, s, h⟩ := h
  exact ADS.Patch.API.none hd hw o n s h

theorem region_shell [ADS.Patch.API] (c : V 3) {a b : ℝ}
    (hb : 0 < b) (hab : a < b) : ADS.Patch.Region (shell c a b) := by
  have h := ADS.Patch.API.shell hb hab
  refine ⟨compact_shell .., ?_, fun x hx => ?_⟩
  · change IsConnected (interior (Homeomorph.subRight c ⁻¹' ADS.Patch.shell a b))
    rw [← Homeomorph.preimage_interior, Homeomorph.isConnected_preimage]
    exact h.interior_connected
  · obtain ⟨v, hv⟩ := h.cone (x - c) hx
    refine ⟨v, ?_⟩
    have ct : Continuous (fun z : V 3 × V 3 => (z.1 - c, z.2)) :=
      (continuous_fst.sub continuous_const).prodMk continuous_snd
    filter_upwards [(ct.tendsto (x, v)).eventually hv] with z hz
    intro hzD t ht
    change _ - c ∈ ADS.Patch.shell a b
    rw [add_sub_right_comm]
    exact hz hzD t ht

theorem res_iff {u : Data} {x : X} (h : u.ValidAt x) :
    Res 0 u x = 0 ↔ u.VacAt x := by
  rw [res_zero_at _ h, mul_zero]
  exact ⟨fun e => ⟨h, e.1, e.2⟩, fun e => ⟨e.ham, e.mom⟩⟩

theorem res_vacuum {u : Data} (h : u.SmoothVac) : Res 0 u = 0 :=
  funext fun x => (res_iff (h.vac x).toValidAt).mpr (h.vac x)

section smooth
open SmoothBranching.ADS.Patch.Secant
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem joint_j {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → V 3 → F} {x : E × V 3}
    (h : ContDiffAt ℝ ∞ (uncurry u) x) :
    ContDiffAt ℝ ∞ (uncurry (fun p => j (u p))) x := by
  have ha : ContDiffAt ℝ ∞ (fun z : E × V 3 => fderiv ℝ (u z.1) z.2) x :=
    ContDiffAt.fderiv (f := fun z => u z.1)
      (h.comp (x, x.2) (f := fun z => (z.1.1, z.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd (by simp)
  exact h.prodMk (contDiffAt_pi.2 fun _ => ha.clm_apply contDiffAt_const)

private theorem joint_res [Change.API] {S : Set E} {U : Set (V 3)}
    (hS : IsOpen S) (hU : IsOpen U) {v : E → Data}
    (hv : ∀ p ∈ S, Good U (v p))
    (hj : ContDiffOn ℝ ∞ (uncurry v) (S ×ˢ U)) (Λ : ℝ) :
    ContDiffOn ℝ ∞ (uncurry (fun p => Res Λ (v p))) (S ×ˢ U) := by
  intro x hx
  let f (x : E × V 3) := (Λ, j (j (v x.1)) x.2)
  have hh := eval_cd (f x) ((hv _ hx.1).valid _ hx.2).pos.det_pos
  have hhf : ContDiffAt ℝ ∞ f x := contDiffAt_const.prodMk (joint_j
    (joint_j (hj.contDiffAt ((hS.prod hU).mem_nhds hx))))
  refine ((hh.comp x hhf).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(hS.prod hU).mem_nhds hx] with y hy
  exact (eval_j Λ (hv _ hy.1) hU hy.2).symm

end smooth

variable {w : Data}

theorem base_good (hw : w.SmoothVac) (U : Set (V 3)) : Good U w :=
  ⟨hw.cd.contDiffOn, fun x _ => (hw.vac x).toValidAt⟩

/-! ## Filter and family version of patch solver -/

variable {D U : Set X} {S : Submodule ℝ Source}

/-- Solver on D. Convergence to base is required on the open superset U. -/
private structure Tool (w : Data) (D U : Set X) (S : Submodule ℝ Source) where
  ok : Data → Source → Prop
  solve : Data → Source → Data
  good {d r} (h : ok d r) : Good univ (solve d r)
  agree {d r} (h : ok d r) : EqOn (solve d r) d Dᶜ
  res {d r} (h : ok d r) : Res 0 (solve d r) - r ∈ S
  reset {d r} (h : ok d r) (e : r = Res 0 d) : solve d r = d
  smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (op : IsOpen P)
    {d : E → Data} {r : E → Source}
    (h : ∀ p ∈ P, ok (d p) (r p))
    (cd : ContDiffOn ℝ ∞ (uncurry d) (P ×ˢ univ))
    (cr : ContDiffOn ℝ ∞ (uncurry r) (P ×ˢ univ)) :
    ContDiffOn ℝ ∞ (uncurry fun p => solve (d p) (r p)) (P ×ˢ univ)
  ready {I : Type} {l : Filter I} {d : I → Data} {r : I → Source}
    (h : ∀ᶠ i in l, Good univ (d i) ∧ ContDiff ℝ ∞ (r i) ∧ EqOn (r i) (Res 0 (d i)) Dᶜ)
    (td : TendsCOn ∞ l d w U) (tr : TendsCOn ∞ l r (Res 0 w) D) :
    (∀ᶠ i in l, ok (d i) (r i)) ∧ TendsCOn ∞ l (fun i => solve (d i) (r i)) w U

private lemma tool [SecondAPI] [Change.API] [Ell.API]
    (reg : Region D) (o : IsOpen U) (sub : D ⊆ U)
    (base : Good univ w) (det : Detects 0 w D S) :
    Nonempty (Tool w D U S) := by
  obtain ⟨A, oa, da, au, ca⟩ :=
    exists_open_between_and_isCompact_closure reg.compact o sub
  have restrict {d} (g : Good univ d) : Good A d :=
    ⟨g.smooth.mono (subset_univ _), fun x _ => g.valid x trivial⟩
  obtain ⟨δ, pos, corr, sol⟩ := SmoothPatch.solve reg oa da (restrict base) det
  let z d r := d + corr 0 d (r - Res 0 d)
  let ok d r := Good univ d ∧ Small 0 w D A δ 0 d (r - Res 0 d)
  have eq {d r} (h : ok d r) : EqOn (z d r) d Dᶜ := by
    intro x hx
    exact add_eq_left.mpr (by_contra fun ne => hx (sol.supp h.2 ne))
  refine ⟨⟨ok, z, ?_, eq, ?_, ?_, ?_, ?_⟩⟩
  · intro d r h
    refine ⟨h.1.smooth.add (sol.smooth h.2).contDiffOn, fun x hx => ?_⟩
    by_cases a : x ∈ D
    · exact (sol.good h.2).valid x (da a)
    · exact (h.1.valid x hx).congr (eq h a)
  · intro d r h
    simpa only [sub_sub_sub_cancel_right] using sol.col h.2
  · rintro d r ⟨-, h⟩ rfl
    unfold z
    rw [sub_self] at h ⊢
    rw [sol.zero h, add_zero]
  · intro E _ _ _ _ op _ _ h cd cr
    have cf := cr.sub (joint_res op isOpen_univ (fun p hp => (h p hp).1) cd 0)
    exact cd.add (sol.joint op (fun p hp => (h p hp).2) contDiffOn_const
      (cd.mono (prod_mono_right (subset_univ _))) cf)
  · intro I l d r h td tr
    let f i := r i - Res 0 (d i)
    have tf : TendsCOn ∞ l f 0 D := by
      rw [← sub_self (Res 0 w)]
      exact fun x hx => (tr x hx).sub (res_tendsCAt le_rfl isOpen_univ (mem_univ x) base
        (h.mono fun _ hi => hi.1) (td x (sub hx)) tendsto_const_nhds)
    have td' := td.mono au
    have low : (↑(10 : ℕ) : ℕ∞ω) ≤ ∞ := by decide
    have hit : ∀ᶠ i in l, ok (d i) (r i) := by
      filter_upwards [h, cBall_sub ca (td'.of_le low) pos, cBall_zero reg.compact
        (tf.of_le low) pos] with i hi hv hf
      have s : support (f i) ⊆ D :=
        fun _ hx => by_contra fun hn => hx (sub_eq_zero.mpr (hi.2.2 hn))
      exact ⟨hi.1, by simpa using pos.le, restrict hi.1, hv.restrict subset_closure,
        hi.2.1.sub (contDiffOn_univ.mp (hi.1.res_cd isOpen_univ 0)),
        s, cBall_univ hf reg.compact.isClosed s⟩
    have h0 : Small 0 w D A δ 0 w 0 :=
      ⟨by simpa using pos.le, restrict base, by rw [sub_self]; exact PDE.CBall.zero.mono pos.le,
        contDiff_const, by simp, PDE.CBall.zero.mono pos.le⟩
    have tc := sol.tendsCOn le_rfl reg.compact ca (fun x hx => (td' x hx).contDiffAt)
      (Λ := fun _ => 0) (hit.mono fun _ e => e.2) h0 tendsto_const_nhds td' tf
    rw [sol.zero h0] at tc
    refine ⟨hit, fun x hx => ?_⟩
    rw [← add_zero w]
    exact (td x hx).add (tc x trivial)

/-! ## Smooth interpolation -/

section
def mix (φ : V 3 → ℝ) (u v : Data) : Data :=
  fun x => φ x • u x + (1 - φ x) • v x

variable {φ : V 3 → ℝ} {u v : Data} {x : V 3}

private theorem mix_one (h : φ x = 1) : mix φ u v x = u x := by simp [mix, h]

private theorem mix_zero (h : φ x = 0) : mix φ u v x = v x := by simp [mix, h]

theorem mix_same : mix φ u u = u := by
  funext x
  simp [mix, ← add_smul]

theorem valid_mix (hφ : φ x ∈ Icc (0 : ℝ) 1) (hu : u.ValidAt x) (hv : v.ValidAt x) :
    (mix φ u v).ValidAt x := by
  rcases hφ.1.eq_or_lt with p|p
  · exact hv.congr (mix_zero p.symm)
  rcases hφ.2.eq_or_lt with q|q
  · exact hu.congr (mix_one q)
  exact ⟨(hu.pos.smul p).add (hv.pos.smul (sub_pos.mpr q)),
    (hu.symm.smul (φ x)).add (hv.symm.smul (1 - φ x))⟩
end

variable {v : Data}

/-- Smooth interpolation weights on an open cover. Weight one near the exclusively
left zone; weight zero near the exclusively right zone. -/
structure Mask (U V' : Set (V 3)) (φ : V 3 → ℝ) : Prop where
  left : IsOpen U
  right : IsOpen V'
  cover : ∀ x, x ∈ U ∨ x ∈ V'
  cd : ContDiff ℝ ∞ φ
  range : ∀ x, φ x ∈ Icc 0 1
  one : ∀ x ∉ V', φ =ᶠ[𝓝 x] 1
  zero : ∀ x ∉ U, φ =ᶠ[𝓝 x] 0

namespace Mask
variable {T : Set (V 3)} {φ : V 3 → ℝ} {u : Data}

/-- Interpolation weights are available without geometric conditions on the sets. -/
theorem exists_mask (a : IsOpen U) (b : IsOpen T) (ab : ∀ x, x ∈ U ∨ x ∈ T) :
    ∃ φ, Mask U T φ := by
  have h := exists_smooth_cutoff Tᶜ Uᶜ
  rw [a.isClosed_compl.closure_eq, b.isClosed_compl.closure_eq] at h
  obtain ⟨φ, r, d, i, j⟩ := h
  have s (x) : x ∉ Tᶜ ∩ Uᶜ := fun h => h.2 ((ab x).resolve_right h.1)
  exact ⟨_, a, b, ab, contDiff_iff_contDiffAt.mpr (fun x => d x (s x)), r,
    fun x h => i x h (fun g => s x ⟨h, g⟩), fun x h => j x h (fun g => s x ⟨g, h⟩)⟩

theorem left_eq (m : Mask U T φ) {x} (hx : x ∉ T) :
    mix φ u v =ᶠ[𝓝 x] u :=
  (m.one _ hx).mono fun _ h => mix_one h

theorem right_eq (m : Mask U T φ) {x} (hx : x ∉ U) :
    mix φ u v =ᶠ[𝓝 x] v :=
  (m.zero _ hx).mono fun _ h => mix_zero h

private theorem split (m : Mask U T φ) (x : V 3) :
    x ∈ U ∩ T ∨
    (x ∈ U ∧ ∀ᶠ y in 𝓝 x, ∀ u v, mix φ u v y = u y) ∨
    (x ∈ T ∧ ∀ᶠ y in 𝓝 x, ∀ u v, mix φ u v y = v y) := by
  by_cases a : x ∈ U
  · by_cases b : x ∈ T
    · exact .inl ⟨a, b⟩
    exact .inr (.inl ⟨a, (m.one _ b).mono fun _ h _ _ => mix_one h⟩)
  exact .inr (.inr ⟨(m.cover x).resolve_left a,
    (m.zero _ a).mono fun _ h _ _ => mix_zero h⟩)

private theorem mix_at [SecondAPI] (m : Mask U T φ) (hu : SmoothVacOn U u) (hv : SmoothVacOn T v)
    (x : V 3) :
    ContDiffAt ℝ ∞ (mix φ u v) x ∧ (mix φ u v).ValidAt x ∧
    (x ∉ U ∩ T → (mix φ u v).VacAt x) := by
  have h {S z} (ho : IsOpen S) (hz : SmoothVacOn S z)
      (xs : x ∈ S) (e : mix φ u v =ᶠ[𝓝 x] z) :=
    And.intro ((hz.cd.contDiffAt (ho.mem_nhds xs)).congr_of_eventuallyEq e) ((hz.vac _ xs).congr e)
  rcases m.split x with hx | ⟨a, e⟩ | ⟨b, e⟩
  · have cu := hu.cd.contDiffAt (m.left.mem_nhds hx.1)
    have cv := hv.cd.contDiffAt (m.right.mem_nhds hx.2)
    exact ⟨(m.cd.contDiffAt.smul cu).add ((contDiffAt_const.sub m.cd.contDiffAt).smul cv),
      valid_mix (m.range x) (hu.vac _ hx.1).toValidAt (hv.vac _ hx.2).toValidAt,
      fun n => (n hx).elim⟩
  · obtain ⟨c, v⟩ := h m.left hu a (e.mono fun _ h => h u v)
    exact ⟨c, v.toValidAt, fun _ => v⟩
  · obtain ⟨c, v⟩ := h m.right hv b (e.mono fun _ h => h u v)
    exact ⟨c, v.toValidAt, fun _ => v⟩

private theorem ready [SecondAPI] (m : Mask U T φ) (h : U ∩ T ⊆ D)
    (hu : SmoothVacOn U u) (hv : SmoothVacOn T v) :
    Good univ (mix φ u v) ∧ ∀ x ∉ D, (mix φ u v).VacAt x := by
  have p := m.mix_at hu hv
  exact ⟨⟨fun x _ => (p x).1.contDiffWithinAt, fun x _ => (p x).2.1⟩,
    fun x n => (p x).2.2 fun hx => n (h hx)⟩

private theorem joint (m : Mask U T φ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (ho : IsOpen S) {f g : E → Data}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (S ×ˢ U))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (S ×ˢ T)) :
    ContDiffOn ℝ ∞ (uncurry (fun p => mix φ (f p) (g p))) (S ×ˢ univ) := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  have h := (m.cd.comp contDiff_snd).contDiffAt (x := x)
  have a (hu : x.2 ∈ U) := hf.contDiffAt ((ho.prod m.left).mem_nhds (x := x) ⟨hx.1, hu⟩)
  have b (hv : x.2 ∈ T) := hg.contDiffAt ((ho.prod m.right).mem_nhds (x := x) ⟨hx.1, hv⟩)
  rcases m.split x.2 with z | ⟨z, e⟩ | ⟨z, e⟩
  · exact (h.smul (a z.1)).add ((contDiffAt_const.sub h).smul (b z.2))
  · exact (a z).congr_of_eventuallyEq
      (((continuous_snd.tendsto x).eventually e).mono fun y hy => hy (f y.1) (g y.1))
  · exact (b z).congr_of_eventuallyEq
      (((continuous_snd.tendsto x).eventually e).mono fun y hy => hy (f y.1) (g y.1))

private theorem tends (m : Mask U T φ)
    {I : Type} {l : Filter I} {f g : I → Data} {x : V 3}
    (hf : x ∈ U → TendsCAt ∞ l f w x)
    (hg : x ∈ T → TendsCAt ∞ l g w x) :
    TendsCAt ∞ l (fun i => mix φ (f i) (g i)) w x := by
  rcases m.split x with z | ⟨z, e⟩ | ⟨z, e⟩
  · rw [← mix_same (φ := φ) (u := w)]
    exact (m.cd.contDiffAt.tendsCAt.smul (hf z.1)).add
      (((contDiff_const.sub m.cd).contDiffAt.tendsCAt).smul (hg z.2))
  · refine (hf z).congr ?_ .rfl
    filter_upwards [tendsto_snd.eventually e] with y hy
    exact (hy _ _).symm
  · refine (hg z).congr ?_ .rfl
    filter_upwards [tendsto_snd.eventually e] with y hy
    exact (hy _ _).symm

end Mask

def disk (r : ℝ) := {x : X | rad x < r}

lemma disk_open {r} : IsOpen (disk r) :=
  isOpen_lt continuous_rad continuous_const

lemma radial_mask {a b : ℝ} (h : a < b) :
    ∃ φ, Mask (disk b) {x | a < rad x} φ :=
  Mask.exists_mask disk_open (isOpen_lt continuous_const continuous_rad) fun _ =>
    or_iff_not_imp_left.mpr fun n => lt_of_lt_of_le h (not_lt.mp n)

/-! ## Smooth-family prescription -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Nice (u : E → Data) (p : E) : Prop extends Good univ (u p) where
  joint : ∀ x, ContDiffAt ℝ ∞ (uncurry u) (p, x)

def SmoothSource (r : E → Source) (p : E) : Prop :=
  ∀ x, ContDiffAt ℝ ∞ (uncurry r) (p, x)

variable [Change.API]

lemma smooth_res {u : E → Data} (h : ∀ᶠ p in 𝓝 0, Nice u p) :
    ∀ᶠ p in 𝓝 0, SmoothSource (fun p => Res 0 (u p)) p := by
  obtain ⟨s, hs, o, z⟩ := mem_nhds_iff.mp h
  have c := joint_res o isOpen_univ (fun _ hp => (hs hp).toGood)
    (fun x hx => ((hs hx.1).joint x.2).contDiffWithinAt) 0
  filter_upwards [o.mem_nhds z] with p hp x
  exact c.contDiffAt ((o.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)

variable [FiniteDimensional ℝ E] [SecondAPI] [Ell.API]

theorem solve_target (hd : Region D) {u : E → Data} {r : E → Source}
    (det : Detects 0 (u 0) D S) (rz : r 0 = Res 0 (u 0))
    (hu : ∀ᶠ p in 𝓝 0, Nice u p)
    (hr : ∀ᶠ p in 𝓝 0, SmoothSource r p)
    (eq : ∀ᶠ p in 𝓝 0, EqOn (r p) (Res 0 (u p)) Dᶜ) :
    ∃ v : E → Data, ∀ᶠ p in 𝓝 0,
      Nice v p ∧ EqOn (v p) (u p) Dᶜ ∧
      (r p = Res 0 (u p) → v p = u p) ∧ Res 0 (v p) - r p ∈ S := by
  have g := hu.self_of_nhds
  obtain ⟨t⟩ := tool hd isOpen_univ (subset_univ _) g.toGood det
  have tu : TendsCOn ∞ (𝓝 0) u (u 0) univ :=
    fun _ _ => ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).post (g.joint _)
  have tr : TendsCOn ∞ (𝓝 0) r (r 0) D :=
    fun _ _ => ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).post (hr.self_of_nhds _)
  rw [rz] at tr
  have hit := (t.ready (by
    filter_upwards [hu, hr, eq] with p u r e
    exact ⟨u.toGood, contDiff_iff_contDiffAt.mpr (fun x =>
      (r x).comp x (contDiffAt_const.prodMk contDiffAt_id)), e⟩) tu tr).1
  obtain ⟨P, sub, op, o⟩ := mem_nhds_iff.mp (hit.and (hu.and hr))
  have c := t.smooth op (fun _ hp => (sub hp).1)
    (fun _ hx => ((sub hx.1).2.1.joint _).contDiffWithinAt)
    (fun _ hx => ((sub hx.1).2.2 _).contDiffWithinAt)
  refine ⟨fun p => t.solve (u p) (r p), ?_⟩
  filter_upwards [op.mem_nhds o, hit] with p hp h
  exact ⟨⟨t.good h, fun x => c.contDiffAt ((op.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)⟩,
    t.agree h, t.reset h, t.res h⟩

end

private lemma detect_mono [Change.API] {Λ : ℝ} {w : Data} {D D' : Set (V 3)} {S : Submodule ℝ Source}
    (hs : Detects Λ w D S) (h : Region D) (h' : Region D') (sub : D ⊆ D') (hw : Good (interior D') w) :
    Detects Λ w D' S where
  cols g hg := ⟨(hs.cols g hg).1, (hs.cols g hg).2.trans (interior_mono sub)⟩
  detects y hy test := by
    obtain ⟨x, hx⟩ := h.interior_connected.nonempty
    have hz := hs.detects y (hy.mono (interior_mono sub)) test
    refine Adj.vanish_local hy isOpen_interior ?_ h'.interior_connected.isPreconnected
      Subset.rfl (interior_mono sub hx) (hz.eventuallyEq_of_mem (isOpen_interior.mem_nhds hx))
    intro p hp q
    exact Adj.cd_coef (k := 1)
      ((hw.smooth.contDiffAt (isOpen_interior.mem_nhds hp)).of_le (by decide))
      (hw.valid _ hp).pos.det_pos q

section

variable [Change.API] [SecondAPI] [Ell.API] [ADS.Patch.API]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Given a smooth family at Euclidean data, prescribe its residual
on the radius-two disk. Members already correct through radius four
are left untouched. -/
theorem prescribe {u : E → Data} {r : E → Source}
    (z : u 0 = Data.euclidean) (rz : r 0 = Res 0 (u 0))
    (hu : ∀ᶠ p in 𝓝 0, Nice u p)
    (hr : ∀ᶠ p in 𝓝 0, SmoothSource r p) :
    ∃ v : E → Data, ∀ᶠ p in 𝓝 0,
      Nice v p ∧ EqOn (Res 0 (v p)) (r p) (disk 2) ∧
      (EqOn (Res 0 (u p)) (r p) (disk 4) → v p = u p) := by
  have reg : Region (ADS.Patch.shell 0 4) := ADS.Patch.API.shell (by norm_num) (by norm_num)
  have out : Region (ADS.Patch.shell 2 4) := ADS.Patch.API.shell (by norm_num) (by norm_num)
  obtain ⟨S, hs⟩ := ADS.Patch.API.flat out
  have det := detect_mono hs.detection out reg (fun _ h => ⟨rad_nonneg _, h.2⟩) (good_euclidean _)
  rw [← z] at det
  obtain ⟨φ, m⟩ := radial_mask (show (2 : ℝ) < 4 by norm_num)

  -- Cut off residual increment within radius four.
  let f p x := Res 0 (u p) x + φ x • (r p x - Res 0 (u p) x)
  have cf : ∀ᶠ p in 𝓝 0, SmoothSource f p :=
    (hr.and (smooth_res hu)).mono fun _ h x =>
      (h.2 x).add ((m.cd.comp contDiff_snd).contDiffAt.smul ((h.1 x).sub (h.2 x)))
  have off p {x} (hx : x ∉ disk 4) : f p x = Res 0 (u p) x := by
    simp [f, show φ x = 0 from (m.zero x hx).eq_of_nhds]
  have same {p} (h : EqOn (Res 0 (u p)) (r p) (disk 4)) : f p = Res 0 (u p) := by
    funext x
    by_cases hx : x ∈ disk 4
    · simp [f, h hx]
    exact off p hx

  obtain ⟨v, hv⟩ := solve_target reg det (same (fun _ _ => congrFun rz.symm _)) hu cf
    (.of_forall fun p x hx => off p (fun h => hx ⟨rad_nonneg _, le_of_lt h⟩))
  refine ⟨v, hv.mono ?_⟩
  rintro p ⟨g, -, e, res⟩
  refine ⟨g, fun x (hx : rad x < 2) => ?_, fun h => e (same h)⟩
  have h : (Res 0 (v p) - f p) x = 0 := by
    by_contra hn
    exact hx.not_ge (interior_subset
      ((hs.detection.cols _ res).2 (subset_tsupport _ hn))).1
  refine (sub_eq_zero.mp h).trans ?_
  have px : φ x = 1 := (m.one x hx.not_gt).eq_of_nhds
  simp [f, px]

end

/-! ## Sewing across an annulus -/

def inside (c : V 3) (r : ℝ) := {x | rad (x - c) < r}
def outside (c : V 3) (r : ℝ) := {x | r < rad (x - c)}

lemma open_inside (c r) : IsOpen (inside c r) :=
  isOpen_lt (continuous_rad.comp (continuous_id'.sub continuous_const)) continuous_const

lemma open_outside (c r) : IsOpen (outside c r) :=
  isOpen_lt continuous_const (continuous_rad.comp (continuous_id'.sub continuous_const))

/-- Join two vacuum pairs across a shell: one given inside R, one outside a.
Sew on [a,b]. To stay within the zipper's scope both pairs need to be sufficiently
close to w; we package the zipper with a qualitative guarantee for nets. U is
where convergence to w is needed: it will cover [a,b]. -/
structure Zipper (w : Data) (c : V 3) (a b R : ℝ) (U : Set (V 3)) where
  fit : Data → Data → Prop
  join : Data → Data → Data
  fits {f g} (h : fit f g) :
    (join f g).SmoothVac ∧ EqOn (join f g) f (inside c a) ∧ EqOn (join f g) g (outside c b)
  smooth {d : ℕ} {P : Set (V d)} (op : IsOpen P) {f g : V d → Data}
    (h : ∀ p ∈ P, fit (f p) (g p))
    (cf : ContDiffOn ℝ ∞ (uncurry f) (P ×ˢ inside c R))
    (cg : ContDiffOn ℝ ∞ (uncurry g) (P ×ˢ outside c a)) :
    ContDiffOn ℝ ∞ (uncurry fun p => join (f p) (g p)) (P ×ˢ univ)
  ready {I : Type} {l : Filter I} {f g : I → Data}
    (hf : ∀ᶠ i in l, SmoothVacOn (inside c R) (f i))
    (hg : ∀ᶠ i in l, SmoothVacOn (outside c a) (g i))
    (tf : TendsCOn ∞ l f w (U ∩ inside c R))
    (tg : TendsCOn ∞ l g w (U ∩ outside c a)) :
    (∀ᶠ i in l, fit (f i) (g i)) ∧ TendsCOn ∞ l (fun i => join (f i) (g i)) w U

variable [Change.API] [SecondAPI] [ADS.Patch.API] [Ell.API]

lemma zipper {c : V 3} {a b R : ℝ}
    (ha : 0 < a) (hab : a < b) (haR : a < R)
    (hw : w.SmoothVac) (wit : Witness w (shell c a b))
    (op : IsOpen U) (sub : shell c a b ⊆ U) :
    Nonempty (Zipper w c a b R U) := by
  let L := inside c (min R b)
  have cover (x) : x ∈ L ∨ x ∈ outside c a := or_iff_not_imp_right.mpr fun h =>
    lt_of_le_of_lt (not_lt.mp h) (lt_min haR hab)
  obtain ⟨φ, m⟩ := Mask.exists_mask (open_inside ..) (open_outside ..) cover
  have split {x} (h : x ∈ L) : rad (x - c) < R ∧ rad (x - c) < b := lt_min_iff.mp h
  have side : L ⊆ inside c R := fun _ hx => (split hx).1
  have overlap : L ∩ outside c a ⊆ shell c a b := fun _ hx =>
    ⟨le_of_lt hx.2, (split hx.1).2.le⟩

  have reg := region_shell c (ha.trans hab) hab
  obtain ⟨t⟩ := tool reg op sub (base_good hw _) (wit.detects reg (base_good hw _))
  refine ⟨⟨fun f g => t.ok (mix φ f g) 0, fun f g => t.solve (mix φ f g) 0, ?_, ?_, ?_⟩⟩
  · intro f g h
    refine ⟨⟨contDiffOn_univ.mp (t.good h).smooth, fun x => ?_⟩, fun x (hx : rad (x - c) < a) => ?_,
      fun x (hx : b < rad (x - c)) => ?_⟩
    · have e := t.res h
      rw [sub_zero, Submodule.mem_bot] at e
      exact (res_iff ((t.good h).valid x trivial)).mp (congrFun e x)
    · exact (t.agree h (show x ∉ shell c a b from fun h => hx.not_ge h.1)).trans
        (m.left_eq hx.not_gt).eq_of_nhds
    · exact (t.agree h (show x ∉ shell c a b from fun h => hx.not_ge h.2)).trans
        (m.right_eq fun h => hx.not_gt (split h).2).eq_of_nhds
  · intro _ _ op _ _ h cf cg
    exact t.smooth op h (m.joint op (cf.mono (prod_mono_right side)) cg) contDiffOn_const
  · intro I l f g hf hg tf tg
    refine t.ready ?_ (fun x hx =>
      m.tends (fun hy => tf x ⟨hx, side hy⟩) (fun hy => tg x ⟨hx, hy⟩)) ?_
    · filter_upwards [hf, hg] with i hf hg
      have h := m.ready overlap (hf.mono side) hg
      exact ⟨h.1, contDiff_const, fun x hx =>
        ((res_iff (h.1.valid x trivial)).mpr (h.2 x hx)).symm⟩
    · rw [res_vacuum hw]
      exact fun _ _ => tendsCAt_fixed

theorem glueAPI : GlueAPI where
  zip ha hab haR hw wit _ _ _ hv ht := by
    obtain ⟨z⟩ := zipper ha hab haR hw wit isOpen_univ (subset_univ _)
    obtain ⟨hit, tz⟩ := z.ready hv (.of_forall fun _ => hw.on _) (ht.mono inter_subset_right)
      (fun _ _ => hw.cd.contDiffAt.tendsCAt)
    exact ⟨_, tz, hit.mono fun _ h => z.fits h⟩

end Joint.Insert
end

namespace Assembly.Joint
attribute [scoped instance] BlackHoleFormation.Joint.Insert.glueAPI
end Assembly.Joint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
