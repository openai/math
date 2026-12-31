module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Calc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Untrimming, and proof of the reduction tools
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section

noncomputable section
section
namespace Engine.Solver
open scoped VacuumCollapse.Extensions.Matrix

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

open Ax Chart Reduced Filter

open Ell.Reg Ultra

lemma good_lt {α} (ha : Goodα α) : α ∈ Set.Ioo 0 1 :=
  ⟨ha.1,ha.2.trans_lt (by norm_num)⟩

lemma good_le {α} (ha : Goodα α) : α ∈ Set.Icc 0 1 :=
  ⟨ha.1.le,(good_lt ha).2.le⟩

variable {α : ℝ} {n : ℕ} {k : Rank}

/-! ## Local helpers -/

section

variable {x y : V 4} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma pre (ha : Goodα α) {f : Hy (V 4 → E)} (hf : HAt α n y f)
    {p : V 4 → V 4} (hp : ContDiffAt ℝ ∞ p x) (e : p x = y) :
    HAt α n x (fun z => f (p z)) := by
  subst y
  refine hf.precomp_near (good_le ha) (hp.of_le (WithTop.coe_le_coe.mpr le_top)) (fun _ => (halo_std _ _).mp)
    fun _ h => (halo_std _ _).mpr (((halo_std _ _).mp h).map hp.continuousAt)

lemma hAt_x (ha : Goodα α) : HAt α n x (fun y => y) :=
  hAt_of_cd (good_le ha) contDiffAt_id

variable {X : Hy (V 4)} {f : Hy (V 4 → E)}

lemma bnd_limit [FiniteDimensional ℝ E] {x : Hy E} (h : ‖x‖ ≲ 1) :
    ∃ a : E, Near (𝓝 a) x := by
  obtain ⟨c,_,e⟩ := h
  exact exists_near_of_norm_le (C := c) (by simpa using e)

lemma hlimit [FiniteDimensional ℝ E] (hf : HAt α n X f) :
    ∃ a : E, Near (𝓝 a) (f X) :=
  bnd_limit (hf.val _ (.refl _))

lemma post (ha : Goodα α) (hf : HAt α n X f) {a : E}
    (la : Near (𝓝 a) (f X)) {p : E → F} (hp : ContDiffAt ℝ ∞ p a) :
    HAt α n X (fun z => p (f z)) :=
  hf.postcomp_near (hp.of_le (WithTop.coe_le_coe.mpr le_top)) fun _ hz =>
    (halo_std _ _).mp (((halo_std _ _).mpr la).trans (hf.halo ha.1 (.refl _) hz hz))

lemma post_xy (ha : Goodα α) [FiniteDimensional ℝ E] (hf : HAt α n x f)
    {p : V 4 × E → F} (hp : ∀ a, ContDiffAt ℝ ∞ p (x,a)) :
    HAt α n x (fun z => p (z,f z)) := by
  obtain ⟨a,l⟩ := hlimit hf
  exact post ha ((hAt_x ha).prodMk hf) ((Near.const x).prodMk l) (hp a)
end

/-! ## Untrimming -/

/-- The trimmed charts cover by their interiors, so a property which is
equivalent at corresponding points and known in the trims holds everywhere. -/
lemma via_core_overlap {P Q : V 4 → Prop}
    (link : ∀ x ∈ overlap, P x ↔ Q (whirl x))
    (r : ∀ x, 2.1 < srad x → srad x < 2.2 → P x)
    (w : ∀ y, rho y < 0.15 → Q y) :
    (∀ x ∈ overlap, P x) ∧ (∀ y ∈ wickDom, Q y) := by
  constructor
  · intro x hx
    rcases lt_or_ge 2.1 (srad x) with h|h
    · exact r x h hx.2
    · exact (link _ hx).mpr (w _ (by rw [rho_whirl hx]; linarith))
  · intro y hy
    rcases lt_or_ge (rho y) 0.15 with h|h
    · exact w y h
    · obtain ⟨x,hx,rfl⟩ := whirl_surj hy (by linarith)
      rw [rho_whirl hx] at h
      exact (link _ hx).mp (r x (by linarith) hx.2)

lemma via_core {P Q : V 4 → Prop}
    (link : ∀ x ∈ overlap, P x ↔ Q (whirl x))
    (r : ∀ x, 2.1 < srad x → P x)
    (w : ∀ y, rho y < 0.15 → Q y) :
    (∀ x ∈ extDom, P x) ∧ (∀ y ∈ wickDom, Q y) := by
  obtain ⟨p,q⟩ := via_core_overlap link (fun x h _ => r x h) w
  refine ⟨fun x hx => ?_,q⟩
  rcases lt_or_ge 2.1 (srad x) with h|h
  · exact r x h
  · exact p x ⟨hx,by linarith⟩

lemma link_hAt (ha : Goodα α) {u : Hy (Pair k)} (h : Ev (Linked u)) (x) (hx : x ∈ overlap) :
    HAt α n x u.1 ↔ HAt α n (whirl x) u.2 := by
  have dx (y : Hy (V 4)) (hy : Halo x y) : Ev (y ∈ overlap) :=
    ((halo_std _ _).mp hy).mem (isOpen_overlap.mem_nhds hx)
  constructor
  · intro p
    have t := post_xy ha p (fun z => (cd_viaReal k hx z).of_le le_top)
    have t' : HAt α n x (fun y => u.2 (whirl y)) := by
      refine t.congrHalo fun y hy => ?_
      filter_upwards [h, dx y hy] with _ l hy
      exact l.viaReal hy
    obtain ⟨f,e,c,d⟩ := whirl_inverse hx
    refine (pre ha t' (c.of_le le_top) e).congrHalo fun y hy => ?_
    filter_upwards [((halo_std _ _).mp hy).ev d] with _ e using congrArg _ e
  · intro q
    have r := pre ha q ((cd_whirl hx.1).of_le le_top) rfl
    refine (post_xy ha r (fun z => (cd_viaWick k hx z).of_le le_top)).congrHalo fun y hy => ?_
    filter_upwards [h, dx y hy] with _ l hy
    exact l.viaWick hy

lemma trim_of_in {x} (h : 2.1 < srad x) : x ∈ boltTrim 0 := ⟨h.le, .inl rfl⟩

structure Same {k : Rank} (f g : Pair k) : Prop where
  real : Set.EqOn f.1 g.1 extDom
  wick : Set.EqOn f.2 g.2 wickDom

lemma same_link {f g : Pair k} (hf : Linked f) (hg : Linked g)
    (r : Set.EqOn f.1 g.1 (boltTrim 0)) (w : Set.EqOn f.2 g.2 wickTrim) :
    Same f g :=
  let t := via_core (fun _ => hf.iff_eq hg)
    (fun _ h => r (trim_of_in h)) (fun _ h => w h.le)
  ⟨fun _ => t.1 _,fun _ => t.2 _⟩

lemma det_pull {𝕜} [RCLike 𝕜] {J : Matrix (Fin 4) (Fin 4) 𝕜} (h : J.det ≠ 0) (m) :
    (Rank.m.pull J m).det ≠ 0 ↔ m.det ≠ 0 := by
  simp [Rank.pull_m,h]

lemma det_link {f : Pair .m} (hf : Linked f) {x} (hx : x ∈ overlap) :
    (f.1 x).det ≠ 0 ↔ (f.2 (whirl x)).det ≠ 0 := by
  rw [← det_pull (whirl_ne_complex hx),hf x hx,det_pull imag_ne]
  change _ ↔ (Complex.ofRealHom.mapMatrix (f.1 x)).det ≠ 0
  rw [← RingHom.map_det, Ne,Ne,map_eq_zero]

end Engine.Solver
end

section
open Engine

theorem reductionTheory [GaugeTheory] [ChartTheory] [Kerr.BLTheory] : ReductionTheory where
  natural_L := Proof.natural_L
  natural_red := Proof.natural_red
  natural_w := Proof.natural_w
  natural_b := Proof.natural_b
  natural_sym := Proof.natural_sym
  schwarz_regular h := Proof.schwarz_regular h
  bolt_regular h := Proof.bolt_regular h
  untrim ha h := Solver.via_core_overlap (Solver.link_hAt ha h)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.reductionTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
