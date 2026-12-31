module

public import OAI.MathematicalPhysics.NewtonianGravity.Fixed
public import OAI.MathematicalPhysics.NewtonianGravity.JoinConv

/-!
# Shadows of genuine passages

A small interface for limits of genuine passages, including convergence of all
derivatives on a fixed neighborhood and realization there. This is used with
several different filters and spin/scale conventions.

We also prove the area preservation of available shapes.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Density

open Filter Frm
open scoped Topology ContDiff FastNormed Pair PortCache FrameCache

variable {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {d : ℕ}

abbrev Genuine (S : Station) (α : ℝ) (j : P → ℝ)
    (F : P → Cross d) (l : Filter (P × Port d)) : Prop :=
  Cross.Realizes S.main S.main (fun _ => S.m) (fun _ => S.h) j α F l

structure Shadow (S : Station) (α : ι → ℝ) (j : ι → P → ℝ) (l : Filter ι)
    (z : P × Port d) (F : ι → P → Cross d) (G : P → Cross d) : Prop where
  conv : CConv ∞ l z (fun i x => F i x.1 x.2) (fun x => G x.1 x.2)
  patch : ∃ s ∈ 𝓝 z, ∀ᶠ i in l, Genuine S (α i) (j i) (F i) (𝓟 s)

namespace Shadow

variable {S : Station} {α : ι → ℝ} {j : ι → P → ℝ} {l : Filter ι}
  {z : P × Port d} {F : ι → P → Cross d} {G : P → Cross d}

variable (h : Shadow S α j l z F G)
include h

theorem eventually : ∀ᶠ x in 𝓝 z, Shadow S α j l x F G := by
  obtain ⟨s, hs, hF⟩ := h.patch
  filter_upwards [h.conv.eventually, eventually_eventually_nhds.mpr hs] with x hx hxs
  exact ⟨hx, s, hxs, hF⟩

theorem reindex {κ : Type*} {l' : Filter κ} {g : κ → ι} (hg : Tendsto g l' l) :
    Shadow S (fun i => α (g i)) (fun i => j (g i)) l' z (fun i => F (g i)) G := by
  obtain ⟨s, hs, hF⟩ := h.patch
  exact ⟨h.conv.reindex hg, s, hs, hg.eventually hF⟩

theorem genuine :
    ∀ᶠ w in l ×ˢ 𝓝 z, Genuine S (α w.1) (j w.1) (F w.1) (𝓝 w.2) := by
  obtain ⟨s, hs, hF⟩ := h.patch
  filter_upwards [tendsto_fst.eventually hF,
    tendsto_snd.eventually (eventually_eventually_nhds.mpr hs)] with w h₁ h₂
  exact h₁.mono (le_principal_iff.mpr h₂)

theorem patch_nhds : ∃ s ∈ 𝓝 z, ∀ᶠ i in l, Genuine S (α i) (j i) (F i) (𝓝ˢ s) := by
  obtain ⟨s, hs, hF⟩ := h.patch
  have le : 𝓝ˢ (interior s) ≤ 𝓟 s := by
    apply le_principal_iff.mpr
    exact eventually_nhdsSet_iff_forall.mpr fun _ hx => mem_interior_iff_mem_nhds.mp hx
  exact ⟨_, interior_mem_nhds.mpr hs, hF.mono fun _ a => a.mono le⟩

theorem diff : DifferentiableAt ℝ (G z.1) z.2 :=
  ((h.conv.contDiffAt.differentiableAt (by simp)).comp (f := fun y => (z.1, y)) z.2
    ((differentiableAt_const _).prodMk differentiableAt_id) :)

end Shadow

/-! ## For available shapes -/

variable {S : Station} {σs : ℕ → ℝ}

/-- Specialization to scaled passages with spin parameter. -/
abbrev LetterShadow (S : Station) (σs : ℕ → ℝ) :=
  Shadow (P := ℝ) (d := 3) S σs (fun n => (S.setup (σs n) 0).spin) atTop

variable {f : Shape}

/-- Identification of a center action as affine on a neighborhood. -/
abbrev Affine {Q : Type*} [TopologicalSpace Q] (F : Q → Cross 3) (f : Q × Pair → Frm)
    (z : Q × Port 3) : Prop :=
  ∀ᶠ w in 𝓝 z, (F w.1 w.2).1 = (f (w.1, w.2.2)).action w.2.1

theorem Available.shadow (hf : Available S σs f) (x : Center 3) :
    ∃ F G, LetterShadow S σs (1, x, 0) F G ∧ Affine G f (1, x, 0) := by
  obtain ⟨G, F, eq, conv, patch⟩ := hf.approx x
  exact ⟨F, G, ⟨conv, patch⟩, eq⟩

/-- An affine center action gives both exact derivative block and frame pushforward. -/
theorem block_affine {G : Cross 3} {x : Center 3} {b : Pair} {g : Frm}
    (d : DifferentiableAt ℝ G (x, b))
    (eq : ∀ᶠ y in 𝓝 x, (G (y, b)).1 = g.action y) :
    G.block (x, b) = FrmLin.full g.2 :=
  (Cross.hasFDerivAt_block d).unique ((g.hasFDeriv_action x).congr_of_eventuallyEq eq)

theorem push_affine {G : Cross 3} {p : Frm} {b : Pair} {g : Frm}
    (d : DifferentiableAt ℝ G (p.pt b))
    (eq : ∀ᶠ y in 𝓝 (p.1, 0), (G (y, b)).1 = g.action y) :
    G.push p b = g ⊚ p := by
  rw [Cross.push, Frm.pt, eq.self_of_nhds, block_affine d eq, FrmLin.restrict_full]
  rfl

section
variable {α : ι → ℝ} {j : ι → P → ℝ} {l : Filter ι}
  {F : ι → P → Cross 3} {G : P → Cross 3}
  {u : P} {p : Frm} {b : Pair}

theorem Shadow.push_limit (h : Shadow S α j l (u, p.pt b) F G) :
    Tendsto (fun i => (F i u).push p b) l (𝓝 ((G u).push p b)) := by
  have hval := h.conv.fst.fst.tendsto_center
  have hblock := ((h.conv.crossBlock (k' := ∞) (by simp)).clm FrmLin.restrict).tendsto_center
  exact (hval.prodMk_nhds (hblock.mul (tendsto_const_nhds (x := p.2))) :)

theorem Shadow.push_good [l.NeBot] (h : Shadow S α j l (u, p.pt b) F G) (hp : p.Good) :
    ((G u).push p b).Good := by
  apply Frm.isClosed_good.mem_of_tendsto h.push_limit
  filter_upwards [(tendsto_id.prodMk tendsto_const_nhds).eventually h.genuine] with i hi
  exact hi.passes.push hp

end

section
variable {Q : Type*} [TopologicalSpace Q] {f : Q × Pair → Frm} {z : Q × Port 3}
    {G : Q → Cross 3}

/-- Specialize limiting affine action, keeping bindings fixed. -/
theorem affine_center (eq : Affine G f z) :
    ∀ᶠ x in 𝓝 z.2.1, (G z.1 (x, z.2.2)).1 = (f (z.1, z.2.2)).action x :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually eq

end

/-- Area preservation of available shapes. -/
theorem Available.good (hf : Available S σs f) : f.Good := by
  obtain ⟨F, G, h, eq⟩ := hf.shadow (neutral.1, 0)
  have lim : Tendsto (fun z : ℝ × Pair => (z.1, neutral.pt z.2)) (𝓝 (1, 0))
      (𝓝 (1, (neutral.1, 0), 0)) :=
    continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)
  filter_upwards [lim.eventually h.eventually, lim.eventually eq.eventually_nhds]
    with z hz eqz
  have good := hz.push_good good_neutral
  rw [push_affine hz.diff (affine_center eqz), after_neutral] at good
  exact good

/-! ## Joining -/

namespace Shadow

open Cross Wind
variable {α : ι → ℝ} {j : ι → P → ℝ} {l : Filter ι}
  {F G : P → Cross d} {u : P} {x : Center d}

theorem fixed {a : ℝ} {b : P → ℝ} {z : P × Port d} (h : Genuine S a b F (𝓝 z)) :
    Shadow S (fun _ => a) (fun _ => b) l z (fun _ => F) F := by
  obtain ⟨s, hs, h'⟩ := h.exists_principal
  exact ⟨cConv_fixed h.smooth, s, hs, .of_forall fun _ => h'⟩

variable [FiniteDimensional ℝ P]

/-- Two shadows can be joined through zero binding (approached on the mesh). -/
theorem join {F' G' : ι → P → Cross d} {η : ι → Pair}
    (hf : Shadow S α j l (u, x, 0) F' F)
    (hg : Shadow S α j l (u, (F u (x, 0)).1, 0) G' G)
    (good : S.Good) (hη : Tendsto η l (𝓝 0)) (mesh : ∀ᶠ i in l, IsMesh (η i)) :
    Shadow S α j l (u, x, 0)
      (fun i v => (F' i v).join (G' i v) S.par (η i))
      (fun v => (F v).dial (G v) 0) := by
  have cv := joinConv (k := ∞) (x := (u, x, 0)) (F' := F') (G' := G') (F := F) (G := G)
    (by simp) hf.conv hg.conv (cConv_const tendsto_const_nhds) (cConv_const hη) good.par_pos rfl

  simp only [← Cross.join_zero _ _ S.par]
  refine ⟨cv.join, ?_⟩
  obtain ⟨s, hs, hf'⟩ := hf.patch
  obtain ⟨t, ht, hg'⟩ := hg.patch
  obtain ⟨r, hr, ok⟩ := cv.patches hs ht
  refine ⟨r, hr, ?_⟩
  filter_upwards [hf', hg', mesh, ok] with i f g m h
  exact (f.join (p := fun _ => S.par) (η := fun _ => η i) g good.seam
    (eventually_principal.mpr fun y hy => (h y hy).1)
    (.of_forall fun _ => rfl) (.of_forall fun _ => m)
    (tendsto_principal_principal.mpr fun _ hy => (h _ hy).2.1)
    (tendsto_principal_principal.mpr fun _ hy => (h _ hy).2.2) :)

theorem join_seq {α : ℕ → ℝ} {j : ℕ → P → ℝ} {F' G' : ℕ → P → Cross d}
    (hf : Shadow S α j atTop (u, x, 0) F' F)
    (hg : Shadow S α j atTop (u, (F u (x, 0)).1, 0) G' G) (good : S.Good) :
    ∃ H, Shadow S α j atTop (u, x, 0) H (fun v => (F v).dial (G v) 0) :=
  ⟨_, hf.join hg good tendsto_mesh ((eventually_gt_atTop 0).mono fun _ => isMesh_mesh)⟩

end Shadow

namespace Affine

open Cross

variable {Q Q' : Type*} [TopologicalSpace Q] [TopologicalSpace Q']
    {F G : Q → Cross 3} {f g : Q × Pair → Frm}
    {u : Q} {x : Center 3}

theorem param {z : Q' × Port 3} {a : Q' → Q}
    (hf : Affine F f (a z.1, z.2)) (ha : ContinuousAt a z.1) :
    Affine (F ∘ a) (fun w => f (a w.1, w.2)) z :=
  ((ha.comp (x := z) continuousAt_fst).prodMk continuousAt_snd).eventually hf

theorem dial {b : Q → ℝ}
    (hf : Affine F f (u, x, 0))
    (hg : Affine G g (u, (F u (x, 0)).1, 0))
    (cont : ContinuousAt (Function.uncurry F) (u, x, 0))
    (cb : ContinuousAt b u) (zero : b u = 0) :
    Affine (fun v => (F v).dial (G v) (b v))
      (fun w => g (w.1, b w.1, w.2.2) ⊚ f (w.1, w.2.1, b w.1)) (u, x, 0) := by
  let l := 𝓝 (u, x, (0 : Pair))
  have fst : Tendsto Prod.fst l (𝓝 u) := continuousAt_fst
  have bind : Tendsto (fun z => b z.1) l (𝓝 0) := zero ▸ cb.tendsto.comp fst
  have left : Tendsto (fun z => toLeft z (b z.1)) l (𝓝 (u, x, 0)) :=
    fst.prodMk_nhds (continuousAt_snd.fst.tendsto.prodMk_nhds
      (continuousAt_snd.snd.fst.tendsto.prodMk_nhds bind))
  have right : Tendsto (fun z => toRight F z (b z.1)) l (𝓝 (u, (F u (x, 0)).1, 0)) :=
    fst.prodMk_nhds ((cont.tendsto.comp left).fst_nhds.prodMk_nhds
      (bind.prodMk_nhds continuousAt_snd.snd.snd))
  filter_upwards [left.eventually hf, right.eventually hg] with z h₁ h₂
  rw [Frm.after_action]
  exact h₂.trans (congrArg _ h₁)

end Affine

/-- Join two shapes at zero binding (`f` first). -/
def join (f g : Shape) : Shape :=
  fun z => g (z.1, 0, z.2.2) ⊚ f (z.1, z.2.1, 0)

/-- Available shapes can be joined at binding zero. -/
theorem Available.join (hf : Available S σs f) {g : Shape}
    (hg : Available S σs g) (good : S.Good) :
    Available S σs (join f g) := by
  constructor
  · have left : CAt ∞ (fun z => (z.1, z.2.1, (0 : ℝ))) ((1 : ℝ), (0 : Pair)) :=
      cAt_fst.prodMk (cAt_snd.fst.prodMk .const)
    have right : CAt ∞ (fun z => (z.1, (0 : ℝ), z.2.2)) ((1 : ℝ), (0 : Pair)) :=
      cAt_fst.prodMk (CAt.const.prodMk cAt_snd.snd)
    have a := CAt.comp _ (g := f) (by exact hf.smooth) left
    have b := CAt.comp _ (g := g) (by exact hg.smooth) right
    exact (b.ev.and a.ev).mono fun _ h => ContDiffAt.frmAfter h.1 h.2
  · intro x
    obtain ⟨_, F, Fsh, a⟩ := hf.shadow x
    obtain ⟨_, G, Gsh, b⟩ := hg.shadow (F 1 (x, 0)).1
    have eq := a.dial b Fsh.conv.contDiffAt.continuousAt continuousAt_const rfl
    obtain ⟨_, sh⟩ := Fsh.join_seq Gsh good
    exact ⟨fun v => (F v).dial (G v) 0, _, eq, sh.conv, sh.patch⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Density
