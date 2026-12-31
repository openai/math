module

public import OAI.MathematicalPhysics.NewtonianGravity.CAt
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Hop

import OAI.MathematicalPhysics.NewtonianGravity.RegNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.Two.Shooting.SliceGeometry
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.Directional

noncomputable section

/-! ## Target sections in families with parameters -/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter Symp Triple
open scoped ContDiff FastNormed Topology

variable {d : ℕ} {P Q Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A family of reduced sections to serve as a target for passages.
Here `P` is a parameter space which may specify the initial state, masses, etc.,
and `z : Z` the coordinates on the section.

Typically use `SliceAt.aim` (fixed masses & energy) or `SliceFamilyAt.aim`.
We explicitly carry a `SliceAt` parametrization in order not to have to work
with immersions on submanifolds; it also gives the needed transversality.
Forms may depend on parameters. -/
structure AimAt (n : ℕ∞ω) (m : P → M) (h j : P → ℝ)
    (B : P → ℝ × Z → RPt d) (p : P) (z : Z) : Prop where
  masses : CAt n m p
  energy : CAt n h p
  spin : CAt n j p
  joint : CAt n (fun q : P × Z => B q.1 (j q.1, q.2)) (p, z)
  eventually_slice : ∀ᶠ q in 𝓝 (p, z), ∃ Ω, SliceAt n (m q.1) (h q.1) Ω (B q.1) (j q.1, q.2)

/-- Similar hypothesis for full sections. -/
structure CutAimAt (n : ℕ∞ω) (m : P → M) (h : P → ℝ)
    (B : P → Z → RPt d) (p : P) (z : Z) : Prop where
  masses : CAt n m p
  energy : CAt n h p
  joint : CAt n (fun q : P × Z => B q.1 q.2) (p, z)
  eventually_cut : ∀ᶠ q in 𝓝 (p, z), ∃ Ω, CutAt n (m q.1) (h q.1) Ω (B q.1) q.2

variable {n : ℕ∞ω} {m : P → M} {h j : P → ℝ} {p : P} {z : Z} {Ω : Bil Z}

/-- Like `CAt.comp`, with the hypotheses in the other order, sometimes helpful
for elaboration. -/
@[elab_without_expected_type]
lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.CAt.chainTo {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E}
    (hf : CAt n f x) (hg : CAt n g (f x)) : CAt n (g ∘ f) x :=
  hg.comp _ hf

lemma SliceAt.cAt {m : M} {h : ℝ} {B : ℝ × Z → RPt d} {z : ℝ × Z}
    (hB : SliceAt n m h Ω B z) : CAt n B z :=
  hB.smooth

lemma SliceAt.aim {m : M} {h : ℝ} {B : ℝ × Z → RPt d}
    (hj : CAt n j p) (hB : SliceAt n m h Ω B (j p, z)) :
    AimAt n (fun _ => m) (fun _ => h) j (fun _ => B) p z := by
  have hv : CAt n (fun q : P × Z => (j q.1, q.2)) (p, z) :=
    (hj.comp _ cAt_fst).prodMk cAt_snd
  exact ⟨.const, .const, hj, hv.chainTo hB.cAt,
    (hv.continuousAt.eventually hB.eventually).mono fun _ h => ⟨_, h⟩⟩

lemma SliceFamilyAt.cAt {B : Vars Z → RPt d} {v : Vars Z} (hB : SliceFamilyAt n Ω B v) :
    CAt n B v :=
  hB.smooth

lemma SliceFamilyAt.aim {B : Vars Z → RPt d}
    (hm : CAt n m p) (hh : CAt n h p) (hj : CAt n j p)
    (hB : SliceFamilyAt n Ω B (m p, h p, j p, z)) :
    AimAt n m h j (fun q y => B (m q, h q, y)) p z := by
  have hv : CAt n (fun q : P × Z => (m q.1, h q.1, j q.1, q.2)) (p, z) :=
    (hm.comp _ cAt_fst).prodMk ((hh.comp _ cAt_fst).prodMk
      ((hj.comp _ cAt_fst).prodMk cAt_snd))
  exact ⟨hm, hh, hj, hv.chainTo hB.cAt,
    (hv.continuousAt.eventually hB.eventually_slice).mono fun _ h => ⟨_, h⟩⟩

lemma CutAt.cAt {m : M} {h : ℝ} {B : Z → RPt d} (hB : CutAt n m h Ω B z) :
    CAt n B z :=
  hB.smooth

lemma CutAt.aim {m : M} {h : ℝ} {B : Z → RPt d} (hB : CutAt n m h Ω B z) (p : P) :
    CutAimAt n (fun _ => m) (fun _ => h) (fun _ => B) p z :=
  ⟨.const, .const, hB.cAt.comp _ cAt_snd,
    (continuousAt_snd.eventually hB.eventually).mono fun _ h => ⟨_, h⟩⟩

namespace AimAt

variable {B : P → ℝ × Z → RPt d}

lemma slice (hB : AimAt n m h j B p z) :
    ∃ Ω, SliceAt n (m p) (h p) Ω (B p) (j p, z) :=
  hB.eventually_slice.self_of_nhds

lemma eventually (hB : AimAt n m h j B p z) :
    ∀ᶠ q in 𝓝 (p, z), AimAt n m h j B q.1 q.2 := by
  filter_upwards [continuousAt_fst.eventually hB.masses.eventually,
    continuousAt_fst.eventually hB.energy.eventually,
    continuousAt_fst.eventually hB.spin.eventually,
    hB.joint.eventually, hB.eventually_slice.eventually_nhds]
    with _ hm hh hj hB he using ⟨hm, hh, hj, hB, he⟩

lemma comp {f : Q → P} {q : Q} (hf : CAt n f q) (hB : AimAt n m h j B (f q) z) :
    AimAt n (m ∘ f) (h ∘ f) (j ∘ f) (B ∘ f) q z := by
  have hv : CAt n (fun v : Q × Z => (f v.1, v.2)) (q, z) :=
    (hf.comp _ cAt_fst).prodMk cAt_snd
  exact ⟨hB.masses.comp _ hf, hB.energy.comp _ hf, hB.spin.comp _ hf, hv.chainTo hB.joint,
    hv.continuousAt.eventually hB.eventually_slice⟩

end AimAt

namespace CutAimAt

variable {B : P → Z → RPt d}

lemma cut (hB : CutAimAt n m h B p z) :
    ∃ Ω, CutAt n (m p) (h p) Ω (B p) z :=
  hB.eventually_cut.self_of_nhds

lemma comp {f : Q → P} {q : Q} (hf : CAt n f q) (hB : CutAimAt n m h B (f q) z) :
    CutAimAt n (m ∘ f) (h ∘ f) (B ∘ f) q z := by
  have hv : CAt n (fun v : Q × Z => (f v.1, v.2)) (q, z) :=
    (hf.comp _ cAt_fst).prodMk cAt_snd
  exact ⟨hB.masses.comp _ hf, hB.energy.comp _ hf, hv.chainTo hB.joint,
    hv.continuousAt.eventually hB.eventually_cut⟩

end CutAimAt

end OAI.MathematicalPhysics.NewtonianGravity.Two

end

/-!
## Shooting between sections

We apply the implicit function theorem to
find intersections of a section with regularized trajectories. The number
of equations is bigger than the number of unknowns; both sides live on a
common constraint level. We solve a linearly projected system, then recover
the remaining equations in local coordinates.

Key step: `rectangular`, an abstract IFT with constraints. Final criterion:
`passage` (see also `Branch`).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Shooting

open Filter Function
open scoped ContDiff FastNormed Topology

section IFT

variable {P W Z I : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup I] [NormedSpace ℝ I]
  {p : P} {n : ℕ∞ω}

/-- Complete the constraint map to coordinates. -/
theorem complete [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z]
    [FiniteDimensional ℝ I]
    {T : W →L[ℝ] Z} {D : Z →L[ℝ] I}
    (ht : Injective T) (hd : Surjective D) (h : ∀ w, D (T w) = 0)
    (dim : Module.finrank ℝ Z = Module.finrank ℝ W + Module.finrank ℝ I) :
    ∃ L : Z →L[ℝ] W, (L.prod D).IsInvertible ∧
      L.comp T = ContinuousLinearMap.id ℝ W := by
  obtain ⟨g, hg⟩ := T.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ht)
  let L := g.toContinuousLinearMap
  have hg' (w) : L (T w) = w := LinearMap.congr_fun hg w
  refine ⟨L, ?_, ContinuousLinearMap.ext hg'⟩
  have hs : Surjective (L.prod D) := by
    rintro ⟨w, i⟩
    obtain ⟨z, rfl⟩ := hd i
    refine ⟨z + T (w - L z), ?_⟩
    rw [ContinuousLinearMap.prod_apply, map_add, map_add, hg', h, add_zero, add_sub_cancel]
  rw [← Module.finrank_prod] at dim
  let e := LinearEquiv.ofBijective (L.prod D).toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr hs, hs⟩
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

theorem fiber_inverse [CompleteSpace P] [CompleteSpace Z] [CompleteSpace I]
    {F : P × Z → I} {z : Z}
    (hn : n ≠ 0) (hf : CAt n F (p, z))
    (hd : (fderiv ℝ (fun z => F (p, z)) z).IsInvertible) :
    ∃ G : P × I → Z, ∀ᶠ q in 𝓝 (p, z), G (q.1, F q) = q.2 := by
  have h : CAt n (fun v : (P × I) × Z => F (v.1.1, v.2) - v.1.2)
      ((p, F (p, z)), z) :=
    (hf.comp (f := fun v => (v.1.1, v.2)) ((p, F (p, z)), z)
      (cAt_fst.fst.prodMk cAt_snd)).sub cAt_fst.snd
  obtain ⟨G, -, -, -, hu⟩ := h.exists_implicit hn (sub_self _)
    (by simpa only [fderiv_sub_const] using hd)
  have hc : ContinuousAt (fun q => ((q.1, F q), q.2)) (p, z) :=
    (continuousAt_fst.prodMk_nhds hf.continuousAt).prodMk_nhds continuousAt_snd
  exact ⟨G, (hc.eventually hu).mono fun _ h => h.mp (sub_self _)⟩

theorem fiber_hasFDeriv {F : P × Z → I} {z : Z}
    (hf : CAt n F (p, z)) (hn : n ≠ 0) :
    HasFDerivAt (fun z => F (p, z)) (fderiv ℝ (fun z => F (p, z)) z) z :=
  ((hf.comp (f := fun z => (p, z)) z (CAt.const.prodMk .id)).differentiableAt hn).hasFDerivAt

/-- Solve `a = b` in a parameter family, when the values on both sides are
constrained by matching invariants (for admissible parameters). We get a smooth
germ in *all* the parameters, solving the equation for admissible ones. -/
public theorem rectangular [CompleteSpace P] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z]
    [FiniteDimensional ℝ I]
    {a b : P × W → Z} {F : P × Z → I} {adm : P → Prop} {w : W}
    (hn : n ≠ 0) (ha : CAt n a (p, w)) (hb : CAt n b (p, w)) (e : a (p, w) = b (p, w))
    (hf : CAt n F (p, b (p, w))) (hp : adm p)
    (match_F : ∀ᶠ v in 𝓝 (p, w), adm v.1 → F (v.1, a v) = F (v.1, b v))
    (inj : Injective (fderiv ℝ (fun u => a (p, u) - b (p, u)) w))
    (surj : Surjective (fderiv ℝ (fun z => F (p, z)) (b (p, w))))
    (dim : Module.finrank ℝ Z = Module.finrank ℝ W + Module.finrank ℝ I) :
    ∃ g : P → W, g p = w ∧ CAt n g p ∧
      (∀ᶠ q in 𝓝 p, adm q → a (q, g q) = b (q, g q)) ∧
      ∀ᶠ v in 𝓝 (p, w), a v = b v → g v.1 = v.2 := by
  -- Constraint matching implies the residual tangent is in the constraint kernel.
  have da := fiber_hasFDeriv ha hn
  have db := fiber_hasFDeriv hb hn
  have df := fiber_hasFDeriv hf hn
  rw [(da.fun_sub db).fderiv] at inj
  have df' : HasFDerivAt (fun z => F (p, z)) (fderiv ℝ (fun z => F (p, z)) (b (p, w)))
      (a (p, w)) := e.symm ▸ df
  have match_p : (fun u => F (p, a (p, u))) =ᶠ[𝓝 w] (fun u => F (p, b (p, u))) :=
    ((continuousAt_const.prodMk_nhds continuousAt_id).eventually match_F).mono fun _ h => h hp
  have h₁ := df'.comp w da
  have h₂ := df.comp w db
  have tangent := h₁.unique (h₂.congr_of_eventuallyEq match_p)
  obtain ⟨L, coord, left⟩ := complete inj surj (fun u => by
    rw [sub_apply, map_sub, sub_eq_zero]
    exact congrArg (· u) tangent) dim

  -- Solve the independent equations projected by L.
  have h : CAt n (fun v => L (a v - b v)) (p, w) :=
    CAt.const.clm_apply (ha.sub hb)
  obtain ⟨g, hg, cg, sol, un⟩ := h.exists_implicit hn (by rw [e, sub_self, map_zero]) (by
    change (fderiv ℝ (L ∘ fun u => a (p, u) - b (p, u)) w).IsInvertible
    rw [(L.hasFDerivAt.comp w (da.fun_sub db)).fderiv, left]
    exact ⟨.refl ℝ W, rfl⟩)
  refine ⟨g, hg, cg, ?_, un.mono fun _ h e => h.mp (by rw [e, sub_self, map_zero])⟩
  -- Together L and the constraint form local coordinates.
  obtain ⟨G, hG⟩ := fiber_inverse (F := fun q => (L q.2, F q)) hn
    ((CAt.const.clm_apply cAt_snd).prodMk hf)
    (by rw [(L.hasFDerivAt.prodMk df).fderiv]; exact coord)
  have tg : Tendsto (fun q => (q, g q)) (𝓝 p) (𝓝 (p, w)) :=
    hg ▸ continuousAt_id.prodMk_nhds cg.continuousAt
  have al := (tendsto_id.prodMk_nhds (e ▸ ha.continuousAt.tendsto.comp tg)).eventually hG
  have bl := (tendsto_id.prodMk_nhds (hb.continuousAt.tendsto.comp tg)).eventually hG
  filter_upwards [al, bl, tg.eventually match_F, sol] with q al bl mf eq adm
  simp only [Function.comp_apply, id_eq] at al bl
  rw [map_sub, sub_eq_zero] at eq
  rw [← al, mf adm, eq, bl]

end IFT

open NC

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth local branch for an equation, with solution property required
only on admissible parameters. -/
structure Branch {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (n : ℕ∞ω) (adm : P → Prop) (R : P → W → Prop) (p : P) (w : W) (g : P → W) : Prop where
  value : g p = w
  cat : CAt n g p
  solves : ∀ᶠ q in 𝓝 p, adm q → R q (g q)
  unique : ∀ᶠ v in 𝓝 (p, w), R v.1 v.2 → g v.1 = v.2

open scoped FastBox FastCoord

variable {Y Z I : Type} [FastBox Y] [FastBox Z] [FastBox I]
  {n : ℕ∞ω} {adm : P → Prop} {p : P} {y : Y} {t : ℝ}

section Shoot

theorem inj_of_transverse {f : Y → Z} {g : ℝ → Z} {σ : ℝ} {X : Z}
    (hf : DifferentiableAt ℝ f y) (hg : HasDerivAt g X σ)
    (tr : ∀ v (u : ℝ), fderiv ℝ f y v = u • X → v = 0 ∧ u = 0) :
    Injective (fderiv ℝ (fun w => g w.2 - f w.1) (y, σ)) := by
  rw [injective_iff_map_eq_zero]
  have h₁ := hf.hasFDerivAt.comp (y, σ) (hasFDerivAt_fst (𝕜 := ℝ))
  have h₂ := hg.hasFDerivAt.comp (y, σ) (hasFDerivAt_snd (𝕜 := ℝ))
  erw [(h₂.fun_sub h₁).fderiv]
  rintro ⟨v, u⟩ e
  change u • X - fderiv ℝ f y v = 0 at e
  obtain ⟨rfl, rfl⟩ := tr _ _ (sub_eq_zero.mp e).symm
  rfl

/-- Shooting criterion, in chart coordinates.
`R`: desired passage from given initial data to point y of a section, in physical
time t. `B`: target state, `S`: endpoint and elapsed time of a trajectory with
free shooting parameter σ. -/
theorem shoot [CompleteSpace P] [Coord Z]
    {R : P → Y × ℝ → Prop} {B : P × Y → Z} {S : P × ℝ → Z × ℝ} {σ : ℝ} {X : Z}
    {F : P × Z → I}
    (hn : n ≠ 0) (hp : adm p)
    (hb : CAt n B (p, y)) (hs : CAt n S (p, σ))
    (val : S (p, σ) = (B (p, y), t))
    (hd : HasDerivAt (fun u => (S (p, u)).1) X σ)
    (transverse : ∀ v (u : ℝ), fderiv ℝ (fun y => B (p, y)) y v = u • X → v = 0 ∧ u = 0)
    (hf : CAt n F (p, B (p, y)))
    (surj : Surjective (fderiv ℝ (fun z => F (p, z)) (B (p, y))))
    (dim : Module.finrank ℝ Z = (Module.finrank ℝ Y + 1) + Module.finrank ℝ I)
    (meets : ∀ᶠ v in 𝓝 (p, y, σ), adm v.1 →
      let z := B (v.1, v.2.1)
      let s := S (v.1, v.2.2)
      F (v.1, s.1) = F (v.1, z) ∧ (s.1 = z → R v.1 (v.2.1, s.2)))
    (lifts : ∀ U ∈ 𝓝 σ, ∀ᶠ v in 𝓝 (p, y, t), R v.1 v.2 →
      ∃ u ∈ U, S (v.1, u) = (B (v.1, v.2.1), v.2.2)) :
    ∃ g, Branch n adm R p (y, t) g ∧
      ∀ [Coord P] [Coord Y], NCAt B (p, y) → NCAt S (p, σ) →
        (∀ᶠ q in 𝓝 p, adm q) → NCAt g p := by
  let a := fun v : P × Y × ℝ => (S (v.1, v.2.2)).1
  let b := fun v : P × Y × ℝ => B (v.1, v.2.1)
  have ca : CAt n a (p, y, σ) :=
    hs.fst.comp (f := fun v : P × Y × ℝ => (v.1, v.2.2)) (p, y, σ) (cAt_fst.prodMk cAt_snd.snd)
  have cb : CAt n b (p, y, σ) :=
    hb.comp (f := fun v : P × Y × ℝ => (v.1, v.2.1)) (p, y, σ) (cAt_fst.prodMk cAt_snd.fst)
  have inj := inj_of_transverse (fiber_hasFDeriv hb hn).differentiableAt hd transverse
  obtain ⟨w, ew, cw, sol, un⟩ := rectangular hn ca cb (congrArg Prod.fst val) hf hp
    (meets.mono fun _ h hq => (h hq).1) inj surj
    (by rw [Module.finrank_prod, Module.finrank_self]; exact dim)
  let g := fun q => ((w q).1, (S (q, (w q).2)).2)
  refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold g; rw [ew, val]
  · have hin : CAt n (fun q => (q, (w q).2)) p := CAt.id.prodMk cw.snd
    have ho : CAt n S (p, (w p).2) := by rw [ew]; exact hs
    exact cw.fst.prodMk (hin.chainTo ho).snd
  · have tw := (show Tendsto w (𝓝 p) (𝓝 (y, σ)) from ew ▸ cw.continuousAt)
    filter_upwards [sol, (tendsto_id.prodMk_nhds tw).eventually meets]
      with q sol h hq using (h hq).2 (sol hq)
  · -- Lift any nearby solution to a root of the shooting equation.
    obtain ⟨U₁, h₁, V, hV, prop⟩ := mem_nhds_prod_iff.mp un
    obtain ⟨U₂, h₂, U, hU, sub⟩ := mem_nhds_prod_iff.mp hV
    have hq : ∀ᶠ v in 𝓝 (p, y, t), v.1 ∈ U₁ := continuousAt_fst.eventually h₁
    have hy : ∀ᶠ v in 𝓝 (p, y, t), v.2.1 ∈ U₂ := continuousAt_snd.fst.eventually h₂
    filter_upwards [hq, hy, lifts U hU] with v hq hy lift hv
    obtain ⟨u, hu, e⟩ := lift hv
    have eq : w v.1 = (v.2.1, u) :=
      prop (a := (v.1, v.2.1, u)) ⟨hq, sub ⟨hy, hu⟩⟩ (congrArg Prod.fst e)
    unfold g; rw [eq, e]
  · intro _ _ nb ns hadm
    have na : NCAt a (p, y, σ) :=
      ns.fst.comp (x := (p, y, σ))
        (f := fun v : P × Y × ℝ => (v.1, v.2.2)) (NCAt.id.fst.pair NCAt.id.snd.snd)
    have nb : NCAt b (p, y, σ) :=
      nb.comp (x := (p, y, σ))
        (f := fun v : P × Y × ℝ => (v.1, v.2.1)) (NCAt.id.fst.pair NCAt.id.snd.fst)
    have nd : NCAt (fun v => a v - b v) (p, w p) := by rw [ew]; exact na.sub nb
    have nw : NCAt w p := nd.of_implicit_inj cw.continuousAt
      ((sol.and hadm).mono fun _ h => sub_eq_zero.mpr (h.1 h.2))
      (by rw [ew]; exact inj)
    have ho : NCAt S (p, (w p).2) := by rw [ew]; exact ns
    exact nw.fst.pair (ho.comp (f := fun q => (q, (w q).2)) (NCAt.id.pair nw.snd)).snd

end Shoot

variable {ι A : Type} {d : ℕ} [Fintype ι] [FastBox A] [Coord A] [Coord Z]

/-- Implicit passage criterion. `B` is the target section, `F` a map recording
constraints in a chart, `adm` a predicate ensuring good starting data. -/
theorem passage [CompleteSpace P]
    {R : A → RegSys ι d Z} {s : Set A} (fam : RegSys.NCFamilyOn R s)
    {m : P → A} {h : P → ℝ} {x : P → RegPoint ι Z}
    {B : P × Y → RegPoint ι Z} {c : Option ι} {F : P × Z → I}
    (hn : n ≠ 0) (ms : m p ∈ s) (hp : adm p)
    (hm : CAt n m p) (hh : CAt n h p) (hx : CAt n x p)
    (gx : ∀ q, adm q → (R (m q)).Good (h q) (x q))
    (hb : CAt n B (p, y))
    (gb : ∀ᶠ v in 𝓝 (p, y), (R (m v.1)).Good (h v.1) (B v))
    (pass : (R (m p)).Pass (h p) (x p) (B (p, y)) t)
    (hc : (B (p, y)).Has c)
    (transverse : ∀ v (u : ℝ),
      fderiv ℝ (fun y => (B (p, y)).read c) y v =
        u • (R (m p)).XK c (h p) ((B (p, y)).read c) →
      v = 0 ∧ u = 0)
    (hf : CAt n F (p, (B (p, y)).read c))
    (surj : Surjective (fderiv ℝ (fun z => F (p, z)) ((B (p, y)).read c)))
    (dim : Module.finrank ℝ Z = (Module.finrank ℝ Y + 1) + Module.finrank ℝ I)
    (match_F : ∀ᶠ v in 𝓝 (p, y), adm v.1 → (B v).Has c →
      ∀ z τ, (R (m v.1)).Pass (h v.1) (x v.1) z τ → z.Has c →
        F (v.1, z.read c) = F (v.1, (B v).read c)) :
    ∃ g, Branch n adm
        (fun q w => (R (m q)).Pass (h q) (x q) (B (q, w.1)) w.2)
        p (y, t) g ∧
      ∀ [Coord P] [Coord Y], NCAt m p → NCAt h p → NCAt x p → NCAt B (p, y) →
        (∀ᶠ q in 𝓝 p, adm q) → NCAt g p := by
  -- Get the regularized shooting parameter, then express the endpoints
  -- of those shots in the chosen chart.
  obtain ⟨σ, f, hfam, ncf⟩ := fam.exists_continues ms pass hc
  let start := fun q => (m q, h q, x q)
  let G := fun v : P × ℝ => f (start v.1, v.2)
  let S := fun v => ((G v).1.read c, (G v).2)
  have cstart : CAt n start p := hm.prodMk (hh.prodMk hx)
  have ci : CAt n (fun v => (start v.1, v.2)) (p, σ) :=
    (cstart.comp (f := Prod.fst) (p, σ) cAt_fst).prodMk cAt_snd
  have cg : CAt n G (p, σ) := ci.chainTo (AnalyticAt.cAt hfam.analytic)
  have ev : G (p, σ) = (B (p, y), t) := hfam.value
  have hc' : (G (p, σ)).1.Has c := by rw [ev]; exact hc
  have nr := RegPoint.ncAt_read hc
  have nr' := RegPoint.ncAt_read hc'
  have cs : CAt n S (p, σ) :=
    (cg.fst.chainTo (AnalyticAt.cAt nr'.analyticAt)).prodMk cg.snd
  let rel := fun q (w : Y × ℝ) => (R (m q)).Pass (h q) (x q) (B (q, w.1)) w.2
  refine (shoot (R := rel) (t := t) hn hp (hb.chainTo (AnalyticAt.cAt nr.analyticAt)) cs
    (by unfold S; rw [ev]; rfl)
    hfam.deriv.fst transverse hf surj dim ?_ ?_).imp ?_
  · -- For admissible parameters the endpoint lies on the constraints;
    -- if the read values coincide, the passage reaches the section.
    have cb : ∀ᶠ v in 𝓝 (p, y), (B v).Has c :=
      hb.continuousAt.eventually ((RegPoint.isOpen_has c).mem_nhds hc)
    have cs : ∀ᶠ v in 𝓝 (p, σ), (G v).1.Has c :=
      cg.fst.continuousAt.eventually ((RegPoint.isOpen_has c).mem_nhds hc')
    have ms : ∀ᶠ q in 𝓝 p, m q ∈ s :=
      hm.continuousAt.eventually (fam.isOpen.mem_nhds ms)
    have ty : ContinuousAt (fun v => (v.1, v.2.1)) (p, y, σ) :=
      continuousAt_fst.prodMk_nhds continuousAt_snd.fst
    have tu : ContinuousAt (fun v => (v.1, v.2.2)) (p, y, σ) :=
      continuousAt_fst.prodMk_nhds continuousAt_snd.snd
    filter_upwards [ty.eventually match_F, ty.eventually gb, ty.eventually cb,
      tu.eventually cs, tu.eventually (ci.continuousAt.eventually hfam.pass),
      continuousAt_fst.eventually ms] with v mf gb cb cs hpass ms ha
    have pass : (R (m v.1)).Pass (h v.1) (x v.1) (G (v.1, v.2.2)).1 (G (v.1, v.2.2)).2 :=
      hpass (gx _ ha)
    refine ⟨mf ha cb _ _ pass cs, fun eq => ?_⟩
    have hv := fam.valid _ ms
    have e : (G (v.1, v.2.2)).1 = B (v.1, v.2.1) :=
      (pass.good_right.write_read hv cs).symm.trans
        ((congrArg _ eq).trans (gb.write_read hv cb))
    rw [e] at pass; exact pass
  · intro U hU
    have ty : ContinuousAt (fun v => (v.1, v.2.1)) (p, y, t) :=
      continuousAt_fst.prodMk_nhds continuousAt_snd.fst
    have tc : ContinuousAt (fun v => (start v.1, B (v.1, v.2.1), v.2.2)) (p, y, t) :=
      (cstart.continuousAt.tendsto.comp
        (show ContinuousAt Prod.fst (p, y, t) from continuousAt_fst)).prodMk_nhds
        ((hb.continuousAt.tendsto.comp ty).prodMk_nhds continuousAt_snd.snd)
    filter_upwards [tc.eventually (hfam.lifts fam.familyOn ms hU)] with v lift pass
    obtain ⟨u, hu, e⟩ := lift pass
    change G (v.1, u) = (B (v.1, v.2.1), v.2.2) at e
    exact ⟨u, hu, by unfold S; rw [e]; rfl⟩
  · rintro g ⟨hg, ng⟩
    refine ⟨hg, fun nm nh nx nb => ng (nr.comp (f := B) nb) ?_⟩
    have ns : NCAt start p := nm.pair (nh.pair nx)
    have ng : NCAt G (p, σ) :=
      ncf.comp (x := (p, σ)) (f := fun v => (start v.1, v.2))
        ((ns.comp (f := Prod.fst) (x := (p, σ)) NCAt.id.fst).pair NCAt.id.snd)
    exact (nr'.comp (x := (p, σ)) (f := fun v => (G v).1) ng.fst).pair ng.snd

end OAI.MathematicalPhysics.NewtonianGravity.Two.Shooting

/-! ## The continuation theorems -/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter NC Triple Shooting
open scoped ContDiff FastNormed Topology

variable {d : ℕ} {P Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ∞ω} {m : P → M} {h j : P → ℝ} {p : P} {z : Z}
  {ι : Type*} {l : Filter ι}

lemma CutAt.finiteDimensional {Ω : Symp.Bil Z} {A : Z → RPt d} {m : M} {h : ℝ}
    (ha : CutAt n m h Ω A z) : FiniteDimensional ℝ Z :=
  .of_finrank_pos (by rw [ha.dim]; have := ha.hd; omega)

lemma SliceAt.finiteDimensional {Ω : Symp.Bil Z} {A : ℝ × Z → RPt d} {m : M} {h : ℝ} {z : ℝ × Z}
    (ha : SliceAt n m h Ω A z) : FiniteDimensional ℝ Z :=
  .of_finrank_pos (by rw [ha.dim]; have := ha.hd; omega)

section Criterion

open scoped FastBox FastCoord

private lemma dim_pt (d : ℕ) : Module.finrank ℝ (Pt d) = 4 * d := by
  simp only [Pt, Q, V, Module.finrank_prod, finrank_euclideanSpace_fin]
  omega

private lemma dim_biv (hd : d = 2 ∨ d = 3) :
    Module.finrank ℝ (Biv d) + 3 = 2 * d := by
  simp only [Biv, V, finrank_euclideanSpace_fin]
  rcases hd with rfl | rfl <;> rfl

private lemma cat_K (hm : CAt n m p) (hh : CAt n h p) (ms : (m p).Pos)
    {x : RPt d} (gx : (sys (m p) d).Good (h p) x)
    {c : Option Split} (hc : x.Has c) :
    CAt n (fun v => (sys (m v.1) d).K c (h v.1) v.2) (p, x.read c) := by
  have pre : CAt n (fun v => (m v.1, h v.1, v.2)) (p, x.read c) :=
    (hm.comp _ cAt_fst).prodMk ((hh.comp _ cAt_fst).prodMk cAt_snd)
  exact pre.chainTo (AnalyticAt.cAt ((Split.A.familyOn d).analyticAt_K ms _ (gx.mem (sys_valid ms d) hc)))

private lemma CutAimAt.branch [CompleteSpace P]
    {x : P → RPt d} {B : P → Z → RPt d} {t : ℝ}
    (hB : CutAimAt n m h B p z) (hx : CAt n x p)
    (hp : Pass (m p) (h p) (x p) (B p z) t) :
    ∃ g, Branch n (fun q => (sys (m q) d).Good (h q) (x q))
      (fun q w => Pass (m q) (h q) (x q) (B q w.1) w.2)
      p (z, t) g := by
  obtain ⟨_, hb⟩ := hB.cut
  obtain ⟨c, hc⟩ := hb.good.exists_has (sys_valid hb.pos d)
  have hn := (zero_lt_one.trans_le hb.one_le).ne'
  have plot : Plot (m p) (fun _ => h p) c (B p) z :=
    ⟨hb.pos, hb.cAt.differentiableAt hn, hb.eventually_good, hc⟩
  have := hb.finiteDimensional
  let : FastBox Z := {}
  refine (passage (adm := fun q => (sys (m q) d).Good (h q) (x q))
    (Split.A.ncFamilyOn d) hn hb.pos hp.good_left
    hB.masses hB.energy hx (fun _ h => h)
    hB.joint (hB.eventually_cut.mono fun _ ⟨_, h⟩ => h.good)
    hp hc (plot.transverse (hb.pull_eq.symm ▸ hb.symp))
    (cat_K hB.masses hB.energy hb.pos hb.good hc) plot.surj_K
    (by rw [dim_pt, hb.dim, Module.finrank_self]; have := hb.hd; omega) ?_).imp fun _ => And.left
  filter_upwards [hB.eventually_cut] with v ⟨_, h⟩ _ hc y _ pass hy
  have hv := sys_valid h.pos d
  exact ((Pass.good_right pass).zero hv hy).trans (h.good.zero hv hc).symm

variable {x : P → RPt d} {B : P → ℝ × Z → RPt d} {δ : Pair}

private lemma AimAt.adm
    (hB : AimAt n m h j B p z)
    (hp : Hop (m p) (h p) (x p) (B p (j p, z)) δ) :
    (sys (m p) d).Good (h p) (x p) ∧ regJ (x p) = j p • north d := by
  obtain ⟨_, hb⟩ := hB.slice
  exact ⟨hp.good_left, (hp.vertical hb.pos hb.hd).mpr hb.regJ_eq⟩

attribute [local irreducible] Triple.mapR azimuth

private lemma AimAt.branch [CompleteSpace P]
    (hB : AimAt n m h j B p z) (hx : CAt n x p)
    (hp : Hop (m p) (h p) (x p) (B p (j p, z)) δ) :
    let adm := fun q => (sys (m q) d).Good (h q) (x q) ∧ regJ (x q) = j q • north d
    ∃ g, Branch n adm
      (fun q w => Hop (m q) (h q) (x q) (B q (j q, w.1)) w.2) p (z, δ) g ∧
      ∀ [Coord P] [Coord Z], NCAt m p → NCAt h p → NCAt x p →
        NCAt (fun q : P × Z => B q.1 (j q.1, q.2)) (p, z) →
        (∀ᶠ q in 𝓝 p, adm q) → NCAt g p := by
  intro adm
  obtain ⟨_, hb⟩ := hB.slice
  have hn := (zero_lt_one.trans_le hb.one_le).ne'
  have := hb.finiteDimensional
  let : FastBox Z := {}
  -- Make the yaw an extra target parameter.
  let T := fun w : P × Z × ℝ => turned (B w.1) (j w.1) w.2
  let w₀ := (p, z, δ.2)
  have cp : CAt n (fun w => (w.1, w.2.1)) w₀ := cAt_fst.prodMk cAt_snd.fst
  have ct : CAt n T w₀ :=
    (cAt_snd.snd.prodMk (cp.chainTo hB.joint)).chainTo (AnalyticAt.cAt (nc_yaw _).analyticAt)
  have gt : ∀ᶠ w in 𝓝 w₀, (m w.1).Pos ∧ (sys (m w.1) d).Good (h w.1) (T w) ∧
      regJ (T w) = j w.1 • north d := by
    filter_upwards [cp.continuousAt.eventually hB.eventually_slice] with w ⟨_, hw⟩
    exact ⟨hw.pos, good_yaw hw.pos hw.hd hw.good _, J_yaw hw.hd hw.regJ_eq _⟩
  have good := gt.self_of_nhds.2.1
  obtain ⟨c, hc⟩ := good.exists_has (sys_valid hb.pos d)
  obtain ⟨tr, surj⟩ := turned_geometry hb hc

  -- Constraints in this chart are K and J.
  let F := fun v : P × Pt d => ((sys (m v.1) d).K c (h v.1) v.2, J v.2)
  have cf : CAt n F (p, (T w₀).read c) :=
    (cat_K hB.masses hB.energy hb.pos good hc).prodMk
      ((AnalyticAt.cAt (ncAt_J _).analyticAt).comp _ cAt_snd)
  have match_F : ∀ᶠ w in 𝓝 w₀, adm w.1 → (T w).Has c →
      ∀ a τ, Pass (m w.1) (h w.1) (x w.1) a τ → a.Has c →
      F (w.1, a.read c) = F (w.1, (T w).read c) := by
    filter_upwards [gt] with w ⟨ms, g, hj⟩ ha hc a τ pass hc'
    have hv := sys_valid ms d
    exact Prod.ext ((pass.good_right.zero hv hc').trans (g.zero hv hc).symm)
      ((regJ_eq ms pass.good_right hc').symm.trans
        ((pass.angular ms).trans (ha.2.trans (hj.symm.trans (regJ_eq ms g hc)))))
  obtain ⟨g, hg, nc⟩ := passage (adm := adm) (Split.A.ncFamilyOn d) hn hb.pos
    (hB.adm hp) hB.masses hB.energy hx (fun _ h => h.1)
    ct (gt.mono fun _ h => h.2.1) hp.pass hc tr cf surj
    (by rw [dim_pt, Module.finrank_prod, hb.dim, Module.finrank_prod, Module.finrank_self]
        have := dim_biv hb.hd
        omega) match_F

  -- Reassociate solution from (section variable,yaw),time.
  let repack := fun w : (Z × ℝ) × ℝ => (w.1.1, w.2, w.1.2)
  refine ⟨repack ∘ g, ⟨congrArg repack hg.value,
    hg.cat.fst.fst.prodMk (hg.cat.snd.prodMk hg.cat.fst.snd), hg.solves, ?_⟩, ?_⟩
  · have cw : ContinuousAt (fun w => (w.1, (w.2.1, w.2.2.2), w.2.2.1)) (p, z, δ) :=
      continuousAt_fst.prodMk_nhds ((continuousAt_snd.fst.prodMk_nhds
        continuousAt_snd.snd.snd).prodMk_nhds continuousAt_snd.snd.fst)
    exact (cw.eventually hg.unique).mono fun _ h pass => congrArg repack (h pass)
  · intro _ _ nm nh nx nb na
    have nb' := nb.comp (x := w₀) (f := fun w => (w.1, w.2.1)) (NCAt.id.fst.pair NCAt.id.snd.fst)
    have nt : NCAt T w₀ := (nc_yaw _).comp (NCAt.id.snd.snd.pair nb')
    have ng := nc nm nh nx nt na
    exact ng.fst.fst.pair (ng.snd.pair ng.fst.snd)

end Criterion

namespace Shooting.Branch

variable {adm : P → Prop} {R : P → Z → Prop} {f : P → Z}

private lemma eq_germ {g : P → Z} (hf : Branch n adm R p (g p) f)
    (hg : ContinuousAt g p) (hp : ∀ᶠ q in 𝓝 p, R q (g q)) :
    f =ᶠ[𝓝 p] g :=
  (((tendsto_id.prodMk_nhds hg).eventually hf.unique).and hp).mono fun _ h => h.1 h.2

private lemma solves_open (hf : Branch n adm R p z f) (ha : ∀ᶠ q in 𝓝 p, adm q) :
    ∀ᶠ q in 𝓝 p, R q (f q) :=
  (hf.solves.and ha).mono fun _ h => h.1 h.2

private lemma compare_fees {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : P → Z × V → Prop} {f : P → Z × V}
    (hf : Branch n adm R p (z, 0) f)
    {g : ι → P} {y y' : ι → Z} {e e' : ι → V}
    (hg : Tendsto g l (𝓝 p)) (hy : Tendsto y l (𝓝 z)) (hy' : Tendsto y' l (𝓝 z))
    (he : Tendsto (fun i => e i - e' i) l (𝓝 0))
    (h : ∀ᶠ i in l, R (g i) (y i, -e' i + e i) ∧ R (g i) (y' i, 0)) :
    y =ᶠ[l] y' ∧ e =ᶠ[l] e' := by
  apply eventually_and.mp
  filter_upwards [(hg.prodMk_nhds (hy.prodMk_nhds he)).eventually hf.unique,
    (hg.prodMk_nhds (hy'.prodMk_nhds tendsto_const_nhds)).eventually hf.unique, h]
    with i u u' h
  have eq : (y i, e i - e' i) = (y' i, 0) :=
    (u (by rw [sub_eq_add_neg, add_comm]; exact h.1)).symm.trans (u' h.2)
  exact ⟨congrArg Prod.fst eq, sub_eq_zero.mp (congrArg Prod.snd eq)⟩

-- The local solution is eventually the unique nearest solution to an exact seed.
private lemma nearest {seed : P → Z} (hf : Branch n adm R p (seed p) f)
    (hs : ContinuousAt seed p) (ha : ∀ᶠ q in 𝓝 p, adm q) :
    ∀ᶠ q in 𝓝 p, ∀ v, (R q v ∧ ∀ w, R q w → dist v (seed q) ≤ dist w (seed q)) ↔ v = f q := by
  obtain ⟨U, hU, V, hV, un⟩ := mem_nhds_prod_iff.mp hf.unique
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hV
  have close : ∀ᶠ q in 𝓝 p, dist (f q) (seed q) + dist (seed q) (seed p) < r :=
    ((hf.cat.continuousAt.dist hs).add (hs.dist continuousAt_const)).eventually
      (gt_mem_nhds (by rw [hf.value, dist_self, add_zero]; exact hr))
  filter_upwards [hf.solves_open ha, hU, close] with q hp hq d v
  have eq (w : Z) (hw : R q w) (le : dist w (seed q) ≤ dist (f q) (seed q)) : w = f q := by
    have hwV := sub ((dist_triangle w (seed q) (seed p)).trans_lt
      ((add_le_add_left le _).trans_lt d))
    exact (un (a := (q, w)) ⟨hq, hwV⟩ hw).symm
  refine ⟨fun h => eq v h.1 (h.2 _ hp), ?_⟩
  rintro rfl
  refine ⟨hp, fun w hw => ?_⟩
  by_contra! lt
  rw [eq _ hw lt.le] at lt
  exact lt_irrefl _ lt

end Shooting.Branch

namespace AimAt

variable {B : P → ℝ × Z → RPt d} {δ : Pair} [CompleteSpace P]

/-- Projection from a neighborhood in the ambient space, giving the nearby solution
on good inputs with angular momentum vertical as specified. -/
theorem projection (hB : AimAt n m h j B p z)
    {x : RPt d} (hp : Hop (m p) (h p) x (B p (j p, z)) δ) :
    ∃ T : P × RPt d → Z × Pair, T (p, x) = (z, δ) ∧ CAt n T (p, x) ∧
      (∀ᶠ r in 𝓝 (p, x), (sys (m r.1) d).Good (h r.1) r.2 →
        regJ r.2 = j r.1 • north d →
        Hop (m r.1) (h r.1) r.2 (B r.1 (j r.1, (T r).1)) (T r).2) ∧
      ∀ᶠ v in 𝓝 ((p, x), z, δ),
        Hop (m v.1.1) (h v.1.1) v.1.2 (B v.1.1 (j v.1.1, v.2.1)) v.2.2 → T v.1 = v.2 := by
  obtain ⟨g, hg, -⟩ := (AimAt.comp (q := (p, x)) cAt_fst hB).branch cAt_snd hp
  exact ⟨g, hg.value, hg.cat, hg.solves.mono fun _ h hx hj => h ⟨hx, hj⟩, hg.unique⟩

theorem unique (hB : AimAt n m h j B p z)
    {g : ι → P} {x : ι → RPt d} {y y' : ι → Z} {e e' : ι → Pair}
    (hg : Tendsto g l (𝓝 p))
    (hy : Tendsto y l (𝓝 z)) (hy' : Tendsto y' l (𝓝 z))
    (he : Tendsto (fun i => e i - e' i) l (𝓝 0))
    (hp : ∀ᶠ i in l, Hop (m (g i)) (h (g i)) (x i) (B (g i) (j (g i), y i)) (e i))
    (hp' : ∀ᶠ i in l, Hop (m (g i)) (h (g i)) (x i) (B (g i) (j (g i), y' i)) (e' i)) :
    y =ᶠ[l] y' ∧ e =ᶠ[l] e' := by
  -- Reverse the second hop, obtaining a short hop from the section
  -- to itself. Local uniqueness identifies it with the stationary one.
  obtain ⟨_, hb⟩ := hB.slice
  have := hb.finiteDimensional
  obtain ⟨_, hu, -⟩ := (AimAt.comp (q := (p, z)) cAt_fst hB).branch hB.joint
    (Hop.refl hb.good hb.pos)
  have tc := hg.prodMk_nhds hy'
  apply hu.compare_fees tc hy hy' he
  filter_upwards [hp, hp', tc.eventually hB.eventually_slice] with i h h' ⟨_, hb⟩
  exact ⟨(h'.symm hb.pos hb.hd).trans h hb.pos hb.hd, Hop.refl hb.good hb.pos⟩

variable {x : P → RPt d} {y : P → Z} {e : P → Pair}

theorem exists_continuation (hB : AimAt n m h j B p z)
    (hx : CAt n x p)
    (hg : ∀ᶠ q in 𝓝 p, (sys (m q) d).Good (h q) (x q) ∧ regJ (x q) = j q • north d)
    (hp : Hop (m p) (h p) (x p) (B p (j p, z)) δ) :
    ∃ (y : P → Z) (e : P → Pair), y p = z ∧ e p = δ ∧ CAt n y p ∧ CAt n e p ∧
      ∀ᶠ q in 𝓝 p, Hop (m q) (h q) (x q) (B q (j q, y q)) (e q) := by
  obtain ⟨g, h, -⟩ := hB.branch hx hp
  exact ⟨_, _, congrArg Prod.fst h.value, congrArg Prod.snd h.value, h.cat.fst, h.cat.snd,
    h.solves_open hg⟩

theorem cAt (hx : CAt n x p)
    (hy : ContinuousAt y p) (he : ContinuousAt e p)
    (hB : AimAt n m h j B p (y p))
    (hp : ∀ᶠ q in 𝓝 p, Hop (m q) (h q) (x q) (B q (j q, y q)) (e q)) :
    CAt n y p ∧ CAt n e p := by
  obtain ⟨g, h, -⟩ := hB.branch hx hp.self_of_nhds
  have hye : CAt n (fun q => (y q, e q)) p :=
    h.cat.congr_of_eventuallyEq (h.eq_germ (hy.prodMk_nhds he) hp).symm
  exact ⟨hye.fst, hye.snd⟩

theorem ncAt [Coord P] [Coord Z]
    (hx : NCAt x p) (hy : ContinuousAt y p) (he : ContinuousAt e p)
    (hB : AimAt n m h j B p (y p))
    (hp : ∀ᶠ q in 𝓝 p, Hop (m q) (h q) (x q) (B q (j q, y q)) (e q))
    (hm : NCAt m p) (hh : NCAt h p)
    (hb : NCAt (fun q : P × Z => B q.1 (j q.1, q.2)) (p, y p)) :
    NCAt y p ∧ NCAt e p := by
  obtain ⟨g, h, ng⟩ := hB.branch (AnalyticAt.cAt hx.analyticAt) hp.self_of_nhds
  have ng := ng hm hh hx hb (by
    filter_upwards [hp, (tendsto_id.prodMk_nhds hy).eventually hB.eventually] with q hp hB
    exact hB.adm hp)
  have hye : NCAt (fun q => (y q, e q)) p :=
    ng.congr (h.eq_germ (hy.prodMk_nhds he) hp)
  exact ⟨hye.fst, hye.snd⟩

end AimAt

open Classical in
/-- Choose a solution nearest the given seed, when there is such a solution. Use to
coordinate choices over large sets of parameters. -/
def Hop.solve (m : M) (h j : ℝ) (x : RPt d) (B : ℝ × Z → RPt d)
    (seed : Z × Pair) : Z × Pair :=
  let ok := fun v : Z × Pair => Hop m h x (B (j, v.1)) v.2
  if e : ∃ v, ok v ∧ ∀ w, ok w → dist v seed ≤ dist w seed then e.choose else seed

/-- If the seed is continuous at the basepoint and a solution there, it selects a
local branch, just as in `AimAt.exists_continuation`. -/
theorem AimAt.solve [CompleteSpace P]
    {B : P → ℝ × Z → RPt d} {x : P → RPt d} {seed : P → Z × Pair}
    (hs : ContinuousAt seed p) (hB : AimAt n m h j B p (seed p).1)
    (hx : CAt n x p)
    (hg : ∀ᶠ q in 𝓝 p, (sys (m q) d).Good (h q) (x q) ∧ regJ (x q) = j q • north d)
    (hp : Hop (m p) (h p) (x p) (B p (j p, (seed p).1)) (seed p).2) :
    let T := fun q => Hop.solve (m q) (h q) (j q) (x q) (B q) (seed q)
    T p = seed p ∧ CAt n T p ∧
      ∀ᶠ q in 𝓝 p, Hop (m q) (h q) (x q) (B q (j q, (T q).1)) (T q).2 := by
  intro T
  obtain ⟨g, h, -⟩ := hB.branch hx hp
  have eq : T =ᶠ[𝓝 p] g := by
    filter_upwards [h.nearest hs hg] with q near
    unfold T Hop.solve
    dsimp only
    split
    · rename_i H
      exact (near _).mp H.choose_spec
    · rename_i H
      exact (H ⟨_, (near _).mpr rfl⟩).elim
  exact ⟨eq.eq_of_nhds.trans h.value, h.cat.congr_of_eventuallyEq eq, by
    filter_upwards [eq, h.solves_open hg] with q eq hp
    rw [eq]; exact hp⟩

namespace CutAimAt

variable {B : P → Z → RPt d} [CompleteSpace P]

theorem unique (hB : CutAimAt n m h B p z)
    {g : ι → P} {x : ι → RPt d} {y y' : ι → Z} {e e' : ι → ℝ}
    (hg : Tendsto g l (𝓝 p))
    (hy : Tendsto y l (𝓝 z)) (hy' : Tendsto y' l (𝓝 z))
    (he : Tendsto (fun i => e i - e' i) l (𝓝 0))
    (hp : ∀ᶠ i in l, Pass (m (g i)) (h (g i)) (x i) (B (g i) (y i)) (e i))
    (hp' : ∀ᶠ i in l, Pass (m (g i)) (h (g i)) (x i) (B (g i) (y' i)) (e' i)) :
    y =ᶠ[l] y' ∧ e =ᶠ[l] e' := by
  obtain ⟨_, hb⟩ := hB.cut
  have := hb.finiteDimensional
  obtain ⟨_, hu⟩ := (CutAimAt.comp (q := (p, z)) cAt_fst hB).branch hB.joint
    (Pass.refl hb.good)
  have tc := hg.prodMk_nhds hy'
  apply hu.compare_fees tc hy hy' he
  filter_upwards [hp, hp', tc.eventually hB.eventually_cut] with i h h' ⟨_, hb⟩
  exact ⟨h'.symm.trans h hb.pos, Pass.refl hb.good⟩

theorem exists_continuation (hB : CutAimAt n m h B p z)
    {x : P → RPt d} {t : ℝ} (hx : CAt n x p)
    (hg : ∀ᶠ q in 𝓝 p, (sys (m q) d).Good (h q) (x q))
    (hp : Pass (m p) (h p) (x p) (B p z) t) :
    ∃ (y : P → Z) (e : P → ℝ), y p = z ∧ e p = t ∧ CAt n y p ∧ CAt n e p ∧
      ∀ᶠ q in 𝓝 p, Pass (m q) (h q) (x q) (B q (y q)) (e q) := by
  obtain ⟨g, h⟩ := hB.branch hx hp
  exact ⟨_, _, congrArg Prod.fst h.value, congrArg Prod.snd h.value, h.cat.fst, h.cat.snd,
    h.solves_open hg⟩

end CutAimAt

end OAI.MathematicalPhysics.NewtonianGravity.Two

/-! ## Symplecticity and direct maps -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter Symp Triple Shooting
open scoped ContDiff FastNormed FastBox Topology

variable {d : ℕ} {n k : ℕ∞ω} {X Y : Type} {P : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Ω : Bil X} {Ψ : Bil Y} {m : M} {h : ℝ} {p : P}

private lemma add_wedge_const (Ω : Bil P) (L : P →L[ℝ] ℝ) (c : ℝ) :
    Ω + wedge1 L (fderiv ℝ (fun _ => c) p) = Ω := by
  apply bil_ext; intro v w
  rw [add_apply, add_apply, wedge1_apply, fderiv_fun_const]
  change _ + (_ * 0 - _ * 0) = _
  rw [mul_zero, mul_zero, sub_zero, add_zero]

attribute [local irreducible] Symp.pull2 in
/-- General pullback identity with varying energy `h` and momentum `j`, fixed masses. -/
theorem Hop.pull2 {x y : P → RPt d} {e : P → Pair} {h j : P → ℝ}
    (hm : m.Pos) (hd : d = 2 ∨ d = 3)
    (hx : DifferentiableAt ℝ x p) (hy : DifferentiableAt ℝ y p)
    (he : DifferentiableAt ℝ e p) (hh : DifferentiableAt ℝ h p)
    (hj : ∀ᶠ q in 𝓝 p, regJ (y q) = j q • north d)
    (hp : ∀ᶠ q in 𝓝 p, Hop m (h q) (x q) (y q) (e q)) :
    pull2 (regForm d) y p +
        wedge1 (fderiv ℝ (fun q => (e q).2) p) (fderiv ℝ j p) =
      pull2 (regForm d) x p +
        wedge1 (fderiv ℝ (fun q => (e q).1) p) (fderiv ℝ h p) := by
  have good := hp.mono fun _ hp => hp.good_right hm hd
  have hv := sys_valid hm d
  obtain ⟨c, hc⟩ := good.self_of_nhds.exists_has hv
  have plot : Plot m h c y p := ⟨hm, hy, good, hc⟩
  have eq := hv.pull2_pass (Split.A.compatible m d) hx (diff_yaw he.snd hy) hh he.fst hp
  exact (plot.yaw_pull hd he.snd hj).symm.trans eq

theorem SliceFamilyAt.exists_continuation
    {A : Vars X → RPt d} {B : Vars Y → RPt d}
    {j : ℝ} {x : X} {y : Y} {δ : Pair}
    (hA : SliceFamilyAt n Ω A (m, h, j, x))
    (hB : SliceFamilyAt n Ψ B (m, h, j, y))
    (hp : Hop m h (A (m, h, j, x)) (B (m, h, j, y)) δ) :
    ∃ (f : Vars X → Y) (e : Vars X → Pair),
      f (m, h, j, x) = y ∧ e (m, h, j, x) = δ ∧
      CAt n f (m, h, j, x) ∧ CAt n e (m, h, j, x) ∧
      ∀ᶠ v in 𝓝 (m, h, j, x),
        Hop v.1 v.2.1 (A v) (B (v.1, v.2.1, v.2.2.1, f v)) (e v) := by
  have := hA.slice.finiteDimensional
  have aim := hB.aim (p := (m, h, j, x)) cAt_fst cAt_snd.fst cAt_snd.snd.fst
  exact aim.exists_continuation hA.cAt
    (hA.eventually_slice.mono fun _ h => ⟨h.good, h.regJ_eq⟩) hp

section
variable {A : ℝ × X → RPt d} {B : ℝ × Y → RPt d}

namespace SliceAt

theorem exists_continuation {j : ℝ} {x : X} {y : Y} {δ : Pair}
    (hA : SliceAt n m h Ω A (j, x))
    (hB : SliceAt n m h Ψ B (j, y))
    (hp : Hop m h (A (j, x)) (B (j, y)) δ) :
    ∃ (f : ℝ × X → Y) (e : ℝ × X → Pair),
      f (j, x) = y ∧ e (j, x) = δ ∧
      CAt n f (j, x) ∧ CAt n e (j, x) ∧
      ∀ᶠ v in 𝓝 (j, x), Hop m h (A v) (B (v.1, f v)) (e v) := by
  have := hA.finiteDimensional
  exact (hB.aim (p := (j, x)) cAt_fst).exists_continuation hA.cAt
    (hA.eventually_good.and hA.eventually_J) hp

theorem unique {j₀ : ℝ} {z : Y}
    (hB : SliceAt n m h Ψ B (j₀, z))
    {ι : Type*} {l : Filter ι} {j : ι → ℝ} {x : ι → RPt d} {y y' : ι → Y} {e e' : ι → Pair}
    (hj : Tendsto j l (𝓝 j₀)) (hy : Tendsto y l (𝓝 z)) (hy' : Tendsto y' l (𝓝 z))
    (he : Tendsto (fun i => e i - e' i) l (𝓝 0))
    (hp : ∀ᶠ i in l, Hop m h (x i) (B (j i, y i)) (e i))
    (hp' : ∀ᶠ i in l, Hop m h (x i) (B (j i, y' i)) (e' i)) :
    y =ᶠ[l] y' ∧ e =ᶠ[l] e' :=
  (hB.aim (p := j₀) .id).unique hj hy hy' he hp hp'

theorem pull_comp {j : P → ℝ} {x : P → X}
    (hj : DifferentiableAt ℝ j p)
    (hx : DifferentiableAt ℝ x p)
    (hA : SliceAt n m h Ω A (j p, x p)) :
    pull2 (regForm d) (fun q => A (j q, x q)) p = pull Ω (fderiv ℝ x p) :=
  pull_slice hj hx hA

private lemma diff {q : ℝ × X} (hA : SliceAt n m h Ω A q) :
    DifferentiableAt ℝ A q :=
  hA.cAt.differentiableAt (zero_lt_one.trans_le hA.one_le).ne'

private lemma diff_comp {j : P → ℝ} {x : P → X}
    (hA : SliceAt n m h Ω A (j p, x p))
    (hj : DifferentiableAt ℝ j p) (hx : DifferentiableAt ℝ x p) :
    DifferentiableAt ℝ (fun q => A (j q, x q)) p :=
  hA.diff.comp p (hj.prodMk hx)

private theorem diff_aux {j : P → ℝ} {x : P → RPt d} {y : P → Y} {e : P → Pair}
    (hj : DifferentiableAt ℝ j p) (hx : DifferentiableAt ℝ x p)
    (hy : ContinuousAt y p) (he : ContinuousAt e p)
    (hB : SliceAt n m h Ψ B (j p, y p))
    (hp : ∀ᶠ q in 𝓝 p, Hop m h (x q) (B (j q, y q)) (e q)) :
    (DifferentiableAt ℝ y p ∧ DifferentiableAt ℝ e p) ∧
      (∀ v, Dx p v j 0 → Dx p v x 0 → Dx p v y 0) := by
  obtain ⟨T, -, hT, -, un⟩ := (hB.aim (p := j p) .id).projection hp.self_of_nhds
  have eq : (fun q => (y q, e q)) =ᶠ[𝓝 p] T ∘ (fun q => (j q, x q)) := by
    filter_upwards [hp, ((hj.prodMk hx).continuousAt.prodMk_nhds
      (hy.prodMk_nhds he)).eventually un] with q hp h using (h hp).symm
  have dT := hT.differentiableAt (zero_lt_one.trans_le hB.one_le).ne'
  have d := (dT.comp p (hj.prodMk hx)).congr_of_eventuallyEq eq
  refine ⟨⟨d.fst, d.snd⟩, fun v dj dx => ?_⟩
  have dt := (Dx.fderiv dT 0).congr (map_zero _)
  exact ((dt.comp (x := p) (f := fun q => (j q, x q)) (dj.prodMk dx)).congr_of_eventuallyEq eq).fst

theorem differentiable_of_hop {j : P → ℝ} {x : P → RPt d} {y : P → Y} {e : P → Pair}
    (hj : DifferentiableAt ℝ j p)
    (hx : DifferentiableAt ℝ x p)
    (hy : ContinuousAt y p)
    (he : ContinuousAt e p)
    (hB : SliceAt n m h Ψ B (j p, y p))
    (hp : ∀ᶠ q in 𝓝 p, Hop m h (x q) (B (j q, y q)) (e q)) :
    DifferentiableAt ℝ y p ∧ DifferentiableAt ℝ e p :=
  (diff_aux hj hx hy he hB hp).1

theorem pull_of_hop {j : P → ℝ} {x : P → X} {y : P → Y} {e : P → Pair}
    (hj : DifferentiableAt ℝ j p)
    (hx : DifferentiableAt ℝ x p)
    (hy : ContinuousAt y p)
    (he : ContinuousAt e p)
    (hA : SliceAt n m h Ω A (j p, x p))
    (hB : SliceAt k m h Ψ B (j p, y p))
    (hp : ∀ᶠ q in 𝓝 p, Hop m h (A (j q, x q)) (B (j q, y q)) (e q)) :
    pull Ψ (fderiv ℝ y p) + wedge1 (fderiv ℝ (fun q => (e q).2) p) (fderiv ℝ j p) =
      pull Ω (fderiv ℝ x p) := by
  have da := hA.diff_comp hj hx
  obtain ⟨dy, de⟩ := hB.differentiable_of_hop hj da hy he hp
  have eq := Hop.pull2 hA.pos hA.hd da (hB.diff_comp hj dy) de
    (differentiableAt_const h)
    ((hj.prodMk dy).continuousAt.eventually hB.eventually_J) hp
  rw [hA.pull_comp hj hx, hB.pull_comp hj dy, add_wedge_const] at eq
  exact eq

theorem preserves {j : ℝ} {x : X} {y : X → Y} {e : X → Pair}
    (hA : SliceAt n m h Ω A (j, x))
    (hy : ContinuousAt y x)
    (hB : SliceAt k m h Ψ B (j, y x))
    (he : ContinuousAt e x)
    (hp : ∀ᶠ u in 𝓝 x, Hop m h (A (j, u)) (B (j, y u)) (e u)) :
    Preserves Ω Ψ (fderiv ℝ y x) := by
  have eq := hA.pull_of_hop (differentiableAt_const j) differentiableAt_id hy he hB hp
  rw [add_wedge_const, fderiv_id, pull_id] at eq
  exact preserves_iff.mpr eq

private lemma dx_zero {x : P → X} {j : ℝ} {v : P}
    (hA : SliceAt n m h Ω A (j, x p)) (dx : Dx p v x 0) :
    Dx p v (fun q => A (j, x q)) 0 :=
  ((Dx.fderiv hA.diff 0).congr (map_zero _)).comp (x := p) (f := fun q => (j, x q))
    ((Dx.const p v j).prodMk dx)

theorem tangent {j : ℝ} {x : P → X} {y : P → Y} {e : P → Pair}
    (hx : DifferentiableAt ℝ x p)
    (hy : ContinuousAt y p)
    (he : ContinuousAt e p)
    (hA : SliceAt n m h Ω A (j, x p))
    (hB : SliceAt k m h Ψ B (j, y p))
    (hp : ∀ᶠ q in 𝓝 p, Hop m h (A (j, x q)) (B (j, y q)) (e q)) :
    DifferentiableAt ℝ y p ∧
      pull Ψ (fderiv ℝ y p) = pull Ω (fderiv ℝ x p) ∧
      ∀ v, fderiv ℝ y p v = 0 ↔ fderiv ℝ x p v = 0 := by
  have dj := differentiableAt_const (𝕜 := ℝ) (x := p) j
  have d := hB.diff_aux dj (hA.diff_comp dj hx) hy he hp
  have dy := d.1.1
  have d' := hA.diff_aux dj (hB.diff_comp dj dy) hx.continuousAt he.neg
    (hp.mono fun _ h => h.symm hA.pos hA.hd)
  have eq := hA.pull_of_hop dj hx hy he hB hp
  rw [add_wedge_const] at eq
  exact ⟨dy, eq, fun v =>
    ⟨fun h => (d'.2 v (.const ..) (hB.dx_zero (.mk dy h))).eq,
     fun h => (d.2 v (.const ..) (hA.dx_zero (.mk hx h))).eq⟩⟩

end SliceAt

theorem FlowsAlong.tangent {j : ℝ} {x : P → X} {y : P → Y}
    (hx : DifferentiableAt ℝ x p)
    (hy : ContinuousAt y p)
    (hA : SliceAt n m h Ω A (j, x p))
    (hB : SliceAt k m h Ψ B (j, y p))
    (hf : FlowsAlong (𝓝 p) (fun _ => m) (fun _ => h)
      (fun q => A (j, x q)) (fun q => B (j, y q))) :
    DifferentiableAt ℝ y p ∧
      pull Ψ (fderiv ℝ y p) = pull Ω (fderiv ℝ x p) ∧
      ∀ v, fderiv ℝ y p v = 0 ↔ fderiv ℝ x p v = 0 := by
  obtain ⟨_, he⟩ := hf
  exact hA.tangent hx hy he.self_of_nhds.1 hB (he.mono fun _ h => h.2.1)

end

namespace CutAt

variable {A : X → RPt d} {B : Y → RPt d}

theorem exists_continuation {x : X} {y : Y} {t : ℝ}
    (hA : CutAt n m h Ω A x)
    (hB : CutAt n m h Ψ B y)
    (hp : Pass m h (A x) (B y) t) :
    ∃ (f : X → Y) (e : X → ℝ),
      f x = y ∧ e x = t ∧ CAt n f x ∧ CAt n e x ∧
      ∀ᶠ u in 𝓝 x, Pass m h (A u) (B (f u)) (e u) := by
  have := hA.finiteDimensional
  exact (hB.aim x).exists_continuation hA.cAt hA.eventually_good hp

theorem unique {z : Y}
    (hB : CutAt n m h Ψ B z)
    {ι : Type*} {l : Filter ι} {x : ι → RPt d} {y y' : ι → Y} {e e' : ι → ℝ}
    (hy : Tendsto y l (𝓝 z)) (hy' : Tendsto y' l (𝓝 z))
    (he : Tendsto (fun i => e i - e' i) l (𝓝 0))
    (hp : ∀ᶠ i in l, Pass m h (x i) (B (y i)) (e i))
    (hp' : ∀ᶠ i in l, Pass m h (x i) (B (y' i)) (e' i)) :
    y =ᶠ[l] y' ∧ e =ᶠ[l] e' :=
  (hB.aim (0 : ℝ)).unique tendsto_const_nhds hy hy' he hp hp'

theorem preserves {x : X} {y : X → Y} {e : X → ℝ}
    (hA : CutAt n m h Ω A x)
    (hy : DifferentiableAt ℝ y x)
    (hB : CutAt k m h Ψ B (y x))
    (he : DifferentiableAt ℝ e x)
    (hp : ∀ᶠ u in 𝓝 x, Pass m h (A u) (B (y u)) (e u)) :
    Preserves Ω Ψ (fderiv ℝ y x) := by
  have da := hA.cAt.differentiableAt (zero_lt_one.trans_le hA.one_le).ne'
  have db := hB.cAt.differentiableAt (zero_lt_one.trans_le hB.one_le).ne'
  have eq := (sys_valid hA.pos d).pull2_pass (Split.A.compatible m d)
    da (db.comp x hy) (differentiableAt_const h) he hp
  rw [add_wedge_const, hA.pull_eq, pull2_comp _ db hy, pull2, hB.pull_eq] at eq
  exact preserves_iff.mpr eq

end CutAt

end OAI.MathematicalPhysics.NewtonianGravity.Two
