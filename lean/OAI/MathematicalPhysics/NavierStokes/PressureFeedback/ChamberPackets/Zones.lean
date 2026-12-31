module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Probe
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.BasicCalculusOfQCBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RegularityCalculusForRawFields
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices

/-!
# Localizations and transfer through the chart

* Qualitative support rules for flat fields.
  `Lives`: support in a flat-label set.
  `Zoned`: angle independence outside it.
  Neither one is part of `Packet`: they are separate conditions,
  preserved by linear operations (including probe projections)
  and suitable local constructions.
* Exact identities through `Camera.push`.
* Working with levels and nests.
* `Strong` calculus for both flat and wall labels; chart estimates.

Thus we can localize our fields to where the chart is exact, transfer
values there without approximation, and get global spatial prices
at either end. Quantitative QC (handling high-order generators) will
only be asked for in flat space.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace PressureFeedback.ChamberPackets
open scoped FastNormed FastVector FastPacket

/-! ## Preserving flat localizations -/

section

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {f f' : World → E} {g : World → F} {s t : Set R3}

section

omit [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem Lives.mono (hf : Lives f s) (h : s ⊆ t) : Lives f t :=
  fun x hx => hf x (mt (@h x) hx)

omit [NormedAddCommGroup E] in
theorem Zoned.mono (hf : Zoned f s) (h : s ⊆ t) : Zoned f t :=
  fun x hx => hf x (mt (@h x) hx)

omit [NormedAddCommGroup E] in
theorem Zoned.inter (hs : Zoned f s) (ht : Zoned f t) : Zoned f (s ∩ t) := by
  intro x hx
  by_cases h : x ∈ s
  · exact ht x (fun h' => hx ⟨h, h'⟩)
  · exact hs x h

theorem Lives.zoned (hf : Lives f s) : Zoned f s :=
  fun x hx b b' => (hf x hx b).trans (hf x hx b').symm

theorem Lives.add (hf : Lives f s) (hf' : Lives f' s) :
    Lives (fun v => f v + f' v) s := by
  intro x hx b; simp [hf x hx, hf' x hx]

theorem Lives.sub (hf : Lives f s) (hf' : Lives f' s) :
    Lives (fun v => f v - f' v) s := by
  intro x hx b; simp [hf x hx, hf' x hx]

theorem Zoned.add (hf : Zoned f s) (hf' : Zoned f' s) :
    Zoned (fun v => f v + f' v) s :=
  fun x hx b b' => congrArg₂ (· + ·) (hf x hx b b') (hf' x hx b b')

theorem Zoned.sub (hf : Zoned f s) (hf' : Zoned f' s) :
    Zoned (fun v => f v - f' v) s :=
  fun x hx b b' => congrArg₂ (· - ·) (hf x hx b b') (hf' x hx b b')

theorem Cyclic.add (hf : Cyclic f) (hf' : Cyclic f') :
    Cyclic (fun v => f v + f' v) :=
  fun x b b' he => congrArg₂ (· + ·) (hf x b b' he) (hf' x b b' he)

theorem Cyclic.sub (hf : Cyclic f) (hf' : Cyclic f') :
    Cyclic (fun v => f v - f' v) :=
  fun x b b' he => congrArg₂ (· - ·) (hf x b b' he) (hf' x b b' he)

theorem Zoned.sum {ι : Type*} {I : Finset ι} {f : ι → World → E}
    (h : ∀ i ∈ I, Zoned (f i) s) :
    Zoned (fun v => ∑ i ∈ I, f i v) s :=
  fun x hx b b' => Finset.sum_congr rfl (fun i hi => h i hi x hx b b')

theorem Cyclic.sum {ι : Type*} {I : Finset ι} {f : ι → World → E}
    (h : ∀ i ∈ I, Cyclic (f i)) :
    Cyclic (fun v => ∑ i ∈ I, f i v) :=
  fun x b b' he => Finset.sum_congr rfl (fun i hi => h i hi x b b' he)

theorem Lives.sum {ι : Type*} {I : Finset ι} {f : ι → World → E}
    (h : ∀ i ∈ I, Lives (f i) s) :
    Lives (fun v => ∑ i ∈ I, f i v) s :=
  fun x hx b => Finset.sum_eq_zero (fun i hi => h i hi x hx b)

theorem Lives.evt (hf : Lives f s) (hs : IsClosed s) {x} (hx : x ∉ s) :
    ∀ᶠ y in 𝓝 x, ∀ b, f (y, b) = 0 :=
  (hs.isOpen_compl.eventually_mem hx).mono (fun y hy => hf y hy)

omit [NormedAddCommGroup E] in
theorem Zoned.evt (hf : Zoned f s) (hs : IsClosed s) {x} (hx : x ∉ s) :
    ∀ᶠ y in 𝓝 x, ∀ b b', f (y, b) = f (y, b') :=
  (hs.isOpen_compl.eventually_mem hx).mono (fun y hy => hf y hy)

end

theorem Lives.map (L : E →L[ℝ] F) (hf : Lives f s) :
    Lives (fun v => L (f v)) s :=
  fun x hx b => (congrArg L (hf x hx b)).trans (map_zero L)

theorem Zoned.map (L : E →L[ℝ] F) (hf : Zoned f s) :
    Zoned (fun v => L (f v)) s :=
  fun x hx b b' => congrArg L (hf x hx b b')

theorem Cyclic.map (L : E →L[ℝ] F) (hf : Cyclic f) :
    Cyclic (fun v => L (f v)) :=
  fun x b b' he => congrArg L (hf x b b' he)

theorem Lives.bilin (L : E →L[ℝ] F →L[ℝ] G) (hf : Lives f s) (g : World → F) :
    Lives (fun v => L (f v) (g v)) s := by
  intro x hx b
  simp [hf x hx]

theorem Lives.bilin' (L : E →L[ℝ] F →L[ℝ] G) (f : World → E) (hg : Lives g s) :
    Lives (fun v => L (f v) (g v)) s :=
  hg.bilin L.flip f

theorem Zoned.bilin (L : E →L[ℝ] F →L[ℝ] G) (hf : Zoned f s) (hg : Zoned g s) :
    Zoned (fun v => L (f v) (g v)) s :=
  fun x hx b b' => congrArg₂ (fun a b => L a b) (hf x hx b b') (hg x hx b b')

theorem Lives.mode (hf : Lives f s) (m) : Lives (mode m f) s := by
  intro x hx b
  simp [ChamberPackets.mode, probeShift, hf x hx]

theorem Zoned.mode (hf : Zoned f s) (m) : Zoned (mode m f) s :=
  fun x hx b b' => intervalIntegral.integral_congr fun t _ =>
    congrArg (probeKernel m t • ·)
      (hf x hx (b + (Pi.single probe t : Ang)) (b' + (Pi.single probe t : Ang)))

theorem Lives.lowPass (hf : Lives f s) (N) : Lives (lowPass N f) s :=
  Lives.sum (fun m _ => hf.mode m)

theorem Zoned.lowPass (hf : Zoned f s) (N) : Zoned (lowPass N f) s :=
  Zoned.sum (fun m _ => hf.mode m)

/-- A non-constant probe mode vanishes where angles are forbidden. -/
theorem Zoned.lives_mode [CompleteSpace E] (hf : Zoned f s) {m : ℕ} (hm : m ≠ 0) :
    Lives (ChamberPackets.mode m f) s := by
  intro x hx b
  have eq t : f (probeShift t (x, b)) = f (x, b) := hf x hx _ _
  simpa [hm] using mode_of_const m eq

theorem Lives.deriv_spatial (hf : Lives f s) (hs : IsClosed s) :
    Lives (jac f) s := by
  intro x hx b
  have e : slice f b =ᶠ[𝓝 x] (fun _ => 0) := (hf.evt hs hx).mono (fun _ h => h b)
  change fderiv ℝ (slice f b) x = 0
  rw [e.fderiv_eq]; simp

theorem Zoned.deriv_spatial (hf : Zoned f s) (hs : IsClosed s) :
    Zoned (jac f) s := by
  intro x hx b b'
  have e : slice f b =ᶠ[𝓝 x] slice f b' := (hf.evt hs hx).mono (fun _ h => h b b')
  exact e.fderiv_eq

theorem Cyclic.deriv_spatial (hf : Cyclic f) : Cyclic (jac f) := by
  intro x b b' he
  have e : slice f b = slice f b' := funext fun y => hf y b b' he
  exact congrArg (fun u => fderiv ℝ u x) e

omit [NormedSpace ℝ E] in
theorem Lives.support (hf : Lives f s) (b) : Function.support (slice f b) ⊆ s :=
  Function.support_subset_iff'.mpr fun x hx => hf x hx b

/-! ## Fields trivial in angles -/

section

variable (u : R3 → E)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cyclic_blank : Cyclic (blank u) :=
  fun _ _ _ _ => rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem zoned_blank : Zoned (blank u) s :=
  fun _ _ _ _ => rfl

omit [NormedSpace ℝ E] in
theorem lives_blank (h : Function.support u ⊆ s) : Lives (blank u) s :=
  fun _ hx _ => Function.support_subset_iff'.mp h _ hx

end

section

variable {u : World → ℝ} {v : World → E}

theorem Lives.smul (h : Lives u s) (v : World → E) :
    Lives (fun x => u x • v x) s := fun _ hx _ => by simp only [h _ hx, zero_smul]

theorem Lives.smul' (u : World → ℝ) (h : Lives v s) :
    Lives (fun x => u x • v x) s := fun _ hx _ => by simp only [h _ hx, smul_zero]

theorem Zoned.smul (hu : Zoned u s) (hv : Zoned v s) :
    Zoned (fun x => u x • v x) s := fun _ hx a b => by simp only [hu _ hx a b, hv _ hx a b]

theorem Zoned.mask (h : Zoned v s) (u : R3 → ℝ) :
    Zoned (fun x => u x.1 • v x) s :=
  (zoned_blank u).smul h

end

/-! ## Chart identities

On functions supported in the core, `push` means extending by zero outside the
image. This transports qualitative spatial smoothness and is exact even though
the formula uses a cutoff.
-/

namespace Camera

variable {p : CostBounds} {c : Camera p}

theorem push_add (u v : R3 → E) :
    c.push (fun x => u x + v x) = fun x => c.push u x + c.push v x :=
  funext fun _ => smul_add ..

namespace ChartOk

variable (hc : c.ChartOk)
include hc

theorem smooth_push {u : R3 → E} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (c.push u) :=
  hc.edge.smul (hu.comp hc.h)

theorem push_e (u : R3 → E) {x} (hx : x ∈ c.C 1000) :
    c.push u (c.e x) = u x := by
  rw [push, hc.one hx, one_smul, hc.left hx]

theorem push_support (u : R3 → E) :
    Function.support (c.push u) ⊆ c.e '' Function.support u := by
  intro x hx
  have hs : x ∈ Function.support c.edge := by
    intro he; exact hx (by rw [push, he, zero_smul])
  refine ⟨c.h x, ?_, hc.right hs⟩
  intro hh; exact hx (by rw [push, hh, smul_zero])

theorem push_vanish {u : R3 → E} (hu : Function.support u ⊆ s)
    {x} (hx : x ∉ c.e '' s) :
    c.push u x = 0 :=
  Function.support_subset_iff'.mp ((hc.push_support u).trans (image_mono hu)) _ hx

theorem push_bilin (L : E →L[ℝ] F →L[ℝ] G) {u : R3 → E} (v : R3 → F)
    (hu : Function.support u ⊆ c.C 1000) :
    c.push (fun x => L (u x) (v x)) = fun x => L (c.push u x) (c.push v x) := by
  ext x
  by_cases hx : c.edge x = 0
  · simp [push, hx]
  by_cases he : u (c.h x) = 0
  · simp [push, he]
  have h := hc.one (hu he)
  rw [hc.right hx] at h
  simp [push, h]

theorem right_near {x} (hx : x ∈ c.C 1000) :
    c.e ∘ c.h =ᶠ[𝓝 (c.e x)] id :=
  (hc.edge.continuous.continuousAt.eventually_ne (ne_zero_of_eq_one (hc.one hx))).mono
    fun _ hy => hc.right hy

/-- Transfer a flat-space neighborhood statement to the wall. -/
theorem nearby {x} (hx : x ∈ c.C 1000) {P : R3 → Prop}
    (hp : ∀ᶠ y in 𝓝 x, P (c.e y)) : ∀ᶠ y in 𝓝 (c.e x), P y := by
  have hh : Tendsto c.h (𝓝 (c.e x)) (𝓝 x) := by
    simpa [hc.left hx] using (hc.h.continuous.continuousAt (x := c.e x)).tendsto
  filter_upwards [hh.eventually hp, hc.right_near hx] with y hy he
  exact (show c.e (c.h y) = y from he) ▸ hy

/-- Wall derivative of a pushed field supported in the core.
On the open edge region, push is locally mere composition.
Secondly, its derivative vanishes anywhere the edge multiplier
differs from 1 (regardless of what `h` does there), since so does
the field locally. -/
theorem push_fderiv {u : R3 → E} (hu : Function.support u ⊆ c.C 1000)
    (su : ContDiff ℝ ∞ u) :
    fderiv ℝ (c.push u) = fun x => (c.push (fderiv ℝ u) x).comp (fderiv ℝ c.h x) := by
  funext x
  have h : fderiv ℝ (c.push u) x = c.edge x • fderiv ℝ (c.push u) x := by
    by_cases hx : c.edge x = 1
    · rw [hx, one_smul]
    · have e : c.push u =ᶠ[𝓝 x] 0 := by
        filter_upwards [hc.edge.continuous.continuousAt.eventually_ne hx] with y hy
        exact hc.push_vanish hu (by rintro ⟨_, hz, rfl⟩; exact hy (hc.one hz))
      simp [e.fderiv_eq]
  rw [h, push, ContinuousLinearMap.smul_comp]
  by_cases hx : c.edge x = 0
  · simp [hx]
  have e : c.push u =ᶠ[𝓝 x] u ∘ c.h := by
    filter_upwards [hc.edge.continuous.continuousAt.eventually_ne hx] with y hy
    by_cases he : u (c.h y) = 0
    · simp [push, he]
    · simpa [hc.right hy] using hc.push_e u (hu he)
  rw [e.fderiv_eq, fderiv_comp _ (su.differentiable (by simp) _) (hc.h.differentiable (by simp) _)]

end ChartOk

end Camera

variable {p : CostBounds} {c : Camera p} {n : Nest} {i j : ℝ}

/-! ## Using nest levels -/

namespace Nest.Ok

/-- Support of flat cutoffs. -/
theorem lives (hn : n.Ok c) (hi : i ∈ levels) :
    Lives (blank (n.cut i)) (n (i + p.tick)) :=
  lives_blank _ (hn.supp hi)

theorem zero (hn : n.Ok c) (hi : i ∈ levels) {x} (hx : x ∉ n (i + p.tick)) :
    n.cut i =ᶠ[𝓝 x] 0 :=
  ((hn.closed _).isOpen_compl.eventually_mem hx).mono
    (Function.support_subset_iff'.mp (hn.supp hi))

theorem margin_mem (hn : n.Ok c) (hi : i ∈ levels) {x} (hx : x ∈ n i) :
    n (i + p.tick) ∈ 𝓝 x :=
  mem_of_superset (hn.one hi hx) (fun _ hy => hn.supp hi (ne_zero_of_eq_one hy))

theorem support (hn : n.Ok c) (hi : i ∈ levels) (hj : i + p.tick ≤ j) :
    Function.support (n.cut i) ⊆ n j :=
  (hn.supp hi).trans (hn.mono hj)

theorem push_one (hn : n.Ok c) (hc : c.ChartOk) (hi : i ∈ levels)
    (hs : n (i + p.tick) ⊆ c.C 1000) {x} (hx : x ∈ n i) :
    c.push (n.cut i) =ᶠ[𝓝 (c.e x)] fun _ => 1 := by
  let u := {y | n.cut i y = 1}
  have hu : u ⊆ c.C 1000 := fun y hy => hs (hn.supp hi (ne_zero_of_eq_one hy))
  refine hc.nearby (hu (hn.one hi hx).self_of_nhds) ?_
  filter_upwards [hn.one hi hx] with y hy
  exact (hc.push_e _ (hu hy)).trans hy

end Nest.Ok

theorem Nest.Ok.inner [p.Ready] (h : n.Ok c) (hi : i ∈ levels)
    (hj : i + 0.0001 ≤ j) : n i ⊆ interior (n j) :=
  fun _ hx => mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (h.margin_mem hi hx) (h.mono (p.tick_room hj)))

namespace Camera.FlatOk

theorem A_into_C (h : c.FlatOk) (hi : i ≤ 1000) (hj : 0 ≤ j) : c.A i ⊆ c.C j :=
  (h.A.mono hi).trans (h.AC.trans (h.C.mono hj))

theorem B_into_C (h : c.FlatOk) (hi : i ≤ 1000) (hj : 0 ≤ j) : c.B i ⊆ c.C j :=
  (h.B.mono hi).trans (h.BC.trans (h.C.mono hj))

theorem A_into_W (h : c.FlatOk) (hi : i ≤ 1000) (hj : 0 ≤ j) : c.A i ⊆ c.W j :=
  (h.A.mono hi).trans (h.AW.trans (h.W.mono hj))

end Camera.FlatOk

end

/-! ## The strong spatial bound

This is the time-dependent version of `Sharp` (the E piece
on its own, without probe weights or QC).
-/

open _root_.MeasureTheory

variable {X E F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {p : CostBounds} {k : ℕ} {f g : ℝ → X → E} {A B : ℝ}

namespace Strong

theorem nonneg (hf : Strong p k f A) : 0 ≤ A :=
  (hf.sharp 0).nonneg univ_nonempty

theorem norm_le (hf : Strong p k f A) (t x) : ‖f t x‖ ≤ A :=
  (hf.sharp t).norm_le trivial

theorem congr (hf : Strong p k f A) (he : ∀ t x, g t x = f t x) :
    Strong p k g A := by
  rwa [show g = f from funext fun t => funext (he t)]

theorem weaken (hf : Strong p k f A) (ha : A ≤ B) :
    Strong p k f B :=
  ⟨hf.good, fun t => (hf.sharp t).weaken ha⟩

theorem order (hf : Strong p k f A) {j} (hj : j ≤ k) :
    Strong p j f A :=
  ⟨hf.good, fun t => (hf.sharp t).order hj⟩

theorem static {f : X → E} (hf : ContDiff ℝ ∞ f) (ha : Sharp p k f A) :
    Strong p k (fun _ => f) A :=
  ⟨.of_contDiff hf, fun _ => ha⟩

theorem zero : Strong p k (0 : ℝ → X → E) 0 :=
  static contDiff_const HolderJetOn.zero

theorem param {f : ℝ → E} (hf : ContinuousOnR f univ) (hb : ∀ t, ‖f t‖ ≤ A) :
    Strong p k (fun t (_ : X) => f t) A :=
  ⟨.param hf hb, fun t => (HolderJetOn.const _).weaken (hb t)⟩

theorem gate (hf : Strong p k f A) (a : ℝ) :
    Strong p k (gate a f) A := by
  refine ⟨hf.good.gate a, fun t => ?_⟩
  rcases lt_or_ge t a with h | h
  · rw [gate_eq_zero f h]; exact HolderJetOn.zero.weaken hf.nonneg
  · rw [gate_eq f h]; exact hf.sharp _

theorem time (hf : Strong p k f A) {τ : ℝ → ℝ} (hτ : ContinuousOnR τ univ)
    (hm : Monotone τ) : Strong p k (fun t => f (τ t)) A :=
  ⟨hf.good.time hτ hm, fun _ => hf.sharp _⟩

variable [FiniteDimensional ℝ X] [CompleteSpace E]

theorem add (hf : Strong p k f A) (hg : Strong p k g B) :
    Strong p k (f + g) (A + B) :=
  ⟨hf.good.add hg.good, fun t => (hf.sharp t).add (hg.sharp t)⟩

theorem neg (hf : Strong p k f A) : Strong p k (-f) A :=
  ⟨hf.good.neg, fun t => (hf.sharp t).neg⟩

theorem sub (hf : Strong p k f A) (hg : Strong p k g B) :
    Strong p k (f - g) (A + B) :=
  ⟨hf.good.sub hg.good, fun t => (hf.sharp t).sub (hg.sharp t)⟩

theorem map (L : E →L[ℝ] F) (hf : Strong p k f A) :
    Strong p k (fun t x => L (f t x)) (‖L‖ * A) :=
  ⟨hf.good.map L, fun t => (hf.sharp t).map L⟩

theorem const_smul (hf : Strong p k f A) (a : ℝ) :
    Strong p k (a • f) (|a| * A) :=
  ⟨hf.good.const_smul _, fun t => (hf.sharp t).const_smul _⟩

theorem smul {m : ℝ → X → ℝ} (hm : Strong p k m A) (hf : Strong p k f B) :
    Strong p k (fun t x => m t x • f t x) (2 * (A * B)) :=
  ⟨hm.good.smul hf.good, fun t => (hm.sharp t).smul (hf.sharp t)⟩

theorem bilin [CompleteSpace F] {g : ℝ → X → F} (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Strong p k f A) (hg : Strong p k g B) :
    Strong p k (fun t x => L (f t x) (g t x)) (2 * (‖L‖ * (A * B))) :=
  ⟨hf.good.bilin hg.good L, fun t => (hf.sharp t).bilin L (hg.sharp t)⟩

theorem clm [CompleteSpace F] {g : ℝ → X → E →L[ℝ] F}
    (hg : Strong p k g A) (hf : Strong p k f B) :
    Strong p k (fun t x => g t x (f t x)) (2 * (A * B)) :=
  ⟨hg.good.clm hf.good, fun t => (hg.sharp t).clm_apply (hf.sharp t)⟩

theorem fderiv [p.Ready] (hf : Strong p (k + 1) f A) :
    Strong p k (fun t => fderiv ℝ (f t)) ((k + 1 : ℝ) * p.V * A) := by
  refine ⟨hf.good.fderiv, fun t => ?_⟩
  simpa only [div_inv_eq_mul] using (hf.sharp t).fderiv (by spend [])

end Strong

section

variable [FiniteDimensional ℝ X] [CompleteSpace E]

theorem eOn_integral (hf : Good f) {a b : ℝ} (hab : a ≤ b) {s : Set X}
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume a b)
    (h : ∀ t ∈ Ioc a b, EOn p k (f t) s (w t)) :
    EOn p k (fun x => ∫ t in a..b, f t x) s (∫ t in a..b, w t) := by
  have hI := hf.smoothIntegrand_Ioc a b
  simp only [intervalIntegral.integral_of_le hab]
  refine HolderJetOn.integral ?_ hw.1
    ((ae_restrict_mem measurableSet_Ioc).mono h)
  exact fun _ _ => SmoothIntegrand.integralJetAt (hI.of_le (nat_le_infty k)) trivial

theorem eOn_integral_const (hf : Good f) {a b : ℝ} (hab : a ≤ b) {s : Set X}
    (h : ∀ t ∈ Ioc a b, EOn p k (f t) s A) :
    EOn p k (fun x => ∫ t in a..b, f t x) s ((b - a) * A) := by
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    eOn_integral hf hab (w := fun _ => A) intervalIntegrable_const h

theorem Strong.prim (hf : Strong p k f A) {a b : ℝ} (hab : a ≤ b) :
    Strong p k (prim a b f) ((b - a) * A) :=
  ⟨hf.good.prim a b, fun t =>
    (eOn_integral_const hf.good (clip_mem hab t).1 (fun _ _ => hf.sharp _)).weaken
      (mul_le_mul_of_nonneg_right (sub_le_sub_right (clip_mem hab t).2 _) hf.nonneg)⟩

end

/-! ## Interpolate from values -/

variable [p.Ready]

theorem interpCost_pow (p : CostBounds) [p.Ready] (hk : k ≤ 1000) :
    interpCost 1 ^ k ≤ p.S := by
  have hlo := one_le_interpCost 1
  exact (pow_le_pow_right₀ hlo hk).trans (by spend [interpCost_one_le, hlo])

/-- Pay one derivative to turn values smallness into norm smallness.

Interpolate values against order k+1 to bound order k;
then interpolate halfway. With our finite range of k this gives
the fixed power 0.0005. -/
theorem Sharp.interp {f : X → E} (hf : Sharp p (k + 1) f A)
    (hk : k + 1 ≤ 1000) (h : ∀ x, ‖f x‖ ≤ B) :
    Sharp p k f (p.S * B ^ (0.0005 : ℝ) * A ^ (0.9995 : ℝ)) := by
  have ha := hf.nonneg univ_nonempty
  have hb := (norm_nonneg _).trans (h 0)
  have hk' : (k : ℝ) ≤ 999 := by exact_mod_cast (by omega : k ≤ 999)
  have hj : JetBoundOn k 1 p.V⁻¹ f univ _ := fun x _ =>
    (hf.jetOn.subset (subset_univ _)).interp (by spend []) (fun y _ => h y)
      (θ := 0.999) (by norm_num) (by norm_num) (by push_cast; linarith)
  refine (hf.jetOn.holder_between hj convex_univ (by spend [])
    (by constructor <;> norm_num)).weaken ?_
  spend [ha, hb, hk', pow_nonneg (interpCost_pos 1).le (k + 1), interpCost_pow p hk]

theorem Strong.interp (hf : Strong p (k + 1) f A)
    (hk : k + 1 ≤ 1000) (h : ∀ t x, ‖f t x‖ ≤ B) :
    Strong p k f (p.S * B ^ (0.0005 : ℝ) * A ^ (0.9995 : ℝ)) :=
  ⟨hf.good, fun t => (hf.sharp t).interp hk (h t)⟩

/-! ## Charts -/

section

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {c : Camera p} {s d : Set R3}

section

variable {f : R3 → H}

omit [p.Ready] in
/-- Transfer a raw bound (also at smaller scale) through a chart with
sharp global Jacobian. -/
theorem chart_transfer {r P Q : ℝ} (hf : HolderJetOn k (1 / 2) r f d A)
    {φ : R3 → R3} (hs : ContDiff ℝ ∞ φ)
    (hφ : Sharp p (k - 1) (fderiv ℝ φ) P)
    (hk : k ≤ 1000) (hm : MapsTo φ s d) (hr : 0 < r) (hr' : r ≤ p.V⁻¹)
    (hP : 1000 ≤ P) (hQ : P ^ 3001 ≤ Q) :
    HolderJetOn k (1 / 2) r (f ∘ φ) s (Q * A) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact .empty
  refine (hf.comp_convex (hφ.shrink (by norm_num) hr') hs convex_univ (subset_univ _) hm hr
    (by constructor <;> norm_num) (by linarith only [hP])
    (le_trans (by exact_mod_cast hk) hP)).weaken ?_
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by linarith only [hP]) (show 3 * k + 1 ≤ 3001 by omega)).trans hQ)
    (hf.nonneg ⟨_, hm hx⟩)

theorem EOn.comp_chart (hf : EOn p k f d A) {φ : R3 → R3} (hs : ContDiff ℝ ∞ φ)
    (hφ : Sharp p (k - 1) (fderiv ℝ φ) (p.a 880))
    (hk : k ≤ 1000) (hm : MapsTo φ s d) :
    EOn p k (f ∘ φ) s (p.a 880.05 * A) :=
  chart_transfer hf hs hφ hk hm (by spend []) le_rfl (by spend []) (by spend [])

theorem EOn.comp_e (hf : EOn p k f d A) (hc : c.ChartOk)
    (hk : k ≤ 400) (hm : MapsTo c.e s d) :
    EOn p k (f ∘ c.e) s (p.a 880.05 * A) :=
  hf.comp_chart hc.e (hc.de.order (by omega)) (by omega) hm

theorem EOn.comp_h (hf : EOn p k f d A) (hc : c.ChartOk)
    (hk : k ≤ 400) (hm : MapsTo c.h s d) :
    EOn p k (f ∘ c.h) s (p.a 880.05 * A) :=
  hf.comp_chart hc.h (hc.dh.order (by omega)) (by omega) hm

theorem EOn.push (hf : EOn p k f d A) (hc : c.ChartOk)
    (hk : k ≤ 400) (hm : MapsTo c.h s d) :
    EOn p k (c.push f) s (p.a 880.1 * A) := by
  rcases eq_empty_or_nonempty s with rfl | hne
  · exact HolderJetOn.empty
  have ha := hf.nonneg (hne.image _ |>.mono (mapsTo_iff_image_subset.mp hm))
  exact (((hc.edge_sharp.order hk).subset (subset_univ _)).smul (hf.comp_h hc hk hm)).weaken
    (by spend [ha])

end

variable {f : ℝ → R3 → H} [CompleteSpace H]

theorem Strong.comp_e (hf : Strong p k f A) (hc : c.ChartOk) (hk : k ≤ 400) :
    Strong p k (fun t => f t ∘ c.e) (p.a 880.05 * A) :=
  ⟨hf.good.comp (.of_contDiff hc.e), fun t => (hf.sharp t).comp_e hc hk (mapsTo_univ ..)⟩

omit [p.Ready] in
theorem Good.push (hf : Good f) (hc : c.ChartOk) :
    Good (fun t => c.push (f t)) :=
  (Good.of_contDiff hc.edge).smul (hf.comp (.of_contDiff hc.h))

theorem Strong.push (hf : Strong p k f A) (hc : c.ChartOk) (hk : k ≤ 400) :
    Strong p k (fun t => c.push (f t)) (p.a 880.1 * A) :=
  ⟨hf.good.push hc, fun t => (hf.sharp t).push hc hk (mapsTo_univ ..)⟩

end

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
