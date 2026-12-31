module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.Iteration
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntFieldDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySpacetime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntChain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntHOnSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsIntMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsNemy -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.EnergyJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Patch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad

-- internal

/-!
# Fixed-level bounds for Stow

The rates appearing in Stow are particularly simple: with background
held fixed and working at one pair of Sobolev levels, on each side of
each launch there is just a geometric decay factor, multiplied by one
small parameter. All domain sets, maps and channels for which we need
quantitative estimates can be kept fixed, via blocking and shifts. On
each such domain we use:

* `HDom`: Sobolev size,
* `JetDom`: classical jet size (just a flat `Sym` on a set),
* `YDom`: Cauchy pair Sobolev size,
* `SliceDom`: uniform Y control.

This file gives supporting estimates and adapters. Its main argument is
at the end: in `TrackBox`, convert between full-order `HDom` and `SliceDom`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section
set_option autoImplicit false

section
namespace Cyl.Stow

open Set ER E5
open Wave Filter Topology

/-! ## Standard constants

A standard bound on the ratio can be extracted by testing with
unlimited `c`. This form of underspill simplifies combining estimates,
e.g. in jets + spacetime + solver.
-/

structure Huge (c : ℋ ℝ) : Prop where
  one : Ev (1 ≤ c)
  big : ¬ ordinary.Dom c 1

section

variable {c a : ℋ ℝ}

lemma Huge.bound_abs {E : Type} [Norm E] {x : ℋ E} (hc : Huge c) (hx : ordinary.Dom x a) :
    Ev (‖x‖ ≤ c * |a|) := /-impl-/ by
  evt [hc.one, hx.factor_big hc.big] with ho hx
  rwa [abs_of_nonneg (zero_le_one.trans ho)] at hx

lemma Huge.bound {E : Type} [Norm E] {x : ℋ E} (hc : Huge c) (hx : ordinary.Dom x a)
    (ha : Ev (0 < a)) : Ev (‖x‖ ≤ c * a) := /-impl-/ by
  evt [hc.bound_abs hx, ha] with hx ha
  rwa [abs_of_pos ha] at hx

lemma Huge.bound_one {E : Type} [Norm E] {x : ℋ E} (hc : Huge c) (hx : ordinary.Dom x 1) :
    Ev (‖x‖ ≤ c) := /-impl-/ by
  simpa only [mul_one] using hc.bound hx (Ev.all zero_lt_one)

lemma Huge.mono (hc : Huge c) (ha : Ev (c ≤ a)) : Huge a := /-impl-/ by
  refine ⟨(hc.one.and ha).mono fun h => h.1.trans h.2, fun hd => hc.big (hd.mono_left ?_)⟩
  evt [hc.one, ha] with ho ha
  rw [Real.norm_of_nonneg (zero_le_one.trans ho)]
  exact ha.trans (le_abs_self _)

/-- Standard uniform bound by testing with unlimited c. -/
lemma of_huge {P : ℋ (ℝ → Prop)} (h : ∀ c : ℋ ℝ, Huge c → Ev (P c)) :
    ∃ C : ℝ, 1 ≤ C ∧ Ev (P C) := /-impl-/ by
  have hall (c : ℋ ℝ) (hb : ¬ ordinary.Dom c 1) (ho : Ev (1 ≤ c)) : Ev (∀ y, c ≤ y → P y) :=
    Ev.forall_imp.mpr fun y hy => h y (Huge.mono ⟨ho, hb⟩ hy)
  obtain ⟨c, ⟨C, hc⟩, he⟩ := Gauge.Dom.underspill (p := fun c => ∀ y, c ≤ y → P y) hall
  refine ⟨max C 1, le_max_right .., ?_⟩
  evt [hc, he]
  rw [abs_one, mul_one] at hc
  exact he.2 _ (((le_abs_self _).trans hc).trans (le_max_left ..))

lemma Tiny.iff : Tiny a ↔ Ev (0 < a) ∧ Cv a 0 := /-impl-/ by
  rw [cv_zero_iff]
  have h : ordinary.Dom (1 : ℋ ℝ) a ↔ ordinary.Dom (1 : ℋ ℝ) ‖a‖ :=
    ⟨Gauge.Dom.abs_right, fun hd => hd.trans Gauge.Dom.refl.norm⟩
  rw [← h]
  exact ⟨fun h => ⟨h.pos, h.small⟩, fun h => ⟨h.1, h.2⟩⟩

lemma Tiny.cv (h : Tiny a) : Cv a 0 := /-impl-/ (Tiny.iff.mp h).2

end

/-! ## Classical jets -/

section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {ι : Type} [Axes E ι]
  {n : ℕ} {k l : ℕ∞} {a b c : ℋ ℝ}
  {U V : ℋ (Set E)} {x : ℋ E} {x₀ : E}
  {f g : ℋ (E → F)} {f₀ : E → F}

abbrev Flat (k : ℕ∞) (f : ℋ (E → F)) (x : ℋ E) (a : ℋ ℝ) :=
  ordinary.Sym k f x (fun _ => 1) a

def JetDom (k : ℕ∞) (f : ℋ (E → F)) (U : ℋ (Set E)) (a : ℋ ℝ) :=
  ∀ x : ℋ E, Ev (x ∈ U) → Flat k f x a

lemma Flat.bound' (h : Flat k f x a) {w : List ι} (hw : w.length ≤ k) :
    ordinary.Dom (pds w f x) a := /-impl-/ by simpa using h.bound w hw

lemma flat_mk (hu : UCAt k f x) (h : ∀ w : List ι, w.length ≤ k → ordinary.Dom (pds w f x) a) :
    Flat k f x a := /-impl-/
  ⟨hu, fun w hw _ => by simpa using h w hw⟩

lemma Flat.pd' (h : Flat k f x a) (i : ι) (hl : l + 1 ≤ k) :
    Flat l (pd i f) x a := /-impl-/ by simpa only [mul_one] using h.pd i hl

lemma Flat.fd [Fintype ι] (h : Flat k f x a) (hl : l + 1 ≤ k) : Flat l (fderiv ℝ f) x a := /-impl-/
  h.drift.fderiv_one hl

lemma Flat.bound_jet [Fintype ι] (h : Flat n f x a) (hc : Huge c) (ha : Ev (0 < a)) :
    Ev (JetBound n f x (c * a)) := /-impl-/ by
  induction n generalizing F with
  | zero =>
    evt [h.uc.ev_nat, hc.bound h.val ha] with hr hv
    exact .order_zero hr hv
  | succ n ih =>
    evt [h.uc.ev_nat, hc.bound h.val ha, ih (h.fd (by simp))] with hr hv hd
    exact .of_fderiv hr hv hd

lemma Flat.jet [Fintype ι] (h : Flat n f x 1) (hc : Huge c) :
    Ev (JetBound n f x c) := /-impl-/ by
  simpa only [mul_one] using h.bound_jet hc (Ev.all zero_lt_one)

lemma flat_cv_of_cv (h : Flat k (f - g) x a) (ha : Cv a 0)
    (hg : CvJet k g x f₀ x₀) : CvJet k f x f₀ x₀ := /-impl-/ by
  have hz : CvJet k (f - g) x (fun _ => 0) x₀ := ⟨h.uc, .const _, fun w hw => by
    rw [pds_zero]
    exact (h.bound' hw).cv_zero ha⟩
  simpa using hz.add hg

lemma flat_cv (h : Flat k (f - f₀) x a) (ha : Cv a 0)
    (hr : CAt k f₀ x₀) (hx : Cv x x₀) : CvJet k f x f₀ x₀ := /-impl-/
  flat_cv_of_cv h ha (CvJet.fixed hr hx)

-- begin internal

private lemma Flat.normalize (h : Flat k f x a) (ha : Ev (0 < a)) : Flat k (a⁻¹ • f) x 1 :=
  ((Gauge.Sym.const (Gauge.Dom.refl (a := a⁻¹))).smul h).mono
    (.congr .refl (ha.mono fun h => (inv_mul_cancel₀ h.ne').symm))

private lemma Flat.rescale (h : Flat k f x 1) (a : ℋ ℝ) : Flat k (a • f) x a := by
  simpa only [mul_one] using! (Gauge.Sym.const (Gauge.Dom.refl (a := a))).smul h

-- end internal

lemma Flat.post [FiniteDimensional ℝ F] (h : Flat k f x 1)
    {q : F → G} {v : F} (hv : Cv (f x) v) (hq : CAt k q v) :
    Flat k (q ∘ f) x 1 := /-impl-/ by
  let := Axes.ofBasis (Module.finBasis ℝ F)
  exact (CvJet.fixed hq hv).sym.comp h.drift.fits_one

lemma Flat.post_global [FiniteDimensional ℝ F] (h : Flat k f x 1)
    {q : F → G} (hq : ∀ v, CAt k q v) : Flat k (q ∘ f) x 1 := /-impl-/ by
  obtain ⟨v, hv⟩ := h.val.exists_cv
  exact h.post hv (hq v)

namespace JetDom

lemma lower (h : JetDom k f U a) (hl : l ≤ k) : JetDom l f U a := /-impl-/
  fun _ hx => (h _ hx).lower hl

lemma mono (h : JetDom k f U a) (hs : Ev (V ⊆ U)) : JetDom k f V a := /-impl-/
  fun _ hx => h _ ((hs.and hx).mono fun h => h.1 h.2)

lemma trans (h : JetDom k f U a) (ha : ordinary.Dom a b) : JetDom k f U b := /-impl-/
  fun _ hx => (h _ hx).mono ha

lemma congr (h : JetDom k f U a) (e : Ev (f = g)) : JetDom k g U a := /-impl-/
  fun _ hx => (h _ hx).congr (e.mono fun e => EventuallyEq.of_eq e.symm)

lemma reg (h : JetDom n f U a) : Ev (COn n f U) := /-impl-/
  Ev.forall_imp.mpr fun _ hx => (h _ hx).uc.ev_nat

lemma replace (h : JetDom k f U a) (hU : Ev (U ⊆ closure (interior U)))
    (hg : Ev (COn k g U)) (e : Ev (EqOn f g U)) : JetDom k g U a := /-impl-/ by
  intro x hx
  have hr := UCAt.of_ev ((hg.and hx).mono fun h => h.1 _ h.2)
  refine flat_mk hr ?_
  intro w hw
  apply ((h _ hx).bound' hw).congr
  evt [hU, hx, e, (h _ hx).uc _ hw, hr _ hw] with hU hx e hf hg
  exact pds_eq_boundary (hU hx) e.eventuallyEq_nhdsWithin w hf hg

lemma union (hu : JetDom k f U a) (hv : JetDom k f V a) : JetDom k f (U ∪ V) a := /-impl-/ by
  intro x hx
  exact (Ev.or_iff.mp hx).elim (hu x) (hv x)

lemma fixed {U : Set E} (hU : IsCompact U) (hf : COn k f₀ U) : JetDom k f₀ U 1 := /-impl-/ by
  intro x hx
  obtain ⟨y, hy, hc⟩ := exists_cv_mem hU hx
  exact (CvJet.fixed (hf y hy) hc).sym

lemma const {z : ℋ F} (hz : ordinary.Dom z a) : JetDom k (fun _ => z) U a := /-impl-/
  fun _ _ => .const hz

lemma zero : JetDom k (0 : ℋ (E → F)) U a := /-impl-/ const .zero

lemma add (hf : JetDom k f U a) (hg : JetDom k g U a) : JetDom k (f + g) U a := /-impl-/
  fun _ hx => (hf _ hx).add (hg _ hx)

lemma neg (hf : JetDom k f U a) : JetDom k (-f) U a := /-impl-/
  fun _ hx => (hf _ hx).neg

lemma sub (hf : JetDom k f U a) (hg : JetDom k g U a) : JetDom k (f - g) U a := /-impl-/
  fun _ hx => (hf _ hx).sub (hg _ hx)

lemma of_sub (hg : JetDom k g U a) (hd : JetDom k (f - g) U a) : JetDom k f U a := /-impl-/ by
  simpa only [sub_add_cancel] using hd.add hg

lemma prod {g : ℋ (E → G)} (hf : JetDom k f U a) (hg : JetDom k g U a) :
    JetDom k (fun x => (f x, g x)) U a := /-impl-/
  fun _ hx => (hf _ hx).prodMk (hg _ hx)

lemma clm (hf : JetDom k f U a) (L : F →L[ℝ] G) : JetDom k (L ∘ f) U a := /-impl-/
  fun _ hx => (hf _ hx).clm L

lemma smul_field {c : ℋ (E → ℝ)} (hc : JetDom k c U a) (hf : JetDom k f U b) :
    JetDom k (fun x => c x • f x) U (a * b) := /-impl-/
  fun _ hx => (hc _ hx).smul (hf _ hx)

lemma smul (hf : JetDom k f U a) (hc : ordinary.Dom c b) : JetDom k (c • f) U (b * a) := /-impl-/
  (const hc).smul_field hf

lemma normed (hf : JetDom k f U a) (ha : Ev (0 < a)) :
    JetDom k (a⁻¹ • f) U 1 := /-impl-/
  fun _ hx => (hf _ hx).normalize ha

lemma pd (hf : JetDom k f U a) (i : ι) (hl : l + 1 ≤ k) :
    JetDom l (pd i f) U a := /-impl-/
  fun _ hx => (hf _ hx).pd' i hl

lemma comp {g : ℋ (F → G)} {κ : Type} [Axes F κ] [Fintype κ] {V : ℋ (Set F)}
    (hg : JetDom k g V a) (hf : JetDom k f U 1) (hm : Ev (MapsTo f U V)) :
    JetDom k (g ∘ f) U a := /-impl-/
  fun _ hx => (hg _ ((hm.and hx).mono fun h => h.1 h.2)).comp (hf _ hx).drift.fits_one

lemma smooth [FiniteDimensional ℝ F] (hf : JetDom k f U 1)
    {q : F → G} (hq : ∀ v, CAt k q v) : JetDom k (q ∘ f) U 1 := /-impl-/
  fun _ hx => (hf _ hx).post_global hq

lemma bound_jet [Fintype ι] (h : JetDom n f U a) (hc : Huge c) (ha : Ev (0 < a)) :
    Ev (∀ x ∈ U, JetBound n f x (c * a)) := /-impl-/
  Ev.forall_imp.mpr fun _ hx => (h _ hx).bound_jet hc ha

end JetDom

lemma Flat.translate [Fintype ι] {v : ℋ E} (h : Flat k f (x + v) a) :
    Flat k (fun y => f (y + v)) x a := /-impl-/ by
  have hi : ordinary.Drift k (fun y => y) x (fun _ => 1) 1 :=
    .of_linear (ContinuousLinearMap.id ℝ E) (fun _ => by rw [one_mul]; exact .const _)
  exact h.comp (f := fun y => y + v) (hi.add (.const v)).fits_one

/-- Composition transfers difference estimates. Lift to divided
differences, with derivative cost one. -/
lemma Flat.post_sub [FiniteDimensional ℝ F] [CompleteSpace G]
    (h : Flat k (f - g) x a) (hg : Flat k g x 1) (ha : Tiny a)
    {q : F → G} {v : F} (hv : Cv (g x) v) (hq : CAt (k + 1) q v) :
    Flat k (q ∘ f - q ∘ g) x a := /-impl-/ by
  let z : ℋ (E → F) := a⁻¹ • (f - g)
  have hz : Flat k z x 1 := h.normalize ha.pos
  obtain ⟨w, hw⟩ := hz.val.exists_cv
  let Q (p : F × F × ℝ) := slopeAt q p.1 p.2.1 p.2.2
  have hQ : CAt k Q (v, w, 0) :=
    contDiffAt_slopeAt contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd hq
      (by simpa using! hq)
  have hr : Flat k (fun y => (g y, z y, a)) x 1 :=
    hg.prodMk (hz.prodMk (.const ha.cv.dom))
  have hd := hr.post (hv.prodMk_nhds (hw.prodMk_nhds ha.cv)) hQ
  apply (hd.rescale a).congr
  evt [ha.pos] with ha
  exact Eventually.of_forall fun y => by
    simp [Q, z, smul_slopeAt, smul_smul, ha.ne']

lemma JetDom.smooth_sub [FiniteDimensional ℝ F] [CompleteSpace G]
    (h : JetDom k (f - g) U a) (hg : JetDom k g U 1) (ha : Tiny a)
    {q : F → G} (hq : ∀ v, CAt (k + 1) q v) :
    JetDom k (q ∘ f - q ∘ g) U a := /-impl-/ by
  intro x hx
  obtain ⟨v, hv⟩ := (hg _ hx).val.exists_cv
  exact (h x hx).post_sub (hg x hx) ha hv (hq v)

end

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {k : ℕ∞} {U : ℋ (Set (X 4))} {a c : ℋ ℝ} {f : ℋ (X 4 → F)}

lemma JetDom.of_bd (h : Ev (JetsBd k f U a)) : JetDom k f U a := /-impl-/ by
  intro x hx
  refine flat_mk (.of_ev ((h.and hx).mono fun h => h.1.smooth _ h.2)) ?_
  exact fun w hw => .of_le ((h.and hx).mono fun h =>
    (h.1.bound _ hw _ h.2).trans (le_abs_self _))

lemma JetDom.of_const {C : ℝ} (h : Ev (JetsBd k f U (C * a))) : JetDom k f U a := /-impl-/
  (JetDom.of_bd h).trans (Gauge.Dom.refl.const_mul C)

lemma JetDom.bd (h : JetDom n f U a) (hc : Huge c) (ha : Ev (0 < a)) :
    Ev (JetsBd n f U (c * a)) := /-impl-/ by
  evt [h.reg, h.bound_jet hc ha] with hr hb
  exact ⟨hr, fun w hw x hx => ((hb x hx).pds w (m := 0) (by simpa using hw)).norm_le⟩

lemma JetDom.cv {U : Set (X 4)} {f₀ : X 4 → F} (h : JetDom k (f - f₀) U a) (ha : Cv a 0)
    (hr : COn k f₀ U) : JetsCv k U f f₀ := /-impl-/
  fun x hx y hy he => flat_cv (h x hx) ha (hr y hy) he

end

/-! ### Settings errors -/
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {D : Set (X 4)} {a : ℋ ℝ} {f g : ℋ (X 4 → E)}

lemma JetDom.reg_of_sub (h : JetDom n (f - g) D a) (hg : Ev (COn n g D)) :
    Ev (COn n f D) := /-impl-/ by
  evt [hg, h.reg] with hg hr
  intro x hx
  rw [← sub_add_cancel f g]
  exact (hr x hx).add (hg x hx)
end

section

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞} {D W : Set (X 4)} {a : ℋ ℝ}

lemma JetDom.sum {f : ℋ (ι → X 4 → E)} (s : Finset ι)
    (h : ∀ i ∈ s, JetDom k (f i) D a) :
    JetDom k (∑ i ∈ s, f i) D a := /-impl-/ by
  intro x hx
  apply (Gauge.Sym.sum s fun i hi => h i hi x hx).congr
  exact Ev.all (Eventually.of_forall fun _ => Finset.sum_apply ..)

lemma response_bound [Fintype ι] {d : ℝ} {cs : List (Channel ι E)}
    (h : ChannelsOn k W d cs) (hc : IsCompact D) (hs : W ⊆ D)
    {u v : ℋ (X 4 → ι → ℝ)}
    (hu : Ev (ContinuousOn u D)) (hv : Ev (ContinuousOn v D))
    (he : ∀ x : ℋ (X 4), Ev (x ∈ D) → ordinary.Dom (u x - v x) a) :
    JetDom k (response cs u - response cs v) D a := /-impl-/ by
  have hex : ∃ C : ℝ, 1 ≤ C ∧ Ev (∀ x ∈ D, ‖u x - v x‖ ≤ C * |a|) :=
    of_huge fun _ hC => Ev.forall_imp.mpr fun x hx =>
      hC.bound_abs (he x hx)
  obtain ⟨C, -, hb⟩ := hex
  suffices hjet : JetDom k (response cs (u - v)) D a from
    hjet.congr ((hu.and hv).mono fun hr => h.sub (hr.1.mono hs) (hr.2.mono hs))
  simp only [response_sum]
  apply JetDom.sum
  intro i _
  let c := cs.get i
  have hi : c ∈ cs := List.get_mem ..
  have hr : ordinary.Dom (c.read (u - v)) a := by
    refine ⟨c.mass * C, ?_⟩
    evt [hb]
    rw [mul_assoc]
    exact c.norm_read_le (h.sensorCD _ hi).continuous (h.sensorCompact _ hi)
      (fun x hx => hb x (hs (h.sensorSupp _ hi hx)))
  simpa only [mul_one] using
    (JetDom.fixed hc (fun _ _ => (h.actCD _ hi).contDiffAt)).smul hr

end

namespace JetDom
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞} {U : Set (X 4)} {a : ℋ ℝ} {f : ℋ (X 4 → E)} {f₀ : X 4 → E}

lemma sub_post [FiniteDimensional ℝ E] [CompleteSpace F]
    (h : JetDom k (f - f₀) U a) (ha : Tiny a) (hc : IsCompact U)
    (hr : COn k f₀ U) {q : E → F} (hq : ∀ x ∈ U, CAt (k + 1) q (f₀ x)) :
    JetDom k (q ∘ f - q ∘ f₀) U a := /-impl-/ by
  intro x hx
  obtain ⟨y, hy, e⟩ := exists_cv_mem hc hx
  have hv : Cv (f₀ x) (f₀ y) := (hr _ hy).continuousAt.tendsto.comp e
  exact Flat.post_sub (h _ hx) (fixed hc hr _ hx) ha hv (hq y hy)

lemma sub_grad (h : JetDom (k + 1) (f - f₀) U a) (hr : COn 1 f₀ U) :
    JetDom k (grad4 f - grad4 f₀) U a := /-impl-/ by
  have hf : Ev (COn (↑(1 : ℕ)) f U) :=
    (h.lower le_add_self).reg_of_sub (Ev.all hr)
  intro x hx
  apply Gauge.Sym.pi
  intro i
  refine (h.pd i le_rfl x hx).congr ?_
  evt [hx, hf]
  filter_upwards [(hf _ hx).ev_nat, (hr _ hx).ev (by decide)] with y u v
  exact (pd_sub i u.diff1 v.diff1).symm

lemma sub_clm (h : JetDom k (f - f₀) U a) (A : E →L[ℝ] F) :
    JetDom k (A ∘ f - A ∘ f₀) U a := /-impl-/
  (h.clm A).congr (Ev.all (funext fun _ => map_sub ..))

end JetDom

lemma monitor_dom {s : ℋ Frozen} {g : ℋ TenF} {s₀ : Frozen} {g₀ : TenF}
    {U : Set (X 4)} {a : ℋ ℝ}
    (hg : JetDom 1 (g - g₀) U a) (hx : JetDom 0 (s.a - s₀.a) U a)
    (ha : Tiny a) (hc : IsCompact U)
    (hr : COn 1 g₀ U) (hb : COn 0 s₀.a U)
    (ht : ∀ x ∈ U, Temporal (tensor g₀ x)) :
    JetDom 0 (s.C g - s₀.C g₀) U a := /-impl-/ by
  let args := Ten ℝ × Four (Ten ℝ) × Aux ℝ
  let injectC (p : args) := Inp.mk p.1 p.2.1 0 (Data.mk p.2.2 0 0 0)
  let q := Inp.localC ∘ injectC
  let f (s : Frozen) (g : TenF) (x : X 4) : args := (g x, grad4 g x, s.a x)
  have hf : JetDom 0 (f s g - f s₀ g₀) U a :=
    (hg.lower zero_le).prod ((JetDom.sub_grad (k := 0) hg hr).prod hx)
  refine JetDom.sub_post (q := q) hf ha hc
    (fun x hx => ((hr x hx).lower zero_le).prodMk
      ((grad4_cAt (hr x hx)).prodMk (hb x hx))) ?_
  intro x hx
  have hd : Mat.det (unpack (injectC (f s₀ g₀ x)).g) ≠ 0 := (ht x hx).lorentz.det
  apply ((Inp.localC_cAt hd).lower le_top).chain
  refine CAt.pi_iff.mpr fun i => ?_
  cases i with
  | g j => exact CAt.pi_iff.mp contDiffAt_fst j
  | p k j => exact CAt.pi_iff.mp (CAt.pi_iff.mp contDiffAt_snd.fst k) j
  | q => exact CAt.const _
  | data i =>
    cases i with
    | a j => exact CAt.pi_iff.mp contDiffAt_snd.snd j
    | da | lam | f => exact CAt.const _

lemma data_dom {s : ℋ Frozen} {s₀ : Frozen}
    {U : Set (X 4)} {a : ℋ ℝ} {k : ℕ∞}
    (hx : JetDom (k + 1) (s.a - s₀.a) U a)
    (hl : JetDom k (s.lam - s₀.lam) U a)
    (hf : JetDom k (s.f - s₀.f) U a) (hr : COn 1 s₀.a U) :
    JetDom k (s.data - s₀.data) U a := /-impl-/ by
  intro y hy
  apply Gauge.Sym.pi
  intro i
  cases i with
  | a j => exact ((hx y hy).lower le_self_add).apply j
  | da k j => exact ((hx.sub_grad hr y hy).apply k).apply j
  | lam => exact hl y hy
  | f j => exact (hf y hy).apply j

end Cyl.Stow
end

/-! ## Sobolev estimates -/

section

open Set Filter Topology Cyl.Stow

variable {d e k m n : ℕ} {L : ℝ} {U : Set (X d)}
  {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {a b : ℋ ℝ}
  {f g : ℋ (X d → E)} {f₀ : X d → E} {x : ℋ (X d)}

namespace RDom

lemma hOf (h : Ev (HOn n f U ∧ hNorm n f U ≤ b)) (hb : ordinary.Dom b a) :
    HDom n f U a := /-impl-/
  (of_bd (h.mono fun h => ⟨h.1, h.2⟩)).trans hb

lemma hLe_one (h : HDom n f U 1) : ∃ C : ℝ, Ev (HOn n f U ∧ hNorm n f U ≤ C) := /-impl-/ by
  obtain ⟨C, _, hc⟩ := h.exists_const
  rw [abs_one, mul_one] at hc
  exact ⟨C, hc.mono fun h => ⟨h.1, h.2⟩⟩

lemma hOf_sub (hg : HDom n g U a) (hd : HDom n (f - g) U a) : HDom n f U a := /-impl-/ by
  simpa only [sub_add_cancel] using hd.add hg

lemma hVal (h : HDom n f U a) (hg : HGeom U L) (hn : d < 2 * n)
    (hx : Ev (x ∈ U)) : ordinary.Dom (f x) a := /-impl-/ by
  apply (h.hNormDom.const_mul (hExtCost E d n L)).mono_left
  evt [h.hHas, hx] with hf hx
  exact (hf.eval hg hn hx).trans (le_abs_self _)

lemma hJet (h : HDom n f U a) (hg : HGeom U L) (hn : d + 2 * k < 2 * n)
    (hr : Ev (COn k f U)) : JetDom k f U a := /-impl-/ by
  intro x hx
  refine flat_mk (.of_ev ((hr.and hx).mono fun h => h.1 _ h.2)) ?_
  intro w hw
  apply (h.hNormDom.const_mul (hExtCost E d n L)).mono_left
  evt [h.hHas, hx, hr] with hf hx hr
  exact (hf.pds_le_of_cOn hg (by norm_cast at hw; omega) (hr.lower hw) hx).trans (le_abs_self _)

lemma hTranslate {U V : ℋ (Set (X d))} (h : HDom n f U a)
    {v : ℋ (X d)} (hm : Ev (MapsTo (fun x => x + v) V U)) :
    HDom n (fun x => f (x + v)) V a := /-impl-/ by
  apply h.hMapLe
  evt [hm]
  have hd : MapsTo (fun x => (1 : ℝ) • x + v) V U := by simpa
  intro hf
  exact ⟨by simpa using hf.affine one_ne_zero hd,
    by simpa using hf.mem.norm_affine one_ne_zero (hd.mono_left interior_subset)⟩

lemma hBilin (hf : HDom n f U a) {g : ℋ (X d → F)} (hg : HDom n g U b)
    (hU : HGeom U L) (hn : d < 2 * n) (B : E →L[ℝ] F →L[ℝ] G) :
    HDom n (fun x => B (f x) (g x)) U (a * b) := /-impl-/ by
  obtain ⟨N, C, _, h⟩ := hNorm_bilinear E F G d n n n le_rfl le_rfl (by omega)
  refine hOf ?_ ((hf.hNormDom.const_mul (C * L^N * ‖B‖)).mul_real hg.hNormDom)
  evt [hf.hHas, hg.hHas] with hf hg
  exact ⟨hf.bilinear hg hU B le_rfl le_rfl (by omega), h B hU hf.mem hg.mem⟩

lemma hSmul_field {f : ℋ (X d → ℝ)} (hf : HDom n f U a) (hg : HDom n g U b)
    (hU : HGeom U L) (hn : d < 2 * n) :
    HDom n (fun x => f x • g x) U (a * b) := /-impl-/
  hf.hBilin hg hU hn (.lsmul ℝ ℝ)

lemma hPull (h : HDom n f U a) {V : Set (X d)} {φ : X d → X d}
    (hc : IsCompact V) (hφ : COn (max 1 n : ℕ) φ V) (hm : MapsTo φ V U)
    (hd : ∀ x ∈ V, Function.Injective (fderiv ℝ φ x)) :
    HDom n (f ∘ φ) V a := /-impl-/ by
  obtain ⟨_, _, hb⟩ := comp_smooth_compact E hc hm hφ hd
  exact h.hMap (Ev.all fun hf => hb hf)

open Wave in
lemma hPost_sub (h : HDom n (f - f₀) U a) (ha : Cv a 0) (h₀ : HOn n f₀ U)
    (hc : IsCompact U) (hg : HGeom U L) (hn : d + 2 < 2 * n)
    {q : E → F} (hq : ∀ x ∈ U, CAt (n + 1) q (f₀ x)) :
    HDom n (q ∘ f - q ∘ f₀) U a := /-impl-/ by
  have hex : ∃ B : ℝ, 1 ≤ B ∧ Ev (∀ x ∈ U, ∀ y ∈ segment ℝ (f x) (f₀ x),
      JetBound (n + 1) q y B) := by
    refine of_huge fun c hc' => Ev.forall_imp.mpr fun x hx =>
      Ev.forall_imp.mpr fun y hy => ?_
    obtain ⟨x₀, hx₀, he⟩ := exists_cv_mem hc hx
    have hv : Cv (f₀ x) (f₀ x₀) :=
      Tendsto.comp (h₀.continuousOn x₀ hx₀) (tendsto_nhdsWithin_iff.mpr ⟨he, hx⟩)
    have hv' : Cv (f x) (f₀ x₀) := by
      simpa only [Pi.sub_apply, sub_add_cancel, zero_add] using!
        ((h.hVal hg (by omega) hx).cv_zero ha).add hv
    let := Axes.ofBasis (Module.finBasis ℝ E)
    exact Flat.jet (CvJet.fixed (hq x₀ hx₀) (cv_segment hv' hv hy)).sym hc'
  obtain ⟨B, hB, hj⟩ := hex
  obtain ⟨K, hf⟩ := ((hConst h₀).hOf_sub (h.trans ha.dom)).hLe_one
  let A := 1 + K + hNorm n f₀ U
  obtain ⟨N, C, _, hl⟩ := hNorm_postcomp_sub E F d n n hn le_rfl
  refine hOf ?_ (((h.hNormDom.const_mul A).add (h.hNormDom.const_mul A)).const_mul
    (C * L^N * B * A^(n - 1)))
  evt [hf, hj]
  have hh : 1 + hNorm n f U + hNorm n f₀ U ≤ A := by dsimp [A]; gcongr; exact hf.2
  exact hl q hg hf.1 h₀ hh hh (zero_le_one.trans hB)
    (fun x hx y hy => ⟨(hj x hx y hy).smooth, fun k _ => (hj x hx y hy).bound k⟩)

end RDom

lemma Cyl.Stow.JetDom.hDom (h : JetDom n f U a)
    (hc : IsCompact U) : HDom n f U a := /-impl-/ by
  obtain ⟨reg, bd⟩ := hOn_sym hc (Ev.all fun hx => hx) h
  exact ⟨reg, bd⟩

end

namespace Cyl.Stow

open Set Wave ER E5

/-! ## Cauchy pair bounds -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma ydata_smul (c : ℝ) (f : X 4 → E) (t : ℝ) : ydata (c • f) t = c • ydata f t := /-impl-/
  Prod.ext rfl (funext fun x => by
    change pd 0 (c • f) _ = _
    rw [pd, fderiv_const_smul_field]
    rfl)

lemma ydata_shift (d : ℝ) (f : X 4 → E) (t : ℝ) :
    ydata (shift d f) t = ydata f (t + d) := /-impl-/ by
  unfold ydata slice pd shift
  simp only [fderiv_comp_add_right, ← X.cons_add, add_zero]

lemma cons_cyl {t a b : ℝ} {U : Set (X 3)} {x : X 3} :
    X.cons t x ∈ cyl U a b ↔ t ∈ Icc a b ∧ x ∈ U := /-impl-/ by simp [cyl]

lemma yn_pos (n : ℕ) (U : Set (X 3)) (y : YData E) : 0 ≤ yn n U y := /-impl-/
  add_nonneg (hNorm_nonneg ..) (hNorm_nonneg ..)

variable [FiniteDimensional ℝ E]

structure YDom (n : ℕ) (y : ℋ (YData E)) (U : ℋ (Set (X 3))) (ε : ℋ ℝ) : Prop where
  fst : HDom n y.1 U ε
  snd : HDom (n - 1) y.2 U ε

def SliceDom (n : ℕ) (f : ℋ (X 4 → E)) (U : ℋ (Set (X 3))) (a b ε : ℋ ℝ) :=
  ∀ t : ℋ ℝ, Ev (t ∈ Icc a b) → YDom n (ydata f t) U ε

variable {n : ℕ} {a b c ε δ : ℋ ℝ} {U V : ℋ (Set (X 3))}
  {y z : ℋ (YData E)} {f g : ℋ (X 4 → E)}

namespace YDom

lemma has (h : YDom n y U ε) : Ev (YOn n U y) := /-impl-/ h.fst.hHas.and h.snd.hHas

lemma norm (h : YDom n y U ε) : ordinary.Dom (yn n U y) ε := /-impl-/
  h.fst.hNormDom.add h.snd.hNormDom

lemma trans (h : YDom n y U ε) (hε : ordinary.Dom ε δ) : YDom n y U δ := /-impl-/
  ⟨h.fst.trans hε, h.snd.trans hε⟩

lemma eq (h : YDom n y U ε) (he : Ev (PairOn U y z)) : YDom n z U ε := /-impl-/
  ⟨h.fst.hEq (he.mono And.left), h.snd.hEq (he.mono And.right)⟩

lemma mono (h : YDom n y U ε) (hs : Ev (V ⊆ U)) : YDom n y V ε := /-impl-/
  ⟨h.fst.hMono hs, h.snd.hMono hs⟩

lemma zero : YDom n (0 : ℋ (YData E)) U ε := /-impl-/ ⟨.zero, .zero⟩

lemma smul (h : YDom n y U ε) (hc : ordinary.Dom c δ) : YDom n (c • y) U (δ * ε) := /-impl-/
  ⟨h.fst.smul hc, h.snd.smul hc⟩

lemma le (h : YDom n y U ε) (hc : Huge c) (hε : Ev (0 < ε)) : Ev (yn n U y ≤ c * ε) := /-impl-/
  (hc.bound h.norm hε).mono fun hb => (le_abs_self _).trans hb

lemma of_bd (h : Ev (YOn n U y ∧ yn n U y ≤ ε)) : YDom n y U ε := /-impl-/ by
  constructor
  · exact RDom.of_bd (h.mono fun h => ⟨h.1.1, (le_add_of_nonneg_right (hNorm_nonneg ..)).trans h.2⟩)
  · exact RDom.of_bd (h.mono fun h => ⟨h.1.2, (le_add_of_nonneg_left (hNorm_nonneg ..)).trans h.2⟩)

end YDom

namespace SliceDom

lemma of_bd (h : Ev (SliceBd n U a b f ε)) : SliceDom n f U a b ε := /-impl-/
  fun _ ht => .of_bd ((h.and ht).mono fun h => h.1 _ h.2)

lemma trans (h : SliceDom n f U a b ε) (hε : ordinary.Dom ε δ) : SliceDom n f U a b δ := /-impl-/
  fun _ ht => (h _ ht).trans hε

lemma of_const {C : ℝ} (h : Ev (SliceBd n U a b f (C * ε))) : SliceDom n f U a b ε := /-impl-/
  (of_bd h).trans (Gauge.Dom.refl.const_mul C)

lemma mono (h : SliceDom n f U a b ε) (hs : Ev (V ⊆ U)) : SliceDom n f V a b ε := /-impl-/
  fun _ ht => (h _ ht).mono hs

lemma bd (h : SliceDom n f U a b ε) (hc : Huge c) (hε : Ev (0 < ε)) :
    Ev (SliceBd n U a b f (c * ε)) := /-impl-/
  Ev.forall_imp.mpr fun _ ht =>
    (h _ ht).has.and ((h _ ht).le hc hε)

lemma congr (h : SliceDom n f U a b ε) (he : Ev (f = g)) : SliceDom n g U a b ε := /-impl-/ by
  intro t ht
  apply (h t ht).eq
  evt [he]
  rw [he]
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma replace (h : SliceDom n f U a b ε)
    (hd : Ev (cyl U a b ⊆ closure (interior (cyl U a b))))
    (hf : Ev (COn 1 f (cyl U a b))) (hg : Ev (COn 1 g (cyl U a b)))
    (he : Ev (EqOn f g (cyl U a b))) : SliceDom n g U a b ε := /-impl-/ by
  intro t ht
  apply (h t ht).eq
  evt [ht, hd, hf, hg, he]
  refine ⟨fun x hx => he (cons_cyl.mpr ⟨ht, hx⟩), fun x hx => ?_⟩
  have hm := cons_cyl.mpr ⟨ht, hx⟩
  exact pds_eq_boundary (hd hm) he.eventuallyEq_nhdsWithin [0] (hf _ hm) (hg _ hm)

lemma smul (h : SliceDom n f U a b ε) (hc : ordinary.Dom c δ) :
    SliceDom n (c • f) U a b (δ * ε) := /-impl-/ by
  intro t ht
  simp only [ydata_smul]
  exact (h t ht).smul hc

lemma normed (h : SliceDom n f U a b ε) (he : Ev (0 < ε)) :
    SliceDom n (ε⁻¹ • f) U a b 1 := /-impl-/
  (h.smul .refl).trans (.congr .refl (he.mono fun h => (inv_mul_cancel₀ h.ne').symm))

private lemma all_t (h : SliceDom n f U a b ε) (t : ℋ ℝ) :
    YDom n (ydata f t) {x | X.cons t x ∈ interior (cyl U a b)} ε := /-impl-/ by
  by_cases ht : Ev (t ∈ Icc a b)
  · exact (h t ht).mono (Ev.all fun hx => (cons_cyl.mp (interior_subset hx)).2)
  · refine YDom.zero.eq ?_
    evt [Ev.not_iff.mpr ht] with ht
    constructor <;> exact fun x hx => (ht (cons_cyl.mp (interior_subset hx)).1).elim

lemma bound (h : SliceDom n f U a b 1) (hc : Huge c) :
    Ev (SliceBound n (cyl U a b) f c) := /-impl-/ by
  refine Ev.forall_iff.mpr fun t => ?_
  have ht := h.all_t t
  evt [ht.fst.hHas, ht.snd.hHas, hc.bound_one ht.fst.hNormDom, hc.bound_one ht.snd.hNormDom]
    with hf hs h₁ h₂
  exact ⟨hf.mem, (le_abs_self _).trans h₁, hs.mem, (le_abs_self _).trans h₂⟩

end SliceDom

end

/-! ## Tracking through the top order

We use the acceleration equation for the *normalized* difference. It has
uniformly good coefficients as a quasilinear equation. This lets us
pass from slice to spacetime control without derivative loss. Also use
the converse on interior subdomains: in particular, it will give top
order decay on tilted slices in the overlap.
-/

structure ExactOn (s : Frozen) (g : TenF) (D : Set (X 4)) : Prop where
  temporal : ∀ x ∈ D, Temporal (tensor g x)
  solves : ∀ x ∈ D, s.F g x = 0
  low : COn 2 g D

/-- Two frozen solutions on a fixed domain. One has a few derivatives
in hand; we already control the difference in low jets, and the source
data difference in high jets. -/
structure TrackBox (n : ℕ) (s₀ : Frozen) (g₀ : TenF) (s : ℋ Frozen) (g : ℋ TenF)
    (D : Set (X 4)) (ε : ℋ ℝ) : Prop where
  order : 16 ≤ n
  tiny : Tiny ε
  compact : IsCompact D
  data : COn n s₀.data D
  reg : COn (n + 3 : ℕ) g₀ D
  ref : ExactOn s₀ g₀ D
  actual : Ev (ExactOn s g D)
  frame : JetDom n (s.data - s₀.data) D ε
  field : JetDom 2 (g - g₀) D ε

end Cyl.Stow
end
end

noncomputable section
namespace Cyl.Stow
open Set Filter Topology Wave ER

set_option autoImplicit false

namespace TrackBox

variable {D : Set (X 4)}

-- begin internal

abbrev First := Option (Fin 4) → Ten ℝ

abbrev first (g : TenF) : X 4 → First := jet g (pd 0 g)

/-- RHS evaluated on the *background* second derivatives. -/
def lower (g₀ : TenF) (p : X 4 × Data ℝ × First) :=
  (wp (p.2.2 none)).acc g₀ p.1 + qsym.low p.2

/-- Equation for ε⁻¹ (g − g₀). -/
def eqn (s₀ : Frozen) (g₀ : TenF) (s : Frozen) (ε : ℝ) : QEq IdS where
  wp p := wp (g₀ p.1 + ε • p.2)
  low p := ε⁻¹ • (lower g₀ (p.1, s.data p.1, first g₀ p.1 + ε • p.2)
    - lower g₀ (p.1, s₀.data p.1, first g₀ p.1))

section

variable {s₀ s : Frozen} {g₀ g : TenF} {x : X 4} {ε : ℝ}

lemma pds_dev (w : List (Fin 4)) (h₀ : CAt w.length g₀ x) (h : CAt w.length g x) :
    pds w (ε⁻¹ • (g - g₀)) x = ε⁻¹ • (pds w g x - pds w g₀ x) := by
  rw [← pds_sub _ h h₀]
  exact pds_clm (ε⁻¹ • ContinuousLinearMap.id ℝ _) _ (h.sub h₀)

lemma first_dev (h₀ : CAt 1 g₀ x) (h : CAt 1 g x) :
    first (ε⁻¹ • (g - g₀)) x = ε⁻¹ • (first g x - first g₀ x) := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    simp only [first, jet_pd, Pi.smul_apply, Pi.sub_apply]
    exact pds_dev [i] h₀ h

lemma exact_pds (h : ExactOn s g D) (hx : x ∈ D) :
    pds [0, 0] g x = (wp (g x)).acc g x + qsym.low (s.data x, first g x) := by
  have he := h.solves x hx
  rw [s.F_eq_acc (h.temporal x hx) (h.low x hx), sub_eq_zero] at he
  exact he

lemma exact_dev (h₀ : ExactOn s₀ g₀ D) (h : ExactOn s g D) (hx : x ∈ D) (he : ε ≠ 0) :
    pds [0, 0] (ε⁻¹ • (g - g₀)) x = (eqn s₀ g₀ s ε).acc (ε⁻¹ • (g - g₀)) x := by
  have hr := h.low x hx
  have hr₀ := h₀.low x hx
  rw [pds_dev [0, 0] hr₀ hr, exact_pds h hx, exact_pds h₀ hx]
  change _ = (wp (g₀ x + ε • (ε⁻¹ • (g x - g₀ x)))).acc (ε⁻¹ • (g - g₀)) x +
    ε⁻¹ • (lower g₀ (x, s.data x, first g₀ x + ε • first (ε⁻¹ • (g - g₀)) x)
      - lower g₀ (x, s₀.data x, first g₀ x))
  rw [first_dev (hr₀.lower (by decide)) (hr.lower (by decide))]
  simp only [smul_smul, mul_inv_cancel₀ he, one_smul, add_sub_cancel, lower, first, jet_none]
  rw [WP.acc_smul (u := g - g₀) _ ε⁻¹ (hr.sub hr₀), WP.acc_sub _ hr hr₀, ← smul_add]
  congr 1
  abel

lemma lower_smooth {k : ℕ∞} {p : X 4 × Data ℝ × First}
    (hr : CAt (k + 2) g₀ p.1) (ht : Temporal (unpack (p.2.2 none))) :
    CAt k (lower g₀) p := by
  -- Exactly `qsym.rhs` on the following slot: new first jet, old second.
  let slot (y : X 4 × Data ℝ × First) := Slot.make y.2.2 fun i j => pds [i.succ, j] g₀ y.1
  have hs : CAt k slot p := by
    apply CAt.pi_iff.mpr
    rintro ⟨i | ⟨i, j⟩, l⟩
    · exact CAt.pi_iff.mp (CAt.pi_iff.mp contDiffAt_snd.snd i) l
    · exact CAt.pi_iff.mp ((hr.pds [i.succ, j] le_rfl).chain contDiffAt_fst) l
  have rhs := (qsym_reg ht p.2.1).rhs (u := slot p)
  exact (rhs.lower le_top).chain (f := fun y => (y.2.1, slot y)) (contDiffAt_snd.fst.prodMk hs)

end

-- end internal

variable {n : ℕ} {s₀ : Frozen} {g₀ : TenF} {s : ℋ Frozen} {g : ℋ TenF}
  {ε c : ℋ ℝ} {x : ℋ (X 4)}
  (h : TrackBox n s₀ g₀ s g D ε)

-- begin internal

local notation "Q" => (eqn s₀ g₀ s ε)
local notation "v" => (ε⁻¹ • (g - g₀))

private lemma wp_est {p : ℋ WP} {p₀ : WP} (h : Cv p p₀)
    (hg : p₀.Good) (hc : Huge c) :
    Ev (∀ ξ, ‖ξ‖^2 ≤ c * p.quad ξ) := by
  obtain ⟨U, ho, hs, C, hC, hp⟩ := exists_quad_bound_open
    (s := {p₀}) isCompact_singleton (by rintro p rfl; exact hg.2)
  evt [h.ev (ho.mem_nhds (hs rfl)), hc.bound_one (.const C)] with hu hb
  intro ξ
  have he := hp p hu ξ
  exact he.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb)
    (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans he) (zero_lt_one.trans_le hC)))

-- end internal

include h

-- begin internal

lemma wp_stats (hc : Huge c) (hx : Ev (x ∈ D)) {z : ℋ (Ten ℝ)} (hz : ordinary.Dom z 1) :
    Ev (JetBound n (Q).wp (x, z) c ∧ ((Q).wp (x, z)).Good ∧
      ∀ ξ, ‖ξ‖^2 ≤ c * ((Q).wp (x, z)).quad ξ) := by
  obtain ⟨x₀, hx₀, hx⟩ := exists_cv_mem h.compact hx
  obtain ⟨z₀, hz⟩ := hz.exists_cv
  have ht := h.ref.temporal x₀ hx₀
  let p₀ := (x₀, z₀)
  let f : ℋ (X 4 × Ten ℝ → Ten ℝ) := fun q => g₀ q.1 + ε • q.2
  have hid := CvJet.id (k := n) (hx.prodMk_nhds hz)
  have hf : CvJet n f (x, z) (g₀ ∘ Prod.fst) p₀ := by
    have hr := hid.fst.smooth ((h.reg x₀ hx₀).lower (by norm_cast; omega))
    simpa using! hr.add ((CvJet.const h.tiny.cv).smul hid.snd)
  have hp := hf.smooth ((wp_cAt ht).lower le_top)
  refine (Flat.jet hp.sym hc).and (Ev.and ?_ (wp_est hp.val (wp_good ht) hc))
  have hm := hf.val.post continuous_unpack.continuousAt
  evt [hm.ev ht.eventually] with he
  exact wp_good (he (unpack_symm _))

lemma low_stats (hc : Huge c) (hx : Ev (x ∈ D)) {z : ℋ First} (hz : ordinary.Dom z 1) :
    Ev (JetBound n (Q).low (x, z) c) := by
  obtain ⟨x₀, hx₀, he⟩ := exists_cv_mem h.compact hx
  obtain ⟨z₀, hz⟩ := hz.exists_cv
  let f₀ (q : X 4 × First) := (q.1, s₀.data q.1, first g₀ q.1)
  let f : ℋ (X 4 × First → X 4 × Data ℝ × First) :=
    fun q => (q.1, s.data q.1, first g₀ q.1 + ε • q.2)
  let := Axes.ofBasis (Module.finBasis ℝ First)
  have hid := CvJet.id (k := n) (he.prodMk_nhds hz)
  have hf₀ : CvJet n f₀ (x, z) f₀ (x₀, z₀) := by
    have hr := h.reg x₀ hx₀
    have hj : CAt n (first g₀) x₀ :=
      CAt.jet (hr.lower (by norm_cast; omega)) (hr.pd _ (by norm_cast; omega))
    exact hid.fst.prodMk ((hid.fst.smooth (h.data _ hx₀)).prodMk (hid.fst.smooth hj))
  have hd : Flat n (f - f₀) (x, z) ε := by
    have h₂ := (h.frame x hx).comp (f := Prod.fst) hid.fst.sym.drift.fits_one
    have h₃ := Flat.rescale hid.snd.sym ε
    have h₁ : Flat n (fun _ => (0 : X 4)) (x, z) ε := .zero
    apply (h₁.prodMk (h₂.prodMk h₃)).congr
    evt []
    exact Eventually.of_forall fun q => by simp [f, f₀, Prod.mk_sub_mk]
  have hq : CAt (n + 1) (lower g₀) (f₀ (x₀, z₀)) :=
    lower_smooth ((h.reg x₀ hx₀).lower (by norm_cast)) (h.ref.temporal _ hx₀)
  have hd' := hd.post_sub hf₀.sym h.tiny hf₀.val hq
  exact (hd'.normalize h.tiny.pos).jet hc

lemma stats (hc : Huge c) (hx : Ev (x ∈ D)) {z : ℋ First} (hz : ordinary.Dom z 1) :
    Ev (QBound n Q x z c) := by
  evt [h.wp_stats hc hx (hz.clm (.proj none)), h.low_stats hc hx hz] with h₁ h₂
  exact ⟨h₁.1, h₂, h₁.2.1, h₁.2.2⟩

lemma dev_jet : JetDom 2 v D 1 :=
  h.field.normed h.tiny.pos

lemma dev_eq : Ev (∀ x ∈ D, pds [0, 0] v x = (Q).acc v x) := by
  evt [h.actual, h.tiny.pos] with ha he
  exact fun _ hx => exact_dev h.ref ha hx he.ne'

lemma dev_first (hx : Ev (x ∈ D)) : ordinary.Dom (first v x) 1 := by
  apply Gauge.Dom.pi
  rintro (_ | i)
  · exact (h.dev_jet x hx).val
  · simp only [first, jet_pd]
    exact Flat.bound' (h.dev_jet x hx) (w := [i]) (by norm_num)

lemma tube (hc : Huge c) :
    Ev (∀ x ∈ D, ∀ z, ‖z - first v x‖ ≤ 1 → QBound n Q x z c) := by
  refine Ev.forall_imp.mpr fun x hx => Ev.forall_imp.mpr fun z hz => h.stats hc hx ?_
  have hd : ordinary.Dom (z - first v x) 1 := .of_le (by simpa only [abs_one])
  simpa only [sub_add_cancel] using hd.add (h.dev_first hx)

-- end internal

variable {U : Set (X 3)} {a b : ℝ}

public theorem spacetime {L : ℝ} (hg : HGeom D L) (he : D = cyl U a b)
    (hs : SliceDom n (g - g₀) U a b ε) :
    HDom n (g - g₀) D ε := /-impl-/ by
  suffices HDom n v D 1 by
    have h' : HDom n (ε • v) D ε := by simpa using! this.smul (Gauge.Dom.refl (a := ε))
    apply h'.congr
    evt [h.tiny.pos] with he
    rw [smul_smul, mul_inv_cancel₀ he.ne', one_smul]
  obtain ⟨C, _, N, hb⟩ := quasilinear_spacetime IdS n ((by decide : 6 ≤ 16).trans h.order)
  have heX : ∃ M : ℝ, 1 ≤ M ∧ Ev (HOn n v D ∧ hNorm n v D ≤ C * (L * M)^N) := by
    subst D
    refine of_huge fun M hc => ?_
    have hj : Ev (∀ x ∈ cyl U a b, JetBound 2 v x M) :=
      Ev.forall_imp.mpr fun x hx => Flat.jet (h.dev_jet x hx) hc
    evt [hc.one, h.dev_eq, hj, h.tube hc, (hs.normed h.tiny.pos).bound hc] with hM he hj ht hs
    have hq (x) (hx : x ∈ interior (cyl U a b)) : QBound n Q x (first v x) M :=
      ht _ (interior_subset hx) _ (by simp)
    have e' (x) (hx : x ∈ interior (cyl U a b)) :
        pds [0, 0] v x = (Q).acc v x + (0 : TenF) x := by
      simpa using he x (interior_subset hx)
    obtain ⟨hm, hb'⟩ := hb hg Q hM e' (fun x hx => hj x (interior_subset hx))
      (fun x hx => (hq x hx).wp.lower (by omega))
      (fun x hx => (hq x hx).low.lower (by omega))
      hs memH_zero (by simpa using zero_le_one.trans hM)
    exact ⟨⟨hm, fun x hx => (hj x hx).smooth.continuousAt.continuousWithinAt⟩, hb'⟩
  obtain ⟨M, _, heX⟩ := heX
  exact RDom.hOf heX (.const _)

public theorem to_slice (hs : HDom n (g - g₀) D ε)
    (hc : IsCompact (cyl U a b)) (hi : cyl U a b ⊆ interior D) :
    SliceDom n (g - g₀) U a b ε := /-impl-/ by
  suffices SliceDom n v U a b 1 by
    have h' : SliceDom n (ε • v) U a b ε := by simpa using! this.smul (Gauge.Dom.refl (a := ε))
    apply h'.congr
    evt [h.tiny.pos] with he
    rw [smul_smul, mul_inv_cancel₀ he.ne', one_smul]
  have hd : HDom n v D 1 := (hs.smul .refl).congr_right
    (h.tiny.pos.mono fun h => inv_mul_cancel₀ h.ne')
  obtain ⟨M, _, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ Ev (‖hNorm n v D‖ ≤ M ∧
      ∀ x ∈ D, ∀ z, ‖z - first v x‖ ≤ 1 → QBound n Q x z M) :=
    of_huge fun M hm => (hm.bound_one hd.hNormDom).and (h.tube hm)
  obtain ⟨C, _, hr⟩ := Energy.trace_estimate IdS n h.order hc hi M 1 zero_lt_one
  refine (SliceDom.of_bd ?_).trans (.const (C + C))
  evt [hM, hd.hHas, h.dev_eq] with hM hv he
  intro t ht
  have hb := hr hv ((le_abs_self _).trans hM.1) (fun x hx => he x (interior_subset hx))
    (fun x hx => hM.2 x (interior_subset hx)) t
  have e : Energy.cut (cyl U a b) t = U := Set.ext fun _ => cons_cyl.trans (and_iff_right ht)
  rw [e] at hb
  exact ⟨⟨hb.1, hb.2.2.1⟩, add_le_add hb.2.1 hb.2.2.2⟩

end TrackBox

end Cyl.Stow

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
