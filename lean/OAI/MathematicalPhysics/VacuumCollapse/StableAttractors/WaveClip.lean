module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.RestPoly -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportCovariance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff

-- internal

/-!
# Global extensions for the Einstein symbol

To apply `Wave.Rest` we want the whole symbol defined in a tame way
(`Nice`: globally smooth with polynomial growth of all derivatives).
For `ER.qsym` or `ER.qsym.pull` we can achieve that by clipping, keeping
agreement as germs whenever the metric value (and, if pulling, inverse
chart Jacobian) lies in the given compact safe set. The remaining
environment and derivative inputs are unrestricted. We can even have
global strict hyperbolicity. See `ER.exists_clip`, `ER.exists_clip_pull`.

This takes place entirely in finite dimensions: e.g., modifying a
function of metric entries, not the spacetime fields.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Filter Topology Wave
open scoped Accelerate FastAdditive

namespace Wave.QSym

variable {ι P : Type} [Fintype ι] [NormedAddCommGroup P]

/-- Agreement as ambient germs at the given parameter and value (any gradient). -/
structure Agrees (Q R : QSym ι P) (p : P) (z : ι → ℝ) : Prop where
  wp_ev : Q.wp =ᶠ[𝓝 (p, z)] R.wp
  low_ev (v : Option (Fin 4) → ι → ℝ) : v none = z → Q.low =ᶠ[𝓝 (p, v)] R.low

variable {Q R : QSym ι P} {p : P} {u : Slot ι → ℝ}

omit [Fintype ι] in
private theorem Agrees.wp_slot (h : Q.Agrees R p (Slot.lower u none)) :
    ∀ᶠ a in 𝓝 (p, u), Q.wp (a.1, Slot.lower a.2 none) = R.wp (a.1, Slot.lower a.2 none) := by
  have hc : Continuous (fun a : P × (Slot ι → ℝ) => (a.1, Slot.lower a.2 none)) := by
    unfold Slot.lower; fun_prop
  exact (hc.tendsto (p, u)).eventually h.wp_ev

omit [Fintype ι] in
theorem Agrees.rhs_ev (h : Q.Agrees R p (Slot.lower u none)) :
    Function.uncurry Q.rhs =ᶠ[𝓝 (p, u)] Function.uncurry R.rhs := by
  have hc : Continuous (fun a : P × (Slot ι → ℝ) => (a.1, Slot.lower a.2)) := by
    unfold Slot.lower; fun_prop
  filter_upwards [h.wp_slot, (hc.tendsto (p, u)).eventually (h.low_ev _ rfl)] with x hx hy
  simp only [Function.uncurry, rhs, hx, hy]

theorem Agrees.coeff_ev (h : Q.Agrees R p (Slot.lower u none)) :
    Function.uncurry Q.coeff =ᶠ[𝓝 (p, u)] Function.uncurry R.coeff := by
  filter_upwards [h.wp_slot, h.rhs_ev.eventually_nhds] with ⟨q, v⟩ hw hr
  have ct : Continuous (Prod.mk q : (Slot ι → ℝ) → _) := continuous_const.prodMk continuous_id
  have hr' : Q.rhs q =ᶠ[𝓝 v] R.rhs q := (ct.tendsto v).eventually hr
  change Q.wp (q, Slot.lower v none) = _ at hw
  simp only [Function.uncurry, coeff, pd, hw, hr'.fderiv_eq]

omit [Fintype ι] in
theorem Agrees.rhs (h : Q.Agrees R p (Slot.lower u none)) : Q.rhs p u = R.rhs p u :=
  h.rhs_ev.eq_of_nhds

theorem Agrees.coeff (h : Q.Agrees R p (Slot.lower u none)) :
    Q.coeff p u = R.coeff p u :=
  h.coeff_ev.eq_of_nhds

end Wave.QSym

/-- Smooth cutoff with compact support. -/
theorem Wave.clip_cutoff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K V : Set E} (hc : IsCompact K) (ho : IsOpen V) (hs : K ⊆ V) :
    ∃ χ : E → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∧
      K ⊆ interior {x | χ x = 1} := /-impl-/ by
  obtain ⟨χ, h, ht, hs, h1, -⟩ := cutoff_compact hc ho hs
  exact ⟨χ, h, ht, hs, fun _ hx => mem_interior_iff_mem_nhds.mpr (h1 _ hx)⟩

-- begin internal

section Aux
variable {A E F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ A] in
/-- To get polynomial growth for a function constant off a tube
(`r x ∈ S`, with `S` compact), only need control when `r x` has limit
in `S`. Indeed if a monad hits the tube, center it on such a point
and apply compactness; otherwise we're locally constant there on
the monad (and `PolyAt.congr` suffices). -/
private theorem compact_poly (r : E → A) {S : Set A} (hS : IsCompact S)
    (v : F) {f : E → F} (hoff : ∀ x, r x ∉ S → f x = v)
    (hf : ∀ K : Scale, ∀ x : ℋ E, K.Modt x → ∀ a ∈ S, Cv (r x) a → K.PolyAt ⊤ f x) :
    GPoly f := by
  intro K x hx
  by_cases h : ∃ y : ℋ E, K.Negl (y - x) ∧ Ev (r y ∈ S)
  · obtain ⟨y, hy, he⟩ := h
    obtain ⟨a, ha, hc⟩ := exists_cv_mem hS he
    exact (hf K y (hx.transfer hy) a ha hc).transfer hy.symm
  · refine (GPoly.const v K hx).congr fun y hy => ?_
    have he : Ev (r y ∉ S) := Ev.not_iff.mpr (fun he => h ⟨y, hy, he⟩)
    exact he.mono fun he => (hoff _ he).symm

variable [FiniteDimensional ℝ A]
variable {P ι : Type} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- General clipping setup, given the "projection" `r` onto
the inputs at risk. The principal symbol factors through `r`.
We localize principal and lower parts by a cutoff in the projected
variables; also postprocess the principal part for `WP.Good`. -/
private theorem clip_projected {K V : Set A} (hc : IsCompact K) (ho : IsOpen V)
    (hs : K ⊆ V) {r : P × (ι → ℝ) → A} (hr : GPoly r)
    {Q : QSym ι P} (w : A → WP) (he : Q.wp = w ∘ r)
    (hw : ∀ a ∈ V, CAt ⊤ w a)
    (hg : ∀ a ∈ K, (w a).Good)
    (hsymm : ∀ a ∈ V, ∀ i j, (w a).c i j = (w a).c j i)
    (hl : ∀ L : Scale, ∀ x : ℋ (P × (Option (Fin 4) → ι → ℝ)), L.Modt x →
      ∀ a ∈ V, Cv (r (x.1, x.2 none)) a → L.PolyAt ⊤ Q.low x) :
    ∃ R : QSym ι P, R.Nice ∧ (∀ x, (R.wp x).Good) ∧
      ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ p z, r (p, z) ∈ U → R.Agrees Q p z := by
  obtain ⟨χ, hχ, ht, htv, h1⟩ := clip_cutoff hc ho hs
  -- Principal part: clip on A, before any composition with r
  have cw : ContinuousOn w K :=
    fun _ ha => (hw _ (hs ha)).continuousAt.continuousWithinAt
  obtain ⟨f, hf, hgood, hfw⟩ := WP.exists_clip (hc.image_of_continuousOn cw) (by
    rintro _ ⟨a, ha, rfl⟩; exact hg a ha)
  let v a := f (χ a • w a)
  have hv : GPoly v := by
    refine compact_poly (fun x => x) ht (f 0) (fun x hx => ?_) ?_
    · simp only [v, image_eq_zero_of_notMem_tsupport hx, zero_smul]
    · exact fun _ _ _ _ ha hc => Scale.PolyAt.of_cv
        (hf.contDiffAt.comp _ (hχ.contDiffAt.smul (hw _ (htv ha)))) hc
  -- Clamp keeps agreement on a neighborhood because symmetry persists there
  let T := {a | χ a = 1 ∧ v a = w a}
  have hi : K ⊆ interior T := by
    intro a ha
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [mem_interior_iff_mem_nhds.mp (h1 ha), ho.mem_nhds (hs ha),
      (hw _ (hs ha)).continuousAt.eventually (hfw _ ⟨a, ha, rfl⟩)]
      with b (hb : χ b = 1) hbv hbfe
    exact ⟨hb, by simpa only [v, hb, one_smul] using hbfe (hsymm b hbv)⟩
  -- Return to the full variable set; lower part needs just the cutoff
  let r' (x : P × (Option (Fin 4) → ι → ℝ)) := r (x.1, x.2 none)
  have hr' : GPoly r' := hr.comp (GPoly.id.fst.prodMk (GPoly.id.snd.apply none))
  let R : QSym ι P := ⟨v ∘ r, fun x => χ (r' x) • Q.low x⟩
  have hp : GPoly R.low := by
    refine compact_poly r' ht 0 (fun x hx => ?_) ?_
    · simp [R, image_eq_zero_of_notMem_tsupport hx]
    · exact fun L x hx a ha hc =>
        ((hr' L hx).thenPost (.of_cv hχ.contDiffAt hc) le_top).smul (hl L x hx a (htv ha) hc)
  refine ⟨R, QSym.nice_of_poly (hv.comp hr) hp, fun _ => hgood _, _, isOpen_interior, hi, ?_⟩
  intro p z hz
  have e : ∀ᶠ a in 𝓝 (r (p, z)), a ∈ T := mem_interior_iff_mem_nhds.mp hz
  constructor
  · rw [he]
    exact (hr.smooth.continuous.continuousAt.eventually e).mono fun _ hx => hx.2
  · rintro y rfl
    filter_upwards [(hr'.smooth.continuous.tendsto (p, y)).eventually e] with x hx
    simp only [R, hx.1, one_smul]

end Aux

namespace ER

private theorem open_T : IsOpen {z : Ten ℝ | Temporal (unpack z)} :=
  isOpen_iff_mem_nhds.mpr fun _ => temporal_eventually

private abbrev InpEdge := (Data ℝ × Change) × (Option (Fin 4) → Ten ℝ)

private theorem pull_poly (K : Scale) (x : ℋ InpEdge) (hx : K.Modt x)
    {g : Ten ℝ} (hc : Cv (x.2 none) g) (ht : Temporal (unpack g)) :
    K.PolyAt ⊤ qsym.pull.low x := by
  let arg (z : InpEdge) := (z.1.1, z.1.2.grad z.2)
  have hy : K.PolyAt ⊤ (fun y => y) x := .id hx
  have ha : K.PolyAt ⊤ arg x := by
    refine hy.fst.fst.prodMk (.pi ?_)
    intro o
    cases o with
    | none => exact hy.snd.apply _
    | some i =>
      unfold Change.grad
      exact .sum _ fun k _ => ((hy.fst.snd.fst.apply k).apply i).smul (hy.snd.apply _)
  have hw : K.PolyAt ⊤ (fun z => (wp (z.2 none)).ell) x :=
    (hy.snd.apply none).thenPost (.of_cv ((WP.cAt_ell _).comp g (wp_cAt ht)) hc) le_top
  have hl := ha.thenPost (qsym_poly K ha.val hc ht) le_top
  simp only [QSym.pull, Change.tr]
  refine hl.sub (.sum _ fun k _ => .smul (.sum _ fun i _ => .sum _ fun j _ => ?_) (hy.snd.apply _))
  exact ((hw.apply i).apply j).mul (((hy.fst.snd.snd.apply i).apply k).apply j)

end ER

-- end internal

namespace ER

/-- Nice strictly hyperbolic extension, safe on prescribed compact. -/
theorem exists_clip {K : Set (Ten ℝ)}
    (hc : IsCompact K) (h : ∀ z ∈ K, Temporal (unpack z)) :
    ∃ Q : QSym IdS (Data ℝ), Q.Nice ∧ (∀ x, (Q.wp x).Good) ∧
      ∃ U, IsOpen U ∧ K ⊆ U ∧
        ∀ p z, z ∈ U → Q.Agrees qsym p z := /-impl-/ by
  exact clip_projected hc open_T (fun z => h z) GPoly.id.snd wp rfl (fun _ => wp_cAt)
    (fun _ hz => wp_good (h _ hz)) (fun _ ht => (wp_good ht).1)
    (fun L _ hx _ ht hc => qsym_poly L hx hc ht)

/-- Likewise for the formal pull (using inverse-chart jet, cf. `Wave.Pull`). -/
theorem exists_clip_pull {K : Set (Ten ℝ × Mat 4)}
    (hc : IsCompact K) (h : ∀ z ∈ K,
      Temporal (unpack z.1) ∧ z.2.det ≠ 0 ∧ z.2 0 = Mat.one 4 0) :
    ∃ Q : QSym IdS (Data ℝ × Change), Q.Nice ∧ (∀ x, (Q.wp x).Good) ∧
      ∃ U, IsOpen U ∧ K ⊆ U ∧
        ∀ p z, (z, p.2.1) ∈ U → Q.Agrees qsym.pull p z := /-impl-/ by
  let w (z : Ten ℝ × Mat 4) := (wp z.1).pull (z.2, 0)
  refine clip_projected hc (open_T.preimage continuous_fst) (fun z hz => (h z hz).1)
    (GPoly.id.snd.prodMk GPoly.id.fst.snd.fst) w rfl ?_ ?_ ?_ ?_
  · exact fun z ht => WP.cAt_pull ((wp_cAt ht).comp z contDiffAt_fst)
      (contDiffAt_snd.prodMk contDiffAt_const)
  · exact fun z hz => (wp_good (h z hz).1).pull (h z hz).2.2 (h z hz).2.1
  · intro z ht i j
    have H := (wp_good ht).ell_symm.pull z.2.tp
    exact congrArg Neg.neg (H i.succ j.succ)
  · exact fun L x hx _ ht hc => pull_poly L x hx hc.fst_nhds ht

end ER

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
