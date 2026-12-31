module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Order
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.FourthTameDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Strong symbol estimates

Calculus of strong bounds (`Bound`, `Poly`, `Tiny` of Beat.Order).
Compare Beat.Weak: the two APIs intentionally parallel, though `WBound.cap`
goes the opposite way as it's a bound **against** tests with that cap.

`Bound` on U is just `Scale.Tame` at every point sequence in U; we use the
pointwise calculus (Calc.EstTame). It also gives an API symmetric to
`WBound` and control of smoothness on U directly.

Particularly: `Bound.mk'` assembles a symbol bound from estimates word by word;
each derivative costs the cap. `Bound.near` gives local bounds on fixed smooth
fields. `Bound.comp` composes with a slowly varying argument. `Bound.phase`
produces a symbol with rapid oscillation from a slow but large phase.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak
open scoped Accelerate FastAdditive

variable {E V W ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {G : Type} [NormedRing G] [NormedAlgebra ℝ G]
  {K : Scale} {U : Set E} {a b c d : ℝ}
  {f g : ℋ (E → V)} {r s : ℋ (E → G)} {x : ℋ E}

namespace Bound

theorem tame (hf : Bound K U c a f) (hx : Ev (x ∈ U)) : K.Tame x c a f :=
  ⟨(hf.smooth.and hx).mono (fun h => h.1 _ h.2), hf.sym x hx⟩

theorem of_tame (hf : ∀ x : ℋ E, Ev (x ∈ U) → K.Tame x c a f) : Bound K U c a f where
  smooth := Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => (hf x hx).smooth
  sym x hx := (hf x hx).sym

theorem val (hf : Bound K U c a f) (hx : Ev (x ∈ U)) : K.Bd a (f x) :=
  (hf.tame hx).val

theorem inc (hf : Bound K U c a f) (h : a ≤ b) : Bound K U c b f :=
  of_tame fun _ hx => (hf.tame hx).mono h

theorem cap (hf : Bound K U c a f) (h : c ≤ d) : Bound K U d a f :=
  of_tame fun _ hx => (hf.tame hx).cap h

theorem const {v : ℋ V} (h : K.Bd a v) : Bound K U c a (fun _ => v) :=
  of_tame fun _ _ => .const h

theorem const₀ (v : V) : Bound K U c 0 (fun _ => v) :=
  const (K.const_bd v)

theorem zero : Bound K U c a (fun _ => (0 : V)) := const .zero

theorem add (hf : Bound K U c a f) (hg : Bound K U c a g) :
    Bound K U c a (fun y => f y + g y) :=
  of_tame fun _ hx => (hf.tame hx).add (hg.tame hx)

theorem neg (hf : Bound K U c a f) : Bound K U c a (fun y => -f y) :=
  of_tame fun _ hx => (hf.tame hx).neg

theorem sub (hf : Bound K U c a f) (hg : Bound K U c a g) :
    Bound K U c a (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem clm (hf : Bound K U c a f) (L : V →L[ℝ] W) :
    Bound K U c a (fun y => L (f y)) :=
  of_tame fun _ hx => (hf.tame hx).clm L

theorem sum {ι : Type*} (s : Finset ι) {f : ℋ (ι → E → V)}
    (hf : ∀ j ∈ s, Bound K U c a (f j)) :
    Bound K U c a (fun y => ∑ j ∈ s, f j y) := by
  simpa only [Finset.sum_fn] using Finset.sum_induction (fun i => (f i : ℋ (E → V)))
    (Bound K U c a) (fun _ _ => add) zero hf

theorem prodMk {g : ℋ (E → W)} (hf : Bound K U c a f) (hg : Bound K U c a g) :
    Bound K U c a (fun y => (f y, g y)) :=
  of_tame fun _ hx => (hf.tame hx).prodMk (hg.tame hx)

theorem smul [Module G V] [IsBoundedSMul G V] [IsScalarTower ℝ G V]
    (hr : Bound K U c a r) (hf : Bound K U c b f) :
    Bound K U c (a+b) (fun y => r y • f y) :=
  of_tame fun _ hx => (hr.tame hx).smul (hf.tame hx)

theorem mul (hr : Bound K U c a r) (hs : Bound K U c b s) :
    Bound K U c (a+b) (fun y => r y * s y) := hr.smul hs

theorem pd (hf : Bound K U c a f) (i : ι) : Bound K U c (a+c) (pd i f) :=
  of_tame fun _ hx => (hf.tame hx).pd i

theorem pds (hf : Bound K U c a f) (w : List ι) :
    Bound K U c (a + c * w.length) (pds w f) :=
  of_tame fun _ hx => (hf.tame hx).pds w

theorem mk' (hs : Ev (COn ⊤ f U))
    (hb : ∀ (w : List ι) (x : ℋ E), Ev (x ∈ U) →
      K.Bd (a + c * w.length) (StableAttractors.pds w f x)) :
    Bound K U c a f :=
  of_tame fun x hx => .of_bound ((hs.and hx).mono fun h => h.1 _ h.2) fun w => hb w x hx

theorem congr (hf : Bound K U c a f) (ho : IsOpen U) (he : Ev (U.EqOn f g)) :
    Bound K U c a g :=
  of_tame fun _ hx => (hf.tame hx).congr ((he.and hx).mono fun h =>
    Eventually.mono (ho.mem_nhds h.2) fun _ hy => (h.1 hy).symm)

theorem extend (hf : Bound K U c a f) (h : Ev (tsupport f ⊆ U)) :
    Bound K Set.univ c a f := by
  have he : Ev (∀ x ∉ U, f =ᶠ[𝓝 x] 0) :=
    h.mono fun h _ hx => notMem_tsupport_iff_eventuallyEq.mp fun hx' => hx (h hx')
  refine of_tame fun x _ => ?_
  by_cases hx : Ev (x ∈ U)
  · exact hf.tame hx
  · exact .of_zero ((he.and (Ev.not_iff.mpr hx)).mono fun h => h.1 _ h.2)

theorem compact (K : Scale) {f : E → V} (hf : COn ⊤ f U) (hU : IsCompact U) :
    Bound K U 0 0 f where
  smooth := Ev.all hf
  sym x hx := by
    simp only [Real.rpow_zero]
    exact (Gauge.Safe.of_compact hU hx).sym hf

theorem near [LocallyCompactSpace E] (K : Scale) {f : E → V} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, CAt ⊤ f y) : ∀ᶠ U in patches x, Bound K U 0 0 f := by
  obtain ⟨U, hU, hx, hf⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hf)
  exact (patches_subset (mem_interior_iff_mem_nhds.mp hx)).mono fun _ hv =>
    (compact K (fun _ hy => interior_subset (hf hy)) hU).mono hv

theorem comp {κ : Type} [Axes V κ] [Fintype κ] {g : ℋ (V → W)} {U' : Set V}
    (hg : Bound K U' c a g) (hf : Bound K U 0 0 f) (hm : Ev (Set.MapsTo f U U'))
    (hc : 0 ≤ c) : Bound K U c a (fun y => g (f y)) :=
  of_tame fun x hx =>
    (hg.tame ((hm.and hx).mono fun h => h.1 h.2)).comp (hf.tame hx).smooth
      ((hf.sym x hx).drift.kpay hc (by simp))

theorem pre {κ : Type} [Axes V κ] [Fintype κ] {g : ℋ (V → W)} {U' : Set V}
    (hg : Bound K U' c a g) (L : E →L[ℝ] V) (hm : Set.MapsTo L U U') :
    Bound K U c a (fun y => g (L y)) :=
  of_tame fun x hx =>
    (hg.tame (hx.mono fun hx => hm hx)).comp (Ev.all L.contDiff.contDiffAt)
      (((Gauge.Drift.kid x).kmap (K.const_bd L)).kmono (zero_add _).le)

theorem phase {f : ℋ (E → ℝ)} (hf : Bound K U 0 c f) (hc : 0 ≤ c) :
    Bound K U c 0 (fun y => Complex.exp (f y * Complex.I)) := by
  simp only [mul_comm _ Complex.I]
  exact of_tame fun x hx => .cis (hf.tame hx).smooth ((hf.sym x hx).drift.kpay hc (by simp))

end Bound

theorem Bound.poly (hf : Bound K U 1 a f) : Poly K U f := ⟨_, hf⟩

theorem Tiny.poly (hf : Tiny K U f) : Poly K U f := (hf 0).poly

theorem Tiny.zero : Tiny K U (fun _ => (0 : V)) := fun _ => .zero

theorem Poly.zero : Poly K U (fun _ => (0 : V)) := Tiny.zero.poly

theorem Poly.smooth (hf : Poly K U f) : Ev (COn ⊤ f U) := hf.choose_spec.smooth

theorem Poly.add (hf : Poly K U f) (hg : Poly K U g) : Poly K U (fun y => f y + g y) :=
  let ⟨_, hf⟩ := hf
  let ⟨_, hg⟩ := hg
  ((hf.inc (le_max_left ..)).add (hg.inc (le_max_right ..))).poly

theorem Poly.clm (hf : Poly K U f) (L : V →L[ℝ] W) : Poly K U (fun y => L (f y)) :=
  (hf.choose_spec.clm L).poly

theorem Tiny.add (hf : Tiny K U f) (hg : Tiny K U g) : Tiny K U (fun y => f y + g y) :=
  fun a => (hf a).add (hg a)

theorem Poly.pd (hf : Poly K U f) (i : ι) : Poly K U (pd i f) :=
  (hf.choose_spec.pd i).poly

theorem Tiny.pd (hf : Tiny K U f) (i : ι) : Tiny K U (pd i f) :=
  fun a => ((hf (a-1)).pd i).inc (sub_add_cancel ..).le

theorem Tiny.const {v : ℋ V} (hv : K.Negl v) : Tiny K U (fun _ => v) :=
  fun a => Bound.const (hv a)

theorem Poly.const₀ (v : V) : Poly K U (fun _ => v) := (Bound.const₀ v).poly

theorem Poly.mul (hr : Poly K U r) (hs : Poly K U s) : Poly K U (fun y => r y * s y) :=
  (hr.choose_spec.mul hs.choose_spec).poly

theorem Tiny.mul_left (hs : Tiny K U s) (hr : Poly K U r) :
    Tiny K U (fun y => r y * s y) :=
  let ⟨b, hr⟩ := hr
  fun a => (hr.mul (hs (a-b))).inc (by simp)

/-- A tiny family enjoys every strong bound, including at slower caps. -/
theorem Tiny.bound (hf : Tiny K U f) : Bound K U c a f :=
  .mk' hf.poly.smooth fun w x hx => (hf_tiny w _).val hx
where
  hf_tiny (w : List ι) : Tiny K U (pds w f) := by
    induction w with
    | nil => exact hf
    | cons i w ih => exact ih.pd i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
