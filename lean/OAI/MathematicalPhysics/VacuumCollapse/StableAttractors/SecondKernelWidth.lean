module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Track.SecondKernelScope
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.BoundedProp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Sym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcDomPow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTwin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Last-segment label, phase and transport estimates

Estimates for passages in the patch of `Scope`.
Overview:

* `Tip`, `Last`: work uniformly at a possibly varying radius in the
  tail (also valid in low/regular region). `Mark`: standard compactness
  point carrying inverse chart info.
* Compare actual and regular metric; then their fields on phase space,
  then launch labels. On a last segment, state moves in a box. Throughout
  this segment, even if partly in low region, we have estimates at the
  original radius and compare label maps by integrating in state space.
* `Tip.fit`: partial inversion, to estimate the shooting map;
  `Tip.mom` compares to regular shooting. Hence phase estimates.
* Set up transport along rays (`Shot.carry` etc.); then
  estimates on that, again last segment for the comparison (`Load.last`).
* `Way.split_phase` and `Way.transport`: also handle dry case, which we
  treated as a regular patch here, but which needs to be reported using
  a formally empty low region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public section
noncomputable section

/-! ## Comparing two fields -/

section
namespace Gauge
open Filter Topology

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {a b : ℋ (E → F)} {x : ℋ E} {c : ℋ (ι → ℝ)} {s t : ℋ ℝ}

private lemma recover {K : Gauge} (h : K.Sym ⊤ (a-b) x c s) (k : K.Sym ⊤ b x c s) :
    K.Sym ⊤ a x c s := by
  simpa only [Pi.sub_apply, sub_add_cancel] using h.add k

private lemma Twin.of_gap (h : ordinary.Sym ⊤ (a-b) x c s) (hb : ordinary.Sym ⊤ b x c 1)
    (hs : ordinary.Dom s 1) :
    ordinary.Twin ⊤ a b x c s := ⟨recover (h.mono hs) hb, hb, h⟩

private lemma Twin.mono (h : ordinary.Twin ⊤ a b x c s) (h' : ordinary.Dom s t) :
    ordinary.Twin ⊤ a b x c t :=
  ⟨h.left, h.right, h.sub_sym.mono h'⟩

private lemma post [FiniteDimensional ℝ F] {g : F → G} {u : F}
    (ha : ordinary.Sym ⊤ a x c 1) (hx : Cv (a x) u) (hg : CAt ⊤ g u) :
    ordinary.Sym ⊤ (fun z => g (a z)) x c 1 := by
  let := Axes.ofBasis (Module.finBasis ℝ F)
  exact (CvJet.fixed hg hx).sym.comp ha.drift.fits_one

/-- Smooth postcomposition preserves the comparison if both inputs
stay in smoothness region; no convexity needed (a nontrivial size requires
equal limits). -/
private lemma Twin.map [FiniteDimensional ℝ F] [Fintype ι]
    {g : F → G} {u v : F} (h : ordinary.Twin ⊤ a b x c s)
    (hu : Cv (a x) u) (hv : Cv (b x) v) (ga : CAt ⊤ g u) (gb : CAt ⊤ g v) :
    ordinary.Twin ⊤ (fun z => g (a z)) (fun z => g (b z)) x c s := by
  have la := post h.left hu ga
  have lb := post h.right hv gb
  refine ⟨la, lb, ?_⟩
  by_cases hs : ordinary.Dom (1 : ℋ ℝ) s
  · exact (la.sub lb).mono hs
  have cv : Cv s 0 := cv_zero_iff.mpr fun hm => hs (hm.mono (Ev.all (by simp)))
  have e : u = v := sub_eq_zero.mp (tendsto_nhds_unique (hu.sub hv) (h.diff.cv_zero cv))
  subst v
  let := Axes.ofBasis (Module.finBasis ℝ F)
  refine Sym.comp_sub_one h.sub_sym h.left.drift h.right.drift fun _ hy => ?_
  rw [top_add]
  exact (CvJet.fixed ga (cv_segment hv hu hy)).sym.drift

private lemma Twin.comp {κ : Type} [Axes F κ] [Fintype κ] {d : ℋ (κ → ℝ)} {f g : ℋ (F → G)}
    (l : ordinary.Fits ⊤ a x c d) (h : ordinary.Twin ⊤ f g (a x) d s) :
    ordinary.Twin ⊤ (f ∘ a) (g ∘ a) x c s :=
  ⟨h.left.comp l, h.right.comp l, h.sub_sym.comp l⟩

private lemma Twin.trans {p : ℋ (E → F)}
    (h : ordinary.Twin ⊤ a b x c s) (k : ordinary.Twin ⊤ b p x c s) :
    ordinary.Twin ⊤ a p x c s :=
  ⟨h.left, k.right, by simpa using h.sub_sym.add k.sub_sym⟩

private lemma Twin.flip (h : ordinary.Twin ⊤ a b x c s) : ordinary.Twin ⊤ b a x c s :=
  ⟨h.right, h.left, by simpa using h.sub_sym.neg⟩

end Gauge
end

namespace Pinned.Track
open scoped EvRW
open Set Filter Topology Gauge

section Width

/-! ## Integration lemmas -/

@[simp] lemma zero_unit : (0 : ℝ) ∈ unitI := left_mem_Icc.mpr zero_le_one
@[simp] lemma one_unit : (1 : ℝ) ∈ unitI := right_mem_Icc.mpr zero_le_one

lemma bd_unit {r : ℋ ℝ} (h : Ev (r ∈ unitI)) : ordinary.Dom r 1 :=
  Dom.of_le (h.mono fun hr => by simpa [abs_of_nonneg hr.1] using hr.2)

lemma tube {E : Type} [TopologicalSpace E] {x : ℋ E} {p : ℋ (E → ℝ → Prop)}
    (h : ∀ r : ℋ ℝ, Ev (r ∈ unitI) → Ev (∀ᶠ z in 𝓝 (x, r), p z.1 z.2)) :
    Ev (∀ᶠ y in 𝓝 x, ∀ r ∈ unitI, p y r) := by
  have e : Ev (∀ r ∈ unitI, ∀ᶠ z in 𝓝 (x, r), p z.1 z.2) :=
    Ev.forall_imp.mpr h
  evt [e]
  exact isCompact_Icc.eventually_forall_of_forall_eventually e

section Int
variable {G : Gauge} {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ}
  {f j : ℋ (E × ℝ → F)}

/-- joint cost with ODE parameter last -/
def joint (c : ι → ℝ) : ι ⊕ Unit → ℝ := Sum.elim c 1

/-- Symbol bounds through the unit interval, unit cost on time derivatives. -/
def Along (G : Gauge) (f : ℋ (E × ℝ → F)) (x : ℋ E) (c : ℋ (ι → ℝ)) (s : ℋ ℝ) : Prop :=
  ∀ r : ℋ ℝ, Ev (r ∈ unitI) → G.Sym ⊤ f (x, r) (joint c) s

lemma span01 : uIcc 0 1 = unitI := uIcc_of_le zero_le_one

lemma Along.tube (h : Along G j x c s) :
    Ev (∀ᶠ y in 𝓝 x, COn 0 (fun r => j (y, r)) (uIcc 0 1)) := by
  rw [span01]
  refine Track.tube fun r hr => ?_
  evt [(h r hr).uc.ev_one le_top] with hj
  filter_upwards [hj.eventually (by simp)] with z hz
  exact (hz.comp _ (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)

/-- Take a primitive along lines; only the initial value and integrand
need estimates or regularity. Used for label mismatch and for affine transport. -/
lemma primitive [Fintype ι] [CompleteSpace F]
    (hj : Along G j x c s)
    (hd : Ev (∀ᶠ y in 𝓝 x, ∀ r ∈ unitI, HasDerivAt (fun t => f (y, t)) (j (y, r)) r))
    (hz : G.Sym ⊤ (fun y => f (y, 0)) x c s) :
    G.Sym ⊤ (fun y => f (y, 1)) x c s := by
  have h := sym_intervalIntegral (G := G) (k := ⊤) (x := x) (c := c) (m := ⊤)
    (a := 0) (b := 1) (r := s) (f := fun y t => j (y, t))
  simp only [span01, sub_zero, one_mul] at h
  have d := h (fun _ hr => (hj _ hr).uc) fun r hr =>
    (Fits.id.prodMk (Fits.const r)).postSym (hj _ hr)
  refine (d.add hz).congr ?_
  evt [hj.tube, hd] with hj hd
  filter_upwards [hj, hd] with y hy he
  rw [← span01] at he
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he hy.continuousOn.intervalIntegrable,
    sub_add_cancel]

end Int

lemma within_unit {s t r : ℋ ℝ}
    (hs : Ev (s ∈ unitI)) (ht : Ev (t ∈ unitI)) (hr : Ev (r ∈ uIcc s t)) :
    Ev (r ∈ unitI) := by
  rw [← span01] at hs ht ⊢
  evt [hs, ht, hr]
  exact uIcc_subset_uIcc hs ht hr

/-- Short autonomous arc varying the endpoint. Anchor at 1. -/
lemma autonomous {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Fintype ι] {x : ℋ E} {c : ℋ (ι → ℝ)}
    {y : ℋ (E × ℝ → E)} {v : ℋ (E → E)}
    (hn : ∀ i, Ev (c i ≠ 0)) (ha : Ev (∀ z, y (z, 1) = z))
    (hy : ∀ r : ℋ ℝ, Ev (r ∈ unitI) →
      UCAt ⊤ y (x, r) ∧ Ev (∀ᶠ q in 𝓝 (x, r),
        HasDerivAt (fun t => y (q.1, t)) (v (y q)) q.2))
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ unitI) → ordinary.Dom (fderiv ℝ v (y (x, r))) 1 ∧
      ∀ i, ordinary.Sym ⊤ v (y (x, r)) c ((c i)⁻¹))
    {t : ℋ ℝ} (ht : Ev (t ∈ unitI)) :
    ordinary.Fits ⊤ y (x, t) (joint c) c := by
  have e : uIcc 1 0 = unitI := uIcc_of_ge zero_le_one
  have box : Ode.BoxField ordinary ⊤ (fun _ _ => v) x (fun r => y (x, r)) 1 0 c
      (fun _ => c) (fun _ => 1) := by
    refine .of_gronwall le_top (Ode.Mass.one ?_) ?_ (fun _ _ _ _ _ => Dom.refl) ?_ ?_
    · exact Dom.const _
    · simp only [e, one_div]
      intro r hr
      refine ⟨Dom.refl, fun i => ?_⟩
      have h := ((hv r hr).2 i).coord i
      refine ⟨h.val, ?_⟩
      exact (Fits.postSym (x := (x, r, y (x, r))) Fits.id.snd.snd h).drift.mask le_top
    · rw [e]
      refine Ev.forall_imp.mpr fun _ hr => ?_
      evt [(hy _ hr).1 0 le_top] with h
      exact h.comp _ (contDiffAt_const.prodMk contDiffAt_id)
    · exact (Ode.Mass.one (Dom.const _)).gronwall fun _ hr => (hv _ (by rwa [e] at hr)).1.norm
  rw [← e] at ht
  have sub := box.mono ht (Ev.all left_mem_uIcc)
  rw [e] at ht
  refine Fits.of_inv fun i => ?_
  refine sub.drift_sol (fun _ hr => hy _ (within_unit (Ev.all one_unit) ht hr))
    (a := fun _ => 1) (.const _) ?_ i
  intro j
  refine (Drift.coord_self j ?_).congr ?_
  · exact Dom.refl.congr_right ((hn j).mono fun h => (inv_mul_cancel₀ h).symm)
  · evt [ha]
    exact Eventually.of_forall fun z => congrArg _ (ha z)

/-! ## Tail radius bookkeeping -/

abbrev I := Unit ⊕ Fin 4
abbrev J := I ⊕ Fin 3

namespace Patch
def costs (P : Patch) (δ : ℝ) : I → ℝ := Sum.elim 1 (P.cost δ)
def prices (P : Patch) (δ : ℝ) : J → ℝ := Sum.elim (P.costs δ) 1
end Patch

def Size (δ : ℋ ℝ) := Ev (δ ∈ Ioc 0 1)
variable {δ η : ℋ ℝ} {P : Patch}

lemma Size.pos (h : Size δ) : Ev (0 < δ) := h.mono fun hd => hd.1

lemma Size.power {p q : ℝ} (h : Size δ) (hq : q ≤ p) :
    ordinary.Dom (δ ^ p) (δ ^ q) := by
  refine Dom.of_le (h.mono fun hd => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hd.1 p).le,
    abs_of_pos (Real.rpow_pos_of_pos hd.1 q)]
  exact Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 hq

lemma Size.small {p : ℝ} (h : Size δ) (hp : 0 ≤ p) : ordinary.Dom (δ ^ p) 1 := by
  simpa only [Real.rpow_zero] using h.power hp

lemma Size.bound (h : Size δ) : ordinary.Dom δ 1 := by
  simpa using h.small zero_le_one

lemma Size.high (h : Size δ) (k : P.Sound) (i) :
    ordinary.Dom (1 : ℋ ℝ) (P.cost δ i) := by
  simpa only [Real.rpow_zero, Patch.cost] using h.power (neg_nonpos.mpr (k.wt i).1)

lemma Size.costs (h : Size δ) (k : P.Sound) (i) :
    ordinary.Dom (1 : ℋ ℝ) (P.costs δ i) := by
  cases i
  exact Dom.refl
  exact h.high k _

lemma Size.prices (h : Size δ) (k : P.Sound) (i) :
    ordinary.Dom (1 : ℋ ℝ) (P.prices δ i) := by
  cases i
  exact h.costs k _
  exact Dom.refl

lemma Size.price_ne (h : Size δ) (k : P.Sound) (i) :
    Ev (P.prices δ i ≠ 0) :=
  (h.prices k i).ne_of_ne (Ev.all one_ne_zero)

lemma Size.width (h : Size δ) (k : P.Sound) (i) :
    ordinary.Dom δ ((P.prices δ i)⁻¹) := by
  have u : ordinary.Dom δ 1⁻¹ := by simpa using h.bound
  rcases i with (_|i)|_
  exact u
  · have d := h.power (k.wt i).2
    rw [show (fun [Cur] => δ ^ (1:ℝ)) = @δ from by simp] at d
    refine d.congr_right (h.mono fun hd => ?_)
    change _ = (δ ^ (- P.wt i))⁻¹
    rw [Real.rpow_neg hd.1.le, inv_inv]
  exact u

lemma Size.der_cost (h : Size δ) (k : P.Sound) (p : ℝ) (i) :
    ordinary.Dom (δ ^ p * P.cost δ i) (δ ^ (p - 1)) := by
  refine (h.power (show p - 1 ≤ p - P.wt i from sub_le_sub_left (k.wt i).2 _)).congr ?_
  evt [h.pos] with hd
  rw [sub_eq_add_neg, Real.rpow_add hd]; rfl

structure Similar (δ η : ℋ ℝ) : Prop where
  src : Size δ
  tgt : Size η
  le : ordinary.Dom δ η
  ge : ordinary.Dom η δ

lemma Similar.power (h : Similar δ η) (p : ℝ) : ordinary.Dom (δ ^ p) (η ^ p) :=
  h.le.rpow_comparable h.ge (h.src.pos.mono fun hp => hp.le) (h.tgt.pos.mono fun hp => hp.le) p

lemma Similar.costs (h : Similar δ η) (P : Patch) (i) :
    ordinary.Dom (P.costs δ i) (P.costs η i) := by
  cases i
  exact Dom.refl
  exact h.power _

variable {S : Scope P} {T : ℋ (Trip S)} {x y : ℋ Base}

/-- A point of a (varying) trip in its regular launch tube. -/
structure Wide (T : ℋ (Trip S)) (y : ℋ Base) : Prop where
  safe : Ev T.Safe
  wide : Ev (y ∈ T.wide)

/-- A core point, seen at radius δ: either low, or tail with comparable radius. -/
structure Tip (T : ℋ (Trip S)) (y : ℋ Base) (δ : ℋ ℝ) : Prop where
  safe : Ev T.Safe
  core : Ev (y ∈ T.core)
  size : Size δ
  similar : Ev (y ∈ T.tail) → Similar (P.rad y.2) δ

lemma size_tail (hy : Ev (y ∈ T.tail)) : Size (P.rad y.2) :=
  hy.mono fun h => S.sound.pos (Trip.tail_mem h)

lemma tip_tail (h : Ev T.Safe) (hy : Ev (y ∈ T.tail)) :
    Tip T y (P.rad y.2) :=
  ⟨h, hy.mono (fun h => h.1), size_tail hy,
    fun _ => ⟨size_tail hy, size_tail hy, Dom.refl, Dom.refl⟩⟩

namespace Tip
variable (h : Tip T y δ)
include h

lemma cases : Ev (y.2 ∈ P.low) ∨ Ev (y ∈ T.tail) := by
  refine Ev.or_iff.mp (h.core.mono fun hy => ?_)
  exact or_iff_not_imp_left.mpr fun hn => ⟨hy, hn⟩

lemma wide : Wide T y :=
  ⟨h.safe, by evt [h.safe, h.core] with hs hy; exact hs.sub hy⟩

lemma atPt : Ev (T.A.At y) := by
  evt [h.safe, h.core] with hs hy
  exact hs.paths.atPt hy

lemma budget : Ev ((T.a, T.A.endpt y) ∈ S.K) := by
  evt [h.safe, h.core] with hs hy
  exact hs.act hy.1

lemma arc {t : ℋ ℝ} (ht : Ev (t ∈ span y)) : Tip T (T.A.arc y t) δ := by
  refine ⟨h.safe, ?_, h.size, ?_⟩
  · evt [h.safe, h.core, ht] with hs hy ht
    exact hs.paths.sub hy ht
  intro hw
  have hy : Ev (y ∈ T.tail) := by
    evt [h.safe, h.core, ht, hw] with hs hy ht hw
    exact ⟨hy, fun hl => hw.2 (hs.arc_low hy hl ht)⟩
  have r := h.similar hy
  have p := size_tail hw
  let C := 1+S.C/S.c
  have b : Ev (‖P.rad y.2‖ ≤ C * |P.rad (T.A.arc y t).2| ∧
      ‖P.rad (T.A.arc y t).2‖ ≤ C * |P.rad y.2|) := by
    evt [h.safe, ht, hy, hw, r.src.pos, p.pos] with hs ht hy hw e f
    simp only [Real.norm_eq_abs, abs_of_pos e, abs_of_pos f]
    exact hs.compare hy ht hw

  obtain ⟨l, u⟩ := Ev.and_iff.mp b
  exact ⟨p, h.size, (Dom.of_const u).trans r.le, r.ge.trans (Dom.of_const l)⟩

end Tip

/-- A tail Tip with an associated final-segment length d. -/
structure Last (T : ℋ (Trip S)) (y : ℋ Base) (δ d : ℋ ℝ) : Prop extends Tip T y δ where
  tail : Ev (y ∈ T.tail)
  cut : Ev (T.Cut y d)

variable {d r : ℋ ℝ}

lemma Tip.last (h : Tip T y δ) (hy : Ev (y ∈ T.tail)) : ∃ d : ℋ ℝ, Last T y δ d := by
  have e : Ev (∃ d, T.Cut y d) := by
    evt [h.safe, hy] with hs hy
    exact hs.cut hy
  obtain ⟨d, hd⟩ := Ev.exists_iff.mp e
  exact ⟨d, h, hy, hd⟩

namespace Last
variable (h : Last T y δ d)
include h

lemma short : ordinary.Dom d δ := by
  refine Dom.trans ?_ (h.similar h.tail).le
  refine Dom.of_const (C := S.c⁻¹) ?_
  evt [h.cut, (size_tail h.tail).pos] with hc hp
  rw [Real.norm_of_nonneg hc.pos.le, abs_of_pos hp, ← div_eq_inv_mul]
  exact hc.short

lemma time (hr : Ev (r ∈ unitI)) : Ev (clock d y r ∈ span y) := by
  evt [h.cut, hr] with hc hr
  exact hc.time hr

end Last

/-! ## Compact budget and metric estimates -/

variable {a : ℋ Plane} {w : ℋ W} {v : Plane × W} {g : Metric}

/-- Compact-budget limit point. -/
structure Mark (S : Scope P) (a : ℋ Plane) (w : ℋ W) (v : Plane × W) : Prop where
  mem : v ∈ S.K
  ca : Cv a v.1
  cw : Cv w v.2

lemma mark (h : Ev ((a, w) ∈ S.K)) : ∃ v, Mark S a w v := by
  obtain ⟨v, hv, cv⟩ := exists_cv_mem S.compact h
  exact ⟨v, hv, cv.fst_nhds, cv.snd_nhds⟩

namespace Mark
variable (M : Mark S a w v)
include M

lemma cy : Cv w.1 v.2.1 := M.cw.fst_nhds
lemma cx : Cv w.1.2 v.2.1.2 := M.cy.snd_nhds
lemma cq : Cv w.2 v.2.2 := M.cw.snd_nhds
lemma cs : Cv a.1 v.1.1 := M.ca.fst_nhds
lemma ca₂ : Cv a.2 v.1.2 := M.ca.snd_nhds
lemma cp : Cv a.p v.1.p := M.ca.post (Plane.cont (S.nonzero M.mem))
lemma flies : Flies P.g v.2 := (S.actual M.mem).flies
lemma reg : Flies P.h v.2 := (S.regular M.mem).flies
lemma clean : TemporalAt ⊤ P.h v.2.1.2 := S.sound.reg _ (S.mem M.mem)

lemma ct (h : Flies g v.2) : Cv (turn g w) (turn g v.2) :=
  M.cw.post (turn_reg (label_reg h)).continuousAt

lemma label : ordinary.Sym ⊤ (label P.h) w 1 1 :=
  (CvJet.fixed (S.smooth M.mem) M.cw).sym

lemma smooth_r : CAt ⊤ S.r (turn P.h v.2) :=
  (S.regular M.mem).reg_of le_top (S.smooth M.mem)

lemma rod_cv (h : Flies g v.2) :
    Cv (a.1, g w.1.2, w.2) (v.1.1, g v.2.1.2, v.2.2) :=
  M.cs.prodMk_nhds ((M.cx.post (flies_temp h).smooth.continuousAt).prodMk_nhds M.cq)

lemma id : ordinary.Sym ⊤ (fun u => u) w 1 1 :=
  (CvJet.id M.cw).sym

lemma base : ordinary.Sym ⊤ (fun y => y) w.1 1 1 :=
  (CvJet.id M.cy).sym
end Mark

namespace Tip
variable (h : Tip T y δ)
include h

lemma mark : ∃ v, Mark S T.a (T.A.endpt y) v := Track.mark h.budget

lemma wet : Ev (y.2 ∈ P.wet) := h.core.mono fun hy => hy.2

lemma metric :
    ordinary.Twin ⊤ P.g P.h y.2 (P.cost δ) (δ ^ P.m) := by
  obtain ⟨v, M⟩ := h.mark
  have r := (CvJet.fixed M.clean.smooth M.cx).sym.cost (h.size.high S.sound)
  refine Twin.of_gap ?_ r (h.size.small (zero_le_one.trans S.sound.depth))
  rcases h.cases with hl|ht
  · refine Sym.zero.congr ?_
    evt [hl]
    exact (S.sound.open_low.eventually_mem hl).mono fun _ hz => sub_eq_zero.mpr (S.sound.eq hz)
  · have s := h.similar ht
    exact ((S.sound.gap _ (ht.mono fun hy => Trip.tail_mem hy)).cost
      (fun _ => s.power _)).mono (s.power _)

lemma metric_der :
    ordinary.Twin ⊤ (fderiv ℝ P.g) (fderiv ℝ P.h) y.2 (P.cost δ) (δ ^ (P.m - 1)) := by
  obtain ⟨v, M⟩ := h.mark
  have c : CAt ⊤ (fderiv ℝ P.h) v.2.1.2 := M.clean.smooth.fderiv_right (by simp)
  have r := (CvJet.fixed c M.cx).sym.cost (h.size.high S.sound)
  refine Twin.of_gap ?_ r (h.size.small (sub_nonneg.mpr S.sound.depth))
  refine (h.metric.sub_sym.drift.fderiv_bound le_top (h.size.der_cost S.sound _)).congr ?_
  evt [h.wet] with hy
  filter_upwards [S.sound.open_wet.eventually_mem hy] with z hz
  exact (fderiv_sub ((S.sound.smooth _ hz).differentiableAt (by simp))
    ((S.sound.reg _ hz.1).smooth.differentiableAt (by simp))).symm

end Tip

abbrev Args := Mat 4 × ℝ × X 3 × (X 4 →L[ℝ] Mat 4) × (X 4 →L[ℝ] ℝ)
def engine (z : Args) : W :=
  W.of 0 1 (Ray.rhsJet z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)

def input (g : Metric) (w : W) : Args :=
  (g w.1.2, 0, w.2, fderiv ℝ g w.1.2, 0)

lemma engine_reg {w : W} (h : Flies g w) : CAt ⊤ engine (input g w) :=
  ofL.contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk (contDiffAt_const.prodMk
    (Ray.rhsJet_reg (flies_temp h).temporal (flies_rad h) _ _)))

lemma Mark.input_cv (M : Mark S a w v) (h : Flies g v.2) :
    Cv (input g w) (input g v.2) := by
  have c := (flies_temp h).smooth
  exact (M.cx.post c.continuousAt).prodMk_nhds (cv_const.prodMk_nhds (M.cq.prodMk_nhds
    ((M.cx.post (c.continuousAt_fderiv (by norm_num))).prodMk_nhds cv_const)))

lemma Mark.field_eq (M : Mark S a w v) (h : Flies g v.2) :
    Ev (field g =ᶠ[𝓝 w] fun u => engine (input g u)) := by
  evt [M.cw.ev (flies_near h)] with hw
  filter_upwards [flies_near hw] with u hu
  rw [field, hu.start.rhs_eq, u.ev, fderiv_zero]
  rfl

lemma Tip.field (h : Tip T y δ) :
    ordinary.Twin ⊤ (field P.g) (field P.h) (T.A.endpt y) (P.prices δ) (δ ^ (P.m - 1)) := by
  obtain ⟨v, M⟩ := h.mark
  have id := M.id.cost (h.size.prices S.sound)
  have f : ordinary.Fits ⊤ (fun w => w.1.2) (T.A.endpt y) (P.prices δ) (P.cost δ) :=
    Fits.id.fst.snd
  have m := h.metric.mono (h.size.power (sub_le_self _ zero_le_one))
  have i : ordinary.Twin ⊤ (input P.g) (input P.h) (T.A.endpt y) (P.prices δ) (δ ^ (P.m - 1)) :=
    (m.comp f).prodMk ((Twin.fixed 0).prodMk ((Twin.same id.snd).prodMk
      ((h.metric_der.comp f).prodMk (Twin.fixed 0))))
  exact (i.map (M.input_cv M.flies) (M.input_cv M.reg)
    (engine_reg M.flies) (engine_reg M.reg)).congr (M.field_eq M.flies) (M.field_eq M.reg)

/-! ## Last-segment bounds -/

namespace Last
variable (h : Last T y δ d)
include h

lemma slide_pt (hr : Ev (r ∈ unitI)) :
    Ev (slide P.g d (T.A.endpt y, r) = T.A.endpt (T.A.arc y (clock d y r))) := by
  evt [h.safe, h.core, h.cut, hr] with hs hy hc hr
  exact hs.slide_eq hy hc hr

lemma mark_slide (hr : Ev (r ∈ unitI)) :
    ∃ v, Mark S T.a (slide P.g d (T.A.endpt y, r)) v := by
  apply Track.mark
  evt [h.safe, h.core, h.cut, hr] with hs hy hc hr
  exact hs.slide_mem hy hc hr

/-- Motion on a last segment, varying the endpoint in full phase space,
respects the box costs. -/
lemma fit (hr : Ev (r ∈ unitI)) :
    ordinary.Fits ⊤ (slide P.g d) (T.A.endpt y, r) (joint (P.prices δ)) (P.prices δ) := by
  refine autonomous (v := fun w => d • field P.g w) (h.size.price_ne S.sound)
    (Ev.all fun _ => slide_one) ?_ ?_ hr
  · intro t ht
    refine ⟨.of_ev ?_, ?_⟩
    · evt [h.safe, h.core, h.cut, ht] with hs hy hc ht
      exact hs.slide_smooth hy hc ht
    · evt [h.safe, h.core, h.cut, ht] with hs hy hc ht
      exact (runs_near (hs.runs hy hc ht)).mono fun _ hp => slide_der hp
  · intro t ht
    obtain ⟨v, M⟩ := h.mark_slide ht
    have s := (h.arc (h.time ht)).field.left
    evrw [← h.slide_pt ht] at s
    constructor
    · have D := (M.cw.post ((field_reg M.flies).continuousAt_fderiv (by simp))).dom
      have p := (h.short.trans h.size.bound).smul D
      simp only [one_mul] at p
      refine p.congr ?_
      evt [s.uc.diff le_top] with sd
      exact (fderiv_const_smul sd d).symm
    · intro i
      refine ((Sym.const h.short).smul s).mono ?_
      simpa using h.size.width S.sound i

lemma damage :
    Along ordinary (P.damage d) (T.A.endpt y) (P.prices δ) (δ ^ P.m) := by
  intro r hr
  have f := h.fit hr
  obtain ⟨v, M⟩ := h.mark_slide hr
  have D := (M.label.drift.fderiv_one (l := ⊤) le_top).cost
    (h.size.prices S.sound)
  have z := (h.arc (h.time hr)).field.sub_sym
  evrw [← h.slide_pt hr] at z
  refine ((Sym.const h.short.neg).smul (f.postSym (D.eval z))).mono ?_
  refine Dom.refl.congr_right ?_
  evt [h.size.pos] with hp
  rw [one_mul, Real.rpow_sub_one hp.ne']
  exact mul_div_cancel₀ _ hp.ne'

/-- Comparison of launch label maps gains one power over the mismatch
in the vector field — compare along an actual short trajectory. -/
lemma label_gap :
    ordinary.Sym ⊤ (label P.g - label P.h) (T.A.endpt y) (P.prices δ) (δ ^ P.m) := by
  have e (d : ℝ) : label P.g - label P.h = fun w => P.mismatch d (w, 1) := by
    funext w; rw [Patch.mismatch, slide_one]; rfl
  refine (primitive (f := P.mismatch d) h.damage ?_ ?_).congr (Ev.all (EventuallyEq.of_eq (e d)))
  · refine tube fun _ hr => ?_
    evt [h.safe, h.core, h.cut, hr] with hs hy hc hr
    exact hs.mismatch_der hy hc hr
  · refine Sym.zero.congr ?_
    evt [h.safe, h.core, h.cut] with hs hy hc
    exact hs.mismatch_zero hy hc
end Last

lemma Tip.labels (h : Tip T y δ) :
    ordinary.Twin ⊤ (label P.g) (label P.h) (T.A.endpt y) (P.prices δ) (δ ^ P.m) := by
  obtain ⟨v, M⟩ := h.mark
  refine Twin.of_gap ?_ (M.label.cost (h.size.prices S.sound))
    (h.size.small (zero_le_one.trans S.sound.depth))
  rcases h.cases with hl|ht
  · refine Sym.zero.congr ?_
    evt [h.safe, h.core, hl] with hs hy hl
    exact (seg_near (hs.seg_low hy hl) S.sound.open_low).mono
      fun _ hh => sub_eq_zero.mpr (S.sound.label_eq hh).symm
  · obtain ⟨_, e⟩ := h.last ht
    exact e.label_gap

/-! ## Shooting estimate -/

namespace Tip
variable (h : Tip T y δ)
include h

lemma aim : Ev (∀ᶠ z in 𝓝 y, turn P.g (T.A.endpt z) = (z, T.a.p)) := by
  evt [h.safe, h.core] with hs hy
  exact (hs.op.eventually_mem hy).mono fun _ hz => (hs.paths.atPt hz).turn

lemma turns :
    ordinary.Twin ⊤ (turn P.g) (turn P.h) (T.A.endpt y) (P.prices δ) (δ ^ P.m) := by
  obtain ⟨v, M⟩ := h.mark
  exact (Twin.same (M.id.fst.cost (h.size.prices S.sound))).prodMk
    (h.labels.clm (ContinuousLinearMap.snd ..))

/-- Fit of the actual lift from events to phase-space tuples. We have
already estimated `turn`, which replaces endpoint by initial momentum.
It fits identical costs on both sides; we know its composition with
this lift. Use symbol-scale inversion, with Jacobian determinant
bounded below by chart regularity in the compact budget. -/
lemma fit : ordinary.Fits ⊤ T.A.endpt y (P.costs δ) (P.prices δ) := by
  have f : ordinary.Fits ⊤ (turn P.g) (T.A.endpt y) (P.prices δ) (P.prices δ) :=
    Fits.id.fst.prodMk h.turns.left.snd.drift.fits_one
  refine f.undo (.of_ev ?_) ((Fits.id.prodMk (Fits.const T.a.p)).congr h.aim) ?_
  · evt [h.safe, h.core] with hs hy
    have e := hs.paths.atPt hy
    have q := e.hit.reg_of le_top (label_smooth (hs.seg hy) S.sound.smooth)
    rw [e.turn] at q
    exact contDiffAt_id.prodMk (q.comp y (contDiffAt_id.prodMk contDiffAt_const))
  intro hk z s
  -- Invert the Jacobian on the weighted boxes using a volume lower bound:
  -- costs are the same before and after; regularity of each limit chart suffices.
  refine Box.of_det (eventually_all.mpr (h.size.price_ne S.sound)) (f.fderiv_axis hk) ?_
  obtain ⟨v, M⟩ := h.mark
  have c := M.cw.post ((turn_reg (label_reg M.flies)).continuousAt_fderiv (by simp))
  have d := c.post ContinuousLinearMap.continuous_det.continuousAt
  have n : (fderiv ℝ (turn P.g) v.2).toLinearMap.det ≠ 0 :=
    fun hd => LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd (LinearMap.ker_eq_bot.mpr (S.actual M.mem).inj)
  exact ((d.lower_dom n).mul_right _).congr (Ev.all (one_mul _))

end Tip

/-! ## Regular estimates on the wide tube -/

namespace Wide
variable (h : Wide T y)
include h

lemma budget : Ev ((T.a, T.B.endpt y) ∈ S.K) := by
  evt [h.safe, h.wide] with hs hy
  exact hs.reg hy

lemma mark : ∃ v, Mark S T.a (T.B.endpt y) v := Track.mark h.budget

lemma base : ordinary.Sym ⊤ (fun y => y) y 1 1 := by
  obtain ⟨_, M⟩ := h.mark; exact M.base

lemma turn_cv (M : Mark S T.a (T.B.endpt y) v) : Cv (y, T.a.p) (turn P.h v.2) := by
  refine (M.ct M.reg).congr_ev ?_
  evt [h.safe, h.wide] with hs hy
  exact (hs.ext.atPt hy).turn

lemma endpt : ordinary.Sym ⊤ T.B.endpt y 1 1 := by
  obtain ⟨v, M⟩ := h.mark
  exact h.base.prodMk (post (h.base.prodMk (Sym.const M.cp.dom)) (h.turn_cv M) M.smooth_r)

lemma launch : ordinary.Sym ⊤ T.B.launch y 1 1 := by
  obtain ⟨v, M⟩ := h.mark
  exact (h.base.fst.prodMk (post h.endpt M.cw (S.smooth M.mem))).clm eventL

lemma phase : ordinary.Sym ⊤ T.B.phase y 1 1 := by
  obtain ⟨_, M⟩ := h.mark
  exact ((Sym.const M.ca₂.dom).twin.bilinear h.launch.twin (dotCLM _)).left

lemma b : ordinary.Sym ⊤ T.B.b y 1 1 := by
  obtain ⟨_, M⟩ := h.mark
  have m := post h.base.snd M.cx M.clean.smooth
  exact post ((Sym.const M.cs.dom).prodMk (m.prodMk h.endpt.snd))
    (M.rod_cv M.reg) (rod_reg (flies_temp M.reg).temporal (flies_rad M.reg))

end Wide

def Shot.rate (A : Shot) (y : Base) := (A.b y 0)⁻¹

lemma Mark.rate (M : Mark S a w v) (k : Flies g v.2) {u : ℋ (Base → X 4)}
    {c : ℋ (I → ℝ)} (h : ordinary.Sym ⊤ u y c 1) (e : Ev (u y = bat g a w)) :
    ordinary.Sym ⊤ (fun z => (u z 0)⁻¹) y c 1 := by
  have c₁ := Cv.post (M.ca.prodMk_nhds M.cw) (bat_reg (v := v) k).continuousAt
  have c₂ := c₁.congr_ev (e.mono fun he => he.symm)
  exact post (h.apply 0) (c₂.post (continuous_apply 0).continuousAt)
    (contDiffAt_id.inv (bat_ne k (S.nonzero M.mem)))

lemma Wide.rate (h : Wide T y) : ordinary.Sym ⊤ T.B.rate y 1 1 := by
  obtain ⟨_, M⟩ := h.mark
  exact M.rate M.reg h.b (Ev.all rfl)

namespace Tip
variable (h : Tip T y δ)
include h

lemma base : ordinary.Sym ⊤ (fun z => z) y (P.costs δ) 1 :=
  h.wide.base.cost (h.size.costs S.sound)

/-- Compare actual and regular lifts by applying the regular inverse at
two points related by the label estimate. -/
lemma mom :
    ordinary.Twin ⊤ (fun z => (T.A.endpt z).2) (fun z => (T.B.endpt z).2)
      y (P.costs δ) (δ ^ P.m) := by
  obtain ⟨v, M⟩ := h.mark
  obtain ⟨n, N⟩ := h.wide.mark
  have a := (h.turns.comp h.fit).flip
  have b : ordinary.Twin ⊤ (fun z => turn P.h (T.A.endpt z)) (fun z => (z, T.a.p))
      y (P.costs δ) (δ ^ P.m) :=
    a.congr (Ev.all EventuallyEq.rfl) (h.aim.mono fun f => f.mono fun _ e => e.symm)
  have p := b.map (M.ct M.reg) (h.wide.turn_cv N) M.smooth_r N.smooth_r
  refine p.congr ?_ (Ev.all EventuallyEq.rfl)
  evt [h.atPt, h.budget] with he hm
  exact (he.reg.continuousAt.eventually (S.regular hm).left).mono fun _ e => e.symm

lemma endpt : ordinary.Twin ⊤ T.A.endpt T.B.endpt y (P.costs δ) (δ ^ P.m) :=
  (Twin.same h.base).prodMk h.mom

lemma launch : ordinary.Twin ⊤ T.A.launch T.B.launch y (P.costs δ) (δ ^ P.m) := by
  obtain ⟨_, M⟩ := h.mark
  obtain ⟨_, N⟩ := h.wide.mark
  have p := (h.labels.comp h.fit).trans
    (h.endpt.map M.cw N.cw (S.smooth M.mem) (S.smooth N.mem))
  exact ((Twin.same h.base.fst).prodMk p).clm eventL

lemma phase_gap :
    ordinary.Sym ⊤ (T.A.phase - T.B.phase) y (P.costs δ) (δ ^ P.m) := by
  obtain ⟨_, M⟩ := h.mark
  exact ((Twin.same (Sym.const M.ca₂.dom)).bilinear h.launch (dotCLM _)).sub_sym

lemma b : ordinary.Twin ⊤ T.A.b T.B.b y (P.costs δ) (δ ^ P.m) := by
  obtain ⟨_, M⟩ := h.mark
  obtain ⟨_, N⟩ := h.wide.mark
  have f : ordinary.Fits ⊤ Prod.snd y (P.costs δ) (P.cost δ) := Fits.id.snd
  exact ((Twin.same (Sym.const M.cs.dom)).prodMk ((h.metric.comp f).prodMk h.mom)).map
    (M.rod_cv M.flies) (N.rod_cv N.reg)
    (rod_reg (flies_temp M.flies).temporal (flies_rad M.flies))
    (rod_reg (flies_temp N.reg).temporal (flies_rad N.reg))

lemma rate : ordinary.Sym ⊤ T.A.rate y (P.costs δ) 1 := by
  obtain ⟨_, M⟩ := h.mark
  exact M.rate M.flies h.b.left (Ev.all rfl)

end Tip

/-! ## Operating the final segment or full arc -/

def length (y : Base) := tm y - y.1
/-- Arc with elapsed length `l y`: use for either short or full runs. -/
def run (A : Shot) (l : Base → ℝ) (p : Base × ℝ) := A.arc p.1 (clock (l p.1) p.1 p.2)

@[simp] lemma run_one (A : Shot) (l : Base → ℝ) (y : Base) :
    run A l (y, 1) = y := by simp [run]

lemma run_zero (A : Shot) (y : Base) :
    run A length (y, 0) = start (A.launch y) := by
  rw [run, clock_zero, length, sub_sub_cancel, Shot.arc_start]

lemma Last.run (h : Last T y δ d) (hr : Ev (r ∈ unitI)) :
    ordinary.Fits ⊤ (run T.A (fun _ => d)) (y, r) (joint (P.costs δ)) (P.costs δ) := by
  have f : ordinary.Fits ⊤ (fun p => (T.A.endpt p.1, p.2)) (y, r)
      (joint (P.costs δ)) (joint (P.prices δ)) :=
    (h.toTip.fit.comp (x := (y, r)) (f := Prod.fst) Fits.id.fst).prodMk Fits.id.snd
  exact ((h.fit hr).comp (f := fun p => (T.A.endpt p.1, p.2)) (x := (y, r)) f).fst

lemma full_time (y : Base) {r : ℝ} (hr : r ∈ unitI) :
    clock (length y) y r ∈ span y := by
  have h := (convex_uIcc (tm y) y.1) left_mem_uIcc right_mem_uIcc
    hr.1 (sub_nonneg.mpr hr.2) (add_sub_cancel ..)
  rw [show clock (length y) y r = r * tm y + (1-r) * y.1 from by unfold clock length; ring]
  exact h

lemma length_ca (y : Base) : CAt ⊤ length y :=
  ((contDiffAt_pi.mp contDiffAt_snd) 0).sub contDiffAt_fst

lemma Wide.len (h : Wide T y) : ordinary.Sym ⊤ length y 1 1 := by
  obtain ⟨_, M⟩ := h.mark
  exact (CvJet.fixed (length_ca _) M.cy).sym

lemma Wide.run (h : Wide T y) (hr : Ev (r ∈ unitI)) :
    ordinary.Fits ⊤ (run T.B length) (y, r) (joint 1) 1 := by
  obtain ⟨v, M⟩ := h.mark
  obtain ⟨s, hs, cr⟩ := exists_cv_mem isCompact_Icc hr
  let f := fun p : W × ℝ => (p.1, clock (length p.1.1) p.1.1 p.2)
  have hf : CAt ⊤ f (v.2, s) :=
    contDiffAt_fst.prodMk (((W.ca _ _).comp _ contDiffAt_fst).fst.add
      ((contDiffAt_snd.sub contDiffAt_const).mul ((length_ca _).comp _ contDiffAt_fst.fst)))
  have k := step_smooth (S.segment M.mem) (fun _ hx => (S.sound.reg _ hx).smooth)
    (full_time _ hs)
  have j := k.comp (v.2, s) (f := f) hf
  have m : ordinary.Sym ⊤ (fun p => (T.B.endpt p.1, p.2)) (y, r) (joint 1) 1 :=
    (Fits.id.fst.postSym h.endpt).prodMk (Fits.postSym (v := id) Fits.id.snd (CvJet.id cr).sym)
  exact (post m (M.cw.prodMk_nhds cr) j).fst.drift.fits_one

end Width

/-! ## Ordinary transport along the launch arcs -/

open Ode

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Weight (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := Base → E →L[ℝ] E

namespace Shot

def matrix (A : Shot) (h : Weight E) (y : Base) := -(A.rate y • h y)

/-- Solve the affine ODE along the launch line. -/
def carry (A : Shot) (h : Weight E) (f : Base → E) (a : X 4 → E) (y : Base) :=
  let x := A.launch y
  flow (fun t u => A.matrix h (A.line x t) u + A.rate (A.line x t) • f (A.line x t))
    y.1 (tm y) (a x)

lemma data (A : Shot) (h : Weight E) (f : Base → E) (a : X 4 → E) :
    A.carry h f a ∘ start = a := by
  funext x
  rw [Function.comp_apply, carry, launch_start, show tm (start x) = (start x).1 from rfl,
    flow_self]

/-- Transport equation in weak regularity: only differentiate along
the endpoint arc (holding that endpoint fixed). -/
def Drives (A : Shot) (D : Set Base) (u : Base → E) (h : Weight E) (f : Base → E) : Prop :=
  ∀ y ∈ D, HasDerivAt (fun t => u (A.arc y t))
    (A.rate y • (f y - h y (u y))) (tm y)

variable {A : Shot} {D : Set Base}
  {h : Weight E} {u f : Base → E} {a : X 4 → E} {y : Base} {t : ℝ}

namespace Paths

variable (p : A.Paths D)
include p

lemma denominator (hy : y ∈ D) : A.b y 0 ≠ 0 := bat_ne (p.atPt hy).flies (p.atPt hy).nz

lemma rate_reg : COn 0 A.rate D := by
  intro y hy
  have atY := p.atPt hy
  have b : CAt 0 A.b y :=
    (bat_reg (v := (A.a, A.endpt y)) atY.flies).comp y (f := fun z => (A.a, A.endpt z))
      (contDiffAt_const.prodMk (atY.reg.of_le (by simp)))
  exact (contDiffAt_pi.mp b 0).inv (p.denominator hy)

lemma matrix_reg (c : COn 0 h D) : COn 0 (A.matrix h) D :=
  fun _ hy => ((p.rate_reg _ hy).smul (c _ hy)).neg

lemma arc_reg (hy : y ∈ D) (ht : t ∈ span y) : CAt 0 (A.arc y) t := by
  have c := step_reg_of ((p.atPt hy).flies.mono ht).reg
  exact (c.fst.comp t (f := fun t => (A.endpt y, t))
    (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)

lemma arc_line (hy : y ∈ D) (ht : t ∈ span y) :
    A.arc y =ᶠ[𝓝 t] A.line (A.launch y) :=
  (Ray.isOpen_flows.eventually_mem ((p.atPt hy).flies.mono ht)).mono
    fun _ hr => (p.atPt hy).arc_line hr

lemma via_line {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : Base → F}
    (k : COn 0 v D) (hy : y ∈ D) :
    COn 0 (v ∘ A.line (A.launch y)) (uIcc y.1 (tm y)) := by
  rw [uIcc_comm]
  intro t ht
  have c := (k _ (p.sub hy ht)).comp t (p.arc_reg hy ht)
  exact c.congr_of_eventuallyEq ((p.arc_line hy ht).symm.fun_comp v)

lemma carry [CompleteSpace E] (hh : COn 0 h D) (hf : COn 0 f D) :
    A.Drives D (A.carry h f a) h f := by
  intro y hy
  have k := p.via_line (p.matrix_reg hh) hy
  have cf : COn 0 (fun z => A.rate z • f z) D :=
    fun _ hz => (p.rate_reg _ hz).smul (hf _ hz)
  have d := (Coeff.flows_affine k (p.via_line cf hy) (a (A.launch y))).hasDerivAt
  dsimp only [Function.comp_apply] at d
  rw [(p.atPt hy).line_eq] at d
  rw [smul_sub, sub_eq_neg_add]
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [p.same hy left_mem_uIcc] with t ht
  rw [Shot.carry, ht, arc_tm, arc_s]

lemma spans (d : A.Drives D u h f) (hy : y ∈ D) (ht : t ∈ span y) :
    HasDerivAt (fun r => u (A.arc y r)) (A.rate (A.arc y t) •
      (f (A.arc y t) - h (A.arc y t) (u (A.arc y t)))) t := by
  have b := d _ (p.sub hy ht)
  rw [arc_tm] at b
  refine b.congr_of_eventuallyEq ?_
  have m := (p.atPt hy).flies.mono ht
  filter_upwards [Ray.isOpen_flows.eventually_mem m] with r hr
  rw [arc, arc, p.step hy ht, step_step m hr]

/-- If forcing vanishes along a path. -/
lemma zero [CompleteSpace E] (hh : COn 0 h D) (d : A.Drives D u h f)
    (hy : y ∈ D) (hf : ∀ t ∈ span y, f (A.arc y t) = 0)
    (z : u (start (A.launch y)) = 0) : u y = 0 := by
  have k : Coeff (A.matrix h ∘ A.arc y) (tm y) y.1 :=
    fun _ ht => (p.matrix_reg hh _ (p.sub hy ht)).comp _ (p.arc_reg hy ht)
  have e := k.symm.eq_prop_apply (f := fun t => u (A.arc y t))
  rw [uIcc_comm, arc_start, z, map_zero, arc_now] at e
  refine e fun t ht => ?_
  have b := p.spans d hy ht
  rw [hf _ ht, zero_sub, smul_neg] at b
  exact b.hasDerivWithinAt

/-- Parametrized ODE along an endpoint curve near that endpoint. -/
lemma arc_pde {v : Base → E} (hy : y ∈ D) (dv : DifferentiableAt ℝ v y) :
    HasDerivAt (fun t => v (A.arc y t))
      (A.rate y • fderiv ℝ v y (0, A.b y)) (tm y) := by
  have k := (p.atPt hy).flies
  have m : Moves A.g (A.endpt y) (tm y) := k.start.flows
  have dv' := dv.hasFDerivAt
  conv at dv' => rhs; rw [← arc_now A (y := y)]
  have d := dv'.comp_hasDerivAt _ (arc_der m)
  have pc : A.b y 0 • pace A.g (A.endpt y) = A.b y := pace_eq k
  have e : A.rate y • A.b y = pace A.g (A.endpt y) :=
    pc ▸ inv_smul_smul₀ (p.denominator hy) _
  have vct : Track.step A.g (A.endpt y) (tm y) = A.endpt y := step_self
  rw [vct] at d
  rw [← map_smul, Prod.smul_mk, smul_zero, e]
  exact d

lemma pde (d : A.Drives D u h f) (hy : y ∈ D) (du : DifferentiableAt ℝ u y) :
    fderiv ℝ u y (0, A.b y) = f y - h y (u y) :=
  smul_right_injective _ (inv_ne_zero (p.denominator hy))
    ((p.arc_pde hy du).unique (d _ hy))

lemma drift (d : A.Drives D u h f) (hy : y ∈ D) (du : DifferentiableAt ℝ u y) :
    Band.drift A.b h u y = f y := by
  have e := fderiv_eq_sum u y (0, A.b y)
  rw [p.pde d hy du, Fintype.sum_sum_type] at e
  have z (i : Unit) : Axes.coord (Sum.inl i) ((0:ℝ), A.b y) = 0 := rfl
  simp only [z, zero_smul, Finset.sum_const_zero, zero_add] at e
  exact (sub_eq_iff_eq_add.mp e).symm

end Paths
end Shot

/-- On substituting `v` (regular solution here) the defect in transport
along `A` splits into mismatch of forcing, zero-order mismatch, and
velocity mismatch. -/
def defect (A B : Shot) (h k : Weight E) (f g v : Base → E) (y : Base) :=
  (f y - g y) - (h y - k y) (v y) - fderiv ℝ v y (0, A.b y - B.b y)

lemma drives_sub {A B : Shot} {D R : Set Base} {u v f g : Base → E} {h k : Weight E}
    (p : A.Paths D) (q : B.Paths R) (s : D ⊆ R)
    (d : A.Drives D u h f) (b : B.Drives R v k g) (dv : COn 1 v R) :
    A.Drives D (u-v) h (defect A B h k f g v) := by
  intro y hy
  have r := (dv _ (s hy)).differentiableAt (by simp)
  have e : defect A B h k f g v y - h y ((u-v) y) =
      (f y - h y (u y)) - fderiv ℝ v y (0, A.b y) := by
    rw [defect, show ((0:ℝ), A.b y - B.b y) = (0, A.b y) - (0, B.b y) by simp,
      map_sub, q.pde b (s hy) r, sub_apply, Pi.sub_apply, map_sub]
    abel
  rw [e, smul_sub]
  exact (d _ hy).sub (p.arc_pde hy r)

lemma defect_zero {A B : Shot} {v f g : Base → E} {h k : Weight E} {y : Base}
    (e : A.b y = B.b y) (l : h y = k y) (r : f y = g y) :
    defect A B h k f g v y = 0 := by
  have z : ((0, A.b y - B.b y) : Base) = 0 := by rw [e, sub_self]; rfl
  rw [defect, z, l, r]; simp

/-! ## Transport estimate on the unit segment -/

section ODE
variable [CompleteSpace E] {L : ℋ (Base × ℝ → E →L[ℝ] E)}

private lemma factor {c : ℋ (I → ℝ)} {x : ℋ Base}
    (h : Along ordinary L x c 1) :
    Along ordinary (fun p => prop (fun r => L (p.1, r)) p.2 1) x c 1 := by
  let M : ℋ (Base → ℝ → E →L[ℝ] E) := fun z t => L (z, t)
  intro s hs
  have mem {r : ℋ ℝ} (hr : Ev (r ∈ uIcc s 1)) := within_unit hs (Ev.all one_unit) hr

  have pr := sym_prop_bounded (A := M) (Dom.refl.sub (bd_unit hs))
    (fun r hr => h r (mem hr)) (fun r hr => (h r (mem hr)).val)
  have f : ordinary.Fits ⊤ (fun p => (p.1, p.2, (1:ℝ))) (x, s)
      (joint c) (Sum.elim c 1) := by
    rw [← Sum.elim_one_one (α := Unit) (β := Unit)]
    exact Fits.id.fst.prodMk (Fits.id.snd.prodMk (Fits.const 1))
  exact f.postSym pr

variable {G : Gauge} {x : ℋ Base} {c : ℋ (I → ℝ)} {s : ℋ ℝ}

/-- Propagation of symbol bounds, by integrating factor. -/
lemma affine {v j : ℋ (Base × ℝ → E)}
    (h : Along ordinary L x c 1)
    (f : Along G j x c s)
    (d : Ev (∀ᶠ y in 𝓝 x, ∀ r ∈ unitI,
      HasDerivAt (fun t => v (y, t)) (L (y, r) (v (y, r)) + j (y, r)) r))
    (z : G.Sym ⊤ (fun y => v (y, 0)) x c s) :
    G.Sym ⊤ (fun y => v (y, 1)) x c s := by
  let F : ℋ (Base × ℝ → E →L[ℝ] E) := fun p => prop (fun r => L (p.1, r)) p.2 1
  have a : Along G F x c 1 := fun _ hr => (factor h _ hr).of_ordinary
  refine (primitive (f := fun p => F p (v p)) (j := fun p => F p (j p)) ?_ ?_ ?_).congr ?_
  · intro r hr
    simpa only [one_mul] using (a r hr).eval (f r hr)
  · evt [h.tube, d] with ht d
    filter_upwards [ht, d] with y hy dy
    intro r hr
    have k : Coeff (fun t => L (y, t)) 0 1 := hy
    have b := k.mono (span01.symm ▸ hr) right_mem_uIcc
    have g := b.hasDerivAt_left.clm_apply (dy r hr)
    simpa [← add_assoc, F] using g
  · have l := (Fits.id.prodMk (Fits.const 0)).postSym (m := ⊤) (a _ (Ev.all zero_unit))
    simpa only [one_mul] using l.eval z
  · exact Ev.all (Eventually.of_forall fun _ => by simp [F])

/-- Apply affine lemma on a run. The same costs are used at the endpoint
and along the segment. Its length has size d, so the source (of size σ)
only needs d σ ≲ s. -/
lemma endpoint {A : ℋ Shot} {D : ℋ (Set Base)} {l : ℋ (Base → ℝ)}
    {u f : ℋ (Base → E)} {h : ℋ (Weight E)} {d σ : ℋ ℝ}
    (p : Ev (A.Paths D)) (v : Ev (A.Drives D u h f))
    (near : Ev (∀ᶠ y in 𝓝 x, y ∈ D ∧ ∀ r ∈ unitI, clock (l y) y r ∈ span y))
    (len : ordinary.Sym ⊤ l x c d) (bd : ordinary.Dom d 1)
    (gain : G.Dom (d * σ) s)
    (along : ∀ r : ℋ ℝ, Ev (r ∈ unitI) →
      ordinary.Fits ⊤ (run A l) (x, r) (joint c) c ∧
      ordinary.Sym ⊤ A.rate (run A l (x, r)) c 1 ∧
      ordinary.Sym ⊤ h (run A l (x, r)) c 1 ∧
      G.Sym ⊤ f (run A l (x, r)) c σ)
    (zero : G.Sym ⊤ (fun y => u (run A l (y, 0))) x c s) :
    G.Sym ⊤ u x c s := by
  let a : ℋ (Base × ℝ → ℝ) := fun q => l q.1 * A.rate (run A l q)
  have scale : Along ordinary a x c d := by
    intro r hr
    have b := along r hr
    have l' : ordinary.Sym ⊤ (fun q => l q.1) (x, r) (joint c) d := Fits.id.fst.postSym len
    simpa only [mul_one, a] using l'.mul (b.1.postSym b.2.1)
  have m : Along ordinary (fun q => -(a q • h (run A l q))) x c 1 := by
    intro r hr
    have b := along r hr
    simpa only [mul_one] using (((scale r hr).mono bd).smul (b.1.postSym b.2.2.1)).neg
  have g : Along G (fun q => a q • f (run A l q)) x c s := by
    intro r hr
    have b := along r hr
    have fit : G.Fits ⊤ (run A l) (x, r) (joint c) c :=
      Fits.of_scaled b.1.uc fun i => (b.1.scaled i).of_ordinary
    exact ((scale r hr).of_ordinary.smul (fit.postSym b.2.2.2)).mono gain
  refine (affine (v := fun q => u (run A l q)) m g ?_ zero).congr
    (Ev.all (Eventually.of_forall fun _ => by simp only [run_one]))
  evt [p, v, near]
  filter_upwards [near] with y hy
  intro r hr
  have e := (p.spans v hy.1 (hy.2 _ hr)).scomp r clock_der
  rw [← mul_smul, smul_sub, sub_eq_neg_add] at e
  exact e

end ODE

/-! ## The transport bands -/

variable {P : Patch} {S : Scope P} {T : ℋ (Trip S)} {cross : Bool}
variable {G : Gauge} {ε δ : ℋ ℝ} {n : ℝ} {y : ℋ Base}

/-- The band. Dry case uses unit radius and formally empty low region. -/
def way (T : ℋ (Trip S)) (cross : Bool) : Band :=
  { Trip.band T with low := if cross then Prod.snd ⁻¹' P.low else ∅ }

structure Way (T : ℋ (Trip S)) (cross : Bool) : Prop where
  safe : Ev T.Safe
  dry : cross = false → P.Dry
  wide : cross = false → Ev (T.wide = T.core)

lemma Way.one (s : Way T false) (hy : Ev (y ∈ T.core)) : Ev (P.rad y.2 = 1) := by
  evt [s.safe, hy] with hs hy
  exact (s.dry rfl).rad _ (hs.mem hy.1)

lemma way_cost (T : ℋ (Trip S)) (cross : Bool) [Cur] (y : Base) :
    (way T cross).costs y = P.costs (P.rad y.2) := by ext (_|_) <;> rfl

lemma low_false (T : ℋ (Trip S)) [Cur] : (way T false).low = ∅ := rfl
lemma tail_false (T : ℋ (Trip S)) [Cur] : (way T false).tail = T.core := by
  rw [Band.tail, low_false, sdiff_empty]; rfl

lemma Way.valid (s : Way T cross) : (way T cross).Valid := by
  refine ⟨s.safe.mono fun hs => hs.op, s.safe.mono fun hs => hs.ext.paths.op, ?_,
    s.safe.mono fun hs => hs.sub, ?_, S.sound.wt⟩
  · cases cross
    exact Ev.all isOpen_empty
    exact Ev.all (S.sound.open_low.preimage continuous_snd)
  · cases cross
    · evt [s.safe] with hs
      rw [tail_false]
      intro y hy
      change P.rad y.2 ∈ _
      rw [(s.dry rfl).rad _ (hs.mem hy.1)]
      exact ⟨zero_lt_one, le_rfl⟩
    · exact Ev.all fun _ hy => S.sound.pos (Trip.tail_mem hy)

def Full (T : ℋ (Trip S)) (G : Gauge) (ε : ℋ ℝ) (f : ℋ (Base → E)) : Prop :=
  ∀ y : ℋ Base, Ev (y ∈ T.wide) → G.Sym ⊤ f y 1 ε

/-- Internal version of Split with specified regular witness. -/
structure Blend (T : ℋ (Trip S)) (G : Gauge) (ε : ℋ ℝ) (n : ℝ)
    (f g : ℋ (Base → E)) : Prop where
  full : Full T G ε g
  eq : Ev (∀ y ∈ T.core, y.2 ∈ P.low → f y = g y)
  tail (y : ℋ Base) : Ev (y ∈ T.tail) →
    G.Sym ⊤ (f-g) y (P.costs (P.rad y.2)) (ε * P.rad y.2 ^ n)

variable {f g : ℋ (Base → E)}

lemma Blend.same (h : Full T G ε f) : Blend T G ε n f f :=
  ⟨h, Ev.all fun _ _ _ => rfl, fun _ _ => by simp only [sub_self]; exact Sym.zero⟩

lemma Blend.low (b : Blend T G ε n f g) (s : Ev T.Safe)
    (hy : Ev (y ∈ T.core)) (l : Ev (y.2 ∈ P.low)) :
    Ev ((f-g) =ᶠ[𝓝 y] 0) := by
  evt [b.eq, s, hy, l] with e s hy l
  filter_upwards [s.op.eventually_mem hy,
    continuousAt_snd.eventually (S.sound.open_low.eventually_mem l)] with z hz lz
  exact sub_eq_zero.mpr (e _ hz lz)

lemma Blend.split (b : Blend T G ε n f g) (s : Way T cross) :
    (way T cross).Split G ε n f := by
  refine ⟨g, b.full, ?_, ?_⟩
  · cases cross
    · evt []
      rw [low_false, inter_empty]; exact eqOn_empty _ _
    · exact b.eq.mono fun e _ h => e _ h.1 h.2
  · intro y hy
    cases cross
    · simp only [tail_false] at hy
      exact Sym.zero.congr (b.low s.safe hy (hy.mono fun h => (s.dry rfl).low h.2.1))
    · simp only [way_cost]
      exact b.tail y hy

/-- Take split data with a regular witness. In the dry case the formal
`tail` is everything, and the split estimate gives regular estimates
for `f` directly; take it as its own witness. -/
lemma Way.blend (s : Way T cross) (h : (way T cross).Split G ε n f) :
    ∃ g : ℋ (Base → E), Blend T G ε n f g := by
  obtain ⟨g, hg, eq, t⟩ := h
  cases cross
  · refine ⟨f, .same ?_⟩
    intro y hy
    have c : Ev (y ∈ T.core) := by
      evt [s.wide rfl, hy] with e hy; rwa [← e]
    have p := t y (by simpa only [tail_false])
    simp only [way_cost] at p
    change G.Sym ⊤ _ y (P.costs (P.rad y.2)) (ε * P.rad y.2 ^ n) at p
    evrw [s.one c] at p
    have one : P.costs 1 = 1 := by ext (_|_) <;> simp [Patch.costs, Patch.cost]
    simp only [one, Real.one_rpow, mul_one] at p
    exact recover p (hg y hy)
  · refine ⟨g, hg, eq.mono fun e _ hy hl => e ⟨hy, hl⟩, ?_⟩
    intro y hy
    have p := t y hy
    simp only [way_cost] at p
    exact p

lemma Full.at_tip (b : Full T G ε f) (h : Tip T y δ) :
    G.Sym ⊤ f y (P.costs δ) ε :=
  (b y h.wide.wide).cost fun i => (h.size.costs S.sound i).of_ordinary

lemma Blend.gap (b : Blend T G ε n f g) (h : Tip T y δ) :
    G.Sym ⊤ (f-g) y (P.costs δ) (ε * δ ^ n) := by
  rcases h.cases with hl|ht
  · exact Sym.zero.congr (b.low h.safe h.core hl)
  · have s := h.similar ht
    refine ((b.tail y ht).cost (fun i => (s.costs P i).of_ordinary)).mono ?_
    exact Dom.refl.mul_real (s.power n).of_ordinary

lemma Blend.reg (b : Blend T G ε n f g) (hn : 0 ≤ n) (h : Tip T y δ) :
    G.Sym ⊤ f y (P.costs δ) ε := by
  have d := (h.size.small hn).of_ordinary (G := G)
  have r : G.Dom (ε * δ ^ n) ε := by
    have l := (Dom.refl (a := ε)).mul_real d
    simpa only [mul_one] using l
  exact recover ((b.gap h).mono r) (b.full.at_tip h)

lemma Full.smooth (b : Full T G ε f) : Ev (COn 1 f T.wide) :=
  Ev.forall_imp.mpr fun y hy => (b y hy).uc.ev_one le_top

lemma Blend.smooth (b : Blend T G ε n f g) (hn : 0 ≤ n) (s : Ev T.Safe) :
    Ev (COn 1 f T.core) := by
  refine Ev.forall_imp.mpr fun y hy => ?_
  by_cases ht : Ev (y ∈ T.tail)
  · exact (b.reg hn (tip_tail s ht)).uc.ev_one le_top
  · have k : Tip T y 1 := ⟨s, hy, Ev.all ⟨zero_lt_one, le_rfl⟩, fun e => (ht e).elim⟩
    exact (b.reg hn k).uc.ev_one le_top

lemma Way.split_phase (s : Way T cross) (hn : n ≤ P.m) :
    (way T cross).Split ordinary 1 n T.A.phase := by
  refine Blend.split (g := T.B.phase) ⟨fun y hy => Wide.phase ⟨s.safe, hy⟩,
    s.safe.mono fun hs _ => hs.phase_eq, ?_⟩ s
  intro y hy
  simp only [one_mul]
  have h := tip_tail s.safe hy
  exact h.phase_gap.mono (h.size.power hn)

/-- After extending the launch data by zero. -/
structure Cargo (T : ℋ (Trip S)) (G : Gauge) (ε : ℋ ℝ) (a : ℋ (X 4 → E)) : Prop where
  sym (x : ℋ (X 4)) : G.Sym ⊤ a x 1 ε
  dark : Ev (EqOn a 0 T.Jᶜ)

lemma Way.extend (s : Way T cross) {a : ℋ (X 4 → E)} (h : (way T cross).Data G ε a)
    (ha : Ev (EqOn a 0 ((way T cross).diag ∩ start ⁻¹' T.dark))) :
    ∃ b : ℋ (X 4 → E), Cargo T G ε b ∧ Ev (EqOn b a (way T cross).diag) := by
  let b : ℋ (X 4 → E) := T.O.indicator a
  have d : Ev (EqOn b 0 T.Jᶜ) := by
    evt [ha, s.safe] with ha hs
    intro x hx
    by_cases xo : x ∈ T.O
    · have m := hs.diag.mpr xo
      exact (indicator_of_mem xo _).trans (ha ⟨m, m, (show T.A.launch (start x) ∈ T.Jᶜ by simpa)⟩)
    · exact indicator_of_notMem xo _

  refine ⟨b, ⟨?_, d⟩, s.safe.mono fun hs _ hx => indicator_of_mem (hs.diag.mp hx) _⟩
  intro x
  by_cases p : Ev (x ∈ T.O)
  · refine (h x ?_).congr ?_
    · evt [p, s.safe] with p hs; exact hs.diag.mpr p
    · evt [p, s.safe] with p hs
      exact (hs.tube.op.eventually_mem p).mono fun _ hz => indicator_of_mem hz _
  · refine Sym.zero.congr ?_
    evt [Ev.not_iff.mpr p, s.safe, d] with p hs d
    have m : x ∈ T.Jᶜ := fun hj => p (hs.live hj)
    exact (hs.compact.isClosed.isOpen_compl.eventually_mem m).mono fun _ hz => d hz

/-- Input transports with chosen regular extensions. -/
structure Load (T : ℋ (Trip S)) (G : Gauge) (ε : ℋ ℝ) (n : ℝ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : ℋ (X 4 → E)
  h : ℋ (Weight E)
  k : ℋ (Weight E)
  f : ℋ (Base → E)
  g : ℋ (Base → E)
  safe : Ev T.Safe
  cargo : Cargo T G ε a
  coef : Blend T ordinary 1 n h k
  src : Blend T G ε n f g
  nonneg : 0 ≤ n
  order : n ≤ P.m

namespace Load
variable (b : Load T G ε n E)

def u [Cur] := T.A.carry b.h b.f b.a
def v [Cur] := T.B.carry b.k b.g b.a
def j [Cur] := defect T.A T.B b.h b.k b.f b.g b.v

lemma h_reg : Ev (COn 0 b.h T.core) := by
  evt [b.coef.smooth b.nonneg b.safe] with hh
  exact fun _ hy => (hh _ hy).of_le (by simp)

variable [CompleteSpace E]

lemma drives : Ev (T.A.Drives T.core b.u b.h b.f) := by
  evt [b.safe, b.h_reg, b.src.smooth b.nonneg b.safe] with hs hh hf
  exact hs.paths.carry hh fun _ hy => (hf _ hy).of_le (by simp)

lemma drivesB : Ev (T.B.Drives T.wide b.v b.k b.g) := by
  evt [b.safe, b.coef.full.smooth, b.src.full.smooth] with hs hh hf
  exact hs.ext.paths.carry (fun _ hy => (hh _ hy).of_le (by simp))
    (fun _ hy => (hf _ hy).of_le (by simp))

/-- Regular comparison solution: unit-cost symbols run on full arcs. -/
lemma full : Full T G ε b.v := by
  intro y hy
  have w : Wide T y := ⟨b.safe, hy⟩
  refine endpoint (σ := ε) (b.safe.mono fun hs => hs.ext.paths) b.drivesB ?_
    w.len Dom.refl ?_ ?_ ?_
  · evt [b.safe, hy] with hs hy
    exact (hs.ext.paths.op.eventually_mem hy).mono fun _ hz => ⟨hz, fun _ hr => full_time _ hr⟩
  · simp only [one_mul]; exact Dom.refl
  · intro r hr
    have z : Ev (run T.B length (y, r) ∈ T.wide) := by
      evt [b.safe, hy, hr] with hs hy hr
      exact hs.ext.paths.sub hy (full_time y hr)
    exact ⟨w.run hr, Wide.rate ⟨b.safe, z⟩, b.coef.full _ z, b.src.full _ z⟩
  · refine (w.launch.of_ordinary.drift.fits_one.postSym (b.cargo.sym _)).congr ?_
    exact Ev.all (Eventually.of_forall fun y => by
      simp only [run_zero, v]
      exact congrFun (T.B.data ..) _)

lemma drives_sub : Ev (T.A.Drives T.core (b.u - b.v) b.h b.j) := by
  evt [b.safe, b.drives, b.drivesB, b.full.smooth] with hs d e dv
  exact Track.drives_sub hs.paths hs.ext.paths hs.sub d e dv

lemma low : Ev (∀ y ∈ T.core, y.2 ∈ P.low → b.u y = b.v y) := by
  evt [b.safe, b.h_reg, b.drives_sub, b.coef.eq, b.src.eq] with hs hh d he hj
  intro y hy l
  refine sub_eq_zero.mp (hs.paths.zero hh d hy ?_ ?_)
  · intro t ht
    have m := hs.paths.sub hy ht
    have n := hs.arc_low hy l ht
    exact defect_zero (hs.b_eq m n) (he _ m n) (hj _ m n)
  · simp only [u, v, Pi.sub_apply]
    exact sub_eq_zero.mpr ((congrFun (T.A.data b.h b.f b.a) _).trans (congrFun (T.B.data ..) _).symm)

/-- The defect of the regular solution: no loss in conormal exponent
compared to split forcing, since it is the *regular* solution that is differentiated. -/
lemma error (h : Tip T y δ) :
    G.Sym ⊤ b.j y (P.costs δ) (ε * δ ^ n) := by
  have f := b.src.gap h
  have g := (b.coef.gap h).of_ordinary.eval (b.full.at_tip h)
  simp only [one_mul] at g
  refine (f.sub (g.mono (Dom.refl.congr_right (Ev.all (mul_comm ..))))).sub ?_
  have dv := ((b.full _ h.wide.wide).drift.fderiv_one (l := ⊤) le_top).cost
    (fun i => (h.size.costs S.sound i).of_ordinary)
  exact dv.eval (Sym.zero.prodMk (h.b.sub_sym.mono (h.size.power b.order)).of_ordinary)

/-- Gain a power of δ for the solution: forcing is the defect and
the run starts in the low region, where we already have exact agreement. -/
lemma last {d : ℋ ℝ} (l : Last T y δ d) :
    G.Sym ⊤ (b.u - b.v) y (P.costs δ) (ε * δ ^ (n+1)) := by
  refine endpoint (σ := ε * δ ^ n) (b.safe.mono fun hs => hs.paths) b.drives_sub ?_
    (Sym.const l.short) l.size.bound ?_ ?_ ?_
  · evt [b.safe, l.core, l.cut] with hs hy hc
    exact (hs.near hy hc).mono fun _ h =>
      ⟨h.1, fun _ hr => clock_mem hc.pos.le h.2.1.le hr⟩
  · refine Dom.refl.congr_right (l.size.pos.mono fun hp => ?_)
    rw [Real.rpow_add hp, Real.rpow_one, ← mul_assoc ε, mul_comm δ]
  · intro r hr
    have k : Tip T (run T.A (fun _ => d) (y, r)) δ := l.arc (l.time hr)
    exact ⟨l.run hr, k.rate, b.coef.reg b.nonneg k, b.error k⟩
  · refine Sym.zero.congr ?_
    evt [b.safe, l.core, l.cut, b.low] with hs hy hc he
    filter_upwards [hs.near hy hc] with _ h
    exact sub_eq_zero.mpr (he _ (hs.paths.sub h.1 (clock_mem hc.pos.le h.2.1.le zero_unit)) h.2.2)

lemma result : Blend T G ε (n+1) b.u b.v := by
  refine ⟨b.full, b.low, fun y hy => ?_⟩
  obtain ⟨_, l⟩ := (tip_tail b.safe hy).last hy
  exact b.last l

lemma dark (f : Ev (EqOn b.f 0 (T.core ∩ T.dark))) :
    Ev (EqOn b.u 0 (T.core ∩ T.dark)) := by
  evt [f, b.safe, b.cargo.dark, b.drives, b.h_reg] with f hs e d hh
  rintro y ⟨hy, _, hn⟩
  change T.A.launch y ∈ T.Jᶜ at hn
  refine hs.paths.zero hh d hy ?_ ?_
  · intro t ht
    have m := hs.paths.sub hy ht
    exact f ⟨m, m, (show T.A.launch _ ∈ T.Jᶜ from (hs.paths.launch hy ht).symm ▸ hn)⟩
  · exact (congrFun (T.A.data ..) _).trans (e hn)

lemma drift {β : ℋ (Base → X 4)} (he : Ev (EqOn β T.A.b T.core)) :
    Ev (EqOn (Band.drift β b.h b.u) b.f T.core) := by
  have r := b.result.smooth (add_nonneg b.nonneg zero_le_one) b.safe
  evt [b.safe, b.drives, r, he] with hs d r he
  intro y hy
  rw [Band.drift, he hy]
  exact hs.paths.drift d hy ((r _ hy).differentiableAt (by simp))

end Load

/-- Split forcing and coefficient ⇒ split solution (gaining a power). -/
lemma Way.transport (s : Way T cross) {β : ℋ (Base → X 4)} {m : ℝ}
    (hn : 1 ≤ m) (hm : m - 1 ≤ P.m) (he : Ev (EqOn β T.A.b T.core)) :
    (way T cross).Transport G m β T.dark := by
  intro E _ _ _ ε h f a hh hf ha hz
  obtain ⟨k, hk⟩ := s.blend hh
  obtain ⟨g, hg⟩ := s.blend hf
  obtain ⟨p, hp, e⟩ := s.extend ha hz

  let b : Load T G ε (m-1) E := ⟨p, h, k, f, g, s.safe, hp, hk, hg, sub_nonneg.mpr hn, hm⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have r := b.result.split s
  rw [sub_add_cancel] at r
  refine ⟨b.u, r, b.drift he, ?_, b.dark⟩
  evt [e]
  exact fun _ hx => (congrFun (T.A.data ..) _).trans (e hx)

end Pinned.Track

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
