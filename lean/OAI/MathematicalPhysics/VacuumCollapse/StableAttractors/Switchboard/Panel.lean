module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Placement
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Net
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelSystem
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelTile
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCausal

/-!
# Testing station kernels

* Read and write tested vectors behave under tiling and echoes.
* Panels are continuous nets (with uniform exponential tails) on
  clean configurations. Guiding principle for the proof: a smooth
  lag kernel, multiplied by a gentle exponential `boost`, tends
  to zero in jets. Angular testing is continuous on jets.
* Grouping identities for panels, tiling and repeating arrays of
  taps with the station period.
Main results: `Base.panel_approaches`,
  `Base.index_change`, `Base.panel_grouped`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Accelerate FastAdditive

open Kernel

/-! ### Detector calculus -/

section angular
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth in a neighborhood, all orders simultaneously. -/
def Soft (f : E → F) (x : E) : Prop :=
  ∀ᶠ z in 𝓝 x, CAt ⊤ f z

namespace Soft

variable {x : E} {f : E → F}

lemma at' (h : Soft f x) : CAt ⊤ f x := h.self_of_nhds

lemma cont (h : Soft f x) : ContinuousAt f x := h.at'.continuousAt

lemma congr {g : E → F} (h : Soft f x) (he : g =ᶠ[𝓝 x] f) : Soft g x :=
  (h.and he.eventually_nhds).mono fun _ hz => hz.1.congr_of_eventuallyEq hz.2

lemma then' {g : F → G} (hf : Soft f x) (hg : Soft g (f x)) : Soft (g ∘ f) x :=
  (hf.and (hf.cont.eventually hg)).mono fun y hy => hy.2.comp y hy.1

lemma pair {g : E → G} (hf : Soft f x) (hg : Soft g x) :
    Soft (fun y => (f y, g y)) x :=
  (hf.and hg).mono fun _ hy => hy.1.prodMk hy.2

lemma always (hf : ∀ y, CAt ⊤ f y) : Soft f x := Eventually.of_forall hf

lemma id : Soft (fun y => y) x := always fun _ => contDiffAt_id

lemma const {y : F} : Soft (fun _ => y) x := always fun _ => contDiffAt_const

end Soft

lemma test_congr {f g : X 3 → F} {d : Detector} (h : f =ᶠ[𝓝 d.d] g) :
    d.test f = d.test g := by
  rw [Detector.test, Detector.test,
    (h.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]

lemma test_zero (d : Detector) : d.test (fun _ => (0:F)) = 0 := by
  rw [Detector.test, iteratedFDeriv_two_apply]
  simp

lemma test_map {d : Detector} {f : X 3 → F} (hf : CAt ⊤ f d.d) (L : F →L[ℝ] G) :
    d.test (L ∘ f) = L (d.test f) := by
  rw [Detector.test, L.iteratedFDeriv_comp_left (hf.lower (l := 2) le_top) le_rfl]
  rfl

lemma test_sub {d : Detector} {f g : X 3 → F} (hf : CAt ⊤ f d.d) (hg : CAt ⊤ g d.d) :
    d.test (f-g) = d.test f - d.test g := by
  rw [Detector.test, iteratedFDeriv_sub_apply (hf.lower le_top) (hg.lower le_top)]
  rfl

lemma test_cv {d : ℋ Detector} {d₀ : Detector} {f : ℋ (X 3 → F)} {f₀ : X 3 → F}
    (hd : Cv d d₀) (hf : CvJet ⊤ f d.d f₀ d₀.d) :
    Cv (d.test f) (d₀.test f₀) := by
  simp only [Detector.test, iteratedFDeriv_two_apply]
  exact (((hf.fderivJet (l := ⊤) le_top).fderiv_cv le_top).clm_apply
    hd.snd_nhds.fst_nhds).clm_apply hd.snd_nhds.snd_nhds

variable {ι : Type} [Axes E ι] [Fintype ι]
variable {f : ℋ (E × X 3 → F)} {f₀ : E × X 3 → F}

/-- Test in one set of variables under jet convergence. -/
lemma testing_jet {d : ℋ Detector} {d₀ : Detector} {x : ℋ E} {x₀ : E}
    (hd : Cv d d₀) (hx : Cv x x₀) (hf : CvJet ⊤ f (x, d.d) f₀ (x₀, d₀.d)) :
    CvJet ⊤ (fun y => d.test (fun v => f (y, v))) x
      (fun y => d₀.test (fun v => f₀ (y, v))) x₀ := by
  simp only [Detector.test, iteratedFDeriv_two_apply]
  have h := (hf.fderivR (l := ⊤) le_top).fderivR (l := ⊤) le_top
  have hi := (CvJet.id (k := ⊤) hx).prodMk (CvJet.const hd.fst_nhds)
  have mix := h.comp (f := fun y => (y, d.d)) (f₀ := fun y => (y, d₀.d)) hi
  exact (mix.eval (.const hd.snd_nhds.fst_nhds)).eval (.const hd.snd_nhds.snd_nhds)

include ι in
lemma testing_smooth {d : Detector} {x : E} (hf : CAt ⊤ f₀ (x, d.d)) :
    CAt ⊤ (fun y => d.test (fun v => f₀ (y, v))) x :=
  (testing_jet (d₀ := d) cv_const cv_const (.fixed hf cv_const)).reg

end angular

/-- Two-ended scalar angular test. -/
def sound (d e : Detector) (f : X 3 × X 3 → ℝ) : ℝ :=
  d.test fun u => e.test fun v => f (u, v)

section
variable {d e : Detector} {f g : X 3 × X 3 → ℝ}

lemma sound_congr (h : f =ᶠ[𝓝 (d.d, e.d)] g) :
    sound d e f = sound d e g := by
  apply test_congr
  rw [nhds_prod_eq] at h
  exact h.curry.mono fun _ hv => test_congr hv

lemma sound_zero : sound d e (fun _ => 0) = 0 := by
  simp only [sound, test_zero]

lemma sound_cv {p q : ℋ Detector} (hp : Cv p d) (hq : Cv q e)
    {F : ℋ (X 3 × X 3 → ℝ)} (hf : CvJet ⊤ F (p.d, q.d) f (d.d, e.d)) :
    Cv (sound p q F) (sound d e f) :=
  test_cv hp (testing_jet hq hp.fst_nhds hf)

private lemma sections (hf : Soft f (d.d, e.d)) :
    ∀ᶠ u in 𝓝 d.d, CAt ⊤ (fun v => f (u, v)) e.d :=
  ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hf).mono
    fun _ h => h.comp e.d (contDiffAt_const.prodMk contDiffAt_id)

lemma sound_sub (hf : Soft f (d.d, e.d)) (hg : Soft g (d.d, e.d)) :
    sound d e (f-g) = sound d e f - sound d e g := by
  refine Eq.trans ?_ (test_sub (testing_smooth hf.at') (testing_smooth hg.at'))
  apply test_congr
  exact ((sections hf).and (sections hg)).mono fun _ h => test_sub h.1 h.2

lemma sound_scalar (hf : Soft f (d.d, e.d)) (a : ℝ) :
    sound d e (fun z => a * f z) = a * sound d e f := by
  let L := a • ContinuousLinearMap.id ℝ ℝ
  refine Eq.trans ?_ (test_map (testing_smooth hf.at') L)
  apply test_congr
  exact (sections hf).mono fun _ h => test_map h L

lemma sound_rank {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : X 3 → U →L[ℝ] ℝ} {B : X 3 → U}
    (hA : CAt ⊤ A d.d) (hB : CAt ⊤ B e.d) :
    sound d e (fun z => A z.1 (B z.2)) = d.test A (e.test B) := by
  refine Eq.trans ?_ (test_map hA (ContinuousLinearMap.apply ℝ ℝ (e.test B)))
  apply test_congr
  exact Eventually.of_forall fun u => test_map hB (A u)

end

/-! ### Exponential tails -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {ι κ : Type} [Axes E ι] [Axes F κ]

/-- After multiplying by an exponential, the tail coefficients
converge to zero with smooth control. We use a germ version. -/
def Tail (a : ℝ) (f : ℕ → E → ℝ) (x : E) : Prop :=
  ∀ (k : ℋ ℕ) (z : ℋ E), Follows k atTop → Cv z x →
    CvJet ⊤ (fun y => boost a k * f k y) z (fun _ => 0) x

/-- Uniform lag behavior: tail and smoothness at positive lags,
near a given point. -/
def Trail (a : ℝ) (f : ℕ → E → ℝ) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, Tail a f y ∧ ∀ k, 0 < k → CAt ⊤ (f k) y

variable {a : ℝ} {x : E} {f : ℕ → E → ℝ}

lemma Trail.comp [Fintype ι] {g : F → E} {y : F}
    (hg : Soft g y) (hf : Trail a f (g y)) :
    Trail a (fun k => f k ∘ g) y := by
  refine (hg.and (hg.cont.eventually hf)).mono ?_
  rintro t ⟨ht, h, hr⟩
  refine ⟨?_, fun k hk => (hr k hk).comp t ht⟩
  intro k z hk hz
  have i := CvJet.fixed ht hz
  exact (h _ _ hk i.val).comp i

/-- Build a trail from soft individual terms + uniform decay on a tail.
We trade in half the exponential rate to get convergence. -/
lemma trail_of {ε : ℝ} (he : 0 < ε) (hs : ∀ k, 0 < k → Soft (f k) x)
    {D : Set E} (hD : D ∈ 𝓝 x) (N : ℕ) (hr : ∀ k ≥ N, COn ⊤ (f k) D)
    (hb : ∀ w, ∃ C : ℝ, ∀ k ≥ N, ∀ z ∈ D, |pds w (f k) z| ≤ C * boost (-ε) k) :
    Trail (ε/2) f x := by
  have hsmall : ∀ᶠ y in 𝓝 x, ∀ k : Fin N, 0 < k.val → CAt ⊤ (f k.val) y := by
    rw [eventually_all]
    intro k
    rw [eventually_all]
    exact hs _
  refine (hsmall.and (eventually_eventually_nhds.mpr hD)).mono ?_
  rintro y ⟨small, hy⟩
  constructor
  · intro k z hk hz
    have good : Ev (N ≤ k ∧ z ∈ D) :=
      Ev.and (hk.eventually (eventually_ge_atTop N)) (hz.eventually hy)
    refine ⟨?_, contDiffAt_const, ?_⟩
    · intro n hn
      evt [good]
      exact contDiffAt_const.mul ((hr k good.1 z good.2).lower hn)
    intro w _
    rw [pds_zero]
    obtain ⟨C, hC⟩ := hb w
    have ht := boost_tiny (a := ε/2 + -ε) (by linarith only [he]) hk
    apply Tiny.of_le (ht.mul (Bound.const C))
    evt [good]
    have eq : pds w (fun u => boost (ε/2) k * f k u) z =
        boost (ε/2) k * pds w (f k) z :=
      pds_clm (boost (ε/2) k • ContinuousLinearMap.id ℝ ℝ) w
        ((hr k good.1 z good.2).lower le_top)
    rw [eq, Real.norm_eq_abs, abs_mul, abs_of_pos (boost_pos ..),
      ← boost_mul, mul_assoc, mul_comm _ C]
    exact mul_le_mul_of_nonneg_left (hC k good.1 z good.2) (boost_pos ..).le
  · intro k pos
    rcases lt_or_ge k N with h | h
    · exact small ⟨k, h⟩ pos
    · exact hr k h y hy.self_of_nhds

end

variable {c : Source.Config} {s : Station c} {R : ℝ}
variable {x y : Port} {p q : Tap}

/-- The lag kernel as a joint function. Receiver first. -/
abbrev msg (s : Station c) (lag : ℕ) := Function.uncurry (message s lag)

/-- Local positive-lag smoothness and decay with a common rate. -/
def Rate (s : Station c) (R a : ℝ) : Prop :=
  ∀ ⦃p q : Tap⦄ ⦃skip : Prop⦄, Placed s R p → Placed s R q → Clean s skip p q →
    Trail a (msg s) (p.port, q.port)

namespace Base

variable [c.Ready] (hs : Base s R)
include hs

lemma system : s.System R := hs.good.system hs.lobby

lemma eligible (hx : s.Ordinary R x) :
    ∀ᶠ z in 𝓝 x, s.Ordinary R z :=
  hs.lobby.ordinary_near hs.good hx

lemma both (hx : s.Ordinary R x) (hy : s.Ordinary R y) :
    ∀ᶠ z in 𝓝 (x, y), s.Ordinary R z.1 ∧ s.Ordinary R z.2 :=
  (continuousAt_fst.eventually (hs.eligible hx)).and
    (continuousAt_snd.eventually (hs.eligible hy))

lemma soft_B (hx : s.Ordinary R x) : Soft s.B x :=
  (hs.eligible hx).mono fun _ h => hs.system.B_smooth h.2

lemma soft_C (hx : s.Ordinary R x) : Soft s.C x :=
  (hs.eligible hx).mono fun _ h => hs.system.C_smooth h.1

lemma dead (hx : s.Ordinary R x) (hy : s.Ordinary R y) (ht : y.time < x.time) :
    Function.uncurry s.K =ᶠ[𝓝 (x, y)] fun _ => 0 := by
  have cont : Continuous (fun z : Port => z.time) :=
    (continuous_apply _).comp continuous_fst
  have near : ∀ᶠ z in 𝓝 (x, y), z.2.time < z.1.time :=
    (cont.comp continuous_snd).continuousAt.eventually_lt
      (cont.comp continuous_fst).continuousAt ht
  exact (near.and (hs.both hx hy)).mono
    fun _ h => hs.system.K_causal h.2.1.2 h.2.2.1 h.1

lemma soft_K (hx : s.Ordinary R x) (hy : s.Ordinary R y)
    (ht : Comparable s x.1 y.1) (hc : ¬ s.Contact x y) :
    Soft (Function.uncurry s.K) (x, y) := by
  rcases ht with h | h
  · apply eventually_of_follows
    intro z hz
    have ha := hs.before_persist h hx.1.rad.le hy.1.rad.le
      hz.fst_nhds.fst_nhds hz.snd_nhds.fst_nhds
    have hb := hs.clear_persist hx hy hc hz.fst_nhds hz.snd_nhds
    evt [ha, hb, hz.ev (hs.both hx hy)] with ha hb hi
    exact hs.system.K_smooth hi.1.2 hi.2.1 ha hb
  · exact Soft.const.congr (hs.dead hx hy h.time)

lemma soft_diffuse (hx : s.Ordinary R x) (hy : s.Ordinary R y)
    (ht : Comparable s x.1 y.1) (hc : ¬ s.Contact x y) :
    Soft (Function.uncurry s.diffuse) (x, y) :=
  ((hs.soft_K hx hy ht hc).and (hs.both hx hy)).mono fun z h =>
    h.1.sub (((hs.system.C_smooth h.2.2.1).comp z contDiffAt_snd).clm_apply
      ((hs.system.B_smooth h.2.1.2).comp z contDiffAt_fst))

lemma soft_message {skip : Prop} (hp : Placed s R p) (hq : Placed s R q)
    (hc : Clean s skip p q) (k : ℕ) (hk : ¬ (k = 0 ∧ skip)) :
    Soft (msg s k) (p.port, q.port) := by
  rcases k.eq_zero_or_pos with rfl | pos
  · have hn : ¬ skip := fun h => hk ⟨rfl, h⟩
    have pre : Soft (fun z : Port × Port => (z.2, z.1)) (p.port, q.port) :=
      Soft.always fun _ => contDiffAt_snd.prodMk contDiffAt_fst
    have h := hs.soft_K hq.ordinary hp.ordinary (hc.compare hn).symm (hc.clear hn)
    exact pre.then' h
  · have pre : Soft (fun z : Port × Port => (z.2, z.1.shift (k*s.L))) (p.port, q.port) :=
      Soft.always fun _ => contDiffAt_snd.prodMk
        ((contDiffAt_fst.fst.add contDiffAt_const).prodMk contDiffAt_fst.snd)
    have h := hs.soft_diffuse hq.ordinary (hs.ordinary_shift hp.ordinary k)
      (.inl (hs.before_later hq hp pos)) (hc.later k pos)
    refine (pre.then' h).congr (Eventually.of_forall ?_)
    exact fun _ => ite_eq_right pos.ne'

theorem rate : ∃ a, 0 < a ∧ Rate s R a := by
  obtain ⟨ε, he, decay⟩ := hs.system.decay
  refine ⟨ε/2, half_pos he, ?_⟩
  intro p q skip hp hq hc
  obtain ⟨D, hD, N, hr, hb⟩ := decay hq.ordinary.2 hp.ordinary.1
  let f (k : ℕ) (z : Port × Port) := msg s k z.swap
  have pre (z : Port × Port) : Soft Prod.swap z :=
    Soft.always fun _ => contDiffAt_snd.prodMk contDiffAt_fst
  suffices h : Trail (ε/2) f (q.port, p.port) from
    Trail.comp (pre (p.port, q.port)) h
  let M := N.toNat+1
  have eq (k : ℕ) (hk : M ≤ k) :
      f k = fun z => s.diffuse z.1 (z.2.shift (((k:ℤ):ℝ)*s.L)) := by
    rw [Int.cast_natCast]
    exact funext fun _ => ite_eq_right (by omega)
  apply trail_of he _ hD M
  · intro k hk
    rw [eq k hk]
    exact hr k (by omega)
  · intro w
    obtain ⟨C, hC⟩ := hb w
    refine ⟨C, ?_⟩
    intro k hk z hz
    rw [eq k hk, boost, ← Int.cast_natCast]
    exact hC k (by omega) z hz
  · intro k hk
    have h := hs.soft_message hp hq hc k (fun i => hk.ne' i.1)
    exact (pre (q.port, p.port)).then' h

end Base

/-! ### Panel continuity

Patch in angle variables near a given pair of taps. For finite
lag use smoothness, then stability of `sound` under jet convergence.
For infinite lag, apply this to the exponentially boosted kernel
using the Trail.
-/

def patchPorts (p q : Tap) (z : X 3 × X 3) :=
  (p.atDir z.1, q.atDir z.2)

abbrev aimPt (p q : Tap) := (p.2.d, q.2.d)

lemma patch_soft (p q : Tap) : Soft (patchPorts p q) (aimPt p q) :=
  Soft.always fun _ =>
    (contDiffAt_const.prodMk contDiffAt_fst).prodMk
      (contDiffAt_const.prodMk contDiffAt_snd)

lemma pull_germ (p q : Tap) {P : Port × Port → Prop}
    (h : ∀ᶠ z in 𝓝 (p.port, q.port), P z) :
    ∀ᶠ z in 𝓝 (aimPt p q), P (patchPorts p q z) :=
  (patch_soft p q).cont.eventually h

variable {u v : ℋ Tap}

lemma patch_cv (hu : Cv u p) (hv : Cv v q) :
    CvJet ⊤ (patchPorts u v) (aimPt u v) (patchPorts p q) (aimPt p q) := by
  have cv : Cv (aimPt u v) (aimPt p q) :=
    hu.snd_nhds.fst_nhds.prodMk_nhds hv.snd_nhds.fst_nhds
  have j := CvJet.id (k := ⊤) cv
  exact ((CvJet.const hu.fst_nhds).prodMk j.fst).prodMk
    ((CvJet.const hv.fst_nhds).prodMk j.snd)

lemma cv_single {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hu : Cv u p) {f : Port → F} (hf : Soft f p.port) :
    Cv (u.onPort f) (p.onPort f) :=
  (testing_jet hu.snd_nhds hu.fst_nhds (.fixed hf.at' (Tap.cv_port hu))).val

lemma radio_sound (s : Station c) (k : ℕ) (p q : Tap) :
    radio s k p q = sound p.2 q.2 (msg s k ∘ patchPorts p q) := rfl

lemma relay (skip : Prop) {k : ℕ} (hk : ¬ (k = 0 ∧ skip)) :
    relayed s skip k p q = radio s k p q :=
  ite_eq_right hk

namespace Base
open scoped EvRW

variable [c.Ready] (hs : Base s R)
include hs

variable {skip : Prop} (hp : Placed s R p) (hq : Placed s R q)
  (hc : Clean s skip p q) (hu : Cv u p) (hv : Cv v q)

include hp hq hc hu hv

lemma cv_relay (k : ℕ) :
    Cv (relayed s skip k u v) (relayed s skip k p q) := by
  by_cases h : k = 0 ∧ skip
  · simp only [relayed, ite_eq_left h]
    exact cv_const
  simp only [relay skip h, radio_sound]
  have pa := patch_cv hu hv
  have h' := pa.smooth (hs.soft_message hp hq hc k h).at'
  exact sound_cv hu.snd_nhds hv.snd_nhds h'

lemma bound_relay {a : ℝ} (h : Rate s R a) (k : ℋ ℕ) :
    Bound (boost a k * relayed s skip k u v) := by
  rcases nat_cases k with ⟨m, eq⟩ | hk
  · evrw [eq]
    exact Cv.dom ((tendsto_const_nhds (x := boost a m)).mul
      (hs.cv_relay hp hq hc hu hv m))
  have t := h hp hq hc
  have pa := patch_cv hu hv
  have jet := (t.self_of_nhds.1 k _ hk pa.val).comp pa
  refine (Bound.congr (Cv.dom (sound_cv hu.snd_nhds hv.snd_nhds jet)) ?_)
  have germ := pa.val.ev (eventually_eventually_nhds.mpr t)
  evt [hk.ev (eventually_gt_atTop 0), germ] with pos g
  have soft : Soft (msg s k) (u.port, v.port) := g.mono fun _ h => h.2 k pos
  rw [relay _ (fun i => pos.ne' i.1), radio_sound]
  exact sound_scalar ((patch_soft u v).then' soft) _

end Base

variable {I J : Type} [Fintype I] [Fintype J]

section
variable (s) (skip : I → J → Prop) (p : I → Tap) (q : J → Tap)

lemma send_unit (j : J) :
    (panel s skip p q).send (unit j) = (q j).onPort s.B :=
  cols_unit ..

lemma hear_apply (b : s.U) (i : I) :
    (panel s skip p q).hear b i = (p i).onPort s.C b := rfl

lemma entry (k : ℕ) (j : J) (i : I) :
    (panel s skip p q).transfer k (unit j) i =
      relayed s (skip i j) k (p i) (q j) :=
  congrFun (cols_unit ..) _

lemma entry_all (k : ℕ) (j : J) (i : I) :
    (panel s noSkip p q).transfer k (unit j) i = radio s k (p i) (q j) :=
  (entry ..).trans (relay _ (fun h => h.2))

variable {I' J' : Type} [Fintype I'] [Fintype J']

lemma panel_via (r : I' → I) (t : J' → J) (skip' : I' → J' → Prop)
    (hs : ∀ i j, skip' i j = skip (r i) (t j)) :
    (panel s skip p q).Via (panel s skip' (p ∘ r) (q ∘ t)) (pull r) (gather t) := by
  refine ⟨rfl, ?_, fun _ => rfl, ?_⟩
  · refine matrix_ext (M := (panel s skip p q).send.comp (gather t)) ?_
    intro j
    rw [send_unit, ContinuousLinearMap.comp_apply, gather_unit, send_unit]
    rfl
  · intro k
    let A := (panel s skip p q).transfer k
    refine matrix_ext (M := (pull r).comp (A.comp (gather t))) ?_
    intro j
    funext i
    change _ = (panel s skip p q).transfer k (gather t (unit j)) (r i)
    rw [gather_unit, entry, entry, hs]
    rfl

end

namespace Base

variable [c.Ready] (hs : Base s R) {skip : I → J → Prop}
  {p : I → Tap} {q : J → Tap}
  (hp : ∀ i, Placed s R (p i)) (hq : ∀ j, Placed s R (q j))
  (hc : ∀ i j, Clean s (skip i j) (p i) (q j))

include hs hp hq hc

theorem panel_approaches {u : ℋ (I → Tap)} {v : ℋ (J → Tap)}
    (hu : ∀ i, Cv (u i) (p i)) (hv : ∀ j, Cv (v j) (q j)) :
    Net.Approaches (panel s skip u v) (panel s skip p q) := by
  obtain ⟨a, ha, h⟩ := hs.rate
  refine ⟨cv_const, ?_, ?_, ?_, a, ha, ?_⟩
  · exact cv_cols (fun j => cv_single (hv j) (hs.soft_B (hq j).ordinary))
  · exact cv_rows (fun i => cv_single (hu i) (hs.soft_C (hp i).ordinary))
  · intro k
    exact cv_cols (fun j => tendsto_pi_nhds.mpr fun i =>
      hs.cv_relay (hp i) (hq j) (hc i j) (hu i) (hv j) k)
  · intro k
    apply Bound.matrix
    intro j
    apply Bound.pi
    intro i
    simp only [smul_apply, Pi.smul_apply, entry]
    exact hs.bound_relay (hp i) (hq j) (hc i j) (hu i) (hv j) h k

theorem panel_decay :
    ∃ a, 0 < a ∧ Net.Decay (panel s skip p q) a :=
  (hs.panel_approaches hp hq hc (u := p) (v := q)
    (fun _ => cv_const) (fun _ => cv_const)).decay

variable {I' J' : Type} [Fintype I'] [Fintype J']

theorem index_change (r : I' → I) (t : J' → J) (skip' : I' → J' → Prop)
    (hs' : ∀ i j, skip' i j = skip (r i) (t j)) {F : Wiring I J} {F' : Wiring I' J'}
    (e : ∀ v, gather t (F' (pull r v)) = F v) :
    (panel s skip p q).Success F ↔
      (panel s skip' (p ∘ r) (q ∘ t)).Success F' := by
  obtain ⟨_, ha, h⟩ := hs.panel_decay hp hq hc
  exact (panel_via _ _ _ _ r t _ hs').success ha h e

end Base

/-! ### Tile and copy formulas

For taps in a tile ask about
* B, C,
* raw (direct K) = `radio` at zero lag,
* ghost (diffuse K−CB).

Echo in the original period: B and C pick up a `power`
(or inverse); raw and ghost invariant under simultaneous echo.
Change to tiled station: raw and ghost invariant, B and C transported.

Thus raw and ghost can be reduced to the original pair with
an additional shift. On clean configurations raw splits as ghost plus the tested C times
the tested B; with positive lag on the receiver this gives a
`radio` term and an unstable term (`lag_split`).
-/

/-- Diffuse kernel tested, with any shifts present in the taps. -/
def ghost (s : Station c) (p q : Tap) :=
  sound p.2 q.2 fun z => s.diffuse (q.atDir z.2) (p.atDir z.1)

lemma positive_lag (s : Station c) (p q : Tap) {k : ℕ} (hk : 0 < k) :
    radio s k p q = ghost s (copy s k p) q := by
  simp only [radio_sound, msg, Function.comp_def, Function.uncurry, message, ite_eq_right hk.ne']
  rfl

lemma soft_atDir (p : Tap) : Soft p.atDir p.2.d :=
  (Soft.const.pair Soft.id)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma via_test {f : Port → E} {g : Port → F} (hf : Soft f p.port)
    (L : E →L[ℝ] F) (he : g =ᶠ[𝓝 p.port] L ∘ f) :
    p.onPort g = L (p.onPort f) := by
  refine Eq.trans ?_ (test_map ((soft_atDir p).then' hf).at' L)
  exact test_congr (he.comp_tendsto (soft_atDir p).cont)

lemma via_dual {f : Port → E →L[ℝ] ℝ} {g : Port → F →L[ℝ] ℝ} (hf : Soft f p.port)
    (e : F →L[ℝ] E) (v : F)
    (he : ∀ᶠ z in 𝓝 p.port, ∀ w, g z w = f z (e w)) :
    p.onPort g v = p.onPort f (e v) := by
  let L := (ContinuousLinearMap.compL ℝ F E ℝ).flip e
  have h := via_test hf L (g := g) (he.mono fun _ hz => ContinuousLinearMap.ext hz)
  exact DFunLike.congr_fun h v

end

def power (s : Station c) (i : ℕ) : s.U ≃L[ℝ] s.U := s.orbit.act ^ i

namespace Base

variable [c.Ready] (hs : Base s R)
include hs

lemma shift_B (hx : s.Ordinary R x) (i : ℕ) :
    s.B (x.shift (i*s.L)) = (power s i).symm (s.B x) := by
  simpa only [Int.cast_natCast, zpow_neg, zpow_natCast] using! hs.system.B_echo hx.2 (i:ℤ)

lemma shift_C (hx : s.Ordinary R x) (i : ℕ) (v : s.U) :
    s.C (x.shift (i*s.L)) v = s.C x (power s i v) := by
  simpa only [Int.cast_natCast, zpow_natCast] using! hs.system.C_echo hx.1 (i:ℤ) v

omit hs [c.Ready] in
lemma on_copy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Station c) (i : ℕ) (p : Tap) (f : Port → E) :
    (copy s i p).onPort f = p.onPort (fun z => f (z.shift (i*s.L))) := rfl

lemma B_copy (hp : s.Ordinary R p.port) (i : ℕ) :
    (copy s i p).onPort s.B = (power s i).symm (p.onPort s.B) := by
  rw [on_copy]
  refine via_test (hs.soft_B hp) (power s i).symm.toContinuousLinearMap ?_
  exact (hs.eligible hp).mono fun _ hz => hs.shift_B hz i

lemma C_copy (hp : s.Ordinary R p.port) (i : ℕ) (v : s.U) :
    (copy s i p).onPort s.C v = p.onPort s.C (power s i v) := by
  rw [on_copy]
  refine via_dual (hs.soft_C hp) (power s i).toContinuousLinearMap v ?_
  exact (hs.eligible hp).mono fun _ hz => hs.shift_C hz i

lemma shift_K (hx : s.Ordinary R x) (hy : s.Ordinary R y) (i : ℕ) :
    s.K (x.shift (i*s.L)) (y.shift (i*s.L)) = s.K x y := by
  simpa only [Int.cast_natCast] using hs.system.K_echo hx.2 hy.1 (i:ℤ)

lemma shift_diffuse (hx : s.Ordinary R x) (hy : s.Ordinary R y) (i : ℕ) :
    s.diffuse (x.shift (i*s.L)) (y.shift (i*s.L)) = s.diffuse x y := by
  rw [Station.diffuse, Station.diffuse, hs.shift_K hx hy, hs.shift_C hy,
    hs.shift_B hx, ContinuousLinearEquiv.apply_symm_apply]

lemma patch_both (hp : s.Ordinary R p.port) (hq : s.Ordinary R q.port) :
    ∀ᶠ z in 𝓝 (aimPt p q),
      s.Ordinary R (p.atDir z.1) ∧ s.Ordinary R (q.atDir z.2) :=
  pull_germ p q (hs.both hp hq)

lemma ghost_copy (hp : s.Ordinary R p.port) (hq : s.Ordinary R q.port) (i : ℕ) :
    ghost s (copy s i p) (copy s i q) = ghost s p q := by
  refine sound_congr ?_
  exact (hs.patch_both hp hq).mono fun _ h => hs.shift_diffuse h.2 h.1 i

omit hs [c.Ready] in
lemma raw (s : Station c) (p q : Tap) :
    radio s 0 p q =
      sound p.2 q.2 (fun z => s.K (q.atDir z.2) (p.atDir z.1)) := by
  rw [radio_sound]
  rfl

lemma raw_copy (hp : s.Ordinary R p.port) (hq : s.Ordinary R q.port) (i : ℕ) :
    radio s 0 (copy s i p) (copy s i q) = radio s 0 p q := by
  rw [raw, raw]
  refine sound_congr ?_
  exact (hs.patch_both hp hq).mono fun _ h => hs.shift_K h.2 h.1 i

lemma ordinary_copy (hp : s.Ordinary R p.port) (i : ℕ) :
    s.Ordinary R (copy s i p).port :=
  hs.ordinary_shift hp i

lemma early (hp : s.Ordinary R p.port) (hq : s.Ordinary R q.port)
    (ht : p.time < q.time) :
    radio s 0 p q = 0 := by
  rw [raw]
  refine (sound_congr ?_).trans sound_zero
  have c := (patch_soft p q).cont
  have c' := c.snd.prodMk c.fst
  have h := (hs.dead hq hp ht).comp_tendsto c'
  exact h

section
variable {m : ℕ} {e : s.U ≃L[ℝ] (s.tile m).U} (t : s.Tiles R m e)
include t

lemma B_tile (hp : s.Ordinary R p.port) :
    p.onPort (s.tile m).B = e (p.onPort s.B) := by
  refine via_test (hs.soft_B hp) e.toContinuousLinearMap ?_
  exact (hs.eligible hp).mono fun _ hz => t.B hz.2

lemma C_tile (hp : s.Ordinary R p.port) (v : s.U) :
    p.onPort (s.tile m).C (e v) = p.onPort s.C v := by
  conv_rhs => rw [← e.symm_apply_apply v]
  refine via_dual (hs.soft_C hp) e.symm.toContinuousLinearMap (e v) ?_
  refine (hs.eligible hp).mono ?_
  intro z hz w
  exact Eq.trans (congrArg _ (e.apply_symm_apply w).symm) (t.C hz.1 (e.symm w))

omit hs [c.Ready] in
lemma tile_diffuse (hx : s.Ordinary R x) (hy : s.Ordinary R y) :
    (s.tile m).diffuse x y = s.diffuse x y := by
  rw [Station.diffuse, Station.diffuse, t.K hx.2 hy.1, t.B hx.2, t.C hy.1]

lemma ghost_tile (hp : s.Ordinary R p.port) (hq : s.Ordinary R q.port) :
    ghost (s.tile m) p q = ghost s p q := by
  refine sound_congr ?_
  exact (hs.patch_both hp hq).mono fun _ h => tile_diffuse t h.2 h.1

lemma raw_tile (hp : s.Ordinary R p.port) (hq : s.Ordinary R q.port) :
    radio (s.tile m) 0 p q = radio s 0 p q := by
  rw [raw, raw]
  refine sound_congr ?_
  exact (hs.patch_both hp hq).mono fun _ h => t.K h.2.2 h.1.1

end

lemma rank_split (hp : s.Ordinary R p.port) (hq : s.Ordinary R q.port)
    (ht : Comparable s q.1 p.1) (hc : ¬ s.Contact q.port p.port) :
    radio s 0 p q = ghost s p q + p.onPort s.C (q.onPort s.B) := by
  let send := s.B ∘ q.atDir
  let hear := s.C ∘ p.atDir
  let z := Prod.swap ∘ patchPorts p q
  have hz : Soft z (aimPt p q) :=
    (patch_soft p q).then' (Soft.always fun _ => contDiffAt_snd.prodMk contDiffAt_fst)
  have a : Soft hear p.2.d := (soft_atDir p).then' (hs.soft_C hp)
  have b : Soft send q.2.d := (soft_atDir q).then' (hs.soft_B hq)
  have diff : (Function.uncurry s.K ∘ z - Function.uncurry s.diffuse ∘ z) =
      fun x => hear x.1 (send x.2) :=
    funext fun _ => sub_sub_cancel _ _
  rw [raw, ← sub_eq_iff_eq_add']
  refine (sound_sub (hz.then' (hs.soft_K hq hp ht hc))
    (hz.then' (hs.soft_diffuse hq hp ht hc))).symm.trans ?_
  rw [diff]
  exact sound_rank a.at' b.at'

lemma lag_split (hp : Placed s R p) (hq : Placed s R q)
    (hc : Clean s False p q) {k : ℕ} (hk : 0 < k) :
    radio s 0 (copy s k p) q =
      radio s k p q + p.onPort s.C (power s k (q.onPort s.B)) := by
  have w := hs.rank_split (hs.ordinary_copy hp.ordinary k) hq.ordinary
    (.inl (hs.before_later hq hp hk)) (hc.later k hk)
  rw [w, hs.C_copy hp.ordinary, positive_lag _ _ _ hk]

end Base

/-! ### Panel grouping -/

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

private lemma unskip (A : U ≃L[ℝ] U) (m : ℕ) (i : Fin m) (v : U) :
    (A ^ m) ((A ^ i.val).symm v) = (A ^ (m-i.val)) v := by
  have eq : A ^ m = A ^ (m-i.val) * A ^ i.val := by
    rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
  rw [eq]
  exact congrArg (A ^ (m-i.val)) ((A ^ i.val).apply_symm_apply v)

private lemma forget_pow (A : U ≃L[ℝ] U) (v : U) (i : ℕ) :
    (A.toContinuousLinearMap ^ i) v = (A ^ i) v := by
  induction i generalizing v with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ i ih => rw [pow_succ, pow_succ]; exact ih (A v)

lemma panel_power (p : I → Tap) (q : J → Tap) (i : ℕ) (v : s.U) :
    ((panel s noSkip p q).clock ^ i) v = power s i v :=
  forget_pow s.orbit.act v i

namespace Base

open Net

variable [c.Ready] (hs : Base s R)
variable {m : ℕ} {e : s.U ≃L[ℝ] (s.tile m).U} (t : s.Tiles R m e)
include hs t

lemma long_lag (hp : s.Ordinary R p.port) (hq : s.Ordinary R q.port)
    {k : ℕ} (hk : 0 < k) (i j : Fin m) :
    radio (s.tile m) k (copy s i p) (copy s j q) =
      radio s (m*k+i.val-j.val) p q := by
  have h : j.val < m*k+i.val := by
    have := Nat.mul_le_mul_left m (show 1 ≤ k from hk)
    omega
  rw [positive_lag _ _ _ hk, copy_long,
    hs.ghost_tile t (hs.ordinary_copy hp _) (hs.ordinary_copy hq _),
    positive_lag _ _ _ (Nat.sub_pos_of_lt h)]
  have w := hs.ghost_copy (hs.ordinary_copy hp (m*k+i.val-j.val)) hq j
  rw [copy_copy, Nat.add_sub_of_le h.le] at w
  exact w

lemma long_send (hp : s.Ordinary R p.port) (i : Fin m) :
    (s.tile m).orbit.act ((copy s i p).onPort (s.tile m).B) =
      e (power s (m-i.val) (p.onPort s.B)) := by
  rw [hs.B_tile t (hs.ordinary_copy hp _), hs.B_copy hp, t.act]
  exact congrArg e (unskip s.orbit.act m i _)

variable {r : I → Tap} {u : J → Tap}

/-- The grouping identities. -/
theorem panel_grouped (hm : 0 < m) (layout : Layout s R r u) :
    (panel s noSkip r u).Grouped
      (panel (s.tile m) noSkip (rack s m r) (rack s m u)) e := by
  have hr := layout.receivers.placed
  have hu := layout.senders.placed
  have h1 x := (hr x).ordinary
  have h2 y := (hu y).ordinary
  have direct (i j : Fin m) (x : I) (y : J) :
      piece i ((panel (s.tile m) noSkip (rack s m r) (rack s m u)).transfer 0 (unit (j, y))) x =
        radio s 0 (copy s i (r x)) (copy s j (u y)) := by
    rw [piece_at i.isLt, entry_all]
    exact hs.raw_tile t (hs.ordinary_copy (h1 x) _) (hs.ordinary_copy (h2 y) _)
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [panel_power]
    exact t.act v
  · intro i y
    rw [send_unit, send_unit, panel_power]
    exact hs.long_send t (h2 y) i
  · intro i v
    funext x
    rw [piece_at i.isLt, hear_apply, hear_apply, panel_power]
    dsimp only [rack]
    rw [hs.C_tile t (hs.ordinary_copy (h1 x) _), hs.C_copy (h1 x)]
  · intro k hk i j y
    funext x
    rw [piece_at i.isLt, entry_all, entry_all]
    exact hs.long_lag t (h1 x) (h2 y) hk i j
  · intro i j lt y
    funext x
    rw [direct i, Pi.add_apply, entry_all, hear_apply, panel_power, send_unit]
    have w := hs.raw_copy (hs.ordinary_copy (h1 x) (i.val-j.val)) (h2 y) j
    rw [copy_copy, Nat.add_sub_of_le lt.le] at w
    exact w.trans (hs.lag_split (hr x) (hu y) (layout.clean x y) (Nat.sub_pos_of_lt lt))
  · intro i y
    funext x
    rw [direct i, entry_all, hs.raw_copy (h1 x) (h2 y)]
  · intro i j lt y
    funext x
    rw [direct i]
    exact hs.early (hs.ordinary_copy (h1 x) _) (hs.ordinary_copy (h2 y) _)
      (hs.copy_gap (hr x) (hu y) lt).time

end Base

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard
