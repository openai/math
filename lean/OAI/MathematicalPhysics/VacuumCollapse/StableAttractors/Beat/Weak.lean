module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Strong
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Action
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Fiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Moll

/-!
# Orders of weak fields

Calculus of distributional bounds (`WBound`, `WPoly`, `WTiny` of Beat.Order).

* Derivatives cost the cap, as for strong bounds: integrate by parts
  and use `Bound.pd` on tests.
* Products (strong × weak) at the same cap.
* `WBound.near` for fixed distributions: cheap against slow tests,
  polynomial in general, locally. `WBound.detect` lets us detect them
  as leading coefficients: negative order against slow tests implies zero.
* `WBound.lift` and `WBound.of_lift` for products with a fiber: for
  nonnegative cap and locally, a bound downstairs is equivalent to a
  bound on its pullback. Thus we can work directly on phase space Z.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak
open MeasureTheory
open scoped Accelerate FastAdditive

set_option linter.unusedSectionVars false -- uniform Euclidean assumptions

attribute [local instance low] Axes.finiteDimensional

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [MeasureSpace E] [BorelSpace E] [Fintype ι] [IsAxesVolume E]
  {K : Scale} {U : Set E} {a b c d : ℝ}
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {f g : ℋ (𝒲 (E → V))} {r : ℋ (E → ℂ)} {u : ℋ (𝒲 (E → ℂ))}

namespace WBound

theorem inc (hf : WBound K U c a f) (h : a ≤ b) : WBound K U c b f :=
  ⟨hf.valid, fun ht hb => (hf.test ht hb).mono (by gcongr)⟩

theorem cap (hf : WBound K U c a f) (h : d ≤ c) : WBound K U d a f :=
  ⟨hf.valid, fun ht hb => hf.test ht (hb.cap h)⟩

theorem zero : WBound K U c a (fun _ => (0 : V)) :=
  ⟨Ev.all .zero, fun _ _ => .congr .zero (Ev.all (pair_zero _).symm)⟩

theorem add (hf : WBound K U c a f) (hg : WBound K U c a g) :
    WBound K U c a (fun y => f y + g y) where
  valid := (hf.valid.and hg.valid).mono fun h => h.1.add h.2
  test ht hb := by
    refine ((hf.test ht hb).add (hg.test ht hb)).congr ?_
    evt [hf.valid, hg.valid, ht] with hf hg ht
    exact (hf.pair_add hg ht).symm

theorem neg (hf : WBound K U c a f) : WBound K U c a (fun y => -f y) where
  valid := hf.valid.mono (·.neg)
  test ht hb := (hf.test ht hb).neg.congr
    ((hf.valid.and ht).mono fun h => (h.1.pair_neg h.2).symm)

theorem sub (hf : WBound K U c a f) (hg : WBound K U c a g) :
    WBound K U c a (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem clm (hf : WBound K U c a f) (L : V →L[ℝ] W) :
    WBound K U c a (fun y => L (f y)) where
  valid := hf.valid.mono (·.clm L)
  test ht hb := (Scale.Bd.of_dom ((hf.test ht hb).dom.clm L)).congr
    ((hf.valid.and ht).mono fun h => (h.1.pair_clm L h.2).symm)

theorem pd (hf : WBound K U c a f) (i : ι) :
    WBound K U c (a+c) (pd i f) where
  valid := hf.valid.mono (·.pd i)
  test {b φ} ht hb := by
    rw [add_right_comm, add_assoc]
    exact (hf.test (ht.mono (·.pd i)) (hb.pd i)).neg.congr
      ((hf.valid.and ht).mono fun h => (h.1.pair_pd i h.2).symm)

theorem smul (hf : WBound K U c b f) {r : ℋ (E → ℝ)} (hr : Bound K U c a r) :
    WBound K U c (a+b) (fun y => r y • f y) where
  valid := (hf.valid.and hr.smooth).mono fun h => h.1.smul h.2
  test {d φ} ht hb := by
    have ht' := (ht.and hr.smooth).mono fun h => h.1.mul_left h.2
    rw [add_comm a b, add_assoc]
    refine (hf.test ht' ((hr.mul (hb.mono (Set.subset_univ _))).extend
      (ht'.mono (·.supp)))).congr ?_
    evt [hf.valid, hr.smooth, ht] with hf hr ht
    exact (hf.pair_smul hr ht).symm

theorem mul_left (hu : WBound K U c b u) (hr : Bound K U c a r) :
    WBound K U c (a+b) (fun y => r y * u y) := by
  have h := (hu.smul (hr.clm Complex.reCLM)).add
    ((hu.clm (ContinuousLinearMap.mul ℝ ℂ Complex.I)).smul (hr.clm Complex.imCLM))
  simpa only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul,
    ContinuousLinearMap.mul_apply', ← mul_assoc, ← add_mul, Complex.re_add_im] using h

-- Openness assumed for consistency with Bound.congr.

theorem congr (hf : WBound K U c a f) (_ho : IsOpen U)
    (he : Ev (∀ x ∈ U, WEq f g x)) : WBound K U c a g where
  valid := he.mono fun h => (WEqOn.right h).valid
  test ht hb := (hf.test ht hb).congr ((he.and ht).mono fun h => WEqOn.pair_eq h.1 h.2)

theorem eqOn (hf : WBound K U c a f) (ho : IsOpen U)
    (he : Ev (∀ [Tick], U.EqOn f g)) : WBound K U c a g := by
  apply hf.congr ho
  evt [hf.valid, he] with hf he
  exact fun x hx => (hf.wAt (ho.mem_nhds hx)).eq
    (eventually_of_mem (ho.mem_nhds hx) fun _ hy => he hy)

end WBound

theorem WBound.poly (hf : WBound K U 1 a f) : WPoly K U f := ⟨_, hf⟩

theorem WTiny.poly (hf : WTiny K U f) : WPoly K U f := (hf 0).poly

theorem WTiny.zero : WTiny K U (fun _ => (0 : V)) := fun _ => .zero

theorem WPoly.zero : WPoly K U (fun _ => (0 : V)) := WTiny.zero.poly

theorem WPoly.valid (hf : WPoly K U f) : Ev (Valid U f) := hf.choose_spec.valid

theorem WPoly.add (hf : WPoly K U f) (hg : WPoly K U g) : WPoly K U (fun y => f y + g y) :=
  let ⟨_, hf⟩ := hf
  let ⟨_, hg⟩ := hg
  ((hf.inc (le_max_left ..)).add (hg.inc (le_max_right ..))).poly

theorem WPoly.clm (hf : WPoly K U f) (L : V →L[ℝ] W) : WPoly K U (fun y => L (f y)) :=
  (hf.choose_spec.clm L).poly

theorem WTiny.add (hf : WTiny K U f) (hg : WTiny K U g) : WTiny K U (fun y => f y + g y) :=
  fun a => (hf a).add (hg a)

theorem WPoly.pd (hf : WPoly K U f) (i : ι) : WPoly K U (pd i f) :=
  (hf.choose_spec.pd i).poly

theorem WTiny.pd (hf : WTiny K U f) (i : ι) : WTiny K U (pd i f) :=
  fun a => ((hf (a-1)).pd i).inc (sub_add_cancel ..).le

theorem WPoly.mul_left (hu : WPoly K U u) (hr : Poly K U r) :
    WPoly K U (fun y => r y * u y) :=
  (hu.choose_spec.mul_left hr.choose_spec).poly

theorem WTiny.mul_left (hu : WTiny K U u) (hr : Poly K U r) :
    WTiny K U (fun y => r y * u y) :=
  let ⟨b, hr⟩ := hr
  fun a => ((hu (a-b)).mul_left hr).inc (by simp)

theorem WPoly.mul_tiny_left (hu : WPoly K U u) (hr : Tiny K U r) :
    WTiny K U (fun y => r y * u y) :=
  let ⟨b, hu⟩ := hu
  fun a => (hu.mul_left (hr (a-b))).inc (by simp)

/-! ## Fixed fields -/

theorem Bound.cBd {f : ℋ (E → V)} (hf : Bound K Set.univ c a f) (hc : 0 ≤ c)
    {m : ℕ} (hb : a + c * m < b) : Ev (CBd m f (K.val ^ b)) := by
  have h : Ev (∀ w : List ι, w.length ≤ m → ∀ x, ‖StableAttractors.pds w f x‖ ≤ K.val ^ b) :=
    Ev.forall_words fun w hw => Ev.forall_iff.mpr fun x =>
      (hf.pds w).val (x := x) (Ev.all trivial) b (lt_of_le_of_lt (by gcongr) hb)
  evt [hf.smooth, h] with hf h
  exact ⟨contDiff_iff_contDiffAt.mpr (fun x => (hf x trivial).of_le (WithTop.coe_le_coe.mpr le_top)),
    h⟩

theorem WBound.compact (K : Scale) {f : 𝒲 (E → V)}
    (hf : Valid U f) (hU : IsCompact U) :
    ∃ m : ℕ, ∀ c : ℝ, 0 ≤ c → WBound K U c (c * m) f := by
  obtain ⟨m, C, _, h⟩ := hf.action.bd hU le_rfl
  refine ⟨m, fun c hc => ⟨Ev.all hf, fun {b φ} ht hb => .close fun d hd => ?_⟩⟩
  have H := (K.const_bd C).mul (K.pow_mag d).bd
  rw [zero_add] at H
  apply H.mono_left
  rw [add_comm] at hd
  evt [ht, hb.cBd hc hd] with ht hb
  exact le_trans (h ht hb ()) (le_abs_self _)

variable {x : E}

theorem WBound.near (K : Scale) {f : 𝒲 (E → V)}
    (hf : WAt f x) : ∀ᶠ U in patches x, WPoly K U f ∧ WBound K U 0 0 f := by
  obtain ⟨_, hx, hf⟩ := hf
  obtain ⟨U, hU, hx, hs⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hx)
  obtain ⟨m, h⟩ := WBound.compact K (hf.mono (hs.trans interior_subset)) hU
  exact (patches_subset (mem_interior_iff_mem_nhds.mp hx)).mono fun _ hi =>
    ⟨((h 1 zero_le_one).mono hi).poly, by simpa only [zero_mul] using (h 0 le_rfl).mono hi⟩

theorem Bound.of_test (K : Scale) {f : E → V} (hf : Test U f) :
    Bound K Set.univ 0 0 f :=
  (Bound.compact K (fun _ _ => hf.smooth.contDiffAt) hf.compact).extend (Ev.all id)

theorem WBound.detect {f : 𝒲 (E → V)} (hf : WBound K U c a f)
    (hc : 0 ≤ c) (ha : a < 0) (hx : U ∈ 𝓝 x) :
    WEq f 0 x := by
  refine ⟨(eventually_const.mp hf.valid).wAt hx, .zero, U, hx, fun φ ht => ?_⟩
  refine Eq.trans ?_ (pair_zero φ).symm
  by_contra hn
  have h := hf.test (Ev.all ht) ((Bound.of_test K ht).cap hc)
  rw [add_zero] at h
  exact ha.not_ge ((K.const_mag hn).lo.le h)

/-! ## Lift to the phase space -/

variable {F κ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ]
  [MeasureSpace F] [BorelSpace F] [Fintype κ] [IsAxesVolume F]
  {S : Set F} {p : ℋ (E × F → V)}

theorem Bound.slice (hp : Bound K (U ×ˢ S) c a p) {y : ℋ F} (hy : Ev (y ∈ S)) :
    Bound K U c a (fun x => p (x, y)) :=
  .of_tame fun x hx =>
    (hp.tame (x := (x, y)) (hx.and hy)).comp (f := fun x => (x, y))
      (Ev.all (contDiffAt_id.prodMk contDiffAt_const)) (.prodMk (.kid x) (.const y))

attribute [local instance low] IsAxesVolume.haar

theorem Bound.integral (hp : Bound K (U ×ˢ S) c a p) (hc : IsCompact S) :
    Bound K U c a (fun x => ∫ y in S, p (x, y)) := by
  have hi : Ev (∀ x ∈ U, IntJet ⊤ (volume.restrict S) (fun x y => p (x, y)) x) := by
    evt [hp.smooth] with hp
    exact fun x hx => intJet_compact hc fun y hy => hp _ ⟨hx, hy⟩
  refine .mk' (hi.mono fun h x hx => (h x hx).reg) fun w x hx => ?_
  refine Scale.Bd.congr ?_ ((hi.and hx).mono fun h => ((h.1 _ h.2).pds w le_top).symm)
  exact (Scale.Bd.setIntegral (Ev.all hc.measure_lt_top) (K.const_bd _)
    (fun y hy => ((hp.slice hy).pds w).val hx)).mono (zero_add _).le

theorem Bound.lift {p : ℋ (E → V)} (hp : Bound K U c a p) :
    Bound K (U ×ˢ S) c a (fun z => p z.1) :=
  hp.pre (ContinuousLinearMap.fst ℝ E F) fun _ hz => hz.1

theorem Bound.of_lift {p : ℋ (E → V)}
    (hp : Bound K (U ×ˢ S) c a (fun z => p z.1)) (hs : S.Nonempty) :
    Bound K U c a p :=
  let ⟨_, hy⟩ := hs
  hp.slice (Ev.all hy)

theorem WBound.lift (hf : WBound K U c a f) (hc : IsCompact S) :
    WBound K (U ×ˢ S) c a (fun z => f z.1) where
  valid := hf.valid.mono fun h => h.fst.mono (Set.prod_mono le_rfl (Set.subset_univ _))
  test {b φ} ht hb := by
    have ht' := ht.mono fun h => h.mono (Set.prod_mono le_rfl (Set.subset_univ _))
    refine (hf.test (ht'.mono (·.integral)) ?_).congr
      ((hf.valid.and ht').mono fun h => (h.1.pair_fst h.2).symm)
    refine ((hb.mono (Set.subset_univ _)).integral hc).congr isOpen_univ ?_
    evt [ht] with ht
    exact fun _ _ => setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy =>
      by_contra fun hn => hy (ht.supp (subset_tsupport _ hn)).2

theorem WBound.of_lift {y : F}
    (hf : WBound K (U ×ˢ S) c a (fun z => f z.1))
    (ho : IsOpen U) (hy : S ∈ 𝓝 y) (hc : 0 ≤ c) : WBound K U c a f := by
  have hv : Ev (Valid U f) := by
    evt [hf.valid] with h
    exact WOn.valid fun x hx => (wAt_fst (x, y)).mp
      (h.wAt (prod_mem_nhds (ho.mem_nhds hx) hy))
  obtain ⟨ψ, hψ, _, hm⟩ := exists_test_density hy
  refine ⟨hv, fun {b φ} ht hb => ?_⟩
  have hg := ((Bound.of_test K hψ).cap hc).pre (ContinuousLinearMap.snd ℝ E F)
    (U := Set.univ) (Set.mapsTo_univ ..)
  have hx := (hb.pre (ContinuousLinearMap.fst ℝ E F) (Set.mapsTo_univ ..)).mul hg
  rw [add_zero] at hx
  have ht' := ht.mono fun h => h.tensor hψ
  refine (hf.test ht' hx).congr ?_
  evt [hv, ht'] with h ht'
  rw [h.pair_fst (ht'.mono (Set.prod_mono le_rfl (Set.subset_univ _)))]
  simp only [integral_const_mul, hm, mul_one]

/-! ## Complex oscillatory tests -/

theorem WBound.ctest (hu : WBound K U c a u) (ht : Ev (Test U r)) (hb : Bound K U c b r) :
    K.Bd (a+b) (cPair u r) := by
  have h (L : ℂ →L[ℝ] ℝ) := hu.test (ht.mono (·.clm L))
    ((hb.extend (ht.mono (·.supp))).clm L)
  have hi := (K.const_bd Complex.I).smul (h Complex.imCLM)
  rw [zero_add] at hi
  exact ((h Complex.reCLM).add hi).congr ((hu.valid.and ht).mono fun h => (h.1.cPair_eq h.2).symm)

variable {m : ℝ}

def chirp (k : ℝ) (x : ℝ) : ℂ := Complex.exp (k * x * Complex.I)

@[simp] theorem chirp_zero (k : ℝ) : chirp k 0 = 1 := by simp [chirp]

theorem chirp_add (k x y) : chirp k (x+y) = chirp k x * chirp k y := by
  simp [chirp, mul_add, add_mul, Complex.exp_add]

theorem chirp_rev (k x) : chirp k (-x) = chirp (-k) x := by simp [chirp]

theorem Bound.chirp {f : ℋ (E → ℝ)} {r : ℋ ℝ}
    (hf : Bound K U 0 0 f) (hr : K.Bd m r) (hm : 0 ≤ m) :
    Bound K U m 0 (fun x => chirp r (f x)) := by
  simpa only [Complex.ofReal_mul] using! (((Bound.const hr).mul hf).inc (add_zero _).le).phase hm

theorem pd_chirp {f : E → ℝ} (hf : DifferentiableAt ℝ f x) (r : ℝ) (i : ι) :
    pd i (fun y => chirp r (f y)) x =
      Complex.I * r * pd i f x * chirp r (f x) := by
  have h1 := (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).const_mul (r : ℂ)
  refine (pd_of i ((h1.mul_const Complex.I).cexp)).trans ?_
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, pd, chirp]
  ring

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
