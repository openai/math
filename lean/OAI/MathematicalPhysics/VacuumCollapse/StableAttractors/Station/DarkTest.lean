module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.DarkTransform
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.DarkVacuum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Bending
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Detector.SecondBeatDetector
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ

/-!
# Local tests of kernel darkness ([V] J1,J6)

A sky reading model at ordinary lobby ports (`Model`) suffices.
First these readings yield an interpretation of darkness by sky
detectors on the actual kernel transforms. Then:

* If dark, local linearity on ordinary ports follows from the
  sphere Hessian lemma in its parameter-dependent form.
  This extends by density wherever the transform is smooth.
* Local linearity implies a system of vertical minor tests
  (`listen`), written distributionally. And the minor tests
  imply darkness already if imposed on ordinary ports.
  Indeed, sky detector evaluations of the transform are then
  proportional to evaluations on the time component of the
  covector, so vanish by sky affinity.

Uses `Bending` (parsing linearity and extending it), `Detector`
(parametric sphere lemma), `Routes`, and `DarkTransform` for
validity and transport.

This file completes the internal test arguments; see `Dark` and
`RayTests` for application.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.DarkTest

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Beat.Extensions

open Filter Topology Set Kernel ER Beat Veil Weak

variable {c : Source.Config} {s : Station c} {z : Z} {p : Port} {x : Pt} {R : ℝ}

/-! ## Vertical minors

For projective linearity of transform y, use minors with the
vertical Hessian of b, the time component of momentum. -/

-- Mirrors `vert`, `listen` of RayTests here for general b.

public abbrev Pair := Fin 3 × Fin 3

@[expose] public def partial2 (i : Pair) (y : Z → ℝ) :=
  pd (.inr i.1) (pd (.inr i.2) y)

@[expose] public def minor (b : Z → ℝ) (i j : Pair) (y : Z → ℝ) :=
  partial2 i b * partial2 j y - partial2 j b * partial2 i y

@[expose] public def Silent (s : Station c) (y : 𝒲 (Z → ℝ)) (z : Z) : Prop :=
  ∀ i j, WEq (minor (fun a => a.q s.glass 0) i j y) 0 z

variable {b Y : Z → ℝ}

lemma minor_congr {u v : 𝒲 (Z → ℝ)} (h : WEq u v z)
    (hb : ∀ᶠ y in 𝓝 z, CAt ⊤ b y) (i j : Pair) :
    WEq (minor b i j u) (minor b i j v) z := by
  have a (i) : ∀ᶠ y in 𝓝 z, CAt ⊤ (partial2 i b) y :=
    hb.mono fun _ hy => (hy.pd (l := ⊤) _ (by simp)).pd _ (by simp)
  exact (((h.pd _).pd _).smul (a i)).sub (((h.pd _).pd _).smul (a j))

lemma slice (h : CAt ⊤ Y z) (i : Pair) :
    partial2 i Y z = pds [i.1, i.2] (fun q => Y (z.1, q)) z.2 :=
  (pds_right [i.1, i.2] (h.lower le_top)).symm

-- Contracting momentum against any vector field produces proportional
-- Hessians: height component contributes a multiple and spatial momentum
-- is killed by two vertical derivatives.

lemma slice_linear (hb : CAt ⊤ b z) (hy : CAt ⊤ Y z)
    (a : Pt) (e : ∀ q, Y (z.1, q) = headQ b (z.1, q) ⬝ᵥ a) (i : Pair) :
    partial2 i Y z = partial2 i b z * a 0 := by
  rw [slice hy, slice hb]
  let M := ((dotCLM (Fin 4)).flip a).comp
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  have me (r) (q) : M (r, q) = X.cons r q ⬝ᵥ a := rfl
  let f := fun q => b (z.1, q)
  have ef : (fun q => Y (z.1, q)) = fun q => M (f q, id q) := funext e
  have gf : CAt (↑[i.1, i.2].length) f z.2 :=
    (hb.lower le_top).bafter (contDiffAt_const.prodMk contDiffAt_id) rfl
  rw [ef, pds_clm M _ (gf.prodMk contDiffAt_id), pds_prod _ gf contDiffAt_id, me]
  have zero : pds [i.1, i.2] id z.2 = 0 := by
    change pd _ (pd _ (fun x => x)) _ = _
    rw [show pd i.2 (fun x => x) = _ from funext (fun _ => pd_id _), pd_const]
  rw [zero]
  conv_lhs => rw [← X.cons_tail a, X.dot_cons, zero_dotProduct, add_zero]

lemma silent_of_linear {w : 𝒲 TenF} {y : 𝒲 (Z → ℝ)}
    (hu : Dark.Valid ⟨s.orbit.pull, w, y⟩ z)
    (hl : Dark.Linear ⟨s.orbit.pull, w, y⟩ z) :
    Silent s y z := by
  obtain ⟨a, _, e⟩ := hl
  let b := timeQ s.glass
  let f := qX s.orbit.pull a
  have hb : ∀ᶠ k in 𝓝 z, CAt ⊤ b k := hu.bend.mono fun _ h => h.1
  have gf : WEq y f z := e
  intro i j
  have g := minor_congr gf hb i j
  apply g.trans
  refine g.right.eq ?_
  filter_upwards [hb, gf.right.near] with k hk hf
  intro tick
  have p := slice_linear hk hf.smooth (a k.1) (fun _ => rfl)
  rw [minor, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, p, p, Pi.zero_apply]
  ring

/-- Vertical Hessian, in bilinear map form. -/
def vh (Y : Z → ℝ) (z : Z) :=
  fderiv ℝ (fderiv ℝ (fun p => Y (z.1, p))) z.2

lemma entry (hy : CAt ⊤ Y z) (i : Pair) :
    vh Y z (axis _ i.1) (axis _ i.2) = partial2 i Y z := by
  have r : CAt (↑[i.1, i.2].length) (fun q => Y (z.1, q)) z.2 :=
    (hy.lower le_top).bafter (contDiffAt_const.prodMk contDiffAt_id) rfl
  rw [slice hy, pds_eq_iter _ r]
  symm; exact iteratedFDeriv_two_apply ..

lemma clm_ext {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : X 3 →L[ℝ] F} (e : ∀ i, A (axis _ i) = B (axis _ i)) : A = B :=
  ContinuousLinearMap.ext fun x => by rw [← Axes.expansion x]; simp only [map_sum, map_smul, e]

lemma proportional (hb : bent b z) (hy : CAt ⊤ Y z)
    (h : ∀ i j, minor b i j Y z = 0) :
    ∃ r : ℝ, vh Y z = r • vh b z := by
  obtain ⟨i, hi⟩ : ∃ i, partial2 i b z ≠ 0 := by
    by_contra! h0
    exact hb.2 (Finset.sum_eq_zero fun i _ => h0 (i, i))
  refine ⟨partial2 i Y z / partial2 i b z, clm_ext fun j => clm_ext fun k => ?_⟩
  rw [smul_apply, smul_apply, entry hy (j, k), entry hb.1 (j, k),
    smul_eq_mul, mul_comm, ← mul_div_assoc, eq_div_iff hi, mul_comm]
  exact sub_eq_zero.mp (h i (j, k))

-- In the detector evaluation, angular directions become vertical ones
-- via the linear change to phase spatial momentum (`skyMom`).

lemma test_hessian (hg : Temporal (s.glass x)) (d : Detector) (Y : Z → ℝ) :
    d.test (fun q => Y (Z.ofPort s.glass (x, q))) =
      vh Y (Z.ofPort s.glass (x, d.d))
        ((s.glass x).skyMom d.b) ((s.glass x).skyMom d.c) := by
  let L : X 3 ≃L[ℝ] X 3 := LinearEquiv.toContinuousLinearEquiv {
    toFun := (s.glass x).skyMom
    invFun := fun q => (Z.sky (x, q) s.glass).2
    left_inv := fun q => congrArg Prod.snd (Z.sky_ofPort (p := (x, q)) hg)
    right_inv := fun q => congrArg Prod.snd (Z.ofPort_sky (z := (x, q)) hg)
    map_add' := by intro a b; rw [hg.skyMom, hg.skyMom, hg.skyMom, Mat.mv_add]
    map_smul' := by intro a b; rw [hg.skyMom, hg.skyMom, Mat.mv_smul]; rfl }
  have e := L.iteratedFDerivWithin_comp_right (fun q => Y (x, q)) uniqueDiffOn_univ
    (mem_univ (L d.d)) 2
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at e
  change d.test ((fun q => Y (x, q)) ∘ L) = _
  rw [Detector.test, e]
  exact iteratedFDeriv_two_apply (𝕜 := ℝ) (fun q => Y (x, q)) (L d.d)
    (fun i => L (![d.b, d.c] i))

lemma test_of_silent {d : Detector} (hd : d.Good) {u : 𝒲 (Z → ℝ)}
    (he : WEq u Y (Z.ofPort s.glass (x, d.d))) (hx : x ∈ s.clear)
    (h : Silent s u (Z.ofPort s.glass (x, d.d))) :
    d.test (fun q => Y (Z.ofPort s.glass (x, q))) = 0 := by
  let : Tick := ⟨0⟩
  let b := timeQ s.glass
  let z := Z.ofPort s.glass (x, d.d)
  have hg := clear_temporal hx
  have hz : z.2 ≠ 0 := hg.temporal.skyMom_ne (ne_zero_of_mem_shell hd.d)
  have bn : bent b z := bent_of_temporal hg hz
  have br : ∀ᶠ v in 𝓝 z, CAt ⊤ b v := by
    filter_upwards [continuousAt_fst.eventually (open_clear.eventually_mem hx),
      continuousAt_snd.eventually_ne hz] with v a e
    exact timeQ_reg (clear_temporal a) e
  have bt : d.test (fun q => b (Z.ofPort s.glass (x, q))) = 0 := by
    have g := Z.ofPort_reg (p := (x, d.d)) hg
    have r := (bn.1.bafter g rfl).comp d.d
      ((contDiffAt_const (c := x)).prodMk contDiffAt_id)
    refine DarkVacuum.test_skyQ hd r (s.glass x) (Pi.single 0 (-1)) ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    change Ray.cov (s.glass x) 0 ((s.glass x).skyMom q) 0 = _
    rw [hg.temporal.cov_skyMom hq]
    simp
  have m (i j) : minor b i j Y z = 0 :=
    ((minor_congr he br i j).symm.trans (h i j)).fixed
  obtain ⟨r, prop⟩ := proportional bn he.right.smooth m
  rw [test_hessian hg.temporal] at bt ⊢
  rw [prop, smul_apply, smul_apply, bt, smul_zero]

/-! ## Ordinary lobby ports -/

lemma unit_ordinary (hne : p.2 ≠ 0) :
    s.Ordinary R p.unit ↔ s.Ordinary R p := by
  have a : s.launch p.unit = s.launch p := by simp [launch, Port.unit, ang_ang]
  have b : s.past p.unit = s.past p := by unfold past; rw [a]; rfl
  have c : s.cross p.unit = s.cross p := by unfold cross; rw [a]; rfl
  have un : p.unit.2 ≠ 0 := ne_zero_of_mem_shell (ang_mem hne)
  constructor
  · rintro ⟨h, g⟩
    exact ⟨⟨h.rad, hne, b ▸ h.past⟩, ⟨g.rad, hne, c ▸ g.cross⟩⟩
  · rintro ⟨h, g⟩
    exact ⟨⟨h.rad, un, by rw [b]; exact h.past⟩, ⟨g.rad, un, by rw [c]; exact g.cross⟩⟩

-- Perturb off finitely many exceptional angles.

lemma angular_freq {S : Set (X 3)} (h : S.Finite) {p : X 3} (hp : p ≠ 0) :
    ∃ᶠ q in 𝓝 p, ang q ∉ S := by
  by_contra! hn
  let L := Submodule.span ℝ {ang p}
  have top : L = ⊤ := by
    refine L.eq_top_of_nonempty_interior' ⟨p, mem_interior_iff_mem_nhds.mpr ?_⟩
    have a : ang p ∈ (S \ {ang p})ᶜ := by simp
    filter_upwards [hn, (continuousAt_ang hp)
      (h.sdiff.isClosed.isOpen_compl.mem_nhds a)] with q hq e
    have b : ang q = ang p := by_contra fun he => e ⟨hq, he⟩
    exact len_smul_ang q ▸ L.smul_mem _ (b.symm ▸ Submodule.subset_span rfl)
  have i : Module.finrank ℝ L = 1 :=
    finrank_span_singleton (ne_zero_of_mem_shell (ang_mem hp))
  rw [top] at i
  simp [X] at i

section

variable [c.Ready] (hs : s.Good) (hl : s.Lobby R)
include hs hl

lemma frequent (hz : Launch R z) :
    ∃ᶠ y in 𝓝 z, s.Ordinary R (y.sky s.glass) := by
  let p := z.sky s.glass
  have hp := hz.sky_ne hs hl
  have hg := clear_temporal (hz.clear hs hl)
  have r := (Z.ofPort_reg (p := p) hg).continuousAt.tendsto
  rw [show Z.ofPort s.glass p = z by exact Z.ofPort_sky hg.temporal] at r
  have a : Tendsto (fun q => Z.ofPort s.glass (z.1, q)) (𝓝 p.2) (𝓝 z) :=
    r.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  intro hn
  refine angular_freq (hl.ordinary_cofinite hs hz.rad) hp ?_
  filter_upwards [a.eventually hn, eventually_ne_nhds hp] with q hq ne
  rw [Z.sky_ofPort (p := (z.1, q)) hg.temporal] at hq
  exact fun he => he ⟨ang_mem ne, fun hu => hq ((unit_ordinary ne).mp hu)⟩

lemma launch (ho : s.Ordinary R p) : Launch R (Z.ofPort s.glass p) :=
  ⟨ho.1.rad, (clear_temporal (hl.clear hs (le_of_lt ho.1.rad))).temporal.skyMom_ne ho.1.ne⟩

lemma temp (ho : s.Ordinary R p) : TemporalAt ⊤ s.glass p.1 :=
  clear_temporal ((launch hs hl ho).clear hs hl)

lemma sky (ho : s.Ordinary R p) :
    (Z.ofPort s.glass p).sky s.glass = p :=
  Z.sky_ofPort (temp hs hl ho).temporal

lemma forward (ho : s.Ordinary R p) :
    ForwardSky s R (Z.ofPort s.glass p) := by
  rw [(launch hs hl ho).forward_iff hs hl, sky hs hl ho]
  exact ho.1

lemma away {D} (hc : Covers s D) (ho : s.Ordinary R p) :
    Away s D (Z.ofPort s.glass p) := by
  have l := launch hs hl ho
  have d : Dry s (Z.ofPort s.glass p) := by
    unfold Dry
    rw [l.cross_sky hs hl, sky hs hl ho]
    exact fun e => ho.2.cross (e.symm ▸ hs.north_pole)
  obtain ⟨t, ht, a, b⟩ := ((l.flying hs hl).across hs d hc).exists
  exact ⟨t, ((l.flying hs hl).gt hs).trans ht, a, b⟩

end

/-! ## Sky model -/

def angular (s : Station c) (Y : Z → ℝ) (p : Port) :=
  Y (Z.ofPort s.glass p)

/-- Common interpretation of darkness for both directions. All assumptions
are on ordinary ports only. There the transform `y` is represented by `Y`.
Transform values are homogeneous of degree one. Finally `detector` says
darkness of this input is equivalent to vanishing of detector evaluations
on `Y` itself. -/
structure Model (s : Station c) (R : ℝ) (y : 𝒲 (Z → ℝ)) (Y : Z → ℝ) (dark : Prop) : Prop where
  read {p : Port} : s.Ordinary R p → WEq y Y (Z.ofPort s.glass p)
  radial {p : Port} : s.Ordinary R p →
    angular s Y p = len p.2 * angular s Y p.unit
  detector : dark ↔
    ∀ x (d : Detector), d.Good → s.Ordinary R (x, d.d) →
      d.test (fun q => angular s Y (x, q)) = 0

variable [c.Ready] (hs : s.Good) (hl : s.Lobby R)
include hs hl

lemma angular_reg {y : 𝒲 (Z → ℝ)} (ho : s.Ordinary R p)
    (e : WEq y Y (Z.ofPort s.glass p)) :
    CAt ⊤ (angular s Y) p :=
  letI : Tick := ⟨0⟩
  e.right.smooth.comp p (Z.ofPort_reg (temp hs hl ho))

-- Prove the model by comparison with the physical response `A`.
-- The scaling relation `response`, with a nonzero normalization `k`
-- independent of direction at each event, determines homogeneity.
-- To relate detector evaluations just compare on the sphere.

lemma model_of {y : 𝒲 (Z → ℝ)} {dark : Prop}
    (read : ∀ {p}, s.Ordinary R p → WEq y Y (Z.ofPort s.glass p))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Port → E) (L : E →L[ℝ] ℝ) (k : Pt → ℝ)
    (response : ∀ {p}, s.Ordinary R p →
      k p.1 ≠ 0 ∧ k p.1 * angular s Y p = len p.2 * L (A p))
    (reg : ∀ {p}, s.Ordinary R p → CAt ⊤ A p)
    (unit : ∀ {p}, s.Ordinary R p → A p.unit = A p)
    (test : dark ↔ ∀ x (d : Detector), d.Good → s.Ordinary R (x, d.d) →
      L (d.test (fun q => A (x, q))) = 0) :
    Model s R y Y dark where
  read := read
  radial {p} ho := by
    have e := (response ((unit_ordinary ho.1.ne).mpr ho)).2
    rw [unit ho, show len p.unit.2 = 1 from len_ang ho.1.ne, one_mul] at e
    apply mul_left_cancel₀ (response ho).1
    rw [(response ho).2, ← e]; change _ = k p.unit.1 * _
    ring
  detector := by
    rw [test]
    refine forall_congr' fun x => forall_congr' fun d => forall_congr' fun hd =>
      forall_congr' fun ho => ?_
    let scale := k x • ContinuousLinearMap.id ℝ ℝ
    have id : CAt ⊤ (fun q => (x, q)) d.d :=
      contDiffAt_const.prodMk contDiffAt_id
    have a := (reg ho).comp d.d id
    have b := (angular_reg hs hl ho (read ho)).comp d.d id
    have e : d.test (scale ∘ fun q => angular s Y (x, q)) =
        d.test (L ∘ fun q => A (x, q)) := by
      refine shell_hessian_congr hd.d
        ((scale.contDiff.contDiffAt.comp _ b).of_le (WithTop.coe_le_coe.mpr le_top))
        ((L.contDiff.contDiffAt.comp _ a).of_le (WithTop.coe_le_coe.mpr le_top))
        ?_ hd.db hd.dc hd.bc
      filter_upwards [self_mem_nhdsWithin,
        (id.continuousAt.eventually (hl.ordinary_near hs ho)).filter_mono
          nhdsWithin_le_nhds] with q hq h
      exact (response h).2.trans (by rw [show len q = 1 from hq]; exact one_mul _)
    simp only [Function.comp_def] at a b
    rw [DarkVacuum.test_map _ _ a, DarkVacuum.test_map _ _ b] at e
    rw [← e]
    exact mul_eq_zero_iff_left (response ho).1

open DarkTransform

lemma model_in (b : s.U) :
    Model s R (s.forward b).y (s.incoming (s.unstableField b)) (b ∈ s.inDark R) := by
  refine model_of hs hl (fun ho => (forward_valid hs hl b (forward hs hl ho)).transform.refl)
    s.C (ContinuousLinearMap.apply ℝ ℝ b) (fun _ => -1) ?_
    (fun ho => (hs.system hl).C_smooth ho.1) (fun ho => (hs.system hl).C_unit ho.1)
    mem_inDark
  intro p ho
  have hp := sky hs hl ho
  refine ⟨by norm_num, ?_⟩
  change -1 * _ = len p.2 * s.C p b
  rw [angular, lobby_in hs hl b (launch hs hl ho) (hp.symm ▸ ho.1), hp,
    neg_one_mul, neg_neg]

lemma model_out (v : s.U →L[ℝ] ℝ) :
    Model s R (s.backward v).y (wread (s.backward v).y) (v ∈ s.outDark R) := by
  refine model_of hs hl ?_ s.B v (factor s) ?_
    (fun ho => (hs.system hl).B_smooth ho.2) (fun ho => (hs.system hl).B_unit ho.2)
    mem_outDark
  · intro p ho
    have f := (launch hs hl ho).flying hs hl
    exact backward_read hs hl v (away hs hl covers_clear ho) (flying_iff.mp f).2.ne
  · intro p ho
    have hp := sky hs hl ho
    have e := lobby_out hs hl v (launch hs hl ho) (hp.symm ▸ ho.2)
    rw [hp] at e
    exact ⟨factor_ne ((launch hs hl ho).clear hs hl), e⟩

/-! ## From sky affine to linear on the cone -/

-- Affine functional of angle for unit sky directions becomes, after
-- radial extension, contraction of phase momentum with a vector field.

def vector (s : Station c) (a : VecF) (x : Pt) :=
  (s.glass x).skyFrame.mv (X.cons (-a x 0) (X.tail (a x)))

omit [c.Ready] hs hl in
lemma vector_eval (a : VecF) (hg : Temporal (s.glass z.1))
    (hne : (z.sky s.glass).2 ≠ 0) :
    qX s.orbit.pull (vector s a) z =
      len (z.sky s.glass).2 * (a z.1 ⬝ᵥ X.cons 1 (ang (z.sky s.glass).2)) := by
  let r := len (z.sky s.glass).2
  let d := ang (z.sky s.glass).2
  have hr : 0 < r := len_pos.mpr hne
  have p : (s.glass z.1).skyMom d = r⁻¹ • z.2 :=
    congrArg Prod.snd (Z.ofPort_unit_sky hg)
  have e := hg.cov_skyMom (ang_mem hne)
  change Ray.cov _ 0 ((s.glass z.1).skyMom d) = -(s.glass z.1).skyQ d at e
  rw [p] at e
  have m := Ray.cov_dil (s.glass z.1) 0 (inv_pos.mpr hr).le z.2
  rw [mul_zero, e] at m
  have q : z.q (tensor s.orbit.pull) = r • (-(s.glass z.1).skyQ d) := by
    rw [m, smul_inv_smul₀ hr.ne']; rfl
  rw [qX, vector, q, smul_dotProduct, neg_dotProduct, ← Mat.dot_tp_mv,
    hg.skyQ_frame, X.dot_cons]
  change r * -_ = r * (_ ⬝ᵥ X.cons 1 d)
  conv_rhs => rw [← X.cons_tail (a z.1), X.dot_cons]
  rw [dotProduct_neg]
  ring

namespace Model

variable {w : 𝒲 TenF} {y : 𝒲 (Z → ℝ)} {dark : Prop}
  (m : Model s R y Y dark)
include m

lemma linear_ordinary (hdark : dark) (hz : Launch R z) (ho : s.Ordinary R (z.sky s.glass)) :
    ∃ a : VecF, WEq y (qX s.orbit.pull a) z := by
  let p := z.sky s.glass
  have hu := hl.ordinary_near hs ((unit_ordinary ho.1.ne).mpr ho)
  obtain ⟨a, _, ea⟩ := Detector.sky_affine (x := p.1) (ang_mem ho.1.ne)
    (hu.mono fun _ hv => angular_reg hs hl hv (m.read hv)) <|
    hu.mono fun v hv d e hd => (m.detector.mp hdark v.1 d hd (by rw [e]; exact hv))
  have hg := clear_temporal (hz.clear hs hl)
  have cy := m.read ho
  rw [Z.ofPort_sky hg.temporal] at cy
  refine ⟨vector s a, cy.trans (cy.right.eq ?_)⟩
  have c := (Z.sky_reg hg).continuousAt
  have u : Tendsto (fun q : Z => (q.sky s.glass).unit) (𝓝 z) (𝓝 p.unit) :=
    c.fst.prodMk_nhds ((continuousAt_ang ho.1.ne).tendsto.comp c.snd)
  filter_upwards [u.eventually ea, hz.near, c.eventually (hl.ordinary_near hs ho)]
    with v e hv h
  have r := m.radial h
  have gv := (clear_temporal (hv.clear hs hl)).temporal
  rw [e (ang_mem h.1.ne), angular, Z.ofPort_sky gv] at r
  intro tick
  rw [vector_eval _ gv h.1.ne]
  exact r

lemma linear (hdark : dark)
    (hv : Dark.Valid ⟨s.orbit.pull, w, y⟩ z)
    (hy : Dark.Smooth ⟨s.orbit.pull, w, y⟩ z)
    (hr : Cyl.rad z.1 < R) :
    Dark.Linear ⟨s.orbit.pull, w, y⟩ z := by
  have l : Launch R z := ⟨hr, hv.nonzero⟩
  apply Dark.smooth_linear hy hv
  filter_upwards [l.near] with v h
  refine ((frequent hs hl h).and_eventually h.near).mono fun u ⟨ho, hu⟩ => ?_
  obtain ⟨a, e⟩ := linear_ordinary hs hl m hdark hu ho
  exact ⟨a, e⟩

lemma of_silent (h : ∀ p, s.Ordinary R p → Silent s y (Z.ofPort s.glass p)) :
    dark :=
  m.detector.mpr fun _ _ hd ho =>
    test_of_silent hd (m.read ho) ((launch hs hl ho).clear hs hl) (h _ ho)

end Model

/-! ## Exports -/

public lemma linear_in {b : s.U} (h : ForwardSky s R z) (hr : Cyl.rad z.1 < R)
    (hd : b ∈ s.inDark R) : (s.forward b).Linear z :=
  let v := forward_valid hs hl b h
  Model.linear hs hl (model_in hs hl b) hd v ⟨_, v.transform.refl⟩ hr

public lemma linear_out {v : s.U →L[ℝ] ℝ} (h : ∃ t, s.Exit (z.sky s.glass) t)
    (hr : Cyl.rad z.1 < R) (hd : v ∈ s.outDark R) :
    (s.backward v).Linear z :=
  Model.linear hs hl (model_out hs hl v) hd (backward_valid hs hl v h)
    ⟨_, backward_read hs hl v (exit_sky_iff.mp h) (hl.inside hs hr.le).ne⟩ hr

public lemma in_iff (b : s.U) :
    b ∈ s.inDark R ↔ ∀ z, ForwardSky s R z → Cyl.rad z.1 < R →
      Silent s (s.forward b).y z := by
  constructor
  · intro hd z h hr
    exact silent_of_linear (forward_valid hs hl b h) (linear_in hs hl h hr hd)
  · intro h
    exact Model.of_silent hs hl (model_in hs hl b)
      (fun _ ho => h _ (forward hs hl ho) ho.1.rad)

public lemma out_iff {D} (hc : Covers s D) (hd : D ⊆ s.clear)
    (v : s.U →L[ℝ] ℝ) :
    v ∈ s.outDark R ↔ ∀ z, Away s D z → Cyl.rad z.1 < R →
      Silent s (s.backward v).y z := by
  constructor
  · intro hv z h hr
    have e := exit_sky_iff.mpr (h.subset hd)
    exact silent_of_linear (backward_valid hs hl v e) (linear_out hs hl e hr hv)
  · intro h
    exact Model.of_silent hs hl (model_out hs hl v)
      (fun _ ho => h _ (away hs hl hc ho) ho.1.rad)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.DarkTest
