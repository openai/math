module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.DriveAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Amplify
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Similarity.CycleSimilarityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.DensitySimilarity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Section.Probe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Mixer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp

set_option autoImplicit false

/-!
# Similarities to build tangents

Two constructions of tangent solutions, for

* averaging rotated ones (`mix`). The spherical solution needn't be
  symmetric in the cap. So, rotate only the equations before the cap;
* a tangent that increases horizon height (`raise`), by differentiating
  spatial dilation.

In both cases, the gauge and cap stress components are free within
the allowance (cap stress symmetric, supported on or beyond the lip).
Regenerate them from the other fields and check stress conservation
by Bianchi minus matter conservation, all linearized. The restricted
equation check is an intermediate step: it ensures we satisfy Einstein
before the cap (so regenerated stress has right support), and can
satisfy gas equations (for mixing: by regenerating brightness beyond
the lip).

See `Pull` for the underlying regularity argument
on Canvas.
-/

open Drive Cyl Red Solve Filter Topology
open scoped Accelerate FastAdditive FastGear

namespace Mixer

/-! ## Restrictions of the equations -/

/-- Check
* Einstein before the cap,
* brightness equation in region Ω (before the cap, or everywhere),
* brightness launch equation.
-/
def test (Ω : X 4 → Prop) :
    Frame.Error →ₗ[ℝ] ((Subtype Early → Mat 4) × (Subtype Ω → X 3 → ℝ) × (X 6 → ℝ)) where
  toFun e := (fun x => e.1 x, fun x => e.2.2.2.1 x, e.2.2.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma test_cv {n : ℕ∞} {e : ℋ Frame.Error} {e₀} (h : Gear.Freeze n e e₀) (Ω) :
    Cv (test Ω e) (test Ω e₀) :=
  (tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mp h.fst.cv_field _).prodMk_nhds
    ((tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mp h.snd.snd.snd.fst.cv_br _).prodMk_nhds
      h.snd.snd.snd.snd.cv_field)

lemma early_zero {u : Frame} (h : u.Allowed false lip) {x} (hx : Early x) : u.S x = 0 :=
  by_contra fun e => hx.not_ge (h.1.2.supp e)

def matter (u v : Frame) := dmom u.g v.g u.b + mom u.g v.b

variable {a : Model}

lemma test_iff {Ω} {n : ℕ} (v : Canvas n) :
    test Ω (a.u.derr v.frame) = 0 ↔
      (∀ x, Early x → dE a.u.g v.g x = matter a.u v.frame x) ∧
      (∀ x, Ω x → Red.tr a.u.g v.frame.b x = -dtr a.u.g v.g a.u.b x) ∧
      initial v.frame.b = 2 * a.u.β * v.frame.β := by
  rw [Prod.ext_iff, Prod.ext_iff, ← a.packed_iff v.has.rep]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · rw [funext_iff, Subtype.forall]
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    change _ - v.frame.S x = 0 ↔ _
    rw [early_zero v.adm.2.2 hx, sub_zero]
    exact sub_eq_zero
  · rw [funext_iff, Subtype.forall]
    exact forall_congr' fun _ => forall_congr' fun _ => neg_eq_iff_add_eq_zero.symm.trans eq_comm

/-! ## Regenerate commands -/

def stress (u v : Frame) := dE u.g v.g - matter u v

def finish (u v : Frame) : Frame := ((v.g, v.β, C v.g, stress u v), v.b)

lemma finish_css {u v : Frame} (x : Gear.CSS u) (c : Gear.CSS v) : Gear.CSS (finish u v) := by
  refine (c.fst.fst.prod (c.fst.snd.fst.prod (Gear.CSS.prod ?_ ?_))).prod c.snd
  · intro t ht
    rw [← C_scale ht, c.fst.fst t ht]
  · intro t ht
    rw [stress, matter, Gear.scale_sub, Gear.scale_add, ← dE_scale ht,
      ← dmom_scale, ← mom_scale, x.fst.fst t ht, x.snd t ht, c.fst.fst t ht, c.snd t ht]

lemma matter_freeze {n : ℕ∞} {u v : ℋ Frame} {u₀ v₀}
    (h : Gear.Freeze n u u₀) (k : Gear.Freeze n v v₀)
    (t : Ev (Temp u.g)) (t₀ : Temp u₀.g) :
    Gear.Freeze n (matter u v) (matter u₀ v₀) :=
  (h.metric.dmom t t₀ k.metric h.bright).add (h.metric.mom t t₀ k.bright)

lemma finish_freeze {n : ℕ∞} {u v : ℋ Frame} {u₀ v₀}
    (h : Gear.Freeze (n+2) u u₀) (k : Gear.Freeze (n+2) v v₀)
    (t : Ev (Temp u.g)) (t₀ : Temp u₀.g)
    (s : Ev v.g.Symm) (s₀ : v₀.g.Symm) :
    Gear.Freeze n (finish u v) (finish u₀ v₀) := by
  have stress := (h.metric.dE t t₀ k.metric s s₀).sub
    ((matter_freeze h k t t₀).lower le_self_add)
  have c := (k.metric.lower (show n+1 ≤ n+2 by gcongr; decide)).C
  have w := k.lower le_self_add
  exact (w.metric.prod (w.beta.prod (c.prod stress))).prod w.bright

lemma four : (4:ℕ∞) ≤ a.p := by exact_mod_cast (by have := a.big; omega : 4 ≤ a.p)

lemma p₂ : (a.p:ℕ∞)+2 ≤ a.q := by exact_mod_cast (by unfold Model.q; omega : a.p+2 ≤ a.q)

lemma four_q : (4:ℕ∞) ≤ a.q := (four.trans le_self_add).trans p₂

lemma two_q : (2:ℕ∞) ≤ a.q := le_add_self.trans p₂

lemma gas {n : ℕ} (v : Canvas n) (big : 6 ≤ n) : Gas 4 v.frame.b :=
  br_gas (by decide) (v.has.snd.lower (by exact_mod_cast big))

lemma D_minus {g h m : Met} (r : Gear.C 1 h) (s : Gear.C 1 m) :
    D g (h-m) = D g h - D g m := by
  funext x
  simpa [sub_eq_add_neg] using D_lin (g := g) 1 (-1) (r.2 x) (s.2 x)

lemma dD_minus (g h m k : Met) :
    dD g h (m-k) = dD g h m - dD g h k := by
  ext; simp [dD, mul_sub, Finset.sum_sub_distrib]

-- Bianchi minus matter conservation.

lemma conserve (v : Canvas (a.p+10)) (r : Gear.C 4 v.frame)
    (w : Red.tr a.u.g v.frame.b = -dtr a.u.g v.g a.u.b) :
    dD a.u.g v.g a.u.S + D a.u.g (stress a.u v.frame) = 0 := by
  have s := v.adm.2.2.1.1
  have h := a.reg.freeze.lower four_q
  have e := h.metric.dE (n := 2) (Ev.all a.temp) a.temp r.freeze.metric (Ev.all s) s
  have m := matter_freeze h r.freeze (Ev.all a.temp) a.temp
  have base : a.u.S = E a.u.g - mom a.u.g a.u.b :=
    (sub_eq_zero.mp (congrArg Prod.fst a.seed.solved)).symm
  rw [stress, D_minus (e.reg₀.lower (by decide)) (m.reg₀.lower (by decide)), base, dD_minus]
  funext x
  have tmp := fun hx : x ≠ 0 => (a.tempAt hx).of_le four_q
  have b := dBianchi (fun hx => (tmp hx).metricAt) (r.fst.fst.2 x)
    (fun _ => Eventually.of_forall s)
  have d := D_dmom (fun hx => (tmp hx).of_le (by decide))
    (fun hx => (r.fst.fst.2 x hx).lower (by decide)) s a.gas
    (thaws_const.mp (h.bright.lower (by decide)).br) (gas v (by omega)) (congrFun a.flowZero x)
  rw [w] at d
  simp only [Pi.neg_apply, add_neg_cancel, mul_zero, zero_smul, MeasureTheory.integral_zero] at d
  rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply]
  rw [add_comm, sub_add_sub_comm]
  exact sub_eq_zero.mpr (b.trans d.symm)

lemma finish_ok (v : Canvas (a.p+10)) (h : test (fun _ => True) (a.u.derr v.frame) = 0) :
    Admissible a.p (finish a.u v.frame) ∧ a.u.derr (finish a.u v.frame) = 0 := by
  obtain ⟨g, w, i⟩ := (test_iff v).mp h
  have wind : Red.tr a.u.g v.frame.b = -dtr a.u.g v.g a.u.b := funext fun x => w x trivial
  have s := v.adm.2.2.1.1
  have r : Gear.C (a.p+2) v.frame := by
    simpa using v.has.c (n := a.p+2) (by push_cast; linarith only)
  constructor
  · have css := finish_css a.seed.css v.css
    have reg := finish_freeze (a.reg.freeze.lower p₂) r.freeze
      (Ev.all a.temp) a.temp (Ev.all s) s
    refine ⟨reg.reg₀.has css.periodic, css, ⟨s, ?_, ?_, nofun⟩, nofun⟩
    · have e := dE_symm (a.reg.fst.fst.lower two_q) a.temp
        (r.fst.fst.lower le_add_self) s
      intro x i j
      exact congrArg₂ (·-·) (e x i j)
        (congrArg₂ (·+·) (dmom_symm x i j) (mom_symm x i j))
    · intro x hx
      exact by_contra fun hn => hx (sub_eq_zero.mpr (g x (lt_of_not_ge hn)))
  exact Prod.ext (sub_self _) (Prod.ext (sub_self _)
    (Prod.ext (conserve v (r.lower (four.trans le_self_add)) wind)
      (Prod.ext (neg_eq_iff_add_eq_zero.mp wind.symm) ((a.packed_iff v.has.rep).mpr i))))

-- If we only have the localized test, first regenerate the brightness;
-- by the barrier it is unchanged where it matters.

lemma realize (v : Canvas (a.p+20)) (h : test Early (a.u.derr v.frame) = 0) :
    v.g ∈ a.kernel.map metricPart := by
  obtain ⟨g, w, i⟩ := (test_iff v).mp h
  have big : 20 ≤ a.p+10 := by have := a.big; omega
  have lt : (↑(a.p+10 : ℕ) : ℝ) + 1 ≤ ↑(a.p+20 : ℕ) := by push_cast; linarith only
  have safe := (le_add_of_nonneg_right zero_le_one).trans lt
  have l : a.p+10 ≤ a.q := by unfold Model.q; omega
  let d := dbright a.u.cell v.frame.cell
  obtain ⟨hd, launch, wind, -⟩ := (a.room.lower l).dbright_spec big
    (a.βhas.lower (by exact_mod_cast l))
    (a.bright_has.lower (by gcongr))
    (v.has.fst.fst.lower lt) (v.has.fst.snd.fst.lower safe)
  rw [a.bright_eq] at wind
  have rays : a.Rays v.frame.cell.g v.frame.cell.β d := ⟨launch, wind⟩
  let u : Canvas (a.p+10) :=
    ⟨(v.frame.cell, d),
      (v.has.fst.lower safe).prod hd,
      v.css.fst.prod (rays.css v.css.fst.fst v.css.fst.snd.fst
        (hd.lower (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) a.p]))),
      v.adm.2.2.1, nofun⟩
  have same := a.room.early_eq a.large a.barrier (gas u (by omega)) (gas v (by omega))
    (fun x hx => (congrFun wind x).trans (w x hx).symm) (launch.trans i.symm)
  have hv : test (fun _ => True) (a.u.derr u.frame) = 0 := by
    refine (test_iff u).mpr ⟨fun x hx => (g x hx).trans ?_, fun x _ => congrFun wind x, launch⟩
    rw [matter, matter, Pi.add_apply, Pi.add_apply, mom, mom, same x hx]
  obtain ⟨ok, done⟩ := finish_ok u hv
  exact ⟨⟨_, ok⟩, done, rfl⟩

/-! ## Mixing by rotations -/

open Similarity

-- Locality facts for rotating only on the region Early.

variable {x : X 4}
section local_eq
variable {g g' : Met} {b b' : Br}

lemma locMom (e : g x = g' x) (i : b x = b' x) : mom g b x = mom g' b' x := by
  simp [mom, e, i]

lemma locDmom (e : g x = g' x) (i : b x = b' x) (h) :
    dmom g h b x = dmom g' h b' x := by
  simp [dmom, mom, e, i]

lemma locE (e : g =ᶠ[𝓝 x] g') : E g x = E g' x := by
  simp [E, dens, ein_congr e, e.eq_of_nhds]

lemma locDE (e : g =ᶠ[𝓝 x] g') (h) :
    dE g h x = dE g' h x := by
  unfold dE
  congr 2
  funext t
  exact locE (e.add .rfl)

lemma locWind (e : g =ᶠ[𝓝 x] g') (p) :
    wind g x p = wind g' x p := by
  have t : Tendsto (Ray.event (x 0)) (𝓝 (x.tail, p)) (𝓝 x) := by
    simpa [Ray.event] using (show ContinuousAt (Ray.event (x 0)) (x.tail, p) by
      unfold Ray.event; fun_prop).tendsto
  have h : Ray.H g 0 (x 0) =ᶠ[𝓝 (x.tail, p)] Ray.H g' 0 (x 0) := by
    filter_upwards [t.eventually e] with y hy
    rw [Ray.H, Ray.H, hy]
  simp [wind, Ray.rhs, Ray.hamil, pd, h.fderiv_eq]

lemma locTr (e : g =ᶠ[𝓝 x] g') (i : b =ᶠ[𝓝 x] b') (p) : Red.tr g b x p = Red.tr g' b' x p := by
  have j : (fun z => (len z.1)⁻¹ ^ 2 * b z.1 z.2) =ᶠ[𝓝 (x, p)]
      (fun z => (len z.1)⁻¹ ^ 2 * b' z.1 z.2) := by
    filter_upwards [continuousAt_fst.tendsto.eventually i] with y hy
    rw [hy]
  rw [Red.tr, Red.tr, locWind e, j.fderiv_eq]

lemma locDtr (e : g =ᶠ[𝓝 x] g') (i : b =ᶠ[𝓝 x] b') (p) (h) :
    dtr g h b x p = dtr g' h b' x p := by
  unfold dtr
  congr 2
  funext t
  exact locTr (e.add .rfl) i p

end local_eq

lemma rotate {A : Mat 3} (s : Similarity 1 A) (v : Canvas a.q) (hv : a.u.derr v.frame = 0) :
    test Early (a.u.derr (transform ⟨_, _, s⟩ v).frame) = 0 := by
  obtain ⟨g, w, i⟩ := (test_iff (a := a) (Ω := Early) v).mp (by rw [hv, map_zero])
  have met {x} (hx : Early x) : a.u.g =ᶠ[𝓝 x] pullG A a.u.g :=
    hx.ev.mono fun _ e => (a.base.rot A s _ e.belt).symm
  have gas {x} (hx : Early x) : a.u.b =ᶠ[𝓝 x] pullB A a.u.b := by
    filter_upwards [hx.ev] with y hy
    funext p
    rw [pullB, s.inv_tp_one, s.ratio_one hy.ne, a.b_rot _ s _ hy]
    simp
  have reg {x} (hx : Early x) := (a.tempAt (hx.rotate s).ne).of_le two_q
  have r := v.nice (by have := a.large; omega)
  have rv {x} (hx : Early x) := (r.reg _ (hx.rotate s).ne).lower (by decide : (2:ℕ∞) ≤ 12)
  have live : RepGas 4 v.frame.b := v.has.rep.snd.1
  have dir : RepGas 2 v.frame.β := v.has.rep.fst.snd.fst.1
  refine (test_iff _).mpr ⟨?_, ?_, ?_⟩
  · intro x hx
    change dE a.u.g (pullG A v.g) x =
      dmom a.u.g (pullG A v.g) a.u.b x + mom a.u.g (pullB A v.frame.b) x
    rw [locDE (met hx), locDmom (met hx).eq_of_nhds (gas hx).eq_of_nhds,
      locMom (met hx).eq_of_nhds rfl,
      s.dE_pull (reg hx).metricAt (rv hx) (Eventually.of_forall r.symm),
      s.dmom_pull (reg hx).temporal a.gas.rep (r.symm _),
      s.mom_pull (reg hx).temporal live,
      pullS, pullS, pullS, g _ (hx.rotate s), matter, Pi.add_apply, Mat.add_pull, smul_add]
  · intro x hx
    funext p
    change Red.tr a.u.g (pullB A v.frame.b) x p = -dtr a.u.g (pullG A v.g) a.u.b x p
    rw [locDtr (met hx) (gas hx), locTr (met hx) .rfl,
      s.dtr_pull ((reg hx).of_le (by decide)) ((rv hx).lower (by decide))
        (Eventually.of_forall r.symm),
      s.tr_pull ((reg hx).of_le (by decide)),
      w _ (hx.rotate s)]
    simp
  · ext x p
    have z : v.frame.b (X.cons 0 (A.mv x)) (A.mv p) =
        2 * a.u.β x p * v.frame.β (A.mv x) (A.mv p) := by
      rw [← a.β_rot _ s x p]
      exact congrFun (congrFun i _) _
    change pullB A v.frame.b (X.cons 0 x) p = _ * pullBeta A v.frame.β x p
    rw [pullB, pullBeta, P_mv, X.cons_zero, X.tail_cons, s.inv_tp_one, z]
    by_cases hx : x = 0
    · simp [hx, dir.zeroX]
    simp [s.ratio_one (cons_ne hx)]

-- We average in the subspace passing the pre-cap test.

def space (a : Model) : Submodule ℝ (Canvas (a.p+20)) :=
  LinearMap.ker <| (test Early).comp (a.lin.comp
    (Canvas.lower (Nat.le_add_right ..)).toLinearMap)

lemma complete (a : Model) : CompleteSpace (space a) := by
  have : CompleteSpace (Canvas (a.p+20)) := Canvas.complete (by omega)
  suffices IsClosed {x : Canvas (a.p+20) | test Early (a.u.derr x.frame) = 0} from
    this.completeSpace_coe
  refine isClosed_eq (continuous_iff_continuousAt.mpr fun x =>
    tendsto_of_follows fun y c => ?_) continuous_const
  have f := a.reg.freeze.lower two_q
  have g := Canvas.freeze c (q := 2) (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) a.p])
  exact test_cv (f.derr (n := 0) (Ev.all a.temp) a.temp g
    (Ev.all y.adm.2.2.1.1) x.adm.2.2.1.1) Early

def eval (a : Model) (x : X 4) : Canvas (a.p+20) →L[ℝ] Mat 4 where
  toFun v := v.g x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_iff_continuousAt.mpr fun _ =>
    tendsto_of_follows fun _ c =>
      tendsto_pi_nhds.mp (Canvas.freezes (by omega) c).metric.cv_field x

abbrev Turn (w : Response) (q : X 4) : Response := fun s => Spin.orbit (ang (Spin.conj q)) (w s)

lemma turn_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m w} (hw : Pure m w) (r : Response →ₗ[ℝ] E) :
    Continuous (fun q : StableAttractors.shell 4 => r (Turn w q)) := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have h := cAt_response (x := (0:ℝ)) (k := 0) (L := LinearMap.pi (fun _ => r)) hw
    (fun _ _ => contDiffAt_const) (ne_zero_of_mem_shell (Spin.conj_mem q.property))
  have c : Continuous (fun p : StableAttractors.shell 4 => ((0:ℝ), Spin.conj p)) := by fun_prop
  have := h.continuousAt.tendsto.comp (c.tendsto q)
  exact this

end Mixer

open Mixer Similarity

open MeasureTheory in
/-- Average of rotated responses (with the mode rotated in the opposite
direction before applying the tangent-producing map) is a realizable
tangent metric. -/
public theorem mix (a : Model) (r : Response →ₗ[ℝ] Canvas a.q)
    (good : ∀ w, Tone w → a.u.derr (r w).frame = 0) {m w} (hw : Pure m w) :
    avg (fun w => (r w).g) w ∈ a.kernel.map metricPart := by
  classical
  have := Mixer.complete a
  let s (q : StableAttractors.shell 4) : Sim := ⟨_, _, Similarity.spin q.property⟩
  let v (q : StableAttractors.shell 4) := transform (s q) (r (Turn w q))
  have ok (q) : v q ∈ space a := by
    have t : Pure m (Turn w q) :=
      fun i => (hw i).orbit (ang_mem (ne_zero_of_mem_shell (Spin.conj_mem q.property)))
    exact rotate (Similarity.spin q.property) _ (good _ t.tone)
  have hs : Continuous s := ((@smooth_R 0).continuous.comp continuous_subtype_val).subtype_mk _
  have hv := transform_continuous.comp (hs.prodMk (turn_cont hw r))
  change Continuous v at hv
  let f (q : X 4) : space a := if h : q ∈ StableAttractors.shell 4 then ⟨v ⟨q, h⟩, ok _⟩ else 0
  have c : ContinuousOn f (StableAttractors.shell 4) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hv.subtype_mk ok).congr (fun q => by simp [Set.domRestrict, f])
  have hf : Integrable f (area 4) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_area _)]
    exact c.integrableOn_compact (isCompact_shell _)
  let j := ∫ q, f q ∂area 4
  have e : avg (fun w => (r w).g) w = j.val.g := by
    funext x
    refine Eq.trans ?_ (((eval a x).comp (space a).subtypeL).integral_comp_comm hf)
    refine integral_congr_ae ((ae_area _).mono fun q hq => ?_)
    dsimp only [f]
    rw [dite_eq_left hq]
    change _ = pullG (R q) (r (Turn w q)).g x
    unfold Turn
    rw [ang_of_mem (Spin.conj_mem hq)]
  rw [e]
  exact realize j.val j.property

namespace Mixer
open Extensions

/-! ## Dilation

Start by dilating space. Check equations for t ≤ 0: no leakage
of cap stresses into the early region. Thus the velocity passes
the linearized test; regenerate gauge and stress.
-/

def input (a : Model) : Canvas a.q :=
  ⟨_, a.reg.has a.seed.css.periodic, a.seed.css, a.seed.allowed⟩

def shape (a : Model) := dilate (input a)
def rad (a : Model) := velocity (input a)

lemma shape_zero (a : Model) : (shape a 0).frame = a.u := dilate_zero _

lemma shape_deriv (a : Model) : HasDerivAt (shape a) (rad a) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa [shape, rad] using velocity_spec (input a)

lemma dil_early {t} (ht : t ≤ 0) (x) (hx : Early x) :
    Early ((P (dil t)).mv x) := by
  rw [Early, P_mv, X.cons_zero]
  apply hx.trans_le
  have lp : 0 ≤ lip := by unfold lip; positivity
  gcongr
  apply le_of_sq_le_sq _ (len_nonneg _)
  rw [X.len_sq_tail (X.cons _ _), X.cons_zero, X.tail_cons, (dil_sim t).len_mv, X.len_sq_tail x]
  gcongr
  exact le_mul_of_one_le_left (len_nonneg _) (Real.one_le_exp (by linarith))

lemma shape_temp (a : Model) (t) : Temp (shape a t).g := fun _ hx =>
  ((dil_sim t).temporalAt (a.tempAt (mv_ne (dil_sim t).det_p hx))).temporal

lemma early_gravity (a : Model) (x) (hx : Early x) :
    E a.u.g x = mom a.u.g a.u.b x := by
  have e : E a.u.g - mom a.u.g a.u.b = a.u.S :=
    sub_eq_zero.mp (congrArg Prod.fst a.seed.solved)
  exact sub_eq_zero.mp ((congrFun e x).trans (early_zero a.seed.allowed hx))

lemma shape_test (a : Model) {t} (ht : t ≤ 0) :
    test (fun _ => True) (shape a t).frame.err = 0 := by
  have s := dil_sim t
  refine Prod.ext (funext ?_) (Prod.ext (funext ?_) ?_)
  · rintro ⟨x, hx⟩
    have y := dil_early ht x hx
    change E (pullG (dil t) a.u.g) x - mom _ _ x - a.u.S x = _
    rw [early_zero a.seed.allowed hx, sub_zero]
    apply sub_eq_zero.mpr
    rw [s.E_pull ((a.tempAt y.ne).of_le two_q).metricAt]
    refine Eq.trans ?_ (s.mom_pull (a.temp _ y.ne) a.gas.rep).symm
    rw [pullS, pullS, early_gravity _ _ y]
  · rintro ⟨x, -⟩
    change Red.tr (pullG (dil t) a.u.g) (pullB _ a.u.b) x = _
    funext p
    by_cases hx : x = 0
    · simp [hx, Red.tr]
    rw [s.tr_pull ((a.tempAt (mv_ne s.det_p hx)).of_le ((by decide : (1:ℕ∞) ≤ 2).trans two_q)),
      a.flowZero]
    simp
  · change pack (initial (pullB (dil t) a.u.b) -
      pullBeta (dil t) a.u.β * pullBeta (dil t) a.u.β) = 0
    have i x p : a.u.b (X.cons 0 x) p = a.u.β x p * a.u.β x p :=
      congrFun (congrFun a.launch x) p
    funext z
    simp only [pack, Pi.sub_apply, Pi.mul_apply, initial, pullB, P_mv,
      X.cons_zero, X.tail_cons, i, pullBeta, Pi.zero_apply]
    ring

lemma tiny : ∃ t : ℋ ℝ, Cv t 0 ∧ Ev (t<0) := exists_follows (frequently_lt_nhds 0)

lemma rad_slope (a : Model) {t : ℋ ℝ} (c : Cv t 0) (ne : Ev (t ≠ 0)) :
    Gear.Freeze 2 (t⁻¹ • ((shape a t).frame - a.u)) (rad a).frame := by
  rw [← shape_zero]
  have s := (velocity_spec (input a)).comp (tendsto_nhdsWithin_iff.mpr ⟨c, ne⟩)
  change Cv (t⁻¹ • (shape a t - shape a 0)) (rad a) at s
  exact (Canvas.freezes (by omega) s).lower (by decide)

lemma rad_test (a : Model) : test (fun _ => True) (a.u.derr (rad a).frame) = 0 := by
  obtain ⟨t, c, l⟩ := tiny
  have ne := l.mono fun e => e.ne
  have d := secant_of (n := 0) (a.reg.freeze.lower two_q) (rad_slope a c ne) c ne a.temp
    (rad a).adm.2.2.1.1 (Ev.all a.temp) (Ev.all (shape_temp a t))
  refine tendsto_nhds_unique (test_cv d _) (cv_const.congr' ?_)
  evt [l]
  rw [a.seed.solved, sub_zero, map_smul, shape_test _ l.le, smul_zero]

open Section

def radius (t : ℝ) : Drive.Profile := fun _ => Real.exp t * 0.25

lemma dil_event (t u) (s : Side) (n) :
    (P (dil t)).mv (event s (radius u) n) = event s (radius (-t + u)) n := by
  rw [P_mv]
  simp only [event, radius, dil, X.cons_zero, X.tail_cons, Mat.smul_mv, Mat.one_mv,
    Real.exp_add, smul_smul, mul_assoc]

lemma radius_zero : radius 0 = Drive.round := by funext; simp [radius, Drive.round]

lemma event_deriv (s : Side) (n) : HasDerivAt
    (fun t => (P (dil t)).mv (event s Drive.round n))
    ((-0.25:ℝ) • X.cons 0 (ang n)) 0 := by
  simp_rw [← radius_zero, dil_event, add_zero]
  have e t : event s (radius t) n =
      X.cons s.sign 0 + (Real.exp t * 0.25) • X.cons 0 (ang n) := by
    funext i
    cases i using Fin.cases <;> simp [event, radius]
  simp_rw [e]
  simpa using (((hasDerivAt_id' (0:ℝ)).neg.exp.mul_const 0.25).smul_const
    (X.cons 0 (ang n))).const_add (X.cons s.sign 0)

-- Differentiate covariance of g(T,T) to obtain the height.

lemma rad_height (a : Model) (s) {n} (hn : n ≠ 0) :
    height s a.u.g (rad a).g n = 0.25 := by
  let x := event s Drive.round n
  have h : HasDerivAt (fun t => scaleNorm s (shape a t).g x)
      (scaleNorm s (rad a).g x) 0 := by
    have e := (eval a x).hasFDerivAt.comp_hasDerivAt 0 (shape_deriv a)
    have k := hasDerivAt_const (0:ℝ) (Drive.T s x)
    simpa using! HasDerivAt.matBil e k k
  have d := (norm_reg (a.base.reg x (event_ne_zero _ _ _)) s).diff (by decide)
  have j := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (event_deriv s n) (by simp [x, dil, P_one])
  rw [map_smul] at j
  have e := h.unique (j.congr_of_eventuallyEq
    (Eventually.of_forall fun t => norm_pull s a.u.g (dil t) x))
  rw [height, div_eq_iff (a.base.radial s _ hn), nullTest, e, smul_eq_mul, neg_mul, neg_neg]
  rfl

-- Read on both horizons along their exactly transformed profiles.

lemma rad_face (a : Model) (s : Side) {n} (hn : n ≠ 0) (t : ℝ) :
    face s (shape a t).g (radius t) n = face s a.u.g Drive.round n := by
  have p : Linked s (dil t) (Mat.one 3) (shape a t).g a.u.g (radius t) Drive.round n := by
    refine ⟨(dil_sim t).det_p, Similarity.one, ?_, .rfl, ?_, ?_, a.base.toNice⟩
    · exact Eventually.of_forall fun z => by simp [dil_event, radius_zero]
    · exact ⟨hn, differentiableAt_const _, by unfold radius; positivity,
        fun _ => rfl, shape_temp a t _ (event_ne_zero _ _ _)⟩
    · simpa using soundRound a.base s hn
  simpa [P_one] using p.face_eq

lemma rad_out (a : Model) : Section.out a.u.g (rad a).g = 0 := by
  obtain ⟨t, c, l⟩ := tiny
  have ne := l.mono fun e => e.ne
  have cg := (rad_slope a c ne).metric.frost
  have val : Cv (t⁻¹ * (Real.exp t * 0.25 - 0.25)) 0.25 := by
    have e := (Real.hasDerivAt_exp 0).mul_const 0.25
    simpa [Function.comp_def] using e.tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨c, ne⟩)
  funext s n
  obtain rfl|hn := eq_or_ne n 0
  · exact Section.out_zero _ _ _
  have cd : Frost (0+1+1) (t⁻¹ • (radius t - Drive.round)) (height s a.u.g (rad a).g) :=
    fun _ hx _ _ => (CvJet.const val).congr (by evt []; exact .rfl)
      ((eventually_ne_nhds hx).mono fun _ hy => rad_height a s hy)
  have c' := ((Section.secant (F := Drive.round) a.base (a.reg.fst.fst.freeze.lower two_q).frost
    (fun _ _ _ _ => CvJet.const cv_const) cg cd c ne).1 _ hn _ cv_const).val
  exact tendsto_nhds_unique c' (cv_const.congr' (by
    evt []
    rw [Pi.smul_apply, Pi.sub_apply, rad_face a s hn, sub_self, smul_zero]; rfl))

lemma ready (a : Model) :
    Admissible a.p (finish a.u (rad a).frame) ∧ a.u.derr (finish a.u (rad a).frame) = 0 := by
  rw [← Canvas.lower_frame (q := a.p+10) (by omega) (rad a)]
  apply finish_ok
  rw [Canvas.lower_frame]
  exact rad_test a

def push (a : Model) : Canvas a.p := ⟨_, (ready a).1⟩

lemma push_ok (a : Model) :
    a.u.derr (push a).frame = 0 ∧ Section.out a.u.g (push a).g = 0 ∧ Raises a.u.g (push a).g :=
  ⟨(ready a).2,
    rad_out a,
    fun n hn => (rad_height a .outer (ne_zero_of_mem_shell hn)).symm ▸
      (by norm_num : (0:ℝ)<0.25)⟩

end Mixer

/-- Continuous family of tangents raising outer horizon without changing
inner readings. -/
public theorem raise [Cut] {n : ℕ} {cfg : Radial.Config} (he : Equipped n cfg)
    (base : ∀ t, Drive.Base (cfg.seed t).g) :
    ∃ h : ℝ → Canvas (high n), Continuous h ∧
      ∀ t, h t ∈ (standard he base t).kernel ∧
        Section.out (cfg.seed t).g (h t).g = 0 ∧ Raises (cfg.seed t).g (h t).g := by
  let a := standard he base
  let f : ℝ → Canvas (high n) := fun x => push (a x)
  refine ⟨f, continuous_iff_continuousAt.mpr fun x => tendsto_of_follows fun y c => ?_,
    fun t => push_ok (a t)⟩
  have s : high n + 100 ≤ stock n := by unfold stock fee; omega
  have hu := (he.freeze c).lower (by exact_mod_cast s : ↑(high n + 100) ≤ (stock n:ℕ∞))
  let bg : ℝ → Canvas (high n + 100) := fun z => Mixer.input (a z)
  have d : Cv (bg y) (bg x) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (hu.norm_cv le_rfl _)
  have e := (velocity_continuous.tendsto _).comp d
  have v := Canvas.freeze (q := high n+2) e (by push_cast; linarith only)
  have l : high n + 2 ≤ high n + 100 := by omega
  have u := hu.lower (by exact_mod_cast l : ↑(high n + 2) ≤ _)
  simp only [Nat.cast_add, Nat.cast_ofNat] at u v
  have j := finish_freeze u v (Ev.all (a y).temp) (a x).temp
    (Ev.all (Mixer.rad (a y)).adm.2.2.1.1) (Mixer.rad (a x)).adm.2.2.1.1
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (j.norm_cv le_rfl _)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp
