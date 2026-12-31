module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Ramp
public import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full
public import OAI.MathematicalPhysics.NewtonianGravity.Turn
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Escape
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic

/-!
# Making ports from full outgoing sections

Here is a construction to be used both for winding ports and for hyperbolic
waves.

We start with a full spatial **outgoing** section satisfying the attitude
laws. Time reversal makes its incoming companion; the symmetry planes give
planar sections too. We then spatially reduce by the latitude formula. This
produces a harbor with the compatibility and attitude-extension properties of
`Cartanic`.

It will be useful to have a unified interface even for properties which take
more work to prove (e.g. at infinity). Ultimately a safe label is always
lifted to a full one; its state, embedded into space via `up`, agrees
with the full section's.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Base

open Set Filter Symp Triple Geographic FullPort ContinuousLinearMap
open scoped ContDiff FastNormed Topology

/-- Masses, energy and a full label. -/
abbrev Label := M × ℝ × FullPort

/-- A candidate outgoing section. -/
structure Raw where
  split : Split
  domain : Set Label
  out : Label → RPt 3
  /-- Wind duration if specified. -/
  tau : Label → ℝ

/-- Reverse the momenta. -/
def revF : FullPort →L[ℝ] FullPort :=
  (Center.rev 3).prodMap (Port.rev 3)

def changeLabel (f : FullPort → FullPort) (x : Label) : Label :=
  (x.1, x.2.1, f x.2.2)

/-- Outgoing section requirements. -/
structure At (n : ℕ∞ω) (out : Label → RPt 3) (x : Label) : Prop where
  smooth : ContDiffAt ℝ n out x
  chart : CartanAt n x.1 x.2.1 1 (fun z => out (x.1, x.2.1, z)) x.2.2

structure IsWindow (S : Set Label) : Prop where
  isOpen : IsOpen S
  rev : MapsTo (changeLabel revF) S S
  mer : MapsTo (changeLabel meridian) S S
  eqr : MapsTo (changeLabel equator) S S

def DetectPlane (out : Label → RPt 3) (x : Label) : Prop :=
  out (changeLabel equator x) = out x → equator x.2.2 = x.2.2

/-- The input requirements for making a harbor. -/
structure Raw.Valid (R : Raw) (n : ℕ∞ω) : Prop where
  high : ∞ ≤ n
  window : IsWindow R.domain
  at_mem : ∀ x ∈ R.domain, At n R.out x
  detect : ∀ x ∈ R.domain, DetectPlane R.out x

namespace Raw

variable (R : Raw)

def sectionPt : Side → Label → RPt 3
  | .future => R.out
  | .past => revR 3 ∘ R.out ∘ changeLabel revF

end Raw

/-! ### Time reversal -/

variable {n : ℕ∞ω} {m : M} {h : ℝ} {z : FullPort} {R : Raw}

def revPair (x : Pair) : Pair := (x.1, -x.2)

lemma revF_apply (x : FullPort) :
    revF x =
      ((revPair x.1.1, revPair x.1.2),
       (revPair x.2.1.1, revPair x.2.1.2), revPair x.2.2) := rfl

lemma mer_apply (x : FullPort) :
    meridian x = ((-x.1.1, x.1.2), (-x.2.1.1, x.2.1.2), x.2.2) := rfl

lemma eqr_apply (x : FullPort) :
    equator x = ((x.1.1, -x.1.2), (x.2.1.1, -x.2.1.2), x.2.2) := rfl

lemma revF_revF (x : FullPort) : revF (revF x) = x := by
  simp only [revF_apply, revPair, neg_neg]
  rfl

lemma revF_mer (x : FullPort) : revF (meridian x) = meridian (revF x) := rfl
lemma revF_eqr (x : FullPort) : revF (equator x) = equator (revF x) := rfl

lemma revF_yaw (θ : ℝ) (x : FullPort) : revF (yaw θ x) = yaw θ (revF x) := by
  rw [yaw, yaw, map_add]
  congr 1
  simp only [revF_apply, revPair, Prod.fst_zero, Prod.snd_zero, neg_zero]
  rfl

lemma change_rev (x : Label) : changeLabel revF (changeLabel revF x) = x := by
  simp only [changeLabel, revF_revF]

lemma revF_mom (x : FullPort) : mom 1 (revF x) = -mom 1 x := by
  change attJ (Center.rev 3 x.1) (1 * Center.area 3 (Center.rev 3 x.2.1)) = _
  rw [Center.area_rev, mul_neg, attJ_rev]
  rfl

private lemma canon_rev (x y : Pair) :
    canon ℝ (revPair x) (revPair y) = -canon ℝ x y := by
  simp only [canon_apply, revPair, inner_neg_right, neg_sub_neg, neg_sub]

private lemma form_expanded (x y : FullPort) :
    formAt 1 x y = canon ℝ x.1.1 y.1.1 + canon ℝ x.1.2 y.1.2 +
      (canon ℝ x.2.1.1 y.2.1.1 + canon ℝ x.2.1.2 y.2.1.2 + canon ℝ x.2.2 y.2.2) := by
  rw [formAt_apply, one_mul, portForm, prodForm_apply, centerForm_three, prodForm_apply]

lemma revF_form (x y : FullPort) :
    formAt 1 (revF x) (revF y) = -formAt 1 x y := by
  simp only [form_expanded, revF_apply, canon_rev, neg_add]

private lemma anti_pull {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Bil E} {Ψ : F → Bil F} {s : E →L[ℝ] E} {r : F →L[ℝ] F}
    (hs : ∀ a b, Ω (s a) (s b) = -Ω a b)
    (hr : ∀ x a b, Ψ (r x) (r a) (r b) = -Ψ x a b)
    {f : E → F} {x : E} (hf : DifferentiableAt ℝ f (s x))
    (hp : pull2 Ψ f (s x) = Ω) :
    pull2 Ψ (r ∘ f ∘ s) x = Ω := by
  refine bil_ext fun a b => ?_
  rw [pull2_apply,
    (r.hasFDerivAt.comp _ (hf.hasFDerivAt.comp x s.hasFDerivAt)).fderiv]
  simp only [comp_apply, Function.comp_apply]
  rw [hr, ← pull2_apply, hp, hs, neg_neg]

private lemma rev_chart {A : FullPort → RPt 3}
    (ha : CartanAt n m h 1 A (revF z)) :
    CartanAt n m h 1 (revR 3 ∘ A ∘ revF) z := by
  have t := revF.continuous.tendsto z
  have ev := t.eventually ha.cut.eventually
  refine ⟨ha.scale_pos, { ha.cut with
    smooth := ev.mono fun _ hx => (revR 3).contDiff.contDiffAt.comp _
      (hx.contDiffAt.comp _ revF.contDiff.contDiffAt)
    eventually_good := ?_
    eventually_pull := ?_ }, ha.latitude, ?_, ?_, ?_, ?_⟩
  · exact ev.mono fun _ hx => (good_revR hx.pos).mpr hx.good
  · exact ev.mono fun _ hx => anti_pull
      (r := revR 3) (Ψ := regForm 3) revF_form regForm_revR
      (hx.contDiffAt.differentiableAt (zero_lt_one.trans_le hx.one_le).ne') hx.pull_eq
  · filter_upwards [t.eventually ha.mom] with y hy
    rw [Function.comp_apply, regJ_revR, Function.comp_apply, hy, revF_mom, neg_neg]
  · have p : Tendsto (fun p => (p.1, revF p.2)) (𝓝 ((0 : ℝ), z)) (𝓝 (0, revF z)) :=
      continuousAt_fst.prodMk_nhds (t.comp continuousAt_snd)
    filter_upwards [p.eventually ha.yaw] with y hy
    simp only [Function.comp_apply, revF_yaw]
    rw [hy, revR_mapR]
  · filter_upwards [t.eventually ha.meridian] with y hy
    simp only [Function.comp_apply, revF_mer, hy, revR_mapR]
  · filter_upwards [t.eventually ha.equator] with y hy
    simp only [Function.comp_apply, revF_eqr, hy, revR_mapR]

lemma Raw.section_rev (R : Raw) (x : Label) (dir : Side) :
    R.sectionPt dir.flip (changeLabel revF x) = revR 3 (R.sectionPt dir x) := by
  cases dir <;> simp only [Side.flip, sectionPt, Function.comp_apply, change_rev, revR_revR]

lemma Raw.Valid.section_at (hR : R.Valid n) {x : Label} (hx : x ∈ R.domain)
    (dir : Side) : At n (R.sectionPt dir) x := by
  cases dir with
  | future => exact hR.at_mem _ hx
  | past =>
    have hr := hR.at_mem _ (hR.window.rev hx)
    refine ⟨?_, rev_chart hr.chart⟩
    have hc : ContDiffAt ℝ n (changeLabel revF) x :=
      contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
        (revF.contDiff.contDiffAt.comp _ contDiffAt_snd.snd))
    exact (revR 3).contDiff.contDiffAt.comp _ (hr.smooth.comp _ hc)

lemma Raw.Valid.section_detect (hR : R.Valid n) {x : Label} (hx : x ∈ R.domain)
    (dir : Side) : DetectPlane (R.sectionPt dir) x := by
  cases dir with
  | future => exact hR.detect _ hx
  | past =>
    intro he
    have eq : R.out (changeLabel equator (changeLabel revF x)) = R.out (changeLabel revF x) :=
      Function.LeftInverse.injective revR_revR he
    have ef := hR.detect _ (hR.window.rev hx) eq
    exact Function.LeftInverse.injective revF_revF ef

/-! ### Lifting reduced labels -/

def core : ∀ d, ℝ → Center d → Center 3 × Center 3
  | 2, j, c => (((0, j), 0), Center.incl c)
  | 3, j, c => ((red 1 (j, c, 0)).1, c)
  | _, _, _ => 0

/-- Lift reduced labels to the full section. -/
def raise (d : ℕ) (z : ℝ × Port d) : FullPort :=
  ((core d z.1 z.2.1).1, (core d z.1 z.2.1).2, z.2.2)

def liftLabel {d : ℕ} (u : Vars (Port d)) : Label :=
  (u.1, u.2.1, raise d u.2.2)

/-- Lift domain at the given momentum and center. -/
structure CanLift (d : ℕ) (j : ℝ) (c : Center d) : Prop where
  hd : d = 2 ∨ d = 3
  bound : d = 3 → |Center.area d c| < |j|

variable {d : ℕ}

def Liftable (z : ℝ × Port d) : Prop := CanLift d z.1 z.2.1

lemma plane_liftable (z : ℝ × Port 2) : Liftable z :=
  ⟨.inl rfl, by simp⟩

lemma space_liftable (z : ℝ × Port 3) : Liftable z ↔ RedOK 1 z := by
  rw [RedOK, one_mul]
  exact ⟨fun hz => hz.bound rfl, fun h => ⟨.inr rfl, fun _ => h⟩⟩

lemma Liftable.analyticAt {z : ℝ × Port d} (hz : Liftable z) : AnalyticAt ℝ (raise d) z := by
  rcases hz.hd with rfl | rfl
  · exact planeL.analyticAt _
  · exact analyticAt_red ((space_liftable z).mp hz)

lemma Liftable.eventually {z : ℝ × Port d} (hz : Liftable z) :
    ∀ᶠ y in 𝓝 z, Liftable y := by
  rcases hz.hd with rfl | rfl
  · exact .of_forall plane_liftable
  · exact ((isOpen_redOK 1).eventually_mem ((space_liftable z).mp hz)).mono fun _ =>
      (space_liftable _).mpr

lemma smooth_lift {u : Vars (Port d)} (hu : Liftable u.2.2) :
    ContDiffAt ℝ n liftLabel u :=
  contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    (hu.analyticAt.contDiffAt.comp (f := fun v => v.2.2) u contDiffAt_snd.snd))

def rv (z : ℝ × Port d) := (-z.1, Port.rev d z.2)

def mer (z : ℝ × Port d) := (-z.1, Port.meridian d z.2)

def eqr (z : ℝ × Port d) := (z.1, Port.equator d z.2)

lemma att_raise (z : ℝ × Port 3) :
    (raise 3 z).1 = reducedAtt 3 0 z.1 (Center.area 3 z.2.1) := by
  rw [← one_mul (Center.area 3 _)]
  rfl

lemma Liftable.reverse {z : ℝ × Port d} (hz : Liftable z) :
    Liftable (rv z) ∧ raise d (rv z) = revF (raise d z) := by
  refine ⟨⟨hz.hd, ?_⟩, ?_⟩
  · intro hd
    change |Center.area d (Center.rev d z.2.1)| < |-z.1|
    rw [Center.area_rev, abs_neg, abs_neg]
    exact hz.bound hd
  · rcases hz.hd with rfl | rfl
    · change _ = (((0, -z.1), revPair 0), (revPair z.2.1, revPair 0), revPair z.2.2)
      have e : revPair 0 = 0 := Prod.ext rfl (neg_zero)
      rw [e]; rfl
    · refine Prod.ext ?_ rfl
      change _ = Center.rev 3 (raise 3 z).1
      rw [att_raise, att_raise, rev_reducedAtt (.inr rfl), ← Center.area_rev]
      rfl

lemma Liftable.meridian {z : ℝ × Port d} (hz : Liftable z) :
    Liftable (mer z) ∧ raise d (mer z) = FullPort.meridian (raise d z) := by
  refine ⟨⟨hz.hd, ?_⟩, ?_⟩
  · intro hd
    change |Center.area d (Center.meridian d z.2.1)| < |-z.1|
    rw [Center.area_meridian, abs_neg, abs_neg]
    exact hz.bound hd
  · rcases hz.hd with rfl | rfl
    · change _ = (((-0, -z.1), 0), (-z.2.1, 0), z.2.2)
      rw [neg_zero]
      rfl
    · refine Prod.ext ?_ rfl
      change _ = Center.meridian 3 (raise 3 z).1
      rw [att_raise, att_raise, meridian_reducedAtt (.inr rfl), neg_zero, ← Center.area_meridian]
      rfl

lemma Liftable.equator {z : ℝ × Port d} (hz : Liftable z) :
    Liftable (eqr z) ∧ raise d (eqr z) = FullPort.equator (raise d z) := by
  refine ⟨⟨hz.hd, ?_⟩, ?_⟩
  · intro hd
    change |Center.area d (Center.equator d z.2.1)| < |z.1|
    rw [Center.area_equator, abs_neg]
    exact hz.bound hd
  · rcases hz.hd with rfl | rfl
    · exact (equator_plane z).symm
    · refine Prod.ext ?_ rfl
      change _ = Center.equator 3 (raise 3 z).1
      rw [att_raise, att_raise, equator_reducedAtt (.inr rfl), ← Center.area_equator]
      rfl

lemma liftable_incl (j : ℝ) (w : Port 2) :
    Liftable (j, Port.incl w) ↔ j ≠ 0 := by
  rw [space_liftable]
  change (|1 * Center.area 3 (Center.incl w.1)| < |j|) ↔ _
  rw [Center.area_incl, mul_zero, abs_zero, abs_pos]

/-! ### Embedding in space -/

def up : ∀ d, V d →L[ℝ] V 3
  | 2 => planeIncl
  | 3 => 1
  | _ => 0

def down : ∀ d, V 3 →L[ℝ] V d
  | 2 => vadj planeIncl
  | 3 => 1
  | _ => 0

lemma norm_up (hd : d = 2 ∨ d = 3) : ∀ x, ‖up d x‖ = ‖x‖ := by
  rcases hd with rfl | rfl
  · exact norm_planeIncl
  · exact fun _ => rfl

private lemma flip_up (hd : d = 2 ∨ d = 3) (i : ℕ) (x : V d) :
    up d (flipAxis d i x) = flipAxis 3 i (up d x) := by
  rcases hd with rfl | rfl
  · ext j; fin_cases j <;> simp [up]
  · rfl

private lemma mapR_flip (hd : d = 2 ∨ d = 3) (i : ℕ) (x : RPt d) :
    mapR (up d) (mapR (flipAxis d i) x) = mapR (flipAxis 3 i) (mapR (up d) x) := by
  have e : up d ∘L flipAxis d i = flipAxis 3 i ∘L up d :=
    ContinuousLinearMap.ext (flip_up hd i)
  rw [mapR_mapR, mapR_mapR, e]

private lemma up_down_of_fixed {x : V 3} (hx : flipAxis 3 2 x = x) :
    up 2 (down 2 x) = x := by
  have h := congrArg (fun y => y 2) hx
  rw [flipAxis_apply_apply, ite_eq_left (show 2 = (2 : Fin 3).val from rfl)] at h
  simpa only [eq_zero_of_neg_eq h, zero_smul, add_zero] using! planeIncl_vadj x

lemma up_down_Q {x : Q 3} (hx : mapQ (flipAxis 3 2) x = x) :
    mapQ (up 2) (mapQ (down 2) x) = x :=
  Prod.ext (up_down_of_fixed (congrArg Prod.fst hx)) (up_down_of_fixed (congrArg Prod.snd hx))

lemma up_down_pt {x : Pt 3} (hx : mapPt (flipAxis 3 2) x = x) :
    mapPt (up 2) (mapPt (down 2) x) = x :=
  Prod.ext (up_down_Q (congrArg Prod.fst hx)) (up_down_Q (congrArg Prod.snd hx))

lemma up_down_reg {x : RPt 3} (hx : mapR (flipAxis 3 2) x = x) :
    mapR (up 2) (mapR (down 2) x) = x := by
  funext i
  exact Prod.ext rfl (up_down_pt (congrArg (fun y => (y i).2) hx))

/-! ### Reduced ports -/

namespace Raw

structure Safe (R : Raw) (d : ℕ) (m : M) (h : ℝ) (u : ℝ × Port d) : Prop where
  ok : Liftable u
  mem : liftLabel (m, h, u) ∈ R.domain

def shore (R : Raw) (d : ℕ) (dir : Side) (m : M) (h : ℝ) (u : ℝ × Port d) : RPt d :=
  mapR (down d) (R.sectionPt dir (liftLabel (m, h, u)))

def duration (R : Raw) (d : ℕ) (x : Vars (Port d)) : ℝ := R.tau (liftLabel x)

lemma shore_three (R : Raw) (dir : Side) (m : M) (h : ℝ) :
    R.shore 3 dir m h = (fun z => R.sectionPt dir (m, h, z)) ∘ red 1 := by
  funext u
  exact mapR_one _

namespace Valid

variable (hR : R.Valid n) {u : ℝ × Port d}
include hR

lemma isOpen (d : ℕ) : IsOpen {p : Vars (Port d) | R.Safe d p.1 p.2.1 p.2.2} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p (hp : R.Safe d _ _ _)
  have m := hR.window.isOpen.eventually_mem hp.mem
  have t := (smooth_lift (n := n) (u := p) hp.ok).continuousAt
  filter_upwards [continuousAt_snd.snd.eventually hp.ok.eventually, t.eventually m]
    with q a b using ⟨a, b⟩

lemma safe_rev (hu : R.Safe d m h u) : R.Safe d m h (rv u) := by
  refine ⟨hu.ok.reverse.1, ?_⟩
  rw [liftLabel, hu.ok.reverse.2]
  exact hR.window.rev hu.mem

lemma safe_mer (hu : R.Safe d m h u) : R.Safe d m h (mer u) := by
  refine ⟨hu.ok.meridian.1, ?_⟩
  rw [liftLabel, hu.ok.meridian.2]
  exact hR.window.mer hu.mem

lemma safe_eqr (hu : R.Safe d m h u) : R.Safe d m h (eqr u) := by
  refine ⟨hu.ok.equator.1, ?_⟩
  rw [liftLabel, hu.ok.equator.2]
  exact hR.window.eqr hu.mem

/-- On the reduced domain, the embedded shore recovers the full section. -/
lemma up_shore (hu : R.Safe d m h u) (dir : Side) :
    mapR (up d) (R.shore d dir m h u) = R.sectionPt dir (liftLabel (m, h, u)) := by
  rcases hu.ok.hd with rfl | rfl
  · apply up_down_reg
    have e := (hR.section_at hu.mem dir).chart.equator.self_of_nhds
    exact e.symm.trans (congrArg (fun z => R.sectionPt dir (m, h, z)) (equator_plane u))
  · rw [up, mapR_one, shore_three]
    rfl

omit hR in
lemma shore_rev (hu : R.Safe d m h u) (dir : Side) :
    R.shore d dir.flip m h (rv u) = revR d (R.shore d dir m h u) := by
  rw [shore, shore, liftLabel, hu.ok.reverse.2, revR_mapR]
  exact congrArg _ (R.section_rev (liftLabel (m, h, u)) dir)

lemma shore_mer (hu : R.Safe d m h u) (dir : Side) :
    R.shore d dir m h (mer u) = mapR (flipAxis d 1) (R.shore d dir m h u) := by
  apply injective_mapR (norm_up hu.ok.hd)
  rw [hR.up_shore (hR.safe_mer hu), mapR_flip hu.ok.hd, hR.up_shore hu, liftLabel,
    hu.ok.meridian.2]
  exact (hR.section_at hu.mem dir).chart.meridian.self_of_nhds

lemma shore_eqr (hu : R.Safe d m h u) (dir : Side) :
    R.shore d dir m h (eqr u) = mapR (flipAxis d 2) (R.shore d dir m h u) := by
  apply injective_mapR (norm_up hu.ok.hd)
  rw [hR.up_shore (hR.safe_eqr hu), mapR_flip hu.ok.hd, hR.up_shore hu, liftLabel,
    hu.ok.equator.2]
  exact (hR.section_at hu.mem dir).chart.equator.self_of_nhds

lemma normal_zero {u : ℝ × Port 3} (hu : R.Safe 3 m h u) {dir : Side}
    (he : mapR (flipAxis 3 2) (R.shore 3 dir m h u) = R.shore 3 dir m h u) :
    u.2.1.2 = 0 := by
  rw [shore_three] at he
  have e := (hR.section_at hu.mem dir).chart.equator.self_of_nhds
  have dn := hR.section_detect hu.mem dir (e.trans he)
  exact (of_equator dn).2

omit hR in
lemma safe_incl {j : ℝ} {w : Port 2} :
    R.Safe 3 m h (j, Port.incl w) ↔ j ≠ 0 ∧ R.Safe 2 m h (j, w) := by
  have e : liftLabel (m, h, j, Port.incl w) = liftLabel (m, h, j, w) :=
    congrArg (fun z => (m, h, z)) (red_incl 1 (j, w))
  exact ⟨fun h => ⟨(liftable_incl ..).mp h.ok, plane_liftable _, e ▸ h.mem⟩,
    fun h => ⟨(liftable_incl ..).mpr h.1, e.symm ▸ h.2.mem⟩⟩

lemma shore_incl {j : ℝ} {w : Port 2} (h0 : R.Safe 3 m h (j, Port.incl w)) (dir : Side) :
    R.shore 3 dir m h (j, Port.incl w) = mapR planeIncl (R.shore 2 dir m h (j, w)) := by
  refine Eq.trans ?_ (hR.up_shore (safe_incl.mp h0).2 dir).symm
  rw [shore_three, Function.comp_apply, red_incl 1 (j, w)]
  rfl

lemma eventually_plane {u : ℝ × Port 2} (hu : R.Safe 2 m h u) (dir : Side) :
    ∀ᶠ v in 𝓝 u, mapR planeIncl (R.shore 2 dir m h v) = R.sectionPt dir (m, h, plane v) := by
  have t : Tendsto (fun v => (m, h, v)) (𝓝 u) (𝓝 (m, h, u)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  exact (t.eventually ((hR.isOpen 2).eventually_mem hu)).mono fun _ hv => hR.up_shore hv dir

lemma slice (hu : R.Safe d m h u) (dir : Side) :
    SliceAt n m h (portForm d) (R.shore d dir m h) u := by
  have c := (hR.section_at hu.mem dir).chart
  rw [← one_smul ℝ (portForm d)]
  rcases hu.ok.hd with rfl | rfl
  · exact CartanAt.planar c (hR.eventually_plane hu dir)
  · rw [shore_three]
    exact CartanAt.spatial ((space_liftable u).mp hu.ok) c

lemma family (hu : R.Safe d m h u) (dir : Side) :
    SliceFamilyAt n (portForm d) (fun p => R.shore d dir p.1 p.2.1 p.2.2) (m, h, u) := by
  have hs := (hR.isOpen d).eventually_mem (x := (m, h, u)) hu
  refine ⟨?_, hs.mono fun _ hv => hR.slice hv dir⟩
  filter_upwards [hs] with p hp
  change R.Safe .. at hp
  exact (mapR (down d)).contDiff.contDiffAt.comp _
    ((hR.section_at hp.mem dir).smooth.comp _ (smooth_lift hp.ok))

/-- The resulting harbor. -/
def harbor : Harbor where
  split := R.split
  safe := R.Safe
  shore := R.shore
  duration := R.duration
  isOpen_safe := hR.isOpen
  section_law hu dir := (hR.family hu dir).mono (by decide) hR.high
  safe_incl := safe_incl
  safe_area hu := hu.ok.bound rfl
  safe_rev := hR.safe_rev
  safe_meridian := hR.safe_mer
  safe_equator := hR.safe_eqr
  shore_incl := hR.shore_incl
  shore_rev := shore_rev
  shore_meridian := hR.shore_mer
  shore_equator := hR.shore_eqr
  normal_zero hu := hR.normal_zero hu

lemma cartanic : hR.harbor.Cartanic := by
  constructor
  · intro m h w (hw : R.Safe 2 _ _ _) dir
    refine ⟨fun z => R.sectionPt dir (m, h, z), ?_, R.shore_three .., hR.eventually_plane hw dir⟩
    have c := (hR.section_at hw.mem dir).chart
    exact { c with cut := c.cut.mono (by decide) hR.high }
  · intro m h w (hw : R.Safe 2 _ _ _) u hu x
    have t := (ScaleArgs.analyticAt_entry (x := x) (w := w) 1 hu).continuousAt.tendsto
    rw [ScaleArgs.entry_zero] at t
    have t' : Tendsto (fun p => (m, h, ScaleArgs.entry 1 p))
        (𝓝 (0, u, x, w)) (𝓝 (m, h, axial w)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds t)
    filter_upwards [ScaleArgs.eventually_redOK 1 hu,
      t'.eventually (hR.window.isOpen.eventually_mem hw.mem)] with p hp hp' pn
    exact ⟨(space_liftable _).mpr (hp pn), hp'⟩

end Valid
end Raw

/-! ### Detecting symmetry -/

private lemma isolated {P E F : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {a : P × E → F} {b : P → F} {x : P} {y : E}
    (ha : ContDiffAt ℝ n a (x, y)) (hb : ContDiffAt ℝ n b x)
    (hi : Function.Injective (fderiv ℝ (fun z => a (x, z)) y)) (hn : n ≠ 0)
    (h : a (x, y) = b x) :
    ∃ g : P → E, ∀ᶠ p in 𝓝 (x, y), a p = b p.1 → g p.1 = p.2 := by
  let A := fderiv ℝ (fun z => a (x, z)) y
  obtain ⟨l, hl⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let L := l.toContinuousLinearMap
  let f (p : P × E) := L (a p - b p.1)
  have hf : ContDiffAt ℝ n f (x, y) :=
    L.contDiff.contDiffAt.comp _ (ha.sub (hb.comp _ contDiffAt_fst))
  have h0 {p} (hp : a p = b p.1) : f p = 0 := by unfold f; rw [hp, sub_self, map_zero]
  have hd : HasFDerivAt (fun z => a (x, z)) A y :=
    ((ha.comp (f := fun z => (x, z)) y
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt hn).hasFDerivAt
  have e : fderiv ℝ (fun z => f (x, z)) y = .id ℝ E :=
    (L.hasFDerivAt.comp y (hd.sub_const (b x))).fderiv.trans
      (ContinuousLinearMap.ext fun x => by
        have hx := DFunLike.congr_fun hl x
        exact hx)
  obtain ⟨g, _, _, _, hg⟩ := exists_implicit hf hn (h0 h)
    (by rw [e]; exact ⟨.refl .., rfl⟩)
  exact ⟨g, hg.mono fun _ he he' => he.mp (h0 he')⟩

/-- Locally the section separates reflection partners. Indeed it is immersive in
the full label, and hence the label determined by the point, mass, energy is
locally unique (`isolated`). -/
lemma At.eventually_detect {out : Label → RPt 3} {x : Label} (hx : At n out x)
    (he : equator x.2.2 = x.2.2) :
    ∀ᶠ y in 𝓝 x, DetectPlane out y := by
  let a (p : Label × FullPort) := out (p.1.1, p.1.2.1, p.2)
  have ha : ContDiffAt ℝ n a (x, x.2.2) :=
    hx.smooth.comp (f := fun p : Label × FullPort => (p.1.1, p.1.2.1, p.2)) (x, x.2.2)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))
  have c := hx.chart.cut
  have hi := (preserves_iff.mpr c.pull_eq).injective c.symp
  obtain ⟨g, hg⟩ := isolated ha hx.smooth hi (zero_lt_one.trans_le c.one_le).ne' rfl
  have t : Tendsto (fun y : Label => y.2.2) (𝓝 x) (𝓝 x.2.2) := continuousAt_snd.snd
  have t' := (equator.continuous.tendsto _).comp t
  rw [he] at t'
  filter_upwards [(tendsto_id.prodMk_nhds t).eventually hg,
    (tendsto_id.prodMk_nhds t').eventually hg] with y hy hy' he
  exact (hy' he).symm.trans (hy rfl)

/-! ### Product windows, the last coordinate being phase -/

abbrev Angles := Center 3 × Center 3
abbrev Foot := M × ℝ × Angles × ℝ

def foot (x : Label) : Foot :=
  (x.1, x.2.1, (x.2.2.1, x.2.2.2.1), x.2.2.2.2.1)

def phase (x : Label) : ℝ := x.2.2.2.2.2

def whole (y : Foot) (β : ℝ) : Label :=
  (y.1, y.2.1, y.2.2.1.1, y.2.2.1.2, y.2.2.2, β)

def band (a : Foot) (r : ℝ) (K : Set ℝ) : Set Label :=
  {x | dist (foot x) a < r ∧ phase x ∈ K}

lemma continuous_foot : Continuous foot :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk
    ((continuous_snd.snd.fst.prodMk continuous_snd.snd.snd.fst).prodMk
      continuous_snd.snd.snd.snd.fst))

lemma continuous_phase : Continuous phase := continuous_snd.snd.snd.snd.snd

lemma continuous_whole : Continuous (Function.uncurry whole) :=
  let t := continuous_fst (X := Foot) (Y := ℝ)
  t.fst.prodMk (t.snd.fst.prodMk (t.snd.snd.fst.fst.prodMk
    (t.snd.snd.fst.snd.prodMk (t.snd.snd.snd.prodMk continuous_snd))))

lemma uniform_band {P : Label → Prop} {K : Set ℝ} (hk : IsCompact K) {a : Foot}
    (h : ∀ β ∈ K, ∀ᶠ x in 𝓝 (whole a β), P x) :
    ∃ r > 0, ∀ x ∈ band a r K, P x := by
  have ev : ∀ᶠ y in 𝓝 a, ∀ β ∈ K, P (whole y β) :=
    hk.eventually_forall_of_forall_eventually fun β hb =>
      (continuous_whole.tendsto (a, β)).eventually (h β hb)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp ev
  exact ⟨r, hr, fun x hx => h hx.1 (phase x) hx.2⟩

private lemma norm_revPair (x : Pair) : ‖revPair x‖ = ‖x‖ := by
  rw [Prod.norm_def, Prod.norm_def x]
  simp only [revPair, norm_neg]

lemma band_isWindow (m : M) (h b r : ℝ) {K : Set ℝ} (hk : IsOpen K)
    (hs : MapsTo Neg.neg K K) : IsWindow (band (m, h, 0, b) r K) := by
  let a : Foot := (m, h, 0, b)
  let norm4 (x : FullPort) :=
    max (max ‖x.1.1‖ ‖x.1.2‖) (max ‖x.2.1.1‖ ‖x.2.1.2‖)
  have d (m' : M) (h' : ℝ) (z : FullPort) :
      dist (foot (m', h', z)) a =
        max (dist m' m) (max (dist h' h) (max (norm4 z) (dist z.2.2.1 b))) := by
    rw [Prod.dist_eq, Prod.dist_eq (α := ℝ), Prod.dist_eq (α := Angles)]
    change max _ (max _ (max (dist (z.1, z.2.1) 0) _)) = _
    rw [dist_zero_right]
    rfl
  have preserve (f : FullPort → FullPort) (hn : ∀ z, norm4 (f z) = norm4 z)
      (hb : ∀ z, (f z).2.2.1 = z.2.2.1) (hp : ∀ z, z.2.2.2 ∈ K → (f z).2.2.2 ∈ K) :
      MapsTo (changeLabel f) (band a r K) (band a r K) := by
    rintro ⟨m', h', z⟩ ⟨hd, hβ⟩
    refine ⟨?_, hp z hβ⟩
    change dist (foot (m', h', f z)) a < r
    rw [d, hn, hb, ← d]
    exact hd
  constructor
  · exact (isOpen_lt (continuous_foot.dist continuous_const) continuous_const).inter
      (hk.preimage continuous_phase)
  · refine preserve _ ?_ (fun _ => rfl) (fun _ hb => hs hb)
    intro z
    simp only [norm4, revF_apply, norm_revPair]
  · refine preserve _ ?_ (fun _ => rfl) (fun _ hb => hb)
    intro z
    simp only [norm4, mer_apply, norm_neg]
  · refine preserve _ ?_ (fun _ => rfl) (fun _ hb => hb)
    intro z
    simp only [norm4, eqr_apply, norm_neg]

/-! ### Transport of terminal properties -/

def finalRays (x : FullPort) : Rays 3 := full x.1 x.2.1

lemma finalRays_rev (x : FullPort) :
    finalRays x = revRays 3 (finalRays (revF x)) := by
  have h : finalRays (revF (revF x)) = revRays 3 (finalRays (revF x)) :=
    full_rev (.inr rfl) (revF x).1 (revF x).2.1
  rwa [revF_revF] at h

lemma finalRays_raise {u : ℝ × Port d} (hu : Liftable u) :
    finalRays (raise d u) = mapRays (up d) (reduced 0 u.1 u.2.1) := by
  rcases hu.hd with rfl | rfl
  · exact full_incl (0, u.1) u.2.1
  · rw [finalRays, att_raise]
    rfl

namespace Raw.Valid

variable (hR : R.Valid n) {u : ℝ × Port d}
include hR

lemma escape (hu : R.Safe d m h u) (dir : Side) (w : ℝ)
    (e : ∀ z, (m, h, z) ∈ R.domain → z.2.2.1 = u.2.2.1 →
      Escape R.split m h (R.out (m, h, z)) .future w (finalRays z)) :
    Escape R.split m h (R.shore d dir m h u) dir w (reduced 0 u.1 u.2.1) := by
  apply Escape.of_map (up d) (norm_up hu.ok.hd)
  rw [hR.up_shore hu, ← finalRays_raise hu.ok]
  cases dir with
  | future => exact e _ hu.mem rfl
  | past =>
    rw [finalRays_rev]
    exact (e (revF (raise d u)) (hR.window.rev hu.mem) rfl).rev

lemma remote (hu : R.Safe d m h u) {t : ℝ} {y : RPt d}
    (p : Pass m h (R.shore d .future m h u) y t)
    (e : ∀ z, Pass m h (R.out (liftLabel (m, h, u))) z t → Remote R.split m z) :
    Remote R.split m y := by
  have hm := (hR.slice hu .future).pos
  apply (remote_map_iff (up d) (norm_up hu.ok.hd)).mp
  apply e
  have q := (pass_map_iff hm (norm_up hu.ok.hd)).mpr p
  rwa [hR.up_shore hu] at q

lemma probe {v : Probe} {w : Pair} {t : ℝ} (hw : R.Safe 2 m h (0, 0, w))
    (p : Pass m h (R.out (m, h, axial w)) (R.split.ord m (Probe.pt 3 v)) t) :
    Pass m h (R.shore 2 .future m h (0, 0, w)) (R.split.ord m (Probe.pt 2 v)) t := by
  have hm := (hR.slice hw .future).pos
  have hn := norm_up (d := 2) (.inl rfl)
  apply (pass_map_iff hm hn).mp
  rw [hR.up_shore hw, R.split.mapR_ord hm hn]
  rw [Probe.pt_three] at p
  exact p

end Raw.Valid

end OAI.MathematicalPhysics.NewtonianGravity.Two.Base
