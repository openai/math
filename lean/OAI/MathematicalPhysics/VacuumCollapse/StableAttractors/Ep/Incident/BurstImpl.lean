module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBurstKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFaceKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident.Dirty
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFilm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentDamping
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.FourthAxialComplexAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLiftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Patch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Like

/-!
# Clean bursts and singleton constraint precision

The damping argument puts a price on the Eulerian constraint
of the physical light wave, even on tiny arcs in a clean direction.
We need a similar price on the constraint *of our burst* — for the
nominal burst, and for the infinitesimal clean variation. We
pass through three operations: exact coordinate pull; replacing
the wave by its equivalent in the ink burst; and using restricted
series along the variation. This last step avoids formal differentiation
of the earlier estimates.

We finish the construction of the clean bursts here (`Assembly.bursts`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident

set_option autoImplicit false

noncomputable section
set_option synthInstance.maxSize 512

open scoped EvRW Price

open Fifth Fifth.Canon ER
open scoped Accelerate FastAdditive

namespace Constraint
open scoped ER.PolyRel.Tactic

/-! ## Constraint algebra -/

lemma constraint_map (s : Frozen) (g : TenF) {w : CT} {x : X 4}
    (hw : DifferentiableAt ℝ w x) (A : ℂ →L[ℝ] ℂ) (i : Fin 4) :
    s.linCℂ g (fun y i => A (w y i)) x i = A (s.linCℂ g w x i) := by
  have d := (ContinuousLinearMap.piMap fun _ => A).differentiableAt.comp x hw
  have e (L : ℂ →L[ℝ] ℝ) :
      L (s.linCℂ g (fun y i => A (w y i)) x i) = L (A (s.linCℂ g w x i)) :=
    (s.linCℂ_real g L d i).trans (s.linCℂ_real g (L.comp A) hw i).symm
  exact Complex.ext (e Complex.reCLM) (e Complex.imCLM)

variable {x : ℋ (X 4)}

abbrev test (b : Base) := b.frozen.linCℂ b.g

/-! ## Along arcs -/

def curves : PolyRel (Cur × ℝ) ℂ ℂ where
  rel _ f _ := K.Plot .arc (fun [i : Cur] t => f (i, t))
  zero _ := .zero
  rat _ := .const_bd (K.const_bd _)
  add := Scale.Plot.add
  mul := Scale.Plot.mul

-- PolyRel helper: second representative doesn't matter; pick any sample value.

lemma curve {f : ℋ (ℝ → ℂ)} (h : curves.rel 0 (fun p => @f p.1 p.2) (@f ⟨0⟩ 0)) :
    K.Plot .arc f := h

variable [Epoch]

-- The world of evaluation points is thick for renewal.
-- The hypothesized field-value plots pass to first derivatives;
-- the metric inverse plots by closeness to a fixed reference.
-- Then it is polynomial evaluation.

lemma plot_test [Ladder] {b : ℋ (ℝ → Base)} (h : ∀ t : ℋ ℝ, K.Bd 0 t → Base.Regular (b t))
    (hp : ∀ x : ℋ (X 4), World x → K.Plot .arc (fun t => (b t).pack x))
    {w : ℋ (ℝ → CT)} {e d : ℝ}
    (hs : ∀ t : ℋ ℝ, K.Bd 0 t → ∀ x : ℋ (X 4), World x → K.Sym d e (w t) x)
    (hw : ∀ x : ℋ (X 4), World x → K.Plot .arc (fun t => w t x))
    (hx : World x) {b₀ : ℋ Base} (hb : Base.Regular b₀)
    (hc : ∀ t : ℋ ℝ, K.Bd 0 t → K.Bd (-0.1) ((b t).g x - b₀.g x)) :
    K.Plot .arc (fun t => test (b t) (w t) x) := by
  have g := (hp _ hx).fst.fst
  have a := (hp _ hx).fst.snd
  have u := hb.toOk.plot_inverse hx g hc
  have dg (j : Fin 4) := Scale.plot_local_pds (K := K) (m := .arc) (x := x)
    (fs := fun t => (b t).g)
    (fun t ht _ hy => (h t ht).g _ (beside hx hy.bd))
    (fun _ hy => (hp _ (beside hx hy.bd)).fst.fst) [j]
  have dw (j : Fin 4) := Scale.plot_local_pds (K := K) (m := .arc) (x := x) (fs := w)
    (fun t ht _ hy => hs t ht _ (beside hx hy.bd))
    (fun _ hy => hw _ (beside hx hy.bd)) [j]
  refine .pi fun i => curve ?_
  unfold test Frozen.linCℂ Raw.linCT
  polyrel
  · exact (g.eval _).map Complex.ofRealCLM
  · exact ((dg _).eval _).map Complex.ofRealCLM
  · exact (a.eval _).map Complex.ofRealCLM
  · exact (u.eval _).map Complex.ofRealCLM
  · exact (hw x hx).eval _
  · exact (dw _).eval _

/-! ## The centered positive wave

Take a Lamp operating with sharp cost in the clean regime. Pull its
physical incident wave (`lightWave`, Damping) to the chart. Pass
the constraint price through that pull, through the signed slot
convention and the scale factor.
-/

variable [Facilities] [Ladder]

abbrev ray [Cur] (u : Lamp) (J : Glyph) :=
  lightWave u.k u.f u.fast u.v.lf u.drive J

abbrev shot [Cur] (u : Lamp) (J : Glyph) :=
  centerCT u.f.sender u.k (ray u J)

abbrev body [Cur] (u : Lamp) (J : Glyph) (s : Bool) (x : X 4) :=
  K.val⁻¹ • turn s (shot u J x)

def FeedOK (u : ℋ Lamp) : Prop :=
  Ev (flashUses u.f u.fast = true) →
  Provenance (driveSock u.f.spout) u.v.lf u.k 0 u.drive

structure Pure (e : ℋ LF) (q : ℝ) : Prop where
  lo : b ≤ q
  hi : q ≤ 2*b
  good : LFGood z (0.1*b) e
  clean : ∃ c M, c ≤ -q ∧ LowClean 20 c e M

section

variable {u : ℋ Lamp} (g : Lamp.OK u flashTop (-1) 0.003)
  {J : ℋ Glyph} (hj : Glyph.Good flashTop 0 J)
include g hj

lemma ray_sym (hx : World x) :
    K.Sym 1 10 (ray u J) (u.φ x) := by
  have hv := g.leaf.patch.view _ hx
  have hz : K.Sym 1 0 (carrier.wave (.harm u.f.port 1)) (u.φ x) := by
    simpa only [Scale.Sym, Real.rpow_one, Real.rpow_zero] using
      (Cell.view_carrier u.last).wave hv (g.leaf.patch.allowed _ hx _ .one)
  have he := g.rough hj (wide hx)
  exact hz.ksmul₀ ((he.kcost (by price)).kmono (by norm_num))

lemma shot_sym (hx : World x) : K.Sym 1 10 (shot u J) x :=
  Wider.pull_sym _ _ (by price) (ray_sym g hj hx)

lemma body_sym (s : Bool) (hx : World x) : K.Sym 1 10 (body u J s) x := by
  unfold body
  simp only [← turnL_apply]
  exact (Gauge.Sym.kconst (K.val_mag.inv.bd.mono (by price))).ksmul₀
    ((shot_sym g hj hx).clm (turnL s))

variable [Damping] {q : ℝ} (p : Pure u.v.lf q) (hn : FeedOK u)
include p hn

lemma shot_cost (hx : World x) :
    K.Bd (0.020*b-q) (test (printBase u.f.sender u.k u.v.lf) (shot u J) x) := by
  obtain ⟨c, M, hc, hm⟩ := p.clean
  obtain ⟨_, _, _, _, row⟩ := g.row g.tip hj
  have hv := g.leaf.patch.view _ hx
  exact Recenter.linC _ _ hx g.lf ((ray_sym g hj hx).uc _ le_top)
    (Damping.silence p.lo p.hi hc p.good hm g.leaf row hn
      (g.leaf.patch.input.and g.leaf.patch.port)
      ((g.coarse hj).mono le_rfl (by norm_num))
      (Cell.view_work20 hv (.all (fun h => h))) hv
      ((g.leaf.offset (wide hx)).mono (by price)))

lemma body_cost (s : Bool) (hx : World x) :
    K.Bd (0.020*b-q) (test (printBase u.f.sender u.k u.v.lf) (body u J s) x) := by
  let A : ℂ →L[ℝ] ℂ :=
    if s then .id ℝ ℂ else Complex.conjCLE.toContinuousLinearMap
  refine .pi fun i => ?_
  have z := (K.const_bd A).clm_apply ((shot_cost g hj p hn hx).coord i)
  refine ((K.val_mag.inv.bd.smul z).mono (by price)).congr ?_
  evt [(shot_sym g hj hx).uc.diff le_top] with hd
  cases s <;> exact (constraint_map _ _ hd (K.val⁻¹ • A) i).symm

end

/-! ## Damping in the ink burst -/

omit [Facilities] in
/-- Transfer the constraint price between displacements agreeing in
powers: their jets are equal, thus so are those of the constraints. -/
lemma transfer {u v : ℋ CT} {a b d : ℝ}
    (hu : ∀ x : ℋ (X 4), World x → K.Sym 1 a u x)
    (hv : ∀ x : ℋ (X 4), World x → K.Sym 1 b v x)
    (he : ∀ x : ℋ (X 4), World x → K.Negl (u x - v x))
    {s : ℋ Base} (h : Base.Regular s) (hx : World x)
    (hd : K.Bd d (test s v x)) :
    K.Bd d (test s u x) := by
  have ju := Scale.CJ.of_sym (hu _ hx)
  have jv := Scale.CJ.of_sym (hv _ hx)
  have sub : K.CJ x (u - v) (K.jetC4 x u - K.jetC4 x v) :=
    fun i => (ju i).sub (jv i)
  have eq : K.jetC4 x u = K.jetC4 x v := by
    refine sub_eq_zero.mp (sub.zero_iff.mpr fun w e => ?_)
    have hm := Ret.renew_sub (fun _ hy => hu _ (beside hx hy))
      (fun _ hy => hv _ (beside hx hy)) (fun _ hy => he _ (beside hx hy) (e-w.length))
    exact (hm.kword w).mono (by price)
  rw [eq] at ju
  apply Scale.Bd.pi
  intro i
  have lift := h.toOk.lift hx
  have cu := lift.linCℂ ju i
  have cv := lift.linCℂ jv i
  refine (Scale.asc_bd (cu.modt [])).mp ?_
  rw [cu.asc [], ← cv.asc []]
  exact (Scale.asc_bd (cv.modt [])).mpr (hd.coord i)

variable {P : ℋ Pixel} {c : Tint} {n : ℋ ℤ} {v : ℋ Low}

lemma representation (g : Setup c P n v (-1) 0.003) (i : Slot) (hx : World x) :
    Ev (pulseWave n v P i x = body (pulse n v P i) (stamp P i) (sign P i) x) := by
  evt [(g.lamp i).leaf.patch.phase _ hx _ Tone.one] with he
  rw [pulseWave, body, shot, centerCT_eq, ray, lightWave, Carrier.wave, he,
    Int.cast_one, one_mul, centerMap, pullSymℂ_smul, Lamp.out, pullTenℂ_eq]
  rfl

variable [Damping]

/-- Final clean singleton constraint precision.
`representation` and the link give agreement in powers with `body`. -/
lemma singleton (g : Setup c P n v (-1) 0.003) {q : ℝ} (p : Pure v.lf q)
    (i : Slot) (hn : FeedOK (pulse n v P i)) (hx : World x) :
    K.Bd (0.020*b-q) ((inkBurst n c P v).constraint i x) := by
  obtain ⟨s, hs⟩ := Ev.exists_const (sign P i)
  have hl := (g.lamp i).broad
  have hj := stamp_top g.ok i
  refine transfer (fun _ => g.link.wave i) (fun _ => body_sym hl hj s)
    ?_ (PrintKit.regular c.sender n g.low.lf) hx ?_
  · intro y hy
    refine Like.trans (g.link.error i _ hy) (.of_eq ?_)
    evt [representation g i hy, hs] with e hs
    rw [e, hs]
  · have cost := body_cost hl hj p hn s hx
    have he : Ev ((pulse n v P i).f.sender = c.sender) := thread_sender g.ok i
    evrw [he] at cost
    exact cost

/-! ## Nominal and tiny variation -/

variable (kit : CleanKit) (n : ℋ ℤ) (h : Pixel.Valid P c)

include kit h

-- Calibration: purity from nominal clean result, provenance if
-- drive used since we're using the templates.

lemma finish (i : Slot) (hx : World x) :
    K.Bd (-1.976*b) ((inkBurst n c P (calScene c.sender)).constraint i x) := by
  refine (singleton (calibrated n h)
    ⟨by price, le_rfl, View.Band.zero, _, _, by price, kit.nominal20⟩
    i ?_ hx).mono (by price)
  intro hu
  have e := calDrive n (thread_valid h i) i.2 hu
  evrw [pulse_cal n h i] at e
  evrw [← e.mono (fun e => e.2)]
  exact BusCode.drive_provenance _ (e.mono fun e => e.1) n

variable (hc : c ≠ .act) (i : Slot) (hx : World x)

include hc hx

omit kit [Damping] in
lemma arc {f : ℋ LF} (hf : PrintDir f) :
    K.Plot .arc (fun t => (pathLine n c P f t).constraint i x) :=
  plot_test
    (fun _ ht => PrintKit.regular c.sender n (PrintKit.line hf ht))
    (fun _ => PrintKit.plot c.sender n (fun _ => PrintKit.line hf) (PrintKit.line_plot hf))
    (fun _ ht _ => (pathLine_setup n h hc hf ht).link.wave i)
    (fun _ => pathLine_plot n h hc hf i)
    hx (PrintKit.clean_nom c.sender).regular
    (fun _ ht => (PrintKit.close _ _ (PrintKit.line hf ht) hx).mono (by price))

variable {z : ℋ TenF} (hz : Clean z)
include hz

lemma tiny {t : ℋ ℝ} (ht : K.Bd (-(1.69*b)) t) :
    K.Bd (-1.81*b) ((pathLine n c P (linLowLF z) t).constraint i x) := by
  have hf := PrintKit.clean_dir hz
  have hs := (ht.div PrintKit.gain.lo).mono
    (by price : -(1.69*b) - 10 ≤ -(1.69*b))
  refine (singleton (pathLine_setup n h hc hf (ht.mono (by price)))
    (q := 1.83*b) ?_ i (fun hu => (hc (used h i hu)).elim) hx).mono (by price)
  exact ⟨by price, by price,
    (hf.const_smul hs).mono le_rfl le_rfl (by price),
    _, _, by price, kit.line le_rfl (by unfold uBudget; price) hs hz⟩

-- Read the variation at scale -(1.69*b): we still save
-- 1.81*b - 1.69*b minus the print gain.

lemma rate :
    K.Bd (-0.078*b) (printGain • K.pcoeff .arc
      (fun t => (pathLine n c P (linLowLF z) t).constraint i x) 1) := by
  have s := K.pow_mag (-(1.69*b))
  have e := (arc n h hc i hx (PrintKit.clean_dir hz)).pcoeff_comp_mul
    (s.bd.mono (by price)) 1
  have eb := Scale.pcoeff_bd (K := K) (m := .arc)
    (f := fun t => (pathLine n c P (linLowLF z) (K.val ^ (-(1.69*b)) * t)).constraint i x)
    (fun _ ht => tiny kit n h hc i hx hz ((s.bd.mul ht).mono (by price))) 1
  refine ((PrintKit.gain.bd.smul (s.inv.bd.smul ((Like.symm e).bd eb))).mono (by price)).congr ?_
  evt [s.lo.ne_zero] with hs
  rw [zpow_one, inv_smul_smul₀ hs]

end Constraint

namespace Assembly

/-! ## Substituting eventual equals into the burst axioms -/

variable {x : ℋ (X 4)} {u v : ℋ Burst}

lemma jet_equal {f g : ℋ (X 4 → ℂ)} (h : Ev (f = g)) :
    K.jet x f = K.jet x g := by
  refine Jet.ext fun _ => Scale.asc_congr ?_
  evt [h]; rw [h]

lemma germ_equal (h : Ev (u = v)) : Burst.germ u x = Burst.germ v x := by
  have b : Base.germ u.b x = Base.germ v.b x :=
    funext fun _ => jet_equal (by evt [h]; simp only [h])
  have w (s : Finset Slot) i :
      K.jet x (fun y => u.wave s y i) = K.jet x (fun y => v.wave s y i) :=
    jet_equal (by evt [h]; simp only [h])
  unfold Burst.germ
  simp only [b, w]

variable [Epoch]

lemma valid_equal {d e t : ℝ} {p : ℋ Polar} {b : ℋ Base}
    (h : Ev (u = v)) (hs : Valid e d b p u t) :
    Valid e d b p v t where
  polar := hs.polar
  regular := by evrw [← h]; exact hs.regular
  close := by evrw [← h]; exact hs.close
  shape := by evrw [← h]; exact hs.shape
  shell x hx s hne i := by
    have he : K.jet x (fun y => u.force y i) = K.jet x (fun y => v.force y i) :=
      jet_equal (by evt [h]; simp only [h])
    rw [← germ_equal h, hs.shell _ hx s hne, he]

/-! ## Zero paths and stationary reads -/

lemma zero_motion {e d B : ℝ} {p : ℋ Polar}
    (hv : Valid e d u.b p u 10)
    (hs : ∀ (i : Slot) (y : ℋ (X 4)), World y → K.Bd B (u.wave {i} y)) :
    Motion e d p u 0 0 (fun _ => u) where
  cost := .zero
  valid _ _ := hv
  base_plot _ hx := by
    have g := hv.regular
    exact .const_bd (((g.g _ hx).kval.prodMk (g.a _ hx).kval).prodMk
      ((g.s _ hx).kval.prodMk ((g.lam _ hx).kval.prodMk (g.f _ hx).kval)))
  single_plot i _ hx := .const_bd (hs i _ hx)
  base _ _ := Like.refl
  single _ _ _ := Like.refl
  base_var _ _ := Like.of_eq (.all (zero_smul ..))
  constraint _ _ _ := Scale.Bd.zero.congr (.all (zero_smul ..).symm)
  tangent := .all (by intro; simp only [Burst.tangent, zero_smul]; rfl)

lemma zero_row (f : ℋ Face) : Face.OkVar f 0 where
  symm _ _ _ _ := .all rfl
  reg _ _ _ _ _ := .zero
  minus_small _ _ _ _ _ := Scale.Bd.zero.congr (.all (by
    intro
    change 0 = minus _ 0
    rw [minus_eq, map_zero]))

lemma zero_reads (p : ℋ Polar) (t : ℋ Payload) (i : Slot) :
    Reads p 0 0 t i := by
  intro x hx
  refine Scale.Bd.zero.congr (.all ?_)
  intro
  have hz : (0 : Burst).face p i = 0 := by
    funext y
    exact smul_zero _
  rw [hz]
  have hz : faceJet 0 x = 0 := by
    funext j
    cases j
    · rfl
    · exact pd_const ..
  simp [hz, FaceCoef.eval, turn]

/-! ## Windows for a given loom -/

variable {c : Tint} {P : ℋ Pixel} (kit : CleanKit)
variable (n : ℋ ℤ) (h : Pixel.Valid P c)
variable {k : ℋ Loom} (hk : Ev (P.base.loom = k))
variable (hc : c ≠ .act)

section
include hk

omit [Epoch] in
lemma beam (i : Slot) : Ev (thread P i = k.beam i.1) :=
  hk.mono fun e => congrArg (fun k : Loom => k.beam i.1) e

variable [Facilities] [Ladder]
include h

lemma row_ok [FaceKit] (i : Slot) :
    Face.Ok (printFace (k.beam i.1) i.2) (nom c.sender) (P.polar.eye i.1) := by
  have g := FaceKit.row (thread_valid h i) i.2
  evrw [thread_sender h i] at g
  evrw [← beam hk i]; exact g

lemma dark [FaceKit] : Window.Ok P.polar (nom c.sender) 0 (darkWindow k) where
  reset := .zero
  clean := PrintKit.clean_nom _
  row := row_ok h hk
  dRow _ := zero_row _
  frames := frames k
  agree := .all (.inr ⟨rfl, rfl, rfl, rfl⟩)

include hc

lemma loom_early (j : Bool) : Ev ((k.beam j).sender = false) := by
  evt [beam hk (j, true), thread_early h hc (j, true)] with e hs
  rw [e] at hs
  exact hs

lemma lit_window [FaceKit] {z : ℋ TenF} (hz : Clean z) :
    Window.Ok P.polar (nom c.sender) (dPrint false n (linLowLF z))
      (liveWindow n (linLowLF z) k) where
  reset := FaceKit.bias n (PrintKit.clean_dir hz)
  clean := by rw [sender_false hc]; exact PrintKit.clean n hz
  row := row_ok h hk
  dRow i := by
    have hf := loom_early h hk hc i.1
    have g := FaceKit.var n (PrintKit.clean_dir hz) hf
    evrw [← hf.mono (fun hf => unchanged_face hf i.2)] at g
    exact g
  frames := frames k
  agree := by
    evt [Ev.forall_finite.mpr (loom_early h hk hc)] with hs
    exact .inl (fun j => ⟨(unchanged_face (hs j) false).symm, rfl⟩)

end

/-! ## Calibration and variation -/

variable [FilmKit]

-- At calibration the base is nominal. To make this equality definitional
-- we packaged `calBurst` with its base suitably replaced. Now we can do
-- everything via eventual equality to the corresponding `inkBurst`.
-- In particular for `Valid` (which involves factorization via the jet
-- of that base). Also, prefer going through this eventual equality even
-- on unchanged fields in some cases: this avoids expensive defeq checks
-- (e.g. on `Reads` and `Mute` below).

lemma equals (n : ℋ ℤ) (c : Tint) (P : ℋ Pixel) :
    Ev (inkBurst n c P (calScene c.sender) = calBurst n c P) := by
  evt [FilmKit.data] with hf
  have h : (inkBurst n c P (calScene c.sender)).b = nom c.sender := by
    change printBase _ _ 0 = _
    simp only [nom, printBase, printFraction_zero]
    rw [hf.base]
  rw [calBurst, ← h]

lemma pathLine_zero (n : ℋ ℤ) (P : ℋ Pixel) (hc : c ≠ .act) (f : ℋ LF) :
    Ev (pathLine n c P f 0 = calBurst n c P) := by
  evt [equals n c P] with he
  rw [← he, pathLine]; congr 1
  simp [lineScene, printLine, calScene, sender_false hc]

variable [Facilities] [Ladder]

section
include h

lemma valid (t : ℝ) (ht : 0.006 ≤ t) :
    Valid c.x c.h (nom c.sender) P.polar (calBurst n c P) t :=
  valid_equal (equals n c P) ((calibrated n h).valid (by unfold flashTop; price))

include hk in
lemma reads_ok (i : Slot) :
    Reads P.polar (printFace (k.beam i.1) i.2).coef (calBurst n c P) P.payload i := by
  evrw [← beam hk i, ← equals n c P]
  exact cal_read n h i

variable [Damping]
include kit

lemma constraint (i : Slot) (hx : World x) :
    K.Bd (-1.976*b) ((calBurst n c P).constraint i x) := by
  evrw [← equals n c P]; exact Constraint.finish kit n h i hx

include hk in
lemma cal [FaceKit] :
    Lit c.x c.h P.polar (calBurst n c P) 0 (darkWindow k) ∧
    Fits c.h P.polar (calBurst n c P) 0 (darkWindow k) P.payload := by
  refine ⟨⟨valid n h _ le_rfl, dark h hk, fun i _ => constraint kit n h i, 0, _,
      zero_motion (B := 8500) (valid n h _ (by price)) ?_⟩,
    ⟨fun i _ _ => cost h i _, reads_ok n h hk, zero_reads _ _⟩⟩
  intro i x hx
  exact ((calibrated n h).link.wave i hx).kval

include hc

lemma motion {z : ℋ TenF} (hz : Clean z) :
    Motion c.x c.h P.polar (calBurst n c P) (liveBurst n c P (linLowLF z))
      printGain (pathLine n c P (linLowLF z)) where
  cost := PrintKit.gain.bd.mono (by price)
  valid _ ht :=
    (pathLine_setup n h hc (PrintKit.clean_dir hz) ht).valid (by unfold flashTop; price)
  base_plot _ hx :=
    PrintKit.plot c.sender n (fun _ ht => PrintKit.line (PrintKit.clean_dir hz) ht)
      (PrintKit.line_plot (PrintKit.clean_dir hz)) hx
  single_plot i _ hx := pathLine_plot n h hc (PrintKit.clean_dir hz) i hx
  base _ _ := Like.of_eq ((pathLine_zero n P hc _).mono fun e => by rw [e])
  single _ _ _ := Like.of_eq ((pathLine_zero n P hc _).mono fun e => by rw [e])
  base_var _ _ := by
    change K.Negl (printVar (linLowLF z) (fun e => (printBase c.sender n e).pack _) -
      (dPrint false n (linLowLF z)).pack _)
    rw [sender_false hc]
    exact Like.of_eq (PrintKit.coeff.mono fun h => h _ _ _ _)
  constraint i _ hx := Constraint.rate kit n h hc i hx hz
  tangent := .all rfl

include hk

lemma live [FaceKit] {z : ℋ TenF} (hz : Clean z) :
    Lit c.x c.h P.polar (calBurst n c P) (liveBurst n c P (linLowLF z))
      (liveWindow n (linLowLF z) k) ∧
    Fits c.h P.polar (calBurst n c P) (liveBurst n c P (linLowLF z))
      (liveWindow n (linLowLF z) k) P.payload := by
  refine ⟨⟨valid n h _ le_rfl, lit_window n h hk hc hz, fun i _ => constraint kit n h i,
      _, _, motion kit n h hc hz⟩, ⟨fun i _ _ => cost h i _, reads_ok n h hk, fun i => ?_⟩⟩
  have g := live_read n h hc (PrintKit.clean_dir hz) i
  evrw [beam hk i] at g
  exact g

end

/-! ## End of construction -/

include kit in
public lemma bursts [FaceKit] [Damping] : BurstKit where
  scene := scene
  dirty n _ _ h := fun hv =>
    (setup n h hv (fun _ => hv.drive)).valid (by unfold flashTop; norm_num; price)
  dirty_cheap n _ _ h := fun hv hd =>
    (setup n h hv hd).valid (by unfold flashTop; norm_num; price)
  path n _ _ _ h hp := fun hv => path n h hp hv
  mute n _ _ h := fun hv _ hx hh =>
    (blank_exists h hh).imp fun _ => (setup n h hv (fun _ => hv.drive)).link.mute hx
  cal n _ _ h := fun hk => cal kit n h hk
  live n _ hc _ h := fun hk _ hz => live kit n h hk hc hz
  live_path n c _ _ P h hp f hf :=
    tangent_path (u := fun t s => pathLine n c (P t) f s) _
      (fun _ hs => path n h hp (low (PrintKit.line hf hs)))
  live_mute n c hc P h _ hf _ hx hh := by
    obtain ⟨i, hi⟩ := blank_exists h hh
    refine ⟨i, ?_, live_mute n h hc hf hx hi⟩
    evrw [← equals n c P]
    exact (calibrated n h).link.mute hx hi

end Assembly

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident
