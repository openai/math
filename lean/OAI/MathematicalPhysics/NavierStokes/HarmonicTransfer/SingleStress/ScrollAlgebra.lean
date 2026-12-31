module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symbols
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingleStress.Take

/-!
# Regularity: the scroll algebra

Starting from any successful performance in the charging solve,
we read physical quantities in the chamber. Even after operations
and differentiation in the chamber we have:

* matching in collars of seams;
* extensions to lifts at independent angle (in particular we
  get caps even at the quiet end; cf. `Lift`);
* bounds;
* analytic dependence on steady discs.

We draw the conclusions together, for each field: that it's a
`Scroll`. This admits arithmetic and differentiation, except
that vertical differentiation needs care: we include a factor
muting the result at all seams.

We track a formal degree for paying the bounds. These are coarse
bounds, not tight rates, used ultimately just to get under the
archive fare.

Context: Paper II, charging solve. Continuing the calculus in
`Take`. The extension statement will be useful for other solves
out of the quiet end of charging; the matching and bounds for the
direct use of charging in the archive; and the discs for analytic
dependence on the force parameter, among other uses.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.SingleStress

open Analysis.AsymptoticField LayerCharging FiberEquations Set
open scoped FastPack Fast
-- We fix one solver context here.

/-! ## Bounds -/

variable [Scale] [Params] [FarApart]

lemma mic {d : PlainPt} (hd : ‖d‖ ≤ scalePowerNorm (-100)) : d ∈ mike.cap := by
  simp only [Prod.norm_def, max_le_iff] at hd
  exact hd

abbrev cost (n : ℕ) := scalePowerNorm 24000 ^ n

omit [Scale] [Params] [FarApart] in
lemma cost_mono : Monotone cost := pow_right_mono₀ (by trop [])

lemma cost_pd {f n} (hf : ‖f‖ ≤ cost n) {d : PlainPt} (hd : ‖d‖ ≤ 1) :
    ‖pd d f‖ ≤ cost (n+1) := by
  refine norm_le_of_strip fun b i => ?_
  rw [pd_apply, cost, pow_succ']
  refine (Packet.pd_bound_of_cap d (r := ns 100) (cpowN_pos _).ne' (mic (by trop [hd])) _).trans ?_
  exact mul_le_mul (by trop []) ((strip_norm_le f b i).trans hf) (norm_nonneg _) (Real.exp_nonneg _)

lemma cost_mul {f g : Volume} {n m} (h : ‖f‖ ≤ cost n) (k : ‖g‖ ≤ cost m) :
    ‖f * g‖ ≤ cost (n+m) :=
  (norm_mul_le ..).trans ((mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h)).trans
    (pow_add ..).ge)

/-! ## Operations on scrolls -/

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
    [EngineLaw] [Meter] [Choir]

/-- Test path for analytic dependence. -/
structure Arc (s r : Bool) (p : 𝓡 → Load) : Prop where
  disc : Disc p
  takes : ∀ z, ‖z‖ < 1 → Take s r (p z)
  steady : Steady p

omit [MovingLoop.Wind] [MovingLoop.Room] [Meter] [Choir] in
lemma Arc.log {s r p} (d : Arc s r p) : Log.Disc (fun z => perform (p z)) :=
  perform_disc d.disc fun z hz => (d.takes z hz).valid

/-- A field of cost degree n, with our four kinds of regularity.

Captured on a *family* indexed by loads, with no claims on
uncontrolled loads, and with analytic dependence only in certain
discs. Only the extension clause involves pre-sampling quantities;
the echo there (`e`) has no norm constraint beyond that implicit
in its type and clearness—much weaker than being an unknown of
the charging solve. -/
structure Scroll (f : Load → Volume) (n : ℕ) : Prop where
  hem {s r l} : Take s r l → Hem (f l)
  extend {s r l} : Take s r l → ∀ b i, ∃ e, ClearEcho false (dial b i) e ∧
    f l b i = sample l b i e
  budget {s r l} : Take s r l → ‖f l‖ ≤ cost n
  rig {s r p} : Arc s r p → Disc fun z => f (p z)

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
    [EngineLaw] [Meter] [Choir] in
lemma disc_pd {f : 𝓡 → Volume} (d : Disc f) (v) : Disc (fun z => pd v (f z)) :=
  d.map ((pd v).restrictScalars 𝓡)

variable [Play] [Riff] [EngineSpec]

namespace Scroll
variable {f g : Load → Volume} {n m : ℕ}

omit [MovingLoop.Wind] [MovingLoop.Room] [BankJump] [EngineLaw] [Meter] [Play] [Riff]
    [EngineSpec] in
lemma congr (h : Scroll f n) (e : ∀ {s r l}, Take s r l → g l = f l) : Scroll g n :=
  ⟨fun t => (e t).symm ▸ h.hem t, fun t => (e t).symm ▸ h.extend t,
    fun t => (e t).symm ▸ h.budget t,
    fun d => (h.rig d).congr fun z hz => (e (d.takes z hz)).symm⟩

omit [BankJump] [EngineLaw] in
lemma one : Scroll (fun _ => 1) 0 :=
  ⟨fun _ _ _ _ _ => by rw [Mouth.lip_one, Mouth.lip_one],
   fun c b i => ⟨_, .one, ((dial b i).sample_one (c.bound b i)).symm⟩,
   fun _ => by simp [cost],
   fun _ => .const _⟩

section

omit [MovingLoop.Wind] [MovingLoop.Room] [BankJump] [EngineLaw] [Meter] [Play] [Riff] [EngineSpec]

lemma add (h : Scroll f n) (k : Scroll g m) : Scroll (fun l => f l + g l) (max n m) where
  hem t _ _ a e := by rw [map_add, map_add, h.hem t _ _ a e, k.hem t _ _ a e]
  budget t := (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le ((h.budget t).trans (cost_mono (le_max_left ..)))
      ((k.budget t).trans (cost_mono (le_max_right ..))))
  rig d := (h.rig d).add (k.rig d)
  extend c b i := by
    obtain ⟨r, a, e⟩ := h.extend c b i
    obtain ⟨s, d, v⟩ := k.extend c b i
    exact ⟨_, a.add d, (congrArg₂ _ e v).trans (map_add _ _ _).symm⟩

lemma vary (h : Scroll f n) {z : Load → 𝓡}
    (hz : ∀ {s r l}, Take s r l → ‖z l‖ ≤ 1)
    (d : ∀ {s r p}, Arc s r p → Disc fun x => z (p x)) :
    Scroll (fun l => z l • f l) n where
  hem t _ _ a e := by rw [ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower, h.hem t _ _ a e]
  budget t := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hz t)).trans (h.budget t)
  rig a := (d a).smul (h.rig a)
  extend {_ _ l} c b i := by
    obtain ⟨r, a, e⟩ := h.extend c b i
    refine ⟨_, a.smul (z l), ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, e, ContinuousLinearMap.map_smul_of_tower]

lemma smul (h : Scroll f n) {z : 𝓡} (hz : ‖z‖ ≤ 1) :
    Scroll (fun l => z • f l) n :=
  h.vary (fun _ => hz) (fun _ => .const _)

lemma sub (h : Scroll f n) (k : Scroll g m) : Scroll (fun l => f l - g l) (max n m) :=
  (h.add (k.smul (z := -1) (by simp))).congr fun _ => by rw [neg_one_smul, sub_eq_add_neg]

end

section

omit [BankJump] [EngineLaw]

lemma zero : Scroll (fun _ => 0) 0 :=
  (one.sub one).congr fun _ => (sub_self _).symm

lemma mul (h : Scroll f n) (k : Scroll g m) : Scroll (fun l => f l * g l) (n+m) where
  hem t _ _ a e := by rw [Mouth.lip_mul, Mouth.lip_mul, h.hem t _ _ a e, k.hem t _ _ a e]
  budget t := cost_mul (h.budget t) (k.budget t)
  rig d := (h.rig d).mul (k.rig d)
  extend c b i := by
    obtain ⟨r, a, e⟩ := h.extend c b i
    obtain ⟨s, d, v⟩ := k.extend c b i
    exact ⟨_, a.mul d, (congrArg₂ _ e v).trans ((dial b i).sample_mul (c.bound b i) r s).symm⟩

lemma sq (h : Scroll f n) : Scroll (fun l => (f l)^2) (n+n) :=
  (h.mul h).congr fun _ => pow_two _

/-! ### Differentiation

To differentiate samples without losing the extension property,
note there is also a chain rule term for phase sampling. At no point
do we need the extensions to commute with differentiation.

Vertical differentiation does not on its own preserve hemming across
faces (it differentiates in the *local* q). Thus the special operation
`mul_dq`.
-/
lemma dt (h : Scroll f n) : Scroll (fun l => dt (f l)) (n+1) where
  hem t _ _ a e := by rw [Mouth.lip_dt, Mouth.lip_dt, h.hem t _ _ a e]
  budget t := cost_pd (h.budget t) (by
    change ‖((((1, 0), 0), 0) : PlainPt)‖ ≤ 1
    simp [Prod.norm_def])
  rig d := disc_pd (h.rig d) _
  extend c b i := by
    obtain ⟨r, a, e⟩ := h.extend c b i
    rw [pd_apply, e]
    exact ⟨_, a.dt.add (((c.clear b i).dt (dial b i).one_le_qRate).call.mul a.rot),
      (dial b i).dt_sample (c.bound b i) (c.clear b i).real _⟩

lemma dx (h : Scroll f n) : Scroll (fun l => dx (f l)) (n+1) where
  hem t _ _ a e := by rw [Mouth.lip_dx, Mouth.lip_dx, h.hem t _ _ a e]
  budget t := cost_pd (h.budget t) (by
    change ‖((((0, 1), 0), 0) : PlainPt)‖ ≤ 1
    simp [Prod.norm_def])
  rig d := disc_pd (h.rig d) _
  extend c b i := by
    obtain ⟨r, a, e⟩ := h.extend c b i
    have q := (dial b i).one_le_qRate
    rw [pd_apply, e]
    exact ⟨_, a.dz.add ((((Clear.one q).smul _).add ((c.clear b i).dz q)).call.mul a.rot),
      (dial b i).dz_sample (c.bound b i) (c.clear b i).real _⟩

lemma mul_dq (h : Scroll f n) (k : Scroll g m) (mute : ∀ {s r l}, Take s r l → Mute (f l)) :
    Scroll (fun l => f l * dq (g l)) (n+(m+1)) where
  hem t := Mute.hem fun j => by rw [j.lip_mul, mute t j, zero_mul]
  budget t := cost_mul (h.budget t) (cost_pd (k.budget t) (by simp [Prod.norm_def]))
  rig d := (h.rig d).mul (disc_pd (k.rig d) _)
  extend c b i := by
    obtain ⟨r, a, e⟩ := h.extend c b i
    obtain ⟨s, d, v⟩ := k.extend c b i
    rw [Pi.mul_apply, Pi.mul_apply, pd_apply, e, v]
    have q := (dial b i).one_le_qRate
    have t := (dial b i).dqS_sample (c.bound b i) (c.clear b i).real s
    exact ⟨_, a.mul (d.turn.add (((c.clear b i).dqP q).call.mul d.rot)),
      (congrArg _ t).trans ((dial b i).sample_mul (c.bound b i) r _).symm⟩

end

end Scroll

/-! ## Obtaining scrolls from sampled fields -/

variable [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
    [BankGood] [SkylineLaw] [PlayPrice]

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
    [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] in
/-- On any mouth the sample is plain: we are in a region with
no phase-angle dependence. This lets us read a seam from a cut. -/
lemma Mouth.lip_cut (j : Mouth) {s red l} (c : Take s red l) {f : Volume} {r slow}
    (a : ClearEcho slow j.F.dial r)
    (e : f j.F.block j.F.strip = sample l j.F.block j.F.strip r) :
    j.lip f = simple (j.F.cut j.e r) := by
  apply Packet.ext_ev; intro x hx
  have p := to_skin hx
  rw [simple_eval _ p, j.F.cut_apply j.hy j.he _ p, j.ev hx, e]
  exact a.ev_sample_face (c.bound _ _) j.hy p j.he

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
    [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] in
lemma hem_of {s red l} (c : Take s red l) {scale f} {r : Stack Echo}
    (a : ∀ b i, ClearEcho scale (dial b i) (r b i))
    (k : ∀ F G, Kiss F G → Seam F G (r F.block F.strip) (r G.block G.strip))
    (e : ∀ b i, f b i = sample l b i (r b i)) : Hem f := by
  intro j j' h q
  rw [j.lip_cut c (a _ _) (e _ _), j'.lip_cut c (a _ _) (e _ _),
    (Seam.cut_iff h).mp (k _ _ h) _ j.he, q]

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
    [BankGood] [SkylineLaw] in
/-- Make a scroll out of a reel field that's clear, stitched,
bounded and depends analytically on the load along arcs. For
hemming we can use just that it's stitched pre-sampling.

We'll use this directly for several ingredients like `area`,
with the four properties respectively supplied by `EngineSpec`
work, seam, work, and disc-dependence of the log. -/
lemma recorded (o : Reel → Echo)
    (a : ∀ {s r l}, Take s r l → ∀ b i, ClearEcho s (dial b i) (o (spool l b i)))
    (k : ∀ {s r l}, Take s r l → ∀ F G, Kiss F G →
      Seam F G (o ((perform l).atFace F)) (o ((perform l).atFace G)))
    (cost : ∀ {s r l}, Take s r l → ∀ b i, ∀ x ∈ plain.dom,
      (dial b i).At (o (spool l b i)) x (scalePowerNorm 24000))
    (rig : ∀ {s r p}, Arc s r p → ∀ b i, Disc fun z => o (spool (p z) b i)) :
    Scroll (fun l => read l o) 1 where
  hem t := hem_of t (r := fun b i => o (spool _ b i)) (a t) (k t) fun _ _ => rfl
  extend t b i := ⟨_, (a t b i).relax, rfl⟩
  budget t := by
    rw [SingleStress.cost, pow_one]
    refine norm_le_of_strip fun b i => le_trans ?_ ((dial b i).norm_le (cost t b i))
    exact (dial b i).norm_sample (t.bound b i) _
  rig d := Disc.pi fun b => Disc.pi fun i =>
    (dial b i).disc_sample (d.log.reel b i).note.phase (rig d b i)
      (fun z h => (d.takes z h).bound b i) (fun z h => d.steady z h b i)

variable [MalletLaw]

-- w and weight via the plain fields defining them, not via `recorded`.
omit [BankGood] [PlayPrice] in
lemma rec_w : Scroll w 1 where
  hem t := t.mute.hem
  extend t b i := ⟨_, (t.report b i).verified.wind_clear.call.relax,
    ((dial b i).sample_call (t.bound b i) _).symm⟩
  budget t := norm_le_of_strip fun b i => by
    rw [w, norm_audible]
    exact (t.report b i).verified.wind_bound.trans (by trop [])
  rig {s r p} d := Disc.pi fun b => Disc.pi fun i => by
    suffices h : Disc (fun z => breeze (p z) b i) from h.map (audible.restrictScalars 𝓡)
    have g := d.log.reel b i
    let a := (dial b i).avg.restrictScalars 𝓡
    have c : Disc (fun z => avgCo b i (spool (p z) b i).co) :=
      (g.co.fst.map a).prodMk ((g.co.snd.fst.map a).prodMk (g.co.snd.snd.map a))
    exact MalletLaw.wind_disc g.note.toDisc c
      (fun z h => ((d.takes z h).report b i).verified)

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
    [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [MalletLaw] in
lemma rec_weight : Scroll weight 1 := by
  have h : Scroll (fun _ b i => audible (thread b i)) 1 := {
    hem t := hem_of t (fun b i => (PlayPrice.thread_clear false b i).call)
      (fun _ _ k => Seam.call (PlayPrice.thread_seam k))
      (fun b i => ((dial b i).sample_call (t.bound b i) _).symm)
    extend t b i := ⟨_, (PlayPrice.thread_clear false b i).call,
      ((dial b i).sample_call (t.bound b i) _).symm⟩
    budget _ := norm_le_of_strip fun b i => by rw [norm_audible]; trop [PlayPrice.thread_le b i]
    rig _ := .const _ }
  exact h.vary (z := Prod.fst) (fun t => (PlayPrice.stress t.valid).trans (by trop []))
    (fun d => d.disc.fst)

section

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
    [BankGood] [SkylineLaw] [MalletLaw]

lemma rec_area : Scroll area 1 :=
  recorded (·.y) (fun t b i => (t.work b i).spot.y_ok.toClearEcho)
    (fun t _ _ k => (t.seam k).y)
    (fun t b i x hx =>
      (((t.work b i).costs x hx).y.at_small sticker_small).mono
        (by trop [MovingLoop.Room.r_upper (point x)]))
    (fun d b i => (d.log.reel b i).y)

lemma rec_shear : Scroll shear 1 :=
  recorded (·.note.u) (fun t b i => (t.work b i).price.u.toClearEcho)
    (fun t _ _ k => (t.seam k).note.1)
    (fun t b i x hx =>
      (((t.work b i).price.cost x hx).u.at_small veer_small).mono
        (by trop []))
    (fun d b i => (d.log.reel b i).note.u)

lemma rec_width : Scroll width 1 :=
  recorded (·.note.D) (fun t b i => (t.work b i).price.D.toClearEcho)
    (fun t _ _ k => (t.seam k).note.2)
    (fun t b i x hx =>
      ((t.work b i).price.cost x hx).D.at_le
        (by trop [MovingLoop.weight_le (point x)])
        (by unfold gain; split <;> trop [MovingLoop.weight_le (point x)]))
    (fun d b i => (d.log.reel b i).note.D)

lemma rec_normal : Scroll normal 1 :=
  recorded (·.g) (fun t b i => (t.work b i).g.toClearEcho)
    (fun t _ _ k => (t.seam k).g)
    (fun t b i x hx =>
      (((t.work b i).costs x hx).g.at_small sticker_small).mono
        (by trop [MovingLoop.Room.r_upper (point x)]))
    (fun d b i => (d.log.reel b i).g)

lemma rec_psi : Scroll psi 1 :=
  recorded (·.psi) (fun t b i => (t.work b i).psi.toClearEcho)
    (fun t _ _ k => (t.seam k).psi)
    (fun t b i x hx =>
      (((t.work b i).costs x hx).psi.at_small sticker_small).mono
        (by trop [MovingLoop.weight_le (point x)]))
    (fun d b i => (d.log.reel b i).psi)

lemma rec_cI : Scroll cI 1 :=
  recorded (·.co.i) (fun t b i => (t.work b i).ticket.draft.voice.2.2.toClearEcho)
    (fun t _ _ k => (t.seam k).co.2.2)
    (fun t b i x hx =>
      (((t.work b i).ticket.draft.cost x hx).2.2.at_small sticker_small).mono
        (by trop []))
    (fun d b i => (d.log.reel b i).co.snd.snd)

end

variable [MeterLaw]

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
    [BankGood] [SkylineLaw] [MalletLaw] in
lemma rec_radial {g} (s : MovingLoop.Symbol g) : Scroll (fun l => radial l g) 1 :=
  recorded (·.read g) (fun t b i => ((t.work b i).spot.voice s).toClearEcho)
    (fun t _ _ k => Seam.meter k (t.work _ _).spot (t.work _ _).spot s (t.seam k).y (t.seam k).z)
    (fun t b i x hx => (((t.work b i).spot.token s x hx).at_small sticker_small).mono (by trop []))
    (fun d b i => meter_disc s (d.log.reel b i).y (d.log.reel b i).z
      (fun z h => ((d.takes z h).work b i).spot))

/-! ### From skin -/

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
    [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
    [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
    [PlayPrice] [MalletLaw] [MeterLaw] in
lemma ink_bound (f) : ‖ink f‖ ≤ ‖f‖ := by
  apply norm_le_of_strip
  intro b i
  rw [ink_apply, norm_audible]
  exact norm_fromSkin f

section

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
    [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [PlayPrice] [MalletLaw] [MeterLaw]

lemma rec_ink (f : Load → Skin)
    (a : ∀ {s r l}, Take s r l → Clean false (f l))
    (k : ∀ {s r l}, Take s r l → ‖f l‖ ≤ cost 1)
    (rig : ∀ {s r p}, Arc s r p → Disc fun z => f (p z)) :
    Scroll (fun l => ink (f l)) 1 where
  hem _ _ _ _ _ := by rw [Mouth.lip_ink, Mouth.lip_ink]
  budget t := (ink_bound _).trans (k t)
  rig d := (rig d).map (ink.restrictScalars 𝓡)
  extend t b i := by
    rw [ink_apply]
    exact ⟨_, ((a t).castSkin (dial b i).one_le_qRate).call,
      ((dial b i).sample_call (t.bound b i) _).symm⟩

lemma rec_pen {f : Skin} (a : Clean false f) (k : ‖f‖ ≤ cost 1) :
    Scroll (fun _ => ink f) 1 :=
  rec_ink _ (fun _ => a) (fun _ => k) fun _ => .const _

lemma Dressing.rec_pen {f g} (d : Dressing f g) : Scroll (fun _ => ink f) 1 :=
  SingleStress.rec_pen d.clear (d.small.trans (by trop []))

lemma rec_metric : Scroll (fun _ => ink metric) 1 :=
  rec_pen .metric (TrigonometricField.norm_le fun x hx => by
    rw [metric_apply hx, norm_algebraMap']
    trop [MovingLoop.Room.g_upper (point x)])

lemma rec_invG : Scroll (fun _ => ink invG) 1 :=
  rec_pen .invG (TrigonometricField.norm_le fun x hx => by
    rw [invG_apply hx, cOfReal_apply, norm_algebraMap', norm_inv]
    trop [MovingLoop.one_le_g (point x)])

lemma rec_invR : Scroll (fun _ => ink invR) 1 :=
  rec_pen .invR (TrigonometricField.norm_le fun x hx => by
    rw [invR_apply hx, cOfReal_apply, norm_algebraMap', norm_inv]
    trop [r_cost_lower (point x)])

lemma rec_strain : Scroll (fun _ => ink strain) 3 :=
  (rec_metric.dt.mul rec_invG).congr fun _ => by
    rw [dt_ink, dt_metric, ink_mul, mul_assoc, g_inv, mul_one]

end

/-! ## Euler fields

Now assemble ingredients, using scroll arithmetic (degree bookkeeping
by kernel reduction).
-/

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
    [BankGood] [SkylineLaw] [MalletLaw] in
lemma rec_vp : Scroll vp 2 :=
  (rec_pen (.pow .radius _) (by trop [show ‖(radius : Skin)‖ ≤ 1 from dress_R.small])).mul
    (rec_radial MovingLoop.symbol_vpHat)

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
    [SkylineLaw] [PlayPrice] [MalletLaw] [MeterLaw] in
lemma rec_potential :
    Scroll (fun l => ink (BankJump.potential (perform l).offer)) 1 :=
  rec_ink _ (fun t => t.reply.psi.relax) (fun t => t.reply.psi_le.trans (by trop []))
    (fun d => BankGood.potential_rig _ d.log.offer (fun z h => (d.takes z h).offer_valid))

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
    [SkylineLaw] [MalletLaw] in
lemma rec_primitive : Scroll primitive 1 :=
  (rec_radial MovingLoop.symbol_phiHat).add (rec_potential.add rec_psi)

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
    [SkylineLaw] [MalletLaw] [MeterLaw] in
lemma rec_cov : Scroll cov 3 :=
  ((rec_invG.mul rec_potential.dx).add (rec_invG.mul rec_psi.dx)).congr fun t => t.cov_eq

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
    [BankGood] [SkylineLaw] [MalletLaw] in
lemma rec_drift : Scroll drift 3 :=
  (dress_R.rec_pen.sq.mul (rec_radial MovingLoop.symbol_vHat)).congr fun t => t.drift_eq

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
    [BankGood] [SkylineLaw] [MalletLaw] in
lemma rec_cA : Scroll cA 3 :=
  (dress_R.rec_pen.sq.mul (rec_radial MovingLoop.symbol_aHat)).congr fun t => t.cA_eq

section

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
    [SkylineLaw] [MalletLaw]

lemma rec_cB : Scroll cB 6 :=
  (rec_drift.add ((Scroll.one.add rec_cA).mul
    (rec_cov.sub ((rec_radial MovingLoop.symbol_mHat).mul rec_normal)))).congr fun t => t.cB_eq

lemma rec_speed : Scroll speed 6 :=
  (((Scroll.one.add rec_cA).mul rec_shear).add rec_cB).congr fun t => t.speed_eq

lemma rec_flux : Scroll flux 7 :=
  (((((Scroll.one.add rec_cA).mul rec_shear.sq).smul (z := 1/2)
    (by trop [])).add (rec_cB.mul rec_shear)).add rec_cI).congr fun t => t.flux_eq

lemma rec_u : Scroll u 7 := rec_invG.mul rec_speed

end
omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
    [BankGood] [SkylineLaw] [MalletLaw] [MeterLaw] in
lemma rec_m : Scroll m 2 := rec_metric.mul rec_width
section

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
    [BankGood] [SkylineLaw] [MalletLaw]

lemma rec_k : Scroll k 2 := rec_invR.mul (rec_radial MovingLoop.symbol_inv_rHat)
lemma rec_h : Scroll h 2 := dress_R.rec_pen.mul (rec_radial MovingLoop.symbol_hHat)
lemma rec_r : Scroll r 3 := dress_R.rec_pen.add (rec_h.mul dress_nr.rec_pen)
lemma rec_z : Scroll z 3 := dress_Z.rec_pen.add (rec_h.mul dress_nz.rec_pen)

end

section

lemma rec_material {f} (s : Scroll f 3) : Scroll (fun l => material l (f l)) 11 :=
  (s.dt.add (rec_u.mul s.dx)).add (rec_w.mul_dq s fun t => t.mute)

lemma rec_Vr : Scroll (fun l => (V l).r) 11 :=
  (rec_material rec_r).congr fun _ => V_r _
lemma rec_Vz : Scroll (fun l => (V l).z) 11 :=
  (rec_material rec_z).congr fun _ => V_z _

end
omit [MeterLaw] [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
    [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [PlayPrice] [MalletLaw] in
lemma rec_Va : Scroll (fun l => (V l).a) 0 :=
  Scroll.zero.congr fun _ => V_a _

lemma rec_pressure : Scroll pressure 22 := by
  have kin := (rec_Vr.sq.add rec_Vz.sq).smul (z := 2⁻¹) (by trop [])
  have work := (rec_Vr.mul rec_r.dt).add (rec_Vz.mul rec_z.dt)
  refine ((((work.sub kin).sub rec_primitive.dt).add rec_flux).sub (rec_weight.mul rec_r)).congr ?_
  intros
  rw [pressure_eq, show (2⁻¹ : 𝓒) = ↑(2⁻¹ : 𝓡) by rw [map_inv₀, map_ofNat], algebraMap_smul]

/-! ## Consequences -/

omit [MovingLoop.Room] [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet]
    [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
    [PlayPrice] [MalletLaw] [MeterLaw] in
lemma Scroll.lift {s r l f n} (h : Scroll f n) (c : Take s r l) : Lift l (f l) where
  extension := h.extend c
  real := by
    funext b i
    obtain ⟨r, a, e⟩ := h.extend c b i
    change star (f l b i) = _
    rw [e]
    exact ((dial b i).sample_star (c.bound b i) r).symm.trans (congrArg _ a.real)
  periodic b i := by
    obtain ⟨r, a, e⟩ := h.extend c b i
    rw [e]
    exact fun j x _ _ => a.period_sample (c.bound b i) (c.clear b i).period j x
  axis := by
    funext b i
    obtain ⟨r, a, e⟩ := h.extend c b i
    rw [da_apply, e]
    exact a.da_sample (c.bound b i)

omit [MeterLaw] [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
    [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [MalletLaw] in
lemma Scroll.lip {s red l f n} (h : Scroll f n) (c : Take s red l) (j : Mouth) :
    ∃ z, Clean false z ∧ j.lip (f l) = simple z := by
  obtain ⟨r, a, e⟩ := h.extend c j.F.block j.F.strip
  exact ⟨_, a.clean_cut j.hy j.he, j.lip_cut c a e⟩

lemma Arc.rim {s r p} (d : Arc s r p) (i) : Disc (fun z => rim (p z) i) :=
  let e := (endpt i).lip.restrictScalars 𝓡
  ((rec_h.rig d).map e).prodMk ((rec_pressure.rig d).map e)

lemma Arc.story {s r p} (d : Arc s r p) : Disc (fun z => story (p z)) :=
  ((((rec_u.rig d).prodMk ((Disc.const _).prodMk (rec_w.rig d))).prodMk
    ((rec_m.rig d).prodMk ((rec_h.rig d).prodMk (rec_pressure.rig d)))).prodMk
    ((Disc.const _).prodMk ((Disc.const _).prodMk (rec_k.rig d)))).prodMk
    ((d.rim _).prodMk (d.rim _))

/-- To check two interpretations agree on the patch, it suffices
they agree on scrolls. -/
lemma patch_congr {B : Type} {l} {f g : Volume → B}
    (e : ∀ {x n}, Scroll x n → f (x l) = g (x l)) :
    (patch l).via f = (patch l).via g := by
  have d := e Scroll.zero
  exact Prod.ext
    (Prod.ext
      (Prod.ext (Prod.ext (e rec_u) (Prod.ext d (e rec_w)))
        (Prod.ext (e rec_m) (Prod.ext (e rec_h) (e rec_pressure))))
      (Prod.ext (Prod.ext d (e .one)) (Prod.ext d (e rec_k))))
    (Prod.ext (e rec_Vr) (Prod.ext (e rec_Vz) (e rec_Va)))

end HarmonicTransfer.SingleStress

end

end OAI.MathematicalPhysics.NavierStokes
