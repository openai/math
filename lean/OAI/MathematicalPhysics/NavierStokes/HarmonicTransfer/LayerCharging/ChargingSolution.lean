module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Drive.Through
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging.Drive

open Analysis.AsymptoticField Set Filter Topology
open MovingLoop
open scoped FastPack

section

/-!
## Vacuum closure for the charging solve

Paper II A4+A6. Once we have our solver for fixed trial bank trace,
the last fixed point is simply a strict analytic feedback: feed the
through outputs to the vacuum jump operator, which gives new bank
traces.

For changes of load just in the tails we control the through changes
at *fixed* trial trace. Then here we can directly rely on analytic
dependence and Schwarz, without running a simultaneous through + bank
comparison.
-/

open scoped Pointwise

variable [Scale]

/-- For analytic strict contractions, a small defect charges the
error without loss (in any closed box). -/
theorem stable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [IsUltrametricDist X] [CompleteSpace X]
    {b : Set X} (hb : IsBox b) {F : X → X} (hr : RigOn F b)
    {θ δ : 𝓡} (hz : θ ≠ 0) (hθ : ‖θ‖ < 1) (hm : MapsTo F b (θ • b))
    (hn : δ ≠ 0) (hδ : ‖δ‖ < 1)
    {u v : X} (hv : v ∈ b) (lim : Tendsto (fun n => F^[n] v) atTop (𝓝 u))
    (defect : F v - v ∈ δ • b) : u - v ∈ δ • b := by
  have hscale : ‖δ‖ < ‖δ / θ‖ := by
    rw [norm_div, lt_div_iff₀ (norm_pos_iff.mpr hz)]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hn) hθ
  apply (hb.scale δ).isClosed.mem_of_tendsto (lim.sub_const v)
  refine Eventually.of_forall fun n => ?_
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, sub_self]
    exact (hb.scale δ).zero
  | succ n ih =>
    have h := hr.schwarz hb.toIsDisk (hb.scale θ).toIsDisk
      (hb.scale θ).isClosed hm hδ hscale hv ih
    rw [← mul_smul, div_mul_cancel₀ _ hz] at h
    rw [Function.iterate_succ_apply', ← sub_add_sub_cancel _ (F v)]
    exact (hb.scale δ).add h defect

private abbrev θ := ns (-0.1)
private theorem θnz : θ ≠ 0 := (cpowN_pos _).ne'
private theorem θsmall : ‖θ‖ < 1 := by trop []

variable [Params] [FarApart] [MovingLoop]

section
variable [Wind] [Room] {s : Bool} {t : Trace}

private theorem trial_iff :
    Trial s t ↔ Stamp s .level t.1 allowance ∧ Stamp s .area t.2 allowance :=
  ⟨fun ht => ⟨trace_tan ht, trace_flux ht⟩,
    fun h => ⟨h.1.clean, h.2.clean, h.1.norm_le, h.2.bound⟩⟩

private theorem trial_box (s) : IsBox {t | Trial s t} := by
  rw [show {t | Trial s t} =
      {u | Stamp s .level u allowance} ×ˢ {u | Stamp s .area u allowance}
    from Set.ext fun _ => trial_iff]
  exact (Stamp.box s _ allowance_pos.le).prod (Stamp.box s _ allowance_pos.le)

private theorem scaled {θ : 𝓡} (hθ : θ ≠ 0) {M : ℝ} (hm : M ≤ ‖θ‖ * allowance)
    (hc : Clean s t.1) (hd : Clean s t.2) (ht : BankJump.InnerSmall t M) :
    t ∈ θ • {t | Trial s t} :=
  ⟨θ⁻¹ • t, trial_iff.mpr
    ⟨(Stamp.level hc ht.tan).rescale hθ hm, (Stamp.rescale ⟨hd, ht.flux⟩ hθ hm)⟩,
    smul_inv_smul₀ hθ _⟩

end

variable [BankJump]

/-- Take the fixed point to finish an engine from a trial solver. -/
@[implicit_reducible]
def closeBank (solve : Load → Trace → Log) : Engine where
  showing := solve
  bank l := boxLimit (fun t => BankJump.respond (solve l t).offer)

variable [Engine] [Protocol]

def reply (l : Load) (t : Trace) : Trace :=
  BankJump.respond (showing l t).offer

/-- Laws needed to feed the solver to vacuum. `bank_eq` will hold
definitionally for `closeBank`. -/
structure Feedback : Prop where
  bank_eq (l) : bank l = boxLimit (reply l)
  valid {s r l t} : Valid s r l → Trial s t → BankJump.Valid s (showing l t).offer
  disc {s r} {l : 𝓡 → Load} {t : 𝓡 → Trace} : Disc l → Disc t →
    (∀ z, ‖z‖ < 1 → Valid s r (l z)) → (∀ z, ‖z‖ < 1 → Trial s (t z)) →
    Log.Disc (fun z => showing (l z) (t z))
  shared {s r l l' t} : Valid s r l → Valid s r l' → Trial s t →
    l.1 = l'.1 → SameFront l.2 l'.2 →
    Shared (showing l t) (showing l' t) (scalePowerNorm 0.005 * purse r)

variable [Wind] [Room] [BankGood]
variable {s red : Bool} {l : Load} {t : Trace}

namespace Feedback

variable (h : Feedback)
include h

omit [Wind] [Room] in
theorem rig (s red) :
    RigOn (Function.uncurry reply) ({l | Valid s red l} ×ˢ {t | Trial s t}) := by
  intro p dp hp
  have dout := (h.disc dp.fst dp.snd (fun z hz => (hp z hz).1)
    (fun z hz => (hp z hz).2)).offer
  exact BankGood.respond_rig s dout fun z hz => h.valid (hp z hz).1 (hp z hz).2

private theorem small (vl : Valid s red l) :
    MapsTo (reply l) {t | Trial s t} (θ • {t | Trial s t}) := by
  intro t ht
  have out := BankGood.reply (h.valid vl ht)
  exact scaled θnz (by trop []) out.tan out.flux out.small

theorem result (s red) :
    RigOn bank {l | Valid s red l} ∧
    ∀ l, Valid s red l → Trial s (bank l) ∧
      reply l (bank l) = bank l ∧
      ∀ t, Trial s t → Tendsto (fun n => (reply l)^[n] t) atTop (𝓝 (bank l)) := by
  rw [funext h.bank_eq]
  have hb := trial_box s
  obtain ⟨hr, hx⟩ := hb.boxLimit_spec reply (h.rig s red) θsmall
    (fun l vl _ ht => h.small vl ht)
  exact ⟨hr, fun l vl => ⟨hb.smul_subset θsmall.le (hx l vl).1, (hx l vl).2⟩⟩

theorem response_change {l' : Load} (vl : Valid s red l) (vl' : Valid s red l')
    (e : l.1 = l'.1) (fr : SameFront l.2 l'.2)
    {x : 𝓡} (nz : x ≠ 0) (hx : ‖x‖ = scalePowerNorm 0.87 * purse red)
    (ht : Trial s t) :
    reply l t - reply l' t ∈ x • {t | Trial s t} := by
  have v := h.valid vl ht
  have v' := h.valid vl' ht
  have r := BankGood.reply v
  have r' := BankGood.reply v'
  have a := h.shared vl vl' ht e fr
  have hp := purse_positive red
  have sm := BankGood.compare v v' a.yi a.width a.jump
  exact scaled nz (by trop [hx, hp]) (r.tan.sub r'.tan) (r.flux.sub r'.flux) sm

theorem bank_change {l' : Load} (vl : Valid s red l) (vl' : Valid s red l')
    (e : l.1 = l'.1) (fr : SameFront l.2 l'.2)
    {x : 𝓡} (nz : x ≠ 0) (hx : ‖x‖ = scalePowerNorm 0.87 * purse red) :
    bank l - bank l' ∈ x • {t | Trial s t} := by
  have hl := (h.result s red).2 _ vl
  have hl' := (h.result s red).2 _ vl'
  have hr : RigOn (reply l) {t | Trial s t} := by
    intro p dp hp
    have := h.rig s red ((Disc.const l).prodMk dp) (fun _ hz => ⟨vl, hp _ hz⟩)
    simpa only [Function.uncurry] using this
  have lt : ‖x‖ < 1 := by rw [hx]; unfold purse; split <;> trop []
  have hf := h.response_change vl vl' e fr nz hx hl'.1
  rw [hl'.2.1] at hf
  exact stable (trial_box s) hr θnz θsmall (h.small vl)
    nz lt hl'.1 (hl.2.2 _ hl'.1) hf

/-- The vacuum closure supplies analytic and comparative laws for the engine. -/
theorem law : EngineLaw where
  offer_valid lit := by rw [lit.eq]; exact h.valid lit.valid lit.trial
  perform_lit vl := ⟨vl, ((h.result _ _).2 _ vl).1, rfl⟩
  fixed vl := ((h.result _ _).2 _ vl).2.1.symm
  showing_disc := h.disc
  bank_disc dp hp := (h.result _ _).1 dp hp
  shared lit lit' e fr := by
    rw [lit.eq, lit'.eq]; exact h.shared lit.valid lit'.valid lit.trial e fr
  bank_compare := by
    intro s red l l' vl vl' e fr
    have hb := trial_box s
    let M := scalePowerNorm 0.87 * purse red
    have hm : 0 < M := by unfold M purse; split <;> trop []
    let x := cpowN (Real.log M)
    have hx : ‖x‖ = M := norm_cpowN_log hm
    obtain ⟨u, hu, he⟩ := h.bank_change vl vl' e fr (cpowN_pos _).ne' hx
    change x • u = bank l - bank l' at he
    refine ⟨fun z => bank l - z • u, x, ?_, ?_, ?_, ?_, hx.le⟩
    · exact (Disc.const _).sub (Disc.id.smul (.const _))
    · exact fun _ hz => hb.sub (((h.result s red).2 _ vl).1) (hb.smul hz.le hu)
    · simp only [zero_smul, sub_zero]
    · simp only [he, sub_sub_cancel]

end Feedback

end

/-!
## At the outer and inner banks

The induced momentum at a bank satisfies the Hamiltonian conservation
law there. We'll recover smallness from the charged Hamiltonian
increment and get an arclength primitive; we also recover comparison
estimates at the price of just the tail.
-/

abbrev small := scalePowerNorm (-0.84)
abbrev spill := scalePowerNorm (-0.998)

theorem small_pos : 0 < small := Real.exp_pos _
theorem small_lt : small < 1 := by trop []

variable [Scale]

section

variable {F : Face}

theorem end_y (h : F.End) : F.y ∈ yBand.dom := by
  rcases h with rfl | rfl <;> exact zero_mem_yBand

theorem end_first : Face.first.End := .inl rfl

theorem end_last : Face.last.End := .inr rfl

end

variable [Params] [FarApart] [Choir]

section
variable {F : Face}

variable {g : Skin} {f : Echo}

private theorem at_cut (he : F.End) (hf : F.cut 0 f = g) : F.At f g :=
  fun _ hp => by rw [← hf, F.cut_apply (end_y he) Face.center_mem _ hp]

private theorem tip_add (he : F.End) (g) (f : Chorus) :
    F.tip (fun b s => sing g + f b s) = g + F.tip f := by
  rw [Face.tip, Face.pick, map_add, F.cut_sing (end_y he) Face.center_mem]
  rfl

end

variable [MovingLoop] [Wind] [Room]

section
omit [Choir]

variable {slow : Bool} {M : ℝ}

namespace Stamp

variable {u v : Skin} {W W' : Warp}

theorem cheap (hu : Stamp slow W u M) (hv : Stamp slow W' v 1) :
    Stamp slow W (u * v) M := (hu.mul hv).mono (mul_one _).le

theorem half (hu : Stamp slow W u M) : Stamp slow W ((1 / 2 : 𝓡) • u) M :=
  (hu.smul _).mono (by rw [col_half_norm, one_mul])

theorem eq_zero (hu : Stamp slow W u 0) : u = 0 :=
  norm_le_zero_iff.mp hu.norm_le

theorem crude (hu : Clean slow u) : ∃ K, Stamp slow .passage u K := by
  let c := max ‖(metric : Skin)‖ 1
  refine ⟨c * ‖u‖, hu, fun p hp => ?_⟩
  rw [Warp.w, ← mul_assoc]
  refine (u.norm_apply_le p).trans (le_mul_of_one_le_left (norm_nonneg _) ?_)
  rw [weight]; split
  · rw [le_inv_mul_iff₀ (one_pos.trans_le (one_le_g p)), mul_one]
    have h := (metric : Skin).norm_apply_le p
    rw [metric_apply hp, norm_algebraMap'] at h
    exact h.trans (le_max_left ..)
  · rw [one_mul]
    exact le_max_right ..

end Stamp

/-- Bank momentum and flux bound at the source cost. -/
structure Paid (slow : Bool) (u H : Skin) (M : ℝ) : Prop where
  u : Stamp slow .passage u M
  H : Stamp slow .passage H M

theorem bootstrap {u H d f : Skin} (hu : Clean slow u)
    (eq : u = -spread (stride H)) (flux : H = u * d + f)
    (hd : Stamp slow .level d small) (hf : Stamp slow .passage f M) :
    Paid slow u H M := by
  obtain ⟨K, hK⟩ := Stamp.crude hu
  have hm := mul_le_of_le_one_right hf.nonneg small_lt.le
  have step (n : ℕ) : Stamp slow .passage u (max M (K * small ^ n)) := by
    induction n with
    | zero =>
      rw [pow_zero, mul_one]
      exact hK.mono (le_max_right ..)
    | succ n ih =>
      rw [eq, flux]
      exact (((ih.mul hd).mono (by
        rw [max_mul_of_nonneg _ _ small_pos.le, pow_succ, ← mul_assoc K]
        exact max_le_max_right _ hm)).add (hf.mono (le_max_left ..))).stride.spread.neg
  have limit : Tendsto (fun n : ℕ => max M (K * small ^ n)) atTop (𝓝 M) := by
    have e := tendsto_const_nhds (x := M) |>.max
      ((tendsto_pow_atTop_nhds_zero_of_lt_one small_pos.le small_lt).const_mul K)
    rwa [mul_zero, max_eq_left hf.nonneg] at e
  have out : Stamp slow .passage u M :=
    ⟨hu, fun p hp => ge_of_tendsto' (limit.const_mul _) (fun n => (step n).bound p hp)⟩
  exact ⟨out, by rw [flux]; exact ((out.mul hd).mono hm).add hf⟩

/-- The bank equation for the induced momentum. Here a includes a
one-half factor, and includes the principal (constant) contribution. -/
structure Edge (slow : Bool) (u H a b e : Skin) : Prop where
  equation : u = -spread (stride H)
  flux : H = a * u ^ 2 + b * u + e
  u : Stamp slow .level u small
  a : Stamp slow .level a 1
  b : Stamp slow .level b small

variable {u H a b e u' H' a' b' e' : Skin}

namespace Edge
variable (h : Edge slow u H a b e)
include h

theorem phi : stride (-since H) = u := by
  rw [h.equation, map_neg, spread_stride]

theorem single (he : Stamp slow .passage e M) : Paid slow u H M :=
  bootstrap h.u.clean h.equation (by rw [h.flux]; ring)
    ((h.u.cheap h.a).add h.b) he

theorem diff (h' : Edge slow u' H' a' b' e')
    (da : Stamp slow .passage (a - a') M) (db : Stamp slow .passage (b - b') M)
    (de : Stamp slow .passage (e - e') M) :
    Paid slow (u - u') (H - H') M := by
  have uu := h'.u.mono small_lt.le
  refine bootstrap (h.u.clean.sub h'.u.clean) ?_ ?_
    (((h.u.add h'.u).cheap h.a).add h.b)
    ((((da.cheap uu).add db).cheap uu).add de)
  · rw [h.equation, h'.equation, map_sub, map_sub, neg_sub']
  · rw [h.flux, h'.flux]
    ring

end Edge

theorem Paid.phi (h : Paid slow u H M) : Stamp slow .level (-since H) M :=
  (Stamp.level h.H.clean.since ((norm_since _).trans h.H.norm_le)).neg

private theorem integral_eq
    (join : ∀ ξ, u (ChargingGeometry.join, ξ) = 0)
    (eq : TrigonometricField.dt (metric * u) + TrigonometricField.dz H = 0) :
    u = -spread (stride H) := by
  have j (ξ) : (metric * u : Skin) (ChargingGeometry.join, ξ) =
    0 := by rw [TrigonometricField.mul_apply, join, mul_zero]
  rw [spread_def, stride_apply, ← mul_assoc, metric_invG, one_mul,
    show TrigonometricField.dz H = -TrigonometricField.dt
      (metric * u) from (eq_neg_of_add_eq_zero_left
      ((add_comm ..).trans eq)), map_neg, since_dt j,
    mul_neg, neg_neg, ← mul_assoc, mul_comm invG, metric_invG, one_mul]

private theorem jump {d φ g : Skin} {M : ℝ}
    (hd : Stamp slow .passage d M)
    (hφ : Stamp slow .level φ M)
    (hj : Stamp slow .passage (stride φ) M)
    (hg : Stamp slow .passage g M) :
    BankJump.JumpSmall (d + φ, g) M where
  psi := um_add hd.norm_le hφ.norm_le
  tan := by
    rw [Prod.fst, map_add]
    exact (hd.stride.add hj).bound
  flux := hg.bound

end

variable {slow red : Bool} {F : Face}

private theorem integrated {u H : Echo}
    (hy : F.y ∈ yBand.dom)
    (h : BankEquation F (F.dial.avg u) (F.dial.avg H)) :
    F.cut 0 u = -spread (stride (F.cut 0 H)) := by
  apply integral_eq
  · exact fun ξ => (F.cut_apply hy Face.center_mem u
      (show (ChargingGeometry.join, ξ) ∈ skin.dom from ⟨join_mem, trivial⟩)).trans (h.join ξ)
  · let m := F.fiber hy Face.center_mem
    have eq : m.crop (TrigonometricField.dt (metric * F.dial.avg u) +
      TrigonometricField.dz (F.dial.avg H)) = 0 :=
      TrigonometricField.ext fun p hp => (m.crop_apply _ hp).trans (h.equation p hp)
    rw [map_add, m.crop_dt, m.crop_dz, m.crop_mul, m.crop_metric] at eq
    rw [F.cut_def hy Face.center_mem, F.cut_def hy Face.center_mem]
    exact eq

private theorem cut_stamp {f} (hy : F.y ∈ yBand.dom)
    (hf : Voice slow F.dial f)
    (bd : ∀ p ∈ skin.dom, ‖F.dial.avg f (F.pt p 0)‖ ≤ small) :
    Stamp slow .level (F.cut 0 f) small where
  clean := hf.clean_cut hy Face.center_mem
  bound p hp := by rw [F.cut_apply hy Face.center_mem _ hp, Warp.w, one_mul]; exact bd p hp

private theorem cut_coeff {f} (hy : F.y ∈ yBand.dom)
    (hf : Voice slow F.dial f)
    (bd : ∀ x ∈ plain.dom, Token F.dial x f sticker ceiling) :
    Stamp slow .level (F.cut 0 f) small :=
  cut_stamp hy hf fun _ hp => (bd _ (Face.pad hy hp Face.center_mem)).avg.trans (by trop [])

/-! ### The edges of a solved film -/

variable [Play] [Protocol] [Riff] [PlayPrice]

private theorem cut_flux {u : Echo} {c : Coeff} (hy : F.y ∈ yBand.dom)
    (hc : Co.All (Voice slow F.dial) c) (hu : Voice slow F.dial u) :
    F.cut 0 (c.flux u) =
      ((1 / 2 : 𝓡) • (1 + F.cut 0 c.a)) * (F.cut 0 u) ^ 2 +
      F.cut 0 c.b * F.cut 0 u + F.cut 0 c.i := by
  have mul {f g} (hf : Voice slow F.dial f) (hg : Voice slow F.dial g) :
      F.cut 0 (f * g) = F.cut 0 f * F.cut 0 g :=
    hf.cut_mul hg.toClearEcho hy Face.center_mem
  rw [Co.flux, pow_two, map_add, map_add, ContinuousLinearMap.map_smul_of_tower,
    mul (Voice.one.add hc.1) (hu.mul hu), mul hu hu, map_add, F.cut_one hy Face.center_mem,
    mul hc.2.1 hu, pow_two, smul_mul_assoc]

omit [Wind] [Room] in
private theorem stress_zero (i : Input) (hf : F.End) : F.cut 0 (F.pick (stress i)) = 0 :=
  TrigonometricField.ext fun p hp => by
    rw [F.cut_apply (end_y hf) Face.center_mem _ hp, Face.pick, stress,
      ContinuousLinearMap.map_smul_of_tower, Dial.avg_call, TrigonometricField.smul_apply,
      PlayPrice.thread_end hf p hp, smul_zero, TrigonometricField.zero_apply]

variable [Meter] {i j : Input}

def edgeU (F : Face) (i : Input) := F.cut 0 (F.pick (notes i)).u

def edgeH (F : Face) (i : Input) := F.cut 0 (F.pick (reels i)).flux

def edgeA (F : Face) (i : Input) := (1 / 2 : 𝓡) • (1 + F.tip (newA i))

def edgeB (F : Face) (i : Input) := F.tip (newB i)

def edgeE (F : Face) (i : Input) := F.tip (newI i)

def edgePot (i : Input) := -since (edgeH .last i)

omit [Room] [Protocol] [PlayPrice] in
theorem pot_dt (i : Input) : -TrigonometricField.dt (edgePot i) = edgeH .last i := by
  rw [edgePot, map_neg, dt_since, neg_neg]

variable [MeterLaw]

namespace Curve

variable {p} (h : Curve slow red p)
include h

theorem edge_u (F) : Disc (fun z => edgeU F (p z)) :=
  Disc.cmap (h.notes F.block F.strip).u (F.cut 0)

theorem flux (b s) : Disc (fun z => (Drive.reels (p z) b s).flux) := by
  have u := (h.notes b s).u
  have c := h.triple b s
  simp only [Reel.flux, Co.flux, pow_two]
  exact (((Disc.const (1 / 2 : 𝓡)).smul (((Disc.const 1).add c.fst).mul
    (u.mul u))).add (c.snd.fst.mul u)).add c.snd.snd

theorem pot : Disc (fun z => edgePot (p z)) :=
  (Disc.cmap (Disc.cmap (h.flux Face.last.block Face.last.strip) (Face.last.cut 0)) since).neg

end Curve

namespace Fixed

variable (h : Fixed slow red i)
include h

private theorem raw_edge (hf : F.End) :
    let c := F.pick i.staff
    Edge slow (edgeU F i) (edgeH F i)
      ((1 / 2 : 𝓡) • (1 + F.cut 0 c.a)) (F.cut 0 c.b) (F.cut 0 c.i) := by
  have y := end_y hf
  have d := h.draft F.block F.strip
  have u := (h.price F.block F.strip).u
  have eq := (h.ticket ..).bank_equation hf
  have a := cut_coeff y d.voice.1 (fun x hx => (d.cost x hx).1)
  have one : Stamp slow .level 1 1 := Stamp.level .one norm_one.le
  exact ⟨integrated y eq, cut_flux y d.voice u, cut_stamp y u eq.tiny,
    (one.add (a.mono small_lt.le)).half, cut_coeff y d.voice.2.1 (fun x hx => (d.cost x hx).2.1)⟩

theorem edge (hf : F.End) :
    Edge slow (edgeU F i) (edgeH F i) (edgeA F i) (edgeB F i) (edgeE F i) := by
  have e := h.raw_edge hf
  rw [h.staff] at e
  exact e

variable [RiffLaw]

theorem tip_income (hf : F.End) : edgeE F i = F.tip (takeUp source i) := by
  have r := song_radius.voice h.toLegal F.block F.strip
  have t : Voice slow F.dial (stress i F.block F.strip) :=
    Song.stress.voice h.toLegal F.block F.strip
  have cm := r.cut_mul t.toClearEcho (end_y hf) Face.center_mem
  rw [edgeE, Face.tip, Face.pick, newI, map_add, cm]
  rw [show F.cut 0 (stress i F.block F.strip) = 0 from stress_zero i hf, mul_zero, add_zero]
  rfl

theorem outer_income : edgeE .last i = cash source i :=
  (h.tip_income end_last).trans (song_source.rollable h.toLegal).tip_last

theorem inner_paid : Paid slow (edgeU .first i) (edgeH .first i) 0 :=
  (h.edge end_first).single (by
    have e : edgeE .first i = 0 :=
      (h.tip_income end_first).trans (song_source.rollable h.toLegal).tip_first
    rw [e]; exact Stamp.zero)

theorem outer_paid : Paid slow (edgeU .last i) (edgeH .last i) spill :=
  (h.edge end_last).single (by
    rw [h.outer_income]
    exact (due_source.income h.toLegal).mono fare_max)

theorem pot_stamp : Stamp slow .level (edgePot i) spill :=
  h.outer_paid.phi

omit [RiffLaw] in
theorem pot_stride : stride (edgePot i) = edgeU .last i :=
  (h.edge end_last).phi

theorem payout {u v : Line} (hu : Song u) (hv : Song v)
    (hd : ∀ b s, Dotted i b s (u i b s) (v i b s)) :
    Face.last.tip (u i) = Face.first.tip (u i) + cash v i :=
  (hv.rollable h.toLegal).payout (hu.rollable h.toLegal)
    (fun _ _ hk => (Seam.cut_iff hk).mp (hu.seam h.toLegal hk (h.seam hk)) _ Face.center_mem)
    hd

variable (h' : Fixed slow red j) (l : Linked i j)
include h' l

theorem tip_diff {u v : Line} {k : ℕ} (hu : Song u) (hv : Due k v)
    (hd : ∀ b s, Dotted i b s (u i b s) (v i b s))
    (hd' : ∀ b s, Dotted j b s (u j b s) (v j b s)) :
    Stamp slow .passage (Face.last.tip (u i) - Face.last.tip (u j)) (delta red) := by
  have t : Face.first.tip (u i) = Face.first.tip (u j) :=
    congrArg (Face.first.cut 0) (hu.front l .inner (by decide) _)
  rw [h.payout hu hv.toSong hd, h'.payout hu hv.toSong hd', t, add_sub_add_left_eq_sub]
  exact hv.comparison h.toLegal h'.toLegal l

theorem diff_paid :
    Paid slow (edgeU .last i - edgeU .last j) (edgeH .last i - edgeH .last j) (delta red) := by
  refine (h.edge end_last).diff (h'.edge end_last) ?_ ?_ ?_
  · rw [edgeA, edgeA, ← smul_sub, add_sub_add_left_eq_sub]
    exact (h.tip_diff h' l song_newA due_newA' (fun _ _ => h.dot_newA)
      (fun _ _ => h'.dot_newA)).half
  · exact h.tip_diff h' l song_newB due_newB' (fun _ _ => h.dot_newB)
      (fun _ _ => h'.dot_newB)
  · rw [h.outer_income, h'.outer_income]
    exact due_source.comparison h.toLegal h'.toLegal l

theorem pot_diff : Stamp slow .level (edgePot i - edgePot j) (delta red) := by
  rw [edgePot, edgePot, ← neg_sub', ← map_sub]
  exact (h.diff_paid h' l).phi

end Fixed

variable [RiffLaw]

/-! ### Bank values -/

namespace Fixed

variable (h : Fixed slow red i)
include h

omit [PlayPrice] [MeterLaw] [RiffLaw] in
private theorem tip_bar (he : F.End) {f} (hf : Song f) :
    F.tip (bar f i) = stride (F.tip (f i)) :=
  (hf.voice h.toLegal F.block F.strip).cut_spine (end_y he) Face.center_mem _

private theorem bank (he : F.End) :
    Reel.Bank F (F.pick (reels i))
      (origin i.trace + F.tip (takeUp density i))
      (i.trace.2 + F.tip (takeUp fluxG' i))
      (F.tip (takeUp psi' i))
      (i.trace.1 + stride (F.tip (takeUp psi' i)))
      (edgeU F i) (edgeH F i) where
  y_at := at_cut he (tip_add he _ _)
  z_at := at_cut he ((h.tip_bar he song_y).trans (congrArg stride (tip_add he _ _)))
  g_at := at_cut he (tip_add he _ _)
  psi_at := at_cut he rfl
  c_at := at_cut he ((tip_add he _ _).trans (congrArg _ (h.tip_bar he song_psi)))
  u_at := at_cut he rfl
  flux_at := at_cut he rfl

theorem bank_first :
    Reel.Bank .first (Face.first.pick (reels i))
      (origin i.trace) i.trace.2 0 i.trace.1 0 0 := by
  have t {f} (hf : Song f) : Face.first.tip (takeUp f i) = 0 :=
    (hf.rollable h.toLegal).tip_first
  have e := h.bank end_first
  rwa [t due_density.toSong, t song_fluxG', t song_psi', map_zero, add_zero, add_zero, add_zero,
    h.inner_paid.u.eq_zero, h.inner_paid.H.eq_zero] at e

theorem bank_last :
    Reel.Bank .last (Face.last.pick (reels i))
      (origin i.trace + cash density i) (i.trace.2 + cash fluxG' i)
      (cash psi' i) (i.trace.1 + stride (cash psi' i))
      (edgeU .last i) (-TrigonometricField.dt (edgePot i)) := by
  have t {f} (hf : Song f) : Face.last.tip (takeUp f i) = cash f i :=
    (hf.rollable h.toLegal).tip_last
  rw [← t due_density.toSong, ← t song_fluxG', ← t song_psi', pot_dt]
  exact h.bank end_last

end Fixed

section Engine

/-!
## Completion

Collect all fields and guarantees. Feed to bank solver.
-/

def book (i : Input) : Log where
  offer :=
    ((origin i.trace, cash density i),
     (cash psi' i + edgePot i, cash fluxG' i))
  tape := tape i.trace
  cal := cal i.trace
  j := edgeU .last i
  phi := edgePot i
  reel := reels i

theorem Curve.disc {p} (h : Curve slow red p) : Log.Disc (fun z => book (p z)) where
  offer := (h.origin.prodMk (due_density.disc_cash h)).prodMk
    (((song_psi'.disc_cash h).add h.pot).prodMk (song_fluxG'.disc_cash h))
  tape := h.tape
  cal := h.cal
  j := h.edge_u .last
  phi := h.pot
  reel := h.reels

namespace Fixed

variable (h : Fixed slow red i)
include h

theorem costs (b s) (x) (hx : x ∈ plain.dom) :
    Reel.Costs (dial b s) i.trace (book i) (reels i b s) x where
  y := h.cost_y b s hx
  z := h.cost_z b s hx
  g := h.cost_G b s hx
  psi := h.cost_psi b s hx
  c := h.cost_corr b s hx
  y_inc := h.inc_y b s hx
  z_inc := h.inc_z b s hx
  g_inc := h.inc_G b s hx
  c_inc := h.inc_corr b s hx
  tape := by
    have e := h.cost_tape b s hx
    rw [← h.a] at e
    exact e

theorem work (b s) : Reel.Work slow red i.load i.trace (book i) b s (reels i b s) where
  ticket := h.ticket b s
  note := rfl
  price := h.price b s
  spot := h.spot b s
  g := song_fluxG.voice h.toLegal b s
  psi := song_psi.voice h.toLegal b s
  c := song_corr.voice h.toLegal b s
  costs := h.costs b s
  z_eq := rfl
  c_eq := rfl
  a_eq := h.a b s
  b_eq := by
    have e := h.b b s
    rw [newB, ← h.a] at e
    exact e

theorem cash_y : Stamp slow .passage (cash density i) thin :=
  (due_density.income h.toLegal).mono fare_y.le

theorem cash_g : Stamp slow .passage (cash fluxG' i) slip :=
  (due_fluxG'.income h.toLegal).mono fare_slip

theorem cash_d : Stamp slow .passage (cash psi' i) slip :=
  (due_psi'.income h.toLegal).mono fare_slip

omit [PlayPrice] [RiffLaw] in
theorem base : Log.Anchor slow i.trace (book i) :=
  anchor h.trial _ rfl rfl rfl

theorem coda : Log.Coda slow i.trace (book i) where
  outer :=
    ((origin_stamp h.trial).add (h.cash_y.mono' (fun p _ => thin_bound p))).site allowance_span
  width := h.cash_y.bound
  flux := h.cash_g.bound
  j := h.outer_paid.u.clean
  j_le := h.outer_paid.u.bound
  phi := h.pot_stamp.clean
  phi_le := h.pot_stamp.norm_le
  phi_eq := h.pot_stride
  first := h.bank_first
  last := by
    rw [show (book i).offer.2.1 - (book i).phi = cash psi' i from add_sub_cancel_right ..]
    exact h.bank_last

theorem valid_offer : BankJump.Valid slow (book i).offer where
  yi := (origin_stamp h.trial).clean
  width := h.cash_y.clean
  psi := h.cash_d.clean.add h.pot_stamp.clean
  flux := h.cash_g.clean
  yi_le := ((origin_stamp h.trial).mono (by trop [])).bound
  width_le p hp := (h.cash_y.bound p hp).trans (by
    rw [Warp.w]
    trop [weight_pos p, r_cost_lower p])
  jump := jump (h.cash_d.mono (by trop [])) (h.pot_stamp.mono (by trop []))
    (by rw [h.pot_stride]; exact h.outer_paid.u.mono (by trop [])) (h.cash_g.mono (by trop []))
  flux_le p hp := (h.cash_g.bound p hp).trans (by
    rw [Warp.w]
    trop [weight_pos p, r_cost_lower p])

variable (h' : Fixed slow red j) (l : Linked i j)
include h' l

theorem shared : Shared (book i) (book j) (delta red) where
  front := l.reels
  yi := congrArg origin l.trace
  width p hp := by
    rw [← TrigonometricField.sub_apply]
    exact (due_density.comparison h.toLegal h'.toLegal l).bound p hp
  jump := by
    change BankJump.JumpSmall (cash psi' i + edgePot i - (cash psi' j + edgePot j),
      cash fluxG' i - cash fluxG' j) _
    rw [add_sub_add_comm]
    exact jump (due_psi'.comparison h.toLegal h'.toLegal l) (h.pot_diff h' l)
      (by rw [map_sub, h.pot_stride, h'.pot_stride]; exact (h.diff_paid h' l).u)
      (due_fluxG'.comparison h.toLegal h'.toLegal l)

end Fixed

variable [BankJump]

@[implicit_reducible]
def engine : Engine :=
  closeBank fun l t => book (locked l t)

attribute [local instance] engine

theorem feedback : Feedback where
  bank_eq _ := rfl
  valid v h := (fixed_locked v h).valid_offer
  disc dl dt vl vt := (curve_locked dl dt vl vt).disc
  shared v v' h e f := (fixed_locked v h).shared (fixed_locked v' h) (link_locked v v' h e f)

theorem spec : EngineSpec where
  work lit := by rw [lit.eq]; exact (fixed_locked lit.valid lit.trial).work
  seam lit hk := by rw [lit.eq]; exact (fixed_locked lit.valid lit.trial).seams hk
  anchor lit := by rw [lit.eq]; exact (fixed_locked lit.valid lit.trial).base
  coda lit := by rw [lit.eq]; exact (fixed_locked lit.valid lit.trial).coda
  through lit b s := by rw [lit.eq]; exact (fixed_locked lit.valid lit.trial).through

end Engine

end HarmonicTransfer.LayerCharging.Drive

namespace HarmonicTransfer.LayerCharging

open Analysis.AsymptoticField

theorem makeEngine :
    WStep (MovingLoop.Room PlayPrice RiffLaw BankGood MeterLaw)
      (Engine EngineLaw : EngineSpec) := by
  filter_upwards
  intros
  let := Drive.engine
  exact ⟨Drive.engine, Drive.feedback.law, Drive.spec⟩

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
