module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PlayingChargingSolverWithReserves
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FreeFlightSignal.Hush
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Turning reserve programming into film population

Paper II A6, reserve programming. Everything is single-strip, label
zero. We insert the possibly signed programming along with a
larger, nonnegative booster; in particular we have room to keep the
pedestal width stable where programming moves. This is important for
physical smoothness and response to variations.

We actually define this on *all* seeds, since the free formula makes
perfect sense and is analytic (even affine) on them.

Finally we combine with the ordinary program in the front stack and
exhibit the two kinds of amplification discs. We also interface the signal estimates
for these programs (proved in `Comparison`).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.FreeFlightSignal
open Analysis.AsymptoticField Set LayerCharging
open scoped FastPack

/-!
## Reserving a tail program

`stock` can take any `Seed` as input; the actual use of
`Usable` will let us check positivity and reach/extract the signal.
-/

-- common contexts

section
wvariable SkylineLaw

/-- The raised program, to get firm (relative) estimates. -/
def raised (f : Seed) (p : 𝓡 × 𝓡) := ns (-10000) + cre (f p)

/-- Effective payload (after multiplying out the velocity cost). -/
public def extra (f : Seed) (q α : 𝓡) :=
  Skyline.booster q * raised f (q, α)

public theorem Usable.diff {f a} [MovingLoop] (hf : Usable f a) (q α β) :
    extra f q α - extra 0 q β = cre (f (q, α)) := by
  rw [extra, extra, raised, raised, TrigonometricField.zero_apply, map_zero, ← mul_sub,
    add_sub_add_left_eq_sub, sub_zero]
  by_cases h : f (q, α) = 0
  · rw [h, map_zero, mul_zero]
  · rw [SkylineLaw.booster_window (hf.window _ _ h), one_mul]

wvariable Choir.Law FarApart

namespace Stock

/-- Base weight: only on the reserve pulse. -/
def weight (b : Block) (s : Strip) : 𝓡 → 𝓡 :=
  if b = .reserve ∧ s = .ld then fun q => Skyline.booster q / speed q ^ 2 else fun _ => 0

structure Weight (b : Block) (s : Strip) (w : 𝓡 → 𝓡) : Prop where
  reg : Regular w
  nonneg (q) : 0 ≤ w q
  jet {q} (hq : q ∈ qBand.dom) : JetBound {v | ‖v‖ ≤ 1} w q ‖w q‖
  stable {q q'} (hq : q ∈ qBand.dom) (hq' : q' ∈ qBand.dom)
    (h : ‖q - q'‖ < 1) : ‖w q‖ = ‖w q'‖
  off {q} : q ∉ (dial b s).ang → w q = 0
  cheap (q) : ‖w q‖ ≤ 1 / max 1 ‖lab b s q‖ ^ 2

omit [FarApart] in
theorem spec (b s) : Weight b s (weight b s) := by
  unfold weight
  split
  case isFalse =>
    exact ⟨.const _, fun _ => le_rfl, fun _ => .const _, fun _ _ _ => rfl,
      fun _ => rfl, fun q => by rw [norm_zero]; positivity⟩
  next h =>
    rcases h with ⟨rfl, rfl⟩
    have mask := SkylineLaw.booster_mask
    have ang {q} (h : Skyline.booster q ≠ 0) : q ∈ (dial .reserve .ld).ang := by
      rw [Choir.Law.ang]; exact SkylineLaw.booster_ang h
    have pos (q) : speed q ^ 2 ≠ 0 := pow_ne_zero _ (SkylineLaw.reserve_pos _).ne'
    exact {
      reg := mask.reg.div (regular_speed.pow _) (fun q _ => pos q)
      nonneg q := div_nonneg (mask.nonneg q) (sq_nonneg _)
      jet hq := by
        rw [norm_div, norm_pow]
        exact (mask.cjet _).div ((SkylineLaw.lab_cjet _ _ hq).pow _) (pos _) (by rw [norm_pow])
      stable hq hq' h := by
        rw [norm_div, norm_div, norm_pow, norm_pow, speed,
          SkylineLaw.lab_norm_eq _ _ hq hq' h, mask.norm_eq h]
      off h := by rw [not_ne_iff.mp (mt ang h), zero_div]
      cheap q := by
        by_cases h : Skyline.booster q = 0
        · rw [h, zero_div, norm_zero]; positivity
        have hs := (SkylineLaw.gate_safe (ang_gate (ang h))).norm_lower.le
        rw [norm_div, norm_pow, max_eq_right hs]
        exact div_le_div_of_nonneg_right (mask.norm_le _) (sq_nonneg _) }

def insert (b : Block) (s : Strip) (f : Seed) (p : 𝓡 × 𝓡) := weight b s p.1 * raised f p

omit [Params] [Layout] [ChargingGeometry.Selected] [Skyline]
  [SkylineLaw] [MovingLoop] [Choir] [Choir.Law] [FarApart] in
theorem raise_jet (f p) :
    JetBound {v | ‖v‖ ≤ 1} (raised f) p (max (scalePowerNorm (-10000)) ‖f‖) :=
  ((JetBound.const _).mono (norm_cpowN _).le).add (jet_seed f p).cre

theorem paid (b s f) :
    (dial b s).AngleSpec (insert b s f) (max (scalePowerNorm (-10000)) ‖f‖) where
  reg := (((spec b s).reg.after RegularOn.id.fst).mul
    ((RegularOn.const _).add (regular_seed f).cre)).onSet
  jet {q} hq α := by
    have c := (spec b s).cheap q
    have one := le_max_left 1 ‖lab b s q‖
    have j := ((spec b s).jet hq).mono (c.trans (show _ ≤ 1 from
      div_le_self zero_le_one (one_le_pow₀ one)))
    have m : (dial b s).shiftCap q α ⊆ {x : 𝓡 | ‖x‖ ≤ 1} ×ˢ {x : 𝓡 | ‖x‖ ≤ 1} :=
      fun _ h => ⟨h.1, le_trans h.2 (max_le stretch_lt.le
        (inv_le_one_of_one_le₀ ((dial b s).one_le_rate ..)))⟩
    refine ((j.comp (PositiveOrderJetBound.id (by simp) m).fst).mul ((raise_jet _ _).mono_set
      (fun v hv => show max ‖v.1‖ ‖v.2‖ ≤ 1 from max_le (m hv).1 (m hv).2))).mono (one_mul _).le

end Stock

/-- Reserve contribution. Only used in the tail (`b ≥ .reserve`). -/
public def stock (f : Seed) : Chorus :=
  fun b s => Pack.single 0 (Dial.angleField (Stock.insert b s f))

namespace Stock

/-- Physical packets see one label only on the reserve strip. -/
public theorem value (f b s) {x} (hx : x ∈ drum.dom) :
    Packet.ev x (stock f b s) = if b = .reserve ∧ s = .ld then
      Pack.embed (cOfReal (extra f x.1.2 x.2 / speed x.1.2 ^ 2)) else 0 := by
  rw [stock, Packet.ev_single, (paid ..).apply hx, insert, weight]
  split
  · rw [div_mul_eq_mul_div]; rfl
  · rw [zero_mul, map_zero, Pack.single_zero]

theorem disc {f : 𝓡 → Seed} (hf : Disc f) (b s) :
    Disc (fun z => stock (f z) b s) := by
  unfold stock
  simp_rw [← Pack.singleL_apply (R := 𝓡)]
  refine Disc.map ?_ _
  refine TrigonometricField.disc_iff.mpr fun x hx => ?_
  simp_rw [(paid ..).apply hx, insert, raised]
  refine Disc.map ?_ (algebraMapCLM 𝓡 𝓒)
  exact (Disc.const _).mul ((Disc.const _).add
    ((TrigonometricField.disc_iff.mp hf _ ⟨trivial, trivial⟩).map cre))

theorem mute (b s) : (dial b s).osc (stock 0 b s) = 0 := by
  let h := paid b s 0
  suffices e : stock 0 b s = call (TrigonometricField.slice 0 (Dial.angleField (insert b s 0))) by
    rw [e, Dial.osc_call]
  rw [call_def]
  refine congrArg (Pack.single 0) (TrigonometricField.ext fun x hx => ?_)
  rw [TrigonometricField.fst_apply _ hx,
    TrigonometricField.slice_apply _ (by trivial) hx.1, h.apply hx,
    h.apply (echo_mem hx.1 _)]
  simp only [insert, raised, TrigonometricField.zero_apply]

variable {f f₀ : Seed} {x : EchoPt}

/-! ### Relative estimates -/

omit [Skyline] [SkylineLaw] [Choir] [Choir.Law] [FarApart] in
theorem cap (hf : Usable f seedCost) (p) : ‖cre (f p)‖ ≤ seedCost :=
  (jet_seed f p).cre.norm.trans hf.norm

omit [Skyline] [SkylineLaw] [Choir] [Choir.Law] [FarApart] in
theorem raise_pos (hf : Usable f seedCost) (p) :
    0 ≤ raised f p ∧ ‖raised f p‖ = scalePowerNorm (-10000) := by
  unfold raised
  have h : ‖cre (f p)‖ < ‖(ns (-10000) : 𝓡)‖ := (cap hf p).trans_lt (by trop)
  refine ⟨neg_le_iff_add_nonneg.mp (le_of_not_gt fun he => h.not_ge ?_),
    (um_add_eq_left h).trans (norm_cpowN _)⟩
  simpa using norm_mono (cpowN_pos _).le he.le

omit [FarApart] in
theorem insert_nonneg (hf : Usable f seedCost) (b s p) : 0 ≤ insert b s f p :=
  mul_nonneg ((spec ..).nonneg _) (raise_pos hf _).1

theorem floor (f b s) (hx : x ∈ drum.dom) :
    pedestal (stock f b s) x = cOfReal (insert b s f (x.1.2, x.2) + ns (-20000)) := by
  rw [pedestal, stock, Pack.single_self, (paid ..).apply hx, map_add]

theorem norm_floor (hf : Usable f seedCost) (b s) (hx : x ∈ drum.dom) :
    ‖pedestal (stock f b s) x‖ =
      max (‖weight b s x.1.2‖ * scalePowerNorm (-10000)) (scalePowerNorm (-20000)) := by
  rw [floor _ _ _ hx, cOfReal_apply, norm_algebraMap',
    norm_add_of_nonneg (insert_nonneg hf ..) (cpowN_pos _).le,
    insert, norm_mul, (raise_pos hf _).2, norm_cpowN]

theorem firm (hf : Usable f seedCost) (b s) : Firm (dial b s) (stock f b s) where
  lower hx := by
    rw [floor _ _ _ hx, cre_ofReal]
    exact le_add_of_nonneg_left (insert_nonneg hf ..)
  lt hx hi := by
    rw [norm_floor hf _ _ hx, stock, Pack.single_of_ne hi, TrigonometricField.zero_apply, norm_zero]
    exact (Real.exp_pos _).trans_le (le_max_right ..)
  stable hx hy hc := by
    rw [norm_floor hf _ _ hx, norm_floor hf _ _ hy,
        (spec _ _).stable hx.1.2 hy.1.2 (by
          rw [norm_sub_rev]
          exact hc.1.2.trans_le (inv_le_one_of_one_le₀ (dial b s).one_le_qRate))]

theorem close (hf : Usable f seedCost) (hf₀ : Usable f₀ seedCost) (b s) :
    ClosePop (Real.exp (-0.002)) (stock f b s) (stock f₀ b s) := by
  intro x hx i
  by_cases hi : i = 0
  · rw [norm_floor hf₀ _ _ hx, hi, stock, stock, Pack.single_self, Pack.single_self,
      (paid ..).apply hx, (paid ..).apply hx, ← map_sub, norm_algebraMap',
      insert, insert, ← mul_sub, raised, raised, add_sub_add_left_eq_sub, norm_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left ..) (Real.exp_nonneg _))
    rw [mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left
      ((um_sub (cap hf _) (cap hf₀ _)).trans (by trop)) (norm_nonneg _)
  · rw [stock, stock, Pack.single_of_ne hi, Pack.single_of_ne hi, sub_self, norm_zero]
    exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)

/-! ### Validating the reserve -/

omit [Params] [Scale] [Layout] [ChargingGeometry.Selected] [Skyline]
  [SkylineLaw] [MovingLoop] [Choir] [Choir.Law] [FarApart] in
theorem purse_le (red) : scalePowerNorm (-10000) ≤ purse red := by
  cases red
  · exact le_rfl
  · change _ ≤ scalePowerNorm (-5000)
    trop

wvariable MovingLoop.Room

variable {s : Strip} {b : Block} {red slow : Bool}

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem off {x} (hx : x ∈ plain.dom) (hn : x.2 ∉ (dial b s).ang) (i α) :
    stock f b s i (x, α) = 0 := by
  refine Pack.single_coeff (fun _ (g : TrigonometricField drum) => g (x, α) = 0) (fun _ => rfl) ?_ i
  rw [(paid ..).apply (echo_mem hx α), insert, (spec ..).off hn, zero_mul, map_zero]

theorem play (hf : Usable f (purse red)) (hs : slow = true → f = 0) (hb : .reserve ≤ b)
    (s) : Profile slow red b s (stock f b s) where
  clear := by
    have p := paid b s f
    refine ⟨(p.tone ?_).single₀ p.real,
      fun hx hn i α β => (off hx hn i α).trans (off hx hn i β).symm⟩
    rw [Choir.Law.period]
    intro x
    rw [insert, insert, raised, raised, hf.period, Prod.fst_add, add_zero]
  mute h := hs h ▸ mute ..
  off := off
  fixed {y q α p p'} hx hx' i := by
    refine Pack.single_coeff
      (fun _ (g : TrigonometricField drum) => g (((p, y), q), α) = g (((p', y), q), α))
      (fun _ => rfl) ?_ i
    rw [(paid ..).apply (echo_mem hx α), (paid ..).apply (echo_mem hx' α)]
  front h := (hb.not_gt h).elim
  mean h := (hb.not_gt h).elim
  tail_cap _ hx := by
    refine Dial.At.single_zero hx (fun α => ?_)
    rw [(paid ..).apply (echo_mem hx α), norm_algebraMap', insert, norm_mul, div_eq_mul_one_div,
      mul_comm]
    exact mul_le_mul ((raise_jet f _).norm.trans (max_le (purse_le _) hf.norm))
      ((spec ..).cheap _) (norm_nonneg _) (purse_positive _).le

end Stock

end

/-!
## Combining the ordinary program with reserves

See Paper II A6. We use the trunk on the front of the stack for
comparison; we can also drop the reserve variations for a slow movie.
We keep a separate, wider amplification estimate when changing just
the ordinary program, so its effects are invisible even compared to
the reserve budget.
-/

@[expose] public section

variable [Scale] [Params] [FarApart] [Layout] [Skyline]

def blend (front : Chorus) (σ : 𝓡) (f : Seed) : Load :=
  (σ, fun b => if b < .reserve then front b else stock f b)

variable [Score]

def planned (gr : Skt) := blend (ordinary gr)

def baseLoad (σ : 𝓡) := blend trunk σ 0

theorem planned_front (gr σ f) : SameFront (planned gr σ f).2 (ordinary gr) :=
  fun _ hb _ => by simp [planned, blend, hb]

variable [Capacity] [ChargingGeometry.Selected] [MovingLoop]

structure Allowed (gr : Skt) (σ : 𝓡) (f : Seed) : Prop where
  attested : Attested .wide gr
  cost : ‖σ‖ ≤ presetCost
  usable : Usable f seedCost

end

section

wvariable SkylineLaw MovingLoop.Room Choir.Law FarApart ProtocolLaw ScoreSpec

variable {s red : Bool} {f : Seed} {σ : 𝓡} {gr : Skt}

omit [Capacity] [KPop] [DPop] [PadPop] [GratingSpectrum] [Score] [ScoreSpec] in
theorem valid {front} (hσ : ‖σ‖ ≤ scalePowerNorm (-100000))
    (hp : ∀ b i, Profile s red b i (front b i))
    (hf : Usable f (purse red)) (hs : s = true → f = 0) :
    Valid s red (blend front σ f) := by
  refine valid_iff.mpr ⟨hσ, fun b i => ?_⟩
  dsimp only [blend]
  split
  · exact hp b i
  · next hb => exact Stock.play hf hs (le_of_not_gt hb) i

omit [MovingLoop.Wind] [MovingLoop.Room] [Protocol] [ProtocolLaw] [Capacity]
  [KPop] [DPop] [PadPop] [GratingSpectrum] [Score] [ScoreSpec] in
theorem disc_blend {front : 𝓡 → Chorus} {σ : 𝓡 → 𝓡} {f : 𝓡 → Seed}
    (hp : Disc front) (hσ : Disc σ) (hf : Disc f) :
    Disc (fun z => blend (front z) (σ z) (f z)) := by
  unfold blend
  refine hσ.prodMk (Disc.pi fun b => ?_)
  by_cases e : b < .reserve
  · simpa only [ite_eq_left e] using hp.apply b
  · simpa only [ite_eq_right e] using Disc.pi (Stock.disc hf b)

omit [Skyline] [SkylineLaw] [MovingLoop.Wind] [MovingLoop.Room] [Choir] [Choir.Law] [FarApart]
  [Protocol] [ProtocolLaw] [Capacity] [KPop] [DPop] [PadPop] [GratingSpectrum] [Score] [ScoreSpec] in
theorem Usable.keep (hf : Usable f seedCost) : Usable f (purse false) :=
  { hf with norm := hf.norm.trans (show seedCost ≤ scalePowerNorm (-10000) by trop) }

public theorem base_valid (hσ : ‖σ‖ ≤ presetCost) : Valid s false (baseLoad σ) :=
  valid (hσ.trans (by trop)) (ScoreSpec.trunk_ok _ _)
    ⟨by rw [norm_zero]; exact (purse_positive _).le, fun _ => rfl, fun _ _ hn => (hn rfl).elim⟩
    (fun _ => rfl)

namespace Allowed

omit [MovingLoop.Wind] [MovingLoop.Room] [Protocol] [ProtocolLaw] in
public theorem disc {gr : 𝓡 → Skt} {σ : 𝓡 → 𝓡} {f : 𝓡 → Seed}
    (hg : Disc gr) (hσ : Disc σ) (hf : Disc f)
    (ha : ∀ z, ‖z‖ < 1 → Allowed (gr z) (σ z) (f z)) :
    Disc (fun z => planned (gr z) (σ z) (f z)) :=
  disc_blend (ScoreSpec.rig hg (fun z hz => (ha z hz).attested)) hσ hf

variable (h : Allowed gr σ f)
include h

public theorem play : Valid false false (planned gr σ f) :=
  valid (h.cost.trans (by trop)) (ScoreSpec.play h.attested _) h.usable.keep (by simp)

public theorem trunk_valid : Valid false false (blend trunk σ f) :=
  valid (h.cost.trans (by trop)) (ScoreSpec.trunk_ok _ _) h.usable.keep (by simp)

omit [MovingLoop.Wind] [MovingLoop.Room] [Protocol] [ProtocolLaw] in
public theorem actual (hn : TouchesNarrow gr) : Actual (planned gr σ f) := by
  intro b i
  dsimp only [planned, blend]
  split
  · exact ScoreSpec.firm h.attested hn _ _
  · exact Stock.firm h.usable _ _

omit [MovingLoop.Wind] [MovingLoop.Room] [Protocol] [ProtocolLaw] in
public theorem relative (hn : TouchesNarrow gr) {gr' σ' f'}
    (h' : Allowed gr' σ' f') (hn' : TouchesNarrow gr') (b i) :
    ClosePop (Real.exp (-0.002)) ((planned gr σ f).2 b i) ((planned gr' σ' f').2 b i) := by
  dsimp only [planned, blend]
  split
  · exact ScoreSpec.relative h.attested hn h'.attested hn' _ _
  · exact Stock.close h.usable h'.usable _ _

/-- With red flag, compare the full load change against plain bass.
Otherwise hide just the front ordinary-program changes;
much greater amplification, the reserve budget is unchanged. -/
public theorem amplify (red : Bool) :
    Amp red (if red then 4000 else 20000)
      (if red then baseLoad 0 else blend trunk σ f) (planned gr σ f) := by
  let gain := if red then (4000 : ℝ) else 20000
  let p (z : 𝓡) := z * ns gain
  let q (z : 𝓡) := if red then p z else 1
  have dp : Disc p := Disc.id.mul (Disc.const _)
  have dq : Disc q := by cases red; exact .const _; exact dp
  have e : p (ns (-gain)) = 1 := by
    unfold p ns
    rw [← cpowN_add, mul_neg, neg_add_cancel, cpowN_zero]
  refine ⟨fun z => blend (fortissimo gr (p z)) (q z * σ) (q z • f),
    disc_blend ((Disc.const _).add (dp.smul (Disc.const _)))
      (dq.mul (Disc.const _)) (dq.smul (Disc.const _)), ?_, ?_, ?_⟩
  · intro z hz
    have hp : ‖p z‖ ≤ scalePowerNorm gain := by
      unfold p ns
      rw [norm_mul, norm_cpowN]
      exact mul_le_of_le_one_left (Real.exp_nonneg _) hz.le
    have bound := hp.trans (show _ ≤ scalePowerNorm 20000 by unfold gain; split <;> trop)
    refine valid ?_ (ScoreSpec.loud h.attested bound _) ?_ (by simp)
    · rw [norm_mul]
      unfold q
      split <;> trop [bound, h.cost]
    · unfold q
      cases red
      · simpa using h.usable.keep
      · change Usable (p z • f) (scalePowerNorm (-5000))
        exact {
          norm := by
            rw [norm_smul]
            exact (mul_le_mul hp h.usable.norm (norm_nonneg _) (Real.exp_nonneg _)).trans
              (show scalePowerNorm 4000 * seedCost ≤ _ by trop)
          period x := by rw [TrigonometricField.smul_apply,
            TrigonometricField.smul_apply, h.usable.period]
          window _ _ hn :=
            h.usable.window _ _ (fun e => hn (by rw [TrigonometricField.smul_apply, e, smul_zero])) }
  · cases red <;> simp [p, q, fortissimo, baseLoad]
  · have eq : q (ns (-gain)) = 1 := by unfold q; rw [e, ite_self]
    dsimp only
    rw [e, eq, fortissimo, one_smul, one_smul, one_mul, add_sub_cancel]
    rfl

end Allowed

end

/-!
## Signal estimates for quieting

During comparison even meridian signals on arbitrary trials have
disc dependence without further conditions. We also give the key
precision estimate comparing two trials with identical front and
bank input when reserve programming changes.
-/

@[expose] public section

variable [Scale]

variable [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [Choir] [Protocol] [Engine]

variable [Skyline] [ChargingGeometry.Selected] [Layout]

class SignalLaw : Prop where
  reg {s l u d} : Lit s false l u d → ∀ k, RegularOn (signal d l.1 k) hours.dom
  disc {s} {l : 𝓡 → Load} {u : 𝓡 → Trace} {d : 𝓡 → LayerCharging.Log} :
    Disc l → Log.Disc d →
    (∀ z, ‖z‖ < 1 → Lit s false (l z) (u z) (d z)) →
    ∀ k, ∀ t ∈ hours.dom, 13 / 20 ≤ t →
      BDisc (fun z => signal (d z) (l z).1 k t) signalCost
  jet {s l u d} : Lit s false l u d → ∀ k, ∀ t ∈ hours.dom, 13 / 20 ≤ t →
    JetBound {v | ‖v‖ ≤ (tempo s t)⁻¹} (signal d l.1 k) t signalCost
  close {front σ f u d d₀} : Usable f seedCost →
    Lit false false (blend front σ f) u d →
    Lit false false (blend front σ 0) u d₀ →
    ∀ i, ∀ t ∈ hours.dom, 2 / 3 ≤ t →
      ‖signal d σ (i + 1) t - signal d₀ σ (i + 1) t - sweep f i (t - 1)‖ ≤ scalePowerNorm (-10000.1)

end

end HarmonicTransfer.FreeFlightSignal

end

end OAI.MathematicalPhysics.NavierStokes
