module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office.Bank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.HardTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.StampCalc

/-!
# Reserve and Tanner detection
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Stamp

/-!
# The Reserve Vault

ADS janchor and jbelt. Use Reserve locks to control the
high coordinates (within the low marks). The column here is
the jump without the test counterterm, not the tested reading;
on the high-coordinate tests the counterterm is zero. We use
angular suppression for the direct insertion and oscillatory
annihilation of high-data tests.

Includes jitter and adjustment. Not at this point setting the
Reserve amplitudes, just a linear decoder result.
-/

section

open Anchor (Step)
open ZoomCalc Soft Det Pod
open scoped ZoomCalc.Tablet ComplexConjugate FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {S : Seats} {s : Stage} {G : Rest} {t : Step}
variable {z : Zed} {v : Ribbon}

/-! ## The high-data tests -/

structure Cut (s : Stage) (G : Rest) (z : Zed) : Prop where
  width : ∃ w, Thin s G w ∧ w ≤ s.fy s.b' ∧
    ∀ a : Soft.Mark, z < |a.key| → ¬Price (-w) a.key.val

namespace Bank

variable (h : Bank S s G t)
include h

variable [Fourier] [WF.HardTheory]

theorem direct (hz : Cut s G z) (hv : Prize.Valid s (.reserve z) 0 v)
    {n} (hn : s.Tuned n) : (s.keys G).direct (test s G 0 v) n = 0 := by
  obtain ⟨w,hw,wle,c⟩ := hz.width
  have hi : TestIn s 0 v := Prim.testIn (by rw [← ear_zero]; exact hv.eligible h.stage)
  have above : Above w v := fun a ha => hv.van fun hh =>
    c a (lt_of_lt_of_le hh.2.2.2 (le_abs_self _)) ha
  have b := h.rules.stationary h.calm hi
  refine WF.HardTheory.direct_zero h.stage h.calm.timber hw.2.nonneg wle hw.2 hw.1
    b.reg b.flo.still ?_ hn
  intro f u pf uf pr pu uu i j
  exact (h.rules.testRules h.calm).upper hw (wle.trans (by stamp_price s.weight_pos)) hi above
    uf (fun t k hk => by rw [mul_comm _ k]; exact pf t k hk)
    (pr.mono (by stamp_price s.weight_pos)) uu (fun t k hk => by rw [mul_comm _ k]; exact pu t k hk) i j

theorem reserveTest [Temper] (hz : Cut s G z) (hv : Prize.Valid s (.reserve z) 0 v)
    (tv : Sized s G (ear 0) v) : ReserveTest s G v :=
  ⟨by rw [← ear_zero]; exact hv.eligible h.stage, ear_zero ▸ tv, (hv.reserve_ok h.stage).rev,
    fun r hr => h.direct hz hv (h.board.calibration hr).center⟩

theorem a (hz : Cut s G z) (hv : Prize.Valid s (.reserve z) 0 v)
    {r} (hr : s.TestReed r) : (s.keys G).a (test s G 0 v) r = 0 := by
  rw [Keyboard.a, difZ_congr (g := fun _ => 0) ?_, difZ_const, neg_zero, zero_div]
  have c := h.board.calibration hr
  have lim : LimZ (nhdsZ 0) (fun δ => (s.keys G).τ * δ) 0 := by
    simpa only [mul_zero] using (LimZ.const _).mul (LimZ.id (x := (0 : K)))
  refine (lim.eventually_price (p := s.pinR) Price.zero).mono fun δ hδ => h.direct hz hv ?_
  rw [Keyboard.center, (s.keys G).slide_play _ h.stage.frame.drift.τ_pos.ne',
    c.play_iff, add_sub_right_comm]
  exact ((c.play_iff _).mp c.center).add hδ

theorem test_cut (hz : Cut s G z) (hv : Prize.Valid s (.reserve z) 0 v)
    (i u f) : S.tested s G i u f v = omega u v := by
  have k : S.counter s G f v = 0 := tabInt_zero fun j => by
    rw [Book.raise, h.a hz hv (h.rules.reed h.calm j), zero_mul]
  rw [Book.tested, k, ite_self, add_zero]

end Bank

/-! ## Columns and actual readings -/

namespace Bank

variable (S s G) in
abbrev shock (l : S.Lock) := (S.scene s G).splash (S.lock l).ink

variable (h : Bank S s G t)
include h

theorem short_lock (l) : (S.lock l).ink.card ≤ s.shelves :=
  (h.laws.lock_len l).2.trans (by eprice [])

theorem short_probe (p) : (S.probe p).ink.card ≤ s.shelves :=
  (h.laws.probe_len_bounds p).2.trans (by eprice [])

variable [ColdTheory]

theorem column_eq (l) : S.column s G l =
    S.nominal (S.lock l) • (shock S s G l + conjR (shock S s G l)) := by
  rw [shock, ← h.scene.splash_flip (h.short_lock l)]
  rfl

theorem lifts_column : Rows (S.column s G) Set.univ := by
  simp only [show S.column s G = _ from funext (h.column_eq ·)]
  have u : Rows (shock S s G) Set.univ :=
    h.scene.liftsOn_standard_jump h.book.lifts_lock.word_ink (fun l _ => h.short_lock l)
  exact (LiftsOn.id.fst.post (h.book.lifts_lock.post h.lifts_nominal)).smul (u.add u.conj)

theorem pad_shock (l) : Padded (shock S s G l) :=
  (h.scene.splash_pad (h.short_lock l)).padded

theorem rev_shock (l) : revR (shock S s G l) = conjR (shock S s G l) :=
  (h.scene.splash_rev (h.short_lock l)).symm.trans (h.scene.splash_flip (h.short_lock l))

theorem column_ok (l) : Prize.ReserveOK s (S.column s G l) := by
  have f := (h.scene.standard_harvest (h.short_lock l)).free (S.lock l).ink 0
  rw [tone, zero_add, h.book.cue_lock h.stage] at f
  rw [h.column_eq]
  refine ⟨((h.pad_shock l).add (h.pad_shock l).conjR).smulK _, ?_, ?_, ?_⟩
  · rw [keep_smulK, keep_add, keep_conjR, show keep s 0 _ = shock S s G l from f]
  · rw [conjR_smulK, conjR_add, conjR_conjR, add_comm]
  · rw [← h.rev_shock, revR_smulK, revR_add, revR_revR, add_comm]

variable {l : S.Lock}

theorem shock_booth (hl : S.lockTeam l = .reserve) :
    shock S s G l = (S.booth s G).splash (S.lock l).ink := by
  let m := (S.lock l).ink
  let e := InBook.refl S.toBook
  have eq : Cold.Like (S.booth s G) (sandbox S.toBook) m e (S.scene s G) (sandbox S.toBook) := by
    refine ⟨.refl, fun _ => .refl _, rfl, fun _ _ => rfl, ?_, fun _ _ => rfl,
      fun _ _ => rfl, rfl, rfl, rfl⟩
    intro a ha
    exact h.stock.micro_zero a.2 (by rw [h.book.lock_support _ _
      (Word.mem_support_iff.mpr ⟨_,ha⟩), hl]; decide)
  have k := ((h.booth.standard.natural (waves _ m) m 0 (by rw [waves_size]; exact h.short_lock l)).same
    e h.scene (sandbox_valid h.stage h.book (.const _) ⟨by stamp_price s.weight_pos,le_rfl⟩) eq).jump
  rw [show m.push e.wave = m from Multiset.map_id _] at k
  exact k

variable [Fourier] [WF.HardTheory] [RoundKit] [GenericTheory]

/-- Actual normalized test = recognized test up to an exact price unit. -/
theorem read (hz : Cut s G z) (hv : Prize.Valid s (.reserve z) 0 v)
    (hl : S.lockTeam l = .reserve) :
    ∃ c : K, ExactPrice 0 c ∧
      (Prize.tested s s.vault (S.column s G l) 0 v : KC) =
        c • ((rScale s)⁻¹ • (S.instrument s G).t l v) := by
  refine ⟨2 * S.nominal (S.lock l) / mon s.vault, ?_, ?_⟩
  · have two : ExactPrice 0 (2 : K) := by
      simpa only [map_ofNat] using ExactPrice.real (c := 2) (by norm_num)
    simpa using (two.mul (h.exact_lock hl)).div (ExactPrice.mon s.vault)

  have co := h.column_ok l
  have vo := hv.reserve_ok h.stage
  have k := congrArg KC.im (omega_conjR co.padded vo.padded).symm
  rw [co.real,vo.real,KC.conj_im,neg_eq_self] at k
  rw [Prize.tested, Prize.realForm, Prize.scaled,
    show ∀ x : K, (↑(x • omega (S.column s G l) v).re : KC) = _ from
      fun x => (show _ = x • omega (S.column s G l) v by ext <;> simp [k])]
  have p := h.pad_shock l
  have r := omega_revR p vo.padded
  rw [vo.rev,h.rev_shock] at r
  rw [h.column_eq, omega_smulK_left (p.add p.conjR) vo.padded,
    omega_add_left p p.conjR vo.padded, r]
  have sig : (S.instrument s G).t l v = omega (shock S s G l) v := by
    rw [h.shock_booth hl]
    exact h.test_cut hz hv _ _ _
  rw [sig, ← two_smul K, smul_smul, smul_smul, smul_smul,
    Prize.factor, mul_inv, div_eq_mul_inv]
  congr 1
  ring

end Bank

/-! ## Using the decoder -/

namespace Till

variable [Temper] {r : Roster S.Lock} (h : Till S s G t r)
include h

abbrev Club (S : Seats) := {l // S.lockTeam l = .reserve}

def spread (x : Club S → K) (b : K) (l : S.Lock) : K :=
  if p : S.lockTeam l = .reserve then x ⟨l,p⟩ else b

theorem admits : Lifts (fun l => S.lockTeam l = .reserve) :=
  h.book.lifts_lockTeam.eq (.const _)

theorem lifts_spread {x} (lx : Lifts x) (b) : Lifts (spread (S := S) x b) := by
  unfold spread
  apply h.admits.split
  · obtain ⟨f,g⟩ := lx
    refine ⟨(fun x => f x),fun l hl _ he => ?_⟩
    dsimp only
    rw [dite_eq_left hl.2]
    exact g (Set.mem_univ _) (he.subtype_mk hl.2)
  · exact (LiftsOn.const b).congr fun _ hl => by rw [dite_eq_right hl.2]

variable [ColdTheory] [GenericTheory]

theorem packet [Tabular (Club S)] {x} (lx : Lifts x) (b a) :
    S.packet s G (spread x b) a =
      ∫ᶻ l, x l • S.column s G l.val a ∂tabZ (Club S) := by
  symm
  have cs := h.toBank.lifts_column
  rw [Album.packet]
  generalize S.column s G = c at cs ⊢
  have li : Lifts (fun l : Club S => (l.val, a)) := LiftsOn.id.val.pair (.const a)
  have lc : Lifts (fun l : Club S => c l.val a) :=
    LiftsOn.comp cs li
      (fun _ _ => ⟨trivial,trivial⟩)
  refine (tabInt_subtype_dite (lx.smul lc)).trans ?_
  exact tabInt_congr fun l => by by_cases g : S.lockTeam l = .reserve <;> simp [g,spread]

variable [Fourier] [WF.HardTheory] [RoundKit]

theorem rich [Tabular (Club S)] (hz : Cut s G z) :
    Prize.Rich s G (.reserve z) (fun l : Club S => Prize.tested s s.vault (S.column s G l.val)) where
  stage := h.stage
  calm := h.calm
  forms := Prize.tested_forms h.stage
    (h.toBank.lifts_column.pull LiftsOn.id.val (fun _ _ => trivial)) (fun _ => (h.column_ok _).padded)
  blocks := ⟨fun _ => 0, fun _ _ _ hv ne => (ne hv.play).elim⟩
  count := by
    rw [show tabCard (Club S) = rCount S.toBook from
      tabInt_one.symm.trans (tabInt_subtype_ite (.const 1))]
    exact h.count.mono (by stamp_price s.weight_pos)
  upper l i v hv tv := by
    obtain rfl : i = 0 := hv.play
    obtain ⟨_,hc,e⟩ := h.read hz hv l.prop
    rw [← price_ofK_iff,e]
    exact (hc.price.smul (h.reserve.upper _ _ l.prop (h.reserveTest hz hv tv))).mono
      (by stamp_price s.weight_pos)
  lower := by
    refine ⟨⟨r.Bin, fun l => r.assign l.val⟩, ⟨LiftsOn.id.val.post h.roster.lifts,h.roster.many⟩, ?_⟩
    intro i v hv tv j
    obtain rfl : i = 0 := hv.play
    obtain ⟨l,hl,hj,low⟩ := h.reserve.lower _ (h.reserveTest hz hv tv) j
    obtain ⟨_,hc,e⟩ := h.read hz hv hl
    refine ⟨⟨l,hl⟩,hj,?_⟩
    rw [← low_ofK_iff,e]
    exact (hc.low.smul low).mono (by stamp_price s.weight_pos)

variable [TemperLaw] [IntegrationTheory] [TableTheory]

theorem adjust (hz : Cut s G z) : S.Adjust s G z := by
  let : Tabular (Club S) := .subtype h.admits
  have c := h.rich hz
  have ok := fun l : Club S => h.column_ok l.val
  constructor
  · obtain ⟨x,lx,hx,e⟩ := Prize.reserve_jitter c ok
    refine ⟨_, h.lifts_spread lx 1, fun l => ?_, fun n hn kn => (h.packet lx 1 n).trans (e n hn kn)⟩
    unfold spread
    split
    · exact hx _
    · rw [abs_one, sub_self]; exact .zero
  · intro y p hy fy cy ry py
    obtain ⟨x,lx,hx,e⟩ := Prize.reserve_adjust c ok ⟨hy,fy,cy,ry⟩ py
    refine ⟨_, h.lifts_spread lx 0, fun l => ?_, fun n hn kn => (h.packet lx 0 n).trans (e n hn kn)⟩
    unfold spread
    split
    · exact hx _
    · exact .zero

end Till
end

/-!
# Decoder for scaled Tanner bids

ADS jbelt and janchor. Use recognition to afford a layer of
symplectic targets by the measured probe payoffs, including the
phase and power corrections. In addition to comparing the prices,
we show the corrected measurements are jointly liftable and
linear in eligible tests, as needed for discrepancy.
-/

open Anchor (Step)
open ZoomCalc Soft Det Pod
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {S : Seats} {s : Stage} {G : Rest} {t : Step}
variable {i : Beat} {v : Ribbon}

/-! ## Linearity -/

structure Tallies (s : Stage) (i : Beat) (f : Ribbon → KC) : Prop where
  more {v w} : Eligible s i v → Eligible s i w → f (v+w) = f v + f w
  stretch {v : Ribbon} : Eligible s i v → ∀ c : KC, f (c • v) = c * f v

namespace Tallies

variable {f g : Ribbon → KC} (hf : Tallies s i f)

theorem zero : Tallies s i (fun _ => 0) := by constructor <;> simp

include hf

theorem add (hg : Tallies s i g) : Tallies s i (fun v => f v + g v) where
  more hv hw := by rw [hf.more hv hw, hg.more hv hw, add_add_add_comm]
  stretch hv c := by rw [hf.stretch hv, hg.stretch hv, mul_add]

theorem sub (hg : Tallies s i g) : Tallies s i (fun v => f v - g v) where
  more hv hw := by rw [hf.more hv hw, hg.more hv hw, add_sub_add_comm]
  stretch hv c := by rw [hf.stretch hv, hg.stretch hv, mul_sub]

theorem mul (a : KC) : Tallies s i (fun v => a * f v) where
  more hv hw := by rw [hf.more hv hw, mul_add]
  stretch hv c := by rw [hf.stretch hv, mul_left_comm]

theorem smul (a : K) : Tallies s i (fun v => a • f v) where
  more hv hw := by rw [hf.more hv hw, smul_add]
  stretch hv c := by rw [hf.stretch hv, mul_smul_comm]

theorem div (a : KC) : Tallies s i (fun v => f v / a) where
  more hv hw := by rw [hf.more hv hw, add_div]
  stretch hv c := by rw [hf.stretch hv, mul_div_assoc]

omit hf
variable {A : Type} {r : A → Ribbon → KC} (h : ∀ a, Tallies s i (r a))
include h

theorem sum (e : Finset A) : Tallies s i (fun v => ∑ a ∈ e, r a v) where
  more hv hw := by simp_rw [(h _).more hv hw, Finset.sum_add_distrib]
  stretch hv c := by simp_rw [(h _).stretch hv, Finset.mul_sum]

theorem dot (w : Word A) : Tallies s i (fun v => w.dot (fun a => r a v)) := by
  simp only [Word.dot_def, zsmul_eq_mul]
  exact sum (fun a => (h a).mul _) _

theorem tab {R : Type} [Reps A R] [Tabular A] :
    Tallies s i (fun v => ∫ᶻ a, r a v ∂tabZ A) where
  more hv hw := by simp_rw [(h _).more hv hw, integralZ_add]
  stretch hv c := by simp_rw [(h _).stretch hv, integralZ_const_mul_c]

end Tallies

theorem dim_eligible (hv : Eligible s 0 v) : Eligible s 0 (dimmer v) := by
  rw [dimmer]
  refine ⟨hv.tick, hv.pure, (hv.pad.sub hv.pad.revR).smul _, ?_⟩
  rw [keep_smul, keep_sub, keep_revR, hv.free]

theorem Tallies.dim {f : Ribbon → KC} (hf : Tallies s 0 f) :
    Tallies s 0 (fun v => f (dimmer v)) where
  more hv hw := by
    rw [← hf.more (dim_eligible hv) (dim_eligible hw)]
    simp only [dimmer, revR_add, add_sub_add_comm, smul_add]
  stretch hv c := by
    rw [← hf.stretch (dim_eligible hv)]
    simp only [dimmer, revR_smul, ← smul_sub]
    rw [smul_comm _ c]

/-! ## Power corrections -/

namespace Bank
variable (h : Bank S s G t)
include h

theorem tallies_reaction (a) : Tallies s 0 (fun v => S.reaction s G v a) where
  more hv hw := by
    rw [Book.reaction, (h.rules.tools.linear h.calm).add (Prim.testIn hv) (Prim.testIn hw)]
    exact (h.rates.license a).kappa_add (Prim.scion (h.rules.testRules h.calm) hv)
      (Prim.scion (h.rules.testRules h.calm) hw)
  stretch hv c := by
    rw [Book.reaction, (h.rules.tools.linear h.calm).smul c (Prim.testIn hv)]
    exact (h.rates.license a).kappa_smul (Prim.scion (h.rules.testRules h.calm) hv) _

theorem tallies_response (a) : Tallies s 0 (fun v => S.response s G v a) where
  more hv hw := by
    rw [Seats.response, (h.rules.tools.linear h.calm).add (Prim.testIn hv) (Prim.testIn hw)]
    exact couple_add_left ..
  stretch hv c := by
    rw [Seats.response, (h.rules.tools.linear h.calm).smul c (Prim.testIn hv)]
    exact couple_smul_left ..

end Bank

section

variable (S s G)

def leg (a) (v) :=
  S.reaction s G v a + (S.swapRate s G a * S.power a)⁻¹ • S.response s G v (S.bond a)

def voice (a) (v) :=
  S.response s G v a + (S.swapRate s G a * S.power (S.bond a)) • S.reaction s G v a

def level (k : S.Net) (p) :=
  (S.probe p).dot (fun a => (S.power a)⁻¹) / (2 * k.cross (S.swapRate s G) p)

theorem show_power (k p v) :
    Tanner.power S.toAlbum k s G (S.instrument s G) p v =
      if S.tone p = 0 then (∑ a ∈ (S.probe p).support, leg S s G a v) / 2
      else level S s G k p • (k.dummy p).dot (fun a => voice S s G a v) :=
  rfl

end

namespace Bank

variable (h : Bank S s G t)
include h

theorem tallies_power (k p) :
    Tallies s 0 (Tanner.power S.toAlbum k s G (S.instrument s G) p) := by
  have le (a) : Tallies s 0 (leg S s G a) :=
    (h.tallies_reaction a).add ((h.tallies_response _).smul _)
  have vo (a) : Tallies s 0 (voice S s G a) :=
    (h.tallies_response a).add ((h.tallies_reaction _).smul _)
  rw [funext (show_power S s G k p)]
  split
  · exact (Tallies.sum le _).div _
  · exact (Tallies.dot vo _).smul _

/-! ## Linearity of the signal -/

end Bank

theorem ear_testIn (hv : Eligible s (ear i) v) (hi : i.1 = 0) : TestIn s 0 v :=
  Prim.testIn ((ear_zero_iff i).mpr hi ▸ hv)

namespace Bank
variable [ColdTheory] [RoundKit] [GenericTheory]
variable (h : Bank S s G t)
include h

theorem tallies_tested {π : Prism s S.toBook} {m : Ink S.Wave} (hp : π.Valid) (e : π.G = G)
    (hm : m.card ≤ s.shelves) :
    Tallies s (ear (S.cue m)) (π.tested m) := by
  rw [funext (Prism.Valid.tested_eq (π := π) (m := m)), e]
  have pad := (hp.splash_pad hm).padded
  constructor
  · intro v w hv hw
    exact h.rules.tested_add_right h.calm _ pad hv.pad.padded hw.pad.padded
      (ear_testIn hv) (ear_testIn hw)
  · intro v hv c
    exact h.rules.tested_smul_right h.calm _ pad hv.pad.padded (ear_testIn hv) c

theorem tallies_t (l) : Tallies s 0 ((S.instrument s G).t l) := by
  have r := h.tallies_tested h.booth rfl (h.short_lock l)
  rw [h.book.cue_lock h.stage, ear_zero] at r
  exact r

theorem tallies_tP (p) : Tallies s (ear (S.tone p)) ((S.instrument s G).tP p) := by
  have r := h.tallies_tested h.scene rfl (h.short_probe p)
  rw [h.book.cue_probe h.stage] at r
  exact r

theorem tallies_phase (k p) :
    Tallies s 0 (Tanner.phase S.toAlbum k (S.instrument s G) p) :=
  Tallies.tab fun l => ((h.tallies_t l).dim.div _).smul _

theorem tallies_signal (k p) :
    Tallies s (ear (S.tone p)) (Tanner.signal S.toAlbum k s G (S.instrument s G) p) := by
  unfold Tanner.signal
  split
  next b =>
    apply (h.tallies_tP p).sub
    rw [(ear_zero_iff _).mpr b]
    exact ((h.tallies_phase k p).add (h.tallies_power k p)).mul _
  exact h.tallies_tP p

end Bank

/-! ## Joint liftability -/

variable {D R : Type} [Reps D R] {U : Set D} {l : D → S.Lock} {p : D → S.Probe}

variable {w : D → Ribbon} {a : D → S.Wave}

namespace Bank
variable (h : Bank S s G t)
include h

theorem lifts_power : Lifts S.power := h.album.lifts_amp.pow 2

theorem power_ne (b) : S.power b ≠ 0 := pow_ne_zero _ (h.album.amp_pos b).ne'

theorem liftsOn_reaction (la : LiftsOn a U) (lw : Rows w U)
    (kw : ∀ x ∈ U, Eligible s 0 (w x)) :
    LiftsOn (fun x => S.reaction s G (w x) (a x)) U :=
  h.rates.liftsOn_kappa la lw kw

variable [GenericTheory] [IntegrationTheory] [ModeTheory] [Test]

theorem liftsOn_response (la : LiftsOn a U) (lw : Rows w U)
    (kw : ∀ x ∈ U, Eligible s 0 (w x)) :
    LiftsOn (fun x => S.response s G (w x) (a x)) U :=
  Prim.liftsOn_P h.stage h.calm lw (fun x hx => Prim.testIn (kw x hx))
    (la.post (Prim.lifts_reed h.book)) (fun _ _ => h.rules.reed h.calm _)

theorem liftsOn_leg (la : LiftsOn a U) (lw : Rows w U)
    (kw : ∀ x ∈ U, Eligible s 0 (w x)) :
    LiftsOn (fun x => leg S s G (a x) (w x)) U :=
  (h.liftsOn_reaction la lw kw).add <|
    ((la.post (h.stock.mass.lifts.mul h.lifts_power)).inv
      (fun _ _ => mul_ne_zero (h.stock.mass.low _).ne_zero (h.power_ne _))).smul
      (h.liftsOn_response (la.post h.book.lifts_bond) lw kw)

theorem liftsOn_voice (la : LiftsOn a U) (lw : Rows w U)
    (kw : ∀ x ∈ U, Eligible s 0 (w x)) :
    LiftsOn (fun x => voice S s G (a x) (w x)) U :=
  (h.liftsOn_response la lw kw).add <|
    (la.post (h.stock.mass.lifts.mul (h.book.lifts_bond.post h.lifts_power))).smul
      (h.liftsOn_reaction la lw kw)

variable [ColdTheory] [RoundKit]

theorem liftsOn_t (ll : LiftsOn l U) (lw : Rows w U)
    (kw : ∀ x ∈ U, Eligible s 0 (w x)) :
    LiftsOn (fun x => (S.instrument s G).t (l x) (w x)) U :=
  h.booth.liftsOn_tested (ll.post h.book.lifts_lock.word_ink) lw (fun _ _ => h.short_lock _)
    (fun x hx => (kw x hx).pad.padded) (fun x hx _ => Prim.testIn (kw x hx))

theorem liftsOn_tP (lp : LiftsOn p U) (lw : Rows w U)
    (kw : ∀ x ∈ U, Eligible s (ear (S.tone (p x))) (w x)) :
    LiftsOn (fun x => (S.instrument s G).tP (p x) (w x)) U :=
  h.scene.liftsOn_tested (lp.post h.book.lifts_probe.word_ink) lw (fun _ _ => h.short_probe _)
    (fun x hx => (kw x hx).pad.padded)
    (fun x hx => by rw [h.book.cue_probe h.stage]; exact ear_testIn (kw x hx))

end Bank

namespace Shop
variable [Temper]
variable {k : S.Net} {r : Roster S.Probe} (h : Shop S s G k r)
include h

theorem lifts_cross : Lifts (k.cross (S.swapRate s G)) := by
  unfold Book.Net.cross
  refine h.book.lifts_probe.word_dot ((LiftsOn.id.snd.post h.stock.mass.lifts).mul ?_)
  exact ((LiftsOn.id.fst.post h.net.lifts_dummy).word_apply
    (LiftsOn.id.snd.post h.book.lifts_bond)).standard _

theorem lifts_level : Lifts (level S s G k) := by
  obtain ⟨_,hc⟩ := h.net.inverse _ h.stock.mass
  unfold level
  refine (h.book.lifts_probe.word_dot ?_).div ((LiftsOn.const 2).mul h.lifts_cross)
    (fun _ _ => mul_ne_zero two_ne_zero (hc.cross_low _).ne_zero)
  exact LiftsOn.id.snd.post (h.lifts_power.inv (fun _ _ => h.power_ne _))

variable [GenericTheory] [IntegrationTheory] [ModeTheory] [Test]

theorem liftsOn_power (lp : LiftsOn p U) (lw : Rows w U)
    (kw : ∀ x ∈ U, Eligible s 0 (w x)) :
    LiftsOn (fun x => Tanner.power S.toAlbum k s G (S.instrument s G) (p x) (w x)) U := by
  simp only [show_power, div_eq_mul_inv]
  apply ((lp.post h.book.lifts_tone).eq (.const 0)).if_then_else
  · refine (((lp.post h.book.lifts_probe).word_support).fs_sum ?_).mul (.const _)
    exact h.liftsOn_leg LiftsOn.id.snd (lw.pull LiftsOn.id.fst (fun _ hh => hh.1)) (fun _ hh => kw _ hh.1)
  · refine (lp.post h.lifts_level).smul ((lp.post h.net.lifts_dummy).word_dot ?_)
    exact h.liftsOn_voice LiftsOn.id.snd (lw.pull LiftsOn.id.fst (fun _ hh => hh.1)) (fun _ hh => kw _ hh.1)

variable [ColdTheory] [RoundKit]

theorem liftsOn_phase (lp : LiftsOn p U) (lw : Rows w U)
    (kw : ∀ x ∈ U, Eligible s 0 (w x)) :
    LiftsOn (fun x => Tanner.phase S.toAlbum k (S.instrument s G) (p x) (w x)) U := by
  have ld : Rows (fun x => dimmer (w x)) U := (LiftsOn.const _).mul (lw.sub lw.revR)
  have lj := h.renders.lifts_j.inv (fun _ _ => (h.fees.charge _).2.ne_zero)
  have ll := (h.laws.net h.net.toFrameOK).lifts_link
  simp only [Tanner.phase, div_eq_mul_inv]
  refine LiftsOn.tabIntOn (((LiftsOn.pair ?_ LiftsOn.id.snd).post ll).smul ?_)
  · exact lp.comp LiftsOn.id.fst (fun _ hh => hh.1)
  · exact (h.liftsOn_t LiftsOn.id.snd (ld.pull LiftsOn.id.fst (fun _ hh => hh.1))
      (fun _ hh => dim_eligible (kw _ hh.1))).mul (LiftsOn.id.snd.post lj)

theorem joint_signal (lp : LiftsOn p U) (lw : Rows w U)
    (kw : ∀ x ∈ U, Eligible s (ear (S.tone (p x))) (w x)) :
    LiftsOn (fun x => Tanner.signal S.toAlbum k s G (S.instrument s G) (p x) (w x)) U := by
  have lj : Lifts (S.instrument s G).jP :=
    h.scene.liftsOn_action h.book.lifts_probe.word_ink (fun _ _ => h.short_probe _)
  have lt := h.liftsOn_tP lp lw kw
  let V := {x | x ∈ U ∧ (S.tone (p x)).1 = 0}
  have lv := lp.mono (show V ⊆ U from fun _ hx => hx.1)
  have lvw : Rows w V := lw.mono fun _ hx => ⟨hx.1.1,hx.2⟩
  have kvw (x) (hx : x ∈ V) : Eligible s 0 (w x) :=
    (ear_zero_iff _).mpr hx.2 ▸ kw _ hx.1
  unfold Tanner.signal
  apply ((lp.post h.book.lifts_tone).fst.eq (.const 0)).split
  · exact ((lt.mono (fun _ hx => hx.1)).sub ((lv.post lj).mul
      ((h.liftsOn_phase lv lvw kvw).add (h.liftsOn_power lv lvw kvw)))).congr
      (fun x hx => by rw [ite_eq_left hx.2])
  · exact (lt.mono (fun _ hx => hx.1)).congr (fun x hx => by rw [ite_eq_right hx.2])

theorem lifts_signal (hv : Eligible s (ear i) v) :
    LiftsOn (fun p => Tanner.signal S.toAlbum k s G (S.instrument s G) p v)
      {p | S.tone p = i} :=
  h.joint_signal .id (Rows.rconst hv.pad.lifts) (fun _ hx => hx.symm ▸ hv)

end Shop

/-! ## Normalized bids -/

open Prize

omit [Request] [Design] [Forecast] in
def copies (i : Beat) : K :=
  if i = 0 then 2 else 1

omit [Request] [Design] [Forecast] in
theorem exact_copies (i) : ExactPrice 0 (copies i) := by
  unfold copies
  split
  · simpa only [map_ofNat] using ExactPrice.real (c := 2) (by norm_num)
  exact .one

def bid (S : Seats) (s : Stage) (G : Rest) (k : S.Net) (n : ℕ) (p : S.Probe) : CForm :=
  fun i v => (copies i / divideBy s n) •
    if S.layer p = n ∧ S.tone p = i then
      S.nominal (S.probe p) • Tanner.signal S.toAlbum k s G (S.instrument s G) p v
    else 0

theorem pay (S : Seats) (s : Stage) (G : Rest) (k : S.Net) (n d i v) :
    divideBy s n •
      (if i = 0 then KC.ofK (prize (bid S s G k n) d i v).re else prize (bid S s G k n) d i v)
      = S.payoff s G k n d i v := by
  let x := ∫ᶻ p, if S.layer p = n ∧ S.tone p = i then
      KC.I ^ (d p).val *
        (S.nominal (S.probe p) • Tanner.signal S.toAlbum k s G (S.instrument s G) p v)
    else 0 ∂tabZ S.Probe
  have e : divideBy s n • prize (bid S s G k n) d i v = copies i • x := by
    unfold prize x
    rw [← integralZ_smul, ← integralZ_smul]
    exact tabInt_congr fun p => by
      rw [bid, mul_smul_comm, smul_smul, mul_div_cancel₀ _ (exact_divideBy s n).low.ne_zero]
      split
      · rfl
      · rw [mul_zero]
  change _ = if i = 0 then 2 * (x.re : KC) else x
  unfold copies at e
  split
  next hi =>
    rw [KC.smul_def, ← KC.ofK_mul, ← KC.smul_re, e, ite_eq_left hi,
      KC.smul_re, KC.ofK_mul]
    norm_num
  next hi => rw [e, ite_eq_right hi, one_smul]

namespace Bank
variable (h : Bank S s G t)
include h

theorem tweak {p : S.Probe} {n} (k) (hp : S.layer p = n) (hi : S.tone p = i) (v) :
    ∃ c : K, ExactPrice 0 c ∧ bid S s G k n p i v =
      c • ((tScale s (S.probe p).len)⁻¹ • Tanner.signal S.toAlbum k s G (S.instrument s G) p v) := by
  subst n
  have ex := ((exact_copies i).div (exact_divideBy s (S.layer p))).mul (h.exact_probe p)
  rw [sub_add_cancel] at ex
  refine ⟨_, ex, ?_⟩
  rw [bid, ite_eq_left (And.intro rfl hi), smul_smul, smul_smul, mul_assoc _ (_ * _),
    mul_inv_cancel_right₀ (tScale_pos h.stage _).ne']

variable [ColdTheory] [RoundKit] [GenericTheory]

theorem tallies_bid (k n p i) : Tallies s (ear i) (bid S s G k n p i) := by
  unfold bid
  apply Tallies.smul
  split
  next b =>
    rw [← b.2]
    exact (h.tallies_signal k p).smul _
  exact .zero

end Bank

namespace Shop
variable [Temper] [ColdTheory] [RoundKit] [GenericTheory]
  [IntegrationTheory] [ModeTheory] [Test] [Fourier]
variable {k : S.Net} {r : Roster S.Probe} (h : Shop S s G k r)
include h

theorem forms (n) : CForms s (.layer n) (bid S s G k n) where
  add p i _ _ hv hw := (h.tallies_bid k n p i).more (hv.eligible h.stage) (hw.eligible h.stage)
  smul p i _ hv c _ := (h.tallies_bid k n p i).stretch (hv.eligible h.stage) c
  lifts {D R _ U p i w} lp li lw kw := by
    have c : LiftsOn (fun x => copies (i x)) U :=
      (li.eq (.const 0)).if_then_else (.const 2) (.const 1)
    unfold bid
    apply (c.div (.const _) (fun _ _ => (exact_divideBy s n).low.ne_zero)).smul
    apply (((lp.post h.book.lifts_layer).eq (.const n)).and
      ((lp.post h.book.lifts_tone).eq li)).split
    · let V := {x | x ∈ U ∧ S.layer (p x) = n ∧ S.tone (p x) = i x}
      have lv : LiftsOn p V := lp.mono fun _ hx => hx.1
      exact (((lv.post h.book.lifts_probe).post h.lifts_nominal).smul
        (h.joint_signal lv (lw.mono (fun _ hx => ⟨hx.1.1,hx.2⟩))
          (fun x hx => by rw [hx.2.2]; exact (kw x hx.1).eligible h.stage))).congr
        (fun _ hx => by rw [ite_eq_left hx.2])
    · exact (LiftsOn.const 0).congr fun _ hx => by rw [ite_eq_right hx.2]

theorem rich (n) : CRich s G (.layer n) (bid S s G k n) where
  stage := h.stage
  calm := h.calm
  forms := h.forms n
  blocks := ⟨S.tone, fun _ _ _ _ ne => by
    rw [bid, ite_eq_right (fun hp => ne hp.2.symm), smul_zero]⟩
  count := h.count.mono (by stamp_price s.weight_pos)
  upper p i v hv tv := by
    by_cases b : S.layer p = n ∧ S.tone p = i
    · rcases b with ⟨hp,rfl⟩
      obtain ⟨_,hc,e⟩ := h.tweak k hp rfl v
      rw [e]
      exact (hc.price.smul (h.tanner.upper p v (hv.eligible h.stage) tv)).mono
        (by stamp_price s.weight_pos)
    rw [bid, ite_eq_right b, smul_zero]
    exact .zero
  lower := by
    refine ⟨_, h.roster, fun i v hv tv a => ?_⟩
    obtain ⟨p,hp,hi,m,q⟩ := h.tanner.lower n i v hv.play (hv.eligible h.stage) tv a
    obtain ⟨_,hc,e⟩ := h.tweak k hp hi v
    exact ⟨_,m,e.symm ▸ (hc.low.smul q).mono (by stamp_price s.weight_pos)⟩

theorem decode [TemperLaw] [TableTheory] : S.Decode s G k := by
  intro n y ly py ry hp
  obtain ⟨d,ld,g⟩ := layer_decode (h.rich n) ly py ry hp
  exact ⟨_,ld,fun i v hi hv => pay .. ▸ g i v hi hv⟩

end Shop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office
