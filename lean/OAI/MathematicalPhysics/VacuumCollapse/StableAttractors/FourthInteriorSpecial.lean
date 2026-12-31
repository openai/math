module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorSpecialDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorInverse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorLowInverse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorGentleSolve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorNominalEnd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorFeedback -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLawAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineBandTaylor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.VReg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Compile -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import Mathlib.Tactic.Abel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition

-- internal

/-!
# Special nominal estimates (EAssign, EHits)

Prove `Ep.Special`, notably the saving estimate for the mixed
problem: two responses involving the saving input but only
one propagation charge.

* Transfer the certificates of Interior.GentleSolve to prices on
  actual responses (Interior.Inverse). Include **pair** certificates.
* As in the ordinary parametrix, do wave solves; get peeling and
  savings in single response problems.
* Obtain extra slowness on the clear test region, for Slot sources.
* For the mixed saving estimate, combine wave solves and pair
  certificates. We need the wave solver with its coupled partner.
  Prepare the coupling via Drop.Compile. Restore: turn the wave
  answer for this coupling into a state answer for the Hessian,
  modulo gentle sources (plus tails). Correct the result; for
  gentle sources the mixed solver is available.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section
open scoped Price

-- begin internal

section
namespace Fourth.I

open scoped Accelerate
open Ep (K eps0 χ root State SView XState nominal Weight globalV)
open Ep renaming respond → R, crossState → Q
open ER (TenF)

variable [Epoch]

/-- Ingredients for the special estimates. -/
structure Account : Prop extends CrossLog where
  refund : NominalRefund 0
  cavity : Lifts Job.nominal 0
  wave {C : Job.nominal.Coil} : Drop.Sound C → WaveSolver Job.nominal 0 C
  single : WaveSolver Job.nominal 0 0
  compile {s : ℋ XState} : Ep.Resolver.Clean s →
    ∃ C : Job.nominal.Coil, Drop.Sound C ∧ Drop.Credits s C
  inv : Ep.EngineInverse R
  variation : Ep.VariationBounds fine
  hess : (View.of K Ep.readPatch).Band 0 slowCut fine
    (fun x => (Ep.jetStar x).hessF)
  clear (x : ℋ (X 4)) : Ev (x ∈ Ep.readPatch) → Ep.ClearIn x

namespace Account
variable (l : Account)

/-! ## Price transfer to R -/

section
variable {x c : ℝ} {f u : ℋ XState}
include l

lemma r_cap (lo : eps0 ≤ x) (hi : x ≤ 1) (hf : (zone 0).Cap x f) :
    (zone 0).Cap x (R f) := by
  rw [zone.zero] at hf ⊢
  exact l.inv.response.cap lo hi hf

/-- Value the discrepancy from a witness u, using two-sided inversion. -/
lemma discrepancy (lo : eps0 ≤ x) (hi : x ≤ 1) (hu : (zone 0).Cap 1 u)
    (err : (zone 0).Band root x c (f - nominal u)) :
    (zone 0).Band root x (c + 2.07 * Ep.b) (R f - u) := by
  rw [zone.zero] at hu err ⊢
  have cap := l.inv.forward.cap (lo.trans hi) le_rfl hu
  have add := l.inv.response.add (err.cap.mono hi) cap
  have n := add.add (l.inv.left hu)
  apply ((l.inv.response.band lo hi err).add n.band).congr
  evt []
  rw [sub_add_cancel]
  abel

variable [Ladder]

lemma precise (h : Cert 0 x c f u) (lo : eps0 ≤ x) (hi : x ≤ 1) :
    (zone 0).Band root x (c - 24 * Ep.theta) (R f - u) :=
  (l.discrepancy lo hi (h.band.cap.mono hi) h.err).grow (by price)

lemma transfer (h : Cert 0 x c f u) (lo : eps0 ≤ x) (hi : x ≤ 1) :
    (zone 0).Band root x c (R f) :=
  ((l.precise h lo hi).grow (by price)).of_sub h.band

/-- Transfer cost of a joint certificate to the mixed response.
First argument of Q given via certification of a priced multiple of z. -/
lemma transfer_pair {e : ℝ} {g z : ℋ XState}
    (lo : eps0 ≤ x) (hi : x ≤ 1)
    (base : Cert 0 x (e + 0.013) g (kpay e • z))
    (reply : CertPair x c z f 0) :
    (zone 0).Band root x (e + c) (R (Q (R g) (R f))) := by
  obtain ⟨u, w, one, two⟩ := reply
  -- Candidate for the mixed response: −K^e • w.
  have cert := two.smul (kpay_bd e).neg l.toLog (by price only [hi])
  have diff := cross_diff l.cross ((by price : 2 * Ep.p ≤ eps0).trans lo)
    base.band (l.transfer one lo hi)
    (l.precise base lo hi) (l.precise one lo hi)

  -- Even replacing both inputs by exact responses we retain high accuracy.
  have err : (zone 0).Band root x (e+c - 20 * Ep.theta)
      (Q (R g) (R f) - nominal (-kpay e • w)) := by
    refine ((diff.add_max cert.err).grow (by price only [hi])).congr ?_
    evt [l.cross.scale_left (kpay e) z u] with lin
    rw [lin, zero_sub, smul_neg, neg_smul, neg_neg, sub_add_sub_cancel]
  exact ((l.discrepancy lo hi (cert.band.cap.mono hi) err).grow (by price)).of_sub cert.band

/-- In particular, the mixed estimate for two Slot inputs. -/
lemma transfer_slots [Ground] [Packet.IsChorale] {e : ℝ} {g : ℋ XState}
    (hg : Ep.SlotState e g) (hf : Ep.SlotState c f) :
    (zone 0).Band root eps0 (e + c + 0.05) (R (Q (R g) (R f))) := by
  obtain ⟨_, s, z⟩ := l.seed hg
  have a := l.pair s (Gentle.of_slot hf) Gentle.zero
  exact (l.transfer_pair le_rfl (by price) z a).grow (by price)

end

/-! ## Single estimates -/

section
variable [Ladder] [Ground] [Packet.IsChorale]
variable {x c : ℝ} {f : ℋ XState}
include l

lemma slot {v : ℋ XState} (hv : Ep.SlotState c v) :
    (zone 0).Band root eps0 (c + 0.04) (R v) := by
  obtain ⟨_, h⟩ := l.solve (Gentle.of_slot hv)
  exact (l.transfer h le_rfl (by price)).grow (by price)

/-- Use a single parametrix step, keeping the wave solution visible.
The rest of the response has a good price: besides a gentle solve
we just have to pay according to the two-sided discrepancy bound. -/
lemma ordinary {mark : Bool} {t : ℝ}
    (w : Job.nominal.Range x) (hi : x + χ ≤ 1)
    (r : Route .nominal 0 0 mark t f.h)
    (hf : (zone 0).Band root x c f) :
    ∃ u : ℋ TenF,
      WaveResult .nominal 0 0 {} mark (x + χ) (c + 20*broad + t*Ep.b)
        (c - 30 * Ep.theta) f.h u ∧
      (zone 0).Band root (x + χ) (c + t*Ep.b + 150*broad) (R f - State.field u) := by
  obtain ⟨u, _, q, soft, tail⟩ := nominal_wave l.single l.refund w r hf (c - 30*Ep.theta)
  obtain ⟨v, h⟩ := l.solve soft
  have v' := h.widen w.le_step
  have uc := SView.Cap.field (d := zone 0) q.cap
  have n := l.add (uc.mono w.step) (v'.band.cap.mono w.step)
  have err : (zone 0).Band root (x + χ) (c + t*Ep.b - 20*Ep.theta)
      (f - nominal (State.field u + v)) := by
    refine ((tail.add_max (v'.err.sub n.band)).grow (by price only [r.nonneg])).congr ?_
    evt []
    dsimp only [Job.L]
    abel
  have corr := l.discrepancy w.le_step hi ((uc.add v'.band.cap).mono hi) err
  refine ⟨u, q, ((corr.add_max v'.band).grow (by price)).congr ?_⟩
  evt []
  abel

lemma peel (hf : (zone 0).Band root 0.0501 c f) :
    ∃ g : ℋ TenF, (∀ i, Ep.Peeled Ep.bendRadius (fun y => g y i)) ∧
      (zone 0).Band root 0.051 (c + 1.045 * Ep.b) (R f - State.field g) := by
  have wx : Job.nominal.Range 0.0501 :=
    ⟨by price, by change _ ≤ 1; price⟩
  obtain ⟨_, q, h⟩ := l.ordinary wx (by price) .peel hf
  obtain ⟨g, p, b⟩ := q.peel rfl
  refine ⟨g, p, ((h.add_max (.field b)).mono le_rfl (by price) (by price)).congr ?_⟩
  evt []
  rw [State.field_sub, sub_add_sub_cancel]

lemma save {d : ℝ} (wx : x ∈ Set.Icc eps0 0.055) (dur : d ∈ Set.Icc 0 1.3)
    (e : Ep.EntrySave d f.h) (hf : (zone 0).Band root x c f) :
    (zone 0).Band root x (c + (d + 0.0009) * Ep.b) (R f) := by
  have hi : x ≤ 1 := by price only [wx.2]
  obtain ⟨_, q, h⟩ := l.ordinary ⟨wx.1, hi⟩ (by price only [wx.2]) (.save dur e) hf
  have b := h.of_sub (.field ((q.band rfl).grow (by price)))
  exact (b.renew (l.r_cap wx.1 hi hf.cap) (zone_reg Weight.zero)).grow (by price)

end

/-! ### Slowness on the clear test region -/

open Ep (ClearIn Resolver.Clean)

variable [Ground]

include l
variable [Ladder]

lemma soft {s : ℋ XState} (hs : Resolver.Clean s) :
    ((wed 20 0).restrict ClearIn).Band 0 slowCut 0.011 s.h := by
  apply ((l.book.soft hs).widen soft_cut).restrict
  intro x hx
  obtain ⟨a, b⟩ := wed20_sub x hx.1
  exact ⟨⟨a, hx.2.1⟩, b⟩

/-- For Slot input, use a multiple of the clean seed to see a
slower cap on ClearIn. -/
lemma slow [Packet.IsChorale] {f : ℋ XState} {e : ℝ} (hf : Ep.SlotState e f) :
    ∃ g : ℋ TenF,
      ((full 20 0).restrict ClearIn).Cap Ep.a g ∧
      (full 20 0).Band root eps0 (e - 10 * Ep.b) ((R f).h - g) := by
  obtain ⟨z, seed, h⟩ := l.seed hf
  have corr := l.precise h le_rfl (by price)
  obtain ⟨s, clean, n⟩ := seed.clean
  have soft := (l.soft clean).of_null (n.h.symm.restrict View.restrict_sub)
  refine ⟨kpay e • z.h, ?_, corr.h.grow (by price)⟩
  exact ((soft.const_smul (kpay_bd e)).cap.mono (by price)).restrict
    fun _ k => ⟨⟨k.2.mem_wedge, k.2⟩, .refl⟩

/-! ## Restoring from varD to Q

For the clean first response s defining our seed and u in the
paired wave problem (the wave on its primary row), the discrepancy
between the local variation and the Hessian coupling is slow:

* varD omits the setting variation in u (M stream zero). This setting
  variation is supported on the sensor patch by exact identities; it's
  slow there. So are jets of the first variation s there, as are the
  coefficients.
* Feedback from the mixed constraint is already slow.
-/

open Ep (readPatch varFreeze varJet varD)

omit [Ground] [Ladder] in
lemma patch_sub : (View.of K readPatch).Sub ((wed 20 0).restrict ClearIn) := by
  rw [wed.zero]
  intro y k
  have c := l.clear y k
  exact ⟨⟨c.mem_wedge, c⟩, .refl⟩

omit [Ground] in
lemma setting {u : ℋ XState} {x c : ℝ}
    (hu : (wedS 20 0).Band root x c u) :
    (View.of K readPatch).Band 0 slowCut (c + fine) (varFreeze u.h u.M).data := by
  have b := (l.variation.settings Weight.zero (hu.h.lower (by price)).low hu.M).1
  rw [globalV.zero] at b
  exact (b.widen (by price)).restrict (View.sub_all_of_bare rfl)

variable {s : ℋ XState}

omit [Ladder] in
lemma on_wedge (hs : Resolver.Clean s) :
    (wedS 20 0).Band root (2 * Ep.p) 0.011 s :=
  (l.book.band (l.book.first_of_clean hs)).restrict wed20_subS

lemma on_patch (hs : Resolver.Clean s) :
    (View.of K readPatch).Band 0 slowCut 1 (varJet s.h s.M) := by
  have u := ((l.soft hs).restrict l.patch_sub).trade 2
  have data := l.setting (l.on_wedge hs)
  exact (u.grow (show _ ≤ 1 by price)).input (data.grow (by price))

/-- The omitted Hessian term, pairing the jet of the first variation with
the settings change due to u. -/
def omitted [Cur] (s : XState) (u : TenF) : TenF := fun x =>
  (Ep.jetStar x).hessF (varJet s.h s.M x) ((varFreeze u 0).input 0 x)

lemma omitted_slow {u : ℋ TenF} {c : ℝ} (hs : Resolver.Clean s)
    (hu : (wedS 20 0).Band root 2 c (State.field u)) :
    (View.all K (X 4)).Band 0 slowCut (c + 2) (omitted s u) := by
  apply View.Band.of_supported (s := readPatch)
  · have data := l.setting hu
    have inp : (View.of K readPatch).Band 0 slowCut (c + fine) ((varFreeze u 0).input 0) :=
      View.Band.zero.input data
    exact (inp.apply ((l.on_patch hs).apply l.hess)).grow (by price)
  · evt [l.variation.exact] with e
    exact patch_feed e u (fun x => (Ep.jetStar x).hessF (varJet s.h s.M x))

/-- The settings and feedback discrepancy is slow on the whole
space. For this the field u need only be priced on the wedge. -/
lemma restore_cross {u : ℋ TenF} {c : ℝ}
    (hs : Resolver.Clean s) (hu : (wed 20 0).Band root 2 c u) :
    (View.all K (X 4)).Band root slowCut (c + 5)
      ((Q s (State.field u)).h - varD s.h s.M u) := by
  have uf := SView.Band.field (d := wedS 20 0) hu
  have back := l.wedge.back ((l.on_wedge hs).widen (show _ ≤ 2 by price)) uf
  have total := ((l.omitted_slow hs uf).add ((back.widen soft_cut).grow (by price))).trade root
  have total' := total.grow
    (show _ ≤ c + 5 by rw [max_eq_left (by price), Nat.sub_zero]; price)
  apply total'.congr
  evt []
  funext x
  let L := (Ep.jetStar x).hessF (varJet s.h s.M x)
  let v := varFreeze u 0
  let j := (0 : ER.Frozen).input u x
  change L (v.input 0 x) + _ = L (v.input u x) + _ - L j
  rw [show v.input u x = j + v.input 0 x from congrFun (v.input_split u) x,
    map_add]
  abel

/-! ## Restoring the compiled coupler

Add to the mixed fee the slow discrepancy just computed, and recall
that on wedge we may change the clean first response into the seed z.
-/

omit l

/-- Acceleration part of the cross term, to be restored
on the secondary row with z defining the coupling. -/
def charge (z : ℋ XState) (u : ℋ TenF) : ℋ TenF :=
  (Q z (State.field u)).h

/-- This coupler, used in the wave solve and then restored
to the true cross term, only incurs gentle and tail errors.

Writing D for the local operator (`Job.nominal.op`), compare
the wave equation D w = coupled C u with its desired form
D w' = −charge z u, taking w' = K^0.5 • w.
Here we require that the discrepancy between their right
hand sides after rescaling be gentle f, to high accuracy.
The wave itself will be solved up to errors as usual. -/
def Compiled (z : ℋ XState) (C : Job.nominal.Coil) : Prop :=
  ∀ {x c : ℝ} {u : ℋ TenF}, eps0 ≤ x → x ≤ 1 → (wed 20 0).Band root x c u →
    ∃ f : ℋ TenF,
      GentleField 0 (c + broad) f ∧
      (wed 20 0).Band root x (c - 30*Ep.theta)
        (charge z u + kpay 0.5 • coupled C u - f)

include l

variable [Packet.IsChorale]

lemma compiled {z : ℋ XState} (hz : Seed z) :
    ∃ C : Job.nominal.Coil, Drop.Sound C ∧ Compiled z C := by
  obtain ⟨s, h, n⟩ := hz.clean
  obtain ⟨C, good, credit⟩ := l.compile h
  refine ⟨C, good, ?_⟩
  intro x c u lo hi hu
  have two : x ≤ 2 := by price only [hi]
  obtain ⟨f, slot, err⟩ := credit.restore lo two (by rw [← wed.zero]; exact hu)
  rw [← wed.zero] at err

  let g : ℋ TenF := charge s u - varD s.h s.M u
  have b := l.restore_cross h (hu.widen two)
  rw [← globalV.zero] at b
  have soft : (full 20 0).Band root slowCut (c + broad) g :=
    (b.restrict (full_domain Weight.zero at20).sub).grow (by price)
  refine ⟨f+g,
    (GentleField.slot (Packet.CPField.grow slot (by price only [hi]))).add_slow soft, ?_⟩

  have lo' : 2 * Ep.p ≤ x := by price only [lo]
  have change_s : (wed 20 0).Band root x (c - 30*Ep.theta) (charge z u - charge s u) := by
    have hq := cross_free l.wedge lo'
      ((l.on_wedge h).cap.mono lo') (.field hu.cap) n
      (SView.Null.zero.congr (Ev.all (sub_self _).symm))
    exact hq.h.band

  apply (err.add change_s).congr
  evt []
  change (varD s.h s.M u + kpay 0.5 • coupled C u - f) + (charge z u - charge s u) = _
  dsimp only [g]
  abel

/-! ## Lifting the partner wave -/

variable {x c : ℝ} {w u : ℋ TenF} {z : ℋ XState} {C : Job.nominal.Coil}

omit l [Ground] [Ladder] [Packet.IsChorale] in
lemma op_smul (r : ℋ ℝ) (hw : (wed 20 0).Cap x w) :
    (wed 20 0).Null (Job.nominal.op (r • w) - r • Job.nominal.op w) := by
  apply View.Null.zero.germ
  intro y hy
  evt [hw.uc y hy 2 le_top] with h
  filter_upwards [h.ev_nat] with y h
  exact (sub_eq_zero.mpr (Twin.single_smul _ r h)).symm

omit l [Ground] [Packet.IsChorale] in
/-- On wedge, rescale w to an answer involving the true charge:
a wave reply to f − charge z u with the usual two types of error.
This is the form suitable for lifting. -/
lemma rescale {f : ℋ TenF}
    (hw : (wed 20 0).Cap x w)
    (partner : WaveError .nominal {} (wed 20 0) x c (c - 30*Ep.theta)
      (coupled C u - Job.nominal.op w))
    (tail : (wed 20 0).Band root x (c - 30*Ep.theta)
      (charge z u + kpay 0.5 • coupled C u - f)) :
    WaveError .nominal {} (wed 20 0) x (c + 2*broad) (c - 29*Ep.theta)
      (f - charge z u - Job.nominal.op (kpay 0.5 • w)) := by
  obtain ⟨g, gb, _, err⟩ := partner
  have ker := op_smul (kpay 0.5) hw
  have r := kpay_bd 0.5
  refine ⟨kpay 0.5 • g, (gb.const_smul r).grow (by price), by rintro ⟨⟩, ?_⟩
  have b := ((err.const_smul r).sub_max tail).sub ker.band
  apply (b.grow (by price)).congr
  evt []
  funext y
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_sub]
  abel

/-- Partner step. Starting with the wave solution on wedge for
the compiled coupling, make the corresponding certificate.

Accounting:
* incur a gentle field f when restoring the true charge;
* lift for the resulting source f − charge z u, leaving slow g;
* as usual, restoring feedback produces gentle terms as well.

Thus up to high precision we solve against
−Q(z,u) − k, with k gentle. -/
lemma partner_cert
    (hz : Seed z) (cp : Compiled z C)
    (lo : eps0 ≤ x) (hi : x ≤ 1)
    (hu : (full 20 0).Band root x c u)
    (hw : (wed 20 0).Band root x c w)
    (partner : WaveError .nominal {} (wed 20 0) x c (c - 30*Ep.theta)
      (coupled C u - Job.nominal.op w)) :
    ∃ k v : ℋ XState, Gentle 0 (c + 110*broad) k ∧
      Cert 0 (x + Ep.p / 100) (c + 110*broad) (-k - Q z (State.field u)) v := by
  obtain ⟨f, soft, tail⟩ := cp lo hi (hu.restrict wedge20)
  have err := rescale hw.cap partner tail

  -- Full extension of the forcing; here we use z on full.
  have lower : 2 * Ep.p ≤ x := by price only [lo]
  have zb := hz.band.widen (show 5 * Ep.p ≤ x by price only [lo])
  have qb := (l.cross.band lower zb (.field hu)).h
  have rhs_band : (full 20 0).Band root x (c + 2*broad) (f - charge z u) :=
    ((soft.band.widen lower).sub_max qb).grow (by price only [hi])
  have wb : (wed 20 0).Band root x (c + 2*broad) (kpay 0.5 • w) :=
    (hw.const_smul (kpay_bd _)).grow (by price)

  obtain ⟨v, vb, _, _, g, gb, _, corr⟩ :=
    lift_wave l.cavity Weight.zero (by price only [lo]) (by price only [hi])
      (by price) wb rhs_band err (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)

  have fee : liftFee x ≤ broad := Tariff.broad_lift (hi.trans (by price))
  have res := l.refund.gentle (vb.widen (by price only [hi]))
  refine ⟨restore v + State.field (g - f), State.field v, ?_,
    ⟨.field (vb.grow (by price only [fee])), ?_⟩⟩
  · apply (res.grow (by price only [fee])).add
    apply Gentle.field
    exact ((soft.neg.grow (by price)).add_slow (gb.grow (by price))).congr
      (Ev.all (neg_add_eq_sub ..))
  · have corr' := SView.Band.field (d := zone 0) corr
    refine (corr'.mono le_rfl (by price) (by price)).congr ?_
    evt []
    dsimp only [restore]
    simp only [State.field_sub]
    rw [show State.field (charge z u) = Q z (State.field u) from rfl]
    abel

/-! ## Paired certificates for saving inputs -/

/-- The wave and partner solves give a pair certificate
after setting aside gentle terms. We may correct these with a
gentle pair solve as we built the coupling for a suitable seed.
We incur the d cost only once. -/
lemma save_pair {d : ℝ} {f : ℋ XState} (hz : Seed z)
    (wx : x ∈ Set.Icc eps0 0.055) (dur : d ∈ Set.Icc 0 1.3)
    (e : Ep.EntrySave d f.h) (hf : (zone 0).Band root x c f) :
    CertPair (x + χ + Ep.p / 100) (c + (d + 0.0009) * Ep.b) z f 0 := by
  obtain ⟨C, good, cp⟩ := l.compiled hz
  have width : Job.nominal.Range x := ⟨wx.1, by change x ≤ 1; price only [wx.2]⟩
  let b := c + 20*broad + (d + 0.00001)*Ep.b
  let p := b + 110*broad
  obtain ⟨u, g, wave, soft, err⟩ :=
    nominal_wave (l.wave good) l.refund width (.save dur e) hf (b - 30*Ep.theta)
  have soft' : Gentle 0 p g := soft.grow (by unfold p b; price)
  have ub : (full 20 0).Band root (x + χ) b u := wave.band rfl
  have first : Cert 0 (x + χ) p (f-g) (State.field u) :=
    ⟨.field (ub.grow (by unfold p; price)),
      (err.grow (by unfold p; price)).congr (Ev.all (sub_right_comm ..))⟩

  obtain ⟨_, wb, partner⟩ := wave.partner rfl
  obtain ⟨k, _, softk, second⟩ := l.partner_cert hz cp
    (by price only [wx.1]) (by price only [wx.2]) ub wb partner
  have both : CertPair (x + χ + Ep.p / 100) p z (f-g) (-k) :=
    ⟨_, _, first.widen (by price), second⟩

  -- Add a gentle correction.
  have corr := l.pair hz soft' softk
  have joint := (both.grow (show p ≤ p + 0.038 by price)).add
    (corr.widen (by price only [wx.1]))
    (hz.band.cap.mono (by price only [wx.1])) l.toCrossLog (by price only [wx.2])
  exact (joint.grow (by unfold p b; price)).congr
    (Ev.all (sub_add_cancel ..)) (Ev.all (neg_add_cancel ..))

/-- Mixed response estimate by price transfer. -/
lemma mixed {d e : ℝ} {f v : ℋ XState}
    (wx : x ∈ Set.Icc eps0 0.055) (dur : d ∈ Set.Icc 0 1.3)
    (entry : Ep.EntrySave d f.h) (hf : (zone 0).Band root x c f)
    (hv : Ep.SlotState e v) :
    (zone 0).Band root x (c + e + (d + 0.0018) * Ep.b) (R (Q (R v) (R f))) := by
  obtain ⟨_, s, base⟩ := l.seed hv
  have reply := l.save_pair s wx dur entry hf
  have b := l.transfer_pair (by price only [wx.1]) (by price only [wx.2])
    (base.widen (by price only [wx.1])) reply

  -- Recover input width by the known cap estimate on responses.
  have hi : x ≤ 1 := by price only [wx.2]
  have cap := l.r_cap wx.1 hi (cross_cap l.cross (by price only [wx.1])
    ((l.slot hv).cap.mono wx.1) (l.r_cap wx.1 hi hf.cap))
  exact (b.renew cap (zone_reg Weight.zero)).grow (by price)

/-! ## Assembling -/

theorem estimates : Ep.Special where
  peel hf := by
    rw [← zone.zero] at hf ⊢
    exact l.peel hf
  save wx dur e hf := by
    rw [← zone.zero]
    rw [← full.zero] at hf
    exact l.save wx dur e (.field hf)
  mixed wx dur e hf hv := by
    rw [← zone.zero]
    rw [← full.zero] at hf
    exact l.mixed wx dur e (.field hf) hv
  slot hv := by
    rw [← zone.zero]
    exact l.slot hv
  slow hv := by
    rw [← full.zero]
    exact l.slow hv
  pair hf hg := by
    rw [← zone.zero]
    exact l.transfer_slots hf hg

end Account

end Fourth.I
end

-- end internal

open scoped Tactic.Generic

/-- Peeling, savings and mixed response estimates for the nominal inverse. -/
public theorem Ep.special : Usually Ep.Special := /-impl-/
  open scoped Accelerate in
  open Fourth Fourth.I in by
    have hf : 0 < fine := by price
    generic e =>
      have : Ground := ⟨demand% Ep.wedges⟩
      have := demand% ladder
      have n := demand% nominal_end
      have := n.rack.voices

      obtain ⟨_, h⟩ := demand% ingredients
      have i := h .nominal n.rack 0 ⟨Weight.zero, by rintro ⟨⟩⟩
      have l : Log 0 := ⟨i.toWeight, i.toForward, i.small, demand% Ep.resolver⟩
      have q := demand% Ep.cross_bounds fine hf
      have cr : CrossLog := ⟨l, by rw [zone.zero]; exact q.work, q.wedge⟩

      exact Account.estimates {
        toCrossLog := cr
        refund := n.refund 0 Weight.zero
        cavity := i.lift
        wave := i.wave _
        single := i.single
        compile := (demand% Drop.compile) _
        inv := demand% Ep.inverse
        variation := demand% Ep.variationBounds fine hf
        hess := (demand% ER.Inp.vreg_hessF.jetStar_patch hf).widen soft_cut
        clear := demand% Ep.clear_readPatch
      }

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
