module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Cargo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Credits
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketResolver
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroBoxCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.OffsetFits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Stores
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Loaded
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLawAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.ThirdPacketResolverShade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstCPAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthBadWedgeHarbor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Foot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroPatchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope.MacroUnlock
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- end internal

/-!
# Off-diagonal cargo installation

We use the variation shade and slots from the packet resolver.
The modified variation supplies a coupling suitable for detachment;
the displaced part is paid by a slot in ordinary band accounting.
See EDrop.1, in particular the modification near slot births.

Assembly:

1. `credits` through `wedgeV 20`: the error incurred on the equation
   is a multiplier (band thanks to `stores` for the nominal Hessian)
   times a CP jet, modulo negligible. A low/high decomposition of
   the multiplier handles the product: low is paid by CP slot,
   high multiplier × CP jet saves a large gain by interpolation.
2. Cargo for variation inputs: a `Profile` criterion and optical
   transfer give deck estimates (through `Shine`, `bright`).
   Together with `Winter` this pays for jets of the modified,
   narrowed field. Frozen data is easier (trivial profile).
3. Multiply with stores for the nominal derivative of row
   coefficients, forming the cargo promised by `manifest`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false

noncomputable section

-- begin internal

section
namespace Tally
open scoped Dominance EvRW Price Tactic.Generic VPrice

open scoped Accelerate

-- room for instances on nested operator spaces

set_option synthInstance.maxSize 512

open Filter Topology Gauge ER

/-! ## Jet bookkeeping -/

/-- Pure metric jet. -/
abbrev jets := (0 : Frozen).input

lemma read (i : IdI) :
    ∃ (w : List (Fin 4)) (L : Ten ℝ →L[ℝ] ℝ),
      w.length ≤ 2 ∧ ∀ h x, jets h x i = L (pds w h x) := by
  cases i with
  | g i => exact ⟨[], .proj i, by simp, fun _ _ => rfl⟩
  | p k i => exact ⟨[k], .proj i, by simp, fun _ _ => rfl⟩
  | q k l i => exact ⟨[k, l], .proj i, by simp, fun _ _ => rfl⟩
  | data i => exact ⟨[], 0, by simp, fun _ x => congrFun (congrFun Frozen.data_zero x) i⟩

section
variable {K : Scale} {d : View K (X 4)} {h : ℋ TenF}

lemma jets_band {n : ℕ} {x b : ℝ} (hh : d.Band n x b h) (hx : 0 ≤ x) :
    d.Band n x (b + 2*x) (jets h) := by
  refine View.Band.pi (a := fun i y => jets h y i) fun i => ?_
  obtain ⟨w, L, hw, e⟩ := read i
  simp_rw [e]
  exact ((hh.pds w).map L).grow (by price only [hx, hw])

lemma jets_null (hh : d.Null h) : d.Null (jets h) := by
  refine View.Null.pi (a := fun i y => jets h y i) fun i => ?_
  obtain ⟨w, L, hw, e⟩ := read i
  simp_rw [e]
  exact (hh.pds w).map L

end

/-! ## Cap splitting and pitch interpolation

If two fields are both small on values by the gain K^(-root z), one copy
of this gain survives in the high norm of their product by interpolation.
Use slope z corresponding to this gain. This slope works through root,
then renew at the testing slope x.
-/

open Ep
local notation "D" => wedgeV 20
local notation "U" => View.all K (X 4)

lemma level : Ev ((20 : ℝ) ∈ levels) := Ev.all ⟨by norm_num, by norm_num⟩
variable [Epoch]

section
variable [Ground]
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Band with a value gain amounting to the cost of `root` derivatives
at cap `z`. -/
structure Faint (x b : ℝ) (f : ℋ (X 4 → E)) : Prop where
  band : (D).Band root x b f
  gain : (D).Bd (b - root*z) f

variable {x b c : ℝ} {f : ℋ (X 4 → E)} {g : ℋ (X 4 → E →L[ℝ] F)}

omit [Ground] in
lemma z_nonneg : 0 ≤ z := (Epoch.tiny_pos _).le

lemma Faint.sym (hf : Faint x b f) {y : ℋ (X 4)} (hy : (D).has y) :
    K.g.Sym root f y (fun _ => K.val ^ z) (K.val ^ (b - root*z)) := by
  refine ((Ground.wedges.wedge_reg level).sym_of_low z_nonneg hf.gain
    (by simpa using hf.band.low) y hy).mono ?_
  change K.g.Dom ((1 : ℝ) * _) _
  simpa using Dom.refl

lemma Faint.apply (hg : Faint x c g) (hf : Faint x b f) :
    (D).Band root x (c+b-root*z) (fun y => g y (f y)) := by
  apply (Ground.wedges.wedge_reg level).renew (hf.band.apply hg.band).cap
  refine View.Low.intro (fun y hy => ((hg.sym hy).bilinear (hf.sym hy) (.id ..)).uc)
    (fun w hw y hy => ?_)
  have h := ((hg.sym hy).bilinear (hf.sym hy) (.id ..)).bound w (by exact_mod_cast hw)
  change K.g.Dom _ ((1 : ℝ) * _)
  simp only [List.map_const', List.prod_replicate] at h
  exact h.trans (by dominance only [hw, z_nonneg])

omit [Ground] in
lemma shrink : (D).Sub (U) := fun _ _ => ⟨trivial, .refl⟩

lemma split [CompleteSpace E] (hf : (D).Band root x b f) (hx : z ≤ x) :
    ∃ L : ℋ (X 4 → E), (U).Band 0 z b L ∧ Faint x b (f-L) := by
  let h : ℋ ℝ := K.val ^ (-z)
  have hp : Ev (0 < h) := Ev.all (Real.rpow_pos_of_pos K.pos _)
  have hm : K.Mag (-z) h := K.pow_mag _
  have ext := hf.low.ck_extend (Ground.wedges.wedge_safe level) wedge_access
  have L := ext.blur_band K.blurry_back hp hm.lo View.all_access
  refine ⟨_, L.lower root.zero_le, hf.sub ((L.widen hx).restrict shrink), ?_⟩
  have r := ext.blur_error K.blurry_back hp z_nonneg hm.bd View.all_access root.zero_le
  simp only [Nat.cast_zero, sub_zero] at r
  have s := hf.low.ck_extend_error (a := b-root*z) (Ground.wedges.wedge_safe level)
    wedge_self_access (fun _ hx => hx)
  exact (((r.restrict shrink).add (s.lower root.zero_le)).neg.congr (by
    evt []; funext; simp)).bd

end

/-! ### Restoring a multiplier times a CP jet -/

section
variable [Packet.IsChorale] {cp : ℋ TenF}
variable {x i : ℝ}

lemma faint_cp [Ladder] (h : Packet.CPDisp (slotWeight 0 0.02) cp) (hx : eps0 ≤ x) :
    Faint x 1 (jets cp) := by
  have small : Source.m rates - 1 ≤ Source.m rates := by price
  exact ⟨(jets_band (h.band_all small) (by price)).weaken shrink
    (by omega) (by price) (by price),
    ((jets_band (h.deep_all small) (by price)).weaken shrink
      (le_refl _) (by rfl) (by price)).bd⟩

abbrev Operator := Inp ℝ →L[ℝ] Ten ℝ

lemma slot_cp (h : Packet.CPDisp (slotWeight 0 0.02) cp) {L : ℋ (X 4 → Operator)}
    (hl : (U).Band 0 z i L) :
    Slot 0 (0.02+i+2*p) (fun y => L y (jets cp y)) := by
  have e [Cur] : (fun y => L y (jets cp y)) =
      ∑ j, (fun y => L y (Pi.single j (jets cp y j))) := by
    funext y; rw [Finset.sum_apply, ← map_sum, Finset.univ_sum_single]
  rw [funext @e]
  refine seq_sum_induction (Slot _ _) Packet.CPField.add Packet.CPField.zero (fun j _ => ?_)
  obtain ⟨w, M, hw, r⟩ := read j
  simp_rw [r]
  let B : Ten ℝ →L[ℝ] Inp ℝ :=
    (ContinuousLinearMap.single ℝ (fun _ => ℝ) j).comp M
  have cut := hl.map ((ContinuousLinearMap.compL ℝ _ _ _).flip B)
  exact (h.pds_clm cut w hw :)

variable [Ground] [Ladder]

lemma restore_cp (h : Packet.CPDisp (slotWeight 0 0.02) cp) (hx : eps0 ≤ x) (hx' : x ≤ 2)
    {M : ℋ (X 4 → Operator)} (hm : (D).Band root x (0.01+(i+2*x)) M) :
    ∃ F : ℋ TenF, Slot 0 (i+1+100*x) F ∧
      (D).Band root x (i-30*theta) ((fun y => M y (jets cp y)) - F) := by
  obtain ⟨L, l, e⟩ := split hm (by price)
  exact ⟨_, Packet.CPField.grow (slot_cp h l) (by price),
    (e.apply (faint_cp h hx)).grow (by price)⟩

end

/-! ## Credits -/

abbrev Coeff := Wave.Coeff Shape.red.Idx

def multiplier [Cur] (u : TenF) (y : X 4) : Operator :=
  (jetStar y).hessF.flip (jets u y)

section

/-- If we use the cleaned, narrowed jet instead, the difference is exactly
a multiplier times the jet difference (the settings are unchanged). -/
lemma fee_eq [Cur] (q : XState) (f : Trip Coeff) (u b : TenF) (y : X 4)
    (hf : f .act y = fderiv ℝ Inp.eCoeff (jetStar y)
      ((K.val ^ (-0.1 : ℝ)) • (varFreeze q.h q.M).input b y))
    (ht : Temporal (unpack (gStar y))) (hu : CAt 2 u y) :
    fee q (coupler f) u y = multiplier u y
      ((varFreeze q.h q.M).input q.h y - (varFreeze q.h q.M).input b y) := by
  rw [map_sub]
  change multiplier u y _ +
    (K.val ^ (0.5 : ℝ)) • (K.val ^ (-0.4 : ℝ) • f .act y).acc u y = _
  rw [hf, ← map_smul]
  rw [sub_eq_add_neg]
  congr 1
  have he (k : Inp ℝ) :
      ((fderiv ℝ Inp.eCoeff (jetStar y)) k).acc u y = -multiplier u y k :=
    (neg_neg _).symm.trans (congrArg Neg.neg (Inp.hessF_eq_acc (j := jetStar y) ht k hu).symm)
  rw [he, map_smul, map_smul, smul_neg, smul_smul, smul_smul,
    ← Real.rpow_add K.pos, ← Real.rpow_add K.pos]
  norm_num

variable [Ground] [Ladder] [Packet.IsChorale]

/-- Restore the fee induced by a change of field from `q.h` to `n`,
given the decomposition into CP difference from some `b` and
negligible difference between `n` and `b`. -/
lemma credits {q : ℋ XState} {f : ℋ (Trip Coeff)} {b n : ℋ TenF}
    (ht : Ev (∀ y, Temporal (unpack (gStar y))))
    (smooth : ∀ y : ℋ (X 4), (D).has y → Ev (CAt 2 n y))
    (hc : Packet.CPDisp (slotWeight 0 0.02) (q.h-b))
    (hn : (D).Null (n-b))
    (he : ∀ y : ℋ (X 4), (D).has y →
      Ev (f .act =ᶠ[𝓝 y] fun v => fderiv ℝ Inp.eCoeff (jetStar v)
        ((K.val ^ (-0.1 : ℝ)) • (varFreeze q.h q.M).input n v)))
    (hj : (D).Band root (4*p) 0.01 (fun y => (jetStar y).hessF)) :
    Credits q (coupler f) where
  restore {x i u} hx hx' hu := by
    let M : ℋ (X 4 → Operator) := multiplier u
    let flipOp := ContinuousLinearMap.flipₗᵢ ℝ (Inp ℝ) (Inp ℝ) (Ten ℝ)
    have hm : (D).Band root x (0.01+(i+2*x)) M :=
      (hj.widen (by price)).bilin (jets_band hu (by price))
        flipOp.toLinearIsometry.toContinuousLinearMap .left
    obtain ⟨F, s, r⟩ := restore_cp hc hx hx' hm
    have er : (D).Null (fun y => M y (jets (n-b) y)) :=
      (jets_null hn).bilin hm.cap (ContinuousLinearMap.id ℝ Operator).flip .right
    refine ⟨F, s, (r.sub er.band).germ (fun y hy => ?_)⟩
    -- Exact germ: `fee` is multiplier × (jet(cp) − jet(n-b)).
    evt [ht, smooth y hy, hc.ucat y 2 le_top, hn.uc y hy 2 le_top,
      hu.uc y hy 2 le_top, he y hy] with t n₂ c nt u2 fe
    filter_upwards [n₂.ev_nat, c.ev_nat, nt.ev_nat, u2.ev_nat, fe]
      with v nv cv tv uv fv
    have j (s : Frozen) :
        s.input q.h v - s.input n v = jets (q.h-b) v - jets (n-b) v := by
      have bv : CAt 2 b v := by simpa using! nv.sub tv
      simpa only [add_sub_add_left_eq_sub, add_sub_cancel] using
        congrArg₂ (· - ·) (s.input_add bv cv) (s.input_add bv tv)
    rw [Pi.sub_apply, Pi.sub_apply, fee_eq q f u n v fv (t v) uv, j, map_sub]
    exact sub_right_comm ..

end

/-! ## Macro cover on lit points -/
local notation "R" => Region.interior

class Lighting : Prop where
  atlas : ∀ δ : ℋ ℝ, Margin δ → ∃ S, Scope R δ S
  clear : ∀ δ : ℋ ℝ, Margin δ → ∀ x : ℋ (X 4), Ev ((R).safeAt δ x) →
    Ev (StableAttractors.Away (R).rulings (shutter ^ (0.8 : ℝ)) x) → Fill.ClearSky R x

omit [Epoch] in
lemma lamps : Usually Lighting := by
  generic e =>
    exact ⟨(demand% exists_scope) _, (demand% Fill.clearSky) _⟩

variable {x : ℋ (X 4)}

lemma edge [Lighting] (h : AwayLit x) {y : ℋ (X 4)} (e : K.Negl (y-x)) :
    Ev (y ∉ album.zone (uTubeOn tuned)) := by
  obtain ⟨δ, m, s⟩ := h.lit
  exact ((Lighting.clear _ m _ s h.away).unseen y e).mono fun t bad => t ⟨trivial, bad⟩

/-- Macro-deck coverage near a ruling even with the thickened
`shutter^0.8` test. -/
lemma cover [Lighting] (h : Lit x) (hn : ¬ AwayLit x) :
    ∃ δ S d, Margin δ ∧ Deck.Stage R δ S false d ∧ Ev (x ∈ d.act.patch) := by
  have bad := Ev.not_iff.mpr fun e => hn ⟨h, e⟩
  obtain ⟨δ, m, s⟩ := h
  obtain ⟨S, f⟩ := Lighting.atlas _ m
  obtain ⟨A, g⟩ := f.forecast.atlas
  simp only [StableAttractors.Away] at bad; push Not at bad
  obtain ⟨l, hl, t, ht, r⟩ : ∃ l : ℋ Ruling, Ev (l ∈ (R).rulings) ∧
      ∃ t : ℋ ℝ, Ev (t ∈ l.times) ∧ Ev (dist x (l.pt t) < shutter^(0.8 : ℝ)) :=
    by simpa only [Ev.exists_iff, Ev.and_iff] using bad
  have a : Ev ((R).safeAt (0.5*δ) (l.pt t)) := by
    have b : Ev (shutter^(0.8 : ℝ) ≤ δ/2) := by
      have p : Ev (0 < δ) := m.1.mono fun a => a.1
      dominance only [shutter_mag, toll_pos, Ev.all shutter_pos, m.2, p]
    evt [b, s, r]
    exact fun y hy => s (by rw [Metric.mem_closedBall] at hy ⊢; vprice only [hy, b, r])
  let d : ℋ Deck := A.cross l t
  have k : Situated R δ S l t d := g.cross l t hl ht a
  have ticket : Ticket d := .inl ⟨_, _, m, k.stage⟩
  have z : Ev (0 ∈ d.dom) :=
    k.stage.room.mono fun sub => sub (Metric.mem_closedBall_self (inv_nonneg.mpr S.pos.le))
  have b := (k.tracks 0 (ticket.host z) (Ev.all ⟨rfl, rfl⟩)).1
  simp only [Pi.zero_apply, zero_add] at b
  have b' : Ev (dist (d.host.y 0) (l.pt t) + shutter^(0.8 : ℝ) ≤ S.val⁻¹) := by
    simp only [dist_eq_norm]
    dominance only [shutter_mag, toll_pos, Ev.all shutter_pos, b, f.forecast.sub, Ev.all S.pos]
  refine ⟨_, _, _, m, k.stage, ?_⟩
  evt [k.stage.cover, r, b'] with c r b'
  exact (c (by rw [Metric.mem_closedBall]; vprice only [r, b'])).2

/-! ### A criterion for the coat

Use on fields and up to their second derivatives. Precisely:
* start with a smooth host, slow at lit points
* smooth actual, equal away there
* deck estimates with a gain
Then all coat estimates follow also for two derivatives if there is
room in the gain.
-/

open Opt
open Opt.Mild (loss)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Shine (b : ℝ) (f : ℋ (Trip E)) : Prop where
  smooth {x : ℋ (X 4)} : Seen x → Ev (CAt ⊤ (f .host) x)
  slow {x : ℋ (X 4)} : Lit x → K.g.Sym ⊤ (f .host) x (fun _ => loss) (K.val ^ b)
  lit {x : ℋ (X 4)} : Lit x → Ev (CAt ⊤ (f .act) x)
  away {x : ℋ (X 4)} : AwayLit x → Ev (f .act =ᶠ[𝓝 x] f .host)
  deck : Decked f (K.val ^ b)

variable {f : ℋ (Trip E)}

lemma Shine.shift [Ladder] (h : Shine (-0.06) f) {w : List (Fin 4)} (hw : w.length ≤ 2) :
    Shine (-0.05) (fun i => pds w (f i)) where
  smooth hx := (h.smooth hx).mono fun a => a.pds w le_top
  lit hx := (h.lit hx).mono fun a => a.pds w le_top
  away hx := (h.away hx).mono fun a => (eventually_eventually_nhds.mpr a).mono fun _ => pds_congr w
  deck := (h.deck.shift hw).mono (by dominance only [price_mag])
  slow hx := ((h.slow hx).pds w le_top).mono (by
    simp only [loss, List.map_const', List.prod_replicate]
    dominance only [hw, (R).soft_pos, soft_hi])

lemma Shine.actual [Lighting] [Ladder] {b : ℝ} (h : Shine b f) (hx : Lit x) :
    K.Sym coarse b (f .act) x := by
  by_cases e : AwayLit x
  · exact ((h.slow hx).cost fun _ => loss_coarse).congr (h.away e)
  obtain ⟨δ, S, d, m, g, u⟩ := cover hx e
  have t : Ticket d := .inl ⟨_, _, m, g⟩
  have v := t.valid.mono fun a => a.act
  have j : K.Wander coarse (-coarse) d.act.inv x := by
    refine Sym.kwander ?_ (UCAt.of_ev ?_)
    · simpa only [neg_add_cancel] using (g.inv_act u).sym
    · evt [v, u]; exact v.smooth_inv _ u
  have r : Ev (d.act.inv x ∈ d.dom) := by evt [v, u]; exact (v.land u).1
  refine ((t.env (h.deck _ t).env r).comp (j.fits fun _ => by dominance only)).congr ?_
  evt [v, u]
  exact Eventually.mono (v.open_patch.mem_nhds u) fun _ hz => congrArg _ (v.land hz).2.symm

lemma steady {b : ℝ} {g : ℋ (X 4 → E)} (hb : b < 0)
    (h : K.g.Sym ⊤ g x (fun _ => loss) (K.val ^ b))
    (u : Ev (CAt ⊤ g x)) :
    Steady g x := ⟨by dominance only [hb, h.val], u, h.mono (by dominance only [hb])⟩

lemma Shine.coat [Lighting] [Ladder] [Ground] {b : ℝ} (h : Shine b f) (hb : b < 0) :
    Coat 0 f where
  lit _ hx := ⟨⟨h.smooth (.inl hx), (h.slow hx).mono (by dominance only [hb])⟩,
    h.lit hx, (h.actual hx).kmono hb.le⟩
  off _ hx := (h.away hx).mono fun a => a.self_of_nhds
  pair := h.deck.mono (by dominance only [hb])
  warm d hd y hy := by
    have t : Ticket d := .inr hd
    refine steady hb ((h.deck _ t).slow y hy) ?_
    evt [h.smooth (t.seen hy).1, t.valid, t.host hy] with a v hy
    exact a.chain (v.host.smooth_y _ hy)

/-! ## Moving to and from the front profile

Only flat box costs needed towards comoving (so the profile cap fits).
Returning, we need only moderation on nonempty jets.
Two uses:
* Given a pure field in a band with cap exponent zero, form
  a profile (`pure_profile`) so `transfer` gives paired estimates.
* Given a profile, narrow its host at seen points; for that, need
  moderation in plain coordinates (`host_seen`). Then we can
  transfer the deck estimates through narrowing too (`bright`).
-/

open Wedge Cyl

section
variable {q : ℋ (X 4)}
local notation "L" => drum 58

lemma cap_ri [Ladder] : K.g.Dom (RI^2) profileCap := by
  unfold RI σI profileCap
  dominance

lemma cap_loss [Ladder] : K.g.Dom profileCap loss := by
  unfold loss Region.soft Region.mesh Region.base profileCap
  simp only
  dominance

variable [Ground]

structure Front (q : ℋ (X 4)) : Prop where
  neck : Neck q
  pos : Ev (0 < dep q)
  bottom : ¬K.Negl (dep q)

lemma front (h : Profile.front q) : Front q := by
  have d : Ev (H.val ^ (-Epoch.big 47_120_000) ≤ dep q) := h.2.mono fun a => a.2.1
  have n : ¬ K.Lo 0 ‖rel q‖ := h.1
  exact ⟨Neck.of_small (by dominance only [n]), by dominance only [d], by dominance only [d]⟩

namespace Front

variable (h : Front q)
include h

lemma eq_dep : Ev (depth rates ((L).offset q) (q 0) = dep q) := by
  evt [h.pos] with d
  rw [Wedge.depth, Drum.offset, sub_sub_cancel]
  change Real.exp (rates.κ * (Real.log (dep q) / rates.κ)) = dep q
  rw [mul_div_cancel₀ _ Ground.good.pos.ne', Real.exp_log d]

lemma size : K.g.Dom (dep q) 1 := by
  dominance only [h.neck.small_dep, small_tail]

lemma rel_bd (i : Fin 3) : K.g.Dom (q i.succ - focus i) 1 :=
  (show K.g.Dom (rel q) 1 by
    dominance only [(show ordinary.Dom _ _ from h.neck), small_tail]).clm (.proj i)

lemma cost (i : Fin 4) :
    K.g.Dom profileCap (Profile.cost q i) ∧ K.Modt (Profile.cost q i) := by
  have p : K.Modt profileCap := by unfold profileCap; dominance
  induction i using Fin.cases with
  | zero => exact ⟨.refl, p⟩
  | succ i =>
    induction i using Fin.cases with
    | zero => exact ⟨.refl, p⟩
    | succ i =>
      constructor
      · change K.g.Dom profileCap (profileCap / dep q ^ (1/2 - αs rates i))
        dominance only [h.pos, h.size, (wts i).2]
      · change K.Modt (profileCap / dep q ^ (1/2 - αs rates i))
        dominance only [h.pos, h.bottom, p, (wts i).2]

lemma depth_bd : K.g.Dom (depth rates ((L).offset q) (q 0)) 1 := by
  dominance only [h.eq_dep, h.size]

omit h in
lemma weights_bd (i : Fin 3) : wt rates i ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioc_subset_Icc_self (wts.wt_mem i)

lemma unbox_mild :
    Reverb.Mild K (uncom focus rates ((L).offset q)) q := by
  apply Reverb.mild_drift (s := 1) (c := fun _ => (dep q)⁻¹) _
    (by dominance only) (fun _ => by dominance only [h.bottom])
  have hd : K.g.Dom (1 : ℋ ℝ) (dep q)⁻¹ := by dominance only [h.size, h.pos]
  exact (uncom_fits_flat weights_bd h.rel_bd h.depth_bd hd hd
    (fun _ => by dominance only [h.eq_dep, h.pos])).drift_one

lemma boxed {g : ℋ (X 4 → E)} {s : ℋ ℝ}
    (a : K.g.Sym ⊤ g q (fun _ => profileCap) s) :
    K.g.Sym ⊤ (g ∘ (L).boxMap q) ((L).boxPt q) (Profile.cost q) s := by
  have e : Ev (q = (L).boxMap q ((L).boxPt q)) := Ev.all (com_uncom ..).symm
  have pc : K.g.Dom (1 : ℋ ℝ) profileCap :=
    by unfold profileCap; dominance only [Epoch.tiny_pos 71_000_000]
  evrw [e] at a
  apply a.comp
  exact (com_fits_flat weights_bd h.rel_bd h.depth_bd pc).cost_left fun i => (h.cost i).1

lemma restore {g : ℋ (X 4 → E)} {s : ℋ ℝ} (hs : K.Modt s)
    (a : K.g.Sym ⊤ (g ∘ (L).boxMap q) ((L).boxPt q) (Profile.cost q) s) :
    Reverb.Mild K g q := by
  have m := Reverb.mild_drift a.drift hs (fun i => (h.cost i).2)
  change Reverb.Mild K _ (uncom (L).o (L).b ((L).offset q) q) at m
  have b := m.comp h.unbox_mild
  simpa only [Drum.boxMap, Function.comp_def, com_uncom] using b

end Front
end

/-! ### Pure profile and cargo for settings -/

section
variable [Ground] [Ladder] {g : ℋ (X 4 → E)} {b : ℝ}
  (h : (U).Band 0 0 b g)
include h

lemma pure_profile : Profile (K.val ^ b) g g := by
  have c (q : ℋ (X 4)) : K.g.Sym ⊤ (g ∘ chart) q (fun _ => profileCap) (K.val ^ b) := by
    refine ((h.all_sym le_rfl _).cost (c' := fun _ => profileCap) ?_).comp
      ((pulse_raw q).fits cap_ri)
    intro; dominance only [cap_ri, ri_lo]
  exact ⟨fun q _ => c q, fun q f => (front f).boxed (c q),
    -- zero discrepancy: choose zero readout
    fun _ _ => Ev.all (fun _ => rfl),
    fun _ _ => ⟨⟨0, 0⟩, fun _ _ _ => ⟨Ev.all ((sub_self _).trans (add_zero _).symm),
      Ev.all (fun _ => rfl), Ev.all (fun _ => ⟨rfl, fun _ => rfl⟩), .zero, fun _ _ => .zero⟩⟩⟩

lemma pure_cargo [Lighting] (hb : b < 0) (smooth : Ev (COn ⊤ g Set.univ)) :
    Cargo 0 (fun _ => g) := by
  have sm (x : ℋ (X 4)) := smooth.mono (fun a => a x trivial)
  have sl (x : ℋ (X 4)) : K.g.Sym ⊤ g x (fun _ => loss) (K.val ^ b) :=
    (h.all_sym le_rfl _).cost fun _ => by simpa using one_loss
  have sh : Shine b (fun _ => g) :=
    ⟨fun _ => sm _, fun _ => sl _, fun _ => sm _, fun _ => Ev.all .rfl,
      fun _ t => (transfer t.transfer_id E _ _ _ (pure_profile h)).1⟩
  refine ⟨⟨fun _ _ => steady hb (sl _) (sm _), fun _ _ _ => Ev.all rfl,
    fun _ _ => ?_, fun _ _ _ => ?_⟩, sh.coat hb, fun _ _ => sm _, ?_⟩
  · simp only [sub_self]
    exact .zero
  · simp only [sub_self]
    exact .zero
  · exact (h.trade root).weaken (fun _ _ => ⟨trivial, .refl⟩) le_rfl
      (by price) (by price)

end

/-! ## Narrowing on seen points -/

omit [Epoch] in
lemma bigLevels : Level 58 ∧ Level 57 ∧ Level 50 :=
  by unfold Level; norm_num

section
variable [Ground]

lemma bulk (h : Lit x) : Profile.bulk (chartInv x) := ⟨h.drum, h.wide⟩

lemma sees [Ladder] (h : Seen x) : Profile.sees x := by
  rcases h with l | ⟨w, f⟩
  · exact .inl (bulk l)
  obtain ⟨y, g, r⟩ := f.seen
  have below := g.raw.below (r.mono (fun b => (abs_le.mp b).2)) (show (0.51 : ℝ)<0.52 by norm_num)
  have u := g.raw.neck.wedge_drum below.1 bigLevels.1 (by norm_num)
  by_cases e : K.Lo 0 ‖rel (chartInv x)‖
  · exact .inl ⟨u, e⟩
  · exact .inr ⟨e, u.and f.front⟩

lemma move_seen (h : Seen x) {y : ℋ (X 4)} (e : K.Negl (x-y)) :
    Seen y := by
  rcases h with l | ⟨w, f⟩
  · exact .inl (l.close e)
  · exact .inr ⟨w, f.move e⟩

lemma wsub {m n : ℝ} (hm : Level m) (hn : Level n) (le : m ≤ n) :
    (wedgeV m).Sub (wedgeV n) :=
  Ground.wedges.wedge_mono (.all hm.mem) (.all hn.mem) (.all le)

lemma in58 (h : Seen x) : Ev (x ∈ wedge 58) := by
  rcases h with l | ⟨w, f⟩
  · exact l.wedge
  · exact (wsub bigLevels.2.1 bigLevels.1 (by norm_num) _ f.wedge).1

lemma raw_eq (h : ℋ TenF) : Ev (((h ∘ chart) ∘ chartInv) = h) := by
  obtain ⟨_, g⟩ := Ground.wedges.geom
  evt [g]; exact funext fun y => congrArg _ (g.right y)

variable [Ladder] {g : ℋ (Trip (Ten ℝ))}
  (p : Profile (K.val ^ (0.02 : ℝ)) (g .host) (g .act))
include p

lemma host_seen (h : Seen x) :
    Reverb.Mild K (g .host) x := by
  have c : Reverb.Mild K (g .host ∘ chart) (chartInv x) := by
    rcases sees h with e | e
    · exact Reverb.mild_drift (p.host_bulk _ e).drift (by dominance only)
        (fun _ => by unfold profileCap; dominance only)
    · exact (front e).restore (by dominance only) (p.host_front _ e)
  evrw [← raw_eq (g .host)]
  exact c.comp (pulse_raw_inv _).mild

lemma host_narrow (h : Seen x) :
    Ev (CAt ⊤ (narrow (g .host)) x) ∧ Reverb K (g .host) x (narrow (g .host)) x :=
  narrow_at fun _ e => host_seen p (move_seen h (by simpa using e.neg))

lemma host_lit (h : Lit x) :
    K.g.Sym ⊤ (narrow (g .host)) x (fun _ => loss) (K.val ^ (0.02 : ℝ)) := by
  refine (host_narrow p (.inl h)).2.sym ?_ (by dominance only)
    (fun _ => by dominance only [one_loss])
  evrw [← raw_eq (g .host)]
  exact ((p.host_bulk _ (bulk h)).cost fun _ => cap_loss).comp
    ((pulse_raw_inv _).fits loss_cost)

lemma bright [Lighting]
    (a : ∀ y : ℋ (X 4), Ev (y ∈ wedge 58) →
      Ev (CAt ⊤ (narrow (g .act)) y) ∧ Reverb K (g .act) y (narrow (g .act)) y) :
    Shine 0.02 (fun i => narrow (g i)) where
  smooth h := (host_narrow p h).1
  slow h := host_lit p h
  lit h := (a _ h.wedge).1
  away h := narrow_stencil (by
    intro y e
    evt [p.off y (.inl (bulk (h.lit.close (by simpa using e.neg)))), edge h e] with b u
    exact b u)
  deck d t := by
    obtain ⟨pair, out⟩ := transfer t.transfer_id _ _ _ _ p
    refine t.restore _ _ _ _ (by dominance only)
      (fun _ h => (host_narrow p h).2) (fun _ h => (a _ (in58 h)).2) pair ?_
    refine Ev.forall_iff.mpr (fun y => Ev.imp_iff.mpr fun hy => Ev.imp_iff.mpr fun r => ?_)
    have germ := narrow_stencil (fun z => out y z (hy.and r))
    evt [germ, t.valid, hy, r] with e v h r
    rw [(v.off _ h r).1]
    exact e.self_of_nhds

end

/-! ## The variation cargo -/

local notation "discount" => K.val ^ (-0.1 : ℝ)

lemma Shine.discounted (h : Shine 0.02 f) :
    Shine (-0.06) (fun i => discount • f i) where
  smooth hx := (h.smooth hx).mono fun a => a.const_smul _
  lit hx := (h.lit hx).mono fun a => a.const_smul _
  away hx := (h.away hx).mono fun a => a.mono fun _ => congrArg (discount • ·)
  slow hx := ((Sym.const Dom.refl).smul (h.slow hx)).mono (by dominance only)
  deck d t := pair_mono (pair_bilin (pair_const Dom.refl) (h.deck _ t) (.lsmul ℝ ℝ))
    (by dominance only)

section
variable [Ladder] [Ground] [Lighting]

lemma bright_cargo
    (h : Shine 0.02 f)
    (hw : Winter (fun i => discount • f i))
    (hb : (wedgeV 58).Band root (2*p) 0.02 (f .act))
    (hs : ∀ x : ℋ (X 4), Ev (x ∈ wedge 58) → Ev (CAt ⊤ (f .act) x))
    {w : List (Fin 4)} (len : w.length ≤ 2) :
    Cargo 0 (fun i => discount • pds w (f i)) := by
  simp only [← pds_const_real_smul]
  have sub := wsub bigLevels.2.2 bigLevels.1 (by norm_num)
  refine ⟨hw.cold len, (h.discounted.shift len).coat (by norm_num),
    fun x hx => (hs x (sub _ hx).1).mono fun a => CAt.pds (a.const_smul _) w le_top, ?_⟩
  exact ((hb.const_smul (K.pow_mag _).bd).pds w).weaken sub le_rfl (by price) (by price)

lemma settings_cargo {q : ℋ XState} (hq : (I.wedS 50 0).Band root (2*p) 0.011 q)
    (v : VariationBounds 0.01) :
    Cargo 0 (fun _ => discount • (varFreeze q.h q.M).data) := by
  have sub := Ground.wedges.wed_mono (γ := 0) level (.all bigLevels.2.2.mem)
    (.all (by norm_num))
  have weight : Weight 0 := ⟨.all le_rfl, 0, .all le_rfl⟩
  have t := (v.settings weight ((hq.h.restrict sub).low.lower (by price)) hq.M).1
  have eq : globalV 0 = U := by simp [globalV, View.growth, View.weigh, View.all]
  rw [eq] at t
  apply pure_cargo (t.const_smul (K.pow_mag _).bd) (by norm_num)
  evt [v.exact] with h
  obtain ⟨a, b⟩ := h.smooth q.h q.M
  intro x u
  exact (Frozen.data_cAt (s := varFreeze q.h q.M) (a x u) contDiffAt_const (b x u)).const_smul _

omit [Lighting] in
lemma input_cargo {g : ℋ (Trip (Ten ℝ))} {s : ℋ Frozen}
    (hg : ∀ w : List (Fin 4), w.length ≤ 2 →
      Cargo 0 (fun i => discount • pds w (g i)))
    (hs : Cargo 0 (fun _ => discount • s.data)) :
    Cargo 0 (fun i => discount • s.input (g i)) := by
  refine Cargo.pi _ ?_
  rintro (i | ⟨k, i⟩ | ⟨k, l, i⟩ | i)
  · exact (hg [] (by simp)).clm (.proj i)
  · exact (hg [k] (by simp)).clm (.proj i)
  · exact (hg [k, l] (by simp)).clm (.proj i)
  · exact hs.clm (.proj i)

lemma shade_cargo {q : ℋ XState}
    (hq : Resolver.HasShade 0.02 q) (s : ℋ Frozen)
    (hs : Cargo 0 (fun _ => discount • s.data)) :
    ∃ (b : ℋ TenF) (n : ℋ (Trip (Ten ℝ))),
      Packet.CPDisp (slotWeight 0 0.02) (q.h-b) ∧
      (D).Null (n .act - b) ∧
      (∀ x : ℋ (X 4), (D).has x → Ev (CAt 2 (n .act) x)) ∧
      Cargo 0 (fun i => discount • s.input (n i)) := by
  obtain ⟨b, B, t, cp, h, band, pr⟩ := hq
  let g : ℋ (Trip (Ten ℝ)) := fun
    | .act => b
    | .reg => B
    | .host => t
  have sub := Ground.wedges.wedge_mono level (.all bigLevels.1.mem) (.all (by norm_num))
  obtain ⟨hw, a, hb, z⟩ := winter_narrow (g := g) h band
  exact ⟨b, fun i => narrow (g i), cp, z.restrict sub,
    fun _ hx => (a _ (sub _ hx).1).1.mono fun u => u.lower le_top,
    input_cargo (fun _ len =>
      bright_cargo (bright pr a) hw hb (fun _ hx => (a _ hx).1) len) hs⟩

end

/-! ## Compilation -/

omit [Epoch] in
theorem main : Usually (∀ q : ℋ XState, Resolver.Clean q →
    ∃ f : ℋ (Trip Coeff), Cargo 0.05 f ∧ Credits q (coupler f)) := by
  generic e =>
    have : Ladder := demand% ladder
    have : Ground := demand% ground
    have : Lighting := demand% lamps
    have : Packet.IsChorale := demand% Packet.isChorale
    obtain ⟨d, cargo, he⟩ := demand% stores (by norm_num : (0 : ℝ)<0.05) Inp.vreg_eCoeff.fderiv
    obtain ⟨j, jc, je⟩ := demand% stores (by norm_num : (0 : ℝ)<0.01) Inp.vreg_hessF
    intro q hq
    have r := demand% resolver
    obtain ⟨b, n, cp, z, sm, c⟩ := shade_cargo
      ((demand% Resolver.clean_shade) q hq) _ (settings_cargo (r.band (r.first_of_clean hq))
        (demand% variationBounds 0.01 (by norm_num)))
    have product := cargo.bilin c (.id ℝ (Inp ℝ →L[ℝ] Coeff))
    rw [add_zero] at product
    have sub := Ground.wedges.wedge_mono level (.all bigLevels.2.2.mem) (.all (by norm_num))
    refine ⟨_, product, credits (demand% Fill.nominal).actual.temporal sm cp z ?_ ?_⟩
    · intro y hy
      evt [he, (sub _ hy).1] with e y50
      exact (e y y50).mono fun _ hv => congrArg (fun L : Inp ℝ →L[ℝ] Coeff => L _) hv
    · refine (jc.band.restrict sub).germ fun y hy => ?_
      evt [je, (sub _ hy).1] with e y50
      exact e y y50

end Tally
end

-- end internal

open Ep

/-- For a clean response, cargo and restoration credits for a
modified off-diagonal coefficient. -/
public theorem manifest : Usually (∀ q : ℋ XState, Resolver.Clean q →
    ∃ f : ℋ (Trip (Wave.Coeff Shape.red.Idx)), Cargo 0.05 f ∧ Credits q (coupler f)) := /-impl-/
  Tally.main

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
