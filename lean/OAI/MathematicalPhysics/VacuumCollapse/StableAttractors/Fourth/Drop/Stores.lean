module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Cargo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketNomClip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Weather -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.VReg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneTuned -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.SlotLink -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketNomClipAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality

-- internal

/-!
# Seasons of the EDrop cargo installations

Metric through the regular extension, raw or post-narrowing;
similar for the cleaned field.

* Through a neck where the alignment has room: make the regular
  version smooth. Transfer the deep gain after composing with
  the wide event; depth there is comparable to central depth.
* Metric case: for exact agreement we must use the true narrowing
  stencil (including true fill), in the portion away from the very
  axis (“not flat”). At flat points only need negligible agreement.
* Result: `Winter` (cold bounds through two cylinder derivatives)
  in both cases; and in the metric case also reserve.

Then load the cargo for nominal metric-jet expressions.

* With a fixed positive bill (outside ‘usually’), the base slots
  are cargo. Include feedback as a negligible field (negligible
  even on deck charts).
* Two denominators: on lit events can forward-evaluate cheaply by
  smooth composition on a compact set. On decks the reciprocal
  is graded (`Grade`, relying on the optical box construction).
* Thus regular jet estimates follow with an arbitrarily small
  positive bill, using smooth composition or cargo algebra according
  to the region. Band estimates already available from EEngine
  toolkit.
* Application to diagonal coefficients: all three colors at once,
  erase feedback. With the vacuum estimate on mild sectors,
  conclude keel installation.

Outputs:
* `winter_narrow` and `stores` for `Manifest`.
* Existence statements (`Season.ground`, `Season.loaded`, reexported
  by file `Loaded`) for the detacher.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false

noncomputable section

open scoped Dominance Price Tactic.Generic

open scoped Accelerate
set_option synthInstance.maxSize 512

open Ep ER Filter Topology Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

public lemma Season.ground : Usually Ground := /-impl-/ by
  generic e =>
    exact ⟨demand% wedges, (demand% uncutBook) _ (Ev.all tuned_norm), demand% rates_good⟩

/-! ## Helpers -/

section
variable [Epoch] {f : ℋ TenF} {x : ℋ (X 4)}

/-- Narrow near monads of moderate derivatives. -/
public lemma narrow_at (h : ∀ y : ℋ (X 4), K.Negl (y-x) → Reverb.Mild K f y) :
    Ev (CAt ⊤ (narrow f) x) ∧ Reverb K f x (narrow f) x := /-impl-/ by
  have s := narrow_smooth fun y e => ((h y e).uc 1 le_top).mono fun a => a.continuousAt
  have g := h x .refl
  refine ⟨s, g.uc, fun n _ => s.mono (fun h => h.lower le_top), fun w => ?_, g.modt⟩
  refine (narrow_negl w fun y e => ⟨?_, fun i => (h y e).modt _ (by simp)⟩).symm
  exact (h y e).uc (w.length+1) le_top

/-- For exact agreements through narrowing. -/
public lemma narrow_stencil {g : ℋ TenF} (h : ∀ y : ℋ (X 4), K.Negl (y-x) → Ev (f y = g y)) :
    Ev (narrow f =ᶠ[𝓝 x] narrow g) := /-impl-/ by
  have t : Ev (∀ y ∈ Metric.ball x glossRad, f y = g y) := by
    refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => h y ?_
    simp only [Metric.mem_ball, dist_eq_norm] at hy
    dominance only [hy, glossRad_negl]
  exact t.mono fun a => narrow_local a
end

/-! ## Cold bounds from raw extensions -/

section

variable [Epoch]

/-- Cold bounds through two cylinder derivatives. -/
public structure Winter (f : ℋ (Trip E)) : Prop where
  cold {u : List (Fin 4)} : u.length ≤ 2 → Cold (fun i => pds u (f i))

-- begin internal

namespace Season

variable {x y : ℋ (X 4)}

/-! ### From the large wedge to the splice domain -/

section
omit [Epoch]
lemma fifty : Level 50 := ⟨by norm_num, by norm_num⟩
lemma fiftyEight : Level 58 := ⟨by norm_num, by norm_num⟩
lemma sixty : Level 60 := ⟨by norm_num, by norm_num⟩
lemma high : Level 95 := ⟨by norm_num, by norm_num⟩
end

variable [Ground]

lemma nest {a b : ℝ} (ha : Level a) (hb : Level b) (hab : a ≤ b)
    (h : Ev (x ∈ wedge a)) : Ev (x ∈ wedge b) := by
  obtain ⟨_, g⟩ := Ground.wedges.geom
  evt [g, h]
  exact g.mono ha.mem hb.mem hab h

lemma to_splice (h : Ev (x ∈ wedge 60)) : spliceV.has x :=
  Ground.wedges.to_uncut sixty.mem high.mem (by norm_num) h

variable [Ladder] {c : ℝ} {f B : ℋ TenF}

/-! ### Regular version, and frozen bay

Here `f` denotes **raw** actual, `B` its lower regular extension.
On ice the match is already exact, even through negligible moves.
-/

open Opt Opt.Mild

lemma regular (h : Shade c f B) (n : Near x) :
    K.g.Sym ⊤ B x (fun _ => loss) (K.val ^ c) := by
  apply ((h.regular _ n.raw.zone).comp ((pulse_raw_inv x).fits loss_cost)).congr
  evt [Ground.books.raw.maps.right] with r
  exact Eventually.of_forall fun y => congrArg B (r y).symm

lemma regular_mild (h : Shade c f B) (n : Near x) :
    Reverb.Mild K B x :=
  Reverb.mild_drift (regular h n).drift (by dominance) fun _ => by unfold loss; dominance

lemma regular_narrow (h : Shade c f B) (n : Near x) :
    Ev (CAt ⊤ (narrow B) x) ∧ Reverb K B x (narrow B) x :=
  narrow_at fun _ e => regular_mild h (n.move e.symm)

lemma bay (h : Shade c f B) (n : Near x) (a : Ice (ψ x))
    (e : K.Negl (y-x)) : Ev (f y = B y) := by
  have i := (a.close n (raw_close' e.symm)).split ((n.move e.symm).raw)
  evt [i, Ground.books.raw.maps.right, h.under, h.inner] with i r u b
  rw [← r y]
  exact i.elim (u _) (b _)

/-- Raw bounds with moderateness on splice. -/
structure Jacket (c : ℝ) (f B : ℋ TenF) : Prop where
  shade : Shade c f B
  splice {x : ℋ (X 4)} : spliceV.has x → Reverb.Mild K f x

omit [Ground] [Ladder] in
lemma jacket {n : ℕ} {r b : ℝ} (h : Shade c f B) (g : spliceV.Band n r b f) :
    Jacket c f B where
  shade := h
  splice {x} hx :=
    Reverb.refl (g.uc x hx) fun w _ => ⟨_, (g.jet w).of_val x hx⟩

/-- Moderateness on monads: need room even at wedge points without stencil (flat). -/
lemma Jacket.monad (j : Jacket c f B) (h : Ev (x ∈ wedge 58))
    (e : K.Negl (y-x)) : Reverb.Mild K f y := by
  by_cases z : Flat (ψ x)
  · have n : Near x := z.neck
    refine (Reverb.germ (regular_mild j.shade (n.move e.symm)) ?_).symm.mild
    exact Scale.monad_nhds fun _ g => bay j.shade n z.ice (g.trans e)
  · exact j.splice (to_splice (stencil fiftyEight sixty (by norm_num) h z e.symm))

lemma Jacket.at_narrow (j : Jacket c f B) (h : Ev (x ∈ wedge 58)) :
    Ev (CAt ⊤ (narrow f) x) ∧ Reverb K f x (narrow f) x :=
  narrow_at fun _ e => j.monad h e

/-! ### Deep gain in a wide window -/

variable {w : ℋ Win}

/-- Gain in the raw chart: undo the shell box at **local** depth,
then use comparability with central depth. -/
lemma deep_raw (h : Shade c f B) (d : Deep w y) (notTiny : ¬ K.Bd (-1.2*p) w.d) :
    K.g.Sym ⊤ ((f-B) ∘ chart ∘ w.align) y cap
      (K.val^c * w.d^((root:ℝ)-120)) := by
  have g := d.good.aligned d.bounds
  have l : Ev (-0.7 * bar (w.align y) < v (w.align y)) :=
    g.above (d.through.mono fun t => (abs_le.mp t).1) (by norm_num)
  have u : Below 0.6 (w.align y) :=
    g.below (d.through.mono fun t => (abs_le.mp t).2) (by norm_num)
  have box := g.neck.wedge_drum u.1 high (by norm_num)
  suffices raw : K.g.Sym ⊤ (((f-B) ∘ chart) ∘ (drum 95).boxMap (w.align y))
      ((drum 95).boxPt (w.align y)) (X.cons loss (fun _ => fast))
      (K.val ^ c * dep (w.align y) ^ ((root:ℝ)-100)) from
    (d.good.unbox 95 d.bounds raw (by dominance only [d.speed, one_loss])).mono (by
      dominance only [g.dep_pos, g.dep_dom.1, g.dep_dom.2,
        d.good.pos, d.good.thin, small_tail])
  apply h.deep
  · exact Ev.and_iff.mpr ⟨g.neck.zone, box⟩
  · evt [l]
    rw [mul_assoc]
    exact l.le
  · change Ev (_ ≤ dep (w.align y) ∧ dep (w.align y) ≤ _)
    apply Ev.and_iff.mpr
    constructor
    · dominance only [notTiny, g.dep_pos, g.dep_dom.2]
    · have e := d.deep
      unfold threshold at e
      unfold Tip.L'
      dominance only [e, g.dep_dom.1, d.good.pos]

/-! ### After narrowing -/

/-- Versions obtained by narrowing (host ignored). For consistency
with true metric fill, in actual version at flat points we claim
only agreement modulo negligible with raw version. -/
structure Dress (c : ℝ) (f B : ℋ TenF) (g : ℋ (Trip (Ten ℝ))) : Prop extends Jacket c f B where
  comparison {x : ℋ (X 4)} : Ev (x ∈ wedge 50) → Reverb K f x (g .act) x
  exact {x : ℋ (X 4)} : Ev (x ∈ wedge 50) → ¬ Flat (ψ x) →
    Ev (g .act =ᶠ[𝓝 x] narrow f)
  reg {x : ℋ (X 4)} : Near x → Ev (g .reg =ᶠ[𝓝 x] narrow B)

namespace Dress
variable {g : ℋ (Trip (Ten ℝ))} (j : Dress c f B g)
include j

lemma below (h : Frost x) (z : ¬ Flat (ψ x)) :
    Ev (g .act =ᶠ[𝓝 x] g .reg) := by
  have b := narrow_stencil fun _ e => bay j.shade h.near h.ice e
  evt [j.exact h.mem z, b, j.reg h.near] with a b r
  exact (a.trans b).trans r.symm

lemma reverb (n : Near x) : Reverb K B x (g .reg) x :=
  (regular_narrow j.shade n).2.germ (j.reg n)

lemma frozen (h : Frost x) : Reverb K (g .act) x (g .reg) x :=
  have e : Ev (B =ᶠ[𝓝 x] f) := Scale.monad_nhds fun _ z =>
    (bay j.shade h.near h.ice z).mono Eq.symm
  ((j.comparison h.mem).symm.germ e).trans (j.reverb h.near)

/-- Gain on actual minus regular, in wide coordinates. -/
lemma deep (d : Deep w y) :
    K.g.Sym ⊤ ((g .act - g .reg) ∘ w.event) y cap
      (K.val ^ c * w.d ^ ((root:ℝ)-120)) := by
  by_cases t : K.Bd (-1.2*p) w.d
  · -- Exact even before taking powers.
    have h := j.below ⟨d.near, (d.good.event d.bounds).ice t, d.mem⟩ d.not_flat
    refine Gauge.Sym.congr (Gauge.Sym.const (a := (0 : ℋ (Ten ℝ))) (by dominance)) ?_
    evt [h, Win.event_smooth w] with h e
    exact ((e y).continuousAt.eventually h).mono fun _ h => sub_eq_zero.mpr h
  have a : Reverb.Mild K w.align y :=
    Reverb.mild_drift (d.good.drift_align d.bounds).of_ordinary (by dominance)
      fun i => by dominance only [d.good.col_dom i]
  have e : Reverb K w.event y (chart ∘ w.align) y :=
    (reverb_raw _).comp a
  have m := nest fifty fiftyEight (by norm_num) d.mem
  -- Move from nice event point to raw, for each of the comparisons;
  -- put together into a comparison for the differences pulled back.
  have rf := (j.comparison d.mem).symm.trans
    (Reverb.motion (fun _ l => j.toJacket.monad m l) e.val)
  have rb := (j.reverb d.near).symm.trans
    (Reverb.motion (fun _ l => regular_mild j.shade (d.near.move l.symm)) e.val)
  have raw := (rf.sub rb).comp e
  refine raw.symm.sym (deep_raw j.shade d t) ?_ ?_
  · dominance only [d.good.pos, d.good.floor, d.good.thin, small_tail]
  · intro i
    dominance only [one_loss, cap_loss i]

/-- Pay a little depth to shift the gain. -/
lemma shift (d : Deep w y) (u : List (Fin 4)) (hu : u.length ≤ 2) :
    K.g.Sym ⊤ ((pds u (g .act) - pds u (g .reg)) ∘ w.event) y cap
      (K.val ^ c * w.d ^ ((root:ℝ)-150)) := by
  apply ((d.reverse.many (j.deep d) u).mono ?_).congr
  · evt [(j.comparison d.mem).uc' u.length le_top, (j.reverb d.near).uc' u.length le_top,
      d.reverse.here] with a b e
    have c := e.event.continuousAt
    filter_upwards [c.eventually a.ev_nat, c.eventually b.ev_nat] with z az bz using
      (pds_sub u az bz).symm
  · dominance only [hu, d.good.thin, d.good.pos, small_tail]

/-- Winter after a discount paying the charge. -/
lemma winter (a : ℝ) (ha : a+c ≤ 0)
    (s : ∀ x : ℋ (X 4), Near x →
      ∀ w : List (Fin 4), w.length ≤ 2 → Steady (pds w ((K.val^a) • g .reg)) x) :
    Winter (fun i => (K.val^a) • g i) where
  cold {u} hu := {
    reg x n := s x n u hu
    frost x h z := by
      simp only [pds_const_real_smul, Pi.smul_apply]
      evt [j.below h z] with e
      rw [pds_congr u e]
    frost' x h := by
      simp only [pds_const_real_smul, Pi.smul_apply, ← smul_sub]
      dominance only [(j.frozen h).jet u]
    deep w y d := by
      simp only [pds_const_real_smul, ← smul_sub]
      have const : K.g.Sym ⊤ (fun _ => K.val^a) y cap (K.val^a) :=
        .const Dom.refl
      exact (const.smul (j.shift d u hu)).mono (by dominance only [ha])
  }

end Dress

/-! ## The cleaned variation -/

lemma regular_steady (h : Shade 0.02 f B) (n : Near x) (u : List (Fin 4)) (hu : u.length ≤ 2) :
    Steady (pds u ((K.val ^ (-0.1:ℝ)) • narrow B)) x := by
  obtain ⟨s, r⟩ := regular_narrow h n
  have raw := r.sym (regular h n) (by dominance) (fun _ => by unfold loss; dominance)
  have t : K.Tame x Region.interior.soft 0.02 (narrow B) := ⟨s, raw⟩
  have v := ((Scale.Tame.const (K.pow_mag (-0.1)).bd).smul t).pds u
  have t' : K.Tame x _ (-0.05) (pds u ((K.val ^ (-0.1:ℝ)) • narrow B)) :=
    v.mono (by price only [hu, soft_hi])
  exact ⟨by dominance only [t'.val], t'.smooth, t'.sym.mono (by dominance)⟩

end Season

-- end internal

variable [Ground] [Ladder]

open Season in -- internal
/-- For variation: cold bounds on the discounted narrowed field, and
quality of the narrowing on a large wedge. The trip `g` packages the
raw versions act and reg (host unused). -/
public lemma winter_narrow {g : ℋ (Trip (Ten ℝ))}
    (h : Shade 0.02 (g .act) (g .reg)) (hb : spliceV.Band root (2*p) 0.02 (g .act)) :
    Winter (fun i => (K.val ^ (-0.1 : ℝ)) • narrow (g i)) ∧
      (∀ x : ℋ (X 4), Ev (x ∈ wedge 58) →
        Ev (CAt ⊤ (narrow (g .act)) x) ∧ Reverb K (g .act) x (narrow (g .act)) x) ∧
      (View.of K (wedge 58)).Band root (2*p) 0.02 (narrow (g .act)) ∧
      (View.of K (wedge 58)).Null (narrow (g .act) - g .act) := /-impl-/ by
  have j := jacket h hb
  have d : Dress 0.02 (g .act) (g .reg) (fun i => narrow (g i)) :=
    ⟨j, fun m => (j.at_narrow (nest fifty fiftyEight (by norm_num) m)).2,
      fun _ _ => Ev.all EventuallyEq.rfl, fun _ => Ev.all EventuallyEq.rfl⟩
  refine ⟨d.winter _ (by norm_num) (fun _ => regular_steady h),
    fun _ m => j.at_narrow m, ?_, ?_⟩
  · intro n x m
    exact (j.at_narrow m).2.sym (hb n x (to_splice (nest fiftyEight sixty (by norm_num) m)))
      (by simp only [View.of]; dominance) (fun _ => by dominance)
  · intro n a x m
    exact (j.at_narrow m).2.symm.mute
      (by simp only [View.of]; dominance) (fun _ => by dominance)

end

-- begin internal

/-! ## Regular keel -/

namespace Season
open Opt Opt.Mild
local notation "I" => Region.interior

section
variable [Epoch]

/-- Environment for installation of diagonal cargo. -/
class Post : Prop where
  climate : Fill.Climate
  tuned : TunedFIR
  nominal : Fill.Nominal
  vacuum : (View.of K Fill.uncut).Null
    ((⟨((station.law .inner).freeze gStar).a, 0, 0⟩ : Frozen).F gStar)
  link : Fill.SlotLink
  parts : PartBook Ep.tuned
  jacket : Jacket 0 gClip (gPartOn Ep.tuned)
  clear {x : ℋ (X 4)} : Lit x → Fill.LocalForecast I x

end

lemma post : Usually Post := by
  generic e =>
    have c := demand% Fill.localForecast
    refine ⟨demand% Fill.climate, demand% tunedFIR, demand% Fill.nominal,
      demand% Fill.vacuum_local, demand% Fill.slotLink,
      ((demand% tapeBook) _ (Ev.all tuned_norm)).part,
      jacket (demand% nomClip).shade (demand% nomClip).band, ?_⟩
    rintro x ⟨δ, m, s⟩
    exact c _ _ m _ s

def temporalSet : Set (Mat 4) := {g | Temporal g}

lemma safe_of_temporal {P : Gauge} {g : ℋ (Mat 4)} {C : ℝ}
    (h : Ev (Temporal g ∧ temporalSize g ≤ C)) : P.Safe temporalSet g :=
  (Safe.of_compact (isCompact_temporal 3 C) h).mono (fun _ m => m.1)

lemma safe_of_smooth [Epoch] {P : Gauge} {g : ℋ TenF} (h : Fill.Smooth g) (x : ℋ (X 4)) :
    P.Safe temporalSet (tensor g x) := by
  obtain ⟨_, s⟩ := h.size
  exact safe_of_temporal <| (h.temporal.and s).mono fun h => ⟨h.1 _, h.2 _⟩

section
variable [Epoch]

open Classical in
/-- The proposed keel. Outside our control zone use fallback to
keep denominators nonzero. -/
def blade [Cur] : Keel where
  raw := gPartOn tuned
  reg x := if Temporal (tensor (narrow (gPartOn tuned)) x)
    then narrow (gPartOn tuned) x else gStar x

set_option backward.isDefEq.respectTransparency.types false in
lemma temporal_reg [Post] : Ev (∀ x, Temporal (tensor blade.reg x)) := by
  classical
  evt [Post.nominal.actual.temporal] with h
  intro x
  simp only [tensor, blade]
  split
  · assumption
  · exact h x

variable [Ground] [Ladder] [Post] {x : ℋ (X 4)}

lemma temporal (n : Near x) :
    ordinary.Safe temporalSet (tensor (narrow blade.raw) x) := by
  obtain ⟨C, h⟩ := Post.parts.temporal
  obtain ⟨ε, he, s⟩ := temporal_stable 3 C
  have r : Reverb K blade.raw x (narrow blade.raw) x :=
    (regular_narrow Post.jacket.shade n).2
  have e : K.Negl (tensor (narrow blade.raw) x - tensor blade.raw x) := by
    intro b
    simp only [tensor, ← unpackCLM_apply, ← map_sub]
    exact Scale.Bd.of_dom ((r.symm.val b).dom.clm _)
  have d : Ev (dist (tensor (narrow blade.raw) x) (tensor blade.raw x) < ε) := by
    simp only [dist_eq_norm]
    dominance only [he, e]
  refine safe_of_temporal (C := C+1) ?_
  evt [h, n.raw.zone, d] with h z d
  exact s _ _ (h _ z).1 (h _ z).2 (unpack_symm _) d

lemma reg (n : Near x) :
    Ev (blade.reg =ᶠ[𝓝 x] narrow blade.raw) := by
  refine Scale.monad_nhds (p := fun y => blade.reg y = narrow blade.raw y) (K := K) ?_
  intro y e
  evt [(temporal (n.move e.symm)).mem] with h
  exact ite_eq_left h

lemma safe (n : Near x) : ordinary.Safe temporalSet (tensor blade.reg x) := by
  refine (temporal n).congr ?_
  evt [reg n] with e
  simp only [tensor, e.eq_of_nhds]

lemma size (x : ℋ (X 4)) (n : Near x) :
    ordinary.Dom (temporalSize (tensor blade.reg x)) 1 :=
  (safe n).dom_of_continuousOn (fun _ h =>
    (Temporal.temporalSize_cont h).continuousWithinAt)

lemma dress : Dress 0 gClip blade.raw blade.bed where
  toJacket := Post.jacket
  reg := reg
  exact hx z := by
    have t := narrow_stencil (f := gRaw) (g := gClip) fun y e => by
      evt [stencil fifty sixty (by norm_num) hx z e.symm, Post.link.wedge] with m r
      exact r m
    evt [Post.nominal.narrow, t] with h t
    change gStar =ᶠ[_] _
    rwa [h]
  comparison {x} hx := by
    let m := nest fifty sixty (by norm_num) hx
    apply Reverb.glue (Post.jacket.splice (to_splice m))
    · intro n _
      evt [Post.nominal.actual.smooth] with h
      exact (h x trivial).lower le_top
    · intro w b
      exact ((Post.link.change.symm.pds w).bd b).of_val x m

lemma reserve (n : Near x) :
    Reserve kHost RI blade.reg x 1 := by
  let z := n.raw.zone
  exact Reserve.reverb ⟨Post.parts.low_lab z, Post.parts.high_lab z⟩ (dress.reverb n)
    (by unfold RI; dominance) (by dominance)

lemma reserve_steady (n : Near x) (w : List (Fin 4)) (hw : w.length ≤ 2) :
    Steady (pds w blade.reg) x := by
  have r := (reserve n).pdList (l := 0) ri_lo loss_cost w (by have := kHost_big; omega)
  refine ⟨r.low.val, ?_, r.high⟩
  evt [reg n, (regular_narrow Post.jacket.shade n).1] with h s
  exact CAt.pds (s.congr_of_eventuallyEq h) _ le_top

lemma winter : Winter blade.bed := by
  have e := dress.winter 0 (by norm_num)
  simp only [Real.rpow_zero, one_smul] at e
  exact e fun _ => reserve_steady

end

/-! ## Loading base fields

Here we prepare the slots for regular jet expressions. Each is a
component of a jet of the metric or aux, except for feedback
(negligible) and lambda (zero). Use weather for macro bounds,
winter for cold bounds, and for optical pairs (both macro and
mild) shift the jets, starting from graded deck bounds.
-/

section
open scoped EvRW
variable [Epoch]

def provisions [Cur] : Frozen := ⟨(I).aux, 0, frozenStar.f⟩

/-- Jet using common frozen data (including feedback). -/
def jet [Cur] : Trip (Inp ℝ) :=
  fun i => provisions.input (blade.bed i)

abbrev Band (b : ℝ) (f : ℋ (X 4 → E)) :=
  (View.of K (wedge 50)).Band root (4*p) b f

variable {x : ℋ (X 4)}

lemma tube [Ground] : Ev (∀ x ∈ wedge 60, Cyl.tube 1 ∈ 𝓝 x) := by
  obtain ⟨_, g⟩ := Ground.wedges.geom
  evt [g]; intro x hx
  have h := (g.work _ sixty.mem).small ((g.level _ sixty.mem).subset hx)
  rw [← mem_interior_iff_mem_nhds, Cyl.tube_interior]
  exact lt_of_le_of_lt (Cyl.tube_mem.mp h) (by norm_num)

lemma aux_eq [Post] [Ground] :
    Ev (∀ x ∈ wedge 60, (I).aux =ᶠ[𝓝 x] ((station.law .inner).freeze gStar).a) := by
  evt [tube, Post.climate.aux_i] with t h
  exact fun _ hx => eventually_of_mem (t _ hx) fun _ hy => h hy

lemma mission [Post] [Ground] :
    Ev (∀ x ∈ wedge 50, jet .act =ᶠ[𝓝 x] jetStar) := by
  obtain ⟨_, g⟩ := Ground.wedges.geom
  evt [g, aux_eq, Post.tuned.now] with g e p
  intro x hx
  have a := e _ (g.mono fifty.mem sixty.mem (by norm_num) hx)
  rw [← p.frozen] at a
  filter_upwards [a.eventuallyEq_nhds] with y hy
  change provisions.input gStar y = frozenStar.input gStar y
  have l : frozenStar.lam = 0 := p.freeze_lam _
  exact Frozen.input_congr_at EventuallyEq.rfl (Frozen.data_congr_at hy (by rw [l]; rfl) rfl)

lemma band_base [Post] [Ground] {a : ℝ} {f : Inp ℝ → E}
    (b : (workV 55).Band root (4*p) a (f ∘ jetStar)) :
    Band a (f ∘ jet .act) := by
  intro n x hx
  have m : Ev (x ∈ work 55) := by
    obtain ⟨_, g⟩ := Ground.wedges.geom
    evt [g, hx]
    have l : Level 55 := ⟨by norm_num, by norm_num⟩
    exact (g.level _ l.mem).subset (g.mono fifty.mem l.mem (by norm_num) hx)
  refine (b n x m).congr ?_
  evt [mission, hx] with e hx
  exact (e _ hx).fun_comp f

/-- Budget enough to cover base-slot costs. -/
def Budget (b : ℝ) := Epoch.tiny 0 < b

variable [Ladder] {b : ℝ}

omit [Ladder] in
lemma Budget.pos (h : Budget b) : 0 < b := (Epoch.tiny_pos _).trans h

lemma Budget.price (h : Budget b) :
    K.g.Dom (Mild.price ^ 5) (K.val ^ b) := by
  unfold Budget at h; dominance only [h, price_mag]

lemma Budget.shift {f : ℋ (Trip E)} (h : Budget b) (hf : Decked f Mild.price)
    {w : List (Fin 4)} (hw : w.length ≤ 2) :
    Decked (fun i => pds w (f i)) (K.val ^ b) :=
  (hf.shift hw).mono (by dominance only [h.price])

lemma Budget.coarse (h : Budget b) : 2 * coarse ≤ b := by
  unfold Budget at h; price only [h]

variable {D : ℋ Deck} {y : ℋ (X 4)}

open Axial

/-- Grade-through-deck test for expressions built from undifferentiated
metric and auxiliary field. -/
lemma graded (p : Ten ℝ → Aux ℝ → ℝ) {n : ℕ}
    (h : Grade n (fun B y => p (B.g (B.y y)) (B.a (B.y y)))) :
    Decked (fun i x => p (blade.bed i x) ((I).aux x)) (Mild.price ^ n) := by
  intro D t
  obtain ⟨_, _, g, m⟩ := t.specs
  refine t.of_eq (pair_mono (g.grade _ _ h) (m.pow n)) ?_
  evt [t.match_geom] with e
  intro y _
  simp only [e.1, e.2.1, e.2.2.1, e.2.2.2]
  exact ⟨rfl, rfl⟩

lemma deck_metric : Decked blade.bed Mild.price := by
  intro D t
  exact pair_pi fun i => by simpa only [pow_one] using! graded (fun g _ => g i) (.g i) D t

lemma deck_aux : Decked (fun _ => (I).aux) Mild.price := by
  intro D t
  exact pair_pi fun i => by simpa only [pow_one] using! graded (fun _ a => a i) (.aux i) D t

omit [Ladder] in
lemma settle {f g : ℋ (X 4 → E)}
    (smooth : Ev (COn ⊤ f Set.univ))
    (t : Ticket D) (hy : Ev (y ∈ D.dom))
    (e : Ev (f = g)) {w : List (Fin 4)}
    (h : Mildly D.host (pds w g ∘ D.host.y) 1) :
    Steady (pds w f ∘ D.host.y) y := by
  have s : Ev (CAt ⊤ (pds w f ∘ D.host.y) y) := by
    evt [smooth, t.valid, t.host hy] with s v hy
    exact CAt.chain (f := D.host.y) ((s _ trivial).pds w le_top) (v.host.smooth_y _ hy)
  obtain ⟨l, u⟩ := h y (t.host hy)
  exact ⟨by evrw [e]; exact l.val, s, by evrw [e]; exact u⟩

variable [Ground] [Post]

omit [Ground] [Ladder] in
lemma temper : Fill.Temper I :=
  Post.climate.temper I

lemma metric (hb : Budget b) {w : List (Fin 4)} (hw : w.length ≤ 2)
    (band : Band b (pds w (I).actual)) :
    Cargo b (fun i => pds w (blade.bed i)) where
  band := band
  smooth _ _ := temper.actual.smooth.mono fun h => (h _ trivial).pds w le_top
  toCold := winter.cold hw
  lit _ l := ⟨(Post.clear l).weather.host.high w (by omega),
    ((Post.clear l).weather.actual.pds w).mono (by price only [hw, hb.coarse])⟩
  off _ h := (Ev.mp h.away (Post.clear h.lit).away).mono (pds_congr w)
  pair := hb.shift deck_metric hw
  warm D h y hy := by
    have t : Ticket D := .inr h
    obtain ⟨_, _, _, k⟩ := h
    exact settle temper.host.smooth t hy (t.match_geom.mono fun h => h.1.symm)
      (k.wide.g w hw)

omit [Post] [Ground] in
lemma pure (hb : Budget b) {f : ℋ (X 4 → E)}
    (h : ∀ x : ℋ (X 4), Steady f x)
    (d : Decked (fun _ => f) (K.val ^ b))
    (warm : ∀ D : ℋ Deck, Warm D → ∀ y : ℋ (X 4), Ev (y ∈ D.dom) →
      Steady (f ∘ D.host.y) y)
    (band : Band b f) : Cargo b (fun _ => f) where
  band := band
  smooth _ _ := (h _).smooth
  toCold := .same h
  lit x _ := ⟨(h x).tame, (h x).tame.weaken (by price only [soft_hi]) hb.pos.le⟩
  pair := d
  off _ _ := Ev.all rfl
  warm := warm

omit [Ground] in
lemma aux (hb : Budget b) {w : List (Fin 4)} (hw : w.length ≤ 2)
    (band : Band b (pds w (I).aux)) : Cargo b (fun _ => pds w (I).aux) := by
  refine pure hb ?_ (hb.shift deck_aux hw) ?_ band
  · intro x
    have h := (temper.aux.low x).pds w (l := ⊤) le_top
    change ordinary.Sym ⊤ _ _ (fun _ => 1) (1*(w.map fun _ => 1).prod) at h
    simp only [List.map_const', List.prod_replicate, one_pow, mul_one] at h
    exact ⟨h.val, temper.aux.smooth.mono (fun s => (s _ trivial).pds w le_top),
      h.of_ordinary.cost fun _ => one_loss⟩
  · intro D h y hy
    have t : Ticket D := .inr h
    obtain ⟨_, _, _, k⟩ := h
    exact settle temper.aux.smooth t hy (t.match_geom.mono fun h => h.2.2.1.symm)
      (k.wide.a w hw)

/- The feedback is negligible, including after going through decks. -/

omit [Ground] [Ladder] in
lemma feedback (x : ℋ (X 4)) :
    Ev (CAt ⊤ frozenStar.f x) ∧ Reverb K 0 x frozenStar.f x := by
  have s : Ev (CAt ⊤ frozenStar.f x) :=
    Post.tuned.now.mono fun h => (h.f_reg _).contDiffAt
  have z : Reverb.Mild K (0 : ℋ TenF) x :=
    Reverb.mild_drift (Drift.const 0 (s := 1) (c := fun _ => 1))
      (by dominance) (fun _ => by dominance)
  refine ⟨s, Reverb.glue z (UCAt.of_ev s) (fun w b => ?_)⟩
  simp only [zero_sub]
  exact ((Post.tuned.f.neg.pds w).bd b).all_val x

omit [Ground] [Ladder] [Post] in
lemma negligible_steady {f : ℋ TenF} (s : Ev (CAt ⊤ f x)) (r : Reverb K 0 x f x) :
    Steady f x := by
  have h : ordinary.Sym ⊤ f x (fun _ => 1) 1 := by
    simpa only [sub_zero] using r.symm.mute (by dominance) (fun _ => by dominance)
  exact ⟨h.val, s, h.of_ordinary.cost fun _ => one_loss⟩

lemma feed (hb : Budget b) (band : Band b frozenStar.f) : Cargo b (fun _ => frozenStar.f) := by
  refine pure hb (fun x => negligible_steady (feedback x).1 (feedback x).2) ?_ ?_ band
  · intro D t
    refine t.restore _ _ _ _ (by dominance) (fun x _ => (feedback x).2)
      (fun x _ => (feedback x).2)
      (pair_const (v := (0 : ℋ (Ten ℝ))) (by dominance)) ?_
    evt [t.valid] with v
    exact fun _ h l => congrArg _ (v.off _ h l).1
  · intro D h y hy
    have t : Ticket D := .inr h
    refine negligible_steady ?_ ((feedback _).2.comp (t.surfaces hy).1.mild)
    evt [t.valid, (feedback (D.host.y y)).1, t.host hy] with v z hy
    exact CAt.chain (f := D.host.y) z (v.host.smooth_y _ hy)

omit [Ground] [Ladder] [Post] in
lemma project (h : Band b (jet .act)) {ι : Type} [Fintype ι] (i : ι → IdI) :
    Band b (fun x j => jet .act x (i j)) :=
  fun n x m => Gauge.Sym.pi fun j => (h n x m).apply (i j)

lemma base (hb : Budget b) (h : Band b (jet .act)) (i : IdI) :
    Cargo b (fun v x => jet v x i) := by
  cases i with
  | g i =>
    exact (metric hb (w := []) (by simp) (project h IdI.g)).clm (.proj i)
  | p u i =>
    exact (metric hb (w := [u]) (by simp) (project h (IdI.p u))).clm (.proj i)
  | q u v i =>
    exact (metric hb (w := [u, v]) (by simp) (project h (IdI.q u v))).clm (.proj i)
  | data i =>
    cases i with
    | a i =>
      exact (aux hb (w := []) (by simp) (project h fun j => .data (.a j))).clm (.proj i)
    | da u i =>
      exact (aux hb (w := [u]) (by simp) (project h fun j => .data (.da u j))).clm (.proj i)
    | lam => exact .zero _
    | f i =>
      exact (feed hb (project h fun j => .data (.f j))).clm (.proj i)

end

/-! ## The two denominators -/

open Axial

def denomField (p : Mat 4 → ℝ) : CF :=
  fun B x => p (tensor B.g (B.y x))

/-- Data on a denominator in an `Inp.Regular` expression:
it evaluates through the undifferentiated metric and
* is smooth and nonzero on the temporal set;
* has a graded reciprocal (for shutter pairs).
(For det we grade the reciprocal as determinant of inverse.) -/
structure Denominator (f : Inp ℝ → ℝ) (p : Mat 4 → ℝ) : Prop where
  val (j) : f j = p (unpack j.g)
  smooth : COn ⊤ p temporalSet
  ne (g) : Temporal g → p g ≠ 0
  grade : Grade 4 (denomField p)⁻¹

lemma grade_const (n : ℕ) (z : ℤ) :
    Grade n (fun _ _ => (z : ℝ)) := by
  simpa using (Grade.rat (z:ℚ)).mono (Nat.zero_le n)

lemma grade_sum {ι : Type} {n : ℕ} {f : ι → CF} (h : ∀ i, Grade n (f i)) (s : Finset ι) :
    Grade n (fun B x => ∑ i ∈ s, f i B x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using grade_const n 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma grade_prod {ι : Type} {f : ι → CF} (h : ∀ i, Grade 1 (f i)) (s : Finset ι) :
    Grade s.card (fun B x => ∏ i ∈ s, f i B x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using grade_const 0 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_comm _ 1]
    exact (h i).mul ih

lemma denom_det : Denominator Inp.detG Mat.det where
  val _ := rfl
  smooth _ _ := Mat.smooth_det.contDiffAt
  ne _ h := h.lorentz.det
  grade := by
    let f (σ : Equiv.Perm (Fin 4)) : CF := fun B x =>
      ((σ.sign : ℤ) : ℝ) * ∏ i, CF.u (σ i) i B x
    have h (σ) : Grade 4 (f σ) := by
      have t := grade_prod (fun i => Grade.u (σ i) i) Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at t
      exact (grade_const 0 σ.sign).mul t
    refine (grade_sum h Finset.univ).congr fun B _ x _ => ?_
    change _ = ((tensor B.g _).det)⁻¹
    rw [← Mat.det_inv, Mat.det, Matrix.det_apply']
    rfl

lemma denom_time : Denominator Inp.uTime (fun g => g.inv 0 0) where
  val j := by
    change unpack (pack _) 0 0 = _
    rw [unpack_pack, mul_add, ← add_mul, half_add_half, one_mul]
  smooth g h :=
    (Mat.smoothAt_inv (show Temporal g from h).lorentz.det).clm (entry 0 0)
  ne _ h := by
    rw [h.inv_zero]
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ h.lapse_pos.ne'))
  grade := Grade.inv00.mono (by decide)

lemma Denominator.exists_for {f : Inp ℝ → ℝ} (e : f = Inp.detG ∨ f = Inp.uTime) :
    ∃ p, Denominator f p := by
  rcases e with rfl | rfl
  · exact ⟨_, denom_det⟩
  · exact ⟨_, denom_time⟩

namespace Denominator
variable {f : Inp ℝ → ℝ} {p₀ : Mat 4 → ℝ} (d : Denominator f p₀)
include d

lemma lower {g : ℋ (Mat 4)} (h : ordinary.Safe temporalSet g) :
    ordinary.Dom (1 : ℋ ℝ) (p₀ g) := by
  have e : Ev (p₀ g ≠ 0) := h.mem.mono fun m => d.ne _ m
  have s : ordinary.Dom (p₀ g)⁻¹ 1 := h.dom_of_continuousOn
    (f := fun x => (p₀ x)⁻¹) fun x hx =>
      ((d.smooth x hx).continuousAt.inv₀ (d.ne _ hx)).continuousWithinAt
  dominance only [e, s]

lemma actual_tame [Epoch] [Post] (x : ℋ (X 4)) (l : Lit x) :
    K.Tame x coarse 0 (fun y => f (jet .act y)) := by
  simp only [d.val]
  have t : K.Tame x coarse 0 (tensor (I).actual) := (Post.clear l).weather.actual.clm unpackCLM
  exact t.post d.smooth (safe_of_smooth temper.actual x)

lemma uniform [Epoch] [Post] [Ground] [Ladder] :
    Uniform (fun i x => f (jet i x)) := by
  simp only [d.val]
  exact ⟨fun x => d.lower (safe_of_smooth temper.actual x),
    fun x => d.lower (safe_of_smooth temper.host x),
    fun _ n => d.lower (safe n),
    temporal_reg.mono fun h x => d.ne _ (h x)⟩

lemma deck [Epoch] [Ladder] {b : ℝ} (hb : Budget b) :
    Decked (fun i x => (f (jet i x))⁻¹) (K.val ^ b) := by
  simp only [d.val]
  exact (graded (fun g _ => (p₀ (unpack g))⁻¹) d.grade).mono
    (by dominance only [one_price, hb.price])

end Denominator

/-! ## Regular expressions are cargo -/

lemma temporal_all [Epoch] [Post] :
    Ev (∀ i x, Temporal (tensor (blade.bed i) x)) := by
  evt [temper.actual.temporal, temper.host.temporal, temporal_reg] with a h r
  rintro (_|_|_)
  · exact a
  · exact h
  · exact r

lemma budget {a : ℝ} (ha : 0 < a) : Usually (Budget a) :=
  (Early.const 0 a).gt_tiny.mono fun h => h ha

/-- Regular expressions are cargo at arbitrarily small absolute bill.
All three versions are obtained simply by evaluating the expression
in the respective version of the input (`jet`). -/
lemma regular_bill {f : Inp ℝ → ℝ} (hf : Inp.Regular f)
    {a : ℝ} (ha : 0 < a) : Usually (Cargo a (fun i x => f (jet i x))) := by
  induction hf generalizing a with
  | const c => exact .all (by intro; exact (Cargo.normal c).mono ha.le)
  | slot i =>
    generic e =>
      have : Ground := demand% ground
      have : Ladder := demand% ladder
      have : Post := demand% post
      exact base (demand% budget ha)
        (band_base (f := id) (demand% Inp.vreg_id.jetStar ha)) i
  | add _ _ h k =>
    generic e =>
      exact Cargo.add (demand% h ha) (demand% k ha)
  | mul _ _ h k =>
    generic e =>
      have : Ground := demand% ground
      have : Ladder := demand% ladder
      exact (Cargo.smul (demand% h (half_pos ha)) (demand% k (half_pos ha))).mono (add_halves _).le
  | @inv f r df h =>
    obtain ⟨p, d⟩ := Denominator.exists_for df
    generic e =>
      have : Ground := demand% ground
      have : Ladder := demand% ladder
      have : Post := demand% post
      have h := demand% h ha
      exact Cargo.invert h d.uniform d.actual_tame (d.deck (demand% budget ha))
        (band_base (f := fun j => (f j)⁻¹) (demand% (r.inv df).vReg.jetStar ha)) ha.le
  | congr _ e h =>
    generic epoch =>
      have h := demand% h ha
      have : Post := demand% post
      refine Cargo.congr h ?_
      evt [temporal_all] with ht
      funext i x
      apply e
      rw [Inp.Good, denom_det.val, denom_time.val]
      exact ⟨denom_det.ne _ (ht i x), denom_time.ne _ (ht i x)⟩

lemma bill [FiniteDimensional ℝ E] {f : Inp ℝ → E} (hf : Inp.VReg f) {a : ℝ} (ha : 0 < a) :
    Usually (Cargo a (fun i x => f (jet i x))) := by
  have h : Usually (∀ j, Cargo a (fun i x => Auer.proj E j (f (jet i x)))) :=
    Filter.eventually_all.mpr fun i => regular_bill (hf _) ha
  generic e =>
    have : Ground := demand% ground
    have : Ladder := demand% ladder
    have h := demand% h
    exact (Cargo.sum Finset.univ _ (fun i => Cargo.clm (h i) (Auer.incl E i))).congr
      (Ev.all <| funext fun _ => funext fun _ => Auer.sum _)

/-! ## Vacuum through mild boxes

Such a footprint lies in the uncut part of the fill, where Part III
supplies vacuum estimates (feedback erased; adjust aux). -/

open Win

section
variable [Epoch] [Ground] [Ladder] {w : ℋ Win} {x : ℋ (X 4)}

lemma uncut (h : Foot w x) : Ev (x ∈ Fill.uncut) := by
  refine Ev.and_iff.mpr ⟨nest ⟨by norm_num, by norm_num⟩ sixty
    (by norm_num) h.wedge, ?_⟩
  obtain ⟨_, g, _⟩ := h.seen
  have l : ordinary.Dom (dep (chartInv x)) ‖θ (chartInv x)‖ :=
    rho_lip_zero g.raw.neck.cv
  have m := (Ev.and_iff.mp h.front).1
  simp only [H_eq] at m
  change Ev (K.val ^ (-α*p/10) ≤ ‖rel (chartInv x)‖)
  dominance only [l, m, rel_eq (chartInv x)]

variable [Post]

lemma vacc (h : Foot w x) :
    K.Negl ((I).frozen.C (I).actual x) := by
  have m := uncut h
  refine Scale.Negl.congr (fun b => (Post.nominal.vacc.bd b).of_val x m) ?_
  evt [aux_eq, m] with e m
  have ee := (e _ m.1).eq_of_nhds
  change _ = Raw.C _ _ _ ((I).aux x)
  rw [ee]
  rfl

lemma vacf (h : Foot w x) :
    K.Negl ((I).frozen.F (I).actual x) := by
  have m := uncut h
  refine Scale.Negl.congr (fun b => (Post.vacuum.bd b).of_val x m) ?_
  evt [aux_eq, m] with e m
  have d := e _ m.1
  exact Frozen.F_congr_at EventuallyEq.rfl (Frozen.data_congr_at d.symm rfl rfl)

end

/-! ## Finishing -/

def inspect : (k : Shape) → Inp ℝ → Wave.Coeff k.Idx
  | .red => Inp.eCoeff
  | .c => Inp.cCoeff
  | .x => Inp.xCoeff

lemma inspect_reg (k : Shape) : Inp.VReg (inspect k) := by
  cases k with
  | red => exact Inp.vreg_eCoeff
  | c => exact Inp.vreg_cCoeff
  | x => exact Inp.vreg_xCoeff

def erase (j : Inp ℝ) : Inp ℝ
  | .data (.f _) => 0
  | i => j i

lemma erasure : Inp.VReg erase := by
  apply Inp.VReg.pi
  intro i
  cases i with
  | data q =>
    cases q with
    | f _ => exact Inp.VReg.const 0
    | _ => exact (Inp.Regular.slot _).vReg
  | _ => exact (Inp.Regular.slot _).vReg

lemma coefficient (k : Shape) :
    Usually (Cargo 0.05 (blade.diag k)) := by
  have r := (inspect_reg k).comp erasure (fun _ => rfl)
  refine (bill r (show 0 < (0.05:ℝ) by norm_num)).mono ?_
  intro _ c
  refine c.congr ?_
  evt []
  funext i x
  have e : erase (jet i x) = (I).frozen.input (blade.bed i) x := by
    funext q
    revert q
    rintro (_|_|_|(_|_|_|_)) <;> rfl
  rw [e]
  cases k <;> rfl

lemma bed : Usually (Cargo 0.05 blade.bed) :=
  bill (f := Inp.g) (Inp.VReg.pi fun _ => (Inp.Regular.slot _).vReg) (by norm_num)

end Season

open Season

-- end internal

public lemma Season.loaded : Usually Anchored := /-impl-/ by
  have c : Usually (∀ k, Cargo 0.05 (blade.diag k)) :=
    Filter.eventually_all.mpr coefficient
  generic e =>
    have : Post := demand% post
    have : Ground := demand% ground
    have : Ladder := demand% ladder
    exact anchored_of_exists ⟨blade, demand% bed, demand% c,
      temporal_all, size, fun _ => reserve, fun _ n => (dress.reverb n).symm,
      Post.parts.part_tracks.aligned, vacc, vacf⟩

/-- Loading an expression, agreeing with the true field on wedge 50. -/
public lemma stores [FiniteDimensional ℝ E] {a : ℝ} (ha : 0 < a) {f : Inp ℝ → E} (hf : Inp.VReg f) :
    Usually (∃ g : ℋ (Trip E), Cargo a g ∧
      Ev (∀ x ∈ wedge 50, g .act =ᶠ[𝓝 x] f ∘ jetStar)) := /-impl-/ by
  generic e =>
    have : Ground := demand% ground
    have : Post := demand% post
    refine ⟨_, demand% bill hf ha, ?_⟩
    evt [mission] with h
    exact fun _ hx => (h _ hx).fun_comp f

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
