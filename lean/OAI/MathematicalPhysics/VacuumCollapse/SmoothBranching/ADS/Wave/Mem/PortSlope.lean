module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortLoft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Row tests through the chart

Reflecting proof. (ADS hcell.) Static strand readout, and analyticity and liftability in
moving families. Reading out preserves the width on all positive
harmonics. Combined with earlier packet synthesis lemmas, this
leads to geometry, arc and joint results on the cell equations,
then on their Jacobian.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Oscillating frequency row

Saw primitive, phase and rate differentials.
-/

section
open ZoomCalc

open Pack

section
variable [Zoom]

/-- Mean-free frequency readout. -/
def crest (β k : K) (d e : K → K) (ψ : K) :=
  β * (k * saw d ψ) + (e ψ - integralZ circleZ e)

namespace crest

variable {d e : K → K} {p t u : ℝ} {β k : K}

theorem nil : crest β k 0 0 = 0 := by
  ext
  simp [crest]
  exact circleZ_const _

variable [RibbonTheory]

theorem ribbon (hd : Ribbon p d) (he : Ribbon p e) : Ribbon p (crest β k d e) :=
  ((Ribbon.const β).mul ((Ribbon.const k).mul hd.saw_ribbon)).add (he.sub (.const _))

theorem mean (hd : Ribbon p d) : integralZ circleZ (crest β k d e) = 0 := by
  change ∫ᶻ ψ, β • (k • saw d ψ) + (e ψ - _) ∂circleZ = 0
  rw [integralZ_add, integralZ_sub, circleZ_const, sub_self, add_zero,
    integralZ_smul, integralZ_smul, hd.mean_saw, smul_zero, smul_zero]

variable [IntegrationTheory]

omit [RibbonTheory] in
theorem translate (he : Ribbon p e) {d' e' : K → K} {a : K}
    (f : ∀ ψ, d (ψ+a) = d' ψ) (g : ∀ ψ, e (ψ+a) = e' ψ) (ψ) :
    crest β k d e (ψ+a) = crest β k d' e' ψ := by
  simp only [crest, saw, add_right_comm ψ a, f, g]
  rw [← circleZ_translate a he.periodic he.lifts, funext g]

variable [GenericTheory]

theorem price (hd : Ribbon p d) (he : Ribbon p e) (b : Price 0 β) (c : Price u k)
    (m : Price (t-u) d) (n : Price t e) :
    Price t (crest β k d e) :=
  fun ψ => ((b.mul (c.mul (hd.price_saw m ψ))).mono (by linarith)).add
    ((n ψ).sub (price_circleZ (he.lifts.restrict _) (fun _ _ => n _)))

theorem arc {b c : K → K} {d e : K → K → K} (hb : Arc b) (hc : Arc c)
    (hd : Arc d) (he : Arc e) (D : ∀ t ∈ delta, Ribbon p (d t))
    (E : ∀ t ∈ delta, Ribbon p (e t)) :
    Arc (fun t => crest (b t) (c t) (d t) (e t)) :=
  fun ψ => (hb.mul (hc.mul (RibbonTheory.arc_saw D hd ψ))).add
    ((he ψ).sub (arc_integralZ_finite (fun x _ => he x) (fun _ ht => (E _ ht).lifts.restrict _)))

theorem lifts {P R : Type} [Reps P R] {U : Set P}
    {b c : P → K} {d e : P → K → K}
    (hb : LiftsOn b U) (hc : LiftsOn c U)
    (hd : LiftsOn (Function.uncurry d) {t| t.1 ∈ U})
    (he : LiftsOn (Function.uncurry e) {t| t.1 ∈ U}) :
    LiftsOn (fun t : P × K => crest (b t.1) (c t.1) (d t.1) (e t.1) t.2) {t| t.1 ∈ U} := by
  have m := RibbonTheory.liftsOn_saw (D := U) (hd.mono fun _ h => h.1)
  have i : LiftsOn (fun t => integralZ circleZ (e t)) U :=
    LiftsOn.integralZ_finite (he.mono fun _ h => h.1)
  exact ((hb.comp (.fst .id) fun _ h => h).mul
    ((hc.comp (.fst .id) fun _ h => h).mul (m.mono fun _ h => ⟨h, trivial⟩))).add
      (he.sub (i.comp (.fst .id) fun _ h => h))

end crest
end

section
variable [Request] [Design] [Block]

def glint (a z : Pattern KC) (ψ : K) : K := (kip2 (a ψ) (z ψ)).im

def gust (f : K → K) (a z : Pattern KC) (ψ : K) : K :=
  2 * (kip2 (freqTest (f ψ) (a ψ)) (z ψ)).re

namespace Gauge
variable [ArcTheory] [RibbonTheory] {p q s t : ℝ} {f : K → K} {a z : Pattern KC}
    (h : Gauge t f a)
include h

omit [ArcTheory] in
theorem glint_ribbon (hz : Coarse z) : Ribbon 3 (glint a z) :=
  (h.coarse.kip2 hz).im

theorem gust_ribbon (hz : Coarse z) : Ribbon 3 (gust f a z) :=
  (Ribbon.const 2).mul (h.coarse_test.kip2 hz).re

omit [ArcTheory] in
theorem glint_price (hz : Coarse z) (e : Price p z) : Price (p-6) (glint a z) :=
  fun ψ => (price_kip (h.coarse.band ψ) (hz.band ψ) (h.price ψ) (e ψ)).im.mono (by linarith)

theorem gust_price (hz : Coarse z) (e : Price p z) : Price (p-21) (gust f a z) :=
  fun ψ => (two_exact.price.mul (price_kip (h.coarse_test.band ψ) (hz.band ψ)
    (h.price_test ψ) (e ψ)).re).mono (by linarith)

theorem crest_estimate [GenericTheory] [IntegrationTheory] (hz : Coarse z) (e : Price p z)
    {β k : K} (b : Price 0 β) (c : Price (-3) k) :
    Price (p-21) (crest β k (glint a z) (gust f a z)) :=
  crest.price (h.glint_ribbon hz) (h.gust_ribbon hz) b c
    ((h.glint_price hz e).mono (by linarith)) (h.gust_price hz e)

end Gauge

namespace PairWeb

variable [RibbonTheory] [LinChangeTheory] {p q s t : ℝ} {f : Chirps} {a z : Sheets}
    (ha : PairWeb p q s a) (hz : PairWeb p q s z)
include ha hz

theorem glint_reg : Chirps.Reg p (fun j => glint (a j) (z j)) where
  ribbon j := ((ha.web j).kip2 (hz.web j)).im
  flip j ψ := congrArg KC.im ((ha.twin j ψ).kip (hz.twin j ψ) (one_pow _)
    ((ha.web _).band _) ((hz.web _).band _))

variable [ArcTheory]

theorem gust_reg (hf : Chirps.Reg p f) (g : ∀ j, Gauge t (f j) (a j)) :
    Chirps.Reg p (fun j => gust (f j) (a j) (z j)) := by
  have u j := (ha.web j).freqTest (hf.ribbon j) (g j).freq (g j).norm
  refine ⟨fun j => (Ribbon.const 2).mul ((u j).kip2 (hz.web j)).re, fun j ψ => ?_⟩
  have v := (ha.twin j ψ).freq (one_pow _) ((ha.web _).band _) ((ha.web _).band _)
    (f j.rev (ψ + K.pi))
  unfold gust
  rw [v.kip (hz.twin j ψ) (one_pow _) ((u _).band _) ((hz.web _).band _), hf.flip]

theorem crest_reg [IntegrationTheory] (hf : Chirps.Reg p f) (g : ∀ j, Gauge t (f j) (a j))
    (β k : K) :
    Chirps.Reg p (fun j => crest β k (glint (a j) (z j)) (gust (f j) (a j) (z j))) := by
  have m := ha.glint_reg hz
  have n := ha.gust_reg hz hf g
  exact ⟨fun j => crest.ribbon (m.ribbon j) (n.ribbon j),
    fun j => crest.translate (n.ribbon _) (m.flip j) (n.flip j)⟩

end PairWeb

variable [ArcTheory] [RibbonTheory] [KIPTheory] [IntegrationTheory] [GenericTheory]

/-- Frequency row analytic dependence. -/
theorem crest_motion {q} {f : K → K → K} {a z : K → Pattern KC} {β k : K → K}
    (g : ∀ t ∈ delta, Gauge q (f t) (a t)) (w : ∀ t ∈ delta, Coarse (z t))
    (hf : Arc f) (ha : Arc a) (hz : Arc z) (hb : Arc β) (hk : Arc k) :
    Arc (fun t => crest (β t) (k t) (glint (a t) (z t)) (gust (f t) (a t) (z t))) := by
  refine crest.arc hb hk ?_ ?_ (fun _ ht => (g _ ht).glint_ribbon (w _ ht))
    (fun _ ht => (g _ ht).gust_ribbon (w _ ht))
  · exact fun ψ => (arc_kip2 (ha ψ) (hz ψ)
      (fun _ ht => (g _ ht).coarse.integrable_slice ψ)
      (fun _ ht => (w _ ht).integrable_slice ψ)).im
  · exact fun ψ => (Arc.const 2).mul (arc_kip2 (arc_test g hf ha ψ) (hz ψ)
      (fun _ ht => (g _ ht).coarse_test.integrable_slice ψ)
      (fun _ ht => (w _ ht).integrable_slice ψ)).re

end

variable [Request] [Design] [Block] [Loom]

theorem Seat.freq_nil (s : Seat) (β f a) : s.freqRow β f a 0 = 0 := by
  change crest β _ (glint a 0) (gust f a 0) = 0
  have b : glint a 0 = 0 := by ext; simp [glint, kip2_zero_right]
  have c : gust f a 0 = 0 := by ext; simp [gust, kip2_zero_right]
  rw [b, c, crest.nil]

end

/-!
## Row readout at a static opening

Web widths, flip covariance and coarse losses.
-/

section
open ZoomCalc

open Pack

open scoped ComplexConjugate

section
variable [Zoom]

theorem PairWeb.scale {p q s} {a} (h : PairWeb p q s a) (t : K) :
    PairWeb p q s (t • a) :=
  ⟨fun j => (h.web j).const_smul t, fun j ψ => (h.twin j ψ).rsmul t⟩

theorem Bowl.as_std (a : Bowl) (u ψ) : a.std u ψ = qStd a.β (a.f ψ) (u ψ) := rfl

end

variable [Request] [Design] [Block]

theorem coarse_across [RibbonTheory] {u a : Pattern KC} {t}
    (h : Coarse u) (g : Coarse a) (k : Price 0 u) (p : Price t a) :
    Price (t-6) (fun ψ => across (u ψ) (a ψ)) :=
  fun ψ => ((p ψ).mono (by linarith)).sub (((price_kip (h.band ψ) (g.band ψ)
    (k ψ) (p ψ)).smul (k ψ)).mono (by linarith))

namespace Sheets.Reg
variable [RibbonTheory] [LinChangeTheory] {p e} {s} {a b} (h : Sheets.Reg p e s a)
    (g : Sheets.Reg p e s b)
include h g

theorem across (hs : s^2 = 1) :
    Sheets.Reg p e s (fun j ψ => across (a j ψ) (b j ψ)) :=
  ⟨fun j => (h.web j).across (g.web j), fun j ψ => Twin.across (h.flip j ψ)
    (g.flip j ψ) hs ((h.web _).band _) ((g.web _).band _)⟩

theorem real_kip (hs : s^2 = 1) :
    Chirps.Reg p (fun j ψ => (kip2 (a j ψ) (b j ψ)).re) :=
  ⟨fun j => ((h.web j).kip2 (g.web j)).re, fun j ψ => congrArg KC.re (Twin.kip (h.flip j ψ)
    (g.flip j ψ) hs ((h.web _).band _) ((g.web _).band _))⟩

end Sheets.Reg

namespace Seat
variable [Loom]

theorem rows_blank (s : Seat) (x : Vars) (P : Sheaf) {i}
    (e : P (Stem.car i) = 0) :
    s.rawAmp x P i = 0 ∧ s.rawState x P i = 0 ∧
    (s.rows x P).m i = 0 ∧ (s.rows x P).f i = 0 ∧ (s.rows x P).u i = 0 := by
  have a : s.rawAmp x P i = 0 := by rw [rawAmp, e, Line.recover_nil, smul_zero]
  have b : s.rawState x P i = 0 := by
    funext j ψ
    simp only [rawState, a, Bowl.as_std, Pi.zero_apply, qStd_zero, smul_zero]
  simp only [a, b, rows, Pi.zero_apply, kip2_zero_right, KC.zero_re, freq_nil,
    across, alongside, zero_smul, sub_self]
  exact ⟨trivial, trivial, rfl, rfl, rfl⟩

theorem rows_harm_nonzero (s : Seat) (x : Vars) (P : Sheaf) {w}
    (e : (s.rows x P).harm w ≠ 0) :
    Harm w ∧ s.board.Pure w ∧ P w ≠ 0 := by
  simp only [rows] at e
  split_ifs at e with h
  · refine ⟨h.1, h.2, fun hz => e ?_⟩
    funext j ψ
    simp only [rawStateH, rawAmpH, hz, Line.recover_nil, smul_zero, Pi.zero_apply, Bowl.as_std, qStd_zero]
  · exact (e rfl).elim

/-- The geometry and input of row readout. -/
structure Strand (s : Seat) (primary : Bool) (r sat p : ℝ) (z : Vars) (q : ℝ)
    (P : Sheaf) : Prop where
  stop : s.Stop primary r sat p z
  hole : s.Opening primary r sat p z q
  packet : ∃ ext, ext ≤ primary ∧ Sheaf.Fits (s.roof primary (s.atZ z)) ext q P

namespace Strand
variable {s : Seat} {primary : Bool} {r sat p} {z} {q} {P}
    (h : s.Strand primary r sat p z q P)
    {i : Clr} {w : Word} {t : ℝ}
include h

local notation "x" => s.atZ z
local notation "C" => s.roof primary x
local notation "v" => s.venue r sat q

theorem flip (w) : rflip (P w) = P w := h.packet.elim fun _ g => g.2.flip w

theorem lifts : Sheaf.Lifts P := h.packet.elim fun _ g => g.2.lifts

theorem base : (v).Shape s.base := h.stop.payload.base_shape.mono h.hole.ge

theorem actual [PayloadTheory] : (v).Shape x := h.stop.skin.shape.mono h.hole.ge

variable [WallTheory]

theorem shot (nz : P w ≠ 0) : s.board.Positive w := by
  rw [← h.stop.walls.positive]
  exact h.packet.elim fun _ g => g.2.shot nz

theorem off (hi : ¬s.Active i) : P (Stem.car i) = 0 :=
  not_not.mp fun nz => hi ((port_car_positive h.stop.valid.basic i).mp (h.shot nz))

theorem blank (hi : ¬s.Active i) :
    (s.rows x P).m i = 0 ∧ (s.rows x P).f i = 0 ∧ (s.rows x P).u i = 0 :=
  (s.rows_blank _ _ (h.off hi)).2.2

theorem hit (nz : (s.rows x P).harm w ≠ 0) :
    Harm w ∧ UnevenWord w ∧ s.board.Positive w ∧ s.board.Pure w := by
  obtain ⟨a, b, c⟩ := s.rows_harm_nonzero _ _ nz
  exact ⟨a, h.packet.elim (fun _ g => g.2.odd c), h.shot c, b⟩

theorem staves : s.Staves r sat q x := h.stop.walls.staves h.hole.ge h.hole.le

theorem tube (u : s.board.Pure w) : Tube ((v).pw w) ((C).row false w) (P w) :=
  h.packet.elim fun _ g => h.stop.walls.tube h.hole.ge h.hole.le g.1 g.2 u

variable [Kinematics]

/-- Coarse price loss for reading out the envelope. -/
theorem price_unpack {L g} (u : s.board.Pure w)
    (d : TunedPair ((C).row false w) ((v).pw w) r ((v).ew w) s.ell L g)
    (k : Price t (P w)) :
    Price (t-110) (s.ell^2 • L.recover s.ell g (P w)) := by
  have b : (v).pw w ≤ 1.1 := (h.stop.bounds h.hole w).2.2
  exact ((h.stop.ell.price.pow 2).smul (d.price_recover (h.tube u) k)).mono
    (by push_cast; linarith [h.stop.floor])

theorem price_amp (hi : s.Active i) (k : Price t P) :
    Price (t-110) (s.rawAmp x P i) :=
  h.price_unpack (port_car_pure _ i) (h.stop.walls.tuned h.hole hi) (k _)

theorem price_ampH (a : s.board.Positive w) (u : s.board.Pure w) (k : Price t (P w)) :
    Price (t-110) (s.rawAmpH x P w) :=
  h.price_unpack u (h.stop.walls.tunedH h.hole a u) k

variable [PayloadTheory]

theorem amp (hi : s.Active i) :
    PairCut ((v).pc i) r ((v).ec i) (s.rawAmp x P i) :=
  ((h.stop.dock h.hole hi).recover_pair (h.tube (port_car_pure _ i)) (h.flip _)).scale _

theorem ampH (a : s.board.Positive w) (u : s.board.Pure w) :
    PairCut ((v).pw w) r ((v).ew w) (s.rawAmpH x P w) :=
  ((h.stop.dockH h.hole a u).recover_pair (h.tube u) (h.flip _)).scale _

variable [BowlTheory]

section
variable [ArcTheory]

theorem stateH (a : s.board.Positive w) (u : s.board.Pure w) :
    Sheets.Reg ((v).pw w) ((v).ew w) 1 (s.rawStateH x P w) := by
  have b := h.staves.harmonics a u
  have k := h.ampH a u
  have f := b.ribbon.inv_of_exact (fun ψ => (b.freq ψ).2)
  refine ⟨fun j => f.smul_web ((b.std_web (k.web j)).const_smul (conj (s.phase w))), ?_⟩
  intro j ψ
  simp only [rawStateH, Bowl.as_std, h.stop.bowlH_shift]
  exact (((k.twin j ψ).std _ _).csmul (conj (s.phase w))).rsmul _

theorem harm (w) : Sheets.Reg ((v).pw w) ((v).ew w) 1 ((s.rows x P).harm w) := by
  by_cases hz : (s.rows x P).harm w = 0
  · rw [hz]; exact .zero
  obtain ⟨b, _, a, u⟩ := h.hit hz
  simp only [rows, ite_eq_left (And.intro b u)]
  exact h.stateH a u

end

omit [PayloadTheory] in
theorem price_harm (w) (k : Price t (P w)) : Price (t-110) ((s.rows x P).harm w) := by
  by_cases hz : (s.rows x P).harm w = 0
  · rw [hz]; exact Price.zero
  obtain ⟨c, _, a, u⟩ := h.hit hz
  simp only [rows, ite_eq_left (And.intro c u)]
  intro j ψ
  have b := h.staves.harmonics a u
  have l : r ≤ (v).ew w := (h.stop.payload.widths w).1
  exact ((b.freq ψ).2.inv.price.smul ((Price.phase _).conj.smul
    (price_qStd b.beta (b.freq ψ).1 (h.price_ampH a u k j ψ)))).mono (by linarith)

omit [Kinematics] [BowlTheory] in
theorem mf (hi : s.Active i) (j ψ) :
    ExactPrice (2*r-2*(v).ec i) (K.sqrt ((x).m i j ψ) * (x).f i j ψ) := by
  have m := h.stop.slice_mass hi j ψ
  simpa only [zero_div, zero_add] using!
    (m.2.sqrt m.1.le).mul ((h.staves.carriers hi j).freq ψ).2

omit [Kinematics] [BowlTheory] [PayloadTheory] [WallTheory] in
theorem widen (i) : (s.venue r sat p).pc i ≤ (v).pc i :=
  Venue.pc_mono («v» := s.venue r sat p) h.hole.ge i

theorem price_state [MoldTheory] (hi : s.Active i) (k : Price t P) :
    Price (t-110) (s.rawState x P i) := by
  intro j ψ
  have b := h.staves.carriers hi j
  have l : r ≤ (v).ec i := (h.stop.payload.cwidths i).1
  have c : Price 0 (s.tint x i j ψ) := by
    rw [← price_norm_iff, h.stop.hue hi j ψ]
    exact Price.one
  exact ((h.mf hi j ψ).inv.price.smul (c.conj.smul
    (price_qStd b.beta (b.freq ψ).1 (h.price_amp hi k j ψ)))).mono (by linarith)

variable [LinChangeTheory] [RibbonTheory] [ElemTheory] [ArcTheory]

theorem state (i) : Sheets.Reg ((v).pc i) ((v).ec i) (s.sign i) (s.rawState x P i) := by
  by_cases hi : s.Active i
  swap
  · rw [(s.rows_blank _ _ (h.off hi)).2.1]
    exact .zero
  have k := h.amp hi
  have m := h.actual.m i
  have f := h.actual.f i
  constructor
  · intro j
    have b := h.staves.carriers hi j
    have l := (m.ribbon j).root_exact (fun ψ => (h.stop.slice_mass hi j ψ).2)
    exact ((l.mul (f.ribbon j)).inv_of_exact (h.mf hi j)).smul_web
      (((h.stop.skin.tint hi j).mono (h.widen i)).conj.smul_web (b.std_web (k.web j)))
  · intro j ψ y
    simp only [rawState, Bowl.as_std, Menu.bowl, m.flip, f.flip, h.stop.twin_tint hi, Pi.smul_apply]
    rw [(k.twin j ψ).std _ _ y, one_smul]
    have c (a : K) (b : KC) : conj (a • b) = a • conj b := by ext <;> simp
    rw [c, smul_assoc, smul_comm _ (s.sign i)]

theorem m (i) : Chirps.Reg ((v).pc i) ((s.rows x P).m i) :=
  (h.actual.u i).real_kip (h.state i) (h.stop.sign_sq i)

theorem u (i) : Sheets.Reg ((v).pc i) ((v).ec i) (s.sign i) ((s.rows x P).u i) :=
  (h.base.u i).across ((h.actual.u i).across (h.state i) (h.stop.sign_sq i)) (h.stop.sign_sq i)

variable [IntegrationTheory] [MoldTheory]

omit [ElemTheory] in
theorem f (i) : Chirps.Reg ((v).pc i) ((s.rows x P).f i) := by
  by_cases hi : s.Active i
  · exact ((h.stop.pair_amp hi).cut_mono (h.widen i)).crest_reg
      (h.amp hi) (h.actual.f i) (h.stop.gauge hi) _ _
  · rw [(h.blank hi).2.1]
    exact .zero

omit [ElemTheory] [IntegrationTheory] [ArcTheory] [LinChangeTheory] in
theorem mean (i j) : integralZ circleZ ((s.rows x P).f i j) = 0 := by
  by_cases hi : s.Active i
  · exact crest.mean ((h.stop.gauge hi j).glint_ribbon
      (h.stop.coarse_cut h.hole ((h.amp hi).web j)))
  · rw [(h.blank hi).2.1]
    exact circleZ_const _

theorem fit
    (l : ∀ j, LiftsOn (fun t : Word × K × Y => (s.rows x P).harm t.1 j t.2.1 t.2.2)
      {t | IntWord t.1}) :
    (v).Fit (s.rows x P) where
  m := h.m
  u := h.u
  f := h.f
  mean := h.mean
  off hi := ⟨(h.blank hi).1, (h.blank hi).2.1, (h.blank hi).2.2, rfl⟩
  geo _ := rfl
  shot := h.hit
  harm := h.harm
  lifts := l

omit [IntegrationTheory] [MoldTheory] in
theorem state_coarse (i j) : Coarse (s.rawState x P i j) :=
  h.stop.coarse_web h.hole ((h.state i).web j)

theorem price [GenericTheory] (k : Price t P) : Price (t - 150) (s.rows x P) := by
  have f (i) : Price (t-150) ((s.rows x P).m i) ∧ Price (t-150) ((s.rows x P).f i) ∧
      Price (t-150) ((s.rows x P).u i) := by
    by_cases hi : s.Active i
    swap
    · rw [(h.blank hi).1, (h.blank hi).2.1, (h.blank hi).2.2]
      exact ⟨Price.zero, Price.zero, Price.zero⟩
    have u j := h.stop.coarse_web h.hole ((h.actual.u i).web j)
    have m := h.stop.skin
    have a j := h.state_coarse i j
    have b := h.price_state hi k
    refine ⟨fun j ψ => (price_kip ((u j).band ψ) ((a j).band ψ) (m.u_price i j ψ)
      (b j ψ)).re.mono (by linarith), fun j => ?_, fun j => ?_⟩
    · exact ((h.stop.gauge hi j).crest_estimate
        (h.stop.coarse_cut h.hole ((h.amp hi).web j))
        (h.price_amp hi k j) (h.stop.price.2.2 i)
        ((two_exact.price.neg.div (h.stop.ell.pow 2).low).mono
          (by push_cast; linarith [h.stop.top_r, port_top]))).mono (by linarith)
    · exact (coarse_across (h.stop.coarse_web h.hole ((h.base.u i).web j))
        ((u j).across (a j)) (h.stop.u i j)
        (coarse_across (u j) (a j) (m.u_price i j) (b j))).mono (by linarith)
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2,
    Price.zero, Price.zero, Price.zero, fun w => (h.price_harm w (k w)).mono (by linarith)⟩

end Strand
end Seat

end

/-!
## Joint row readout

Liftability in families, guarding on nonzero packet labels.
-/

section
open ZoomCalc

open Pack

variable [Request] [Design] [Block] [Loom]

namespace Seat

variable {P R : Type} [Reps P R] {U : Set P}

structure Net (U : Set P) (s : P → Seat) (primary : Bool) (z : P → Vars)
    (a : P → Sheaf) : Prop where
  seat : Joint s U
  disp : Vars.Joint z U
  packet : Sheaf.Joint a U
  strand : ∀ t ∈ U, ∃ r sat p q, (s t).Strand primary r sat p (z t) q (a t)

namespace Net
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

variable {s : P → Seat} {primary : Bool} {z} {a}
    (h : Net U s primary z a)
include h

theorem hall : Hall U s primary z :=
  ⟨fun t ht => let ⟨_, _, _, _, g⟩ := h.strand t ht; ⟨_, _, _, g.stop⟩, h.seat, h.disp⟩

theorem comp {Q S : Type} [Reps Q S] {V : Set Q} {f : Q → P} (l : LiftsOn f V)
    (m : Set.MapsTo f V U) :
    Net V (fun t => s (f t)) primary (fun t => z (f t)) (fun t => a (f t)) :=
  ⟨h.seat.port_comp l m, h.disp.port_comp l m, h.packet.compJ l m, fun _ ht => h.strand _ (m ht)⟩

theorem mono {V} (m : V ⊆ U) : Net V s primary z a :=
  h.comp .id fun _ ht => m ht

local notation "x[" t "]" => Seat.atZ (s t) (z t)
local notation "y[" t "]" => Seat.rows (s t) x[t] (a t)

variable {w : P → Word}

theorem fiber (l : LiftsOn w U) (k : ∀ t ∈ U, IntWord (w t)) :
    LiftsOn (fun t : P × Sp => a t.1 (w t.1) t.2) {t| t.1 ∈ U} :=
  h.packet.comp (.pair (.fst .id) (.pair (l.comp (.fst .id) fun _ ht => ht) (.snd .id)))
    fun _ ht => ⟨ht, k _ ht⟩

variable [WallTheory]

theorem guard [IntegrationTheory] [GenericTheory] [FitKit.Core] (l : LiftsOn w U) (k : ∀ t ∈ U, IntWord (w t)) :
    Guard (fun t => a t (w t)) U := by
  refine Guard.rad ((h.fiber l k).mono fun _ ht => ht.1) (-10) ?_
  intro t ht
  obtain ⟨_, _, _, _, g⟩ := h.strand t ht
  obtain ⟨_, le, f⟩ := g.packet
  have d := g.stop.walls.board.1.up (g.stop.aperture.trans g.hole.ge) g.hole.le
  exact ((f.plain (d.buffered le)).band _).band.support

variable [KIPTheory] [Kinematics]

section
variable (l : LiftsOn w U) (pos : ∀ t ∈ U, (s t).board.Positive (w t))
    (u : ∀ t ∈ U, (s t).board.Pure (w t))
include l pos u

theorem rawAmpH (j) :
    LiftsOn (fun t : P × K × Y => (s t.1).rawAmpH x[t.1] (a t.1) (w t.1) j t.2.1 t.2.2)
      {t| t.1 ∈ U} := by
  simp only [Seat.rawAmpH, Pi.smul_apply]
  refine ((h.seat.menu.ell.comp (.fst .id) fun _ ht => ht).pow 2).smul ?_
  refine (h.hall.rampH l pos).recover
    (a := fun t => a t (w t)) (h.fiber l fun _ ht => (pos _ ht).1.1.int) ?_ j
  intro t ht
  obtain ⟨_, _, _, _, g⟩ := h.strand t ht
  refine ⟨_, _, _, _, g.stop.walls.tunedH g.hole (pos t ht) (u t ht), ?_, g.tube (u t ht)⟩
  rw [abs_of_nonneg (by linarith [g.stop.floor])]
  linarith [g.stop.top_r, port_top, (g.stop.bounds g.hole (w t)).2.2]

local notation "B[" t "]" => Menu.bowlH (Seat.toMenu (s t)) x[t] (w t)

theorem stateH (j) :
    LiftsOn (fun t : P × K × Y => (s t.1).rawStateH x[t.1] (a t.1) (w t.1) j t.2.1 t.2.2)
      {t| t.1 ∈ U} := by
  have d t (ht : t ∈ U) (ψ) : (B[t]).β ≠ 0 ∧ 0 < (B[t]).f ψ :=
    let ⟨_, _, _, _, g⟩ := h.strand t ht
    let b := g.staves.harmonics (pos t ht) (u t ht)
    ⟨b.beta.ne_zero, (b.freq ψ).1⟩
  have f := h.hall.freqH l
  simp only [rawStateH, Bowl.as_std, Pi.smul_apply]
  refine LiftsOn.smul (LiftsOn.inv ?_ ?_) (LiftsOn.smul ?_ ?_)
  · zmove [f]; zside
  · exact fun _ ht => (d _ ht _).2.ne'
  · zmove [h.hall.phase l]; zside
  · apply wall_std
    · zmove [h.hall.β l pos]; zside
    · zmove [f]; zside
    · exact fun _ ht => d _ ht _
    · zmove [h.rawAmpH l pos u j]; zside
    · exact .snd (.snd .id)

end

section
variable [FitKit.Core] [IntegrationTheory] [GenericTheory] [BowlTheory]

theorem rowH (l : LiftsOn w U) (k : ∀ t ∈ U, IntWord (w t)) (j)
    {b : P → K × Y} (lb : LiftsOn b U) :
    LiftsOn (fun t => (y[t]).harm (w t) j (b t).1 (b t).2) U := by
  refine (h.guard l k).lifts 110 ?_ ?_
  · have c := (Check.harm l k).and (h.hall.pure l k)
    refine (c.comp .id (fun _ ht => ht.1)).on ?_ ?_
    · let V := {t | (t ∈ U ∧ a t (w t) ≠ 0) ∧ Harm (w t) ∧ (s t).board.Pure (w t)}
      have m : V ⊆ U := fun _ ht => ht.1.1
      have pos t (ht : t ∈ V) : (s t).board.Positive (w t) :=
        let ⟨_, _, _, _, g⟩ := h.strand t (m ht)
        g.shot ht.1.2
      have ll := (h.mono m).stateH (l.mono m) pos (fun _ ht => ht.2.2) j
      refine (ll.comp (.pair .id (lb.mono m)) (fun _ ht => ht)).congr fun t ht => ?_
      simp only [rows, ite_eq_left ht.2]
    · intro t ht e
      simp only [rows, ite_eq_right e]
      rfl
  · intro t ht q p
    obtain ⟨_, _, _, _, g⟩ := h.strand t ht
    exact g.price_harm _ p j _ _

theorem row_jointH (j) :
    LiftsOn (fun t : P × Word × K × Y => (y[t.1]).harm t.2.1 j t.2.2.1 t.2.2.2)
      {t| t.1 ∈ U ∧ IntWord t.2.1} :=
  (h.comp (V := {t : P × Word × K × Y | t.1 ∈ U ∧ IntWord t.2.1}) (.fst .id) (fun _ ht => ht.1)).rowH
    (.fst (.snd .id)) (fun _ ht => ht.2) j (.snd (.snd .id))

end

variable [PayloadTheory]

section
variable {i : Clr} (hi : ∀ t ∈ U, (s t).Active i)
include hi

theorem rawAmp (j) :
    WallLet U (fun t => (s t).rawAmp x[t] (a t) i j) := by
  refine .web ?_ ?_
  · simp only [Seat.rawAmp, Pi.smul_apply]
    refine ((h.seat.menu.ell.comp (.fst .id) fun _ ht => ht).pow 2).smul ?_
    refine (h.hall.ramp i).recover (a := fun t => a t (Stem.car i))
      (h.fiber (.const _) (fun _ _ => (port_car_short i).int)) ?_ j
    intro t ht
    obtain ⟨_, _, _, _, g⟩ := h.strand t ht
    refine ⟨_, _, _, _, g.stop.walls.tuned g.hole (hi t ht), ?_, g.tube (port_car_pure _ i)⟩
    rw [abs_of_nonneg (by linarith [g.stop.floor])]
    unfold Venue.pc
    linarith [g.stop.top_r, port_top, (g.stop.bounds g.hole (Stem.car i)).2.2]
  · intro t ht
    obtain ⟨_, _, _, _, g⟩ := h.strand t ht
    exact ⟨_, _, _, le_rfl, g.stop.coarse_cut g.hole ((g.amp (hi t ht)).web j)⟩

variable [BowlTheory] [MoldTheory]

theorem state_active (j) :
    LiftsOn (fun t : P × K × Y => (s t.1).rawState x[t.1] (a t.1) i j t.2.1 t.2.2)
      {t| t.1 ∈ U} := by
  have f := h.hall.actual.f i j
  simp only [rawState, Bowl.as_std, Menu.bowl, Pi.smul_apply]
  refine LiftsOn.smul (LiftsOn.inv ?_ ?_) (LiftsOn.smul ?_ ?_)
  · zmove [f, h.hall.actual.m]; zside
  · intro t ht
    obtain ⟨_, _, _, _, g⟩ := h.strand _ ht
    exact (g.mf (hi _ ht) _ _).ne_zero
  · zmove [h.hall.tint hi j]; zside
  · apply wall_std
    · zmove [h.seat.menu.β]; zside
    · zmove [f]; zside
    · intro t ht
      obtain ⟨_, _, _, _, g⟩ := h.strand _ ht
      have b := g.staves.carriers (hi _ ht) j
      exact ⟨b.beta.ne_zero, (b.freq _).1⟩
    · zmove [(h.rawAmp hi j).lifts]; zside
    · exact .snd (.snd .id)

end

variable [BowlTheory] [MoldTheory] [ArcTheory] [RibbonTheory]

theorem state [ElemTheory] [LinChangeTheory] (i j) :
    WallLet U (fun t => (s t).rawState x[t] (a t) i j) := by
  refine .web ?_ ?_
  · refine ((h.hall.active i).comp (.fst .id) (fun _ ht => ht)).on ?_ ?_
    · have g := h.mono (V := {t ∈ U | (s t).Active i}) (fun _ ht => ht.1)
      exact g.state_active (fun _ ht => ht.2) j
    · intro t ht e
      obtain ⟨_, _, _, _, g⟩ := h.strand _ ht
      rw [((s t.1).rows_blank _ _ (g.off e)).2.1]; rfl
  · intro t ht
    obtain ⟨_, _, _, _, g⟩ := h.strand t ht
    exact ⟨_, _, _, le_rfl, g.state_coarse i j⟩

variable [GenericTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem f_active {i} (hi : ∀ t ∈ U, (s t).Active i) (j) :
    LiftsOn (fun t : P × K => (y[t.1]).f i j t.2) {t| t.1 ∈ U} := by
  have m := h.hall.amp hi j
  have k := h.rawAmp hi j
  have g t ht := h.strand t ht
  have n := m.test (h.hall.actual.f i j) (fun t ht =>
    let ⟨_, _, _, _, b⟩ := g t ht
    ⟨_, b.stop.gauge (hi t ht) j⟩)
  have c : LiftsOn (fun t => -2/(s t).ell^2) U :=
    (LiftsOn.const _).div (h.seat.menu.ell.pow 2) fun t ht =>
      let ⟨_, _, _, _, b⟩ := g t ht
      pow_ne_zero _ b.stop.ell.ne_zero
  exact crest.lifts (d := fun t => glint ((s t).amp x[t] i j) ((s t).rawAmp x[t] (a t) i j))
    (e := fun t => gust ((x[t]).f i j) ((s t).amp x[t] i j) ((s t).rawAmp x[t] (a t) i j))
    (h.seat.menu.β.apply i) c (m.kip k).im ((LiftsOn.const 2).mul (n.kip k).re)

theorem rows [ElemTheory] [LinChangeTheory] [FitKit.Core] :
    Vars.Joint (fun t => y[t]) U where
  harm := h.row_jointH
  nu := .const _
  geo := .const _
  b := .const _
  m i j := ((h.hall.u i j).kip (h.state i j)).re
  u i j := ((h.hall.base_u i j).across ((h.hall.u i j).across (h.state i j))).lifts
  f i j := by
    refine ((h.hall.active i).comp (.fst .id) (fun _ ht => ht)).on ?_ ?_
    · have g := h.mono (V := {t ∈ U | (s t).Active i}) (fun _ ht => ht.1)
      exact g.f_active (fun _ ht => ht.2) j
    · intro t ht e
      obtain ⟨_, _, _, _, g⟩ := h.strand _ ht
      rw [(g.blank e).2.1]; rfl

end Net

namespace Strand

variable {s : Seat} {primary r sat p z q a}
    (g : s.Strand primary r sat p z q a)
include g

theorem net : Net U (fun _ => s) primary (fun _ => z) (fun _ => a) where
  seat := g.stop.hall.seat
  disp := g.stop.hall.disp
  packet := g.lifts.comp (.snd .id) fun _ ht => ht.2
  strand _ _ := ⟨_, _, _, _, g⟩

variable [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [IntegrationTheory] [GenericTheory] [KIPTheory] [FitKit.Core]
variable [LinChangeTheory] [RibbonTheory] [ElemTheory] [ArcTheory]

theorem rows_fit : (s.venue r sat q).Fit (s.rows (s.atZ z) a) :=
  g.fit fun j =>
    (g.net (U := {t : Word × K × Y | IntWord t.1})).rowH
      (.fst .id) (fun _ ht => ht) j (.snd .id)

end Strand
end Seat

end

/-!
## Rows in motion

Analytic dependence during a slow motion.
-/

section
open ZoomCalc

open Pack

variable [Request] [Design] [Block]

theorem coarse_kip_arc [KIPTheory] [RibbonTheory]
    {u a : K → Pattern KC} (h : Arc u) (k : Arc a)
    (b : ∀ t ∈ delta, Coarse (u t)) (d : ∀ t ∈ delta, Coarse (a t)) (ψ) :
    Arc (fun t => kip2 (u t ψ) (a t ψ)) :=
  arc_kip2 (h ψ) (k ψ) (fun _ ht => (b _ ht).integrable_slice _)
    (fun _ ht => (d _ ht).integrable_slice _)

theorem coarse_across_arc [KIPTheory] [RibbonTheory]
    {u a : K → Pattern KC} (h : Arc u) (k : Arc a)
    (b : ∀ t ∈ delta, Coarse (u t)) (d : ∀ t ∈ delta, Coarse (a t)) :
    Arc (fun t ψ => across (u t ψ) (a t ψ)) :=
  fun ψ y => (k ψ y).sub ((coarse_kip_arc h k b d ψ).smul' (h ψ y))

section
variable [BowlTheory] [ArcTheory]
theorem coarse_std_arc {a : K → Bowl} {u : K → Pattern KC} {p r e}
    (le : r ≤ e) (b : Drift 290 (fun t => (a t).β))
    (f : ∀ ψ, Drift 290 (fun t => (a t).f ψ))
    (w : ∀ t ∈ delta, (a t).Fit p r e)
    (c : ∀ t ∈ delta, Coarse (u t)) (h : Arc u) :
    Arc (fun t => (a t).std (u t)) ∧ (∀ ψ, Arc (fun t => ((a t).f ψ)⁻¹)) := by
  constructor
  · intro ψ
    exact (BowlTheory.arc_pair (p := 3) (q := 3) (d := e-r) (by norm_num)
      (fun t ht => ⟨(w t ht).beta, ((w t ht).freq ψ).1,
        by rw [show -2*(e-r)=2*r-2*e by ring]; exact ((w t ht).freq ψ).2, (c t ht).band ψ⟩)
      b.arc (f ψ).arc (h ψ) (fun t ht =>
        ⟨(b.osc t ht).mono (by norm_num), ((f ψ).osc t ht).mono (by linarith)⟩)).1
  · exact fun ψ => ((f ψ).inv (fun _ ht => ((w _ ht).freq ψ).2)).arc
end

variable [Loom]

namespace Seat

/-- A packet carried along a course. -/
structure Shuttle (s : K → Seat) (primary : Bool) (r sat p : ℝ) (z : K → Vars)
    (lam : K → K) (P : K → Sheaf) : Prop extends Course s primary r sat p z lam where
  arc : Arc P
  packet : ∀ t ∈ delta, ∃ ext, ext ≤ primary ∧
    Sheaf.Fits ((s t).roof primary ((s t).atZ (z t))) ext 1.1 (P t)

omit [Loom] in
private theorem mirror {f : K → KC} (h : Arc f) : Arc (fun t => starRingEnd KC (f t)) := by
  simpa only [arc_kc_iff, KC.conj_re, KC.conj_im] using And.intro h.re h.im.neg

namespace Shuttle

variable {s primary r sat p z lam P}
    (h : Shuttle s primary r sat p z lam P)
    {w : Word} {i : Clr}
include h

local notation "x[" t "]" => Seat.atZ (s t) (z t)
local notation "v" => Seat.venue (s 0) r sat 1.1

theorem strand (t) (ht : t ∈ delta) : (s t).Strand primary r sat p (z t) 1.1 (P t) :=
  ⟨h.stop t ht, (h.stop t ht).panorama, h.packet t ht⟩

variable [WallTheory] [ArcTheory] [Kinematics]

theorem rawAmpH (hp : (s 0).board.Positive w) (hu : (s 0).board.Pure w) :
    Arc (fun t => (s t).rawAmpH x[t] (P t) w) := by
  have k := (h.slingH hp hu).recover
    (fun t ht => (h.strand t ht).tube (h.pure hp hu t ht).2) (h.arc w)
  exact fun j ψ y => (h.ell.arc.pow _).smul (k j ψ y)

theorem rawAmp (hi : (s 0).Active i) :
    Arc (fun t => (s t).rawAmp x[t] (P t) i) := by
  have k := (h.sling hi).recover
    (fun t ht => (h.strand t ht).tube (port_car_pure _ i)) (h.arc _)
  exact fun j ψ y => (h.ell.arc.pow _).smul (k j ψ y)

variable [ElemTheory] [PayloadTheory] [BowlTheory]

theorem harm : Arc (fun t => ((s t).rows x[t] (P t)).harm) := by
  intro w
  by_cases e : Harm w ∧ (s 0).board.Positive w ∧ (s 0).board.Pure w
  swap
  · refine (Arc.const 0).congr fun t ht => Eq.symm (not_not.mp fun nz => e ?_)
    obtain ⟨a, _, b, c⟩ := (h.strand t ht).hit nz
    exact ⟨a, h.sway.persist ht zero_mem_delta b c⟩
  obtain ⟨a, b, c⟩ := e
  have m := h.pure b c
  suffices Arc (fun t => (s t).rawStateH x[t] (P t) w) from
    this.congr fun t ht => (ite_eq_left ⟨a, (m t ht).2⟩).symm
  intro j
  obtain ⟨u, f⟩ := coarse_std_arc (a := fun t => (s t).bowlH x[t] w) (p := (v).pw w)
    (h.here.payload.widths w).1 (h.sway.betaH w) (h.sway.fH b.1.1)
    (fun t ht => (h.strand t ht).staves.harmonics (m t ht).1 (m t ht).2)
    (fun t ht => (h.stop t ht).coarse_cut (h.strand t ht).hole
      (((h.strand t ht).ampH (m t ht).1 (m t ht).2).web j)) (h.rawAmpH b c j)
  exact fun ψ y => (f ψ).smul ((mirror (h.sway.phase b.1.1.price)).smul' (u ψ y))

variable [MoldTheory]

theorem state (i) : Arc (fun t => (s t).rawState x[t] (P t) i) := by
  by_cases hi : (s 0).Active i
  swap
  · exact (Arc.const 0).congr fun t ht =>
      ((s t).rows_blank _ _ ((h.strand t ht).off (mt (h.sway.active ht i).mp hi))).2.1.symm
  have k := h.active hi
  intro j ψ
  obtain ⟨u, _⟩ := coarse_std_arc (a := fun t => (s t).bowl x[t] i j) (p := (v).pc i)
    (h.here.payload.cwidths i).1 (h.sway.beta i) (h.sway.f i j)
    (fun t ht => (h.strand t ht).staves.carriers (k t ht) j)
    (fun t ht => (h.stop t ht).coarse_cut (h.strand t ht).hole
      (((h.strand t ht).amp (k t ht)).web j)) (h.rawAmp hi j)
  have l := arc_root (h.actual.1 i j ψ) (fun t ht => ((h.stop t ht).slice_mass (k t ht) j ψ).2)
  have m := (l.mul (h.actual.2.1 i j ψ)).inv
    (p := 2*r-2*(v).ec i) (fun t ht => ((h.strand t ht).mf (k t ht) j ψ).price)
    ((h.strand _ zero_mem_delta).mf hi j ψ).low
  exact fun y => m.smul ((mirror (h.tint i j ψ)).smul' (u ψ y))

variable [RibbonTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]

theorem f : Arc (fun t => ((s t).rows x[t] (P t)).f) := by
  intro i
  by_cases hi : (s 0).Active i
  swap
  · exact (Arc.const 0).congr fun t ht =>
      ((h.strand t ht).blank (mt (h.sway.active ht i).mp hi)).2.1.symm
  intro j
  have k := h.active hi
  have g : Arc (fun t => -2/(s t).ell^2) := by
    simp only [div_eq_mul_inv]
    exact (Arc.const _).mul h.recip2.arc
  exact crest_motion (q := 2*r-2*(v).ec i)
    (fun t ht => (h.stop t ht).gauge (k t ht) j)
    (fun t ht => (h.stop t ht).coarse_cut (h.strand t ht).hole
      (((h.strand t ht).amp (k t ht)).web j))
    (h.actual.2.1 i j) (h.amp i j) (h.rawAmp hi j) (h.sway.beta i).arc g

theorem rows [LinChangeTheory] : Arc (fun t => (s t).rows x[t] (P t)) := by
  have w i j t ht := (h.stop t ht).coarse_web (h.strand t ht).hole
    (((h.strand t ht).actual.u i).web j)
  have a i j t ht := (h.strand t ht).state_coarse i j
  have x' i j := h.actual.2.2.1 i j
  refine ⟨fun i j ψ => (coarse_kip_arc (x' i j) (h.state i j) (w i j) (a i j) ψ).re,
    h.f, ?_, Arc.const 0, Arc.const 0, Arc.const 0, h.harm⟩
  exact fun i j => coarse_across_arc (h.seat.2.2.2.1 i j)
    (coarse_across_arc (x' i j) (h.state i j) (w i j) (a i j))
    (fun t ht => (h.stop t ht).coarse_web (h.strand t ht).hole
      (((h.strand t ht).base.u i).web j))
    (fun t ht => (w i j t ht).across (a i j t ht))

end Shuttle
end Seat

end

/-!
## Frame and analytic seam

Collecting the static and width results.
-/

section
open ZoomCalc

open Pack

variable [Request] [Design] [Block] [Loom]

namespace Seat

section
variable [RibbonTheory]

/-- Projection onto redundant chart rows. -/
def shelf (s : Seat) : Vars →ₗ[K] Vars where
  toFun := s.excess
  map_add' a b := by
    apply Vars.ext
    case u =>
      funext i j ψ
      simp only [Vars.add_u, excess, Pi.add_apply, alongside, kip2_add_right, add_smul]
    all_goals simp [excess]
  map_smul' t a := by
    apply Vars.ext
    case u =>
      funext i j ψ
      simp only [Vars.smul_u, excess, Pi.smul_apply, alongside, kip2_real_right, smul_assoc]
      rfl
    all_goals simp [excess]

variable {s : Seat} {primary r sat} (h : s.Sound primary r sat)
include h

theorem Sound.excess_fit [LinChangeTheory] {q} (l : r ≤ q) {a}
    (b : (s.venue r sat q).Fit a) :
    (s.venue r sat q).Fit (s.excess a) :=
  { (Venue.Fit.zero (v := s.venue r sat q)) with
    u := fun i =>
      let x := (h.shape.mono l).u i
      let y := b.u i
      ⟨fun j => (x.web j).alongside (y.web j),
        fun j ψ => Twin.alongside (x.flip j ψ) (y.flip j ψ) (h.sign_sq i)
          ((x.web _).band _) ((y.web _).band _)⟩
    off := fun hi => ⟨rfl, rfl, by simp [excess, (h.shape.off hi).2.2.1, alongside]; rfl, rfl⟩ }

omit h in
theorem Stop.excess_price {p z} (g : s.Stop primary r sat p z) {a t}
    (b : (s.venue r sat p).Fit a) (k : Price t a) :
    Price (t-3) (s.excess a) := by
  refine ⟨Price.zero, Price.zero, ?_, Price.zero, Price.zero, Price.zero, Price.zero⟩
  intro i j ψ
  have u := g.u i j ψ
  obtain ⟨l, _, w⟩ := g.payload.cwidths i
  exact ((price_kip ((g.payload.base_shape.u i).web j |>.band ψ)
    (((b.u i).web j).band ψ) u (k.2.2.1 i j ψ)).smul u).mono
      (by linarith [g.floor, port_top])

end

theorem Course.excess [KIPTheory] [RibbonTheory] {s primary r sat p z lam}
    (h : Course s primary r sat p z lam) :
    Arc (fun t => (s t).excess (z t)) := by
  refine ⟨.const _, .const _, ?_, .const _, .const _, .const _, .const _⟩
  intro i j ψ y
  have k := h.seat.2.2.2.1 i j ψ
  exact (arc_kip2 k (h.disp.2.2.1 i j ψ)
    (fun _ ht => (((h.stop _ ht).shape.u i).web j).integrable_slice ψ)
    (fun _ ht => (((h.stop _ ht).visit.u i).web j).integrable_slice ψ)).smul' (k y)

variable [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [ArcTheory] [ElemTheory] [RibbonTheory] [LinChangeTheory]
variable [KIPTheory] [IntegrationTheory] [GenericTheory] [FitKit.Core]
variable [Through] [CellarTheory] [BarTheory]

namespace Ledger

variable {s : Seat} {primary r sat p z lam} (h : s.Ledger primary r sat p z lam)
include h

local notation "x" => s.atZ z
local notation "Op" => s.Opening primary r sat p z

omit [Through] [CellarTheory] [BarTheory] in
theorem window {q} (g : Op q) : s.Window primary r sat p x q where
  tuned := h.toStop.walls.tuned g
  tunedH := h.toStop.walls.tunedH g
  waves := (h.fits g).X
  tube := h.toStop.walls.tube g.ge g.le
  rows e k := Strand.rows_fit ⟨h.toStop, g, _, e, k⟩

omit [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
  [ArcTheory] [ElemTheory] [RibbonTheory] [LinChangeTheory]
  [KIPTheory] [IntegrationTheory] [GenericTheory] in
theorem strand {q} (g : Op q) : s.Strand primary r sat p z q (s.raw lam x) :=
  ⟨h.toStop, g, _, Bool.false_le _, h.raw_fit g⟩

omit [KIPTheory] in
theorem price_eqn (lock) : Price (-(c 26 : ℝ) - 200) (s.eqn lock lam z) := by
  have m := (h.strand h.toStop.panorama).price h.raw_price
  have k := h.toStop.excess_price h.visit.toFit h.visit.small.price
  exact ((m.mono (by price [])).add ((h.control_price lock).mono (by price []))).add
    (k.mono (by
      change _ ≤ 10^8 * (auxTop - r) - 3
      have := h.toStop.top_r
      price [this]))

theorem frame : s.Frame primary r sat p z lam where
  view := h.view
  mass := h.sigma
  window := h.window
  bud := h.fits
  raw := h.raw_fit
  eqn g lock :=
    (((h.strand g).rows_fit).add (h.control_fit lock)).add
      (h.toSound.excess_fit (h.aperture.trans g.ge) (h.visit.toFit.mono g.ge))
  price lock :=
    ⟨h.form.mono (by price []), h.knobs.mono (by price []),
      (h.price_eqn lock).mono (by price [])⟩

end Ledger

variable [KGeom]

theorem Course.eqn {s primary r sat p z lam} (h : Course s primary r sat p z lam) (lock) :
    Arc (fun t => (s t).eqn lock (lam t) (z t)) := by
  obtain ⟨_, ra, c⟩ := h.innards
  have u := Shuttle.rows ⟨h, ra, fun t ht => ((h.log t ht).strand (h.stop t ht).panorama).packet⟩
  unfold Seat.eqn
  exact Gauze.arc fun e => by
    simpa only [e.add] using ((e.arc u).add (e.arc (c lock))).add (e.arc h.excess)

variable [MomentTheory] [TubeTheory]

theorem port_joint [TransferTheory] [FilterTheory]
    {P R : Type} [Reps P R] {U : Set P} {s : P → Seat} {primary z lam}
    (h : ∀ t ∈ U, ∃ r sat p, (s t).Stop primary r sat p (z t) ∧ (s t).Permit sat p (lam t))
    (k : Seat.Joint s U) (d : Vars.Joint z U) (l : LiftsOn lam U) :
    Vars.Joint (fun t => (s t).atZ (z t)) U ∧
    Stem.Joint (fun t => (s t).form primary (lam t) ((s t).atZ (z t))) U ∧
    LiftsOn (fun t => (s t).knobs ((s t).atZ (z t))) U ∧
    ∀ lock, Vars.Joint (fun t => (s t).eqn lock (lam t) (z t)) U := by
  choose r sat p g using h
  have a : Hall U s primary z := ⟨fun _ ht => ⟨_, _, _, (g _ ht).1⟩, k, d⟩
  have b t ht := (g t ht).1.ledger (g t ht).2
  obtain ⟨kn, ra, c⟩ := a.innards l fun _ ht => ⟨_, _, _, b _ ht⟩
  have n := Net.rows ⟨k, d, ra, fun t ht => ⟨_, _, _, _,
    (b t ht).strand (g t ht).1.panorama⟩⟩
  exact ⟨a.actual, a.form l, kn, fun lock => (n.add (c lock)).add a.excess⟩

end Seat

end

/-!
## Weighted balls around visits

Passing to slopes, including joint liftability of derivatives.
-/

open ZoomCalc

open Pack

open Engine
open Filter

section
variable [Zoom] [ArcTheory] {E F : Type}
variable [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]
variable [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Gauze F]
variable {W : Wallet E} {V : Wallet F} {a b q t : ℝ} {f : E → F} {o v : E}

theorem port_secant (h : OnBall W V a b f o) (k : W q v) (l : a ≤ t+q) :
    Price (b+2*(q-a)+t)
      (difZ f o v - (mon t)⁻¹ • (f (o + mon t • v) - f o)) := by
  have u := k.smul (.mon t)
  have m := Wallet.add_mem_ball Wallet.ball_self (o := o) (u.mono l)
  have g := h.remainder m Wallet.ball_self (p := t+q) (by rwa [add_sub_cancel_left])
  rw [add_sub_cancel_left, h.difZ_smul Wallet.ball_self k.has] at g
  have d := (g.price.sub_symm)
  have e := (ExactPrice.mon t).inv.price.smul d
  rw [smul_sub, inv_smul_smul₀ (mon_pos t).ne'] at e
  exact e.mono (by linarith)
end

section
variable [Zoom] (p : Prop)

def toll (t : K) := t ≠ 0 → p

theorem toll_solid : Solid (toll p) where
  zero := fun h => (h rfl).elim
  add {a _} h k hz := by
    by_cases z : a = 0
    · rw [z, zero_add] at hz
      exact k hz
    · exact h z
  smul h t hz := h fun z => hz (by rw [z, smul_zero])
  priced _ := exists_price _
  closed := by
    intro x g hz
    by_contra h
    refine hz (eq_of_price fun q => ?_)
    obtain ⟨t, m, k⟩ := g q
    rwa [← show t = 0 from not_not.mp fun e => h (m e)]
end

variable [Request] [Design] [Block] [Loom]

namespace Seat

variable [RibbonTheory] [IntegrationTheory] [GenericTheory]

section
variable (s : Seat) (r sat p : ℝ)

/-- Wallet on shape variables. -/
def purse : Wallet Vars :=
  ⟨_, (Venue.port_room (s.venue r sat p)).cash⟩

/-- Wallet on variations including occupation. -/
def satchel : Wallet (K × Vars) :=
  (toll_solid (s.Active 0 ∧ sat ≤ p)).wallet.prod (s.purse r sat p)

end

variable {s : Seat} {primary : Bool} {r sat p q : ℝ} {z : Vars} {a : K × Vars}

local notation "v" => s.venue r sat p
local notation "S" => s.satchel r sat p
local notation "D" => Wallet.ball (s.satchel r sat p) 300 (0, z)

theorem carry {t} (m : toll (s.Active 0 ∧ sat ≤ p) a.1) (b : (v).Fit a.2)
    (k : Price t a) : S t a :=
  ⟨⟨m, k.1⟩, b, k.2⟩

theorem sup_has {y} (b : (v).Fit y) {x} (m : toll (s.Active 0 ∧ sat ≤ p) x) :
    (S).Has (x, y) := by
  obtain ⟨t, k⟩ := (Venue.port_room _).finite b
  obtain ⟨u, g⟩ := exists_price x
  exact (carry m b ⟨g.mono (min_le_left u t), k.mono (min_le_right ..)⟩).has

theorem carry_zero {y t} (b : (v).Fit y) (k : Price t y) : S t (0, y) :=
  carry (toll_solid _).zero b ⟨Price.zero, k⟩

theorem has_zero {y} (b : (v).Fit y) : (S).Has (0, y) :=
  sup_has b (toll_solid _).zero

theorem satchel_permit (b : a ∈ D) : s.Permit sat p a.1 := by
  rw [Wallet.mem_ball] at b
  have k := b.1
  rw [Prod.fst_sub, sub_zero] at k
  exact ⟨k.2.high (by norm_num), k.1⟩

variable [ArcTheory]

namespace Stop

variable (g : s.Stop primary r sat p z)
include g

theorem persist (b : a ∈ D) :
    s.Stop primary r sat p a.2 ∧
    (∀ {q}, s.Opening primary r sat p z q → s.Opening primary r sat p a.2 q) := by
  rw [Wallet.mem_ball] at b
  have k := g.port_near b.2.1 (b.2.2.mono (by norm_num))
  rw [Prod.snd_sub, add_sub_cancel] at k
  exact ⟨k.1, fun o => ⟨o.ge, o.le, o.wide.imp_right k.2⟩⟩

end Stop

variable [KGeom] [WallTheory] [PayloadTheory] [BowlTheory] [Kinematics] [TubeTheory]
variable [LinChangeTheory] [MoldTheory] [KIPTheory] [MomentTheory]

theorem Stop.log (g : s.Stop primary r sat p z) (b : a ∈ D) :
    s.Ledger primary r sat p a.2 a.1 :=
  (g.persist b).1.ledger (satchel_permit b)

theorem Stop.course (g : s.Stop primary r sat p z) {u}
    (e : Arc u) (k : Set.MapsTo u delta D) :
    Course (fun _ => s) primary r sat p (fun t => (u t).2) (fun t => (u t).1) where
  log _ ht := g.log (k ht)
  seat := .const _
  disp := e.snd
  level := e.fst
  radius _ := .const _
  tiny t ht := by
    have b := (Wallet.diff_mem (k ht) (k zero_mem_delta)).price
    simp only [motion, Prod.mk_sub_mk, sub_self]
    exact ⟨Price.zero, Price.zero, Price.zero, Price.zero, Price.zero, Price.zero, b.2.2.1⟩

variable [FitKit.Core] [ElemTheory]
variable [Through] [CellarTheory] [BarTheory]

/-- Joint-input equation function. -/
def both (s : Seat) (lock : Bool) (a : K × Vars) := s.eqn lock a.1 a.2

namespace Stop
variable (g : s.Stop primary r sat p z)
include g

local notation "loss" => (-(c 26 : ℝ) - 200)

theorem onBall (o : s.Opening primary r sat p z q) (lock) :
    OnBall S (s.purse r sat q) 300 loss (s.both lock) (0, z) :=
  .of_bound (fun _ e k => (g.course e k).eqn lock)
    (fun _ k => ⟨(g.log k).frame.eqn ((g.persist k).2 o) lock, (g.log k).price_eqn lock⟩)

theorem jac {y} (hy : (v).Fit y) (lock) :
    difZ (s.both lock) (0, z) (0, y) = s.trueJac lock 0 z y := by
  have b := g.onBall g.panorama lock
  exact ((b.hasDifZ Wallet.ball_self (has_zero hy)).congr_line
    (g := s.eqn lock 0) (y := z) (w := y) (.of_forall fun _ => by simp [both])).difZ.symm

theorem occ (active : s.Active 0) (l : sat ≤ p) (lock) :
    difZ (s.both lock) (0, z) (1, 0) = s.fuel lock z := by
  have b := g.onBall g.panorama lock
  exact ((b.hasDifZ Wallet.ball_self (sup_has (x := 1) .zero (fun _ => ⟨active, l⟩))).congr_line
    (g := fun lam => s.eqn lock lam z) (y := 0) (w := 1)
      (.of_forall fun _ => by simp [both])).difZ.symm

theorem slopes (n : (v).Normal primary z) (lock) : s.Slopes r sat p z lock := by
  have b := g.onBall (q := p)
    ⟨le_rfl, g.panorama.ge.trans g.panorama.le, Or.inr n⟩ lock
  exact {
    fits hy := by
      rw [← g.jac hy]
      obtain ⟨_, k⟩ := has_zero hy
      exact (b.derivative Wallet.ball_self k).1
    add ha hb := by
      rw [← g.jac (ha.add hb), ← g.jac ha, ← g.jac hb,
        ← b.difZ_add Wallet.ball_self (has_zero ha) (has_zero hb)]
      simp
    smul ha t := by
      rw [← g.jac (ha.smul t), ← g.jac ha,
        ← b.difZ_smul Wallet.ball_self (has_zero ha)]
      rw [Prod.smul_mk, smul_zero]
    price ha k := by
      rw [← g.jac ha]
      exact (b.derivative Wallet.ball_self (carry_zero ha k)).price.mono (by price [])
    fuel a l := by
      rw [← g.occ a l]
      obtain ⟨_, k⟩ := sup_has (s := s) (r := r) (sat := sat) (p := p) (x := 1) .zero (fun _ => ⟨a, l⟩)
      exact (b.derivative Wallet.ball_self k).1
  }

end Stop

variable [TransferTheory] [FilterTheory]

theorem port_jac_joint {P R : Type} [Reps P R] {U : Set P} {s : P → Seat}
    {z a}
    (h : ∀ t ∈ U, ∃ r sat p,
      (s t).Stop primary r sat p (z t) ∧ ((s t).venue r sat p).Fit (a t))
    (k : Seat.Joint s U) (d : Vars.Joint z U) (l : Vars.Joint a U)
    (b : ∀ t ∈ U, Price q (a t)) (lock) :
    Vars.Joint (fun t => (s t).trueJac lock 0 (z t) (a t)) U := by
  choose w e u m using h
  have pen : ∀ (s : Seat) e u, s.Permit e u 0 :=
    fun _ _ _ => ⟨High.zero, fun nz => (nz rfl).elim⟩
  apply Vars.Joint.port_limit
  intro j
  let loss := (-(c 26 : ℝ) - 200)
  let r' := max (300-q) (j-loss-2*(q-300))
  have le : 300 ≤ r'+q := sub_le_iff_le_add.mp (le_max_left ..)
  have o := (port_joint (fun _ ht => ⟨_, _, _, (m _ ht).1, pen ..⟩)
    k d (.const 0)).2.2.2 lock
  have near t (ht : t ∈ U) :
      (s t).Stop primary (w t ht) (e t ht) (u t ht) (z t + mon r' • a t) :=
    ((m t ht).1.port_near ((m t ht).2.smul _)
      (((Price.mon _).smul (b t ht)).mono (by linarith))).1
  have jnt := (port_joint (fun _ ht => ⟨_, _, _, near _ ht, pen ..⟩)
    k (d.add (l.smul (.const (mon r')))) (.const 0)).2.2.2 lock
  refine ⟨_, (jnt.sub o).smul (.const (mon r')⁻¹), fun t ht => ?_⟩
  have g := (m t ht).1
  have a' := port_secant (g.onBall g.panorama lock) (carry_zero (m t ht).2 (b t ht)) le
  rw [g.jac (m t ht).2, Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add] at a'
  exact a'.mono (show j ≤ loss+2*(q-300)+r' by
    have : j-loss-2*(q-300) ≤ r' := le_max_right ..
    linarith)

end Seat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
