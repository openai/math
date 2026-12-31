module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortCrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncSingle

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Inverting the KT system

Reflecting proof. (ADS hcell.) Single-seat release.
First the reduced inverse, then the full inverse. `Seat.receipt`
records an explicit formula, including price estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Pure sector at the output

The KT operator takes reduced input to reduced output, and records phase exactly.
-/

open ZoomCalc Pack Classical

variable [Request] [Design] [Block] [Loom]

namespace Stem
variable [Through]

variable {m : Stem} {primary ext : Bool} {p : ℝ} {a b : Aux}

omit [Through] in
theorem Output.sub [FitKit.Core] (h : m.Output p a) (g : m.Output p b) :
    m.Output p (a-b) where
  toTrim := h.toTrim.sub g.toTrim
  tap i := by
    change phaseTap _ (a.y.X - b.y.X) _ i = 0
    rw [phaseTap_bilinear.sub_left, h.tap, g.tap, sub_self]

namespace Ready
variable (h : m.Ready primary p)
include h

section
omit [Through]

theorem touched {w i} (nz : m.X w ≠ 0) (e : w i ≠ 0) : m.Active i := by
  obtain ⟨j, _, b, u⟩ := (h.fits.X.shot nz).1.2
  exact abs_ne_zero.mp (by rw [u i e]; exact abs_ne_zero.mpr b)

theorem swivel_null {α : Word} (g : ∀ i, m.Active i → α i = 0) : m.swivel α = 0 := by
  refine Aux.ext (Bud.ext rfl rfl rfl rfl rfl ?_) rfl rfl
  funext w
  change m.X.rPhase α w = 0
  rw [Sheaf.rPhase]
  by_cases e : m.X w = 0
  · rw [e, smul_zero]
  rw [show α ⬝ᵥ w = 0 from Finset.sum_eq_zero fun i _ => by
    by_cases b : w i = 0
    · rw [b, mul_zero]
    · rw [g i (h.touched e b), zero_mul],
    KC.ofK_zero, mul_zero, zero_smul]

theorem tap_dead {i} (hi : ¬m.Active i) (P) : phaseTap 0 P m.X i = 0 := by
  rw [phaseTap]
  refine Eq.trans (integralZ_congr fun w _ => ?_) (integralZ_zero _)
  rw [show w i • KC.I • m.X w = 0 by
    by_cases e : m.X w = 0
    · rw [e, smul_zero, smul_zero]
    · rw [not_not.mp (mt (h.touched e) hi), zero_smul],
    kip2_zero_right]
  simp

end

theorem clear_dG [CellarTheory] [HighCellarTheory] [FitKit.Core] [AFTheory] [ChaseTheory]
    (c : Carried m.can m.X) (e : ext ≤ primary)
    {y : Bud} (f : y.Fits m.can ext p) (g : Carried m.can y.X) : Carried m.can (m.dG y) := by
  have fit := (CellarTheory.sky h.deck (Bool.false_le _)).mono h.fits (Bool.false_le ext) le_rfl
  have r := CellarTheory.sky h.deck e
  obtain ⟨a, k⟩ := r.finite fit
  obtain ⟨b, l⟩ := r.finite f
  let z (t : K) := m.toBud + t • y
  have d : HasDifZ z 0 1 y :=
    HasDifZ.id.congr_line («x» := m.toBud)
      (.of_forall fun t => by rw [zero_add, smul_eq_mul, mul_one])
  have fits t : (z t).Fits m.can ext p := fit.add (f.smul t)
  have u := (HighCellarTheory.chain h.deck e (fun t _ => fits t) (.gline ..)
    (t := min a b) (fun _ ht => (k.mono (min_le_left _ _)).add
      (((mem_delta.mp ht).price.smul l).mono (by simp))) d).G
  rw [show z 0 = m.toBud by simp [z]] at u
  exact .dif u (.of_forall fun _ => .G h.deck e (fits _) (c.add (g.smul _)))

variable [WardLaw] (z : m.G = 0)
include z

/-- Phase row from input, read off the outgoing packet slot. -/
theorem signal (e : ext ≤ primary) (f : a.Fits m.can ext p) (lock i) :
    phaseTap 0 (m.out lock a).y.X m.X i = if m.Active i then a.phase i else 0 := by
  split
  next hi =>
    have t := WardLaw.tests h e
    rw [← h.lam, port_X, phaseTap_bilinear.add_left, (WardLaw.echoes h e z).phase f,
      zero_add, cols, phaseTap_bilinear.sum_left]
    have term (j) :
        phaseTap m.lam ((∑ k, a.geo j k • m.geoCol j k) +
          a.phase j • m.phCol j) m.X i = if j=i then a.phase j else 0 := by
      rw [phaseTap_bilinear.add_left, phaseTap_bilinear.sum_left,
        Finset.sum_eq_zero (fun k _ => by
          rw [phaseTap_bilinear.smul_left, t.geoCol_phase, mul_zero]),
        zero_add, phaseTap_bilinear.smul_left]
      by_cases g : m.Active j
      · rw [t.phCol_phase g]; split <;> simp
      · rw [phCol, ite_eq_right g, phaseTap_bilinear.zero_left, mul_zero,
          ite_eq_right (fun d : j=i => g (d.symm ▸ hi))]
    simp [term]
  exact h.tap_dead ‹_› _

variable [HighCellarTheory]

theorem angle [BarTheory] (α) (lock) :
    m.out lock (m.swivel α) =
      { (0 : Aux) with phase := fun i => if m.Active i then α i else 0 } := by
  obtain ⟨u, v⟩ := (BarTheory.quiet h).phase α
  have e : false ≤ primary := Bool.false_le _
  refine Aux.ext (Bud.ext (m.port_lam ..) ?_ (m.port_w ..) (m.port_W ..) ?_ ?_) ?_ ?_
  · rw [port_b]; split <;> rfl
  · funext i
    rw [port_nu, show m.dEars (m.swivel α).y = 0 from u]
    split <;> rfl
  · rw [port_X, m.port_rod rfl, show (m.swivel α).geo = 0 from rfl, rod_eq]
    have dg : m.dG (m.swivel α).y = m.G.rPhase α :=
      (HighCellarTheory.variations h e).dG_phase α
    simp [dg, z, Sheaf.rPhase_zero]
  · funext i
    rw [port_geo, show m.dPins (m.swivel α).y = 0 from v]
    split <;> rfl
  · funext i
    rw [port_phase]
    change (if _ then m.phaseTest (m.X.rPhase α) i else 0) = if _ then α i else _
    rw [(WardLaw.tests h e).phaseTest]; split <;> simp [*]

variable [CellarTheory] [FitKit.Core] [AFTheory] [ChaseTheory]

theorem into (c : Carried m.can m.X) (b : m.Input p a) (lock) :
    m.Output p (m.out lock a) := by
  have e : false ≤ primary := Bool.false_le _
  exact {
    fits := (CellarTheory.exam h e).out _ b.fits
    w := (m.port_w ..).trans b.w
    W := (m.port_W ..).trans b.W
    clear := by
      rw [port_X, m.port_rod b.phase_zero]
      exact (h.clear_dG c e b.fits b.clear).add (rod_clear _)
    nu k := by rw [port_nu, ite_eq_right k, b.nu k]
    geo k := by rw [port_geo, ite_eq_right k, b.geo k]
    phase k := by rw [port_phase, ite_eq_right k, b.phase k]
    tap i := by rw [h.signal z e b.fits, b.phase_zero]; split <;> rfl }

end Ready
end Stem

/-!
## Mixed reduction

Correct a target by itself, then the remaining mixed packets and phase taps.
-/

namespace Stem

theorem sieveL {A R : Type} [Reps A R] {U : Set A} {m : A → Stem}
    (a : LiftsOn (fun t => (m t).can.flag) U)
    (b : ∀ i, ∀ t ∈ U, IntK ((m t).can.flag i))
    {w : A → Word} (l : LiftsOn w U) (k : ∀ t ∈ U, IntWord (w t))
    {x : A → Sheaf} {r : A → Sp} (h : LiftsOn (fun t => x t (w t) (r t)) U) :
    LiftsOn (fun t => (m t).mixed (x t) (w t) (r t)) U := by
  have c i := Check.inz (l.apply i) (fun t ht => k t ht i)
  have g : Check U (fun t => (m t).can.Pure (w t)) :=
    Check.all fun i => Check.all fun j => (c i).imp
      ((c j).imp (Check.ieq (a.apply i) (a.apply j) (b i) (b j)))
  refine g.not.on ((h.mono fun _ ht => ht.1).congr fun t ht => ?_) fun t _ e => ?_
  · rw [mixed, ite_eq_right ht.2]
  · rw [mixed, ite_eq_left (not_not.mp e)]
    rfl

variable {m : Stem} {primary ext : Bool} {p : ℝ} {a b : Aux}
variable {x : Sheaf}

theorem sieve_image : m.Mixed (m.mixed x) :=
  fun _ hw => ite_eq_left hw

theorem sieve_clear : Carried m.can x ↔ m.mixed x = 0 :=
  ⟨fun h => funext fun w => by unfold mixed; split; rfl; exact h w ‹_›,
    fun e w hw => by have t := congrFun e w; rwa [mixed, ite_eq_right hw] at t⟩

theorem sieve_sub (m : Stem) (u v) : m.mixed (u-v) = m.mixed u - m.mixed v := by
  funext w; rw [Pi.sub_apply, mixed, mixed, mixed]; split; simp; rfl

theorem sieve_price {q} (k : Price q x) : Price q (m.mixed x) := by
  intro w; rw [mixed]; split; exact Price.zero; exact k _

theorem Ready.sieve [FitKit.Core] (h : m.Ready primary p) (f : Sheaf.Fits m.can ext p x) :
    Sheaf.Fits m.can ext p (m.mixed x) where
  shot := by
    intro w; rw [mixed]; split; exact fun nz => (nz rfl).elim; exact fun nz => f.shot nz
  odd := by
    intro w; rw [mixed]; split; exact fun nz => (nz rfl).elim; exact fun nz => f.odd nz
  flip w := by rw [mixed]; split; exact (Sheaf.Fits.zero (C := m.can) (e := ext) (p := p)).flip w; exact f.flip w
  tube w q k l := by rw [mixed]; split; exact .zero; exact f.tube w q k l
  lifts := sieveL (m := fun _ => m) (.const _) (fun i _ _ => h.deck.valid.basic.flag_int i)
    (.fst .id) (fun _ ht => ht) (x := fun _ => x) (r := Prod.snd) f.lifts

theorem cols_clear : Carried m.can (m.cols a) := by
  rw [cols, Finset.sum_add_distrib, ← rod_eq]
  refine (rod_clear _).add (.harm fun w hw => ?_)
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Pi.smul_apply, phCol]
    split
    · simp [Ne.symm (hw i)]
    · simp

def pluck (x : Sheaf) : Bud :=
  { (0 : Bud) with X := x }

variable [Through]

theorem Ready.sect [CellarTheory] [HighCellarTheory] [FitKit.Core] [AFTheory] [ChaseTheory]
    (h : m.Ready primary p) (c : Carried m.can m.X)
    (e : ext ≤ primary) (f : a.Fits m.can ext p)
    (k : Sheaf.Fits m.can ext p x) (d : Carried m.can (a.y.X - x)) (lock) :
    m.mixed (m.out lock a).y.X = m.mixOp x := by
  have g : (pluck x).Fits m.can ext p :=
    { (show (0 : Bud).Fits _ ext _ from .zero) with X := k }
  have n := HighCellarTheory.variations h e
  apply sub_eq_zero.mp
  change _ - m.mixed (m.dG (pluck x)) = 0
  rw [← sieve_sub, ← sieve_clear, port_X, add_sub_right_comm]
  have l : m.dG a.y - m.dG (pluck x) = m.dG (a.y - pluck x) := by
    rw [sub_eq_iff_eq_add, ← n.dG_add (Bud.Fits.sub f g) g, sub_add_cancel]
  rw [l]
  exact (h.clear_dG c e (Bud.Fits.sub f g) d).add cols_clear

/-- Correction of phase taps and mixed sector. -/
def string (m : Stem) (primary : Bool) (x : Sheaf) : Aux :=
  { (0 : Aux) with
    y := pluck (m.halfBack primary (m.mixed x))
    phase := phaseTap 0 x m.X }

def trail (m : Stem) (primary lock : Bool) (b : Aux) :=
  let d := b - m.out lock b
  d - m.out lock (m.string primary d.y.X)

end Stem

namespace Seat
variable [Through]
open Engine

/-! ## Release at a given width -/

/-- For making the release argument at a given width and lock setting. -/
structure Concert (s : Seat) (primary : Bool) (r sat : ℝ) (z : Vars) (p : ℝ) (lock : Bool)
    : Prop extends s.Burn primary r sat z p where
  limit : lock ≤ !primary
  works : s.Gear r sat p z lock

/-- Take a trial input, correct it to match required output phase rows. -/
def settle (m : Stem) (lock : Bool) (b a : Aux) :=
  a + m.swivel (b - m.out lock a).phase

/-- Explicit inverse on reduced data with λ-slot zero. -/
def insertCoin (s : Seat) (primary : Bool) (r sat : ℝ) (z : Vars) (lock : Bool) (b : Aux) :=
  settle (s.ember primary z) lock b
    (s.dress z (0, s.answer r sat z lock (s.ticket primary z lock b)))

def receipt (s : Seat) (primary : Bool) (r sat : ℝ) (z : Vars) (lock : Bool) (b : Aux) : Aux :=
  let m := s.ember primary z
  b + m.string primary (b - m.out lock b).y.X +
    s.insertCoin primary r sat z lock (m.trail primary lock b)

structure Tour (s : Seat) (primary : Bool) (r sat : ℝ) (z : Vars) (p : ℝ) (lock ext : Bool)
    : Prop extends s.Concert primary r sat z p lock where
  mode : ext ≤ primary
  half : (s.ember primary z).Half primary r

-- Internal diagram lemmas work over the same background theory throughout;
-- this keeps intermediate lemmas easy to add, reorder or extract.

set_option linter.unusedSectionVars false

variable [KGeom] [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [TubeTheory] [LinChangeTheory] [KIPTheory] [MomentTheory]
variable [RibbonTheory] [IntegrationTheory] [GenericTheory]
variable [FitKit.Sheaves] [ElemTheory] [CellarTheory]
variable [WardLaw] [HighCellarTheory] [ChaseTheory] [AFTheory]
variable [ArcTheory] [BarTheory]
variable {s : Seat} {primary : Bool} {r sat : ℝ} {z : Vars}
variable {p : ℝ}

local notation "E" => s.ember primary z
local notation "S" => s.satchel r sat p

section Inversion
variable {lock : Bool}
local notation "L" => Stem.out E lock

/-!
## Inverse on the pure sector

Constructive reduction to the profile Jacobian.
-/

theorem Dial.concert (h : s.Dial primary r sat z) (l : r ≤ p) (u : p ≤ auxTop)
    (g : lock ≤ !primary) : s.Concert primary r sat z p lock := by
  let k := h.kindle
  refine ⟨⟨⟨k, l, u⟩, h.silent, ?_⟩, g, h.gear l u g⟩
  have t := k.G
  rw [k.silent.mpr h.silent, Stem.rod_eq] at t
  simpa using t

namespace Concert

variable (h : s.Concert primary r sat z p lock) {a b : Aux}
include h
local notation "x" => s.atZ z
local notation "v" => s.venue r sat p
local notation "T" => s.ticket primary z lock
local notation "J" => s.trueJac lock 0 z
local notation "Ans" => s.answer r sat z lock

theorem exam : (E).Exam false p := CellarTheory.exam h.ready_up (Bool.false_le _)

theorem emit (g : (E).Input p a) : (E).Output p (L a) :=
  h.ready_up.into h.solved h.clear g _

theorem scan (α) : T (L ((E).swivel α)) = 0 := by
  rw [h.ready_up.angle h.solved]
  exact (T).map_zero

/-- No kernel on the pure sector, by lifting the input. -/
theorem kernel (g : (E).Input p a) (n : L a = 0) : a = 0 := by
  have e : a.y.lam = 0 := by rw [← (E).port_lam lock, n]; rfl
  obtain ⟨y, α, f, u, rfl⟩ := h.lift g e
  have k := has_zero f
  rw [h.exam.out_add _ (h.dressed k).fits (h.bend _).fits] at n
  have t := congrArg (⇑(T)) n
  rw [map_zero, map_add, h.scan, add_zero] at t
  have j : J y = 0 := by
    have i := h.identity k h.limit
    rw [t] at i
    simpa [u] using i
  have jy : J y = J 0 := by rw [j, trueJac, difZ_dir_zero]
  have q : y = 0 := by
    rw [← h.works.answer_trueJac f, jy, h.works.answer_trueJac .zero]
  rw [q, show s.dress z (0, 0) = 0 from h.dress_zero] at n ⊢
  rw [h.exam.port_zero, zero_add, h.ready_up.angle h.solved] at n
  rw [zero_add]
  apply h.ready_up.swivel_null
  intro i hi
  have t : (if (E).Active i then α i else 0) = 0 :=
    congrArg (fun a : Aux => a.phase i) n
  rwa [ite_eq_left hi] at t

theorem ticket_fit (g : (E).Output p b) : (v).Fit (T b) := by
  rw [ticket_apply]
  refine (h.strand g.fits.X).rows_fit.add (slots_fit (fun _ i => ?_) (fun _ i => ?_))
  · exact g.nu (by rw [ember_active]; exact i)
  · rw [wrap_i, g.geo (by rw [ember_pin]; exact i), smul_zero]

/-- If ticket + excess vanishes, only the phase slot is left. -/
theorem detect (g : (E).Output p b) {y} (e : T b + s.excess y = 0) (l : b.y.lam = 0) :
    b = L ((E).swivel b.phase) := by
  rw [ticket_apply] at e
  rw [h.no_spill («x» := x) (P := b.y.X)
    (by simpa [slots] using congrArg Vars.u e), add_zero] at e
  have nu := congrArg Vars.nu e
  have geo := congrArg Vars.geo e
  have bias := congrArg Vars.b e
  simp [slots, rows] at nu geo bias
  rw [nu, geo, bias, show slots 0 0 0 = 0 from rfl, add_zero] at e
  have nil := (h.strand g.fits.X).hush e (by rw [← ember_pure]; exact g.clear.pure) g.tap
  rw [Stem.bias, nil, budPair_bilinear.zero_left, zero_sub] at bias
  have b₀ : b.y.b = 0 := by
    split at bias
    · exact neg_eq_zero.mp ((div_eq_zero_iff.mp bias).resolve_right h.sigma.2.ne_zero)
    exact bias
  rw [h.ready_up.angle h.solved]
  refine Aux.ext (Bud.ext l b₀ g.w g.W nu nil) ?_ ?_
  · funext i
    by_cases hi : (E).Pin i
    · exact (smul_eq_zero.mp (congrFun geo i)).resolve_left
        (h.gain_ne (ember_active ▸ hi.1))
    · exact g.geo hi
  · funext i
    change b.phase i = if (E).Active i then _ else _
    split
    · rfl
    · exact g.phase ‹_›

theorem tune_in {y} (g : (E).Output p b)
    (k : (S).Has (b.y.lam, y)) (e : J y = T b - b.y.lam • s.fuel lock z) :
    (settle E lock b (s.dress z (b.y.lam, y))).Fits (E).can false p ∧
    L (settle E lock b (s.dress z (b.y.lam, y))) = b := by
  have d := h.dressed k
  constructor
  · exact d.fits.add (h.bend _).fits
  rw [settle, h.exam.out_add _ d.fits (h.bend _).fits,
    ← h.detect (y := -y) (g.sub (h.emit d)) ?_ ?_, add_sub_cancel]
  · have t := h.identity k h.limit
    dsimp only at t
    rw [e, sub_add_cancel] at t
    have n : s.excess (-y) = -s.excess y := s.spill.map_neg _
    rw [map_sub, t, add_sub_cancel_left, n, add_neg_cancel]
  · change b.y.lam - _ = 0
    rw [(E).port_lam]
    exact sub_eq_zero.mpr (h.whiff_lam k).symm

theorem insert (g : (E).Output p b) (l : b.y.lam = 0) :
    (s.insertCoin primary r sat z lock b).Fits (E).can false p ∧
    L (s.insertCoin primary r sat z lock b) = b := by
  have f := h.ticket_fit g
  have k : (S).Has (b.y.lam, Ans (T b)) := by rw [l]; exact has_zero (h.works.fits f)
  have a := h.tune_in g k (by rw [h.works.trueJac_answer f, l, zero_smul, sub_zero])
  rw [l] at a
  exact a

/-! Price by stage; also for lifting in families. -/

variable [SingleTheory] [Degree.PairTheory]
variable {t : ℝ}

theorem wrap_price {g} (k : Price t g) : Price (t-2) (s.wrap z g) :=
  fun i => (((h.start.cost i).2.div h.ell.low).smul (k i)).mono (by linarith [h.top_r, port_top])

theorem seed_price : Price (-(c 24 : ℝ)) (E).X :=
  h.ready.price.1.2.2.2.2.2

theorem seed_plain : (E).X.Plain :=
  h.ready_up.fits.X.plain h.bed

theorem ticket_price (g : (E).Output p b) (k : Price t b) :
    Price (t-c 27) (T b) := by
  obtain ⟨⟨_, kb, _, _, kn, kX⟩, kg, _⟩ := k
  refine (((h.strand g.fits.X).price kX).mono (by price [])).add
    (slots_price (kn.mono (by price [])) ((h.wrap_price kg).mono (by price [])) ?_)
  rw [Stem.bias]
  split
  · have pm := SingleTheory.moves
    have d := price_budPair (g.fits.X.plain h.bed) (pm.rDil.plain h.seed_plain)
      kX (pm.rDil_price h.seed_plain h.seed_price) (lam := (E).lam) Price.zero
    exact ((d.sub (kb.mono (by unfold Single.fee; price []))).div h.sigma.2.low).mono
      (by unfold Single.fee; price [])
  · exact kb.mono (by price [])

theorem dress_price {y} (g : (v).Fit y) (k : Price t y) :
    Price (t-c 27) (s.dress z (0, y)) :=
  ⟨(h.spray (carry_zero g k)).price.mono (by price []),
    (h.wrap_price k.2.2.2.2.2.1).mono (by price []), Price.zero⟩

theorem bend_price {α} (k : Price t α) : Price (t-c 27) ((E).swivel α) :=
  ⟨⟨Price.zero, Price.zero, Price.zero, Price.zero, Price.zero,
    ((h.seed_plain.actions h.seed_price).freq k).mono (by price [])⟩,
    Price.zero, Price.zero⟩

theorem insert_price (g : (E).Output p b) (k : Price t b) :
    Price (t-c 28) (s.insertCoin primary r sat z lock b) := by
  have f := h.ticket_fit g
  have u := h.works.fits f
  have d := h.dress_price u (h.works.price f (h.ticket_price g k))
  have l := h.exam.out_price lock (h.dressed (has_zero u)).fits d
  refine (d.mono (by price [])).add
    ((h.bend_price (((k.mono ?_).sub l).2.2)).mono (by price []))
  price []

end Concert

/-! ## Full inverse -/

namespace Tour

variable {ext : Bool}
variable (h : s.Tour primary r sat z p lock ext) {a b : Aux}
include h
local notation "F" => Aux.Fits (Stem.can E) ext p
local notation "st" => Stem.string E primary
local notation "tr" => Stem.trail E primary lock
local notation "run" => s.receipt primary r sat z lock

theorem test : (E).Exam ext p := CellarTheory.exam h.ready_up h.mode

theorem narrow (f : F a) (c : Carried (E).can a.y.X) : a.Fits (E).can false p := by
  refine ⟨f.lam, f.W, { f.X with tube := fun w q b g => ?_ }⟩
  by_cases d : a.y.X w = 0
  · rw [d]
    exact .zero
  refine Canopy.tube_single.mpr ((h.start.walls.tube h.gap.ge h.gap.le h.mode f.X
    (ember_pure ▸ c.pure w d)).mono ?_)
  unfold Venue.pw
  split
  · exact b
  next k =>
    refine max_le b (((h.start.walls.board.2 q).mp (g.resolve_left k)).2 ?_)
    rw [← ember_active]
    exact ((f.X.shot d).1.uses k).2.1

theorem inj (f : F a) (n : L a = 0) : a = 0 := by
  have c : Carried (E).can a.y.X := by
    rw [Stem.sieve_clear]
    have k := h.ready_up.sieve f.X
    apply h.half.injective ((k.extend h.mode).mono h.hi) Stem.sieve_image
    rw [← h.ready_up.sect h.clear h.mode f k _ lock, n]
    · exact Stem.sieve_clear.mp Carried.zero
    · intro w t
      rw [Pi.sub_apply, Stem.mixed, ite_eq_right t, sub_self]
  apply h.kernel _ n
  have e : a.phase = 0 := by
    funext i
    by_cases g : (E).Active i
    · have s := h.ready_up.signal h.solved h.mode f lock i
      rw [ite_eq_left g, n] at s
      exact s.symm.trans (phaseTap_bilinear.zero_left _)
    · have b := (E).port_phase lock a i
      rw [ite_eq_right g, n] at b
      exact b.symm
  exact {
    fits := h.narrow f c
    w := by rw [← (E).port_w lock, n]; rfl
    W := by rw [← (E).port_W lock, n]; rfl
    clear := c
    nu := fun {i} g => by have q := (E).port_nu lock a i; rw [n, ite_eq_right g] at q; exact q.symm
    geo := fun {i} g => by have q := (E).port_geo lock a i; rw [n, ite_eq_right g] at q; exact q.symm
    phase _ := congrFun e _
    phase_zero := e
  }

theorem plays {P} (f : Sheaf.Fits (E).can ext p P) :
    F (st P) ∧ Carried (E).can (P - (L (st P)).y.X) ∧
    ∀ i, phaseTap 0 (P - (L (st P)).y.X) (E).X i = 0 := by
  obtain ⟨k, _, e⟩ := h.half.back h.mode h.lo h.hi (h.ready_up.sieve f) Stem.sieve_image
  have u : F (st P) := { (show (0 : Bud).Fits _ ext _ from .zero) with X := k }
  refine ⟨u, ?_, fun i => ?_⟩
  · rw [Stem.sieve_clear, Stem.sieve_sub, h.ready_up.sect h.clear h.mode u k, e, sub_self]
    change Carried _ ((st P).y.X - (st P).y.X)
    rw [sub_self]; exact .zero
  · by_cases g : (E).Active i
    · rw [phaseTap_bilinear.sub_left, h.ready_up.signal h.solved h.mode u, ite_eq_left g]
      exact sub_self _
    · exact h.ready_up.tap_dead g _

theorem remnant (f : F b) :
    F (st (b-L b).y.X) ∧ (E).Output p (tr b) ∧ (tr b).y.lam = 0 := by
  let d := b - L b
  have k := f.sub (h.test.out lock f)
  obtain ⟨u, c, t⟩ := h.plays k.X
  change _ ∧ (E).Output p (d - L (st d.y.X)) ∧ _
  refine ⟨u, {
    fits := h.narrow (k.sub (h.test.out lock u)) c
    w := ?_
    W := ?_
    clear := c
    nu := fun {i} e => ?_
    geo := fun {i} e => ?_
    phase := fun {i} e => ?_
    tap := t }, ?_⟩
  · change b.y.w - (L b).y.w - (L (st d.y.X)).y.w = 0
    rw [Stem.port_w, Stem.port_w, sub_self]; exact sub_self _
  · change b.y.W - (L b).y.W - (L (st d.y.X)).y.W = 0
    rw [Stem.port_W, Stem.port_W, sub_self]; exact sub_self _
  · change b.y.nu i - (L b).y.nu i - (L (st d.y.X)).y.nu i = 0
    rw [Stem.port_nu, Stem.port_nu, ite_eq_right e, ite_eq_right e, sub_self]; exact sub_self _
  · change b.geo i - (L b).geo i - (L (st d.y.X)).geo i = 0
    rw [Stem.port_geo, Stem.port_geo, ite_eq_right e, ite_eq_right e, sub_self]; exact sub_self _
  · change b.phase i - (L b).phase i - (L (st d.y.X)).phase i = 0
    rw [Stem.port_phase, Stem.port_phase, ite_eq_right e, ite_eq_right e, sub_self]
    exact sub_eq_zero.mpr (h.ready_up.tap_dead e _).symm
  · change b.y.lam - (L b).y.lam - (L (st d.y.X)).y.lam = 0
    rw [Stem.port_lam, Stem.port_lam, sub_self]; exact sub_self _

theorem result (f : F b) : F (run b) ∧ L (run b) = b := by
  obtain ⟨u, v', n⟩ := h.remnant f
  obtain ⟨k, e⟩ := h.insert v' n
  have r : F (s.insertCoin primary r sat z lock (tr b)) := (CellarTheory.sky h.deck (Bool.false_le _)).mono k
    (Bool.false_le ext) le_rfl
  refine ⟨(f.add u).add r, ?_⟩
  unfold receipt
  dsimp only
  rw [h.test.out_add lock (f.add u) r, h.test.out_add lock f u, e]
  unfold Stem.trail
  dsimp only
  abel

/-! Price by stage. -/

variable [SingleTheory] [Degree.PairTheory]
variable {t : ℝ}

theorem string_price {P} (f : Sheaf.Fits (E).can ext p P) (k : Price t P) :
    Price (t-c 27) (st P) := by
  have u := h.ready_up.sieve f
  refine ⟨⟨Price.zero, Price.zero, Price.zero, Price.zero, Price.zero,
    h.half.price ((u.extend h.mode).mono h.hi) Stem.sieve_image (Stem.sieve_price k)⟩,
    Price.zero, fun i => ?_⟩
  exact (price_phaseTap (f.plain (h.deck.buffered h.mode)) h.seed_plain
    k h.seed_price Price.zero i).mono (by price [])

theorem first_price (f : F b) (k : Price t b) : Price (t-c 27) (b-L b) :=
  (k.mono (by price [])).sub (h.test.out_price _ f k)

theorem sideline_price (f : F b) (k : Price t b) :
    Price (t-c 27 - c 27) (st (b-L b).y.X) :=
  h.string_price (f.sub (h.test.out _ f)).X (h.first_price f k).1.2.2.2.2.2

theorem remnant_price (f : F b) (k : Price t b) : Price (t-c 28) (tr b) :=
  ((h.first_price f k).mono (by price [])).sub
    ((h.test.out_price _ (h.remnant f).1 (h.sideline_price f k)).mono (by price []))

theorem result_price (f : F b) (k : Price t b) : Price (t-c 29) (run b) :=
  ((k.mono (by price [])).add ((h.sideline_price f k).mono (by price []))).add
    ((h.insert_price (h.remnant f).2.1 (h.remnant_price f k)).mono (by price []))

theorem unique (f : F a) (g : F b) (e : L a = L b) : a = b :=
  sub_eq_zero.mp (h.inj (f.sub g) (by rw [h.test.port_sub lock f g, e, sub_self]))

theorem lift_F (f : F b) : b.Fits (E).can primary auxTop :=
  (CellarTheory.sky h.deck h.mode).mono f h.mode h.hi

theorem saved (high : s.Tour primary r sat z auxTop lock primary)
    (f : F a) (e : L a = b) : (E).back primary lock b = a := by
  have k := h.lift_F f
  have t : ((E).back primary lock b).Fits (E).can primary auxTop ∧
      L ((E).back primary lock b) = b :=
    Classical.epsilon_spec (p := fun w => Aux.Fits (E).can primary auxTop w ∧ L w = b) ⟨_, k, e⟩
  exact high.unique t.1 k (t.2.trans e.symm)

theorem receipted (high : s.Tour primary r sat z auxTop lock primary)
    (f : F b) : (E).back primary lock b = run b :=
  h.saved high (h.result f).1 (h.result f).2

theorem kit (high : s.Tour primary r sat z auxTop lock primary) :
    (E).Kit primary ext lock p where
  back f := by rw [h.receipted high f]; exact (h.result f).1
  out_back f := by rw [h.receipted high f]; exact (h.result f).2
  back_out f := h.saved high f rfl
  price f k := by rw [h.receipted high f]; exact h.result_price f k

end Tour
end Inversion

/-!
## Playbook

Release on a fixed seat.
-/

structure Gig (s : Seat) (primary : Bool) (r sat : ℝ) (z : Vars) : Prop
    extends s.Dial primary r sat z where
  half : (s.ember primary z).Half primary r

def billow (b : Aux) : Aux :=
  { (0 : Aux) with y.b := b.y.b, y.W := b.y.W }

variable [SingleTheory] [Degree.PairTheory]
variable {b : Aux}

local notation "T" => s.ticket primary z false
local notation "L" => Stem.out E false
local notation "Ans" => s.answer r sat z false

local notation "F" => Aux.Fits (Stem.can E) false p
local notation "β" => billow b

namespace Concert

variable (h : s.Concert primary r sat z p false)
include h

theorem gusts (g : s.Hum primary p z b) :
    F β ∧ (E).Output p (b-L β) ∧ (b-L β).y.lam = 0 ∧
    T (b-L β) = s.coded z b.y.nu ((E).blow b) := by
  have f : F β := { (show (0 : Bud).Fits _ false _ from .zero) with W := g.fits.W }
  obtain ⟨e, m, _, k⟩ := (BarTheory.quiet h.ready_up).external g.fits.W b.y.b
  have n : (L β).y.nu = 0 := by
    funext i; rw [Stem.port_nu, show (E).dEars (β).y = 0 from e]; split <;> rfl
  have j : (b-L β).geo = 0 := by
    rw [Aux.sub_geo, g.geo]
    apply sub_eq_zero.mpr
    funext i; rw [Stem.port_geo, show (E).dPins (β).y = 0 from m]; split <;> rfl
  have c : Carried (E).can b.y.X :=
    fun _ bad => not_not.mp fun nz => bad (ember_pure.symm ▸ g.pure nz)
  refine ⟨f, {
    fits := g.fits.sub (h.exam.out _ f)
    clear := c.sub (by
      rw [Stem.port_X]
      exact (h.ready_up.clear_dG h.clear (Bool.false_le _) f Carried.zero).add Stem.cols_clear)
    w := by rw [Aux.sub_y, Bud.sub_w, Stem.port_w, g.w]; exact sub_self _
    W := by rw [Aux.sub_y, Bud.sub_W, Stem.port_W]; exact sub_self _
    geo _ := congrFun j _
    nu e := by rw [Aux.sub_y, Bud.sub_nu, n, sub_zero, g.nu (ember_active ▸ e)]
    phase e := by
      rw [Aux.sub_phase, Pi.sub_apply, g.phase, Stem.port_phase, ite_eq_right e]
      exact sub_self _
    tap i := by
      rw [Aux.sub_y, Bud.sub_X, phaseTap_bilinear.sub_left, g.tap,
        h.ready_up.signal h.solved (Bool.false_le _) f]; split <;> exact sub_self _
  }, by rw [Aux.sub_y, Bud.sub_lam, Stem.port_lam, g.lam]; exact sub_self _, ?_⟩
  have d : (E).cols β = 0 := by
    rw [(E).port_rod rfl, show (β).geo = 0 from rfl, Stem.rod_eq]
    simp
  have zero : (E).bias false (b-L β) = 0 := by
    rw [Stem.bias, ite_eq_right (by decide), Aux.sub_y, Bud.sub_b, Stem.port_b,
      ite_eq_right (by decide)]
    exact sub_self _
  change (E).dG (β).y = _ at k
  rw [ticket_apply, j, zero, map_zero, Aux.sub_y, Bud.sub_nu, n, sub_zero,
    Bud.sub_X, Stem.port_X, d, add_zero, k]
  rfl

theorem song {lam y} (k : (S).Has (lam, y)) (α) :
    s.Trill primary z (s.dress z (lam, y) + (E).swivel α) y := by
  let a := s.dress z (lam, y)
  let d := (E).swivel α
  have v' := HighCellarTheory.variations h.ready_up (Bool.false_le _)
  have l : (a+d).y.lam = lam :=
    (add_zero a.y.lam).trans (h.whiff_lam k)
  exact {
    nu := (add_zero a.y.nu).trans (h.whiff_nu k)
    geo i := add_zero _
    phase := add_zero _
    X := ⟨α, by rw [l]; rfl⟩
    ρ := by
      have n : (E).dρ d.y = 0 := v'.dρ_phase α
      change (E).dρ (a.y+d.y) = _
      rw [l, v'.dρ_add (h.dressed k).fits (h.bend α).fits, n, add_zero]
      rfl }

theorem choir {a y} (k : F a) (f : F β) (t : s.Trill primary z a y) :
    s.Trill primary z (β+a) y := by
  have l : (β+a).y.lam = a.y.lam := zero_add _
  exact {
    nu := (zero_add a.y.nu).trans t.nu
    geo i := (zero_add (a.geo i)).trans (t.geo i)
    phase := (zero_add a.phase).trans t.phase
    X := by rw [l, show (β+a).y.X = a.y.X from zero_add _]; exact t.X
    ρ := by
      have n : (E).dρ (β).y = 0 := ((BarTheory.quiet h.ready_up).external f.W b.y.b).2.2.1
      rw [l, Aux.add_y, (HighCellarTheory.variations h.ready_up
        (Bool.false_le _)).dρ_add f k, n, zero_add]
      exact t.ρ }

end Concert

namespace Gig
variable (h : s.Gig primary r sat z) {lock ext : Bool}
include h

theorem tour (l : r ≤ p) (u : p ≤ auxTop) (g : lock ≤ !primary) (e : ext ≤ primary) :
    s.Tour primary r sat z p lock ext :=
  ⟨h.concert l u g, e, h.half⟩

theorem grand (g : lock ≤ !primary) : s.Tour primary r sat z auxTop lock primary :=
  h.tour h.top_r le_rfl g le_rfl

theorem perfect : (E).Perfect primary r where
  toReady := h.kindle.ready
  solved := (h.grand (Bool.false_le _)).solved
  kit e g l u := (h.tour l u g e).kit (h.grand g)

/-- Satellite activation calculation. Use top width here. -/
theorem dose (e : primary = false) (g : s.Active 0) :
    s.Trill primary z (E).dose (Ans (-s.fuel false z)) := by
  -- p the top width
  have c := h.tour h.top_r le_rfl (Bool.false_le _) (Bool.false_le _)
  let a := { (0 : Aux) with y.lam := 1 }
  have f : a.Fits (E).can false auxTop :=
    { (show (0 : Bud).Fits _ false _ from .zero) with
      lam := fun _ => ⟨show (E).Active _ from ember_active.symm ▸ g, c.ready.full⟩ }
  have o' : (E).Output auxTop a :=
    ⟨⟨f, rfl, rfl, .zero, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
      fun i => phaseTap_bilinear.zero_left _⟩
  have n : T a = 0 := (T).map_zero
  have k := ((c.slope false).fuel g h.sat_le).neg
  have d := sup_has (c.works.fits k)
    (show toll _ a.y.lam from fun _ => ⟨g, h.sat_le⟩)
  obtain ⟨w, u⟩ := c.tune_in o' d (by
    rw [c.works.trueJac_answer k, n, show a.y.lam = 1 from rfl, one_smul, zero_sub])
  have eq := c.saved (h.grand (Bool.false_le _)) w u
  rw [show (E).dose = (E).back primary false a by subst primary; rfl, eq]
  exact c.song d _

theorem playbook : s.Playbook primary r sat z where
  perfect := h.perfect
  hum l u _ g := by
    have c := h.tour l u (Bool.false_le _) (Bool.false_le _)
    obtain ⟨f, d, k, e⟩ := c.gusts g
    obtain ⟨w, t⟩ := c.insert d k
    dsimp only
    rw [← e]
    have r' := c.ticket_fit d
    have y := c.works.fits r'
    refine ⟨r', y, ?_⟩
    rw [c.saved (h.grand (Bool.false_le _)) (Aux.Fits.add f w)
      (by rw [c.exam.out_add _ f w, t, add_sub_cancel])]
    exact c.choir w f (c.song (has_zero y) _)
  dose := h.dose

end Gig
end Seat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
