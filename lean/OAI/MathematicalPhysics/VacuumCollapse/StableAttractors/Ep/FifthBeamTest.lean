module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamPaste
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamFlow -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamPasteAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamSolver -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamPasteAPI

/-!
# Beam necessity, by testing on arcs

`BeamTest`: take an arc of logged solutions. Suppose a competing
high field solves up to first order on the past for the same (corrected)
low field. Then:

* At every non-exit cell with output epoch in the past, if
  actual incoming traces in the log agree with traces of the
  competitor through first order, outgoing traces agree through
  first order as well.
* Similarly for a different well-posed cell computation at the same
  LF input on the supply zones. Use this variant when recovering linear
  necessity through oscillators.
* If the incoming test is met at every cell with input epoch in
  the past, then on Work20 on the past: the residual from the
  radiation decomposition vanishes through first order, and the
  pasted high field agrees with the competitor through first order.

Also: convenience lemmas on trace targets.

The proof tests arcs at small fixed powers. Taylor with bounded
coefficients turns the first-order hypotheses into estimates quadratic in
the testing radius. This yields approximate radiation data for the
competitor at those test values: reconstruct the low radiation source
from the low field itself, and use the now small residual to check it
meets the raw stability exponents. Then:

* Test locally, on the intersection of one cell with the cylinder on
  the past. That region is regular at the amplitude cap and
  backward-closed for harmonic transport. Incoming test data give the
  initial estimate there; apply raw stability (`Compare.near`).
* Paste the estimates on the past and recover coefficients, again by
  Taylor.

Only one local radiation stability loss is needed for any output
estimate. This works without assuming that all the logged radiation
fields match across seams.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

open scoped Price

open Fifth

variable [Epoch]

@[expose] public section

/-- Hypotheses for a single cell arc at given LF. -/
structure Cell.TestPage (c : ℋ Cell) (d : ℝ) (f : ℋ (ℝ → LF))
    (z : ℋ (ℝ → Page)) : Prop where
  computed (t : ℋ ℝ) (_ : K.Bd 0 t) : Cell.Computed c d (f t) (z t)
  plots (r : FieldTag) : EntryPlots (Cell.view c) .arc (fun t => z t r)

/-- A logged solution arc and a test competitor on its low field. -/
structure BeamTest (d : ℝ) (f : ℋ (ℝ → LF)) (l : ℋ (ℝ → Logbook))
    (h : ℋ (ℝ → Entry)) : Prop where
  logged (t : ℋ ℝ) (_ : K.Bd 0 t) : Logged d (f t) (l t)
  plot : lfView.Plot .arc f
  plots (c : ℋ Cell) (_ : Ev c.Ok) (r : FieldTag) :
    EntryPlots (Cell.view c) .arc (fun t => l t c r)
  env (t : ℋ ℝ) (_ : K.Bd 0 t) :
    (workV 20).past.Env carrier 0.051 (-15) (h t).high
  high_plots : EntryPlots (workV 20).past .arc (fun t => (h t).high)
  eqn (i : ℤ) (_ : i ∈ ({0, 1} : Set ℤ)) :
    (workV 20).past.Null (K.pcoeff .arc
      (fun t => beamF (f t) ((pastePage (l t) .bound).low + (h t).wave)) i)

/-- Incoming trace match through linear (grab from both fields,
  input slots only). -/
def Cell.TakeTest (c : ℋ Cell) (u v : ℋ (ℝ → Entry)) : Prop :=
  ∀ i ∈ ({0, 1} : Set ℤ), FedEq c.inputs
    (c.take (K.pcoeff .arc u i)) (c.take (K.pcoeff .arc v i))

/-- Outgoing trace match through linear. -/
def Cell.GiveTest (c : ℋ Cell) (u v : ℋ (ℝ → Entry)) : Prop :=
  ∀ i ∈ ({0, 1} : Set ℤ), FedEq c.slots
    (c.give (K.pcoeff .arc u i)) (c.give (K.pcoeff .arc v i))

end

variable [BeamOK] {d : ℝ} {c : ℋ Cell}

open Cell

-- begin internal

namespace BeamTest

/-! ## Testing arcs at small powers -/

section
omit [Epoch] [BeamOK]

def probe (r : ℝ) (t : ℋ ℝ) : Prop := r ≤ -10 ∧ K.Bd r t

variable {b r : ℝ} {t : ℋ ℝ} {i : ℤ}

lemma probe.base (h : probe r t) : K.Bd 0 t :=
  h.2.mono (by price only [h.1])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℋ (ℝ → E)}

lemma test (hp : K.Plot .arc g)
    (hb : ∀ t : ℋ ℝ, K.Bd 0 t → K.Bd b (g t))
    (hz : ∀ i ∈ ({0, 1} : Set ℤ), K.Negl (K.pcoeff .arc g i)) (h : probe r t) :
    K.Bd (b + 2 * r) (g t) := by
  have h0 : K.Negl (g 0) :=
    ((hz 0 (by simp)).sub hp.pcoeff_zero).congr (Ev.all (sub_sub_cancel ..))
  have h1 : K.Negl (t • K.pcoeff .arc g 1) :=
    fun a => (h.base.smul (hz 1 (by simp) a)).mono (by price)
  exact (((hp.linear hb h.2 (by price only [h.1])).add (h1 _)).add (h0 _)).congr
    (by evt []; abel)

lemma extract (hp : K.Plot .arc g)
    (h : ∀ {r : ℝ} {t : ℋ ℝ}, probe r t → K.Bd (b + 2 * r) (g t)) (hi : i ∈ ({0, 1} : Set ℤ)) :
    K.Negl (K.pcoeff .arc g i) := by
  have z : K.Negl (g 0) := by
    intro a
    obtain ⟨r, hr⟩ := exists_lt (min (-10) ((a - b) / 2))
    rw [lt_min_iff] at hr
    exact (h (t := 0) ⟨hr.1.le, .zero⟩).mono (by price only [hr.2])
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl
  · exact (hp.pcoeff_zero.add z).congr (Ev.all (sub_add_cancel ..))
  · refine (hp.pcoeff_one_of_linear (x := 0) (-10) b (fun r hr => ?_)).congr
      (Ev.all (sub_zero _))
    exact ((h ⟨hr, (K.pow_mag r).bd⟩).sub (z _)).congr (by evt []; simp)

variable {v : View K (X 4)} {e b' : ℝ} {u : ℋ (ℝ → X 4 → E)}

lemma test_band (hr : v.bare.Reg e) (hp : v.Plot .arc u)
    (hb : ∀ t : ℋ ℝ, K.Bd 0 t → v.bare.Band 0 e b (u t))
    (hz : ∀ i ∈ ({0, 1} : Set ℤ), v.bare.Null (K.pcoeff .arc u i))
    (h : probe r t) :
    v.bare.Band 0 e (b + 2 * r) (u t) := by
  refine hr.renew_bd (hb t h.base).cap (View.bd_bare.mpr fun x hx => ?_)
  refine test (hp x hx) (fun t ht => (hb t ht).bd.bare_val x hx) (fun i hi a => ?_) h
  exact (((hz i hi).bd a).bare_val x hx).congr (Ev.all (K.pcoeff_apply ..))

lemma extract_band (hr : v.bare.Reg e) (hp : v.Plot .arc u)
    (hb : ∀ t : ℋ ℝ, K.Bd 0 t → v.bare.Band 0 e b (u t))
    (h : ∀ {r : ℝ} {t : ℋ ℝ}, probe r t → v.bare.Band 0 e (b' + 2 * r) (u t))
    (hi : i ∈ ({0, 1} : Set ℤ)) :
    v.bare.Null (K.pcoeff .arc u i) := by
  refine hr.null (View.Band.pcoeff (m := .arc) hb i).cap fun a =>
    View.bd_bare.mpr fun x hx => ?_
  exact (extract (hp x hx) (fun g => (h g).bd.bare_val x hx) hi).congr
    (Ev.all (K.pcoeff_apply ..).symm) a

end

/-! ## Geometry of the test region -/

abbrev V := (workV 20).past.bare
abbrev here (c : ℋ Cell) := inside V c

local notation "σ" => (0.051 : ℝ)

lemma reg {e : ℝ} : V.Reg e :=
  (BeamOK.rim.work_reg (Ev.all ⟨by price, by price⟩)).past.bare

lemma work_sub : (workV 20).Sub (workV 30) :=
  BeamOK.rim.work_sub (by price)

lemma sub : V.Sub (workV 30) := fun x hx => work_sub x hx.1

lemma ambient : V.Sub lfView :=
  sub.trans (BeamOK.rim.work_sub (by price))

lemma here_sub : (here c).Sub (pageRegion c) := fun x hx =>
  ⟨⟨hx.1, (sub x hx.2).1⟩, .refl⟩

lemma region (cap : BeamCap σ) : Region (here c) c σ where
  sub := in_cell
  cap := cap
  reg := by
    intro x hx
    have ball := (reg (e := σ)).restrict_bd x a
    rw [max_eq_left (below cap)] at ball
    obtain ⟨v, δ, hv, hδ, hδ', g⟩ := ball x ⟨hx.2, by simpa using Scale.Bd.zero⟩
    refine ⟨v, δ, hv, hδ, hδ', fun u hu r hr t ht ht' => ?_⟩
    obtain ⟨h, k⟩ := (g u hu r hr t ht ht').1
    exact ⟨⟨view_ball hx.1 k, h⟩, (by_ball k).dom _⟩
  stable := by
    intro x y hx h
    exact ⟨(Room.full c cap).region.stable hx.1 h,
      hx.2.1.congr (by evt [h]; rw [h]), hx.2.2.of_le (by evt [h]; rw [h])⟩

abbrev past : RefTime := ⟨true, 0⟩

lemma stays {u : ℋ Entry} : Within (here c) c u where
  back pass hx _ := .inl fun {s} hs => by
    refine ⟨(pass.shorter hs).at_view, ?_, (pass.spot_by hs).has (τ := past) (fun _ => hx.2.2) rfl⟩
    have h := (duct_bounds pass.port).outflow (pass.near.aperture (by price)) hx.2.1
      (s := s) (by evt [pass.time, hs] with e g; rwa [e])
    exact h.congr (by evt [pass.labels] with e; rw [e]; rfl)

lemma covers (hne : Ev (¬ c.Exits)) (hp : K.Past (mark c.outEp)) :
    (view c).Sub (here c) := fun _ hx =>
  ⟨⟨hx, view_work20 hx hne, view_of_out_epoch past hx (fun _ => hp) rfl⟩, .refl⟩

/-! ## Producing a single-cell competitor at small powers -/

variable {f : ℋ (ℝ → LF)} {l : ℋ (ℝ → Logbook)} {h : ℋ (ℝ → Entry)}
  (ok : BeamTest d f l h) {r : ℝ} {t : ℋ ℝ}

def low [Cur] (l : Logbook) : CTenF := (pastePage l .bound).low

def against [Cur] (f : LF) (l : Logbook) (h : Entry) : Entry :=
  h.high + carrier.pure (beamF f (low l))

omit [Epoch] [BeamOK] in
lemma twice (x : Entry) : x.high.high = x.high := by
  funext q; simp only [Entry.high]; split <;> rfl

section
omit [BeamOK]

lemma higher [Cur] (x : Entry) : x.high.wave = x.wave := by
  rw [Entry.wave, twice]; rfl

lemma against_hi [Cur] (f : LF) (l : Logbook) (h : Entry) :
    (against f l h).high = h.high := by
  rw [against, Entry.high_add, pure_high, twice, add_zero]

lemma against_phys [Cur] (f : LF) (l : Logbook) (h : Entry) :
    physical f (low l) (against f l h) = beamF f (low l + h.wave) := by
  have e : h.high.low = 0 := by simp [Entry.low, Entry.high]
  rw [physical, Entry.wave, against_hi, against, Entry.low_add, e, pure_low,
    zero_add, sub_add_cancel]
  rfl

end

section
include ok

omit [BeamOK] in
lemma cap : BeamCap σ :=
  ⟨(ok.logged 0 .zero).lf.cap.1.trans (ok.logged 0 .zero).lf.cap.2, le_rfl⟩

lemma lf (ht : K.Bd 0 t) : V.Band 0 σ (-1.001) (f t) :=
  ((ok.logged t ht).lf.good.restrict ambient).widen (ok.logged t ht).lf.cap.2

lemma page (ht : K.Bd 0 t) (r : FieldTag) :
    V.Env carrier σ (-15) (pastePage (l t) r) :=
  (((ok.logged t ht).env r).raise (ok.logged t ht).lf.cap.2).restrict View.bare_sub_all

lemma wave (ht : K.Bd 0 t) : V.Band 0 1 (-15) (h t).wave :=
  ((ok.env t ht).wave (below_one ok.cap)).congr (Ev.all (higher _))

lemma can_low (ht : K.Bd 0 t) : CanF V σ (f t) (low (l t)) :=
  ⟨ok.cap.1, below_one ok.cap, ambient, rfl,
    (ok.lf ht).grow (by price), (ok.page ht .bound).low.grow (by price)⟩

lemma low_one (ht : K.Bd 0 t) : V.Band 0 1 (-15) (low (l t)) :=
  (ok.page ht .bound).low.widen (below_one ok.cap)

lemma can_full (ht : K.Bd 0 t) : CanF V 1 (f t) (low (l t) + (h t).wave) :=
  canWork sub (ok.logged t ht).lf ((ok.low_one ht).add (ok.wave ht))

lemma plot_lf : V.Plot .arc f :=
  fun x hx => ok.plot x (ambient x hx).1

lemma plot_page (r : FieldTag) :
    EntryPlots V .arc (fun t => pastePage (l t) r) :=
  fun q hq x _ => pasteEntry_plots (fun c hc => ok.plots c hc r) q hq x trivial

lemma full (hp : probe r t) :
    V.Band 0 1 (4 + 2 * r) (beamF (f t) (low (l t) + (h t).wave)) := by
  refine test_band (v := V) (u := fun t => beamF (f t) (low (l t) + (h t).wave))
    reg ?_ (fun t ht => (ok.can_full ht).band) ok.eqn hp
  refine CanF.plot reg (fun t ht => ok.can_full ht) ok.plot_lf ?_
  refine (ok.plot_page .bound).low.add ?_
  simpa only [higher] using! ok.high_plots.wave

lemma low_field (hp : probe r t) :
    V.Band 0 σ (-10) (beamF (f t) (low (l t))) := by
  have ht := hp.base
  have lips := (ok.can_full ht).lipschitz (canWork sub (ok.logged t ht).lf (ok.low_one ht))
    null_refl.band ((ok.wave ht).congr (Ev.all (add_sub_cancel_left ..).symm))
  have small := ((ok.full hp).grow (by price only [hp.1])).sub lips
  refine reg.renew_bd (ok.can_low ht).band.cap ?_
  exact ((small.grow (by price)).congr (Ev.all (sub_sub_cancel ..))).bd

lemma adapt (hp : probe r t) :
    V.Env carrier σ (-10) (against (f t) (l t) (h t)) :=
  ((ok.env t hp.base).mono (by price)).add (.pure carOK (ok.low_field hp))

end

/-! ## Comparing with logged radiation -/

omit [Epoch] [BeamOK] in
lemma coeff_high [Cur] (u v : ℝ → Entry) (i : ℤ) :
    K.pcoeff .arc (fun t => (u t).high - (v t).high) i =
      (K.pcoeff .arc u i - K.pcoeff .arc v i).high := by
  rw [K.pcoeff_sub, Entry.high_sub, Entry.high_pcoeff, Entry.high_pcoeff]

omit [Epoch] [BeamOK] in
lemma seen_hi (u : Entry) (p : Port) (n : ℤ) :
    u.high (.harm p n) = u (.harm p n) := by simp [Entry.high]

/-- Initial estimate for a comparison on `here c`, given the TakeTest
(only required on cells with input epoch in the past). -/
lemma initial_test {u v : ℋ (ℝ → Entry)}
    (pg : EntryPlots (here c) .arc (fun t => (u t).high - (v t).high))
    (bd : ∀ t : ℋ ℝ, K.Bd 0 t →
      (here c).Env carrier σ (-15) ((u t).high - (v t).high))
    (ht : K.Past (mark c.ep) → TakeTest c u v)
    (hp : probe r t) {w : ℋ Entry} (hw : Ev (w.high = (v t).high)) :
    Initial (here c) c (4 + 2 * r) (u t - w) := by
  -- On each initial spot in the past (input slot): hypothesis matches
  -- traces through linear; thus also matches harmonic values there
  -- by backwards trace transport; now pass to small-power estimates by
  -- plot of harmonic values.
  intro p n Y launch loaded hx
  have ts := ht (view_in_epoch past hx.1 (fun _ => hx.2.2) rfl)
  refine ((has_inCut launch.port).grab_val (b := -15 + 2 * r) (fun _ => ?_)).mono
    (by price only [looseZ])
  refine (test (pg _ launch.mem _ hx) (fun t ht =>
    View.Bd.bare_val (d := here c) ((bd t ht).band _ launch.mem).bd _ hx)
    (fun i hi a => ?_) hp).congr ?_
  · have g := Takes.initial_eq (takes_of (ts i hi)) (takes_of FedEq.refl) .refl
      (d := here c) (b := a - 2 * z) launch loaded hx
    refine ((launch.bound g).mono (by price)).congr ?_
    evt []
    rw [← seen_hi (_ - _), ← coeff_high, K.pcoeff_apply, K.pcoeff_apply]
  · evt [hw]
    rw [← hw, ← Entry.high_sub, seen_hi]; rfl

/-- A cell calculation to compare with the global test: same governing
low field, matching traces at input. -/
structure Compare (ok : BeamTest d f l h) (c : ℋ Cell)
    (s : ℋ (ℝ → Page)) : Prop extends TestPage c d f s where
  cell : Ev c.Ok
  match_low (t : ℋ ℝ) (_ : K.Bd 0 t) :
    (here c).Null ((s t .bound).low - low (l t))
  take (_ : K.Past (mark c.ep)) : TakeTest c (fun t => s t .act) h

/-- A gross loss exponent, uniform over cells. -/
def loss : ℝ := 5 + max 0 (2.05 * b)

namespace Compare

variable {ok} {s : ℋ (ℝ → Page)} (g : Compare ok c s)
include g

lemma record (ht : K.Bd 0 t) : Record (here c) d (f t) (s t) :=
  ((g.computed t ht).record (ok.logged t ht).lf).restrict (d' := here c) in_cell

lemma env (ht : K.Bd 0 t) (p : FieldTag) :
    (here c).Env carrier σ (-15) (s t p) :=
  ((g.record ht).env p).raise (ok.logged t ht).lf.cap.2

omit [BeamOK] in
lemma gap_plot : EntryPlots (here c) .arc (fun t => (s t .act).high - (h t).high) :=
  fun q hq x hx => ((g.plots .act).high q hq x hx.1).sub (ok.high_plots q hq x hx.2)

lemma gap (t : ℋ ℝ) (ht : K.Bd 0 t) :
    (here c).Env carrier σ (-15) ((s t .act).high - (h t).high) :=
  (g.env ht .act).high.sub ((ok.env t ht).restrict internal_sub)

/-- Stability on the cell restricted to the testing region. -/
lemma near (hp : probe r t) :
    (here c).Env carrier σ (loss + 2 * r) ((s t .act).high - (h t).high) := by
  have ht := hp.base
  have R := region (c := c) ok.cap
  have sub : (here c).Sub V := internal_sub
  have lf := (ok.lf ht).restrict sub
  have A : RawFit (here c) σ (f t) (s t .bound).low (s t .act) :=
    ⟨lf, (g.env ht .bound).low.grow (by price),
      .of_env ((g.env ht .act).mono (by price))⟩
  have B : RawFit (here c) σ (f t) (low (l t)) (against (f t) (l t) (h t)) :=
    ⟨lf, ((ok.page ht .bound).low.restrict sub).grow (by price),
      .of_env ((ok.adapt hp).restrict sub)⟩
  have bd := stable_raw R A B stays
    (initial_test g.gap_plot g.gap g.take hp (Ev.all (against_hi ..)))
    ((g.record ht).act.law.bd _)
    (((ok.full hp).restrict sub).bd.congr (Ev.all (against_phys ..).symm))
    (g.match_low t ht).band
  refine ((bd.high.restrict R.under).mono ?_).congr ?_
  · unfold loss
    price only [duration_le g.cell]
  · evt []
    rw [Entry.high_sub, against_hi]

end Compare

omit [BeamOK] in
lemma extract_entry {v : View K (X 4)} (hr : v.bare.Reg σ)
    {u : ℋ (ℝ → Entry)}
    (pu : EntryPlots v .arc u) (bu : ∀ t : ℋ ℝ, K.Bd 0 t →
      v.bare.Env carrier σ (-15) (u t))
    (hu : ∀ {r : ℝ} {t : ℋ ℝ}, probe r t → ∀ q : ℋ Far.Charge, Mem q →
      v.bare.Band 0 σ (loss + 2 * r) (u t q)) {i : ℤ} (hi : i ∈ ({0, 1} : Set ℤ)) :
    v.bare.EnvNull carrier (K.pcoeff .arc u i) :=
  fun q hq => (extract_band hr (pu q hq) (fun t ht => (bu t ht).band q hq)
    (fun hp => hu hp q hq) hi).congr (Ev.all (K.pcoeff_apply ..).symm)

lemma read_same {v : View K (X 4)} {u w : ℋ Entry} {ray : ℋ RayCut}
    (cut : HasCut c ray) (hs : HasCut.Samples ray v)
    (h : v.bare.EnvNull carrier (u - w).high) :
    K.TrSimilar (ray.grab u) (ray.grab w) := by
  intro n Y
  refine (cut.grab_negl (v := (u - w).high) (n := n) (Y := Y)
    (fun g a => ((h _ g.mem).bd a).bare_val _ (hs g.op))).congr ?_
  evt []
  rw [grab_high, (grab_linear _).map_sub]

lemma Compare.give {ok : BeamTest d f l h} {s : ℋ (ℝ → Page)} (g : Compare ok c s)
    (hne : Ev (¬ c.Exits)) (hp : K.Past (mark c.outEp)) :
    GiveTest c (fun t => s t .act) h := by
  intro i hi p hslot
  have reg := (region (c := c) ok.cap).reg.bare
  have van := extract_entry (v := here c) reg g.gap_plot g.gap
    (fun t => (g.near t).band) hi
  have cut := has_outCut (slot_has g.cell hslot)
  simp only [give_grab]
  exact read_same cut cut.samples
    ((van.restrict (covers hne hp)).congr (Ev.all (coeff_high ..)))

include ok

lemma compare (hc : Ev c.Ok)
    (ht : K.Past (mark c.ep) → TakeTest c (fun t => l t c .act) h) :
    Compare ok c (fun t => l t c) where
  cell := hc
  computed t g := (ok.logged t g).at_cell c hc
  plots := ok.plots c hc
  match_low t g := (((ok.logged t g).bound hc).neg.congr (Ev.all (neg_sub ..))).restrict here_sub
  take := ht

lemma on_supply (hc : Ev c.Ok) (hs : Ev c.zone.Supply)
    {s : ℋ (ℝ → Page)} (page : TestPage c d f s)
    (ht : K.Past (mark c.ep) → TakeTest c (fun t => s t .act) h) :
    Compare ok c s where
  cell := hc
  toTestPage := page
  match_low t g :=
    (((page.computed t g).supply (ok.logged t g).lf.cap hs).restrict in_cell).sub
      (((ok.logged t g).bound_supply hc hs).restrict here_sub)
  take := ht

/-! ## Global estimates -/

omit [BeamOK] in
lemma shade_high (ht : K.Bd 0 t) :
    (shade V).EnvNull carrier (h t).high := by
  intro q hq
  by_cases he : Ev (q = .lf)
  · exact View.Null.zero.congr (by evt [he]; simp [he, Entry.high]; rfl)
  exact ((ok.env t ht).support q hq).restrict fun _ hx =>
    ⟨⟨hx.1, fun ho => hx.2 ⟨q, Ev.not_iff.mpr he, ho⟩⟩, .refl⟩

def difference [Cur] (l : Logbook) (h : Entry) :=
  (pastePage l .act).high - h.high

variable (take : ∀ c : ℋ Cell, Ev c.Ok → K.Past (mark c.ep) →
  TakeTest c (fun t => l t c .act) h)
include take

lemma small (hp : probe r t) (q : ℋ Far.Charge) (hq : Mem q) :
    V.Band 0 σ (loss + 2 * r) (difference (l t) (h t) q) := by
  refine (follow (u := fun c => (l t c .act).high q) sub
    (below ok.cap) (ok.shade_high hp.base q hq)
    (fun c hc => ((ok.compare hc (take c hc)).near hp).band q hq)).congr ?_
  evt []
  simp only [difference, Pi.sub_apply, Entry.high]
  by_cases he : q = .lf
  · simp only [ite_eq_left he]; exact congrArg (· - 0) paste_linear.map_zero
  · simp only [ite_eq_right he]; rfl

def remainder [Cur] (f : LF) (l : Logbook) :=
  beamF f 0 - (pastePage l .cmp).low - (pastePage l .rem).low

lemma small_rem (hp : probe r t) :
    V.Band 0 1 (loss + 5 + 2 * r) (remainder (f t) (l t)) := by
  have shade := (ok.shade_high hp.base).wave.congr (Ev.all (higher _))
  have law := (ok.logged t hp.base).with_high sub (ok.wave hp.base) shade
    (b := loss + 2 * r) (fun c hc => by
      have near := (ok.compare hc (take c hc)).near hp
      exact (near.wave (below_one ok.cap)).neg.congr
        (by evt []; rw [Entry.wave_sub, higher, higher]; funext; exact neg_sub ..))
  refine (((ok.full hp).grow ?_).sub (law.grow (by price))).congr ?_
  · unfold loss; price only
  · evt []
    unfold low remainder
    funext; simp only [Pi.add_apply, Pi.sub_apply]; abel

end BeamTest

-- end internal

/-! ## Main results -/

namespace BeamTest

variable {f : ℋ (ℝ → LF)} {l : ℋ (ℝ → Logbook)} {h : ℋ (ℝ → Entry)}
  (ok : BeamTest d f l h)
include ok

public theorem give (hc : Ev c.Ok) (hne : Ev (¬ c.Exits)) (hp : K.Past (mark c.outEp))
    (ht : Cell.TakeTest c (fun t => l t c .act) h) :
    Cell.GiveTest c (fun t => l t c .act) h := /-impl-/
  (ok.compare hc (fun _ => ht)).give hne hp

public theorem give_supply (hc : Ev c.Ok) (hne : Ev (¬ c.Exits)) (hp : K.Past (mark c.outEp))
    (hs : Ev c.zone.Supply) {z : ℋ (ℝ → Page)}
    (hz : Cell.TestPage c d f z) (ht : Cell.TakeTest c (fun t => z t .act) h) :
    Cell.GiveTest c (fun t => z t .act) h := /-impl-/
  (ok.on_supply hc hs hz (fun _ => ht)).give hne hp

variable (ht : ∀ c : ℋ Cell, Ev c.Ok → K.Past (mark c.ep) →
  Cell.TakeTest c (fun t => l t c .act) h)
include ht

public theorem recover (i : ℤ) (hi : i ∈ ({0, 1} : Set ℤ)) :
    (workV 20).past.EnvNull carrier
      (K.pcoeff .arc (fun t => (pastePage (l t) .act).high - (h t).high) i) := /-impl-/
  extract_entry (v := V) reg
    ((ok.plot_page .act).high.sub ok.high_plots)
    (fun t h0 => (ok.page h0 .act).high.sub (ok.env t h0)) (ok.small ht) hi

public theorem residual (i : ℤ) (hi : i ∈ ({0, 1} : Set ℤ)) :
    (workV 20).past.Null (K.pcoeff .arc
      (fun t => beamF (f t) 0 - (pastePage (l t) .cmp).low -
        (pastePage (l t) .rem).low) i) := /-impl-/ by
  have can (t : ℋ ℝ) (h0 : K.Bd 0 t) := canWork sub (ok.logged t h0).lf .zero
  refine extract_band (v := V) reg ?_ (b := 4) ?_ (ok.small_rem ht) hi
  · exact ((CanF.plot (m := .arc) (h := fun _ => 0) reg can ok.plot_lf .zero).sub
      (ok.plot_page .cmp).low).sub (ok.plot_page .rem).low
  · intro t h0
    have bd (r) := (ok.page h0 r).low.widen (below_one ok.cap)
    exact ((can t h0).band.sub ((bd .cmp).grow (by price))).sub ((bd .rem).grow (by price))

end BeamTest

/-! ## Trace targets

One can take input trace values using only a Work20 field,
even for exit cells.
-/

namespace Cell

public theorem take_safe20 (hc : Ev c.Ok) {z : ℋ Entry} (hd : BeamCap d)
    {b : ℝ} (hz : (workV 20).Env carrier d b z) :
    Fed c.slots d (-b - 0.001) (c.take z) := /-impl-/ by
  intro i hi
  have hp := slot_has hc hi
  simp only [take_grab]
  exact (has_inCut hp).safe (samples20 hp) (z_cap hd) hz

public theorem take_real20 (hc : Ev c.Ok) {z : ℋ Entry} (hz : EntryReal (workV 20) z) :
    FedReal c.slots (c.take z) := /-impl-/ by
  intro i hi
  have hp := slot_has hc hi
  simp only [take_grab]
  exact (has_inCut hp).isReal (samples20 hp) hz

end Cell

public theorem Logged.take {f : ℋ LF} {l : ℋ Logbook} (ok : Logged d f l)
    (hm : Matches (fun c => l c .act)) (hc : Ev c.Ok) :
    FedEq c.slots (c.take (pastePage l .act)) (c.take (l c .act)) := /-impl-/ by
  intro i hi
  have port := slot_has hc hi
  have cut := has_inCut port
  simp only [take_grab]
  exact BeamTest.read_same (v := pageRegion c) cut
    (fun h => ⟨cut.samples h, (BeamTest.work_sub _ (samples20 port h)).1⟩)
    (ok.act_local hm hc).high

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
