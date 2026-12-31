module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast.Derivation.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterNilBeam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamMixedDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLiftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLedgerAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamMixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamCellAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamResponseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRowAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamTraceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotPolarCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarCharges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Extraction on a batch of inputs

Extract the fields and traces needed
for the principal calculation from the raw cell solution.

* `balance_of_nil`: given pure charges on nonempty faces, transfer
  the scaled polynomial equation from NilBeam.
* `Admits.balance`: implement for coefficients on a batch of
  inputs. Each such coefficient has a projected key. Given a
  candidate wave charge with that key (a `Stamp`), only this charge
  occurs in powers; in particular there's no LF obstruction.
* `Admits.observe`: also get the observed coefficients from disk
  evaluations up to negligible error. In particular we get incoming
  virtual traces.
* `unit_carry`: single leaf conclusion (propagation of homogeneous wave).
* `SetUp` for the row case, and identification of the output trace
  with the desired row output.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast.Derivation

set_option autoImplicit false

open scoped Dominance Price
open ER
open Cell Fifth Scale
open Far (Charge)
open scoped Accelerate FastAdditive

variable {ι : Type}

/-! ## Transfer of polynomial expressions

At one point we compare two squarefree PDE input jets. On one
side, over ℂ (with estimates), on the other, over asymptotic jets
`K.J4`. We only match the two sides at value level; this commutes
with taking the polynomial residual.
-/

namespace Transfer

/-- Value coefficient transfer. -/
structure Has (x : ℋ ℂ) (y : K.J4) : Prop where
  modt : K.Modt x
  asc : K.asc x = y.coeff []

namespace Has
variable {x x' : ℋ ℂ} {y y' : K.J4}

theorem congr (h : Has x y) (e : Ev (x = x')) (e' : y = y') : Has x' y' :=
  ⟨h.modt.congr e, by rw [←e', ←asc_congr e, h.asc]⟩

theorem zero : Has 0 0 := ⟨Negl.zero.modt, asc_zero _⟩

theorem add (h : Has x y) (k : Has x' y') : Has (x+x') (y+y') :=
  ⟨h.modt.add k.modt, by rw [asc_add h.modt k.modt, h.asc, k.asc]; rfl⟩

theorem mul (h : Has x y) (k : Has x' y') : Has (x*x') (y*y') :=
  ⟨h.modt.mul k.modt, by rw [asc_mul h.modt k.modt, h.asc, k.asc, Jet.coeff_mul_nil]⟩

theorem sum (s : Finset ι) {x : ℋ (ι → ℂ)} {y : ι → K.J4}
    (h : ∀ i, Has (x i) (y i)) : Has (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem cancel (h : Has x y) (k : Has (x*x') (y*y'))
    (hn : ¬ K.Negl x) (hm : K.Modt x') : Has x' y' := by
  refine ⟨hm, mul_left_cancel₀ ((asc_eq_zero h.modt).not.mpr hn) ?_⟩
  rw [←asc_mul h.modt hm, k.asc, h.asc, Jet.coeff_mul_nil]

theorem rat (q : ℚ) : Has (algebraMap ℚ ℂ q) (algebraMap ℚ K.J4 q) :=
  ⟨(K.const_bd _).modt, by
    rw [asc_const]
    change _ = algebraMap ℚ (K.A ℂ) q
    simp⟩

theorem pow (h : Has x y) (n : ℕ) : Has (x^n) (y^n) := by
  induction n with
  | zero => simpa using rat 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

end Has

-- Wrapper as in `term`, to avoid defeq blowup comparing nil expressions.

def termJ (s : Finset ι) (y : Nil ι K.J4) : K.J4 := y.coeff s

def Lifts (x : ℋ (Nil ι ℂ)) (y : Nil ι K.J4) : Prop :=
  ∀ s, Has (term s x) (termJ s y)

theorem const {x : ℋ ℂ} {y : K.J4} (h : Has x y) : Lifts (ι := ι) (Nil.C x) (Nil.C y) := by
  classical
  intro s
  by_cases hs : s = ∅
  · simpa [term, termJ, Nil.coeff_C, hs] using h
  simpa [term, termJ, Nil.coeff_C, hs] using Has.zero

/-- Coefficientwise polynomial transfer. -/
def rel : PolyRel Cur (Nil ι ℂ) (Nil ι K.J4) where
  rel _ x y := Lifts (x inferInstance) y
  zero _ _ := Has.zero
  rat q := const (Has.rat q)
  add h k s := (h s).add (k s)
  mul h k s := by
    classical
    simp only [term, termJ, Nil.coeff_mul]
    exact Has.sum _ fun t => (h t).mul (k _)

def baseRel : PolyRel Cur ℂ (Nil ι K.J4) where
  rel _ x y := Has (x inferInstance) (Nil.base y)
  zero _ := Has.zero
  rat q := Has.rat q
  add h k := h.add k
  mul h k := by rw [map_mul]; exact h.mul k

private theorem ground_num {b : Ground} (h : b.Good) (i : IdS) :
    b.j.num i = b.j.den * b.f i :=
  congrFun (Inp.num_eq_F (j := b.j) h.inv h.mul) i

variable {b g : ℋ Ground} {e : ℝ} {k : Inp (Nil ι K.J4)} {y : Ten K.J4}

/-- Equation on the asymptotic side. Numerator = denominator times
F of the empty face (represented here by y). -/
def ExactLaw (k : Inp (Nil ι K.J4)) (y : Ten K.J4) : Prop :=
  ∀ i, k.num i = k.den * Nil.C (y i)

-- First identify y at value level by cancellation at the empty face.

private theorem baseF (hf : Fog e b g)
    (h : ∀ i, Has (b.j i) (Nil.base (k i))) (hy : ExactLaw k y) (i : IdS) :
    Has (b.f i) (y i) := by
  have hd : Has b.j.den (Nil.base k.den) :=
    Inp.den.polyrel baseRel 0 (fun _ => b.j) k h
  refine hd.cancel ?_ hf.den.lo.not_negl ((hf.f.left.coord i).modt)
  have n : Has (b.j.num i) (Nil.base (k.num i)) :=
    Inp.num.polyrel baseRel 0 (fun _ => b.j) k h i
  refine n.congr (hf.good.mono fun hg => ground_num hg i) ?_
  rw [hy i, map_mul]
  rfl

theorem balance (hf : Fog e b g) {j : ℋ (Stack ι)} (hb : Ev (j ∅ = b.j))
    (h : ∀ i, Lifts (lists j i) (k i))
    (hy : ExactLaw k y) :
    Balance b j := by
  have hf' : ∀ i, Has (b.f i) (y i) :=
    baseF hf (fun i => (h i ∅).congr (hb.mono fun h => congrFun h i) rfl) hy
  refine ⟨hf.good, hf.det, hb, fun i => (hf' i).modt, fun s i => (h i s).modt, ?_⟩
  intro s r
  refine .pi fun i => ?_
  have n : Has (residual j b.f s i) (termJ s (resid k (fun a => Nil.C (y a)) i)) :=
    resid_poly rel (fun _ => lists j) k h
      (fun _ a => Nil.C (b.f a)) (fun a => Nil.C (y a)) (fun a => const (hf' a)) i s
  refine (asc_eq_zero n.modt).mp ?_ r
  rw [n.asc, resid, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy i, sub_self]
  rfl

/-- Frequency rescaling, on the asymptotic nil ring. -/
def scaled (k : Inp (Nil ι K.J4)) (r : K.J4) := k.scale (Nil.C r)

theorem ExactLaw.scaled' (h : ExactLaw k y) (r : K.J4) :
    ExactLaw (scaled k r) (fun i => r^2 * y i) := by
  intro i
  rw [scaled, Inp.num_scale, Inp.den_scale, Pi.smul_apply, smul_eq_mul, h i, map_mul, map_pow]
  exact mul_left_comm ..

def coeffSheet (j : Sheet (Nil ι K.J4)) (s : Finset ι) : Sheet K.J4 :=
  fun i => termJ s (j i)

theorem coeff_inp (j : Sheet (Nil ι K.J4)) (s : Finset ι) (r : K.J4) (i : IdI) :
    termJ s (scaled (j.inp K.diff4.nil) r i) =
      r ^ i.weight * (coeffSheet j s).inp K.diff4 i := by
  rw [scaled, Inp.scale, ←map_pow, termJ, Nil.coeff_C_mul]
  cases i with
  | data k => cases k <;> rfl
  | _ => rfl

theorem exact_of_sheet {j : Sheet (Nil ι K.J4)} (hj : j.Good)
    (h : ∀ s : Finset ι, s ≠ ∅ → ∀ i, termJ s (j.F K.diff4.nil i) = 0) :
    ∃ y, ExactLaw (j.inp K.diff4.nil) y := by
  classical
  refine ⟨fun i => termJ ∅ (j.F K.diff4.nil i), fun i => ?_⟩
  have e : j.F K.diff4.nil i = Nil.C (termJ ∅ (j.F K.diff4.nil i)) := by
    apply Nil.ext
    intro s
    rw [Nil.coeff_C]
    by_cases hs : s = ∅
    · subst s; rw [ite_eq_left rfl]; rfl
    rw [ite_eq_right hs]; exact h s hs i
  rw [←e]
  exact congrFun (Inp.num_eq_F (j := j.inp K.diff4.nil) hj.inv hj.mul) i

theorem has_of_jet {x : ℋ (X 4)} {f : ℋ (X 4 → ℂ)} {j : K.J4} (h : K.HasJet x f j) :
    Has (f x) j := ⟨h.modt [], h.asc []⟩

def νJ : K.J4 := Jet.const (K.asc ν)

theorem ν_has : Has ν νJ := ⟨ν_mag.bd.modt, rfl⟩

end Transfer

variable [Epoch]

/-! ## From NilBeam to the scaled polynomial equation -/

open Classical in
/-- Stack of input jets keeping just one charge per nonempty face,
taking pure duct phases for harmonics. -/
def stack [Cur] (c : Cell) (f : LF) (u : Finset ι → Entry)
    (q : Finset ι → Charge) (x : X 4) : Stack ι :=
  fun s => if s = ∅ then (low f x).j else input c (q s) (u s (q s)) x

variable {c : ℋ Cell} {f : ℋ LF} {e : ℝ} {x : ℋ (X 4)}

section transfer
open Transfer

private theorem jet_zero (hx : (view c).has x) {w : ℋ CTenF} {j : Ten K.J4}
    (h : K.CJ x w j) (hn : (view c).Null w) : j = 0 :=
  h.zero_iff.mpr fun v r =>
    ((View.Null.bare_sym (d := view c) hn x hx 0 r).kword v).mono (by simp)

private theorem jet_replace (hx : (view c).has x) {w u : ℋ CTenF} {j : Ten K.J4}
    (h : K.CJ x w j) (hn : (view c).Null (w-u)) : K.CJ x u j := by
  have t : K.CJ x (w-u) (K.jetC4 x (w-u)) :=
    CJ.of_sym (View.Null.bare_sym (d := view c) hn x hx 0 0)
  rw [jet_zero hx t hn] at t
  intro i
  simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, sub_sub_cancel] using (h i).sub (t i)

variable {w R : ℋ (Finset ι → CTenF)}
  {u : ℋ (Finset ι → Entry)} {q : ℋ (Finset ι → Charge)}

private theorem exact_nil (hx : (view c).has x) (h : NilBeamAt x f w R)
    (hn : ∀ s : Finset ι, s.Nonempty → (view c).Null (R s)) :
    ∃ y, ExactLaw (scaled ((beamNil x f w).inp K.diff4.nil) νJ) y := by
  have eq (s : Finset ι) (hs : s ≠ ∅) (i) :
      termJ s ((beamNil x f w).F K.diff4.nil i) = 0 := by
    refine (h.eqn s hs i).trans ?_
    rw [jet_zero hx (h.source s) (hn s (Finset.nonempty_iff_ne_empty.mpr hs)),
      Pi.zero_apply, neg_zero]
  obtain ⟨_, hy⟩ := exact_of_sheet h.good eq
  exact ⟨_, hy.scaled' _⟩

private theorem lifts_nil (hx : (view c).has x) (h : NilBeamAt x f w R)
    (hn : ∀ s : Finset ι, s.Nonempty → (view c).Null (w s - emit c (q s) (u s (q s))))
    (i : IdI) :
    Lifts (lists (stack c f u q x) i) (scaled ((beamNil x f w).inp K.diff4.nil) νJ i) := by
  intro s
  rw [coeff_inp]
  change Transfer.Has (stack c f u q x s i) _
  by_cases hs : s = ∅
  · have e : coeffSheet (beamNil x f w) s = lfJet x f := by
      funext i
      simp [coeffSheet, termJ, beamNil, hs]
    simp only [stack, ite_eq_left hs, e]
    exact (ν_has.pow _).mul (has_of_jet (Frozen.Lift.input_RJ h.base.jet i))
  · have e : coeffSheet (beamNil x f w) s = Sheet.wave (K.jetC4 x (w s)) := by
      funext i
      simp [coeffSheet, termJ, beamNil, hs]
    simp only [stack, ite_eq_right hs, e]
    exact (ν_has.pow _).mul (has_of_jet (wave_CJ
      (jet_replace hx (h.fields s) (hn s (Finset.nonempty_iff_ne_empty.mpr hs))) i))

/-- If the NilBeam equation holds on physical fields w, with negligible
low-frequency obstruction R, and they agree in powers with the
modulated fields for our chosen charges, we have `Balance`. -/
theorem balance_of_nil [BeamOK] (hf : BeamLF e f) (hx : (view c).has x)
    (h : NilBeamAt x f w R)
    (hw : ∀ s : Finset ι, s.Nonempty → (view c).Null (w s - emit c (q s) (u s (q s))))
    (hr : ∀ s : Finset ι, s.Nonempty → (view c).Null (R s)) :
    Balance (low f x) (stack c f u q x) := by
  have b : Ev (stack c f u q x ∅ = (low f x).j) := by simp [stack]
  obtain ⟨_, hy⟩ := exact_nil hx h hr
  exact balance (fog hf hx) b (lifts_nil hx h hw) hy

end transfer

/-! ## Key selection -/

variable [BeamOK]
open Far (Word)

/-- Candidate charge for a key w: valid at the vertex with projected
key w, a non-low charge (duct harmonic or mixed). -/
structure Stamp (c : ℋ Cell) (w : ℋ Word) (q : ℋ Charge) : Prop
    extends Kind c q where
  vertex : Ev (q.AtVertex board c.vertex)
  key : Ev (c.key q = w)

namespace Stamp

variable {w : ℋ Word} {q q' : ℋ Charge}

variable {b : ℋ Addr} {n : ℋ ℤ}

theorem harmonic (hc : Ev c.Ok) (hb : Ev (b ∈ c.slots)) (hn : Tone n) :
    Stamp c (c.note b n) (.harm (c.port b) n) := by
  have hp : Ev (c.Has (c.port b)) := by evt [cellNet, hc, hb]; exact hc.has hb
  refine ⟨.harm hp hn, ?_, ?_⟩
  · evt [hp]
    exact hp.vertex
  · evt [cellNet, hc, hb]
    rw [Cell.key, Charge.word, note]
    exact congrArg (fun a => (book.recipe c.vertex).proj (Far.single a n)) (hc.slot hb)

theorem unique (h : Stamp c w q) (hc : Ev c.Ok) (hm : Mem q')
    (hv : Ev (q'.AtVertex board c.vertex)) (hk : Ev (c.key q' = w)) : Ev (q' = q) := by
  evt [cellNet, hc, hm, hv, hk, h.listed, h.vertex, h.key] with _e hc hm hv hk m v k
  exact CellNet.book_ok.word_unique hc.vertex (mem_charges.mp hm).1 hv
    (mem_charges.mp m).1 v (hk.trans k.symm)

omit [BeamOK] in
theorem high (h : Stamp c w q) : Ev (q ≠ .lf) := by
  rcases h.cases with ⟨v, w, r⟩ | ⟨p, n, _, _, r⟩ <;> evt [r] <;> rw [r] <;> simp

/-! For a pure-key solution page, only the chosen charge occurs up to
negligible corrections. First do value estimates; extend to jets
automatically by interpolation. -/

variable {u : ℋ Entry} (k : Stamp c w q) (he : BeamCap e)
  {r : ℝ} (hu : (view c).Env carrier e r u) (hp : PureEntry c w u)

omit [Epoch] [BeamOK] in
private theorem bare_negl {l : View K (X 4)} {u : ℋ CTenF}
    (hu : l.bare.Null u) (hx : l.has x) : K.Negl (u x) :=
  fun r => (hu.bare_sym x hx 0 r).kval

include k hu

omit [BeamOK] in
theorem mode (cap : BeamCap e) : Mode e c q (u q) :=
  ⟨cap, k.toKind, (hu.band q k.listed).cap,
    fun {x} hx ho => View.Null.bare_sym (d := (view c).restrict (fun y => ¬ On q y))
      (hu.support q k.listed) x ⟨hx, ho⟩ e⟩

include hp

private theorem other (hx : (view c).has x) (hm : Mem q') (h : ¬ Ev (q' = q)) :
    K.Negl (u q' x) := by
  by_cases ho : On q' x
  · refine bare_negl (l := view c) (hp q' hm (Ev.not_iff.mpr fun he =>
      h (k.unique (view_ok hx) hm ((charge hx).atVertex ho) he))) hx
  · exact bare_negl (l := (view c).restrict (fun y => ¬ On q' y)) (hu.support q' hm) ⟨hx, ho⟩

include he

theorem low : (view c).Null u.low := by
  apply ((view_reg c).mono he.gt_a.le).null hu.low.cap
  intro r x hx
  have h := other k hu hp hx (q' := .lf) (view_carrier c).low_mem
    (Ev.not_iff.mp (k.high.mono Ne.symm))
  exact (h r).dom.congr_right (.all (one_mul _).symm)

omit hp in
private theorem same (hx : (view c).has x) :
    K.Negl (carrier.wave q x • u q x - emit c q (u q) x) := by
  by_cases ho : On q x
  · exact Negl.zero.congr (by
      evt [germ hx k.toKind ho] with g
      rw [emit, g.self_of_nhds]; exact (sub_self _).symm)
  · have h : K.Negl (u q x) := fun b => ((mode k hu he).silent hx ho b).kval
    have m : K.Mag 0 (carrier.wave q x) := cis_mag _
    unfold emit
    dominance only [m, cis_mag (phase c q x), h]

omit he in
private theorem offdiag (hx : (view c).has x) (hm : Mem q') (h : ¬ Ev (q' = q)) :
    K.Negl (carrier.wave q' x • u.high q' x) := by
  have m : K.Mag 0 (carrier.wave q' x) := cis_mag _
  have n : K.Negl (u.high q' x) := by
    by_cases e : Ev (q' = .lf)
    · exact Negl.zero.congr (by evt [e]; simp [Entry.high, e])
    · exact (other k hu hp hx hm h).congr
        (by evt [Ev.not_iff.mpr e] with e; rw [Entry.high, ite_eq_right e])
  dominance only [m, n]

theorem wave : (view c).Null (u.wave - emit c q (u q)) := by
  classical
  have ha : a ≤ 2 := he.gt_a.le.trans (he.one.trans (by norm_num))
  apply ((view_reg c).mono ha).null
    (((hu.wave he.one).widen (by norm_num : (1 : ℝ) ≤ 2)).cap.sub (mode k hu he).emit_cap)
  intro b x hx
  have n : K.Negl (∑ p ∈ carrier.charges, (carrier.wave p x • u.high p x -
      if p = q then emit c q (u q) x else 0)) := by
    apply Negl.hsum (view_carrier c).count.modt
    intro p hm
    by_cases h : Ev (p = q)
    · refine (same k he hu hx).congr ?_
      evt [h, k.high] with h k
      rw [ite_eq_left h, h, Entry.high, ite_eq_right k]
    · refine (offdiag k hu hp hx hm h).congr ?_
      evt [Ev.not_iff.mpr h] with h
      rw [ite_eq_right h, sub_zero]
  refine ((n b).dom.congr_right (.all (one_mul _).symm)).congr ?_
  evt [k.listed] with h
  simp [Finset.sum_sub_distrib, h, Entry.wave, Carrier.realize]

end Stamp

/-! ## Extraction from a batch -/

/-- A batch of virtual inputs, one slot-tone per leaf. Rescale all
profiles by the common scalar `amp` to evaluate on the disk. -/
structure Batch (ι : Type) where
  slot : ι → Addr
  freq : ι → ℤ
  data : ι → Profile
  amp : ℝ

namespace Batch
variable (m : Batch ι)

/-- Feed for disk evaluation. -/
def feed (i : ι) : Feed :=
  pingFeed (m.slot i) (m.freq i) (m.amp • m.data i)

variable [Fintype ι]

/-- Linear family of disk inputs. -/
def load (t : ι → ℝ) : Feed := ∑ i, t i • m.feed i

omit [Epoch] [BeamOK] in
theorem at_slot (g : Function.Injective m.slot) (t : ι → ℝ) (i : ι) :
    m.load t (m.slot i) = pulse (m.freq i) ((t i * m.amp) • m.data i) := by
  rw [load, Finset.sum_apply, Finset.sum_eq_single i]
  · funext n
    by_cases h : n = m.freq i <;> simp [feed, pingFeed, pulse, h, smul_smul]
  · intro j _ hj
    simp [feed, pingFeed, g.ne hj]
  · simp

omit [Epoch] [BeamOK] in
theorem load_eq (g : Function.Injective m.slot) (t : ι → ℝ) {v : Feed}
    (on : ∀ i, v (m.slot i) = pulse (m.freq i) ((t i * m.amp) • m.data i))
    (off : ∀ b, (∀ i, m.slot i ≠ b) → v b = 0) :
    m.load t = v := by
  funext b
  by_cases hb : ∃ i, m.slot i = b
  · obtain ⟨i, rfl⟩ := hb
    rw [at_slot m g t i, on i]
  simp only [not_exists] at hb
  rw [off b hb, load, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by simp [feed, pingFeed, hb i]

variable [Cur] (c : Cell)

def key (s : Finset ι) : Word := ∑ i ∈ s, c.note (m.slot i) (m.freq i)

/-- Coefficient page entry, unscaled back. -/
def page (f : LF) (s : Finset ι) : Entry :=
  c.mixRaw f m.amp⁻¹ m.feed s
end Batch

/-- Batch hypotheses. -/
structure Admits (e : ℝ) (c : ℋ Cell) (f : ℋ LF) (m : ℋ (Batch ι)) : Prop where
  ok : Ev c.Ok
  lf : BeamLF e f
  slot (i) : Ev (m.slot i ∈ c.inputs)
  inj : Ev (Function.Injective m.slot)
  tone (i) : Tone (m.freq i)
  amp : ∃ r, K.Mag r m.amp
  small (i) : K.Rapid (e-a) (20+duration c) (m.amp • m.data i)

/-- Charge assignment with correct projected keys. -/
def Selects (c : ℋ Cell) (m : ℋ (Batch ι)) (q : ℋ (Finset ι → Charge)) : Prop :=
  ∀ s : Finset ι, s.Nonempty → Stamp c (m.key c s) (q s)

variable {m : ℋ (Batch ι)} {q : ℋ (Finset ι → Charge)} {s : Finset ι}

namespace Admits

variable (h : Admits e c f m)
include h

omit [BeamOK] in
theorem in_slots (i) : Ev (m.slot i ∈ c.slots) := by
  evt [h.slot i] with hi
  exact c.inputs_sub hi

theorem port (i) : Ev (c.Has (c.port (m.slot i))) := by
  evt [cellNet, h.ok, h.in_slots i] with _e ho hi
  exact ho.has hi

theorem stamp (i) :
    Stamp c (m.key c {i}) (.harm (c.port (m.slot i)) (m.freq i)) := by
  simpa [Batch.key] using Stamp.harmonic h.ok (h.in_slots i) (h.tone i)

omit [BeamOK] in
theorem disk_feed (i) : disk c e (m.feed i) := by
  intro b _
  by_cases hc : Ev (m.slot i = b)
  · refine (safe_pulse (h.tone i) (h.small i)).congr ?_
    evt [hc]; simp only [Batch.feed, pingFeed, ite_eq_left hc]
  · refine Safe.zero.congr ?_
    evt [Ev.not_iff.mpr hc] with hc
    simp [Batch.feed, pingFeed, hc]

omit [BeamOK] h in
theorem pure_feed (i) :
    PureFeed c c.inputs (c.note (m.slot i) (m.freq i)) (m.feed i) := by
  intro b _ n hn
  refine Vanish.zero.congr ?_
  evt [hn]
  by_cases h : m.slot i = b
  · have : n ≠ m.freq i := by rintro e; apply hn; rw [h, e]
    simp [Batch.feed, pingFeed, h, pulse, this]
  simp [Batch.feed, pingFeed, h]

variable [Fintype ι]

omit [BeamOK] in
theorem disk_load {t : ℋ (ι → ℝ)} (ht : K.Bd 0 t) :
    disk c e (m.load t) :=
  disk.sum _ fun i _ => (h.disk_feed i).smul_zero (ht.coord i)

theorem env (s : Finset ι) :
    ∃ r, (view c).Env carrier e r (m.page c f s) := by
  have a := (Bounds.mix (u := fun t => c.raw f (m.load t)) (fun _ ht =>
    (raw_solution h.ok h.lf (h.disk_load ht)).bounds) s).env
  obtain ⟨r, b⟩ := h.amp
  have g := a.smul (show K.Bd _ (Complex.ofReal (m.amp⁻¹ ^ s.card)) from
    (b.inv.bd.pow s.card).mono_left (by simp))
  simp only [Complex.coe_smul] at g
  exact ⟨_, g⟩

theorem pure (s : Finset ι) : PureEntry c (m.key c s) (m.page c f s) := by
  have k := raw_mixes h.ok h.lf
  have a := k.degree (fun i => (h.disk_feed i).fed) (fun i => (h.disk_feed i).fed)
    (fun i => pure_feed i) (fun i => pure_feed i) s
  obtain ⟨r, b⟩ := h.amp
  intro q hm hv
  exact (a q hm hv).const_smul ((b.inv.bd.pow s.card).modt)

theorem mode {q' : ℋ Charge} (hk : Stamp c (m.key c s) q') : Mode e c q' (m.page c f s q') :=
  hk.mode (h.env s).choose_spec h.lf.cap

/-- The scaled equation for the pure fields. -/
theorem balance (hq : Selects c m q) (hx : (view c).has x) :
    Balance (low f x) (stack c f (m.page c f) q x) :=
  let ⟨_, b⟩ := h.amp
  balance_of_nil h.lf hx (nil_raw h.ok h.lf b.inv.bd.modt h.disk_feed hx)
    (fun s hs => (hq s hs).wave h.lf.cap (h.env s).choose_spec (h.pure s))
    (fun s hs => (hq s hs).low h.lf.cap (h.env s).choose_spec (h.pure s))

/-- Desired charge equation even when stamp selected only eventually. -/
theorem equation (hq : Selects c m q) (hx : (view c).has x) (hs : s.Nonempty)
    {q' : ℋ Charge} (hk : Stamp c (m.key c s) q') :
    K.Negl ((low f x).lin (input c q' (m.page c f s q') x) +
      forcing (low f x) (stack c f (m.page c f) q x) s) := by
  refine ((h.balance hq hx).linear hs).congr ?_
  evt [(hq s hs).unique h.ok hk.listed hk.vertex hk.key] with eq
  rw [eq, stack, ite_eq_right hs.ne_empty]

end Admits

/-! ## Observing a coefficient -/

omit [Epoch] [BeamOK] in
private theorem mono_mix [Cur] (s : Finset ι) (x : Ten ℂ) :
    K.mix (fun t => (∏ i ∈ s, t i) • x) s = x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have a :
        K.polarD (Pi.single i (1 : ℝ))
          (fun t => (∏ j ∈ insert i s, t j) • x) =
        fun t => (∏ j ∈ s, t j) • x := by
      funext t
      have p (u : ℝ) :
          (∏ j ∈ insert i s, (t + u • (Pi.single i (1 : ℝ) : ι → ℝ)) j) • x =
          t i • ((∏ j ∈ s, t j) • x) + u • ((∏ j ∈ s, t j) • x) := by
        have e : ∏ j ∈ s, (t + u • (Pi.single i (1 : ℝ) : ι → ℝ)) j = ∏ j ∈ s, t j :=
          Finset.prod_congr rfl fun j hj => by
            have hji : j ≠ i := by rintro rfl; exact hi hj
            simp [Pi.single_eq_of_ne hji]
        rw [Finset.prod_insert hi, e, mul_smul]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, add_smul]
      unfold polarD
      simp only [p, pcoeff_add, pcoeff_const, pcoeff_arc_smul]
      simp
    rw [mix_insert _ _ hi, a]
    exact ih

/-- Monomial in disk parameters, including amplitude rescaling. -/
def Batch.factor (m : Batch ι) (s : Finset ι) (t : ι → ℝ) : ℝ :=
  ∏ i ∈ s, (t i * m.amp)

variable [Fintype ι]

omit [BeamOK] in
/-- For observations linear in the solution (traces or a charge component),
it's enough to know the observation in powers is a monomial on the
disk to identify its page coefficient in powers. -/
theorem Admits.observe (h : Admits e c f m) (s : Finset ι)
    (L : ℋ (Entry → Ten ℂ)) (hl : Ev (IsLinearMap ℝ L))
    (x : ℋ (Ten ℂ))
    (hz : ∀ t : ℋ (ι → ℝ), K.Bd 0 t → K.Negl (L (c.raw f (m.load t)) - m.factor s t • x)) :
    K.Negl (L (m.page c f s) - x) := by
  obtain ⟨r, ha⟩ := h.amp
  have n := mix_congr_negl (f := fun t => L (c.raw f (m.load t)))
    (g := fun t => m.factor s t • x) hz s
  have p : K.Negl ((m.amp⁻¹^s.card) •
      (K.mix (fun t => L (c.raw f (m.load t))) s - K.mix (fun t => m.factor s t • x) s)) := by
    intro d
    exact ((ha.inv.bd.pow s.card).smul (n (d-(-r*s.card)))).mono (by price)
  refine p.congr ?_
  evt [ha.lo.ne_zero, hl] with ha hl
  have a := K.mix_map (fun t => c.raw f (m.load t)) s (hl.mk' L)
  change K.mix (fun t => L (c.raw f (m.load t))) s = L _ at a
  rw [a, smul_sub, Batch.page, mixRaw, hl.map_smul]
  simp only [Batch.factor, Finset.prod_mul_distrib, Finset.prod_const, mul_smul]
  rw [mono_mix, inv_pow, inv_smul_smul₀ (pow_ne_zero _ ha)]
  rfl

namespace Admits

omit [Epoch] [BeamOK] in
private theorem eval_linear {L : Entry → Feed} (hl : IsLinearMap ℂ L)
    {b : Addr} {n : ℤ} {y : X 3} :
    IsLinearMap ℝ (fun z => L z b n y) := by
  have a : IsLinearMap ℝ L := ((hl.mk' L).restrictScalars ℝ).isLinear
  refine ⟨fun u v => ?_, fun r u => ?_⟩
  · rw [a.map_add]; rfl
  · rw [a.map_smul]; rfl

variable (h : Admits e c f m)
include h

omit [BeamOK] in
theorem give (s : Finset ι) (b : ℋ Addr) (n : ℋ ℤ) (w : ℋ Profile)
    (hz : ∀ t : ℋ (ι → ℝ), K.Bd 0 t →
      K.Similar (c.give (c.raw f (m.load t)) b n) (m.factor s t • w)) :
    K.Similar (c.give (m.page c f s) b n) w := by
  intro y
  refine h.observe s (fun z => c.give z b n y) ?_ _ (fun t ht => hz t ht y)
  evt []
  exact eval_linear (give_linear c)

theorem take (i : ι) :
    K.Similar (c.take (m.page c f {i}) (m.slot i) (m.freq i)) (m.data i) := by
  intro y
  refine h.observe {i} (fun z => c.take z (m.slot i) (m.freq i) y) ?_ _ ?_
  · evt []
    exact eval_linear (take_linear c)
  intro t ht
  have r := raw_solution h.ok h.lf (h.disk_load ht)
  refine (r.ends.start _ (h.slot i) (m.freq i) y).congr ?_
  evt [h.inj] with hinj
  simp [m.at_slot hinj, pulse, Batch.factor]

theorem solo (hq : Selects c m q) (i : ι) :
    Solo e c (c.port (m.slot i)) (m.freq i) f
      (m.page c f {i} (.harm (c.port (m.slot i)) (m.freq i)))
      (m.data i) := by
  refine ⟨signal (h.port i) (h.tone i) h.lf (h.mode (h.stamp i)) (h.take i), ?_⟩
  intro d x hx
  have a := h.equation hq hx (Finset.singleton_nonempty i) (h.stamp i)
  exact ((a.sub ((h.balance hq hx).singleton i)).congr
    (.all (add_sub_cancel_right ..))) _

theorem at_new {b : ℋ Addr} {n : ℋ ℤ}
    (hb : Ev (b ∈ c.slots \ c.inputs)) (hn : Tone n)
    (hk : Stamp c (m.key c s) (.harm (c.port b) n)) :
    Signal e c (c.port b) n f (m.page c f s (.harm (c.port b) n)) 0 := by
  have hp : Ev (c.Has (c.port b)) := by
    evt [cellNet, h.ok, hb] with _e g hb
    exact g.has (Finset.mem_sdiff.mp hb).1
  refine signal hp hn h.lf (h.mode hk) ?_
  intro y
  simpa using take_new h.ok (h.env s).choose_spec hb n y

end Admits

/-! ## Single leaf -/

section One
variable {p : ℝ} {m : ℋ (Batch Unit)} (g : Admits e c f m)
  (hu : K.Rapid (e-a) p (m.data ()))
include g

omit [BeamOK] in
private theorem unit_param (t : ℋ (Unit → ℝ)) (ht : K.Bd 0 t) :
    let r : ℋ ℂ := Complex.ofReal (m.factor {()} t)
    K.Modt r ∧ K.Rapid (e-a) (20+duration c) (r • m.data ()) ∧
    Ev (m.load t = pingFeed (m.slot ()) (m.freq ()) (r • m.data ())) := by
  obtain ⟨_, ha⟩ := g.amp
  simp only [Batch.factor, Finset.prod_singleton, Complex.coe_smul]
  refine ⟨(((ht.coord ()).mul ha.bd).mono_left ?_).modt,
    ((g.small ()).smul_zero (ht.coord ())).congr (.all (smul_smul ..)), ?_⟩
  · simp
  evt [g.inj] with g
  apply Batch.load_eq m g
  · rintro ⟨⟩
    simp [pingFeed]
  · intro b h
    simp [pingFeed, h ()]

include hu

private theorem unit_pass :
    K.Similar (c.give (m.page c f {()}) (m.slot ()) (m.freq ()))
      (c.pass f (m.slot ()) (m.freq ()) (m.data ())) := by
  have a := passLaw g.ok (g.slot ()) (g.tone ()) e
  refine g.give _ _ _ _ fun t ht => ?_
  obtain ⟨r, hv, he⟩ := unit_param g t ht
  refine ((a.small g.lf hv).trans ((a.linear g.lf).smul hu r)).congr ?_ ?_
  · evt [he]; rw [he]
  · simp

private theorem unit_field (hx : (view c).has x) :
    K.Negl (m.page c f {()} (.harm (c.port (m.slot ())) (m.freq ())) x -
      c.response f (m.slot ()) (m.freq ()) (m.data ()) x) := by
  have a := responseLaw g.ok (g.slot ()) (g.tone ()) e
  refine g.observe {()} (fun z => z (.harm (c.port (m.slot ())) (m.freq ())) x)
    (by evt []; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩) _ (fun t ht => ?_)
  obtain ⟨r, hv, he⟩ := unit_param g t ht
  have n := Stamp.bare_negl (l := view c) ((a.small g.lf hv).add (a.smul g.lf hu r)) hx
  refine n.congr ?_
  evt [he]; rw [he]
  simp only [Pi.sub_apply, Pi.smul_apply, Complex.coe_smul, sub_add_sub_cancel]

theorem unit_carry : Carry c (m.slot ()) (m.freq ()) e p f (m.data ()) := by
  have q : Selects c m (fun _ => .harm (c.port (m.slot ())) (m.freq ())) := by
    intro s hs
    have hs' : s = {()} := by
      obtain ⟨⟨⟩, h⟩ := hs
      ext ⟨⟩; simp [h]
    rw [hs']
    exact g.stamp ()
  refine (g.solo q ()).carry hu.pays
    (records (g.port ()) (g.tone ()) (unit_pass g hu))
    ((passLaw g.ok (g.slot ()) (g.tone ()) e).rapid g.lf hu) (fun _ hx => ?_)
  simpa only [neg_sub] using (unit_field g hu hx).neg

end One

/-! ## Row drive -/

/-- One launch problem, with arity frozen. -/
structure Play (N : ℕ) where
  g : Gate
  ep : ℤ
  leaf : Fin N → Addr
  out : Addr
  n : ℤ
  f : LF
  u : Addr → Profile
  A : Frame

/-- Tiny normalization (power used to cover small losses on leaves). -/
def κ [Cur] : ℂ := factor (-0.0000001)

variable {N : ℕ}

namespace Play
variable (r : Play N)

abbrev row : Far.Row := ⟨N, r.leaf, r.out⟩
def freq (i : Fin N) : ℤ := Far.sign i * r.n
abbrev L := r.g.label

variable [Cur]

abbrev cell := gate r.g r.ep

/-- Batch for a Play: data scaled by κ (in addition to the amplitude
scaling built into the batch calculation). -/
def batch : Batch (Fin N) where
  slot := r.leaf
  freq := r.freq
  data i := κ • r.u (r.leaf i)
  amp := K.val ^ (-21 : ℝ)

def op : Profile := rowOp r.f r.g r.ep r.row r.n r.u

def topCharge := Charge.harm (r.cell.port r.out) r.n

end Play

/-- Launch hypotheses. -/
structure SetUp (e : ℝ) (r : ℋ (Play N)) : Prop where
  gate : OnBoard r.g
  row : Ev (r.g.HasRow r.row)
  frame (x : ℋ (X 4)) : (view r.cell).has x → Match r.g r.ep x r.A
  lf : BeamLF e r.f
  tone : Tone r.n
  ripe : Ripe r.row e 0 r.u

omit [Epoch] [BeamOK] in
theorem κmag : K.Mag (-0.0000001) κ := factor_mag _

theorem row_wf {g : ℋ Gate} (hg : OnBoard g) {r : ℋ Far.Row} (hr : Ev (g.HasRow r)) :
    Ev (r.WF g.ins g.outs) := by
  evt [hg.valid.clear.wf, hr] with w h
  obtain ⟨_, hk, e⟩ := h
  rw [←e]; exact w.row _ hk

namespace SetUp

variable {r : ℋ (Play N)} (h : SetUp e r)
include h

theorem wf : Ev (r.row.WF r.g.ins r.g.outs) := row_wf h.gate h.row

theorem ok : Ev r.cell.Ok := by
  evt [cellNet, h.gate] with _e hg
  exact gate_ok hg _

theorem arity : N = 3 ∨ N = 4 := by
  have a : Ev (N = 3 ∨ N = 4) := h.wf.mono fun w => w.arity
  simpa using a

theorem leaf_input (i : Fin N) : Ev (r.leaf i ∈ r.cell.inputs) := by
  evt [cellNet, h.gate, h.wf] with _e hg w
  rw [Play.cell, inputs_gate hg]
  exact w.in_mem i

theorem out_mem : Ev (r.out ∈ r.cell.slots \ r.cell.inputs) := by
  evt [cellNet, h.gate, h.wf, h.gate.valid.clear.wf] with _e hg w d
  rw [Play.cell, slots_gate hg, inputs_gate hg]
  exact Finset.mem_sdiff.mpr
    ⟨Finset.mem_union_right _ w.out_mem, Finset.disjoint_right.mp d.disjoint w.out_mem⟩

theorem out_port : Ev (r.cell.Has (r.cell.port r.out)) := by
  evt [cellNet, h.ok, h.out_mem] with _e ok hm
  exact ok.has (Finset.mem_sdiff.mp hm).1

omit h [BeamOK] in
theorem duration_zero (r : ℋ (Play N)) : duration r.cell = 0 := duration_none (.all rfl)

omit [BeamOK] in
theorem freq (i : Fin N) : Tone (r.freq i) := by
  unfold Play.freq Far.sign
  by_cases hi : i.val + 1 = N
  · simpa [hi] using h.tone.neg
  simpa [hi] using h.tone

omit [BeamOK] in
theorem data (i : Fin N) : K.Rapid (e-a) 0.0000001 (r.batch.data i) := by
  have hi : Ev (r.leaf i ∈ r.row.inputs) := .all (r.row.leaf_mem i)
  exact ((h.ripe _ hi).smul κmag.bd).mono le_rfl (by price)

theorem admits : Admits e r.cell r.f r.batch :=
  ⟨h.ok, h.lf, h.leaf_input, h.wf.mono fun w => w.inj, h.freq, ⟨_, K.pow_mag (-21)⟩,
    fun i => ((h.data i).smul (K.pow_mag (-21)).bd).mono le_rfl
      (by rw [duration_zero r]; norm_num)⟩

-- On the evaluation disk we can identify the full output by the row
-- law. Match batch inputs to row inputs multiplied by these weights
-- (including the amplitude and κ); pull out their product.

private def weight [Cur] (r : Play N) (t : Fin N → ℝ) (b : Addr) : ℂ :=
  ∑ i, if r.leaf i = b then t i * (r.batch.amp : ℂ) * κ else 0

private theorem weight_leaf (t : ℋ (Fin N → ℝ)) :
    Ev (∀ i, weight r t (r.leaf i) = t i * (r.batch.amp : ℂ) * κ) := by
  evt [h.wf] with w
  have g : Function.Injective r.leaf := w.inj
  simp [weight, g.eq_iff]

private theorem batch_eq (t : ℋ (Fin N → ℝ)) :
    Ev (r.batch.load t = r.row.load r.n (fun b => weight r t b • r.u b)) := by
  evt [h.wf, h.weight_leaf t] with w hw
  refine r.batch.load_eq w.inj t ?_ ?_
  · intro i
    rw [show r.batch.slot i = r.row.leaf i from rfl]
    rw [Far.Row.load, ite_eq_left (r.row.leaf_mem i), w.tone_leaf]
    simp only [Play.batch, Play.row, Play.freq, hw]
    rw [mul_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, mul_smul]
  · intro b hb
    have hv : b ∉ r.row.inputs := fun h =>
      let ⟨i, hi⟩ := (r.row.mem_inputs _).mp h
      hb i hi
    rw [Far.Row.load, ite_eq_right hv]

private theorem prod_weight (t : ℋ (Fin N → ℝ)) :
    Ev (∏ b ∈ r.row.inputs, weight r t b = (r.batch.factor Finset.univ t : ℂ) * κ ^ N) := by
  evt [h.wf, h.weight_leaf t] with w hw
  rw [Far.Row.inputs, Finset.prod_image w.inj.injOn]
  simp [Play.row, Batch.factor, hw, Complex.ofReal_prod, Finset.prod_mul_distrib]

omit [Epoch] h [BeamOK] in
private theorem weight_bd {t : ℋ (Fin N → ℝ)} (ht : K.Bd 0 t) (b : ℋ Addr) :
    K.Bd (-21) (weight r t b) := by
  apply Bd.sum
  intro i _
  by_cases h : Ev (r.leaf i = b)
  · have g : K.Mag (-21) r.batch.amp := K.pow_mag _
    have k : K.Bd (-21) (t i * (r.batch.amp : ℂ) * κ) := by dominance only [ht.coord i, g, κmag]
    exact k.congr (by evt [h]; rw [ite_eq_left h])
  · exact Bd.zero.congr (by evt [Ev.not_iff.mpr h] with h; rw [ite_eq_right h])

open Finset

theorem law : RowLaw r.g r.ep r.row r.n e := rowLaw h.gate _ h.row h.tone e

/-- Virtual outgoing trace of the full-face coefficient on the
candidate charge, scaled relative to the row observable. -/
theorem records :
    Records r.cell (r.cell.port r.out) (r.batch.page r.cell r.f univ r.topCharge) (κ^N • r.op) := by
  refine Derivation.records h.out_port h.tone (h.admits.give univ _ _ _ ?_)
  intro t ht
  have m := weight_bd (r := r) ht
  have k : Ripe r.row e 20 (fun b => weight r t b • r.u b) :=
    fun b hb => ((h.ripe _ hb).smul (m b)).mono le_rfl (by norm_num)
  refine ((h.law.small h.lf k).trans
    (h.law.smul h.lf h.ripe (fun b _ => (m b).modt))).congr ?_ ?_
  · evt [h.batch_eq t] with e; rw [e]
  · evt [h.prod_weight t] with e; rw [e, mul_smul, Complex.coe_smul]; rfl

end SetUp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast.Derivation
