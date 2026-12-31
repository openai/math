module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveUnison

/-!
# Solving paths and tracking hard lanes

Three pieces of the `Dusk` solver:

* Local fees, their propagation through the two nonempty lane types,
  and producing paid launches on the series ledger from a path of physical
  launches. `Boot` (start signal); `Battery` (controlled family).
* Step engine for the nonempty lanes in the column solves, both for the
  ledger and later recovery. Given the source lanes and launch, produces
  increment `y` and error `wax`, with certificates for the tests; pay
  propagation; path regularity and lifting; marks testing departure from
  pure solved test equations; estimates on the *sum* in terms of *sums* of
  marks.
* Tracing path output through the causal ledger loop. `Head` is a stand-in
  for the output (`y` or `wax`) of a full step, including the empty lane.
  A `Production` proves admissibility for the ledger and step locality in
  control position; this lets us use one path-independent sweep with paths
  evaluated into it rather than separate path solves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Conditional lane conservation

Independent of both the station and sheet wrappers. The optional
wage says whether or not we're tracking the combinatorial allowances
(as opposed to just transporting dormancy).
-/

section
open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

open Register Fees

structure Wage where
  duty : Prop
  letters : ℕ
  load : ℕ
  trace : ℕ

namespace Wage

def openDay : Wage := ⟨False, 0, 0, 0⟩
def row {c : Chance} {σ : Type} [Finite σ] (d : Index c σ) : Wage :=
  ⟨True, Fees.letters d, Fees.load d, traces d⟩

variable (w : Wage) (r : Road) (ℓ : r.r.Label)

/-- Pointwise dormancy and (in the paid runs) full allowance. -/
structure Fare (x : K) : Prop where
  dorm : r.Dorm ℓ x
  pays : w.duty → r.Pays w.letters w.load w.trace ℓ x

def FareOn (b : ED.Lane) : Prop := ∀ z, b z ≠ 0 → w.Fare r ℓ z.2.1

structure Award (s : HalfBelt) : Prop where
  gate : s = .gate → ∀ i, ℓ.E i ≠ 0 → r.pay.internal i
  letters : w.duty → (r.pay.code ℓ).E.len ≤ w.letters
  load : w.duty → (r.load s ℓ).natAbs ≤ w.load

def Stamped : Prop := w.duty → ℓ.E.len ≤ w.trace

/-- The nonzero envelope arriving on a rail has prepaid all local fees,
but we are not claiming quiet-zone dormancy at launch. -/
structure Paid : Prop where
  award (s) : w.Award r ℓ s
  stamped : w.Stamped r ℓ

variable {w r ℓ} {x : K}

theorem Fare.award {s} (h : w.Fare r ℓ x) (hs : r.InHalf s x) :
    w.Award r ℓ s where
  gate e := h.dorm.mid (e ▸ hs)
  letters d := (h.pays d).letters
  load d := (h.pays d).load hs

private theorem runs (r : Road) (x) : ∃ s, r.InHalf s x :=
  (le_total r.center x).elim (fun h => ⟨.wire, .inl h⟩) (fun h => ⟨.gate, .inl h⟩)

theorem Fare.make (a : ∀ s, r.InHalf s x → w.Award r ℓ s)
    (quiet : r.Quiet x → ℓ.E = 0) (gap : r.c.Gap r.center x → w.Stamped r ℓ) :
    w.Fare r ℓ x := by
  have d : r.Dorm ℓ x := ⟨fun h => (a _ h).gate rfl, quiet⟩
  obtain ⟨s, hs⟩ := runs r x
  exact ⟨d, fun du => ⟨d, (a s hs).letters du, fun h => (a _ h).load du, fun h => gap h du⟩⟩

theorem Award.paid {s} (h : w.Award r ℓ s) (no : ℓ.E = 0) :
    w.Paid r ℓ where
  award t :=
    { gate := fun _ _ g => (g (by rw [no]; rfl)).elim
      letters := h.letters
      load := fun d => by
        simpa [Road.load, Score.read, no, Road.loadS] using h.load d }
  stamped := fun _ => by simp [no]

theorem Paid.fare (h : w.Paid r ℓ) (no : ℓ.E = 0) (x : K) : w.Fare r ℓ x :=
  .make (fun s _ => h.award s) (fun _ => no) (fun _ => h.stamped)

open ED

theorem FareOn.paid {b} (hb : w.FareOn r ℓ b) (ne : b ≠ 0) (no : ℓ.E = 0) :
    w.Paid r ℓ := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp ne
  obtain ⟨s, hs⟩ := runs r z.2.1
  exact ((hb z hz).award hs).paid no

section ED
variable {n b a h z Λp} (t : Light r ℓ n b a h z Λp)
  (hb : w.FareOn r ℓ b) (ha : a ≠ 0 → w.Paid r ℓ)

include t hb ha

private theorem half (np : ¬ ℓ.PureD) {s} (bad : ¬ w.Award r ℓ s) :
    (∀ p, r.InHalf s p.2.1 → h p = 0) ∧ z s = 0 := by
  have hz : a = 0 := by_contra fun ne => bad ((ha ne).award s)
  have B (c) : Cheap c b (r.InHalf s) := by
    intro p hp
    have : b p = 0 := by_contra fun ne => bad ((hb p ne).award hp)
    exact this ▸ Price.zero
  have H := fun c => t.half np (B c) (fun _ _ => by rw [hz]; exact Price.zero)
  exact ⟨fun p hp => zero_of_price (fun c => (H c).1 p hp),
    funext fun p => zero_of_price (fun c => (H c).2 p)⟩

theorem light_z {s} (nz : z s ≠ 0) :
    w.Award r ℓ s := by
  have np : ¬ ℓ.PureD := fun d => nz ((t.ends s).quiet d.not_pureE)
  exact by_contra fun bad => nz (half t hb ha np bad).2

theorem light_h : w.FareOn r ℓ h := by
  intro p hp
  by_cases np : ℓ.PureD
  · have no := (Label.pureD_iff.mp np).2.1
    by_cases va : a = 0
    · by_cases vb : b = 0
      · subst b; subst a
        exact (hp (zero_of_price fun _ =>
          (t.price (fun _ => Price.zero) (fun _ => Price.zero)).1 p)).elim
      · exact (hb.paid vb no).fare no _
    · exact (ha va).fare no _
  refine .make (fun _ hx => by_contra fun bad => hp ((half t hb ha np bad).1 p hx)) ?_ ?_
  · intro hx
    by_contra bad
    have vac (c) : Cheap c b r.Quiet := by
      intro q hq
      have : b q = 0 := by_contra fun ne => bad ((hb q ne).dorm.out hq)
      exact this ▸ Price.zero
    exact hp (zero_of_price fun c => t.quiet np (vac c) p hx)
  · intro hx du
    by_contra bad
    have va : a = 0 := by_contra fun ne => bad ((ha ne).stamped du)
    have vac (c) : Cheap c b (r.c.Gap r.center) := by
      intro q hq
      have : b q = 0 := by_contra fun ne => bad (((hb q ne).pays du).gap hq)
      exact this ▸ Price.zero
    subst a
    exact hp (zero_of_price fun c => t.gap np (vac c) (fun _ _ => Price.zero) p hx)

end ED

section
variable {f : Gateway} (q : Glider.Book f) {ℓ : f.register.Label} {b : Glider.GLine}
  {a : Glider.Rhythm} (gl : ℓ.Gliding) (hb : w.FareOn f.road ℓ b)
  (ha : a ≠ 0 → w.Paid f.road ℓ)

include gl hb ha

private theorem gl_paid (nz : (b, a) ≠ 0) : w.Paid f.road ℓ := by
  by_cases va : a = 0
  · exact hb.paid (fun vb => nz (Prod.ext vb va)) gl.noE
  · exact ha va

theorem ring (ne : q.ring ℓ (b, a) ≠ 0) : w.Paid f.road ℓ :=
  gl_paid gl hb ha (fun c => ne (by rw [c, map_zero]))

theorem get (s) : w.FareOn f.road ℓ (q.get s ℓ (b, a)) :=
  fun _ ne => (gl_paid gl hb ha (fun c => ne (by rw [c, map_zero]; rfl))).fare gl.noE _

end

section Address
variable {f : Gateway} {σ : Type} [Finite σ] {d : Index f.c σ}

theorem address {i : f.Carrier} {n : ℤ} (nk : n ≠ 0) {s}
    (aw : (row d).Award f.road (.note i n) s)
    (al : f.pay.Allowed (payload d) (.note i n)) :
    Sheet.Address f d s i n := by
  refine ⟨nk, al, ?_, ?_, fun e => aw.gate e i (by simp [nk])⟩
  · have h := aw.letters trivial
    rw [f.road.code_note, Label.E_note, J.Word.len_single] at h
    exact h
  · rw [mul_comm]; simpa [row, Road.load, Road.loadS, Int.natAbs_mul] using aw.load trivial

theorem pin_load {j : f.Glider} (p : (row d).Paid f.road (.primary j 1)) :
    1 ≤ Fees.load d := by
  simpa [row, Road.load, Road.loadS] using (p.award .gate).load trivial

end Address

theorem Award.seal {s} (h : w.Award r ℓ s) (hx : r.c.Seal (cut r s) x) :
    w.Fare r ℓ x := by
  cases s with
  | wire =>
    have no : ¬ r.InHalf .gate x := hx.not_gate
    refine .make ?_ (fun q => (no q.gate).elim) (fun gap => (hx.not_gap gap).elim)
    rintro (_|_) hs
    · exact h
    · exact (no hs).elim
  | gate =>
    have no : ¬ r.InHalf .wire x := Road.seal_not_wire hx
    refine .make ?_ (fun q => (hx.not_gate q).elim) (fun gap => (no (.inr gap)).elim)
    rintro (_|_) hs
    · exact (no hs).elim
    · exact h

theorem echo_fare (rings : Rings r) {s} {z}
    (aw : z ≠ 0 → w.Award r ℓ s) : w.FareOn r ℓ (echo r ℓ s z) := by
  intro p hp
  have ne : z ≠ 0 := by
    rintro rfl; exact hp (by rw [(rings.linear _ _).map_zero]; rfl)
  exact (aw ne).seal (rings.support _ _ _ _ hp)

end Wage

namespace Rail
variable {σ : Type} [Finite σ] {f : Gateway} {a : Rail f} {d : Index f.c σ} {ℓ : f.register.Label}

section Beam
variable (f : Gateway)

private theorem coupon (l : f.Leaf) (n) :
    (f.pay.code (.beam l n)).E =
      (if l.2 = f.register.mark then n else 0) • f.pay.coupon l.1 :=
  Road.beam_coupon (R := f.road) l n

theorem beam_allowed (l : f.Leaf) {n : ℤ} (hn : n.natAbs = 1) :
    f.pay.Allowed (f.c.m.v 241.35) (.beam l n) where
  clear := Label.clear_beam ..
  cost := (f.bound.cost_le _).trans (by rw [Label.size_beam, hn]; eprice [])
  unique {i j} := by
    rw [coupon, Finsupp.smul_apply, Finsupp.smul_apply]
    intro hi hj
    have i' : f.pay.coupon l.1 i ≠ 0 := fun e => hi (by rw [e, smul_zero])
    have j' : f.pay.coupon l.1 j ≠ 0 := fun e => hj (by rw [e, smul_zero])
    cases le : l.1 <;> rw [le] at i' j'
    · exact (i' rfl).elim
    · exact ((f.coupon_ne ..).mp i').trans ((f.coupon_ne ..).mp j').symm

private theorem beam_letters (l : f.Leaf) {n : ℤ} (hn : n.natAbs = 1) :
    (f.pay.code (.beam l n)).E.len ≤ (f.token l).letters := by
  rw [coupon]
  split
  case isFalse => simp
  rcases l with ⟨_ | ⟨a, b⟩, j⟩
  · rw [show f.pay.coupon _ = 0 from rfl]
    simp
  · rename_i mark
    change j = _ at mark
    simp only [Press.token, ite_eq_left mark]
    rcases show n = 1 ∨ n = -1 by omega with rfl|rfl
    · rw [one_smul, Press.coupon_len]
      exact le_rfl
    · rw [neg_smul, one_smul, J.Word.len_neg, Press.coupon_len]
      exact le_rfl

end Beam

private theorem beam_paid {l : f.Leaf} (hd : d = token (f.token l))
    {n : ℤ} (hn : n.natAbs = 1) :
    (Wage.row d).Paid f.road (.beam l n) ∧ f.pay.Allowed (payload d) (.beam l n) := by
  subst d
  rw [payload_token]
  refine ⟨Wage.Award.paid (s := .wire) ⟨?_, ?_, ?_⟩ rfl, beam_allowed _ _ hn⟩
  · nofun
  · intro _
    rw [Wage.row, letters_token]
    exact beam_letters f l hn
  · simp [Road.load, Road.loadS]

private theorem pin_paid {j : f.Glider} (hd : d = token .pin)
    {n : ℤ} (hn : n.natAbs = 1) :
    (Wage.row d).Paid f.road (.primary j n) ∧ f.pay.Allowed (payload d) (.primary j n) := by
  subst d
  rw [payload_token]
  refine ⟨Wage.Award.paid (s := .wire) ⟨?_, ?_, ?_⟩ rfl,
    Road.allowed_primary (R := f.road) _ _ (by rw [hn]; eprice [])⟩
  · nofun
  · intro _
    rw [Road.code_primary]
    simp
  · intro _
    rw [Wage.row, load_token]
    simp [Token.load, Road.load, Road.loadS, hn]

private theorem trace_paid {i : f.Inside} (hd : d = token .trace)
    {n : ℤ} (hn : n.natAbs = 1) :
    (Wage.row d).Paid f.road (.note (.inr i) n) ∧
      f.pay.Allowed (payload d) (.note (.inr i) n) := by
  subst d
  rw [payload_token]
  refine ⟨⟨fun s => ⟨?_, ?_, ?_⟩, ?_⟩,
    Road.allowed_note (R := f.road) _ _ (by rw [hn]; eprice [])⟩
  · intro _ j ne
    rw [Label.E_note, Finsupp.single_apply_ne_zero] at ne
    rw [ne.1]
    trivial
  · intro _
    rw [Road.code_note, Label.E_note, J.Word.len_single, hn, Wage.row, letters_token]
    exact le_rfl
  · intro _
    rw [Wage.row, load_token]
    simpa [Token.load, Road.load, Road.loadS, Int.natAbs_mul, hn] using f.toll_le s (.inr i)
  · intro _
    simp [Wage.row, hn, J.Word.len_single, traces, token]

theorem gl_paid (ne : a.gl d ℓ ≠ 0) :
    (Wage.row d).Paid f.road ℓ ∧ f.pay.Allowed (payload d) ℓ := by
  obtain ⟨j, hd, rfl|rfl, _⟩ := gl_ne ne <;> exact pin_paid hd rfl

theorem ed_paid (ne : a.ed d ℓ ≠ 0) :
    (Wage.row d).Paid f.road ℓ ∧ f.pay.Allowed (payload d) ℓ := by
  rcases ed_ne ne with ⟨l, hd, sign, _⟩|⟨i, hd, sign, _⟩
  · rcases sign with rfl|rfl <;> exact beam_paid hd rfl
  · rcases sign with rfl|rfl <;> exact trace_paid hd rfl

open scoped ZoomCalc.Tablet
open ZoomCalc.LiftsOn

omit [Request] [Design] [Forecast] in
private theorem range_split {A X I V AR XR IR VR : Type}
    [Reps A AR] [Reps X XR] [Reps I IR] [Reps V VR] [DiscreteZ A] [Tabular I]
    {U : Set ((A × K) × X)} {F : (A × K) × X → V}
    {g : I → A}
    (hg : Lifts g)
    (hf : Lifts fun z : K × I × X => F ((g z.2.1, z.1), z.2.2))
    (out : LiftsOn F {z | z ∈ U ∧ ¬ ∃ i, z.1.1 = g i}) :
    LiftsOn F U := by
  cases isEmpty_or_nonempty I
  · exact out.mono (fun _ hz => ⟨hz, fun ⟨i, _⟩ => isEmptyElim i⟩)
  have req : LiftsOn (fun z => z.1.1.1 = g z.2) (U ×ˢ Set.univ) :=
    LiftsOn.id.fst.fst.fst.eq (.post LiftsOn.id.snd hg)
  refine req.ex_tab.split ?_ out
  obtain ⟨i, hi, h⟩ := req.skolem_tab
  have l := (LiftsOn.id.fst.snd.pair (hi.pair LiftsOn.id.snd)).post hf
  refine (l.mono (fun _ hz => hz.1)).congr (fun z hz => ?_)
  exact congrArg (fun x => F ((x, z.1.2), z.2)) (h z hz.1 hz.2).symm

omit [Finite σ] in
private theorem filter (w : f.Won) (d : Index f.c σ) :
    Lifts fun l => d = token (f.token l) := by
  let test (x : f.Txn) (i) := d = token (f.token (x, i))
  have step : Lifts test := by
    apply LiftsOn.pi; intro i
    refine LiftsOn.sum_cases (.const (d = token (.dt i))) ?_
    exact (LiftsOn.id.fst.post w.portable.aim).snd.standard
      (fun j => d = token (if i = f.register.mark then .dart j else .idle i))
  exact (LiftsOn.id.fst.post step).index LiftsOn.id.snd

local instance (p : Press) : DiscreteZ p.register.Label := instDiscreteZLabelLabelRep _

section
open Classical

omit [Finite σ]
variable {p : Path f} (h : Ready p) (d : Index f.c σ)
include h

theorem lifts_ed (w : f.Won) :
    Lifts fun z : (f.register.Label × K) × Slice => (p z.1.2).ed d z.1.1 z.2 := by
  have beam (k : ℤ) :
      Lifts fun z : K × f.Leaf × _ => (p z.1).ed d (.beam z.2.1 k) z.2.2 := by
    simp only [ed_beam, ite_apply]
    refine (LiftsOn.id.snd.fst.post (filter w d)).if_then_else ?_ (.const 0)
    split_ifs
    · exact h.lift_shoot
    · exact LiftsOn.pi fun i => (h.lift_shoot.apply i).conj
    · exact .const 0
  have note (k : ℤ) :
      Lifts fun z : K × f.Inside × _ => (p z.1).ed d (.note (.inr z.2.1) k) z.2.2 := by
    simp only [ed_note]
    split_ifs
    · exact h.lift_trace
    · exact LiftsOn.pi fun i => (h.lift_trace.apply i).conj
    all_goals exact .const 0
  refine range_split (.label_beam .id (.const 1)) (beam _) ?_
  refine range_split (.label_beam .id (.const (-1))) (beam _) ?_
  refine range_split (.label_note (.inr .id) (.const 1)) (note _) ?_
  refine range_split (.label_note (.inr .id) (.const (-1))) (note _) ?_
  refine (LiftsOn.const 0).congr ?_
  rintro z ⟨⟨⟨⟨-, bp⟩, bm⟩, np⟩, nm⟩
  symm
  suffices (p z.1.2).ed d z.1.1 = 0 from congrFun this _
  by_contra ne
  rcases ed_ne ne with ⟨_, _, h|h, _⟩ | ⟨_, _, h|h, _⟩
  · exact bp ⟨_, h⟩
  · exact bm ⟨_, h⟩
  · exact np ⟨_, h⟩
  · exact nm ⟨_, h⟩

theorem lifts_gl :
    Lifts fun z : (f.register.Label × K) × K => (p z.1.2).gl d z.1.1 z.2 := by
  have pin (k : ℤ) :
      Lifts fun z : K × f.Glider × _ => (p z.1).gl d (.primary z.2.1 k) z.2.2 := by
    simp only [gl_primary]
    split_ifs
    · exact h.lift_pin
    · exact h.lift_pin.conj
    all_goals exact .const 0
  refine range_split (.label_primary .id (.const 1)) (pin _) ?_
  refine range_split (.label_primary .id (.const (-1))) (pin _) ?_
  refine (LiftsOn.const 0).congr ?_
  rintro z ⟨⟨-, bp⟩, bm⟩
  symm
  suffices (p z.1.2).gl d z.1.1 = 0 from congrFun this _
  by_contra ne
  obtain ⟨_, _, h|h, _⟩ := gl_ne ne
  · exact bp ⟨_, h⟩
  · exact bm ⟨_, h⟩

omit h [Request] [Design] [Forecast] in
private theorem hol_star {A V : Type} [Arcs A] [AddCommGroup V] [Module K V]
    [StarAddMonoid V] [StarModule K V] [Prices V] [Arcs V] [Cart V]
    {U : Set A} {v : A → V} (hv : Hol v U) :
    Hol (fun x => star (v x)) U :=
  hv.linear { toFun := star, map_add' := star_add, map_smul' := by simp }

theorem hol_ed (t x) : Hol (fun s => (p s).ed d ℓ x) (disc 0 t) := by
  simp only [ed, Pi.add_apply]
  refine Hol.add ?_ ?_
  · unfold write
    split_ifs <;> beta_reduce <;> try split_ifs
    · exact ((h.shoot t).apply _).apply _
    · exact .const _
    · exact hol_star (((h.shoot t).apply _).apply _)
    all_goals exact .const _
  · have n (i) : Hol (fun s => (p s).railTrace i x) (disc 0 t) := by
      cases i
      · exact .const 0
      · exact ((h.trace t).apply _).apply _
    unfold write
    split_ifs
    · exact n _
    · exact .const _
    · exact hol_star (n _)
    all_goals exact .const _

theorem hol_gl (t x) : Hol (fun s => (p s).gl d ℓ x) (disc 0 t) := by
  unfold gl write
  split_ifs
  · exact ((h.pin t).apply _).apply _
  · exact .const _
  · exact hol_star (((h.pin t).apply _).apply _)
  all_goals exact .const _

omit h

omit [Request] [Design] [Forecast] [Zoom] in
private theorem symmetric {L V : Type} [AddCommGroup L] [AddCommGroup V] [StarAddMonoid V]
    {F : L → V} (h : ∀ ℓ, F ℓ ≠ 0 → F (-ℓ) = star (F ℓ)) (ℓ) : F (-ℓ) = star (F ℓ) := by
  by_cases ne : F ℓ ≠ 0
  · exact h ℓ ne
  by_cases m : F (-ℓ) ≠ 0
  · simpa using (congrArg star (h _ m)).symm
  simp [not_ne_iff.mp ne, not_ne_iff.mp m]

theorem ed_neg : a.ed d (-ℓ) = star (a.ed d ℓ) := by
  refine symmetric ?_ ℓ
  intro j ne
  rcases ed_ne ne with ⟨_, hd, rfl|rfl, _⟩ | ⟨_, hd, rfl|rfl, _⟩
  all_goals simp [Label.neg_beam, Label.neg_note, ed_beam, ed_note, hd]

omit [Request] [Design] [Forecast] in
theorem neg_primary {r : Register} (j : r.Glider) (k) :
    -Label.primary j k = Label.primary j (-k) := by
  apply Label.ext <;> simp

theorem gl_neg : a.gl d (-ℓ) = star (a.gl d ℓ) := by
  refine symmetric ?_ ℓ
  intro j ne
  obtain ⟨_, hd, rfl|rfl, _⟩ := gl_ne ne
  all_goals simp [neg_primary, gl_primary, hd]

end

theorem trace0 {r : Road} {i} : r.TraceAt i (0 : ED.EndData) where
  inner h := (h rfl).elim
  hol _ _ := .const 0
  period _ _ _ := rfl

theorem launch0 {r : Road} {l n} : r.LaunchAt n l (0 : ED.EndData) where
  bed h := (h rfl).elim
  live h := (h rfl).elim
  hol _ _ := .const 0
  period _ _ := rfl

theorem silent {n} : Glider.Ringing f n ℓ 0 where
  beats := ⟨⟨.const 0, fun _ => .const 0⟩, fun _ _ => rfl⟩
  pin h := (h rfl).elim

omit [Finite σ] in
theorem ed_trace (h : a.Valid) {i k} :
    f.road.TraceAt i (a.ed d (.note i k)) := by
  have t : f.road.TraceAt i (a.railTrace i) := by
    cases i
    · exact trace0
    · exact h.trace _
  rw [ed_note]; split_ifs
  · exact t
  · exact ⟨fun ne => t.inner (star_ne_zero.mp ne),
      fun _ _ => hol_star (t.hol _ _), fun p q z => congrArg star (t.period p q z)⟩
  all_goals exact trace0

theorem ed_launch (h : a.Valid) {l k} :
    f.road.LaunchAt (payload d) l (a.ed d (.beam l k)) := by
  have t := h.shoot l
  rw [ed_beam]
  split
  case isFalse => exact launch0
  subst d
  rw [payload_token]
  split_ifs
  · exact t
  · exact ⟨fun ne => t.bed (star_ne_zero.mp ne), fun ne => t.live (star_ne_zero.mp ne),
      fun _ _ => hol_star (t.hol _ _), fun p z => congrArg star (t.period p z)⟩
  · exact launch0

theorem gl_ring (h : a.Valid) : Glider.Ringing f (payload d) ℓ (a.gl d ℓ) := by
  by_cases ne : a.gl d ℓ = 0
  · exact ne ▸ silent
  obtain ⟨j, rfl, e, _⟩ := gl_ne ne
  refine ⟨?_, fun _ => ⟨by rw [payload_token]; eprice [], j, e⟩⟩
  have t := h.pin j
  rcases e with rfl|rfl <;> simp [gl_primary]
  · exact t
  · exact ⟨⟨t.regular.lifts.conj, fun _ => hol_star (t.regular.hol _)⟩,
      fun p z => congrArg star (t.deck p z)⟩

end Rail

structure Boot (f : Gateway) where
  ed : f.register.Label → ED.EndData
  gl : f.register.Label → Glider.Rhythm

namespace Boot
open Pict
variable {f : Gateway}

instance : Zero (Boot f) := ⟨⟨0, 0⟩⟩

def rail (j : Rail f) {σ : Type} (d : Index f.c σ) : Boot f := ⟨j.ed d, j.gl d⟩

structure Fuel (w : Wage) (n : ℕ) (p : ℝ) (b : Boot f) : Prop where
  trace {i k} : f.road.TraceAt i (b.ed (.note i k))
  launch {l k} : f.road.LaunchAt n l (b.ed (.beam l k))
  ring {ℓ} : Glider.Ringing f n ℓ (b.gl ℓ)
  ed {ℓ} : Price p (b.ed ℓ)
  gl {ℓ} : Price p (b.gl ℓ)
  paid_ed {ℓ} : b.ed ℓ ≠ 0 → w.Paid f.road ℓ ∧ f.pay.Allowed n ℓ
  paid_gl {ℓ} : b.gl ℓ ≠ 0 → w.Paid f.road ℓ ∧ f.pay.Allowed n ℓ
  neg_ed {ℓ} : b.ed (-ℓ) = star (b.ed ℓ)
  neg_gl {ℓ} : b.gl (-ℓ) = star (b.gl ℓ)

structure Battery (w : Wage) (n : ℕ) (p : ℝ) (b : K → Boot f) : Prop where
  fuel (t) : Fuel w n p (b t)
  ed : Lifts fun z : (_ × K) × _ => (b z.1.2).ed z.1.1 z.2
  gl : Lifts fun z : (_ × K) × _ => (b z.1.2).gl z.1.1 z.2
  hol_ed (ℓ t x) : Hol (fun s => (b s).ed ℓ x) (disc 0 t)
  hol_gl (ℓ t x) : Hol (fun s => (b s).gl ℓ x) (disc 0 t)

theorem empty {w n p} : Battery (f := f) w n p 0 where
  fuel _ :=
    { trace := Rail.trace0
      launch := Rail.launch0
      ring := Rail.silent
      ed := Price.zero
      gl := Price.zero
      paid_ed h := (h rfl).elim
      paid_gl h := (h rfl).elim
      neg_ed := (star_zero _).symm
      neg_gl := (star_zero _).symm }
  ed := .const 0
  gl := .const 0
  hol_ed _ _ _ := .const 0
  hol_gl _ _ _ := .const 0

theorem rails {b : House} {u : Fan.Ash b.active} {s : Slipway b f} {P : Shelf}
    (x : Account b u f s P) {a} (h : Rail.Ready a) (d) :
    Battery (.row d) (payload d) (s.cost d + 1.5 * b.blank.fee)
      (fun t => rail (a t) d) where
  fuel t :=
    { trace := Rail.ed_trace (h.funded t).toValid
      launch := Rail.ed_launch (h.funded t).toValid
      ring := Rail.gl_ring (h.funded t).toValid
      ed := x.ed_price (h.funded t) _ _
      gl := x.gl_price (h.funded t) _ _
      paid_ed := Rail.ed_paid
      paid_gl := Rail.gl_paid
      neg_ed := Rail.ed_neg _
      neg_gl := Rail.gl_neg _ }
  ed := Rail.lifts_ed h d x.won
  gl := Rail.lifts_gl h d
  hol_ed _ := Rail.hol_ed h d
  hol_gl _ := Rail.hol_gl h d

end Boot

end

/-!
## Hard-slot engine

Here `Tank` is a query at a single control point. We assemble the
nonempty lanes and their marked echoes, including gliders.
-/

section
open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

open scoped RealArith
open Classical Register ED

variable {f : Gateway}

abbrev Fanout (f : Gateway) := f.register.Label → Lane

structure CleanLane (w : Wage) (n : ℕ) (ℓ : f.register.Label) (B : Lane) : Prop where
  lane : f.road.LaneAt n ℓ .regular B
  fare : w.FareOn f.road ℓ B
  symm (z) : (B z).IsSymm

structure Motor (f : Gateway) where
  slate : Slate f.road
  book : Glider.Book f
  rescue : Bool
  lambda : KC

structure Motor.Approved (m : Motor f) : Prop where
  won : f.Won
  slate : m.slate.Ready m.lambda
  act : m.book.Act (lin f m.lambda)
  rings : Rings f.road

structure Tank (f : Gateway) where
  b : Fanout f
  a : Boot f

structure Lit (m : Motor f) (w : Wage) (n : ℕ) (p : ℝ) (x : Tank f) : Prop
    extends m.Approved where
  bound : n ≤ f.c.wall
  source (ℓ) : CleanLane w n ℓ (x.b ℓ)
  price (ℓ) : Price p (x.b ℓ)
  fuel : Boot.Fuel w n p x.a
  lifts (ℓ) : Lifts (x.b ℓ)
  ed_lifts (ℓ) : Lifts (x.a.ed ℓ)

namespace Motor
variable (f) in
def Run (ℓ : f.register.Label) : Prop := f.road.Tickets ℓ ∧ ℓ.Hard

variable (m : Motor f) (x : Tank f)

def endz (ℓ : f.register.Label) : HalfBelt → EndData :=
  if Run f ℓ then m.slate.z ℓ (x.b ℓ) (x.a.ed ℓ) else 0

def knot (s) (i : f.Carrier) (n : ℤ) := m.endz x (.note i n) s

abbrev pin (f : Gateway) (j : f.Glider) : f.register.Label := .primary j 1

def bell (ℓ : f.register.Label) : Glider.Rhythm :=
  if ℓ.Gliding then m.book.ring ℓ (x.b ℓ, x.a.gl ℓ) else 0

def tail (j : f.Glider) := m.bell x (pin f j)

def y : Fanout f := fun ℓ =>
  if Run f ℓ then m.slate.h ℓ (x.b ℓ) (x.a.ed ℓ)
  else if ℓ.Gliding then m.book.get m.rescue ℓ (x.b ℓ, x.a.gl ℓ)
  else 0

def wax : Fanout f := fun ℓ =>
  if Run f ℓ then ∑ s, echo f.road ℓ s (m.endz x ℓ s)
  else if ℓ.Gliding then m.book.mark m.rescue ℓ (m.bell x ℓ)
  else 0

variable {ℓ : f.register.Label}

theorem skip (g : ℓ.Gliding) : ¬ Run f ℓ :=
  fun r => r.2.elim (· g.noD) (· g.noE)

theorem neg_run : Run f (-ℓ) ↔ Run f ℓ := by
  have step {i} (r : Run f i) : Run f (-i) :=
    ⟨r.1.neg, by simpa only [Label.Hard, Label.D_neg, Label.E_neg, neg_ne_zero] using r.2⟩
  exact ⟨fun h => (neg_neg ℓ) ▸ step h, step⟩

omit [Request] [Design] [Forecast] in
theorem neg_gliding {r : Register} {i : r.Label} : (-i).Gliding ↔ i.Gliding := by
  constructor <;> rintro ⟨a, b, c⟩ <;> constructor <;>
    simp only [Label.D_neg, Label.E_neg, Label.G_neg, neg_ne_zero, neg_eq_zero] at * <;>
    assumption

theorem run_empty : ¬ Run f 0 := by simp [Run, Label.Hard]

theorem no_glide : ¬ (0 : f.register.Label).Gliding := fun h => h.hasG rfl

theorem y_empty : m.y x 0 = 0 := ite_eq_right run_empty |>.trans (ite_eq_right no_glide)

theorem wax_empty : m.wax x 0 = 0 := ite_eq_right run_empty |>.trans (ite_eq_right no_glide)

end Motor

open Motor
variable {w : Wage} {n : ℕ} {ℓ : f.register.Label}

namespace CleanLane

theorem zero : CleanLane w n ℓ 0 where
  lane := ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, fun _ => .const 0, fun _ _ _ => rfl⟩
  fare _ h := (h rfl).elim
  symm _ := Matrix.isSymm_zero

theorem sum {ι : Type} [Fintype ι] {B : ι → Lane} (h : ∀ i, CleanLane w n ℓ (B i)) :
    CleanLane w n ℓ (∑ i, B i) := by
  rw [Finset.sum_fn]
  have pick (z) (nz : ∑ i, B i z ≠ 0) : ∃ i, B i z ≠ 0 :=
    not_forall.mp (fun e => nz (Finset.sum_eq_zero fun i _ => e i))
  refine ⟨⟨?_, ?_, fun s => Hol.sum (fun i _ => (h i).lane.hol s), ?_⟩, ?_, ?_⟩
  · exact fun nz => (pick _ nz).elim fun i => (h i).lane.bed
  · exact fun nz => (pick _ nz).elim fun i => (h i).lane.live
  · exact fun p q z => Finset.sum_congr rfl fun i _ => (h i).lane.period p q z
  · exact fun z nz => (pick _ nz).elim fun i => (h i).fare z
  · intro z
    exact (Matrix.transpose_sum ..).trans (Finset.sum_congr rfl fun i _ => (h i).symm z)

theorem widen {B} (h : CleanLane w n ℓ B) (w0 : f.Won) (le : n ≤ f.c.wall) :
    CleanLane w f.c.wall ℓ B :=
  { h with lane := { h.lane with live := fun nz => (h.lane.live nz).mono (w0.braided ..) le_rfl le } }

end CleanLane

namespace Lit
variable {m : Motor f} {x : Tank f} {p} (h : Lit m w n p x)
include h

private theorem quiet (bad : ¬ f.pay.Allowed n ℓ) :
    x.b ℓ = 0 ∧ x.a.ed ℓ = 0 ∧ x.a.gl ℓ = 0 :=
  ⟨funext fun _ => by_contra fun nz => bad ((h.source ℓ).lane.live nz).toAllowed,
   by_contra fun nz => bad (h.fuel.paid_ed nz).2,
   by_contra fun nz => bad (h.fuel.paid_gl nz).2⟩

theorem input (r : Run f ℓ) :
    Input f.road ℓ f.c.wall (x.b ℓ) (x.a.ed ℓ) where
  cap := le_rfl
  hard := r.2
  allowed := r.1
  bed := ((h.source ℓ).widen h.won h.bound).lane
  trace _ e := e.symm ▸ h.fuel.trace
  launch {l k} _ e := by
    subst ℓ
    have t := h.fuel.launch (l := l) (k := k)
    exact { t with live := fun nz => (t.live nz).mono (h.won.braided ..) le_rfl h.bound }
  lifts_b := h.lifts _
  lifts_a := h.ed_lifts _
  rich := ⟨p, h.price _, h.fuel.ed⟩

theorem light (r : Run f ℓ) :
    Light f.road ℓ n (x.b ℓ) (x.a.ed ℓ) (m.y x ℓ) (m.endz x ℓ) m.lambda := by
  rw [Motor.y, endz, ite_eq_left r, ite_eq_left r]
  by_cases al : f.pay.Allowed n ℓ
  · exact h.slate.light { h.input r with
      cap := h.bound
      allowed := al
      bed := (h.source _).lane
      launch := fun _ e => e.symm ▸ h.fuel.launch }
  · refine { h.slate.light (h.input r) with lane := ?_ }
    obtain ⟨b, a, _⟩ := h.quiet al
    rw [b, a, Slate.h, Prod.mk_zero_zero, map_zero]
    exact (CleanLane.zero (w := w)).lane

theorem ask (g : ℓ.Gliding) : Glider.Ask f n ℓ (x.b ℓ) (x.a.gl ℓ) where
  size := h.bound
  gliding := g
  demand := ⟨h.lifts _, (h.source ℓ).symm, (h.source ℓ).lane⟩
  launch := h.fuel.ring

theorem reply (g : ℓ.Gliding) :
    m.book.Reply (lin f m.lambda) m.rescue n ℓ (x.b ℓ) (x.a.gl ℓ) :=
  h.act.reply _ (h.ask g)

theorem ends (s) : EndE f.road ℓ (m.endz x ℓ s) := by
  by_cases r : Run f ℓ
  · exact (h.light r).ends _
  · rw [endz, ite_eq_right r]
    exact ⟨fun _ _ => Rail.trace0, fun _ => rfl⟩

theorem rings_bell : Glider.Ringing f n ℓ (m.bell x ℓ) := by
  unfold bell
  split
  · exact (h.reply ‹_›).bell
  · exact Rail.silent

theorem signal : m.book.Signal m.rescue n ℓ (m.bell x ℓ) :=
  h.act.signal _ h.rings_bell

theorem endz_paid {s} (nz : m.endz x ℓ s ≠ 0) :
    w.Award f.road ℓ s ∧ f.pay.Allowed n ℓ := by
  have r : Run f ℓ :=
    by_contra fun bad => nz (by rw [endz, ite_eq_right bad]; rfl)
  refine ⟨Wage.light_z (h.light r) (h.source _).fare (fun a => (h.fuel.paid_ed a).1) nz, ?_⟩
  by_contra bad
  obtain ⟨b, a, _⟩ := h.quiet bad
  exact nz (by rw [endz, ite_eq_left r, Slate.z, b, a, Prod.mk_zero_zero, map_zero]; rfl)

theorem bell_paid (nz : m.bell x ℓ ≠ 0) :
    w.Paid f.road ℓ ∧ f.pay.Allowed n ℓ := by
  unfold bell at nz
  split at nz
  case isFalse => exact (nz rfl).elim
  refine ⟨Wage.ring m.book ‹_› (h.source _).fare (fun a => (h.fuel.paid_gl a).1) nz, ?_⟩
  by_contra bad
  obtain ⟨b, _, a⟩ := h.quiet bad
  exact nz (by rw [b, a, Prod.mk_zero_zero, map_zero])

theorem y_clean : CleanLane w n ℓ (m.y x ℓ) := by
  by_cases r : Run f ℓ
  · let e := h.light r
    exact ⟨e.lane, Wage.light_h e (h.source _).fare (fun a => (h.fuel.paid_ed a).1),
      fun z => (e.slice z).1⟩
  rw [y, ite_eq_right r]
  split
  · rename_i g
    let e := (h.reply g).lane
    exact ⟨e.lane, Wage.get m.book g (h.source _).fare (fun a => (h.fuel.paid_gl a).1) _, e.symm⟩
  · exact .zero

theorem wax_clean : CleanLane w n ℓ (m.wax x ℓ) := by
  unfold wax
  split_ifs with r g
  · refine .sum ?_
    intro s
    by_cases z : m.endz x ℓ s = 0
    · rw [z, (h.rings.linear _ _).map_zero]
      exact .zero
    · have v := h.rings.lane h.bound (h.endz_paid z).2 (h.ends s) s
      exact ⟨v.1, Wage.echo_fare h.rings (fun _ => (h.endz_paid z).1), v.2⟩
  · let e := (h.signal (ℓ := ℓ)).lane
    refine ⟨e.lane, fun _ nz => ?_, e.symm⟩
    exact (h.bell_paid (fun z => nz (by rw [z, map_zero]; rfl))).1.fare g.noE _
  · exact .zero

theorem endz_price : Price p (m.endz x ℓ) := by
  by_cases r : Run f ℓ
  · exact ((h.light r).price (h.price _) h.fuel.ed).2
  · rw [endz, ite_eq_right r]
    exact Price.zero

theorem bell_price : Price (p - 100 * f.c.ω) (m.bell x ℓ) := by
  unfold bell
  split
  · exact ((h.reply ‹_›).price (h.price _) h.fuel.gl).2
  · exact Price.zero

theorem y_price : Price (p - 100 * f.c.ω) (m.y x) := by
  intro i
  by_cases r : Run f i
  · have l : Price p (m.y x i) := ((h.light r).price (h.price _) h.fuel.ed).1
    exact l.mono (by rarith [f.c.ω_pos])
  rw [y, ite_eq_right r]
  split
  · exact ((h.reply ‹_›).price (h.price _) h.fuel.gl).1
  · exact Price.zero

theorem wax_price : Price (p - 200 * f.c.ω) (m.wax x) := by
  intro i
  rw [wax]
  split_ifs with r g
  · refine Price.sum fun s _ => ?_
    exact Price.mono (h.rings.price r.1 (h.ends s) (h.endz_price s) s) (by rarith [f.c.ω_pos])
  · exact (h.signal.price h.bell_price).mono (by rarith)
  · exact Price.zero

omit h [Request] [Design] [Forecast] in
theorem bar_of_symm {b : Lane} (s : ∀ z, (b z).IsSymm) : barLane b = star b := by
  funext z; ext i j : 1
  exact congrArg star (s z |>.apply j i)

omit h [Request] [Design] [Forecast] in
theorem bar_sum {ι : Type} [Fintype ι] (b : ι → Lane) :
    barLane (∑ i, b i) = ∑ i, barLane (b i) := by
  funext z; ext i j : 1
  simp [barLane, Matrix.sum_apply]

structure Reflected (m : Motor f) (x x' : Tank f) (ℓ : f.register.Label) : Prop where
  y : m.y x' (-ℓ) = barLane (m.y x ℓ)
  wax : m.wax x' (-ℓ) = barLane (m.wax x ℓ)
  bell : m.bell x' (-ℓ) = star (m.bell x ℓ)
  endz : m.endz x' (-ℓ) = star (m.endz x ℓ)

theorem mirror {x' : Tank f} (a : x'.a = x.a) (b : x'.b (-ℓ) = barLane (x.b ℓ)) :
    Reflected m x x' ℓ := by
  have z0 : barLane 0 = 0 := by funext z; ext i j : 1; exact map_zero (starRingEnd KC)
  have z : m.endz x' (-ℓ) = star (m.endz x ℓ) := by
    simp only [endz, neg_run]
    split
    · rw [Slate.z, a, b, h.fuel.neg_ed, h.slate.bar]
    · exact (star_zero _).symm
  have r : m.bell x' (-ℓ) = star (m.bell x ℓ) := by
    simp only [bell, neg_gliding]
    split
    · rw [a, b, h.fuel.neg_gl, bar_of_symm (h.source ℓ).symm]
      exact (h.reply ‹_›).ring_star
    · exact (star_zero _).symm
  refine ⟨?_, ?_, r, z⟩
  · simp only [y, neg_run, neg_gliding]
    split_ifs with _ g
    · rw [Slate.h, b, a, h.fuel.neg_ed, h.slate.bar]
    · rw [bar_of_symm (h.reply g).lane.symm, b, a, h.fuel.neg_gl,
        bar_of_symm (h.source ℓ).symm]
      exact (h.reply g).get_star
    · exact z0.symm
  · simp only [wax, neg_run, neg_gliding]
    split_ifs
    · rw [bar_sum, z]
      exact Finset.sum_congr rfl fun s _ => h.rings.bar ℓ s _
    · rw [r, bar_of_symm h.signal.lane.symm]
      exact h.signal.mark_star
    · exact z0.symm

end Lit

abbrev Launch (f : Gateway) := f.register.Label × K

def Travels {V T R S : Type} [Reps V R] [Reps T S]
    (j : K → f.register.Label → V → T) : Prop :=
  Lifts fun z : Launch f × _ => j z.1.2 z.1.1 z.2

structure Rapid (m : Motor f) (w : Wage) (n : ℕ) (p : ℝ) (x : K → Tank f) : Prop
    extends m.Approved where
  bound : n ≤ f.c.wall
  source (t ℓ) : CleanLane w n ℓ ((x t).b ℓ)
  price (t ℓ) : Price p ((x t).b ℓ)
  battery : Boot.Battery w n p (fun t => (x t).a)
  lifts : Travels (fun t => (x t).b)
  hol (ℓ t z) : Hol (fun s => (x s).b ℓ z) (disc 0 t)

namespace Rapid
variable {m : Motor f} {p} {x : K → Tank f} (h : Rapid m w n p x)
include h

theorem lit (t) : Lit m w n p (x t) where
  toApproved := h.toApproved
  bound := h.bound
  source := h.source t
  price := h.price t
  fuel := h.battery.fuel t
  lifts i := without_expected_type LiftsOn.post (.pair (.const (i, t)) .id) (U := Set.univ) h.lifts
  ed_lifts i :=
    without_expected_type LiftsOn.post (.pair (.const (i, t)) .id) (U := Set.univ) h.battery.ed

private theorem ed_hol (r : Run f ℓ) (t) :
    Hol (fun s => m.y (x s) ℓ) (disc 0 t) ∧ Hol (fun s => m.endz (x s) ℓ) (disc 0 t) := by
  simp only [y, endz, ite_eq_left r]
  have step {g} (a : Arc g) (b : Set.MapsTo g delta (disc 0 t)) :=
    h.slate.arc (fun _ _ => (h.lit _).input r)
      (fun _ _ => ⟨h.price _ _, (h.lit _).fuel.ed⟩)
      (fun z => h.hol ℓ t z a b)
      (fun z => h.battery.hol_ed ℓ t z a b)
  exact ⟨fun _ a b => arc_pi_iff.mpr (step a b).1,
    fun _ a b => arc_pi_iff.mpr fun _ => arc_pi_iff.mpr ((step a b).2 _)⟩

private theorem gl_hol (g : ℓ.Gliding) (t) :
    Hol (fun s => m.y (x s) ℓ) (disc 0 t) ∧ Hol (fun s => m.bell (x s) ℓ) (disc 0 t) := by
  simp only [y, bell, ite_eq_right (skip g), ite_eq_left g]
  have step {r} (a : Arc r) (b : Set.MapsTo r delta (disc 0 t)) :=
    h.act.arc m.rescue (fun _ _ => (h.lit _).ask g)
      (fun z => h.hol ℓ t z a b)
      (fun z => h.battery.hol_gl ℓ t z a b)
  exact ⟨fun _ a b => arc_pi_iff.mpr (step a b).1,
    fun _ a b => arc_pi_iff.mpr (step a b).2.1⟩

theorem hol_y (ℓ t) : Hol (fun s => m.y (x s) ℓ) (disc 0 t) := by
  by_cases r : Run f ℓ
  · exact (h.ed_hol r t).1
  by_cases g : ℓ.Gliding
  · exact (h.gl_hol g t).1
  simp only [y, ite_eq_right r, ite_eq_right g]
  exact .const _

theorem hol_z (ℓ t) : Hol (fun s => m.endz (x s) ℓ) (disc 0 t) := by
  by_cases r : Run f ℓ
  · exact (h.ed_hol r t).2
  simp only [endz, ite_eq_right r]
  exact .const _

theorem hol_bell (ℓ t) : Hol (fun s => m.bell (x s) ℓ) (disc 0 t) := by
  by_cases g : ℓ.Gliding
  · exact (h.gl_hol g t).2
  simp only [bell, ite_eq_right g]
  exact .const _

theorem hol_wax (ℓ t z) : Hol (fun k => m.wax (x k) ℓ z) (disc 0 t) := by
  unfold wax
  split_ifs with r g
  · simp only [Finset.sum_apply]
    refine Hol.sum ?_
    intro s _
    let l : Screen →ₗ[KC] KM :=
      { toFun := fun a => echo f.road ℓ s (fun _ => a) z
        map_add' := fun a b =>
          congrFun ((h.rings.linear ℓ s).map_add (fun _ => a) (fun _ => b)) z
        map_smul' := fun c a =>
          congrFun ((h.rings.linear ℓ s).map_smul c (fun _ => a)) z }
    exact (((h.hol_z ℓ t).apply s).apply (z.1, z.2.2)).linear (l.restrictScalars K)
  · intro q a b
    exact (h.act.arc m.rescue
      (fun _ _ => { (h.lit _).ask g with launch := (h.lit _).rings_bell })
      (fun z => h.hol ℓ t z a b)
      (fun z => (h.hol_bell ℓ t).apply z a b)).2.2 _
  · exact .const _

private abbrev Here (c : f.register.Label → Prop) := {z : Launch f | c z.1}

private abbrev There {V : Type} (c : f.register.Label → Prop) :=
  Here c ×ˢ (Set.univ : Set V)

private abbrev On {V T R S : Type} [Reps V R] [Reps T S]
    (c : f.register.Label → Prop) (j : K → f.register.Label → V → T) : Prop :=
  LiftsOn (fun z : Launch f × _ => j z.1.2 z.1.1 z.2) (There c)

private theorem run_lifts : Lifts (Run f) :=
  (LiftsOn.id.label_allowed h.won.pay _).and
    ((LiftsOn.id.labelD.ne (.const 0)).or (LiftsOn.id.labelE.ne (.const 0)))

omit h in
private theorem glides : Lifts (fun ℓ : f.register.Label => ℓ.Gliding) := by
  have e : (fun ℓ : f.register.Label => ℓ.Gliding) =
      (fun i => i.D = 0 ∧ i.E = 0 ∧ i.G ≠ 0) :=
    funext fun _ => propext ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩
  rw [e]
  exact (LiftsOn.id.labelD.eq (.const 0)).and
    ((LiftsOn.id.labelE.eq (.const 0)).and (LiftsOn.id.labelG.ne (.const 0)))

private theorem ed_lift : On (Run f) (fun t => m.y (x t)) ∧
    ∀ s, On (Run f) (fun t i => m.endz (x t) i s) := by
  have l := h.slate.family (U := Here (Run f))
    (fun z hz => (h.lit z.2).input hz)
    (fun z _ => ⟨h.price _ _, (h.lit z.2).fuel.ed⟩)
    LiftsOn.id.fst (LiftsOn.restrict h.lifts _) (h.battery.ed.restrict _)
  refine ⟨l.1.congr ?_, fun s => (l.2 s).congr ?_⟩
  · intro z hz; beta_reduce; rw [y, ite_eq_left (show Run f z.1.1 from hz.1)]
  · intro z hz; beta_reduce; rw [endz, ite_eq_left (show Run f z.1.1 from hz.1)]

private theorem gl_lift : On Label.Gliding (fun t => m.y (x t)) ∧
    On Label.Gliding (fun t => m.bell (x t)) := by
  have l := h.act.lift m.rescue (s := Here Label.Gliding)
    (fun z hz => (h.lit z.2).ask hz)
    (fun z _ => ⟨h.price _ _, (h.lit z.2).fuel.gl⟩)
    LiftsOn.id.fst (LiftsOn.restrict h.lifts _) (h.battery.gl.restrict _)
  refine ⟨l.1.congr ?_, l.2.1.congr ?_⟩
  all_goals
    intro z hz
    have g : z.1.1.Gliding := hz.1
    beta_reduce
  · rw [y, ite_eq_right (skip g), ite_eq_left g]
  · rw [bell, ite_eq_left g]

theorem lift_z (s) : Travels (fun t i => m.endz (x t) i s) := by
  refine (LiftsOn.id.fst.fst.post h.run_lifts).split
    (LiftsOn.mono (h.ed_lift.2 s) (fun _ h => ⟨h.2, trivial⟩)) ?_
  refine (LiftsOn.const 0).congr (fun z hz => ?_)
  have b : ¬ Run f z.1.1 := hz.2
  simp [endz, b]

theorem lift_bell : Travels (fun t => m.bell (x t)) := by
  refine (LiftsOn.id.fst.fst.post glides).split
    (LiftsOn.mono h.gl_lift.2 (fun _ h => ⟨h.2, trivial⟩)) ?_
  refine (LiftsOn.const 0).congr (fun z hz => ?_)
  have b : ¬ z.1.1.Gliding := hz.2
  simp [bell, b]

private theorem splits {j : K → Fanout f} (e : On (Run f) j) (g : On Label.Gliding j)
    (z : ∀ t i, ¬ Run f i → ¬ i.Gliding → j t i = 0) : Travels j :=
  (LiftsOn.id.fst.fst.post h.run_lifts).split
    (LiftsOn.mono e (fun _ h => ⟨h.2, trivial⟩))
    ((LiftsOn.id.fst.fst.post glides).split
      (LiftsOn.mono g (fun _ h => ⟨h.2, trivial⟩))
      ((LiftsOn.const 0).congr fun _ h => congrFun (z _ _ h.1.2 h.2).symm _))

theorem lift_y : Travels (fun t => m.y (x t)) :=
  h.splits h.ed_lift.1 h.gl_lift.1 (fun _ _ r g => by rw [y, ite_eq_right r, ite_eq_right g])

theorem lift_wax : Travels (fun t => m.wax (x t)) := by
  refine h.splits ?_ ?_ (fun _ _ r g => by rw [wax, ite_eq_right r, ite_eq_right g])
  · have e := LiftsOn.sum (s := Finset.univ) fun s _ => h.rings.family (U := Here (Run f))
      (fun _ h => h.1)
      (fun z _ => (h.lit z.2).ends s)
      LiftsOn.id.fst (h.ed_lift.2 s) s
    refine e.congr (fun z hz => ?_)
    have r : Run f z.1.1 := hz.1
    simp only [wax, ite_eq_left r, Finset.sum_apply]
  · have g := h.act.lift m.rescue (s := Here Label.Gliding)
      (fun z hz => { (h.lit z.2).ask hz with launch := (h.lit z.2).rings_bell })
      (fun z _ => ⟨(h.price _ _).mono (by rarith [f.c.ω_pos]), (h.lit z.2).bell_price⟩)
      LiftsOn.id.fst (LiftsOn.restrict h.lifts _) h.gl_lift.2
    refine g.2.2.congr (fun z hz => ?_)
    have r : z.1.1.Gliding := hz.1
    simp only [wax, ite_eq_right (skip r), ite_eq_left r]

theorem hol_knot (t) : Hol (fun s => m.knot (x s)) (disc 0 t) :=
  hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun _ => hol_pi_iff.mpr fun _ => (h.hol_z _ t).apply i

theorem hol_tail (t) : Hol (fun s => m.tail (x s)) (disc 0 t) :=
  hol_pi_iff.mpr fun _ => h.hol_bell _ _

theorem lift_tail : Lifts fun z : K × _ × _ => m.tail (x z.1) z.2.1 z.2.2 := by
  have p : Lifts fun z : K × _ × K => ((pin f z.2.1, z.1), z.2.2) :=
    .pair (.pair (LiftsOn.id.snd.fst.label_primary (r := f.register) (.const 1)) LiftsOn.id.fst)
      LiftsOn.id.snd.snd
  exact p.post h.lift_bell

theorem lift_knot :
    Lifts fun z : K × _ × _ × _ × _ =>
      m.knot (x z.1) z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  let : Nonempty HalfBelt := ⟨.wire⟩
  have p : Lifts fun z : K × HalfBelt × _ × _ × Slice =>
      (((Label.note z.2.2.1 z.2.2.2.1 : f.register.Label), z.1), z.2.2.2.2) :=
    .pair (.pair (.label_note LiftsOn.id.snd.snd.fst LiftsOn.id.snd.snd.snd.fst) LiftsOn.id.fst)
      LiftsOn.id.snd.snd.snd.snd
  refine LiftsOn.glue (fun i z => z.2.1 = i)
    (fun i => (LiftsOn.id.snd.fst.eq (.const i)).detect) (fun _ _ => ⟨_, rfl⟩) ?_
  intro i
  have l := p.post (h.lift_z i)
  exact (l.restrict _).congr fun _ hz => by obtain rfl := hz.2; rfl

end Rapid

/-! Adding path steps, retaining cancellation in the two error channels. -/

namespace Motor
variable {m : Motor f} {ι : Type} {D : Finset ι} {x : ι → Tank f}

private theorem ends_sum {z : ι → EndData} (h : ∀ d ∈ D, EndE f.road ℓ (z d)) :
    EndE f.road ℓ (∑ d ∈ D, z d) where
  quiet nq := Finset.sum_eq_zero (fun d hd => (h d hd).quiet nq)
  trace nz eq := by
    rw [Finset.sum_fn]
    have v := fun d hd => (h d hd).trace nz eq
    refine ⟨?_, fun _ _ => Hol.sum (fun d hd => (v d hd).hol ..), fun a b _ =>
      Finset.sum_congr rfl (fun d hd => (v d hd).period a b _)⟩
    intro _ _ ne
    obtain ⟨d, hd, g⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    exact (v d hd).inner g

private theorem bell_sum (h : ∀ d ∈ D, ∃ w n p, Lit m w n p (x d)) :
    Glider.Ringing f 1 ℓ (∑ d ∈ D, m.bell (x d) ℓ) where
  pin ne := by
    obtain ⟨d, hd, g⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨_, _, _, l⟩ := h d hd
    exact ⟨by decide, (l.rings_bell.pin g).2⟩
  beats := by
    rw [Finset.sum_fn]
    have v (d) (hd : d ∈ D) : Glider.Beats f.c (m.bell (x d) ℓ) := by
      obtain ⟨_, _, _, l⟩ := h d hd
      exact l.rings_bell.beats
    exact ⟨⟨LiftsOn.sum (fun d hd => (v d hd).regular.lifts),
        fun _ => Hol.sum (fun d hd => (v d hd).regular.hol _)⟩,
      fun a _ => Finset.sum_congr rfl (fun d hd => (v d hd).deck a _)⟩

theorem wax_sum_ed (a : m.Approved) (r : Run f ℓ) :
    (∑ d ∈ D, m.wax (x d) ℓ) = ∑ s, echo f.road ℓ s (∑ d ∈ D, m.endz (x d) ℓ s) := by
  simp only [wax, ite_eq_left r]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ =>
    (map_sum (IsLinearMap.mk' _ (a.rings.linear ℓ s)) _ _).symm

theorem wax_sum_gl (g : ℓ.Gliding) :
    (∑ d ∈ D, m.wax (x d) ℓ) =
    m.book.mark m.rescue ℓ (∑ d ∈ D, m.bell (x d) ℓ) := by
  simp only [wax, ite_eq_right (skip g), ite_eq_left g, map_sum]

theorem wax_sum_price (a : m.Approved) (h : ∀ d ∈ D, ∃ w n p, Lit m w n p (x d))
    (pair : ∀ i, (∑ d ∈ D, m.bell (x d) (-i)) = star (∑ d ∈ D, m.bell (x d) i))
    {p} (knots : ∀ s i k, Price p (∑ d ∈ D, m.knot (x d) s i k))
    (tails : ∀ j, Price p (∑ d ∈ D, m.tail (x d) j)) :
    Price (p - 100 * f.c.ω) (∑ d ∈ D, m.wax (x d)) := by
  intro i
  rw [Finset.sum_apply]
  by_cases r : Run f i
  · rw [wax_sum_ed a r]
    refine Price.sum ?_
    intro s _
    have e : EndE f.road i (∑ d ∈ D, m.endz (x d) i s) := by
      refine ends_sum (fun d hd => ?_)
      obtain ⟨_, _, _, l⟩ := h d hd
      exact l.ends s
    have good : Price p (∑ d ∈ D, m.endz (x d) i s) := by
      by_cases b : i.PureE
      · obtain ⟨_, _, _, rfl⟩ := b
        exact knots _ _ _
      · rw [e.quiet b]
        exact Price.zero
    exact Price.mono (a.rings.price r.1 e good _) (by rarith [f.c.ω_pos])
  by_cases g : i.Gliding
  · rw [wax_sum_gl g]
    have r := bell_sum (ℓ := i) h
    refine (a.act.signal m.rescue r).price ?_
    by_cases z : ∑ d ∈ D, m.bell (x d) i = 0
    · exact z ▸ Price.zero
    obtain ⟨_, j, rfl|rfl⟩ := r.pin z
    · exact tails _
    · rw [show Label.primary j (-1) = -pin f j from (Rail.neg_primary _ 1).symm, pair]
      exact fun t => (tails j t).conj
  simp only [wax, ite_eq_right r, ite_eq_right g, Finset.sum_const_zero]
  exact Price.zero

end Motor

/-! The error cores and angular support in correction mode. -/

namespace CleanLane
variable {B : Lane} (h : CleanLane w n ℓ B) {z : Place}
include h

theorem wing (v : f.c.Valid) (won : f.Won) (g : ℓ.Gliding) (nz : B z ≠ 0) :
    f.Middle z.2.1 := by
  obtain ⟨j, nj⟩ := Finsupp.ne_iff.mp g.hasG
  exact won.good.halo_middle v.room ((h.lane.live nz).halo nj)

theorem glider (v : f.c.Valid) (won : f.Won) (g : ℓ.Gliding) (nz : B z ≠ 0) :
    z ∈ f.bench :=
  ⟨h.lane.bed nz, (h.wing v won g nz).range⟩

theorem window (won : f.Won) (e : ℓ.PureE) (nz : B z ≠ 0) :
    f.c.d.Ap f.c.b 510 z.2.2 := by
  obtain ⟨i, k, nk, rfl⟩ := e
  have s := won.orchestra.valid i
  have flag := s.marked ((h.lane.live nz).outer (i := i) (by simpa))
  have ap := s.aperture (z := (0, z.2.2))
    ⟨Price.zero, z.2.2, flag ▸ one_ne_zero, by simp only [sub_self]; exact Price.zero⟩
  exact ap.mono (mon_pos _).le (by norm_num)

end CleanLane

theorem Lit.wax_support {m : Motor f} {p x} (h : Lit m w n p x)
    (v : f.c.Valid) {z : Place} (nz : m.wax x ℓ z ≠ 0) :
    Price (0.28 * f.c.ω) (z.2.1 - f.center) ∧
    (m.rescue = true → f.c.d.Ap f.c.b 510 z.2.2) := by
  have mono (md : f.Middle z.2.1) : Price (0.28 * f.c.ω) (z.2.1 - f.center) :=
    Price.mono md (by unfold Chance.threshold RoadRates.κ; linarith only [f.c.ω_pos])
  have c := h.wax_clean (ℓ := ℓ)
  have val := nz
  unfold wax at val
  split_ifs at val with r g
  · rw [Finset.sum_apply] at val
    obtain ⟨s, _, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero val
    have row := (h.rings.support _ _ _ _ ne).row
    have cut_mid : f.Middle (cut f.road s) := by
      cases s
      · exact Kiosk.Middle.center _
      · exact f.outlet_middle
    have md := Price.sub_trans (Price.mono row (by
      change f.c.threshold ≤ f.c.beamWidth
      unfold Chance.threshold RoadRates.κ Chance.beamWidth; linarith only [f.c.ω_pos])) cut_mid
    have e : ℓ.PureE := by
      by_contra no
      rw [(h.ends s).quiet no, (h.rings.linear _ _).map_zero] at ne
      exact ne rfl
    exact ⟨mono md, fun _ => c.window h.won e nz⟩
  · exact ⟨mono (c.wing v h.won g nz), fun b => h.signal.rescue b _ val⟩
  · exact (val rfl).elim

end

/-!
## Compatibility along paths for the invoice solve
-/

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

open Pict Fees

variable {b : House} {u : Fan.Ash b.active} {f : Gateway} {P : Shelf}

abbrev Script (s : Slipway b f) := Rail.Path f → s.Solver
abbrev Billable (s : Slipway b f) := s.FreshLine 1.5 b.blank.w

structure Production (u : Fan.Ash b.active) (s : Slipway b f) (P : Shelf) (j : Script s) : Prop
    extends Account b u f s P where
  accept {a} : Rail.Ready a → s.Accept (j a)
  spot {a a' d F F' t t'} : Rail.Ready a → Rail.Ready a' → d.size ≤ b.blank.cap →
    Billable s d F → Billable s d F' → a t = a' t' → Harp.Like t F t' F' →
    Harp.Like t (j a d F) t' (j a' d F')

variable {s : Slipway b f}

namespace Script
variable (j : Script s)

open Classical in
def take (a : Rail.Path f) : Program b f :=
  if h : ∃ y, s.Solves (j a) y then h.choose else 0

def run (a : Rail f) (d) (θ) (v) := take j (fun _ => a) d (pack 0 θ v)

def path (a : Rail.Path f) : Program b f :=
  fun d k => run j (a (ctrl k)) d (headKey k) (Pict.sky k)

end Script

namespace Production
variable {j : Script s} (p : Production u s P j)
include p

theorem take {a} (h : Rail.Ready a) : s.Solves (j a) (Script.take j a) := by
  have v := s.solve p.invoice (p.accept h)
  rw [Script.take, dite_eq_left v]
  exact v.choose_spec

theorem localize {a a' y y' t t' d} (r : Rail.Ready a) (r' : Rail.Ready a')
    (v : s.Solves (j a) y) (v' : s.Solves (j a') y')
    (e : a t = a' t') (hd : d.size ≤ b.blank.cap) :
    Harp.Like t (s.S y d) t' (s.S y' d) ∧ Harp.Like t (y d) t' (y' d) := by
  induction d using WellFoundedLT.induction with
  | _ d ih =>
    have eq : Harp.Like t (s.S y d) t' (s.S y' d) := by
      intro _ _
      refine p.invoice.causal v.1 v'.1 hd rfl (fun _ _ => p.quiet ..) (fun _ he => ?_)
      exact (ih _ he ((MI.size_mono he.le).trans hd)).2 _ _
    refine ⟨eq, ?_⟩
    rw [v.2 hd, v'.2 hd]
    exact p.spot r r' hd ((p.invoice.source v.1).line hd) ((p.invoice.source v'.1).line hd) e eq

theorem sync {a y d} (r : Rail.Ready a) (v : s.Solves (j a) y) (hd : d.size ≤ b.blank.cap) :
    Script.path j a d = y d := by
  funext k
  have r' := (r.funded (ctrl k)).ready
  exact ((p.localize r' r (p.take r') v (t := 0) (t' := ctrl k) rfl hd).2
    (headKey k) (Pict.sky k)).trans (congrArg _ (unpack _))

theorem solve {a} (r : Rail.Ready a) : s.Solves (j a) (Script.path j a) := by
  have v := p.take r
  have inc : s.Increment (Script.path j a) := by
    refine ⟨fun hd => (p.sync r v hd).symm ▸ v.1.line hd, ?_⟩
    intro d hd
    rw [p.sync r v hd, p.sync r v ((p.blank_specs.size_flip d).le.trans hd)]
    exact v.1.real hd
  refine ⟨inc, ?_⟩
  intro d hd
  have source : s.S (Script.path j a) d = s.S (Script.take j a) d := by
    funext k
    exact p.invoice.causal inc v.1 hd rfl (fun _ _ => rfl)
      (fun _ he => congrFun (p.sync r v ((MI.size_mono he.le).trans hd)) k)
  rw [source, p.sync r v hd]
  exact v.2 hd

theorem still {a} (r : Rail.Ready a) (t) {d} (hd : d.size ≤ b.blank.cap) :
    Harp.Like t (s.S (Script.path j a) d) 0
      (s.S (Script.path j (fun _ => a t)) d) :=
  (p.localize r (r.funded t).ready (p.solve r) (p.solve (r.funded t).ready) rfl hd).1

end Production

namespace Account
variable (x : Account b u f s P)
include x

omit x in
private theorem rail_live (a : Rail f) (d : RowID b f) (ne : Boot.rail a d ≠ 0) :
    ∃ t, t ≠ Token.stat ∧ d = token t := by
  by_cases he : a.ed d = 0
  · have hg : a.gl d ≠ 0 := fun eq => ne (by rw [Boot.rail, he, eq]; rfl)
    obtain ⟨_, g⟩ := Function.ne_iff.mp hg
    obtain ⟨_, eq, _⟩ := Rail.gl_ne g
    exact ⟨_, by nofun, eq⟩
  obtain ⟨_, g⟩ := Function.ne_iff.mp he
  rcases Rail.ed_ne g with ⟨_, eq, _⟩ | ⟨_, eq, _⟩
  · refine ⟨_, ?_, eq⟩
    unfold Press.token
    split
    · nofun
    · split <;> nofun
  · exact ⟨_, by nofun, eq⟩

theorem rail_void (a : Rail f) {d} (h : ¬ s.Bills d) : Boot.rail a d = 0 := by
  by_contra ne
  obtain ⟨_, g, rfl⟩ := rail_live a d ne
  exact h (x.bills_token g)

theorem rail_flip (a : Rail f) (d : RowID b f) :
    Boot.rail a (b.blank.flip d) = Boot.rail a d := by
  have fix (e) (ne : Boot.rail a e ≠ 0) : b.blank.flip e = (e : RowID b f) := by
    obtain ⟨_, _, rfl⟩ := rail_live a e ne
    exact x.blank_specs.flip_basis _
  by_cases he : Boot.rail a d = 0
  · by_cases h : Boot.rail a (b.blank.flip d) = 0
    · rw [h, he]
    have eq := fix _ h
    rw [x.blank_specs.flip_twice] at eq
    rw [← eq]
  rw [fix _ he]

theorem stack_air {h} (inc : s.Increment h) {d} (hd : d.size ≤ b.blank.cap) (i j) :
    Sweep.Air f (payload d) (component (s.base d + h d) i j) :=
  (x.air hd ((x.plan.ready.deck.sound.stable hd).add
    (x.plan.ready.taped hd i j) ((inc.line hd).taped i j))).2.1

theorem stack_rear {h} (inc : s.Increment h) {d} (hd : d.size ≤ b.blank.cap) {v}
    (band : v ∈ f.c.b.pocketBand) (deep : 1.15 * f.c.emit.width ≤ v 2) (t θ θ' z) :
    (s.base d + h d) (pack t θ z) (f.c.b.pocketChart v) =
      (s.base d + h d) (pack t θ' z) (f.c.b.pocketChart v) := by
  have zero (k) : h d k (f.c.b.pocketChart v) = 0 := by
    by_contra ne
    have a := (x.low_packet hd (inc.line hd)).fresh _ ne
    have l : Frame.within f.c.emit.width (f.c.b.level (f.c.b.pocketChart v)) := a.2
    rw [Door.level_chart x.valid.regular band] at l
    have u := l (1/10) (by norm_num)
    rw [map_div₀, map_one, map_ofNat] at u
    linarith only [u, deep, f.c.emit.width_pos]
  simp only [Pi.add_apply, zero, add_zero]
  rw [x.quiet d t t θ θ']

end Account

/-- Pay envelopes on projected modes. -/
def Wage.Tips (w : Wage) (f : Gateway) (F : TLine) : Prop :=
  w.duty → ∀ i j t, f.road.Extra
    (fun ℓ _ v => Chance.fog (v 2) f.c.emit.width →
      f.road.Pays w.letters w.load w.trace ℓ (v 2))
    (Sweep.slice (component F i j) t)

theorem Wage.Tips.add {w : Wage} {F G} (h : w.Tips f F) (g : w.Tips f G) :
    w.Tips f (F + G) :=
  fun d i j t => (h d i j t).add (g d i j t)

theorem Packet.tips {F} (h : Packet f 0 F) (v : f.Won) (w : Wage) :
    w.Tips f F := by
  intro _ i j t ℓ z θ a tk hz nz _
  have al := (v.keyed.active ((h.patch i j).sings t) (Nat.zero_le _) tk hz nz).toAllowed
  have : ℓ = 0 := (Payee.cost_eq_zero _ al.clear).mp (Nat.eq_zero_of_le_zero al.cost)
  subst ℓ
  exact .no_note rfl (by simp) (fun _ => by simp [Road.load])

/-- Single step, paid input/control level plus projection wages. -/
structure Cut (f : Gateway) (w : Wage) (n : ℕ) (p : ℝ) (F : TLine) : Prop where
  bound : n ≤ f.c.wall
  packet : Packet f n F
  tips : w.Tips f F
  price : Price p F

structure Take (f : Gateway) (w : Wage) (n : ℕ) (p : ℝ) (F : TLine) : Prop
    extends Cut f w n p F where
  width : Width f.c.F75 F

theorem Take.add [RawTheory] {w n p F G} (h : Take f w n p F) (g : Take f w n p G) :
    Take f w n p (F + G) where
  packet := h.packet.add g.packet
  bound := h.bound
  tips := h.tips.add g.tips
  price := h.price.add g.price
  width := h.width.add g.width

abbrev loss (f : Gateway) := 250 * f.c.ω
abbrev Head (f : Gateway) := (K → Boot f) → TLine → TLine

structure Head.Good (w : Head f) : Prop where
  run {r n p B F} : Boot.Battery r n p B → Cut f r n p F → Take f r n (p - loss f) (w B F)
  pair {r n p B F G} : Boot.Battery r n p B → Cut f r n p F → Cut f r n p G →
    Pict.Pair F G → Pict.Pair (w B F) (w B G)
  spot {r n p B B' F G t t'} : Boot.Battery r n p B → Boot.Battery r n p B' →
    Cut f r n p F → Cut f r n p G → B t = B' t' → Harp.Like t F t' G →
    Harp.Like t (w B F) t' (w B' G)

def fire (a : Rail.Path f) (d : RowID b f) (t : K) : Boot f := Boot.rail (a t) d
def script (s : Slipway b f) (w : Head f) : Script s := fun a d => w (fire a d)

abbrev ask (s : Slipway b f) (d) := s.cost d + 1.5 * b.blank.fee

namespace Account
variable (x : Account b u f s P)
  {d : RowID b f} (hd : d.size ≤ b.blank.cap)

include x hd

theorem cut_ok {F} (h : Billable s d F) :
    Cut f (.row d) (payload d) (ask s d) F where
  bound := x.payload_wall hd
  packet := x.low_packet hd h
  price := h.price
  tips _ i j := (x.air hd (h.taped i j)).2.2

theorem cut_flip {F} (h : Billable s (b.blank.flip d) F) :
    Cut f (.row d) (payload d) (ask s d) F := by
  have w : Wage.row (b.blank.flip d) = Wage.row d := by
    simp [Wage.row, letters_flip x.blank_specs, load_flip x.blank_specs, traces_flip]
  have cost : ask s (b.blank.flip d) = ask s d := by
    unfold ask
    rw [x.cost, bill_flip x.blank_specs]
  rw [← w, ← cost, ← payload_flip x.blank_specs d]
  exact x.cut_ok ((x.blank_specs.size_flip d).le.trans hd) h

omit hd in
theorem battery {a} (h : Rail.Ready a) (d : RowID b f) :
    Boot.Battery (.row d) (payload d) (ask s d) (fire a d) :=
  Boot.rails x h d

omit hd in
private theorem slack : loss f ≤ b.blank.fee / 2 := by
  rw [x.blank_fee, ← x.chance]
  unfold loss Chance.ω
  eprice [f.c.f_pos]

variable {w : Head f} (v : w.Good)
include v

private theorem refill {a F} (r : Rail.Ready a) (h : Billable s d F) :
    s.FreshLine 1 (b.frame .emit).F75 d (w (fire a d) F) := by
  have cut := x.cut_ok hd h
  have e := v.run (x.battery r d) cut
  refine
    { price := e.price.mono (by unfold ask; linarith only [x.slack])
      symm := e.packet.symm
      width := ?_
      sync := ?_
      fresh := ?_
      taped := ?_
      null := ?_ }
  · rw [← x.toCompatible.emit]
    exact e.width
  · rw [← x.toCompatible.emit]
    exact e.packet.sync
  · rw [← x.toCompatible.emit]
    exact e.packet.fresh
  · exact fun i j => x.admit hd (e.packet.patch i j).toWeft
      (e.packet.patch i j).fresh (e.tips trivial i j)
  · intro na
    have nf : fire a d = 0 := funext fun _ => x.rail_void _ na
    rw [nf]
    refine zero_of_price (fun p => ?_)
    have m : Price (p + loss f) F := h.null na ▸ Price.zero
    exact (v.run Boot.empty { cut with price := m }).price.mono (by rw [add_sub_cancel_right])

omit hd in
theorem production : Production u s P (script s w) where
  toAccount := x
  spot r r' hd c c' a eq :=
    v.spot (x.battery r _) (x.battery r' _) (x.cut_ok hd c) (x.cut_ok hd c') (by
      unfold fire; rw [a]) eq
  accept r _ c := by
    refine ⟨fun hd => x.refill hd v r (c.line hd), ?_⟩
    intro d hd
    rename_i a _
    have e : fire a (b.blank.flip d) = fire a d := funext fun _ => x.rail_flip _ _
    have hd' := (x.blank_specs.size_flip d).le.trans hd
    simp only [script, e]
    exact v.pair (x.battery r _) (x.cut_ok hd (c.line hd))
      (x.cut_flip hd (c.line hd')) (c.real hd)

omit hd v in
theorem eval_note [RawTheory] {h} (i : s.Increment h) : Note b f (rise b) h.eval :=
  Chord.note ⟨x.eval_packet i, i.real.eval x.blank_specs, i.eval_width⟩ x.lawful

end Account

structure Tracked (f : Gateway) {σ : Type} [Finite σ] (d : Index f.c σ) (F : TLine) : Prop where
  bound : payload d ≤ f.c.wall
  symm : Symm F
  sync : Sync f.c.emit F
  width : ∃ w, Width w F
  real : Clean d → Pict.Pair F F
  tips : (Wage.row d).Tips f F
  weft (i j) : Weft f (payload d) (component F i j)

namespace Account
variable (x : Account b u f s P) {d : RowID b f}
include x

private theorem tracked {h : Program b f} {w} (hd : d.size ≤ b.blank.cap)
    (sy : Symm (h d)) (sn : Sync (b.frame .emit) (h d)) (wi : Width w (h d))
    (tp : Taped s.tape d (h d)) (re : h.Real) :
    Tracked f d (h d) where
  bound := x.payload_wall hd
  symm := sy
  sync := by rw [x.toCompatible.emit]; exact sn
  width := ⟨_, wi⟩
  real cl := by
    have e := re hd
    rw [cl.flip_eq] at e
    exact e
  tips _ i j := (x.air hd (tp i j)).2.2
  weft i j := by
    obtain ⟨l, g, _⟩ := x.air hd (tp i j)
    exact ⟨l, g.sings, g.ctrl, g.theta⟩

theorem tracked_bg (hd : d.size ≤ b.blank.cap) : Tracked f d (s.base d) :=
  let a := x.plan.ready
  x.tracked hd (a.symm hd) (a.sync hd) (a.width hd) (a.taped hd) a.real

theorem tracked_paid {h w q} (i : s.Paid q w h) (hd : d.size ≤ b.blank.cap) :
    Tracked f d (h d) :=
  let a := i.line hd
  x.tracked hd a.symm a.sync a.width a.taped i.real

end Account

/-! Reading out the hard part of a played metric or error. -/

variable [FourierTheory] [ElemTheory]
open Road Filter

def ReadsOut (m : Fanout f) (g : Cyl → KM) :=
  (onCyl f.bed).EqOn g (f.road.play m)

theorem ReadsOut.sound (v : f.Usable) {m g} (e : ReadsOut (f := f) m g)
    {w n} (h : ∀ i, CleanLane w n i (m i)) (hn : n ≤ f.c.wall) :
    f.road.Wheels f.bed .regular n g ∧
    ∀ ℓ, f.road.Tickets ℓ → f.bed.EqOn (f.road.band ℓ g) (m ℓ) :=
  Bands.synth
    { plays := fun _ _ _ _ nz => (h _).lane.live nz
      hol := fun _ hp i _ => (h i).lane.hol hp }
    (v.stage_bed _) hn e

theorem ReadsOut.linear [ArcTheory] [PocketTheory] [PouchTheory]
    (v : f.Usable) {s Λp} (j : Meter f s Λp)
    {G t m} (hg : Heard f G) (symm : Symm G)
    (e : ReadsOut m (cov f G t))
    {w n} (h : ∀ i, CleanLane w n i (m i)) (hn : n ≤ f.c.wall)
    {ℓ} (tk : f.road.Tickets ℓ) {p} (hp : p ∈ f.bed) :
    f.road.band ℓ (den f (Pict.lin s G) t) p = lin f Λp ℓ (m ℓ) p := by
  obtain ⟨wh, eq⟩ := e.sound v h hn
  rw [j.band_lin hg symm hn f.bed_subset (v.stage_bed _) wh hp tk]
  have ev : f.road.band ℓ (cov f G t) =ᶠ[nhdsZ p] m ℓ :=
    mem_of_superset Stage.hood_near (fun _ a => eq ℓ tk ((v.stage_bed .regular).closed _ hp a))
  rw [lin, Chance.lin, Chance.lin, Chance.pack_congr _ ev (.refl ..)]

omit [FourierTheory] [ElemTheory] in
private theorem band_add {F G : Cyl → KM} {ℓ} :
    f.road.band ℓ (F + G) = f.road.band ℓ F + f.road.band ℓ G := Road.band_add ..

variable {m : Motor f} {x : Tank f} {F H G : TLine} {Λ : K} {t : K} {w n p}
    (v : f.Usable) (l : Lit m w n p x) (a : Harp.Reply f Λ F H)
    (e : ReadsOut (m.y x) (cov f G t)) {ℓ : f.register.Label}
    (tk : f.road.Tickets ℓ)

include v l a e tk

open Classical

theorem ReadsOut.pair :
    f.bed.EqOn (f.road.band ℓ (cov f (G + H) t))
      (if 0 = ℓ then Harp.note f H t else m.y x ℓ) := by
  intro z hz
  rw [cov_add, band_add, Pi.add_apply, (e.sound v (fun _ => l.y_clean) l.bound).2 _ tk hz]
  split
  · subst ℓ; rw [Motor.y_empty, Pi.zero_apply, zero_add]; rfl
  · rename_i ne
    rw [a.band_cov v.won t tk, ite_eq_right ne, add_zero]

theorem ReadsOut.pair_linear [ArcTheory] [PocketTheory] [PouchTheory] [RawTheory]
    {s} (j : Meter f s m.lambda) (lam : s.Λ = Λ)
    (hg : Heard f G) (sy : Symm G) {q} (wi : Width q G) {z} (hz : z ∈ f.bed) :
    f.road.band ℓ (den f (Pict.lin s (G + H)) t) z =
    if 0 = ℓ then den f (Harp.density f Λ H) t (origin z)
    else lin f m.lambda ℓ (m.y x ℓ) z := by
  have ag : Pict.lin s (G + H) = Pict.lin s G + Pict.lin s H :=
    funext fun k => (wi.freeze k).L_add (a.width.freeze k) _ _
  rw [ag, den_add, band_add, Pi.add_apply,
    e.linear v j hg sy (fun _ => l.y_clean) l.bound tk hz,
    a.band_lin j lam v.won t tk (f.bed_subset hz)]
  split
  · subst ℓ; rw [Motor.y_empty, lin, add_eq_right]; exact f.c.lin_zero _
  · exact add_zero _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
