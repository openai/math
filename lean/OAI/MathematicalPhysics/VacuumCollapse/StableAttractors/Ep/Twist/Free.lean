module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Propagate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistSingle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistPrint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BP.FifthBeamPriceBare

/-!
# Free motion applications

See `Propagate`. Free-motion rules are
much simpler than the full gate and slide twist; here we derive:

* The single-slot and printing response theorems
  (`single`, `printing`), and reduction of the plant twist to
  a rule allowing pump inputs (`free.Pump`).
* Locality from the invariants (`echo` aperture),
  sufficient for example in `pass_local`, through legs.
* The simple nonlinear printing regime (`PrintScene`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

open scoped Accelerate
open Fifth Scale Cell

-- As elsewhere, uniform Kit.

set_option linter.unusedSectionVars false

variable [Epoch] [Kit] {c : ℋ Cell} {y : ℝ} {p : ℋ Port} {x : ℋ (X 4)}

local macro "fair" : tactic => `(tactic| (have : Ladder := inferInstance; price))

variable {i : ℋ Addr} {n : ℋ ℤ} {A : Aperture} {q : ℋ Far.Charge}
  {u : ℋ Feed} {f : ℋ LF}

/-- Support assumption. -/
abbrev LitUp (A : Aperture) (c : ℋ Cell) (u : ℋ Feed) := (castShade c A).Load c u

theorem LitUp.constant (hl : LitUp A c u) (hy : a ≤ y)
    {b : ℝ} (hu : Fed c.inputs y b u) :
    (free y A).Load c (fun _ => u) :=
  fun p hp hi => Rule.of_constant (Has.vertex hp) hy
    (hu _ hi) (hl p hp hi) (free.quiet.port _)

theorem LitUp.raw (hl : LitUp A c u) (h : (free y A).Works anyMove c)
    (hf : LFGood y 1.001 f) (hu : disk c y u) :
    (free y A).Complete anyMove c (fun _ => c.raw f u) :=
  h.raw (fun _ _ => base h.floor.2.1 hf) (Rule.slow_constant h.rate hf)
    (fun _ _ => fed_base h.floor.2.1 hu) (hl.constant h.rate hu)

theorem LitUp.vanish
    (hu : ∀ p : ℋ Port, Has c p → Ev (c.slot p ∈ c.inputs) →
      K.TrVanish (u (c.slot p)) ∨ ∀ w : ℋ (X 3), Width w → A p w) :
    LitUp A c u := by
  intro p hp hi
  rcases hu p hp hi with h | h
  · exact .vanish h
  · exact fun _ _ w hw _ => h w hw

def full : Aperture := fun _ _ => True

theorem full.stable : Stable full y := fun _ _ _ => trivial

theorem full.lit : LitUp full c u := fun _ _ _ _ _ _ _ _ => trivial

def solo (p : ℋ Port) : Aperture := fun p' _ => Ev (p' = p)

namespace solo

theorem stable : Stable (solo p) y := by
  intro _ _ _ _ h e _
  evt [h, e]; exact e.symm.trans h

theorem closed : Closed c (solo p) := by
  apply Closed.one
  intro _ _ _ _ _ _ h k
  evt [h, k]; exact h.trans k.symm

theorem works (hc : Ev c.Ok) (hy : Floor c y) :
    (free y (solo p)).Works anyMove c :=
  free.of_closed hc hy stable closed

theorem lit (hp : Has c p)
    (h : ∀ i : ℋ Addr, Ev (i ∈ c.inputs) → Ev (i ≠ c.slot p) → K.TrVanish (u i)) :
    LitUp (solo p) c u := by
  apply LitUp.vanish
  intro p' hp' hi
  by_cases he : Ev (c.slot p' = c.slot p)
  · right; intro _ _
    evt [he, hp.port, hp'.port] with he e e'
    exact (e'.symm.trans (congrArg _ he)).trans e
  · left; exact h _ hi (Ev.not_iff.mpr he)

theorem only (hp : Has c p) (hx : Here c x) (hv : Visible (castShade c (solo p)) q x) :
    Ev (q = .lf ∨ ∃ n, q = .harm p n) := by
  have ha : Ev (∀ i ∈ (word c q).support, c.port i = p) :=
    Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr (hv.seen i)
  evt [hp, ha, hv.lives.reads hx, cellNet] with hp ha hq net
  have hw : (word c q).support ⊆ {c.slot p} := by
    intro i hi
    rw [← ha i hi, hq.ok.slot (hq.support hi)]
    exact Finset.mem_singleton_self _
  obtain ⟨n, hn⟩ := Finsupp.support_subset_singleton'.mp hw
  rw [hq.slot hp hn, Far.Charge.harmonic]
  split
  · left; rfl
  · exact .inr ⟨_, rfl⟩

end solo

/-! ### Single-slot script

Use the invariant twice, reindexing to a constant plot at zero
for the sharper cap.
-/

section
omit [Kit]
variable {T U : Type} {D : ℋ T → Prop} {D' : ℋ U → Prop}
  {f : ℋ (T → LF)} {w : ℋ (T → Scalar)}
  {load : ℋ (T → Feed) → Prop} {via : Tool → Prop}
  (σ : ℋ (U → T)) (hs : ∀ t : ℋ U, D' t → D (σ t))
include hs

theorem ready_reindex (h : Cell.Ready c D w) : Cell.Ready c D' (w ∘ σ) :=
  let ⟨b, h⟩ := h
  ⟨b, fun _ ht => h _ (hs _ ht)⟩

theorem reindex {load' : ℋ (U → Feed) → Prop} (hl : ∀ u : ℋ (T → Feed), load u → load' (u ∘ σ))
    (h : Script c D f load via @w) : Script c D' (f ∘ σ) load' via (w ∘ σ) := by
  induction h with
  | one => exact .one
  | input L => exact .input L
  | feed hu i => exact .feed (hl _ hu) i
  | add ru rv _ _ iu iv => exact .add (ready_reindex σ hs ru) (ready_reindex σ hs rv) iu iv
  | mul ru rv _ _ iu iv => exact .mul (ready_reindex σ hs ru) (ready_reindex σ hs rv) iu iv
  | diag ru _ hg iu => exact .diag (ready_reindex σ hs ru) iu hg
  | diff ru _ i iu => exact .diff (ready_reindex σ hs ru) iu i
  | tool ru _ hp iu => exact .tool (ready_reindex σ hs ru) iu hp
  | @flow u ru _ i iu => exact .flow (u := u ∘ σ) (fun j => ready_reindex σ hs (ru j)) iu i
  | approx ru _ hc iu =>
      exact .approx (fun n => ready_reindex σ hs (ru n)) iu
        (fun n _ ht => hc n _ (hs _ ht))

end

section
variable {f : ℋ (ℝ → LF)} {load : ℋ (ℝ → Feed) → Prop} {v : ℋ (ℝ → Scalar)}

theorem free.zero (h : (free y A).Works anyMove c) (hf : LFGood y 1.001 (f 0))
    (hl : ∀ u : ℋ (ℝ → Feed), load u → (free y A).Load c (fun _ => u 0))
    (hr : Cell.Ready c dom v) (hs : Script c dom f load (fun _ => False) v) :
    (free y A).Preserved anyMove c (fun _ => v 0) :=
  h.script (Rule.slow_constant h.rate hf) (fun _ => id) (fun _ => False.elim)
    (reindex (fun _ => 0) (fun _ _ => dom_zero) hl hs)
    (ready_reindex (fun _ => 0) (fun _ _ => dom_zero) hr)

theorem solo.zero (hp : Has c p) (hy : a ≤ y)
    (u : ℋ (ℝ → Feed)) (hu : SingleLoad c y p u) :
    (free y (solo p)).Load c (fun _ => u 0) :=
  let ⟨_, hz⟩ := hu.zero
  (solo.lit hp (hu.only 0 dom_zero)).constant hy hz

theorem solo.arc (hp : Has c p) (u : ℋ (ℝ → Feed)) (hu : SingleLoad c y p u) :
    (free 0.051 (solo p)).Load c u := by
  obtain ⟨_, hb⟩ := hu.bound
  intro p' hp' hi
  exact Rule.of_safe (Has.vertex hp') (show a ≤ 0.051 by fair)
    (fun t h => hb t h _ hi) (fun t h => solo.lit hp (hu.only t h) p' hp' hi)
    (hu.plots _ hi) (free.quiet.port _)

end

theorem single : SingleTwist where
  law {c y} hy hc {p} hp _ hf plots hz {v} hr hs := by
    have hp : Has c p := hp
    have h₀ := solo.works (p := p) hp.ok (y := y) ⟨hy.1, hy.2, .inr hc⟩
    have h := solo.works (p := p) hp.ok (y := 0.051) ⟨by fair, le_rfl, .inr hc⟩
    have w₀ := free.zero h₀ hz (solo.zero hp hy.1) hr hs
    have w := h.script (Rule.slow h.rate hf plots) (solo.arc hp) (fun _ => False.elim) hs hr
    refine ⟨fun _ hq => free.plots (w.moves.quiet free.quiet hq) h.floor, ?_, fun _ hq =>
      free.cap_pair (w₀.moves.quiet free.quiet hq) h₀.floor ((rough hr dom_zero).coarse hq)⟩
    -- Off the solo harmonics: use support first pointwise, then interpolate.
    intro t ht q hq he
    obtain ⟨_, env⟩ := rough hr ht
    apply ((view_reg c).mono (by fair : a ≤ 0.051)).null ((env.band _ hq).cap)
    suffices hh : ∀ x : ℋ (X 4), Here c x → K.Negl (v t q x) from
      fun b => View.bd_bare.mpr (fun x hx => hh x hx b)
    intro x hx
    by_contra hs
    have hw := w.allows ht _ hq _ hx hs
    exact Ev.not_iff.mp he (solo.only hp hx hw)

/-! ### Plant reduction -/

namespace free

theorem plant {v : ℋ Entry} (h : (free y A).Complete anyMove c (fun _ => v)) :
    PlantCapLaw c y v := by
  have cap {q : ℋ Far.Charge} (hq : Token q) : PlantCap c y (v q) :=
    cap_pair (h.moves.quiet quiet hq) h.floor (h.coarse dom_zero hq)
  refine ⟨cap .low, fun _ _ => cap, ?_⟩
  intro i hi d b hg
  have t := h.read (has h.ok hi) (Ev.all rfl) (name h.ok hi)
  exact safe t hg

theorem plantTwist (hp : Pump) : PlantTwist where
  raw {c} hc {y} hy _ hf {u} hu h := by
    have floor : Floor c y := ⟨hy.1, hy.2, .inr h.1⟩
    suffices ∃ A, (free y A).Works anyMove c ∧ LitUp A c u by
      obtain ⟨_, hw, hl⟩ := this
      exact plant (hl.raw hw hf hu)
    rcases h.1 with hg | hleg
    · obtain ⟨A, hw, ha⟩ := hp c y hc hg floor
      refine ⟨A, hw, LitUp.vanish ?_⟩
      intro p has hi
      by_cases hs : Ev (c.strong (c.slot p))
      · exact .inr (ha p has hi hs)
      · exact .inl (h.2 hg _ hi (by evt [Ev.not_iff.mpr hs] with h; simpa using h))
    · refine ⟨_, of_closed hc floor full.stable (.leg ?_), full.lit⟩
      evt [hleg]
      obtain ⟨_, e, _⟩ := hleg
      simp [e]

end free

/-! ### Locality in the absence of spills

Use an aperture referencing the support of the original inputs,
thickened on the physical label scale y in question.
In a print or leg cell spills are impossible. This allows
a direct locality argument even for nonlinear runs.
-/

/-- No spill possible. -/
def Plain (c : ℋ Cell) := ∀ A : Aperture, Closed c A

theorem Plain.print (hv : Ev (∃ k, c.vertex = .print k)) : Plain c :=
  fun _ => Closed.print hv

theorem Plain.leg (hl : Ev (c.leg ≠ none)) : Plain c := fun _ => Closed.leg hl

def echo (y : ℝ) (c : ℋ Cell) (u : ℋ Feed) : Aperture := fun p w =>
  ∃ w' : ℋ (X 3), ∃ n : ℋ ℤ, K.Bd (-y) (w' - w) ∧
    ¬ K.Negl (u (c.slot p) n (toLocal p c.vertex w'))

namespace echo

variable {w : ℋ (X 3)}

theorem stable : Stable (echo y c u) y := by
  rintro p p' w w₀ ⟨w', n, hw, hs⟩ hp he
  exact ⟨w', n, hw.hop he.back.bd, sig_of_eq (by evt [hp]; rw [hp]) hs⟩

theorem lit : LitUp (echo y c u) c u :=
  fun _ _ _ n _ w _ hs => ⟨w, n, Fine.stay.bd, hs⟩

theorem local_label (h : echo y c u p w) (hp : Has c p) :
    ∃ v : ℋ (X 3), ∃ n : ℋ ℤ, K.Bd (-y + a) (v - toLocal p c.vertex w) ∧
      ¬ K.Negl (u (c.slot p) n v) :=
  let ⟨_, n, hw, hs⟩ := h
  ⟨_, n, hp.vertex.up_bd hw, hs⟩

theorem detect {v : ℋ Entry}
    (ha : (castShade c (echo y c u)).Allows c v)
    (hx : Here c x) (hq : Token (.harm p n)) (hs : ¬ K.Negl (v (.harm p n) x)) :
    echo y c u p ((c.tube p).labels x) ∧ Near c p x := by
  have h := ha _ hq _ hx hs
  obtain ⟨hp, hn, hw⟩ := h.lives.harmonic hx
  exact ⟨(sees_harm stable hp hn).mp h.seen, (view_near hx hp).mpr hw.opening⟩

theorem raw (hc : Ev c.Ok) (hy : a ≤ y) (hc' : Plain c)
    (hf : BaseLF f) (hu : disk c 0.051 u) :
    (castShade c (echo y c u)).Allows c (c.raw f u) :=
  (cast_ok hy stable (hc' _).saturated).raw hc hy hf hu lit

theorem give (hp : Has c p) (hy : a ≤ y) (hc' : Plain c)
    (hf : BaseLF f) (hu : disk c 0.051 u) :
    Lit (fun _ => echo y c u p) (c.outCut p).vertex p (c.give (c.raw f u) (c.slot p)) :=
  (raw hp.ok hy hc' hf hu).give (cast_ok hy stable (hc' _).saturated) hp

end echo

/-! ### Response to a single pulse -/

variable {b : ℝ} {v : ℋ Profile} {w : ℋ (X 3)}

theorem ping (hn : Tone n) (hv : K.Rapid (y - a) (20 + duration c) v) (i : ℋ Addr) :
    disk c y (pingFeed i n v) := by
  intro j _
  by_cases h : Ev (i = j)
  · exact (safe_pulse hn hv).congr (by evt [h]; rw [pingFeed, ite_eq_left h])
  · exact Safe.zero.congr (by evt [Ev.not_iff.mpr h] with h; rw [pingFeed, ite_eq_right h])

theorem pulse_support {m : ℋ ℤ} (hs : ¬ K.Negl (pulse n v m w)) :
    Ev (m = n) ∧ ¬ K.Negl (v w) := by
  by_cases h : Ev (m = n)
  · exact ⟨h, sig_of_eq (by evt [h]; rw [pulse, ite_eq_left h]) hs⟩
  · exact (hs (Negl.zero.congr
      (by evt [Ev.not_iff.mpr h] with h; rw [pulse, ite_eq_right h]; rfl))).elim

theorem ping_support {j : ℋ Addr} {m : ℋ ℤ}
    (hs : ¬ K.Negl (pingFeed i n v j m w)) : ¬ K.Negl (v w) := by
  by_cases h : Ev (i = j)
  · apply (pulse_support (n := n) (m := m) ?_).2
    exact sig_of_eq (by evt [h]; rw [pingFeed, ite_eq_left h]) hs
  · exact (hs (Negl.zero.congr
      (by evt [Ev.not_iff.mpr h] with h; rw [pingFeed, ite_eq_right h]; rfl))).elim

abbrev oneFeed [Cur] (c : Cell) (i : Addr) (n : ℤ) (v : Profile) :=
  pingFeed i n (c.shrink v • v)

/-- The data for propagation of a single pulse. -/
structure One (c : ℋ Cell) (i : ℋ Addr) (n : ℋ ℤ) (y : ℝ) (v : ℋ Profile) : Prop where
  ok : Ev c.Ok
  slot : Ev (i ∈ c.inputs)
  tone : Tone n
  disk : disk c y (oneFeed c i n v)
  shrink : K.Modt (c.shrink v)
  inv : K.Modt (c.shrink v)⁻¹

theorem one (hc : Ev c.Ok) (hi : Ev (i ∈ c.inputs))
    (hn : Tone n) (hv : K.Rapid (y - a) b v) : One c i n y v :=
  let ⟨h, h', _, hd⟩ := BP.shrink_good hc hv
  ⟨hc, hi, hn, ping hn hd _, h, h'⟩

namespace One

section
variable (h : One c i n y v)
include h

theorem base (hy : y ≤ 0.051) : One c i n 0.051 v :=
  ⟨h.ok, h.slot, h.tone, fed_base hy h.disk, h.shrink, h.inv⟩

theorem has : Has c (c.port i) := Twist.has h.ok (input_slot h.slot)

theorem name : Ev (c.slot (c.port i) = i) := Twist.name h.ok (input_slot h.slot)

theorem token : Token (.harm (c.port i) n) := h.tone.mem_harm h.has.out

theorem support {d : ℝ} (he : echo d c (oneFeed c i n v) (c.port i) w) :
    ∃ w' : ℋ (X 3), K.Bd (-d + a) (w' - toLocal (c.port i) c.vertex w) ∧ ¬ K.Negl (v w') :=
  let ⟨_, _, hb, hs⟩ := echo.local_label he h.has
  ⟨_, hb, sig_smul h.shrink (ping_support (v := c.shrink v • v) hs)⟩

theorem response_cap (hc : Plain c) (hy : z ≤ y) (he : y ≤ 0.051) (hf : LFGood y 1.001 f) :
    (view c).Cap y (c.response f i n v) := by
  have hw := free.of_closed h.ok (.high hy he) full.stable (hc _)
  have ht := full.lit.raw hw hf h.disk
  exact (free.cap (ht.moves.quiet free.quiet h.token) ht.floor (ht.coarse dom_zero h.token)
    (by fair)).const_smul h.inv

end

variable (h : One c i n 0.051 v) (hc : Plain c) (hf : BaseLF f)
include h hc hf

theorem response_local (hx : Here c x) (hv : ¬ K.Negl (c.response f i n v x))
    (r : ℝ) :
    Near c (c.port i) x ∧
    ∃ y : ℋ (X 3), K.Bd (-r) (y - (c.inCut (c.port i)).label x) ∧ ¬ K.Negl (v y) := by
  have ha := echo.raw h.ok (le_max_left a (r + a)) hc hf h.disk
  obtain ⟨he, hn⟩ := echo.detect ha hx h.token (sig_smul h.inv hv)
  obtain ⟨_, hb, hs⟩ := h.support he
  exact ⟨hn, _, hb.mono (by price only [le_max_right a (r + a)]), hs⟩

/-- Locality from output through the cell in physical labels. -/
theorem pass_local (hw : Width w)
    (hs : ¬ K.Negl (c.pass f i n v (toLocal (c.port i) (c.outCut (c.port i)).vertex w)))
    (r : ℝ) :
    ∃ w' : ℋ (X 3), K.Bd (-r) (w' - toLocal (c.port i) c.vertex w) ∧ ¬ K.Negl (v w') := by
  have hl := (echo.give h.has (le_max_left a (r + a)) hc hf h.disk).congr (h.name.mono
    (congrArg (c.give _)))
  obtain ⟨_, hb, hv⟩ := h.support (hl n h.tone w hw (sig_smul h.inv hs))
  exact ⟨_, hb.mono (by price only [le_max_right a (r + a)]), hv⟩

end One

theorem printing : PrintTwist where
  resp {j t i} hi _ he _ hf _ _ hv := by
    have hc : Ev (Cell.print j t).Ok := Ev.all trivial
    have h := one hc hi Tone.one hv
    have hp : Plain (Cell.print j t) := .print (Ev.all ⟨_, rfl⟩)
    refine ⟨h.response_cap hp he.1 he.2 hf, fun hx hs => ?_⟩
    have h := (h.base he.2).response_local hp (base he.2 hf) hx hs
    exact ⟨(h 0).1, fun r => (h r).2⟩

/-! ### Free rule for printing, nonlinear run -/

structure PrintScene (c : ℋ Cell) : Prop where
  ok : Ev c.Ok
  vertex : Ev (∃ k, c.vertex = .print k)

namespace PrintScene

variable (hc : PrintScene c)
include hc

theorem plain : Plain c := .print hc.vertex

theorem root : PrintScene c.root :=
  ⟨by evt [hc.ok, cellNet] with h net; exact h.root, hc.vertex⟩

theorem running (hf : BaseLF f) (hu : Fed c.root.inputs 0.051 30 u) :
    Running c 0.051 f u := by
  obtain ⟨k, hk⟩ := Ev.exists_finite.mp hc.vertex
  have h : OverPrint c k := ⟨hc.ok, hk⟩
  exact (rich_short h.ok (base_lf hf) h.duration le_rfl (hu.mono le_rfl (by price))).running

theorem up (p : ℋ Port) :
    Ev (toLocal p c.vertex = (H.val • ·)) := by
  evt [hc.vertex] with h
  obtain ⟨_, h⟩ := h
  funext y; simp [toLocal, h]

variable (hy : e ≤ y ∧ y ≤ 0.051) (hf : LFGood y 1.001 f)
include hy hf

theorem install (ha : Stable A y) :
    (free y A).Install anyMove c (fun _ => f) :=
  have hr : Floor c y := ⟨by fair, hy.2, .inl (by fair)⟩
  ⟨free.of_closed hc.ok hr ha (hc.plain _),
    free.pels hr (by fair), Rule.slow_constant hr.le hf⟩

variable (hu : Fed c.root.inputs y 30 u) (r : ℋ FieldTag)
include hu

theorem run : (free y (echo y c u)).Complete anyMove c (fun _ => c.run f u r) := by
  have hl : LitUp (echo y c u) c.root u := echo.lit (c := c.root)
  exact (hc.install hy hf echo.stable).run (hc.root.install hy hf echo.stable)
    (fun _ _ => hc.running (base hy.2 hf) (fed_base hy.2 hu))
    (hl.constant (by fair) hu) r

theorem cap (hq : Token q) : (view c).Cap y (c.run f u r q) :=
  let h := hc.run hy hf hu r
  free.cap (h.moves.quiet free.quiet hq) h.floor (h.coarse dom_zero hq) (by fair)

theorem needs (hx : Here c x) (hq : Token (.harm p n))
    (hs : ¬ K.Negl (c.run f u r (.harm p n) x)) :
    ∃ Y : ℋ (X 3), ∃ m : ℋ ℤ, K.Bd (-e/2) (H.val⁻¹ • Y - (c.tube p).labels x) ∧
      ¬ K.Negl (u (c.slot p) m Y) := by
  obtain ⟨⟨w, m, hw, h⟩, _⟩ := echo.detect ((hc.run hy hf hu r).allows dom_zero) hx hq hs
  exact ⟨_, m, ((hw.mono (by fair)).congr (by
    evt [hc.up p] with h
    rw [h, inv_smul_smul₀ H.pos.ne'])), h⟩

end PrintScene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist
