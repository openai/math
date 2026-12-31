module
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.Clear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMargin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthPathHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineWaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Bookkeeping for clear-source assembly

All the components produced from one clear input (after separating
short and long) are summed, in several stages. We do this additively
including errors, marking properties, costs and timing in one invariant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path

open scoped Accelerate FastAdditive

set_option autoImplicit false
@[expose] public section
noncomputable section

open I
open Ep (K)

variable [Epoch]

/-- Parameters common to the solve: input cap `x`, cost `c`,
incidental budget `fee` (we can spend 100 units of `inc`).
See `ClearService`. -/
structure Ticket where
  j : Job
  γ : ℋ ℝ
  C : ℋ (Coupler j.shape)
  x : ℝ
  c : ℝ
  fee : ℝ
  mark : Bool
  t : ℝ
  N : ℝ
  bottom : Ep.eps0 ≤ x
  toll : j.Toll x fee
  rate : j.Rate γ 1
  sign : 0 ≤ t
  marked : mark = true → t = 1.04 ∧ Ev (γ = 0)

namespace Ticket
open scoped Price
variable (q : Ticket)

abbrev Field := q.j.Pair
abbrev P [Cur] := q.C.op .interior
abbrev here := wed 25 q.γ
abbrev all := Ep.globalV q.γ
@[price_unfold] abbrev n := q.j.order
@[price_unfold] abbrev cap := q.x + Ep.χ / 10
@[price_unfold] abbrev short := q.c + q.t * Ep.b
@[price_unfold] abbrev long := q.c + 2.06 * Ep.b
@[price_unfold] abbrev tiny := -q.N - q.fee
@[price_unfold] abbrev inc := q.fee / 100

/-- Short and long displacement, slow return. -/
abbrev Out := q.Field × q.Field × q.Field

def bill [Cur] (o : q.Out) : q.Field :=
  q.P.act (o.1 + o.2.1) + o.2.2

end Ticket

structure Slot where
  o : ℋ ℝ  -- window center
  a : ℋ ℝ  -- past cutoff
  τ : ℋ ℝ -- requested delay for slow returns

def Slot.mask [Cur] (w : Slot) (q : Ticket) (slow : Bool) : Set (X 4) :=
  {p | |p 0 - w.o| ≤ 0.4 * length ∧
    (q.j.rough → w.a + (if slow then w.τ else 0) ≤ p 0)}

/-- Long-component test preserved by sums. Use a literal support
property before weakening to `Peeled`. -/
structure Labeled (q : Ticket) (v : ℋ q.Field) : Prop where
  off : q.mark = false → Ev (v = 0)
  loc (p : ℋ (X 4)) : Ev (p ∈ tsupport v ∩ Ep.work 20) → Ep.PeelZone Ep.bendRadius p
  span (i : Twin.Idx q.j.Idx) (p : ℋ (X 4)) :
    Ep.ClearIn p → ¬Ep.NearAny Ep.bendRadius p →
      WTest.Span p (Ep.PeelWave 1.025 p) (fun x => (v x i : ℂ))

/-- Ledger entry, paid with incidental loss z.
`f` is the contribution on the source side. -/
structure Paid (q : Ticket) (w : Slot) (z : ℝ) (f : ℋ q.Field) (o : ℋ q.Out) : Prop where
  short : q.here.Band q.n q.cap (q.short + z) o.1
  long : q.all.Band q.n q.cap (q.long + z) o.2.1
  slow : q.here.Band q.n slowCut (q.short + z) o.2.2
  early : Ev (tsupport o.1 ⊆ w.mask q false)
  late : Ev (tsupport o.2.1 ⊆ w.mask q false)
  delay : Ev (tsupport o.2.2 ⊆ w.mask q true)
  labeled : Labeled q o.2.1
  error : q.here.Bd (q.tiny + z) (q.bill o - f)

variable {q : Ticket} {w : Slot}

namespace Slot

theorem closed [Cur] (w : Slot) (q : Ticket) (slow : Bool) :
    IsClosed (w.mask q slow) := by
  by_cases h : q.j.rough
  · simp only [mask, h, true_implies]
    rw [Set.ofPred_and]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (by fun_prop))
  · simp only [mask, h, Bool.false_eq_true, false_implies, and_true]
    exact isClosed_le (by fun_prop) continuous_const

theorem timed {slow : Bool} {u : ℋ q.Field} (hτ : Margin w.τ)
    (hu : Ev (tsupport u ⊆ w.mask q slow)) :
    Timed q.j 0.4 w.o w.a u where
  window := hu.mono fun h _ hx => (h hx).1
  past hj := by
    evt [hτ.1, hu] with ht hu
    intro x hx
    exact le_trans (le_add_of_nonneg_right (by split <;> simp [ht.1.le])) ((hu hx).2 hj)

end Slot

omit [Epoch] in
theorem of_mem_sum {E F J : Type} [TopologicalSpace E] [AddCommMonoid F]
    {s : Finset J} {u : J → E → F} {x : E}
    (hx : x ∈ tsupport (∑ j ∈ s, u j)) :
    ∃ j ∈ s, x ∈ tsupport (u j) := by
  contrapose! hx
  exact Finset.sum_induction u (fun v => x ∉ tsupport v)
    (fun v w a b h => (tsupport_add v w h).elim a b)
    (by simp) hx

omit [Epoch] in
theorem maskSum {E F J : Type} [TopologicalSpace E] [AddCommMonoid F]
    {s : ℋ (Finset J)} {u : ℋ (J → E → F)} {m : ℋ (Set E)}
    (h : ∀ j : ℋ J, Ev (j ∈ s) → Ev (tsupport (u j) ⊆ m)) :
    Ev (tsupport (∑ j ∈ s, u j) ⊆ m) := by
  have hall : Ev (∀ j ∈ s, tsupport (u j) ⊆ m) := Ev.forall_imp.mpr h
  evt [hall]
  intro p hp
  obtain ⟨j, hj, hp⟩ := of_mem_sum hp
  exact hall j hj hp

namespace Labeled

variable {v : ℋ q.Field}

theorem away (h : Labeled q v) :
    Ev (tsupport v ∩ Ep.work 20 ⊆ Ep.wedge 20) := by
  change Ev (∀ p, p ∈ _ → _)
  exact Ev.forall_imp.mpr fun p hp => (h.loc p hp).1

theorem zero : Labeled q 0 where
  off _ := Ev.all rfl
  loc _ h := by simp at h
  span _ _ _ _ := WTest.Span.ofReal_null View.Null.zero

theorem peeled (h : Labeled q v) (i) :
    Ep.Peeled Ep.bendRadius (fun y => v y i) where
  span := h.span i
  loc := by
    refine .of_off fun p hp => Ev.not_iff.mpr fun h' => hp.2 (h.loc _ (Ev.and ?_ hp.1))
    exact h'.mono fun he => tsupport_comp_subset (g := fun x : Twin.Idx q.j.Idx → ℝ => x i) rfl v he

theorem sum {J : Type} {s : ℋ (Finset J)} {u : ℋ (J → q.Field)}
    (hc : K.Modt (s.card : ℋ ℝ))
    (h : ∀ j : ℋ J, Ev (j ∈ s) → Labeled q (u j)) :
    Labeled q (∑ j ∈ s, u j) where
  off hmk := by
    have hg : Ev (∀ j ∈ s, u j = 0) :=
      Ev.forall_imp.mpr fun j hj => (h j hj).off hmk
    evt [hg]
    exact Finset.sum_eq_zero hg
  loc p hp := by
    have hg : Ev (∃ j ∈ s, p ∈ tsupport (u j)) :=
      hp.mono fun h' => of_mem_sum h'.1
    obtain ⟨j, hj, hjp⟩ := Ev.exists_and.mp hg
    exact (h j hj).loc _ (hjp.and (hp.mono fun h => h.2))
  span i p hp hσ := by
    simp only [Finset.sum_apply, Complex.ofReal_sum]
    exact WTest.Span.hsum hc fun j hj => (h j hj).span i p hp hσ

end Labeled

namespace Paid

variable {z r : ℝ} {f : ℋ q.Field} {o : ℋ q.Out}

theorem answer (h : Paid q w q.fee f o) (hτ : Margin w.τ) :
    Answer q.j q.γ q.C q.cap (q.c + q.fee) q.mark q.t q.N w.o w.a f o.1 o.2.1 o.2.2 where
  field := by rw [add_right_comm]; exact h.short
  slow := by rw [add_right_comm]; exact h.slow
  long := by rw [add_right_comm]; exact h.long
  timed := Slot.timed hτ h.early
  timedSlow := Slot.timed hτ h.delay
  longTime := Slot.timed hτ h.late
  delay hj := ⟨w.τ, hτ.1.mono (fun h => h.1), hτ.2, h.delay.mono fun h _ hx => (h hx).2 hj⟩
  off := h.labeled.off
  peeled := h.labeled.peeled
  away := h.labeled.away
  equation := h.error.mono (le_of_eq (sub_add_cancel ..))

theorem grow (h : Paid q w z f o) (le : z ≤ r) :
    Paid q w r f o :=
  { h with
    short := h.short.grow (add_le_add (le_refl _) le)
    long := h.long.grow (add_le_add (le_refl _) le)
    slow := h.slow.grow (add_le_add (le_refl _) le)
    error := h.error.mono (add_le_add (le_refl _) le) }

theorem diff (h : Paid q w z f o)
    {g : ℋ q.Field} (d : q.here.Bd (q.tiny+z) (f - g)) :
    Paid q w z g o :=
  { h with
    error := by
      intro p hp
      have := (h.error p hp).add (d p hp)
      simpa only [Pi.sub_apply, sub_add_sub_cancel] using this }

theorem writeoff (d : q.here.Bd (q.tiny+z) f) : Paid q w z f 0 where
  short := View.Band.zero
  long := View.Band.zero
  slow := View.Band.zero
  early := by simp
  late := by simp
  delay := by simp
  labeled := Labeled.zero
  error := by
    intro p hp
    simpa [Ticket.bill] using (d p hp).neg

private theorem zero : Paid q w z 0 0 := writeoff (fun _ _ => Gauge.Dom.zero)

private theorem exact_bill (h : ∀ [Cur], q.bill o = f) :
    q.here.Bd (q.tiny+z) (q.bill o - f) :=
  fun _ _ => Gauge.Dom.zero.congr (Ev.all (by simp [h]))

theorem emitShort
    (h : q.here.Band q.n q.cap (q.short+z) f)
    (ht : Ev (tsupport f ⊆ w.mask q false)) :
    Paid q w z (q.P.act f) (f, 0, 0) :=
  { zero with
    short := h
    early := ht
    error := exact_bill (by simp [Ticket.bill]) }

theorem emitLong
    (h : q.all.Band q.n q.cap (q.long+z) f)
    (ht : Ev (tsupport f ⊆ w.mask q false))
    (hl : Labeled q f) :
    Paid q w z (q.P.act f) (0, f, 0) :=
  { zero with
    long := h
    late := ht
    labeled := hl
    error := exact_bill (by simp [Ticket.bill]) }

theorem emitSlow
    (h : q.here.Band q.n slowCut (q.short+z) f)
    (ht : Ev (tsupport f ⊆ w.mask q true)) :
    Paid q w z f (0, 0, f) :=
  { zero with
    slow := h
    delay := ht
    error := exact_bill (by simp [Ticket.bill]) }

private theorem bandSum {J : Type} {s : ℋ (Finset J)} {u : ℋ (J → q.Field)}
    {d : View K (X 4)} {n : ℕ} {x b : ℝ} (hc : K.Bd r (s.card : ℋ ℝ))
    (h : ∀ j : ℋ J, Ev (j ∈ s) → d.Band n x (b+z) (u j)) :
    d.Band n x (b+(z+r)) (∑ j ∈ s, u j) := by
  rw [← add_assoc]
  simpa only [Finset.sum_fn] using (View.Band.hsum hc h)

theorem smooth (h : Paid q w z f o) (p : ℋ (X 4)) (hp : q.here.has p) :
    Ev (CAt 2 (o.1 + o.2.1) p) := by
  evt [h.short.uc p hp 2 le_top, h.long.uc p trivial 2 le_top] with a b
  exact a.add b

theorem sum {J : Type} {s : ℋ (Finset J)} {g : ℋ (J → q.Field)} {v : ℋ (J → q.Out)}
    (hc : K.Bd r (s.card : ℋ ℝ))
    (h : ∀ j : ℋ J, Ev (j ∈ s) → Paid q w z (g j) (v j)) :
    Paid q w (z+r) (∑ j ∈ s, g j) (∑ j ∈ s, v j) := by
  constructor <;> simp only [Ticket.bill, Prod.fst_sum, Prod.snd_sum]
  · exact bandSum hc fun j hj => (h j hj).short
  · exact bandSum hc fun j hj => (h j hj).long
  · exact bandSum hc fun j hj => (h j hj).slow
  · exact maskSum fun j hj => (h j hj).early
  · exact maskSum fun j hj => (h j hj).late
  · exact maskSum fun j hj => (h j hj).delay
  · exact Labeled.sum ⟨_, hc⟩ fun j hj => (h j hj).labeled
  rw [← add_assoc]
  intro p hp
  refine (View.Bd.hsum (g := fun j => q.bill (v j) - g j) (d := q.here) (b := q.tiny+z)
    hc (fun j hj => (h j hj).error) p hp).congr ?_
  have hs : Ev (∀ j ∈ s, CAt 2 ((v j).1 + (v j).2.1) p) :=
    Ev.forall_imp.mpr fun j hj => (h j hj).smooth p hp
  evt [hs]
  simp only [Ticket.bill, Pi.sub_apply, Pi.add_apply, Finset.sum_apply]
  rw [← Finset.sum_add_distrib, Twin.act_sum _ hs, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]

theorem dsum {J : ℋ Type} [∀ [Cur], Nonempty J] {s : ℋ (Finset J)}
    {g : ℋ (J → q.Field)} {v : ℋ (J → q.Out)}
    (hc : K.Bd r (s.card : ℋ ℝ))
    (h : ∀ j : ℋ J, Ev (j ∈ s) → Paid q w z (g j) (v j)) :
    Paid q w (z+r) (∑ j ∈ s, g j) (∑ j ∈ s, v j) := by
  conv => arg 4; enter [cur]; rw [sum_enumFin]
  conv => arg 5; enter [cur]; rw [sum_enumFin]
  exact sum (by simpa) fun _ hn => h _ (hn.mono enumFin_mem)

theorem congr {g : ℋ q.Field} (h : Paid q w z f o) (e : Ev (f = g)) : Paid q w z g o :=
  { h with error := h.error.congr (e.mono fun e => by rw [e]) }

private theorem replace {v : ℋ q.Out} (h : Paid q w z f o)
    (e' : Ev (o = v)) : Paid q w z f v where
  short := h.short.congr (e'.mono fun e => by rw [e])
  long := h.long.congr (e'.mono fun e => by rw [e])
  slow := h.slow.congr (e'.mono fun e => by rw [e])
  early := by evt [h.early, e'] with a e; rwa [← e]
  late := by evt [h.late, e'] with a e; rwa [← e]
  delay := by evt [h.delay, e'] with a e; rwa [← e]
  labeled := {
    off hmk := by evt [h.labeled.off hmk, e'] with a e; rwa [← e]
    loc p hp := h.labeled.loc _ (by evt [hp, e']; rwa [e'])
    span i p hp hσ :=
      (h.labeled.span i p hp hσ).congr
        (View.Null.zero.congr (e'.mono fun e => by rw [e]; ext; simp))
  }
  error := h.error.congr (e'.mono fun e => by rw [e])

theorem branch {p : ℋ Prop} [∀ [Cur], Decidable p] {v : ℋ q.Out}
    (yes : Ev p → Paid q w z f o) (no : Ev (¬p) → Paid q w z f v) :
    Paid q w z f (if p then o else v) := by
  by_cases hp : Ev p
  · exact (yes hp).replace (hp.mono fun hp => (ite_eq_left hp).symm)
  · rw [← Ev.not_iff] at hp
    exact (no hp).replace (hp.mono fun hp => (ite_eq_right hp).symm)

theorem add {g : ℋ q.Field} {v : ℋ q.Out} (h : Paid q w z f o) (h' : Paid q w z g v) :
    Paid q w z (f+g) (o+v) := by
  suffices Paid q w (z+0) (∑ b : Bool, if b then f else g) (∑ b : Bool, if b then o else v) by
    simpa [Fintype.sum_bool] using this
  refine sum (K.const_bd _) fun _ _ => branch (fun hp => ?_) (fun hp => ?_)
  · exact h.congr (hp.mono fun hp => (ite_eq_left hp).symm)
  · exact h'.congr (hp.mono fun hp => (ite_eq_right hp).symm)

end Paid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path
