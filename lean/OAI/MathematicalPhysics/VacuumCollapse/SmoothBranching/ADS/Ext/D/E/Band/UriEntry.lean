module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.UriTerrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Reserve

/-!
# Optical progress

F.D9: encoding the entry and induction hypotheses of the optical
step process.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Microwave T.Glide
variable [Request] [Design] [Forecast]

namespace Step

/-! ## Dates and the draw -/

section
variable {m : Menu} {d D : Date m}

theorem later_val (k : later d = some D) : D.val = d.val + 1 := by
  unfold later at k
  split at k
  · rw [← Option.some.inj k]
  · cases k

theorem dated_last (k : later d = none) : d.val = Rung.steps m := by
  refine (date_le d).eq_or_lt.resolve_right ?_
  intro lt
  rw [later, dite_eq_left lt] at k
  cases k

end

variable [Zoom]
variable {b : Book} {a : Atlas b} {d D : Date b.page} {p : KV 4}
variable (h : Shelter a) (today : 0 < d.val)

theorem end_next (k : later d = some D) : endline a d = bonus a D.val := by
  have l := date_le D
  rw [later_val k] at l ⊢
  rw [endline, ite_eq_right (Nat.ne_of_lt l)]

include today

theorem noon_eq : noon d = wage d := ite_eq_right today.ne'

theorem lot_eq : lot a d = wedge a d := by
  rw [lot, pegline, gate, ite_eq_right today.ne', ite_eq_right today.ne']

include h

theorem crest_draw :
    Gap b (crest a d) (stripeAt a d (-0.15)) := by
  rw [crest, pegline, ite_eq_right today.ne']
  exact h.line_gap d (by norm_num : (-0.13:ℝ) < 2) (by norm_num)

theorem core_draw (k : Core a d p) : draw a d p := by
  refine ⟨k.lo.trans_left ?_, k.hi.trans_right (crest_draw h today).lt.le, (k.scope h).ap⟩
  unfold trimLine
  split
  · rw [base, ite_eq_right (Nat.ne_of_lt ‹_›)]
    exact (h.line_gap d (by norm_num : (1.04:ℝ) < 2) (by norm_num)).lt.le
  · exact (h.tip_base d).lt.le

omit today

theorem floor_trimLine (d : Date b.page) : Gap b (floor b) (trimLine a d) := by
  unfold trimLine
  split
  · exact h.floor_day (offset_lt d (by norm_num))
  · exact floor_tip b

theorem draw_scope (k : draw a d p) : Scope a (floor b) p := by
  refine ⟨k.2.2, k.1.trans_left (floor_trimLine h d).lt.le, k.2.1.trans_right ?_⟩
  refine h.depth_anti.antitone ?_
  rw [← map_one K.real, ← map_neg]
  exact K.real_strictMono.monotone (le_sub_iff_add_le.mpr
    (le_trans (by norm_num) (Nat.cast_nonneg _)))

theorem tip_draw (last : d.val = Rung.steps b.page)
    (k : Scope a (tip b) p) :
    Scope a (endline a d) p ∨ draw a d p := by
  rcases le_total (endline a d) (p 2) with q|q
  · exact .inl ⟨k.ap, .of_le q, k.hi⟩
  · right
    rw [draw, trimLine, ite_eq_right (not_lt.mpr last.ge)]
    exact ⟨k.lo, .of_le (q.trans (h.endline_ahead d (by norm_num : (-0.15:ℝ) < 0.95)).lt.le), k.ap⟩

end Step

/-! ## Progress -/

variable [Zoom] [E.Size] [Socket]

namespace Step

variable {b : Book} (z : Slip) (o : Office b) (s : Flame o.a) (Y₀ : Page b)

/-- Optical price secured on the indicated region.
The reference will be the starting plate. -/
def Saved (Y : Page b) (q : ℝ) (c : K) : Prop :=
  ∀ v p, Scope o.a c p → Price q ((beam o .full Y - beam o .full Y₀) v p)

/-- Progress at dawn heading into a positive step.
`A` is the incumbent optical request (priced, supported short of
the new target). `Fresh` records the corresponding launch seeds. -/
structure Progress (d : Date b.page) (Y : Page b) (A : AXJet b.page) : Prop where
  valid : Valid o z Y₀ (Age.dawn d.val) Y
  moving : OnBeat b Y
  real : Whole b Y
  within : Within {x | Age.Admit b d.val x} (Y-Y₀)
  saved : Saved o Y₀ Y (9.62 * z.year.P 2) (bonus o.a d.val)
  ready : A.Ready o.a d d.val
  price : Price (b.pay d.val (Rung.order + 0.293)) A
  short {p v} : A v p ≠ 0 → Fuzzy (short o.a d.val) (p 2)
  fresh : Fresh o s d Y A

/-- What we need to begin the positive steps. -/
structure Entry (Y : Page b) (A : AXJet b.page) : Prop
    extends Progress z o s Y₀ (peg b.page) Y A where
  extra : Price (b.f * b.page.v 233.51) (Y-Y₀)

end Step

/-! ## Combining commands -/

variable {b : Book} {o : Office b} {e : Age} {X Y : Page b}

omit [Socket] in
theorem OnBeat.add (h : OnBeat b X) (k : OnBeat b Y) : OnBeat b (X+Y) :=
  ⟨fun _ _ _ e => Rotate.AdditiveMatch.add (h.1 e) (k.1 e),
    fun _ _ _ e => Rotate.AdditiveMatch.add (h.2 e) (k.2 e)⟩

omit [Socket] in
theorem Whole.add (h : Whole b X) (k : Whole b Y) : Whole b (X+Y) := by
  constructor
  · intro a x m n
    change star (X.1 a x m n + Y.1 a x m n) = _
    rw [star_add, h.1, k.1]
    rfl
  · intro a z m n
    change star (X.2 a z m n + Y.2 a z m n) = _
    rw [star_add, h.2, k.2]
    rfl

omit [Socket] in
theorem Clean.add {s s'} (h : Clean o s) (k : Clean o s') : Clean o (s+s') :=
  fun a => (h a).add (k a)

theorem Command.add (h : Command o e X) (k : Command o e Y)
    {t} (g : Forge o e t) : Command o e (X+Y) where
  met := g.met_add h.met k.met
  symm a x := (h.symm a x).add (k.symm a x)
  wave := g.wave_add h.wave k.wave
  price := h.price.add k.price

/-! ## Enlarging the hearth -/

theorem Legal.enlarge {e'} (h : Legal o e Y) (le : (o.hearth e).space ≤ (o.hearth e').space) :
    Legal o e' Y where
  met i j := le _ (h.met i j)
  symm := h.symm
  price := h.price
  wave := ⟨fun i j => le _ (h.wave.has i j), h.wave.mean, h.wave.sliced⟩
  cash := h.cash

theorem Valid.enlarge {e' z} (h : Valid o z X e Y)
    (le : (o.hearth e).space ≤ (o.hearth e').space) :
    Valid o z X e' Y :=
  { h with toLegal := h.toLegal.enlarge le }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
