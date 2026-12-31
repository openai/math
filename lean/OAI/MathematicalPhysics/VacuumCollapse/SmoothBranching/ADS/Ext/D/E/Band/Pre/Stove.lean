module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Ear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Arrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Burner transactions

ADS `dann`, F.D10. A pool of burner transactions (cut plus stars), and
the estimate due from their pricing. `Fire` accounts for them
cohort-by-cohort, independent of how they were purchased. The burner
uses bids on Day Zero and on Day One (prepaying for optics); on
later dates it doesn't need to bid at all, but the unmarked players
are still present.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Aurora Engine.Kiln Engine.Microwave

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-- Pool of transactions: cut (`none`) and stars. -/
abbrev Stove (a : Atlas b) := Option (Date b.page) → Batch a

/-- Rate in the current volume. -/
abbrev rate (b : Book) (r : ℚ) : ℝ := b.f * b.page.v r

/-- Price for unmarked parts. For later cohorts we need only charge
the Day One leaf. This lets us use a uniform floor. -/
def twig (b : Book) : Option (Date b.page) → ℝ
  | none => b.cutLeaf
  | some d => b.flameLeaf (min d.val 1)

/-- Price for marked part. So, a full transaction pays
`fee b` up to the cost of fees for setting the players. -/
abbrev bud (b : Book) (d : Option (Date b.page)) : ℝ :=
  fee b - (Rung.order - 1 : ℝ) * twig b d - rate b 220

/-- The depth tent for these estimates. -/
def tent (b : Book) : Set (KV 4) :=
  {X | Fuzzy |b.ann.level X| (2 * b.dial.Hdiam)}

section Prices
variable (b) (d : Option (Date b.page))

theorem twig_range :
    rate b 233.5 ≤ twig b d ∧ twig b d ≤ b.cutLeaf := by
  have h₀ : rate b 233.5 ≤ b.cutLeaf := by
    change _ ≤ rate b 233.6
    eprice [b.yr.pos]
  cases d with
  | none => exact ⟨h₀, le_rfl⟩
  | some d =>
    rw [twig]
    by_cases e : d.val = 0
    · rw [e]
      exact ⟨h₀, le_rfl⟩
    rw [min_eq_right (by omega)]
    change rate b 233.5 ≤ b.leaf 1 ∧ b.leaf 1 ≤ rate b 233.6
    unfold Book.leaf Book.pay Book.bill
    rw [Rung.fee_succ, Rung.fee_zero]
    eprice [b.yr.pos]

theorem bud_big : 0.99 * fee b ≤ bud b d := by
  have hm : 0 ≤ (Rung.order - 1 : ℝ) := by eprice []
  unfold bud
  have hi := mul_le_mul_of_nonneg_left (twig_range b d).2 hm
  change _ ≤ _ * rate b 233.6 at hi
  apply le_trans _ (sub_le_sub (sub_le_sub_left hi _) le_rfl)
  eprice [b.yr.pos]

theorem twig_flame (d : Date b.page) : twig b (some d) ≤ b.flameLeaf d.val := by
  rw [twig]
  rcases le_total d.val 1 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    rw [Book.flameLeaf, Book.flameLeaf, ite_eq_right (by decide), ite_eq_right (by omega)]
    unfold Book.leaf Book.pay Book.bill
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((Rung.fee_strictMono _).monotone h) (by eprice [b.yr.pos]))
      (by positivity)

theorem age_valid : age.Valid b := Age.cut_valid b (by constructor <;> norm_num)

end Prices

variable [E.Size] [Socket] (o : Office b)

/-- Launches and initial account. -/
structure Fire (F : Stove o.a) : Prop where
  good (d) : (F d).Good o.toJar age
  cut : (F none).Cut
  star (d) : (F (some d)).Night d
  hollow (d) : (F (some d)).Hollow d
  self (d) : (F d).Self
  unmark (d i) : i ≠ dims.mark → Price (twig b d) (F d i)
  mark (d) : Price (bud b d) (F d dims.mark)

/-- Wave side of the bare fuel. -/
def pile (F : Stove o.a) := ∑ d, ∑ i, o.seed (F d i)

/-- Estimate for hard and optical readers. -/
structure Report (F : Stove o.a) (q : ℝ) (u : Output (Fin (G.dim b.page))) : Prop where
  hard (g) : CartInt g → g.hard ≠ 0 → ∀ a,
    Price q (Clock.mode (u.F a) (enc 0 g 0) -
      Clock.mode (((F none).fac o).F a) (enc 0 g 0))
  bill (v p) : Walk b p →
    Price q (feeZ b (arrow b u.J) v p - ∑ d, feeZ b ((F (some d)).bid o 0 0) v p)

/-- Comparison metrics: axial in the tent. -/
structure Flat (g : Air → MF) : Prop where
  met : (o.hearth age).Met g
  symm (a X) : (g a X).IsSymm
  price : Price (rate b 224.8) (g - o.oracle.venue)
  flowing : b.Flowing g
  axis (a t) : Set.EqOn (g (a + Pi.single 1 t)) (g a) (tent b)

abbrev flash (b : Book) := fee b + rate b 222

abbrev warmth (b : Book) := fee b + rate b 221

/-- Estimate for the bare solve at an axial comparison metric. -/
structure Light (F : Stove o.a) (u : Output (Fin (G.dim b.page))) : Prop
    extends Report o F (flash b) u where
  eff (a t) : ∀ X ∈ tent b, Price (flash b) ((u.eff (a + Pi.single 1 t) - u.eff a) X)

/-- Estimate for any transactions and axial metric. -/
structure AtDawn : Prop where
  keeps (F) : Fire o F → (o.hearth age).Wave (pile o F) ∧ Price (rate b 233.39) (pile o F)
  estimate (F g) : Fire o F → Flat o g → Light o F (o.rig.solve .wall .bare (g, pile o F))

variable {o}

omit [Socket] in
theorem Fire.price {F} (h : Fire o F) (d i) : Price (rate b 233.5) (F d i) := by
  by_cases h' : i = dims.mark
  · subst i
    exact (h.mark d).mono (le_trans (by eprice [b.yr.pos]) (bud_big b d))
  exact (h.unmark d i h').mono (twig_range b d).1

/-- Availability of the bare estimate in every honest year. -/
class Fore [Charter] : Prop where
  dawn [Zoom] {i z o} : Office.Honest i z o → AtDawn o

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre
