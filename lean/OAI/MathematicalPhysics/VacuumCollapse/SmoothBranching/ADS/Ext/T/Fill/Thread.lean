module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.PatchCabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Roster
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCoat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Programs in the private calibration

Through taper changes we can keep exactly the same ink. This file is the
common code for staffing the several portfolios. The programmed fields
have global probe regularity (`Sharp`) which in particular means they
can be used in families of portfolios while
being entirely unchanged in a taper dialling comparison.

Though some portfolios are much bigger than others they are staffed
exactly the same: actual roster entries correspond both ways. Thus
pairing, prices, and periods are automatic in all of them.

Cleanliness only needs transfer between the two endpoints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

set_option autoImplicit false

@[expose] public section
noncomputable section

open D D.Studio D.Studio.Roster ZoomCalc Ward Patch Silo
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Block]

abbrev Thread (b : Roster) := Sky → b.Slot → K4 → KC

namespace Thread
open scoped XPay

def fee (y : Year) (drive : Bool) : ℝ :=
  if drive then 36 * y.p 3 else 13 * y.p 3

structure Neat (c : Site) {b : Roster} (f : Thread b) : Prop where
  paired (a s x) : conj (f a s x) = f a s.flip x
  sharp (s) : c.Sharp (fun a => f a s)
  price (a s) : Price (fee b.y s.batch.1) (f a s)
  period (a s i) : Lattice c.mz i → ∀ x, f a s (i.pos x) = f a s x

variable {b : Roster} {f : Thread b}

omit [Block] in
private theorem fee_coat (y : Year) (drive : Bool) : Coat.fee y ≤ fee y drive := by
  cases drive <;> dsimp [Coat.fee, fee, Year.p] <;> xpay y.pos []

theorem tie {c : Site} (h : Neat c f) {a a' : Sky}
    (he : Lamp.hue a = Lamp.hue a') : f a = f a' :=
  funext fun s => funext fun x => (h.sharp s).tie he x

variable {c : Site}

theorem ready (h : Neat c f) (hy : Patch.width ≤ b.y.x)
    (a i tiled) : Coat.Ready b.staff b.y tiled (fun _ => b.ink (f a) i) where
  lifts l e σ := by
    rw [ink_lane]
    unfold Roster.field
    split
    · exact (h.sharp _).wide.lifts.comp
        ((LiftsOn.const a).pair LiftsOn.id.snd.snd) (fun _ _ => trivial)
    · exact LiftsOn.const _
  hol l e σ p := by
    rw [ink_lane]
    unfold Roster.field
    split
    · refine ((h.sharp _).wide.hol (a, p.2.2)).comp ((Hol.const a).pair Hol.id.snd.snd) ?_
      have w : Patch.width ≤ Coat.width b.y := hy.trans (by xpay b.y.pos [])
      intro z hz
      exact high_prod_iff.mpr ⟨by change High _ (a-a); rw [sub_self]; exact .zero,
        (High.snd hz.2).mono w⟩
    · exact Hol.const _
  price _ l e σ p := by
    rw [ink_lane]
    unfold Roster.field
    split
    · exact ((h.price a _).mono (fee_coat _ _)).apply _
    · exact Price.zero
  «conj» _ l e σ p := by
    rw [ink_lane, ink_lane]
    unfold Roster.field
    split
    · exact h.paired _ _ _
    · exact star_zero _
  periodic _ _ _ _ _ _ _ _ := by rw [ink_lane]
  flat _ _ _ _ _ _ _ _ := by rw [ink_lane]

theorem moves (h : Neat c f) (a i) {p} (hp : Lattice c.mz p) :
    Coat.Moves b.staff (b.ink (f a) i) (b.ink (f a) i) p.pos := by
  intro l e σ z x
  rw [ink_lane]
  unfold Roster.field
  split
  · exact h.period _ _ _ hp _
  · rfl

theorem lane_blank (f : Thread b) (a i) (l : b.staff.Lane)
    (hl : ¬b.enabled i (b.staff.batch l)) : b.ink (f a) i l = 0 :=
  funext fun _ => funext fun _ => ink_off _ hl _ _

theorem blank (f : Thread b) (a i)
    (h : ∀ k, ¬b.enabled i k) : b.ink (f a) i = 0 := by
  funext l
  by_cases hl : l < b.staff.lanes
  · exact lane_blank f a i ⟨l,hl⟩ (h _)
  · exact funext fun _ => funext fun _ => b.ink_out _ hl _ _ _

/-! ## Enlarging the portfolio

At common ask (or just common actual staffing) we may reuse the
thread. -/

variable (b) (j : Finset Year.Cell)

abbrev enlarge := { b with cells := j }

def Fits := ∀ i k, (enlarge b j).enabled i k ↔ b.enabled i k

variable {b j}

def original (hj : Fits b j) (s : (enlarge b j).Slot) : b.Slot :=
  ⟨s.cell,s.lane,s.wing,s.neg,((hj _ _).mp s.enabled).1,s.yes⟩

def fill (hj : Fits b j) (f : Thread b) : Thread (enlarge b j) :=
  fun a s => f a (original hj s)

theorem Neat.fill (h : Neat c f) (hj : Fits b j) : Neat c (fill hj f) where
  paired a s := h.paired a (original hj s)
  sharp s := h.sharp (original hj s)
  price a s := h.price a (original hj s)
  period a s := h.period a (original hj s)

theorem ink_fill (hj : Fits b j) (f : Thread b) (a) :
    (enlarge b j).ink (fill hj f a) = b.ink (f a) := by
  funext i l e σ z
  by_cases hl : l < b.staff.lanes
  · let l' : b.staff.Lane := ⟨l,hl⟩
    rw [ink_lane (enlarge b j) _ _ l', ink_lane _ _ _ l']
    by_cases he : b.enabled i (b.staff.batch l')
    · rw [Roster.field, dite_eq_left ((hj _ _).mpr he), Roster.field, dite_eq_left he]
      rfl
    · rw [field_off _ ((hj _ _).not.mpr he), field_off _ he]
  · rw [ink_out (enlarge b j) _ hl, ink_out _ _ hl]

/-! ## Cleanliness -/

abbrev Owner := Year.Cell → Bool → Wing K

def Dry (o : Owner) (f : b.Slot → K4 → KC) : Prop :=
  ∀ s : b.Slot, s.stamp ∈ b.drive →
    let w := o s.cell s.wing
    ∀ p, 0.5 ≤ w.shine p.1 → 0.45 ≤ w.canvas p →
      difZ (fun p' => f s (w.chart.pos p')) p (0,1) = 0

def Trim (w w' : Wing K) : Prop :=
  ∀ p, 0.5 ≤ w'.shine p.1 → 0.45 ≤ w'.canvas p →
    0.5 ≤ w.shine p.1 ∧ 0.45 ≤ w.canvas p ∧ w'.chart.pos = w.chart.pos

theorem Dry.fill {o} {a} (h : Dry o (f a)) (hj : Fits b j) (o' : Owner)
    (ht : ∀ i, i ∈ b.cells → ∀ e, Trim (o i e) (o' i e)) :
    Dry o' (fill hj f a) := by
  intro s hs _ p hp hp'
  let t := original hj s
  have h' : t.stamp ∈ b.drive := t.stamp_drive_iff.mpr (s.stamp_drive_iff.mp hs)
  obtain ⟨h₁, h₂, hpos⟩ := ht s.cell t.mem s.wing p hp hp'
  change difZ (fun p' => f a t ((o' s.cell s.wing).chart.pos p')) _ _ = _
  rw [hpos]
  exact h t h' p h₁ h₂

theorem Dry.silent {o : Owner} {g : b.Slot → K4 → KC} (h : Dry o g)
    (i e z q) :
    let w := o i e
    0.5 ≤ w.shine q.1 → 0.45 ≤ w.canvas q →
    ∀ l : b.staff.Lane, b.staff.solo l = true → ∀ σ,
      difZ (fun t => b.ink g i l e σ (z, w.chart.pos (q.1,t))) q.2 1 = 0 := by
  intro w hs hc l hl σ
  rw [ink_lane]
  unfold Roster.field
  split
  next he =>
    let s : b.Slot := ⟨i,l,e,σ,he.1,he.2⟩
    refine Eq.trans ?_ (h s (s.stamp_drive_iff.mpr hl) q hs hc)
    refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
    have hp : (q.1, q.2 + t • (1 : K)) = q + t • ((0,1) : DSL.Coord K) :=
      Prod.ext (by simp) rfl
    rw [hp]
  next => exact difZ_const _ _ _

end Thread

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill
