module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GRatesFares
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast

/-!
# Canonical scopes

ADS `dann`: Warm and Active probes reduce to a single scope each as
soon as we're as shallow as the base of the passage.

Accordingly in both cases the widths we test in the passage itself
are fixed globally. We have to be mindful of testing long Chords
higher up — that's where the rest of the scopes enter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealLinear

open ZoomCalc Geo T.Glide
open scoped ZoomCalc.Fast

variable [Request] [Design] [Forecast] [Zoom]
variable {y : Slip} {b : Ann K}

def cool (y : Slip) : Scope :=
  scope y (warmGauge y (capRate y + extra y)) {p | p 2 ∈ field y}

def windy (y : Slip) : Scope := dayScope y (activeTime y) (slackFee y)

structure Crowned (y : Slip) (b : Ann K) (u : Set Scope) (c : Scope) : Prop where
  mem : c ∈ u
  uniq {s} : s ∈ u → ∀ x ∈ patch b s, Price (2 * capRate y) (b.level x) → s = c
  trip {s A x} : s ∈ u → Trip b s A x →
    (∃ t ∈ delta, Price (2 * capRate y) (b.level (x t))) → s = c

private theorem crown (m : Climate y b) {u c}
    (p : ∀ {s}, s ∈ u → Plan y b s) (hc : c ∈ u)
    (h : ∀ s ∈ u, ∀ q ∈ s.zone, Wx.kappa y (q 2) = 2 * capRate y → s = c) :
    Crowned y b u c := by
  have uniq s (hs : s ∈ u) x (k : x ∈ patch b s) (hp : Price (2 * capRate y) (b.level x)) :
      s = c := by
    obtain ⟨q,n,rfl⟩ := k
    rw [Door.level_chart m.regular ((p hs).band n)] at hp
    exact h s hs q n (kappa_of_price y hp)
  exact ⟨hc, fun hs => uniq _ hs,
    fun hs w ⟨_,ht,k⟩ => uniq _ hs _ (((p hs).visits w).patch ht) k⟩

theorem cool_eq (y : Slip) :
    cool y = warmScope y Set.univ (capRate y + extra y) := by
  unfold cool warmScope
  refine congrArg _ (Set.ext fun p => ?_)
  exact ⟨fun h => ⟨⟨h,trivial⟩,(warmRate_bounds y _).2⟩, fun n => n.1.1⟩

theorem Climate.cool [Fares] (m : Climate y b) : Crowned y b (warm y) (cool y) := by
  rw [cool_eq]
  have e : 0.78 * baseRate y ≤ capRate y + extra y := by rlinear [spacing y]
  apply crown m m.plan_warm ⟨_,⟨e,le_max_right ..⟩,rfl⟩
  rintro _ ⟨a,⟨_,n⟩,rfl⟩ q h k
  have g : Wx.kappa y (q 2) / 2 + extra y ≤ a := (le_max_right ..).trans h.2
  exact congrArg _ ((n.trans (max_le e le_rfl)).antisymm (by rlinear [g,k]))

theorem last_scope (y) : scopeFee y (Band.last y.page) = capRate y := by
  rw [capRate_eq, scopeFee, Band.scope_last]

theorem windy_eq (y) (down) :
    windy y = activeScope y down (Band.last y.page) := by
  unfold windy dayScope activeScope
  refine congrArg₂ (scope y) ?_ (Set.ext fun q => ⟨fun h => ⟨h,?_⟩, fun h => h.1⟩)
  · unfold dayGauge activeGauge
    rw [mul_add, Band.scope_last]
    rfl
  · intro i k
    rw [Band.scope_last] at k
    exact (i.scale_bounds.2.ne k).elim

theorem Ladder.windy [Camera] {p : Band y.page → Picture}
    {a : ∀ i, (p i).Album} {r}
    (l : Ladder y b a r) (m : Climate y b) :
    Crowned y b (active y (down y a r)) (windy y) := by
  rw [windy_eq y (down y a r)]
  apply crown m l.plan ⟨_,rfl⟩
  rintro _ ⟨i,rfl⟩ q h k
  have g : Wx.kappa y (q 2) ≤ 2 * scopeFee y i :=
    (l.kappa h).trans_eq (mul_assoc ..)
  exact congrArg _ ((Fin.le_last i).antisymm
    ((scope_strict y).le_iff_le.mp ((last_scope y).le.trans (by rlinear [g,k]))))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx
