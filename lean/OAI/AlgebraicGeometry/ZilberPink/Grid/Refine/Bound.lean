module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Rule
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Variation
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Inclusion

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

theorem chord : ∀ᵂ M, ∀ [BandRules M] [Side M] {e} {b : Base e} {d} {x y z w : ShortPad e}
    {X Y U V : b.Orb Unit},
    Plays x y → Plays z w →
    x.X y ≤ threshold → w.Y z ≤ threshold →
    b.Sound x X → b.Sound y Y → b.Sound z U → b.Sound w V →
    Segment d X Y → Segment d U V → (X = U ∨ Y = V) →
    ∀ {J : Band}, J.Holds (r e) (d + 8) →
      1 ≤ gap (band J (twice X Y)) (band J (twice U V)) := by
  eventually M =>
  intro _ _ e b d x y z w X Y U V a c plus minus hx hy hz hw s t point J wide
  obtain ⟨K,bd,spot,m⟩ := inset b.huge wide
  obtain ⟨u,v,max,good,p,L,h,tx,tz,ll,lh,price,fu,fv,bill,swap⟩ :=
    ‡peal b.huge_k a c plus minus K
  refine le_trans ?_ (gap_band_mono _ _ (m L p ll lh price))

  have lim := Limited.natCast (M := M) radius
  obtain ⟨twoX,picX⟩ := ‡rep hx hy
  obtain ⟨twoU,picU⟩ := ‡rep hz hw
  have l : CalibrationTest d x y X Y 0 u :=
    ⟨s, ‡rings b.huge lim twoX.viable tx,picX⟩
  have r : CalibrationTest d z w U V 1 v :=
    ⟨t, ‡rings b.huge lim twoU.viable tz,picU⟩
  have high : 1 ≤ zoom (unit e) (wage K u v) :=
    (s.high t point spot).trans_eq ((‡chime l spot bd).gap (‡chime r spot bd))
  have low : zoom (unit e) (cost K (u max) (v max)) ≤ 1 := by
    obtain ⟨_,f,i⟩ := l.exists_sound max
    obtain ⟨_,g,j⟩ := r.exists_sound max
    exact ((i.band K).gap (j.band K)).symm.trans_le (s.low t point f g)
  have hunit : Huge (unit e) := b.good.huge b.huge

  have bill_high : 1 ≤ zoom (unit e) (cost K (u good) (v good)) := by
    have e := zoom_mono hunit.nonneg bill
    rw [two_mul,map_add,map_add,map_add,zoom_small hunit Limited.one] at e
    linarith only [high, low, e]
  have dyadic : 1 ≤ gap (band K (canvas X Y h)) (band K (canvas U V h)) :=
    bill_high.trans_eq ((l.change_rep bd (‡faint b.huge lim fu)).gap
      (r.change_rep bd (‡faint b.huge lim fv))).symm
  have change := zoom_mono hunit.nonneg swap
  rw [map_add,zoom_small hunit (Limited.natCast _),add_zero] at change
  exact dyadic.trans (((picX h).band K).gap ((picU h).band K) |>.trans_le
    (change.trans_eq ((twoX.band L).gap (twoU.band L)).symm))

theorem forks : ∀ᵂ M, ∀ [BandRules M] {e} (b : Base e), b.Forks := by
  eventually M =>
  intro _ e b d p q u v s t
  have : Side M := ‡Side.event
  have plays i j k l : Plays (b.S i j) (b.S k l) :=
    ⟨(b.rep ..).viable, (b.rep ..).viable, ‡beat b .., ‡beat b ..,
      (‡rep (b.rep ..) (b.rep ..)).1.viable⟩
  have th := ‡signs b.cert b.huge_k b.large
  constructor
  all_goals
    intro e; constructor; intro J wide
    have g := ‡chord (plays ..) (plays ..) (th p q).1 (th u v).2
      (b.rep ..) (b.rep ..) (b.rep ..) (b.rep ..) s t (by first | exact .inl e | exact .inr e) wide
    simpa [twice_gap,e] using g

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
