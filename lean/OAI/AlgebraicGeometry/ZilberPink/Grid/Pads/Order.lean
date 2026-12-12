module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Basic

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice Filter

variable [M : World] [Arith M] [BandRules M] [BandLaw M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : Model k a t}
variable {i : Ix}

variable {x y : Roll a t i} {X Y : Orb b i}

instance : PartialOrder (Orb b i) :=
  PartialOrder.lift Orb.band (fun _ _ => Orb.ext)

def height (X : Orb b i) := zoom (t.unit (sLog k)) X.raw.length

def toll (X Y : Orb b i) := zoom (t.unit (sLog k)) (X.raw.D Y.raw)

theorem Sounds.eventually_gap (hx : Sounds x X) (hy : Sounds y Y) :
    ∀ᶠ K in atTop, gap (X.band K) (Y.band K) = zoom (t.unit (sLog k)) (x.D y) := by
  obtain ⟨J,p,_⟩ := approx b.fit hx.viable hy.viable
  filter_upwards [eventually_ge_atTop J] with K hk
  apply le_antisymm
  · rw [(hx.band K).gap (hy.band K)]
    exact zoom_mono b.huge_unit.nonneg (band_D_le b.fit hx.viable hy.viable K)
  · refine (zoom_mono b.huge_unit.nonneg p).trans ?_
    rw [map_add,zoom_small b.huge_unit Limited.one,add_zero,← (hx.band J).gap (hy.band J),
      ← restrict_band hk,← restrict_band hk]
    exact (joint_restrict J).gap_le ..

theorem eventually_toll (X Y : Orb b i) :
    ∀ᶠ K in atTop, gap (X.band K) (Y.band K) = toll X Y :=
  X.sounds.eventually_gap Y.sounds

theorem Sounds.toll_eq (hx : Sounds x X) (hy : Sounds y Y) :
    toll X Y = zoom (t.unit (sLog k)) (x.D y) := by
  obtain ⟨_,p,q⟩ := ((eventually_toll X Y).and (hx.eventually_gap hy)).exists
  exact p.symm.trans q

theorem toll_nonneg (X Y : Orb b i) : 0 ≤ toll X Y := by
  obtain ⟨K,p⟩ := (eventually_toll X Y).exists
  rw [← p]; exact gap_nonneg ..

theorem toll_zero : toll X Y = 0 ↔ X ≤ Y := by
  constructor
  · intro h K
    obtain ⟨J,p,q⟩ := ((eventually_ge_atTop K).and (eventually_toll X Y)).exists
    rw [← restrict_band p,← restrict_band p]
    exact (joint_restrict K).mono (gap_zero.mp (q.trans h))
  · intro h
    obtain ⟨K,p⟩ := (eventually_toll X Y).exists
    exact p.symm.trans (gap_zero.mpr (h K))

theorem toll_self (X : Orb b i) : toll X X = 0 := toll_zero.mpr le_rfl

theorem toll_sub (X Y : Orb b i) : toll X Y - toll Y X = height X - height Y := by
  unfold toll height
  rw [← map_sub,D_sub b.fit X.sounds.viable Y.sounds.viable,map_sub]

theorem Sounds.height_eq (hx : Sounds x X) :
    height X = zoom (t.unit (sLog k)) x.length := by
  rw [height,← sub_eq_zero,← map_sub,← D_sub b.fit X.sounds.viable hx.viable,map_sub,
    ← X.sounds.toll_eq hx,← hx.toll_eq X.sounds,sub_self]

theorem height_strict : StrictMono (height (b:=b) (i:=i)) := by
  intro A B h
  rw [← sub_pos,← toll_sub,toll_zero.mpr h.le,sub_zero]
  exact lt_of_le_of_ne (toll_nonneg ..) (Ne.symm (mt toll_zero.mp h.not_ge))

/-- Criterion for L,H to be inf and sup with the right heights. -/
structure Fits (X Y L H : Orb b i) : Prop where
  low : height L = height X - toll X Y
  high : height H = height Y + toll X Y
  out (Z : Orb b i) : toll L Z + toll H Z ≤ toll X Z + toll Y Z

namespace Fits
variable {L H : Orb b i}

theorem into (p : Fits X Y L H) (Z : Orb b i) :
    toll Z L + toll Z H ≤ toll Z X + toll Z Y := by
  linarith only [p.out Z,p.low,p.high,toll_sub Z X,toll_sub Z Y,toll_sub Z L,toll_sub Z H]

theorem swap (p : Fits X Y L H) : Fits Y X L H where
  low := by rw [p.low]; linarith only [toll_sub X Y]
  high := by rw [p.high]; linarith only [toll_sub X Y]
  out Z := by rw [add_comm (toll Y Z)]; exact p.out Z

theorem sandwich (p : Fits X Y L H) : L ≤ Y ∧ Y ≤ H := by
  rw [← toll_zero, ← toll_zero]
  constructor <;> linarith only [p.out Y,toll_self Y,toll_sub H Y,p.high,toll_nonneg L Y,toll_nonneg Y H]

theorem glb (p : Fits X Y L H) (Z : Orb b i) : Z ≤ L ↔ Z ≤ X ∧ Z ≤ Y := by
  refine ⟨fun h => ⟨h.trans p.swap.sandwich.1,h.trans p.sandwich.1⟩, ?_⟩
  simp only [← toll_zero]
  rintro ⟨a,b⟩
  linarith only [p.into Z,a,b,toll_nonneg Z L,toll_nonneg Z H]

theorem lub (p : Fits X Y L H) (Z : Orb b i) : H ≤ Z ↔ X ≤ Z ∧ Y ≤ Z := by
  refine ⟨fun h => ⟨p.swap.sandwich.2.trans h,p.sandwich.2.trans h⟩, ?_⟩
  simp only [← toll_zero]
  rintro ⟨a,b⟩
  linarith only [p.out Z,a,b,toll_nonneg L Z,toll_nonneg H Z]

end Fits

theorem Sounds.sort (hx : Sounds x X) (hy : Sounds y Y) {L H : Orb b i}
    (l : Sounds (x.low y) L) (h : Sounds (x.high y) H) : Fits X Y L H where
  low := by
    rw [l.height_eq,low_length b.fit hx.viable hy.viable,map_add,map_sub,
      ← hx.toll_eq hy,← hx.toll_eq hx,toll_self,add_zero,hx.height_eq]
  high := by
    rw [h.height_eq,high_length b.fit hx.viable hy.viable,map_sub,map_add,
      ← hx.toll_eq hy,← hx.toll_eq hx,toll_self,sub_zero,hy.height_eq]
  out Z := by
    rw [l.toll_eq Z.sounds,h.toll_eq Z.sounds,hx.toll_eq Z.sounds,hy.toll_eq Z.sounds,
      ← map_add,← map_add]
    exact zoom_mono b.huge_unit.nonneg (sorter b.fit hx.viable hy.viable Z.sounds.viable)

variable [Finite i.E]

instance : Min (Orb b i) :=
  ⟨fun X Y => orb b (low_viable b.fit X.sounds.viable Y.sounds.viable)⟩
instance : Max (Orb b i) :=
  ⟨fun X Y => orb b (high_viable b.fit X.sounds.viable Y.sounds.viable)⟩

theorem fits (X Y : Orb b i) : Fits X Y (X ⊓ Y) (X ⊔ Y) :=
  X.sounds.sort Y.sounds (sound b _) (sound b _)

instance : Lattice (Orb b i) where
  inf := min
  sup := max
  inf_le_left X Y := (fits X Y).swap.sandwich.1
  inf_le_right X Y := (fits X Y).sandwich.1
  le_inf Z X Y zx zy := ((fits X Y).glb Z).mpr ⟨zx,zy⟩
  le_sup_left X Y := (fits X Y).swap.sandwich.2
  le_sup_right X Y := (fits X Y).sandwich.2
  sup_le X Y Z xz yz := ((fits X Y).lub Z).mpr ⟨xz,yz⟩

instance : ValuedOrder (Orb b i) where
  ht := height
  ht_strict := height_strict
  balance X Y := by rw [(fits X Y).low,(fits X Y).high]; ring

theorem gap_eq (X Y : Orb b i) : gap X Y = toll X Y := by
  change height (X ⊔ Y) - height Y = _
  rw [(fits X Y).high,add_sub_cancel_left]

theorem Sounds.sort_pair (hx : Sounds x X) (hy : Sounds y Y) :
    Sounds (x.low y) (X ⊓ Y) ∧ Sounds (x.high y) (X ⊔ Y) := by
  have l := sound b (low_viable b.fit hx.viable hy.viable)
  have h := sound b (high_viable b.fit hx.viable hy.viable)
  have p := hx.sort hy l h
  constructor
  · rw [← eq_of_forall_le_iff (fun Z => (p.glb Z).trans le_inf_iff.symm)]; exact l
  · rw [← eq_of_forall_ge_iff (fun Z => (p.lub Z).trans sup_le_iff.symm)]; exact h

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
