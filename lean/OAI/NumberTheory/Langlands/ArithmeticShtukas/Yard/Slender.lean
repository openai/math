module

public import OAI.NumberTheory.Langlands.Echo

/-!
# Narrowing in a fleet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

section

variable (A : Cloud) {w v : Height} (le : v ≤ w) {X Y : A.N}

def slim (le : v ≤ w) (f : Mor (A.W.aperture w X) (A.W.aperture w Y)) :
    Mor (A.W.aperture v X) (A.W.aperture v Y) :=
  A.W.res le (long f)

/-- Downward incidence of cuts. -/
def Drops (le : v ≤ w) (p : Sb (A.W.aperture w X)) (r : Sb (A.W.aperture v X)) :=
  (A.W.down le X).push (A.spread w X p) ≤ A.spread v X r

variable {A} {le}

lemma Drops.sup {p p' : Sb (A.W.aperture w X)} {r r' : Sb (A.W.aperture v X)}
    (h : Drops A le p r) (k : Drops A le p' r') :
    Drops A le (p ⊔ p') (r ⊔ r') := by
  rw [Drops, OrderIso.map_sup, OrderIso.map_sup, Mor.push_sup]
  exact sup_le_sup h k

lemma Drops.range {p : Sb (A.W.aperture w Y)} {r : Sb (A.W.aperture v Y)}
    (h : Drops A le p r) {f : Mor (A.W.aperture w X) (A.W.aperture w Y)}
    (k : f.range ≤ p) : (slim A le f).range ≤ r := by
  apply (A.spread v Y).le_iff_le.mp
  rw [spread_range]
  change (A.W.res le (long f)).range ≤ _
  rw [← (A.W.down_epic le X).range_seq, A.W.down_res, Mor.range_seq, ← spread_range]
  exact ((A.W.down le Y).push_mono ((A.spread w Y).monotone k)).trans h

variable (A le) [QLinear A.C]

lemma slim_eye (f : A.armor.B.Arr X Y) :
    slim A le ((A.armor.eye w).map f) = (A.armor.eye v).map f :=
  A.W.res_coeff le f

lemma drops_ker (f : A.armor.B.Arr X Y) :
    Drops A le ((A.armor.eye w).map f).ker ((A.armor.eye v).map f).ker := by
  rw [← slim_eye A le f]
  unfold Drops
  erw [spread_ker, spread_ker]
  let g := long ((A.armor.eye w).map f)
  change _ ≤ (A.W.res le g).ker
  rintro _ ⟨x,h,rfl⟩
  erw [Mor.mem_ker, ← Mor.seq_apply, A.W.down_res, Mor.seq_apply, Mor.mem_ker.mp h]
  simp

lemma drops_low {r : Graded A.armor.B.N PIT.Grade} (c : Coat r) (X g) :
    Drops A le (c.plate (A.armor.eye w) X g).q.lo (c.plate (A.armor.eye v) X g).q.lo := by
  unfold Coat.plate Negative
  dsimp only
  rw [Coat.chart_lo,Coat.chart_lo]
  exact drops_ker A le (A.armor.B.F.map (X ◁ₐ c.π.app g))

end

namespace Boat

variable (q : Boat)

structure Slender : Prop where
  rise {w v} (le : v ≤ w) (X Y f) :
    slim q.e le (q.rise w X Y f) = q.rise v X Y f
  ship {w v} (le : v ≤ w) (X : q.N) (p : q.Bags w X) (r : q.Bags v X) :
    (∀ i, Drops q.a le (p i) (r i)) →
      Drops q.e le (q.ship w X p) (q.ship v X r)

variable {w v : Height} {X Y : q.N}

lemma drops_wash (le : v ≤ w) {p r} (h : Drops q.d le p r) :
    Drops q.e le (q.wash w X p) (q.wash v X r) := by
  change Drops q.e le (q.ep.tintWash w X p) (q.ep.tintWash v X r)
  unfold Drops
  erw [Spree.spread_tintWash, Spree.spread_tintWash]
  exact q.ep.inc_down le h

variable {q} {u : q.HE w X Y}

lemma SeesD.slim {f} (h : q.SeesD w f u) (le : v ≤ w) :
    q.SeesD v f (slim q.e le u) := by
  rw [← h.eq]
  refine ⟨Dye.ok.res h.ok le, spot_eq _ ?_⟩
  have r := (q.rel w h.ok).res le
  erw [q.d.W.res_coeff] at r
  exact r

lemma SeesA.slim {f} (h : q.SeesA w f u) (s : q.Slender) (le : v ≤ w) :
    q.SeesA v f (slim q.e le u) :=
  ⟨h.eq ▸ (s.rise le X Y f).symm⟩

end Boat

namespace Fleet

variable (q : Fleet)
variable {w v : Height} {X Y : q.N} {g : PIT.Grade}

lemma dropsJ (s : q.Slender) (le : v ≤ w) (X g) :
    Drops q.e le (q.J w X g) (q.J v X g) :=
  (q.drops_wash le (drops_low q.d le q.CD X g)).sup
    (s.ship le _ _ _ fun i => drops_low q.a le (q.CA i) (q.each X i) g)

def slimmer (le : v ≤ w) (c : q.ECar w g X Y) : q.ECar v g X Y :=
  .mk (slim q.e le c.arr)

omit [Wires.ExtensionKit] in
private lemma slim_sub {A : Cloud} (le : v ≤ w) {X Y : A.N}
    (f g : Mor (A.W.aperture w X) (A.W.aperture w Y)) :
    slim A le (f + -g) = slim A le f + - slim A le g := by
  have h (f g : Mor (A.W.aperture w X) (A.W.aperture w Y)) :
      slim A le (f + g) = slim A le f + slim A le g :=
    A.W.res_add le (long f) (long g)
  rw [h, eq_add_neg_iff_add_eq, add_assoc, ← h, neg_add_cancel]
  have h0 : slim A le (0 : Mor (A.W.aperture w X) (A.W.aperture w Y)) = 0 :=
    A.W.res_zero le X Y
  rw [h0, add_zero]

lemma near_slim (s : q.Slender) (le : v ≤ w) {c d : q.ECar w g X Y}
    (h : q.Near w c d) : q.Near v (q.slimmer le c) (q.slimmer le d) := by
  apply Graded.Veil.near_iff.mpr
  have k := (q.dropsJ s le Y g).range (Graded.Veil.near_iff.mp h)
  erw [slim_sub] at k
  exact k

variable {q}
variable {f : q.DCar g X Y} {i : q.ACar g X Y} {c : q.ECar w g X Y}

lemma LiftD.slim (h : q.LiftD w f c) (le : v ≤ w) :
    q.LiftD v f (q.slimmer le c) := by
  obtain ⟨_,r,s⟩ := h
  exact ⟨_,r,s.sees.slim le⟩

lemma LiftA.slim (h : q.LiftA w i c) (s : q.Slender) (le : v ≤ w) :
    q.LiftA v i (q.slimmer le c) := by
  obtain ⟨_,r,k⟩ := h
  exact ⟨_,r,k.sees.slim s le⟩

lemma Echo.slim (h : q.Echo w f i) (s : q.Slender) (le : v ≤ w) :
    q.Echo v f i := by
  obtain ⟨_,_,r,a,n⟩ := h
  exact ⟨_,_,r.slim le,a.slim s le,q.near_slim s le n⟩

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
