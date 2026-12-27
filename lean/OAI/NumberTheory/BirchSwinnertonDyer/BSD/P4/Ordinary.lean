module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SenseBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.RefinedPole.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Map

/-!
# Inclusion of ordinary leg twists in sensor leg twists
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 P3 SharedCat

abbrev SBase (p : Nat.Primes) (I : Type) := Twist I (RefinedPole p) Seam

variable (p : Nat.Primes) {I J : Type}

namespace SBase

def ofOrd : Twist I Pole Seam →+o SBase p I :=
  Twist.mapHom (ordinary (RefinedPole p)) (.id Seam) (fun _ => rfl)

variable (x y : Twist I Pole Seam)

@[simp] theorem pole_ofOrd (i) : (ofOrd p x).pole i =
    ordinary (RefinedPole p) (x.pole i) := rfl

@[simp] theorem seam_ofOrd : (ofOrd p x).seam = x.seam := rfl

@[simp] theorem ofOrd_rectangle (u : I → Pole) :
    ofOrd p (Twist.rectangle u) =
      Twist.rectangle (fun i => ordinary (RefinedPole p) (u i)) := by simp [ofOrd, Function.comp_def]

@[simp] theorem ofOrd_base (r : Pole) :
    ofOrd (I := I) p (Twist.base r) =
      Twist.base (ordinary (RefinedPole p) r) := by simp [ofOrd]

@[simp] theorem ofOrd_unary (i : I) (u) :
    ofOrd p (Twist.unary i u) = Twist.unary i (ordinary (RefinedPole p) u) := by simp [ofOrd]

@[simp] theorem ofOrd_pair (i j : I) (s) :
    ofOrd p (Twist.pair i j s) = Twist.pair i j s := by simp [ofOrd]

@[simp] theorem ofOrd_extend (f : I ↪ J) :
    ofOrd p (x.extend f) = (ofOrd p x).extend f := by simp [ofOrd]


@[simp] theorem ofOrd_restrict (f : J → I) :
    ofOrd p (x.restrict f) = (ofOrd p x).restrict f := by simp [ofOrd]

@[simp] theorem ofOrd_inflate (r : Pole) (f : I ↪ J) :
    ofOrd p (x.inflate r f) = (ofOrd p x).inflate (ordinary (RefinedPole p) r) f :=
  by simp [ofOrd]

@[simp] theorem ofOrd_boxplus (r : Pole) :
    ofOrd p (x.boxplus r y) =
      (ofOrd p x).boxplus (ordinary (RefinedPole p) r) (ofOrd p y) := by simp [ofOrd]

@[simp] theorem ofOrd_le_ofOrd : ofOrd p x ≤ ofOrd p y ↔ x ≤ y := by
  refine ⟨fun h => ⟨?_,h.2⟩, fun h => (ofOrd p).monotone' h⟩
  exact fun i => (ordinary_le_ordinary _ _ _).mp (h.1 i)

theorem ofOrd_injective : Function.Injective (ofOrd (I := I) p) :=
  fun _ _ h => le_antisymm ((ofOrd_le_ofOrd ..).mp h.le) ((ofOrd_le_ofOrd ..).mp h.ge)

end SBase

namespace STw

open LegTwist

/-- Inclusion of ordinary leg twists. -/
def ofTT : TT I →+o STw p I := mkHom (SBase.ofOrd p) (.id _)

variable (x y : TT I)

@[simp] theorem twist_ofTT : (ofTT p x).twist = SBase.ofOrd p x.twist := rfl

@[simp] theorem leg_ofTT : (ofTT p x).leg = x.leg := rfl

@[simp] theorem ofTT_plain (d : Twist I Pole Seam) :
    ofTT p (plain d) = plain (SBase.ofOrd p d) := rfl

@[simp] theorem ofTT_slice (l : I → Leg) (d : Twist I Pole Seam) :
    ofTT p (slice l d) = slice l (SBase.ofOrd p d) := rfl

@[simp] theorem ofTT_legs (l : I → Leg) :
    ofTT p (legs l) = legs l := LegTwist.ext (by simp) rfl

@[simp] theorem ofTT_oneLeg (i : I) (l : Leg) :
    ofTT p (oneLeg i l) = oneLeg i l := LegTwist.ext (by simp) rfl

@[simp] theorem ofTT_rectangle (u : I → Pole) :
    ofTT p (rectangle u) =
      rectangle (fun i => ordinary (RefinedPole p) (u i)) := LegTwist.ext (by simp) rfl


@[simp] theorem ofTT_base (r : Pole) :
    ofTT (I := I) p (base r) = base (ordinary (RefinedPole p) r) := LegTwist.ext (by simp) rfl

@[simp] theorem ofTT_unary (i : I) (u) :
    ofTT p (unary i u) = unary i (ordinary (RefinedPole p) u) := LegTwist.ext (by simp) rfl

@[simp] theorem ofTT_pair (i j : I) (s) :
    ofTT p (pair i j s) = pair i j s := LegTwist.ext (by simp) rfl

@[simp] theorem ofTT_extend (f : I ↪ J) :
    ofTT p (x.extend f) = (ofTT p x).extend f := LegTwist.ext (by simp) rfl

@[simp] theorem ofTT_restrict (f : J → I) :
    ofTT p (x.restrict f) = (ofTT p x).restrict f := LegTwist.ext (by simp) rfl

@[simp] theorem ofTT_inflate (r : Pole) (f : I ↪ J) :
    ofTT p (x.inflate r f) = (ofTT p x).inflate (ordinary (RefinedPole p) r) f :=
  LegTwist.ext (by simp) rfl

@[simp] theorem ofTT_boxplus (r : Pole) :
    ofTT p (x.boxplus r y) =
      (ofTT p x).boxplus (ordinary (RefinedPole p) r) (ofTT p y) := LegTwist.ext (by simp) rfl

@[simp] theorem ofTT_le_ofTT : ofTT p x ≤ ofTT p y ↔ x ≤ y :=
  and_congr (SBase.ofOrd_le_ofOrd ..) Iff.rfl

theorem ofTT_injective : Function.Injective (ofTT (I := I) p) :=
  fun _ _ h => le_antisymm ((ofTT_le_ofTT ..).mp h.le) ((ofTT_le_ofTT ..).mp h.ge)

end STw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
