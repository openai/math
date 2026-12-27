module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Copies

/-!
# Lifting linear equations after tensoring with a spectator
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat

variable {R : Realization} [R.World]
variable {α β I J K : Type} {v : Budget α} {w : Budget β}
variable {B : α → AxBlock ℝ I} {Z : α → AxBlock ℝ J} {U : α → AxBlock ℝ K}

variable (R v B) in
/-- A visible object with rig. -/
structure Token where
  obj : Seen R v B
  rig : Rig (saw R v B) obj
  represented : rig.Represented

namespace Token

@[instance_reducible]
def pull (x : Token R v B) (r : β → α) (le : (v.comp r).Le w) :
    Token R w (fun i => B (r i)) where
  obj := (Seen.pull w r).obj x.obj
  rig := x.rig.pull r le
  represented := x.represented.pull r le

@[instance_reducible]
def grow (x : Token R v B) (sub : ∀ i, (B i).s ⊆ (U i).s) : Token R v U where
  obj := (Seen.grow id sub).obj x.obj
  rig := x.rig.push (growSquare id (.refl v) sub)
  represented := x.represented.push _

@[instance_reducible]
def tensor (x : Token R v B) (h : ∀ i, Forked (Z i).s (B i).s (U i).s)
    (H : Token R v Z) : Token R v U where
  obj := (Seen.tensor h).obj H.obj x.obj
  rig := H.rig.times h x.rig
  represented := H.represented.tensor _ x.represented

variable (R v B) in
@[instance_reducible]
def unit : Token R v B where
  obj := Seen.unit R v B
  rig := Rig.unit R v B
  represented := Rig.unit_represented

def Twin (x y : Token R v B) : Prop := ∃ e, x.rig.LIso y.rig e

lemma Twin.symm {x y : Token R v B} (h : x.Twin y) : y.Twin x :=
  ⟨_,h.choose_spec.symm⟩

/-- Sensor density 1/k; lifts an inclusion in the unit object. -/
structure Win (x : Token R v B) (k : ℕ) : Prop where
  retract : ∃ f, x.rig.LSM (Rig.unit R v B) f
  copies (s : Sonde R v B) : Nonempty ((⨁ fun _ : Fin k => x.obj s) ≅ vunit _)

/-- x is a retract of l ⊕ r. -/
def Split (x l r : Token R v B) : Prop :=
  ∃ f g h i, x.rig.Lift l.rig f ∧ l.rig.Lift x.rig g ∧ x.rig.Lift r.rig h ∧
    r.rig.Lift x.rig i ∧ f ≫ g + h ≫ i = 𝟙 x.obj

end Token

variable (R v B) in
/-- A linear lifting problem: find f lifting and satisfying a ≫ f ≫ b = d.
No assumption that the coefficients lift.

The intended applications are lifting a splitting of an epi/mono in the sensor
product, or lifting a visible arrow between represented objects. -/
structure Query where
  A : Token R v B
  X : Token R v B
  Y : Token R v B
  D : Token R v B
  a : A.obj ⟶ X.obj
  b : Y.obj ⟶ D.obj
  d : A.obj ⟶ D.obj

namespace Query

variable (q : Query R v B)

def Approx (e : α → ℝ) : Prop :=
  ∃ f, q.X.rig.Lift q.Y.rig f ∧ ∀ s : Sonde R v B,
    s.sense.len.rk ((q.d - q.a ≫ f ≫ q.b) s) ≤ ENNReal.ofReal (e s.i)

@[instance_reducible]
def pull (r : β → α) (le : (v.comp r).Le w) : Query R w (fun i => B (r i)) where
  A := q.A.pull r le
  X := q.X.pull r le
  Y := q.Y.pull r le
  D := q.D.pull r le
  a := (Seen.pull w r).map q.a
  b := (Seen.pull w r).map q.b
  d := (Seen.pull w r).map q.d

@[instance_reducible]
def grow (sub : ∀ i, (B i).s ⊆ (U i).s) : Query R v U where
  A := q.A.grow sub
  X := q.X.grow sub
  Y := q.Y.grow sub
  D := q.D.grow sub
  a := (Seen.grow id sub).map q.a
  b := (Seen.grow id sub).map q.b
  d := (Seen.grow id sub).map q.d

@[instance_reducible]
def tensor (h : ∀ i, Forked (Z i).s (B i).s (U i).s)
    (H : Token R v Z) : Query R v U where
  A := q.A.tensor h H
  X := q.X.tensor h H
  Y := q.Y.tensor h H
  D := q.D.tensor h H
  a := (Seen.tensor h).map (𝟙 H.obj) q.a
  b := (Seen.tensor h).map (𝟙 H.obj) q.b
  d := (Seen.tensor h).map (𝟙 H.obj) q.d

end Query

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
