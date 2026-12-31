module

public import OAI.NumberTheory.Langlands.Rack.Mark
public import OAI.NumberTheory.Langlands.EN.EntropyGeo

/-!
An isometric shell inside rows of an LMS. Weaker than LiftGeo;
used to mark analytic maps into geo states, at a fixed Jensen test.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN
open Lab

variable {K : LabelKit} {C : Ac} [Tensor C] [Rows C]

structure RackLantern (G : Geo K) (S : LMS C) where
  row : Lab K → Row C
  draw {A} : State G A → S (row A)
  iso {A B} : Gate A B → (row A).Iso (row B)
  zip (A B) : (row A * row B).Iso (row (A.prod B))
  dist_draw {A} (x y : State G A) : dist (draw x) (draw y) = dist x y
  zero (A) : draw (0 : State G A) = 0
  push {A B} (e : Gate A B) (x : State G A) :
    draw (push e x) = S.act (iso e) (draw x)
  tens {A B} (x : State G A) (y : State G B) :
    draw (x ⊗ₑ y) = S.act (zip A B) (S.mul (draw x) (draw y))

variable {G : Geo K} {S : LMS C} {Ω : Type*}

def RackLantern.Bright (r : RackLantern G S) (J : JensenTest Ω) (g : Rack.Gens S Ω)
    {A} (x : Ω → State G A) : Prop :=
  Rack.Mark J S g (fun i => r.draw (x i))

end OAI.NumberTheory.Langlands.EN
