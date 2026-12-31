module

public import OAI.NumberTheory.Langlands.EN.EmbedWorld
public import OAI.NumberTheory.Langlands.EN.PullWorld
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Pool
import OAI.NumberTheory.Langlands.PosReal.Additive

/-!
# Selecting stable pools in all spaces of a world

We can view the resulting world as a sub-world on repetitions at
time one; this makes checking the basic axioms easy. In fact it sits
there at every time, accounting for the similarity.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open EN Lab

variable {K L : LabelKit} {V : Type}

section Solar

variable {R : Grid K L} {G H : Geo L} (P : Pool R G) (Q : Pool R H)

theorem Grid.consistent_solar (S : Solar G H) {A x} (hx : R.Consistent (A := A) x) :
    R.Consistent (fun t => S (x t)) :=
  hx.mono fun d h => by rw [← S.map_tens, ← S.map_push, h]

/-- Stability of specialization (at all times). -/
def Pool.Stable (S : Solar G H) : Prop :=
  ∀ ⦃A x⦄, P.mem (A := A) x → Q.mem (fun t => S (x t))

variable {P Q}

namespace Pool.Stable

variable {S : Solar G H}

theorem mapsTo (h : P.Stable Q S) (A) :
    Set.MapsTo (fun x => S.pull (R.part 1) x) (P.sub.set A) (Q.sub.set A) := by
  rintro z ⟨x,hx,xe⟩
  exact ⟨_, h hx, congrArg S.app xe⟩

def solar (h : P.Stable Q S) : Solar P.geo Q.geo :=
  (S.pull (R.part 1)).sub P.sub Q.sub h.mapsTo

theorem rep_solar (h : P.Stable Q S) (t : Time) {A} (x : State P.geo A) :
    Q.rep (h.solar x) t = S (P.rep x t) :=
  congrFun (Q.rep_eq (h (P.mem_rep x)) (by rw [P.rep_one]; rfl)) t

end Pool.Stable
end Solar

/-- A selection stable under specialization. -/
structure WorldPool (R : Grid K L) (W : World L V) where
  gen : Pool R W.gen
  loc (v) : Pool R (W.loc v)
  stable (v) : gen.Stable (loc v) (W.sun v)

namespace WorldPool

variable {R : Grid K L} {W : World L V} (P : WorldPool R W)

def sub : (W.pull (R.part 1)).Sub where
  gen := P.gen.sub
  loc v := (P.loc v).sub
  sun v := (P.stable v).mapsTo

/-- Selected world. -/
def world : World K V where
  gen := P.gen.geo
  loc v := (P.loc v).geo
  sun v := (P.stable v).solar
  wt := W.wt
  height x := W.height (repeated x.1)

def embed : P.world.Embed (W.pull (R.part 1)) :=
  P.sub.embed

theorem height_rep [WorldLaw W] {A} (x : State P.gen.geo A) (t : Time) :
    W.height (P.gen.rep x t) = (t.val : EReal) * P.world.height x := by
  have h : P.world.height x = W.height (P.gen.rep x 1) := by rw [Pool.rep_one]; rfl
  rw [h]
  apply PosReal.linear_of_additive_ereal _ (fun _ => WorldLaw.height_nonneg _)
  intro s t
  rw [← (P.gen.consistent (P.gen.mem_rep x)).add, WorldLaw.height_push, WorldLaw.height_tens]

end WorldPool
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
