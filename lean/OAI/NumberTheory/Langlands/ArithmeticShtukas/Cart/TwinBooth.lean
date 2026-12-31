module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.CutDoor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sparse

/-!
# Shared login

Pair a bare lobby with a paid lobby for the same horizontal
graph. Login has fixed shape on the vertical graph. For movements
given by a walk on horizontal graphs, the gate condition need only
inspect the walk shared between bare and paid.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications PIT DG Wall Lab Teller Tyrol _root_.CategoryTheory

variable {R : Roster} {S : Wall.Shape R} {σ : Type} {Q : Counter S σ}
    {D E : Type} [AddCommGroup D] [AddCommGroup E]

structure Login (Q : Counter S σ) (D E : Type) [AddCommGroup D] [AddCommGroup E] where
  idle : Heading D σ
  color : Heading E Q.ι
  bill : Q.E →+ E
  key : (relief idle.eff).Map (relief color.eff)

variable {I J : Type}

-- We specify by two prototypes, overriding heading and second hedge.
structure TwinBooth (_k : Login Q D E) (M : Machine I) where
  plain : Lobby M D σ
  bright : Lobby M E Q.ι

namespace TwinBooth

variable {k : Login Q D E} {M : Machine I} {N : Machine J} (X : TwinBooth k M)

abbrev bare : Lobby M D σ :=
  { X.plain with edict := { X.plain.edict with head := k.idle } }

abbrev paid : Lobby M E Q.ι :=
  { X.bright with edict := { X.bright.edict with head := k.color }, hedge := X.plain.hedge }

abbrev hedge := X.plain.hedge

variable [Finite σ]

abbrev withGrove (G : Grove M) : Booth Q where
  A := X.bare.issue G
  desk := ⟨X.paid.issue G,k.bill⟩
  login := (Graph.Map.id _).box k.key

abbrev both := X.withGrove X.hedge.grove

abbrev sparseDoor : CutDoor X.both where
  left := X.bare.cut
  right := X.paid.cut
  key := (Graph.Map.id _).box k.key
  square :=
    (Graph.Map.box_comp (.id _) k.key X.paid.cut.graph (.id _)).trans
      (Graph.Map.box_comp X.bare.cut.graph (.id _) (.id _) k.key).symm

variable {X} {Y : TwinBooth k N}
  [CanvasLaw] [CastLaw] [Chord.PlayLaw]

-- Avoid expanding stage-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

lemma gate {G H n m} (x : (X.withGrove G).Valid n) (y : (Y.withGrove H).Valid m)
    {w : Walk G.graph H.graph}
    {f} (p : Full (X.withGrove G).scene (Y.withGrove H).scene (w.box (.id _)) f)
    {g} (q : Full (X.withGrove G).desk.scene (Y.withGrove H).desk.scene (w.box (.id _)) g) :
    (X.withGrove G).Gate (Y.withGrove H) f := by
  refine horn_gate x y p q ?_ ⟨w,.id _,rfl,fun _ _ => rfl⟩
  change (w.box (.id _)).post ((Graph.Map.id _).box k.key) =
    (w.box (.id _)).pre ((Graph.Map.id _).box k.key)
  rw [Walk.box_pre,Walk.box_post,Walk.post_id]
  rfl

variable {n m : ℕ} {A B : Venue (orthant σ)}

abbrev stall (X : TwinBooth k M) (a : X.both.bare.C ⟶ A.C) : Stall Q A :=
  ⟨X.both,a⟩

variable (x : X.both.Valid n) (y : Y.both.Valid m)
include x y

lemma spoke {a b} {f : A.C ⟶ B.C}
    {u : X.hedge.grove.graph.Map Y.hedge.grove.graph}
    {h} (p : Direct X.both.scene Y.both.scene (u.box (.id _)) h)
    {g} (q : Direct X.both.desk.scene Y.both.desk.scene (u.box (.id _)) g)
    (e : a ≫ f = h ≫ b) :
    (X.stall (A := A) a).Spoke (Y.stall (A := B) b) f := by
  refine .inl ⟨_,gate x y (w := .strict u) ?_ (g := g) ?_, e⟩
  · rw [Walk.box_strict]; exact strict_iff.mpr p
  · rw [Walk.box_strict]; exact strict_iff.mpr q

lemma sparseSpoke {a} {f : A.C ⟶ Y.both.bare.C}
    {w : Walk (sparse X.hedge).graph Y.hedge.grove.graph}
    (p : Push X.both.scene Y.both.scene X.bare.widen (w.box (.id _)) (a ≫ f))
    {g} (q : Push X.both.desk.scene Y.both.desk.scene X.paid.widen (w.box (.id _)) g)
    (basic : X.hedge.Basic) :
    (X.stall (A := A) a).Spoke Y.both.stall f := by
  let c := X.sparseDoor
  refine .inr ⟨_,_,c.ramp ≫ a ≫ f, ⟨_,c.valid x⟩,
    c.isIso x (Lobby.dense (X := X.bare) x.polished.toProduction basic), c.gate x, ?_,
    (Category.comp_id _).symm⟩
  exact gate (X := X) (G := sparse _) (c.valid x) y (p.pre (c.direct x) rfl)
    (q.pre (c.right.direct x.on_.polished.toProduction) rfl)

end TwinBooth
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
