module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Greenery
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Picture.Crop
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Push

/-!
# Uniform cropping through greenery

A small interface: what it means that any crop resolved by green
representations does give a dense crop in a whole family of scenes,
with tickets expressed uniformly back on the crop. Specializations
to retaining inclusions, peeling guard and clips.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory DG Cart LatticeModifications PIT Wedge

-- Avoid expensive unfolding of diagram endpoints.
set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {L : Lab ι} {G H : Graph}
variable {I : Type*}

/-- Scene with specified seed graph. -/
structure Poster (L : Lab ι) (G : Graph) where
  house : L.Venue
  eval : G.Rep house.C.Obj

abbrev Poster.ofScene (A : Scene L) : Poster L A.seed := ⟨A.house, A.eval⟩
abbrev Poster.scene (x : Poster L G) : Scene L := ⟨x.house, G, x.eval⟩
abbrev Poster.pic (x : Poster L G) : Picture G :=
  ⟨(center x.scene).C, gens x.scene⟩

/-- Crop dense individually, recovering tickets uniformly. -/
structure JointCrop (X : I → Poster L G) (u : H.Map G) : Prop where
  dense (i) : (X i).scene.Dense .direct u
  crops : Picture.Crops (fun i => (X i).pic) u

namespace JointCrop

variable {X : I → Poster L G} {u : H.Map G}

lemma pre (h : JointCrop X u) {J : Type*} (p : J → I) : JointCrop (X ∘ p) u where
  dense j := h.dense (p j)
  crops a := (h.crops a).imp (fun _ b j => b (p j))

variable (Y : I → Poster L H) {f : ∀ i, (Y i).pic.C ⟶ (X i).pic.C}

lemma inverse (h : JointCrop X u) [∀ i, IsIso (f i)]
    (k : ∀ i, Direct (Y i).scene (X i).scene u (f i)) :
    Picture.Pass (fun i => (X i).pic) (fun i => (Y i).pic) (fun i => inv (f i)) :=
  h.crops.pass_inverse (fun i => (k i).gen)

end JointCrop

section Varietal

variable {J D : Type} {M : Machine J} [AddCommGroup D]
variable {eff : D → Prop}

/-- Solver-friendly family. Tested against green reps in any small
preadditive category. The `peel` and `g` knobs allow us to also work
through a narrower guard than the target. -/
structure Varietal (T : Hedge M) (peel : Prop) (g : Guard M)
    (X : I → Poster L (T.grove.seeds eff)) : Prop where
  basic : T.Basic
  soil : T.Soil
  trim (i) : Trim (X i).scene
  joint {G : Graph} {u : G.Map (T.grove.seeds eff)}
    (test : ∀ {C : Type} [Category.{0} C] [Preadditive C] {Z : (T.grove.seeds eff).Rep C},
      T.grove.Greenery Z peel g → Z.Resolves u) : JointCrop X u

namespace Varietal

lemma retains {T : Hedge M} {R : M.Revision} {S : Hedge (M.revise R)}
    {X : I → Poster L (S.grove.seeds eff)}
    (h : Varietal S False S.guard X) (j : T.Includes S) (r : T.Retains S)
    (role : Supply.HasRole T.st.U T.roles) :
    JointCrop X (j.graph.box (.id _)) :=
  h.joint (fun green => (j.refuge r role green).resolves)

lemma peel {T : Hedge M} {g : Guard M} {X : I → Poster L (T.grove.seeds eff)}
    (h : Varietal T True g X) (ok : g.Healthy T.st.U) (k : g.Narrower T.guard T.st.U) :
    JointCrop X ((Hedge.widen k).box (.id _)) :=
  h.joint (fun green =>
    Graph.Rep.resolves_box green.quiet (green.strips ok k).widen_resolves)

variable {K : Type} {row : K → Type} {U : UFrame K} {p : ∀ k, row k → J} {c : Clippings U M p}
variable {X : I → Poster L (c.flat.grove.seeds eff)}

lemma clip (h : Varietal c.flat False c.flat.guard X) (v : c.Valid) (s : c.Slack) :
    JointCrop X (c.erase.box (.id _)) :=
  h.joint (fun green => (v.refuge s green).resolves)

lemma ice (h : Varietal c.flat False c.flat.guard X) (v : c.Valid) (s : c.Slack) :
    JointCrop X (c.eraseIce.box (.id _)) :=
  h.joint (fun green => (v.refugeIce s green).resolves)

end Varietal
end Varietal

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
