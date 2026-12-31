module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Surface
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Post

/-!
# Movements lighted on a surface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open LatticeModifications Clearance Stereo Supply Latitude Mountain

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  (b : Spark g) (ι : Bool)

open Emission

variable {L : Ac.{0}} [Tensor L]
  (G : GGov g L)
  {I J : Type} {U : UFrame I} {V : UFrame J}


/-- Faces visible during the campaign. -/
structure Visible (f : Face) : Prop where
  ne : f.Nonempty
  sub : f ⊆ b.union

lemma visible : Visible b (side b ι).face :=
  ⟨(side b ι).nonempty, sub_union b ι⟩

lemma visible_union : Visible b b.union := ⟨union_ne b, le_rfl⟩

lemma visible_xy : Visible b (xy b ι).face := by rw [xy_union]; exact visible_union b

/-- Dawn for these parameters. -/
abbrev Lit (U : UFrame I) {x : Years L (G.script.theme I)} (p : x.Buttons) :=
  x.Dawn U p (sequence g) (patch b G) b.union

variable {b G} {x : Years L (G.script.theme I)} {p : x.Buttons} {f : Face}
  (h : Lit b G U p)
include h

lemma Lit.ground (v : Visible b f) :
    x.Ground (⊤ : TempoBand U) p (sequence g) (patch b G) f b.union :=
  ⟨h.sunrise _, v.ne, v.sub⟩

lemma Here.age {d m} (s : Here b G (U := U) d m) (v : Visible b f) :
    x.Age U p (sequence g) d f m :=
  Mountain.age (h.ground v) s

lemma Stem.grown {i : Node G U} (s : Stem b G i) (v : Visible b f) :
    x.Grown U p (sequence g) f i.data :=
  (Here.age h s v).grown

lemma Rise.incl {d m e n} (s : Rise b G (U := U) d m e n) (v : Visible b f) :
    x.Incl U p (sequence g) f m n 1 :=
  Mountain.incl (h.ground v) s


lemma Lit.valid [Theme.GrowLaw] : (floor b G U).Valid :=
  Mountain.Route.valid (Mountain.can (h.sunrise ⊤))

omit h in
lemma Here.covers {d m} (s : Here b G (U := U) d m) (v : Visible b f) :
    d.Covers f :=
  Mountain.covers v.sub (β := ⊤) (P := patch b G) s.toLayout

variable [Serre.Available.{0}]
variable {y : Years L (G.script.theme J)} {q : y.Buttons}
  {r : U.Branch V} {k : Shift x r y}

lemma Here.air {d m} (s : Here b G (U := U) d m)
    (h' : Lit b G V q) (ig : k.Ignited p q)
    (go : k.Goes (patch b G) (patch b G) b.union (fun _ => 1))
    (ℓ : k.Links m (fun j => m (r.base j))) (v : Visible b f) :
    k.Air p q (sequence g) f m (fun j => m (r.base j)) 1 := by
  have e := s.play r.playback
  exact ⟨ig, (s.age h v).grown, (e.age h' v).grown, ℓ,
    go.rate s.under e.under (s.valid.sync_play r.playback) s.ok e.ok v.ne (Here.covers s v)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
