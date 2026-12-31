module

public import OAI.NumberTheory.Langlands.Fock.Pool
public import OAI.NumberTheory.Langlands.Fock.Ticket
public import OAI.NumberTheory.Langlands.Fock.Token

import OAI.NumberTheory.Langlands.BiAF.BiPre

/-!
# Tickets in a bounded ultraproduct

For constant coefficient input.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

namespace Token

variable {C D : Ac.{0}} {q : AF C D}

lemma roof (h : q.RF) {x y X Y} (i : Token q x X) (j : Token q y Y) (F : Mor X Y) :
    ∃ z, ∃ k : Token q z X, ∃ s f, k.Maps i (aid X) s ∧ k.Maps j F f := by
  obtain ⟨z,s,f,e,t⟩ := h.roof (i.via.inv ≫ₐ F ≫ₐ j.via.hom)
  refine ⟨z,⟨i.via.trans e.iso.symm⟩,s,f,?_,?_⟩
  · change aid X ≫ₐ _ = (i.via.hom ≫ₐ e.iso.inv) ≫ₐ e.iso.hom
    simp
  · change _ = (i.via.hom ≫ₐ e.iso.inv) ≫ₐ q.map f
    rw [← t]
    change F ≫ₐ j.via.hom = _ ≫ₐ e.iso.hom ≫ₐ _
    simp

end Token

namespace Pool

variable {I : Type} {C R : TriCat.{0}}

set_option backward.isDefEq.respectTransparency.types false in
structure Tag (v : Pool I C R) (X : R.ac) (x : I → C.ac) where
  bulk : v.bulk x
  token : Token (q v) ⟨x,bulk⟩ X

variable {v : Pool I C R} {X Y : R.ac} {x y : I → C.ac}

abbrev Tag.obj (i : Tag v X x) : pre v := ⟨x,i.bulk⟩

@[instance_reducible]
def ticket (v : Pool I C R) : Ticket I (C.ac) (R.ac) where
  tag := Tag v
  Ar i j F f := ∃ a : Mor i.obj j.obj,
    i.token.Maps j.token F a ∧ ∀ k, (spot v k).map a = f k

def Tag.plain (X : pre v) :
    Tag v (q v X) (fun k => spot v k X) :=
  ⟨X.2,Token.plain _ _⟩

namespace Valid

variable (h : Valid v)

def arrow {X Y : pre v} (f : ∀ i, Mor (spot v i X) (spot v i Y)) : Mor X Y :=
  (h.full f).choose

lemma projects {X Y : pre v} (f : ∀ i, Mor (spot v i X) (spot v i Y)) (i : I) :
    (spot v i).map (h.arrow f) = f i :=
  (h.full f).choose_spec i

def iso {X Y : pre v} (e : ∀ i, IsoA (spot v i X) (spot v i Y)) : IsoA X Y where
  hom := h.arrow (fun i => (e i).hom)
  inv := h.arrow (fun i => (e i).inv)
  hom_inv := h.ext (by intro i; rw [AF.map_seq, projects, projects, AF.map_aid, IsoA.hom_inv])
  inv_hom := h.ext (by intro i; rw [AF.map_seq, projects, projects, AF.map_aid, IsoA.inv_hom])

include h in
lemma law : (ticket v).Law where
  tagged X := by
    obtain ⟨a,⟨e⟩⟩ := h.quotient.ess X
    exact ⟨fun k => spot v k a, ⟨⟨a.2,⟨e.symm⟩⟩⟩⟩
  id i := ⟨aid _, i.token.id, fun k => (spot v k).map_aid _⟩
  ext t u e := by
    obtain ⟨a,s,m⟩ := t
    obtain ⟨b,r,n⟩ := u
    exact s.ext r (h.ext (fun k => (m k).trans ((e k).trans (n k).symm)))
  seq t u := by
    obtain ⟨a,s,m⟩ := t
    obtain ⟨b,r,n⟩ := u
    exact ⟨_,s.seq r,fun k => ((spot v k).map_seq a b).trans (congrArg₂ Mor.seq (m k) (n k))⟩
  iso i j f := by
    obtain ⟨E,t⟩ := i.token.exists_lift j.token (h.iso f)
    exact ⟨E,_,t,h.projects _⟩
  roof i j F := by
    obtain ⟨z,l,s,f,t,u⟩ := Token.roof h.quotient.toRF i.token j.token F
    exact ⟨fun k => spot v k z,⟨z.2,l⟩,
      fun k => (spot v k).map s,fun k => (spot v k).map f,
      ⟨s,t,fun _ => rfl⟩,f,u,fun _ => rfl⟩

end Valid

variable {D S E T : TriCat.{0}}

namespace Valid

section
variable (h : v.Valid) (F : I → AF D.ac C.ac)
    (b : ∀ X, v.bulk (fun i => F i X))

@[instance_reducible]
def lift : AF D.ac v.pre where
  obj X := ⟨_,b X⟩
  map f := h.arrow (fun i => (F i).map f)
  map_aid X := h.ext (fun i => by
    erw [AF.map_aid, projects]; exact (F i).map_aid X)
  map_seq f g := h.ext (fun i => by
    erw [AF.map_seq, projects, projects, projects]; exact (F i).map_seq f g)
  map_add f g := h.ext (fun i => by
    erw [AF.map_add, projects, projects, projects]; exact (F i).map_add f g)

lemma lift_map {X Y} (f : Mor X Y) (i) :
    (v.spot i).map ((h.lift F b).map f) = (F i).map f :=
  h.projects _ i

end

/-- Test exactness after evaluations. -/
lemma eval_tri (h : v.Valid) (G : AF D.ac v.pre)
    (t : ∀ i, (G.seq (v.spot i)).Tri) : G.Tri :=
  fun _ _ _ f g d =>
    (h.tri (G.map (D.packMor f)) (G.map (D.packMor g))).mpr fun i => t i d

lemma spot_tri (h : v.Valid) (i) : (v.spot i).Tri :=
  fun _ _ _ f g d => (h.tri (v.preTri.packMor f) (v.preTri.packMor g)).mp d i

lemma lift_tri (h : v.Valid) (F : I → AF D.ac C.ac)
    (t : ∀ i, (F i).Tri) (b : ∀ X, v.bulk (fun i => F i X)) :
    (h.lift F b).Tri := by
  apply h.eval_tri
  intro i
  have e : (h.lift F b).seq (v.spot i) = F i := by
    unfold AF.seq
    -- ignore proof fields
    conv => rhs; rw [show F i = { F i with } from rfl]
    congr 1
    funext X Y f
    exact h.lift_map F b f i
  exact e.symm ▸ t i

section
variable (h : v.Valid) (F : I → BiAF D.ac E.ac C.ac)
    (b : ∀ X Y, v.bulk (fun i => F i X Y))

@[instance_reducible]
def lift₂ : BiAF D.ac E.ac v.pre where
  obj X Y := ⟨_,b X Y⟩
  map f g := h.arrow (fun i => (F i).map f g)
  map_aid X Y := h.ext (fun i => by
    erw [AF.map_aid, projects]; exact (F i).map_aid X Y)
  map_seq f f' g g' := h.ext (fun i => by
    erw [AF.map_seq, projects, projects, projects]; exact (F i).map_seq f f' g g')
  add_map f f' g := h.ext (fun i => by
    erw [AF.map_add, projects, projects, projects]; exact (F i).add_map f f' g)
  map_add f g g' := h.ext (fun i => by
    erw [AF.map_add, projects, projects, projects]; exact (F i).map_add f g g')

lemma lift₂_map {X X' Y Y'} (f : Mor X X') (g : Mor Y Y') (i) :
    (v.spot i).map ((h.lift₂ F b).map f g) = (F i).map f g :=
  h.projects _ i

lemma lift₂_tri (t : ∀ i, (F i).Tri) : (h.lift₂ F b).Tri where
  left X := h.lift_tri (fun i => (F i).left X) (fun i => (t i).left X) (b X)
  right Y := h.lift_tri (fun i => (F i).right Y) (fun i => (t i).right Y) (fun X => b X Y)

end
end Valid

lemma Valid.diagonal (h : v.Valid) (b : ∀ x, v.bulk (fun _ => x)) :
    ∃ D : AF C.ac R.ac, D.Tri ∧
    ∃ p : ∀ x, v.ticket.tag (D x) (fun _ => x),
      ∀ {x y} (f : Mor x y), v.ticket.Ar (p x) (p y) (D.map f) (fun _ => f) := by
  let F := h.lift (fun _ => .id C.ac) b
  have t : F.Tri := h.lift_tri _ (fun _ _ _ _ _ _ d => d) _
  exact ⟨F.seq v.q, t.seq h.quotient.tri, fun x => Tag.plain (F x),
    fun f => ⟨F.map f,Token.basic _ _,h.lift_map _ b f⟩⟩

variable {w : Pool I D S} {u : Pool I E T}

lemma Valid.desc (h : v.Valid) (g : w.Valid)
    (F : AF C.ac D.ac) (t : F.Tri)
    (b : ∀ x : v.pre, w.bulk (fun i => F (v.spot i x)))
    (n : ∀ x : v.pre, v.q.Null x → w.q.Null ⟨_,b x⟩) :
    ∃ G : AF R.ac S.ac, G.Tri ∧ Nonempty (v.ticket.Un w.ticket F G) := by
  let m := g.lift (fun i => (v.spot i).seq F) b
  have mt : m.Tri := g.lift_tri _ (fun i => (h.spot_tri i).seq t) _
  obtain ⟨G,⟨e⟩,tg⟩ := h.quotient.desc (mt.seq g.quotient.tri) n
  let put {X x} (i : v.ticket.tag X x) : w.ticket.tag (G X) (fun k => F (x k)) :=
    ⟨b i.obj,⟨(G.iso i.token.via).trans (e.app i.obj)⟩⟩
  refine ⟨G,tg,⟨put,?_⟩⟩
  rintro X X' x x' i i' A f ⟨a,U,z⟩
  refine ⟨m.map a, ?_, fun k =>
    (g.lift_map _ b a k).trans (congrArg F.map (z k))⟩
  change G.map A ≫ₐ G.map i'.token.via.hom ≫ₐ (e.app i'.obj).hom =
    (G.map i.token.via.hom ≫ₐ (e.app i.obj).hom) ≫ₐ w.q.map (m.map a)
  rw [← Mor.seq_assoc, ← G.map_seq, U, G.map_seq, Mor.seq_assoc, Mor.seq_assoc]
  exact congrArg _ (e.natural a)

lemma Valid.desc₂ (h : v.Valid) (g : w.Valid) (d : u.Valid)
    (F : BiAF C.ac D.ac E.ac) (t : F.Tri)
    (b : ∀ (x : v.pre) (y : w.pre), u.bulk (fun i => F (v.spot i x) (w.spot i y)))
    (n : ∀ (x : v.pre) (y : w.pre), v.q.Null x ∨ w.q.Null y → u.q.Null ⟨_,b x y⟩) :
    ∃ G : BiAF R.ac S.ac T.ac, G.Tri ∧ Nonempty (v.ticket.Bi w.ticket u.ticket F G) := by
  let m := d.lift₂ (fun i => F.pre (v.spot i) (w.spot i)) b
  have mt : m.Tri := by
    apply d.lift₂_tri
    intro i
    constructor
    · intro x
      rw [BiAF.pre_left]
      exact (g.spot_tri i).seq (t.left _)
    · intro y
      rw [BiAF.pre_right]
      exact (h.spot_tri i).seq (t.right _)
  have pt : (m.post u.q).Tri :=
    ⟨fun x => (mt.left x).seq d.quotient.tri,
      fun y => (mt.right y).seq d.quotient.tri⟩
  obtain ⟨G,⟨e⟩,tg⟩ := h.quotient.desc₂ g.quotient pt n
  let put {X Y x y} (i : v.ticket.tag X x) (j : w.ticket.tag Y y) :
      u.ticket.tag (G X Y) (fun k => F (x k) (y k)) :=
    ⟨b i.obj j.obj, Token.prod e i.token j.token⟩
  refine ⟨G,tg,⟨put,?_⟩⟩
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨a,U,z⟩ ⟨a',U',z'⟩
  exact ⟨m.map a a', U.prod e U', fun k =>
    (d.lift₂_map _ b a a' k).trans (congrArg₂ F.map (z k) (z' k))⟩

end Pool
end OAI.NumberTheory.Langlands.Fock
