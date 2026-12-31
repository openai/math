module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Foil
public import OAI.NumberTheory.Langlands.Ac.Quiver.Presentation
public import OAI.NumberTheory.Langlands.BUP.UltraHom
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Replating a diagram

Given convergence of rank profiles, make the limit heart and diagram (in
a foil). The key intermediate construction is an additive functor
on the raw quiver tests; the diagrams of interest are its restrictions
and the ranks can all be read with the *same* functor.
-/

@[expose] public section

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open _root_.CategoryTheory DG LatticeModifications Filter Topology

/-- Input for replating. -/
structure Replate {I : Type} (U : UFrame I) (Q : Ac.Quiver.{0}) where
  H : I → Heart
  A (i) : Mint (H i)
  good (i) : (A i).Good 1
  Y (i) : Q.cat (H i).C
  limits (t : Q.Test) : ∃ l, Tendsto (fun i => Q.ranks (Y i) t) U.f (𝓝 l)

namespace Replate

variable {I : Type} {U : UFrame I} {Q : Ac.Quiver.{0}}
  (b : Replate U Q)

abbrev M (i) := (b.A i).metal

abbrev L := Metal.bup U b.M

abbrev E := Metal.pack U b.M

lemma mg (i) : (b.M i).Good := (b.good i).metal

abbrev w (i) := Q.walk (b.Y i)

def face (i) (X : Q.free) : (b.M i).heart :=
  (b.A i).lift (b.w i X)

lemma bulk (X : Q.free) :
    b.L.Bulk (fun i => (b.face i X).1) := by
  obtain ⟨m,h⟩ := b.limits ⟨X,X,aid X⟩
  apply pack_bulk b.M (fun i => b.face i X) (m := m)
  refine h.congr (fun i => ?_)
  change (len (b.H i).C).rk ((b.w i).map (aid X)) =
    (b.A i).metal.price.mass ((b.A i).lift (b.w i X)).val
  rw [(b.w i).map_aid, Length.rk_aid, (b.good i).mass, one_mul]

def raw (X : Q.free) : b.L.pre.Obj :=
  ⟨_,b.bulk X⟩

variable {X Y Z : Q.free}

def piece (i) (f : Mor X Y) : (b.face i X).val ⟶ (b.face i Y).val :=
  (b.A i).up.map ((b.w i).map f)

def rawMap (f : Mor X Y) : b.raw X ⟶ b.raw Y :=
  b.L.hom (fun i => b.piece i f)

lemma eval_rawMap (f : Mor X Y) (i) :
    (b.L.eval i).h.map (b.rawMap f) = b.piece i f :=
  b.L.eval_hom _ i

lemma raw_aid (X) : b.rawMap (aid X) = 𝟙 _ := by
  apply b.L.pre_hom_ext
  intro i
  rw [CategoryTheory.Functor.map_id, eval_rawMap]
  unfold piece
  rw [AF.map_aid]
  exact (b.A i).up.map_id _

open scoped Ac

lemma raw_seq (f : Mor X Y) (g : Mor Y Z) :
    b.rawMap (f ≫ₐ g) = b.rawMap f ≫ b.rawMap g := by
  apply b.L.pre_hom_ext
  intro i
  rw [CategoryTheory.Functor.map_comp, eval_rawMap, eval_rawMap, eval_rawMap]
  unfold piece
  rw [AF.map_seq]
  exact (b.A i).up.map_comp _ _

lemma raw_add (f g : Mor X Y) :
    b.rawMap (f + g) = b.rawMap f + b.rawMap g := by
  apply b.L.pre_hom_ext
  intro i
  rw [CategoryTheory.Functor.map_add, eval_rawMap, eval_rawMap, eval_rawMap]
  unfold piece
  rw [AF.map_add]
  exact (b.A i).up.map_add

variable [U.CI] [BUP.Law]

lemma eg : b.E.Good := Metal.pack_good b.mg

def hearth := boardHeart b.eg

def issued : AF Q.free b.hearth.C where
  obj X := ⟨_,pack_heart b.M b.mg (b.raw X) (fun i => (b.face i X).2)⟩
  map f := .heart (b.L.q.h.map (b.rawMap f))
  map_aid _ := by rw [raw_aid, CategoryTheory.Functor.map_id]; rfl
  map_seq _ _ := by rw [raw_seq, CategoryTheory.Functor.map_comp]; rfl
  map_add _ _ := by rw [raw_add, CategoryTheory.Functor.map_add]; rfl

def issue : Q.cat b.hearth.C := Q.stroke b.issued

lemma issue_limit (t : Q.Test) :
    Tendsto (fun i => Q.ranks (b.Y i) t) U.f (𝓝 (Q.ranks b.issue t)) := by
  have d : IsoA b.issue (Q.stroke b.issued) := .refl _
  rw [Q.ranks_eq d, foil_weight (H := b.hearth) (foil_good b.eg)]
  refine (pack_weight b.M (b.rawMap t.a)).congr fun i => ?_
  rw [b.eval_rawMap]
  exact (foil_weight (b.good i) ((b.w i).map t.a)).symm

end Replate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
