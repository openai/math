module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.EllPointBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Pieces
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Atom

/-!
# Actual elliptic point model

Input `Theta k` for now; will specialize to the square of `theta`,
the origin line. Other inputs purely law statements, not data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG Space ED

variable [Curve] {k : Type} [Field k] [Algebra K0 k] {R S T : CommAlgCat.{0} k}

variable (k) in
/-- The line to be used as twice-origin. -/
class Theta where
  line : QC.Line (Ek k)

def L2 (k) [Field k] [Algebra K0 k] [Theta k] : QC.Line (Ek k) := Theta.line

variable (k) [Theta k]

class Valid : Prop where
  proper : Proper (toPt (Ek k))
  reduced : Reduced (Ek k)
  irreducible : IrreducibleSpace (Ek k).Pt
  ample : Ample (L2 k)
  generated : (L2 k).sheaf.Generated
  basis : Nonempty (Module.Basis (Option (Fin 1)) k (L2 k).sheaf.Sec)
  rotate : Pic.pull rot (L2 k).cls = (L2 k).cls
  parallelogram :
    Pic.pull plus (L2 k).cls + Pic.pull minus (L2 k).cls =
      Pic.pull Space.prod.fst (L2 k).cls + Pic.pull Space.prod.fst (L2 k).cls +
      Pic.pull Space.prod.snd (L2 k).cls + Pic.pull Space.prod.snd (L2 k).cls

variable [Valid k]

lemma symmetric : Pic.pull neg (L2 k).cls = (L2 k).cls := by
  have e : neg = rot (k := k) ≫ rot := Space.hom_ext (fun _ x => (rot_rot x).symm)
  rw [e, Pic.pull_comp, Valid.rotate, Valid.rotate]

def ekAV : AV k where
  space := Ek k
  map_add f := map_add (ekMap f)
  proper := Valid.proper
  reduced := Valid.reduced
  irreducible := Valid.irreducible

def basicAtom : Atom k 1 where
  J := ekAV k
  u := 𝟙 _
  hom _ _ := rfl
  L := L2 k
  ample := Valid.ample
  symmetric := symmetric k
  generated := Valid.generated
  basis := Valid.basis

variable [Good k] [Pieces k]

/-- The actual point data and coordinates. -/
scoped instance instPoints : Points k where
  obj := RPt
  i := RPt.i
  i_i := RPt.i_i
  i_lcq_smul := RPt.i_lcq_smul
  map := RPt.map
  map_id := RPt.map_id
  map_comp := RPt.map_comp
  map_i := RPt.map_i
  map_lcq_smul := RPt.map_lcq_smul
  map_injective := RPt.map_injective
  bijective_pi := RPt.bijective
  atom := Atom k
  theta := basicAtom k
  turn := Atom.turn
  coord a _ _ f := Atom.Coord a f
  coord_spans := Atom.Coord.spans
  coord_map r s := Atom.Coord.map r s
  coord_zero a _ _ f := Atom.coord_zero a f
  coord_turn := Atom.Coord.turn

variable {k}

/-- Unfolding theta coordinates: entries in an arbitrary k-basis of sections of L2,
at an actual point representing p, framed over S. -/
lemma theta_coord_iff {f : R ⟶ S} {p : Phi R} {u} :
    (BillAtom.theta k).Coord f p u ↔
      ∃ x, (RPt.of x : RPt R) = p ∧
      ∃ (b : Module.Basis (Option (Fin 1)) k (L2 k).sheaf.Sec)
        (e : (L2 k).Frame ((Ek k).map f x)), vec e b = u := by
  constructor
  · rintro ⟨x, y, hx, rfl, b, e, rfl⟩
    exact ⟨x, hx, b, e, rfl⟩
  · rintro ⟨x, hx, b, e, rfl⟩
    exact ⟨x, _, hx, rfl, b, e, rfl⟩

lemma theta_coord_id_iff {p : Phi R} {u} :
    (BillAtom.theta k).Coord (𝟙 _) p u ↔
      ∃ x, (RPt.of x : RPt R) = p ∧
      ∃ (b : Module.Basis (Option (Fin 1)) k (L2 k).sheaf.Sec)
        (e : (L2 k).Frame x), vec e b = u :=
  Atom.coord_id (a := basicAtom k)

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
