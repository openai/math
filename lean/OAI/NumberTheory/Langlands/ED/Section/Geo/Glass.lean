module

public import OAI.NumberTheory.Langlands.ED.Section.Elliptic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Section.Geo

open scoped Ac
open AG Mor
open LineData Division Division.Laws

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable {d e : Type} [Fintype d] [Fintype e] [IsScheme (TE d)] [IsScheme (TE e)]
variable {R : Ac} {T : Target R}


abbrev Sky (d : Type) [Fintype d] [IsScheme (TE d)] := Cat (TE d)

/-- Laws of a fragment assignment on a bundle category. -/
structure ClearWay (F : Sky d → R)
    (k : ∀ {X Y}, Mor X Y → Mor (F X) (F Y)) : Prop where
  id {X} (hx : vb X) : k (aid X) = aid _
  seq {X Y Z} (hx : vb X) (hy : vb Y) (hz : vb Z) (f : Mor X Y) (g : Mor Y Z) :
    k (f ≫ₐ g) = k f ≫ₐ k g
  add {X Y} (hx : vb X) (hy : vb Y) (f g : Mor X Y) :
    k (f+g) = k f + k g

def ClearWay.frag {F : Sky d → R} {k} (h : ClearWay F k) : Assignment d R :=
  ⟨F,k,h.id,h.seq,h.add⟩

structure Glass (d e : Type) [Fintype d] [Fintype e] [IsScheme (TE d)] [IsScheme (TE e)]
    (R : Ac) where
  obj : Sky d → Sky e → R
  first (Y) {X V} : Mor X V → Mor (obj X Y) (obj V Y)
  second (X) {Y W} : Mor Y W → Mor (obj X Y) (obj X W)
  left {Y} : vb Y → ClearWay (fun X => obj X Y) (first Y)
  right {X} : vb X → ClearWay (obj X) (second X)
  comm {X V Y W} : vb X → vb V → vb Y → vb W → ∀ (f : Mor X V) (g : Mor Y W),
    first Y f ≫ₐ second V g = second X g ≫ₐ first W f

namespace Glass

variable (F G H : Glass d e R)

abbrev Rays := ∀ X Y, Mor (F.obj X Y) (G.obj X Y)

abbrev Beams := ∀ (x : Width d) (y : Width e),
  Mor (F.obj (line x) (line y)) (G.obj (line x) (line y))

abbrev leftFrag {Y : Sky e} (h : vb Y) : Assignment d R := (F.left h).frag
abbrev rightFrag {X : Sky d} (h : vb X) : Assignment e R := (F.right h).frag

structure Exact (T : Target R) : Prop where
  left {Y} (h : vb Y) : Elliptic T (F.leftFrag h)
  right {X} (h : vb X) : Elliptic T (F.rightFrag h)

structure Natural (u : F.Rays G) : Prop where
  left {X V Y} : vb Y → vb X → vb V → ∀ (f : Mor X V),
    F.first Y f ≫ₐ u V Y = u X Y ≫ₐ G.first Y f
  right {X Y W} : vb X → vb Y → vb W → ∀ (g : Mor Y W),
    F.second X g ≫ₐ u X W = u X Y ≫ₐ G.second X g

structure LineNat (u : F.Beams G) : Prop where
  left {x v} (y) (f : Arrow x v) :
    F.first (line y) (line.map f) ≫ₐ u v y =
      u x y ≫ₐ G.first (line y) (line.map f)
  right {y w} (x) (g : Arrow y w) :
    F.second (line x) (line.map g) ≫ₐ u x w =
      u x y ≫ₐ G.second (line x) (line.map g)

structure Uniform (u : F.Rays G) (v : G.Rays F) : Prop where
  hom : F.Natural G u
  inv : G.Natural F v
  hom_inv {X Y} : vb X → vb Y → u X Y ≫ₐ v X Y = aid _
  inv_hom {X Y} : vb X → vb Y → v X Y ≫ₐ u X Y = aid _

structure LineUniform (u : F.Beams G) (v : G.Beams F) : Prop where
  hom : F.LineNat G u
  inv : G.LineNat F v
  hom_inv (x y) : u x y ≫ₐ v x y = aid _
  inv_hom (x y) : v x y ≫ₐ u x y = aid _

end Glass

omit [OriginData] [LineData] [Division] [Realize] in

lemma chain_natural {F G H : Assignment d R} {u v}
    (a : F.Natural G u) (b : G.Natural H v) :
    F.Natural H (fun X => u X ≫ₐ v X) := by
  intro X Y hx hy f
  rw [← seq_assoc,a hx hy,seq_assoc,b hx hy,seq_assoc]

namespace Glass
variable {F G H : Glass d e R}

section
omit [OriginData] [LineData] [Division] [Realize]
lemma Natural.leftFrag {u} (h : F.Natural G u) {Y} (hy : vb Y) :
    (F.leftFrag hy).Natural (G.leftFrag hy) (fun X => u X Y) :=
  fun _ _ => h.left hy

lemma Natural.rightFrag {u} (h : F.Natural G u) {X} (hx : vb X) :
    (F.rightFrag hx).Natural (G.rightFrag hx) (u X) :=
  fun _ _ => h.right hx

lemma Natural.chain {u v} (a : F.Natural G u) (b : G.Natural H v) :
    F.Natural H (fun X Y => u X Y ≫ₐ v X Y) where
  left hy i j := chain_natural (a.leftFrag hy) (b.leftFrag hy) i j
  right hx i j := chain_natural (a.rightFrag hx) (b.rightFrag hx) i j

lemma Natural.identity (F : Glass d e R) : F.Natural F (fun _ _ => aid _) where
  left _ _ _ _ := by simp
  right _ _ _ _ := by simp

lemma left_nat (F : Glass d e R) {Y W} (hy : vb Y) (hw : vb W) (g : Mor Y W) :
    (F.leftFrag hy).Natural (F.leftFrag hw) (fun X => F.second X g) :=
  fun _ _ hx hv f => F.comm hx hv hy hw f g

lemma right_nat (F : Glass d e R) {X V} (hx : vb X) (hv : vb V) (f : Mor X V) :
    (F.rightFrag hx).Natural (F.rightFrag hv) (fun Y => F.first Y f) :=
  fun _ _ hy hw g => (F.comm hx hv hy hw f g).symm

end

variable (l : EllipticEquivalence d T) (r : EllipticEquivalence e T)
include l r

lemma faithful (g : G.Exact T) {u v}
    (a : F.Natural G u) (b : F.Natural G v)
    (h : ∀ x y, u (line x) (line y) = v (line x) (line y))
    {X Y} (hx : vb X) (hy : vb Y) : u X Y = v X Y :=
  l.faithful (g.left hy) (a.leftFrag hy) (b.leftFrag hy)
    (fun x => r.faithful (g.right (vb_line x)) (a.rightFrag _) (b.rightFrag _)
      (h x) Y hy) X hx

lemma full (g : G.Exact T) {u} (a : F.LineNat G u) :
    ∃ v, F.Natural G v ∧ ∀ x y, v (line x) (line y) = u x y := by
  classical
  choose k n e using fun y => l.full (F := F.leftFrag (vb_line y)) (g.left (vb_line y))
    (u := fun x => u x y) (fun _ _ _ _ => a.left y)
  have h {y w} (f : Arrow y w) {X} (hx : vb X) :
      F.second X (line.map f) ≫ₐ k w X = k y X ≫ₐ G.second X (line.map f) := by
    refine l.faithful (g.left (vb_line w))
      (chain_natural (F.left_nat (vb_line y) _ (line.map f)) (n w))
      (chain_natural (n y) (G.left_nat _ _ (line.map f))) ?_ X hx
    intro x
    rw [e,e]
    exact a.right x f
  have each (X) : ∃ v : ∀ Y, Mor (F.obj X Y) (G.obj X Y), ∀ hx : vb X,
      (F.rightFrag hx).Natural (G.rightFrag hx) v ∧ ∀ y, v (line y) = k y X := by
    by_cases hx : vb X
    · obtain ⟨v,p,t⟩ := r.full (F := F.rightFrag hx) (g.right hx)
        (u := fun y => k y X) (fun _ _ _ _ f => h f hx)
      exact ⟨v,fun _ => ⟨p,t⟩⟩
    · exact ⟨fun _ => 0, fun h => (hx h).elim⟩
  choose v t using each
  refine ⟨v,?_,fun x y => ((t _ (vb_line x)).2 y).trans (e y x)⟩
  constructor
  · intro X V Y hy hx hv f
    refine r.faithful (g.right hv)
      (chain_natural (F.right_nat hx hv f) (t V hv).1)
      (chain_natural (t X hx).1 (G.right_nat hx hv f)) ?_ Y hy
    intro y
    rw [(t V hv).2,(t X hx).2]
    exact n y hx hv f
  · intro X Y W hx hy hw g
    exact (t X hx).1 hy hw g

lemma uniform (f : F.Exact T) (g : G.Exact T)
    {u v} (p : F.LineUniform G u v) :
    ∃ U V, F.Uniform G U V ∧ ∀ x y, U (line x) (line y) = u x y := by
  obtain ⟨U,a,b⟩ := full l r g p.hom
  obtain ⟨V,j,k⟩ := full l r f p.inv
  refine ⟨U,V,⟨a,j,?_,?_⟩,b⟩
  · intro X Y hx hy
    refine faithful l r f (a.chain j) (.identity _) ?_ hx hy
    intro x y
    rw [b,k]
    exact p.hom_inv x y
  · intro X Y hx hy
    refine faithful l r g (j.chain a) (.identity _) ?_ hx hy
    intro x y
    rw [b,k]
    exact p.inv_hom x y

end Glass
end OAI.NumberTheory.Langlands.ED.Section.Geo
