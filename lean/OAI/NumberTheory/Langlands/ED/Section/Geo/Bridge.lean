module

public import OAI.NumberTheory.Langlands.ED.Section.Geo.Glass
public import OAI.NumberTheory.Langlands.ED.ProductDefs

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Section.Geo

open scoped Ac
open AG Mor
open LineData Division Division.Laws

variable [Curve]
variable {d e : Type} [Fintype d] [Fintype e] [IsScheme (TE d)] [IsScheme (TE e)]
variable {R : Ac} {T : Target R}



structure ClearSky (F : AF (Sky d) (Sky e)) : Prop where
  bundle {X} : vb X → vb (F X)
  short {X Y Z} {i : Mor X Y} {p : Mor Y Z} :
    QC.BShort (m i) (m p) → QC.BShort (m (F.map i)) (m (F.map p))
  linear (X a) : F.map ((scalar _ a).app X) = (scalar _ a).app (F X)

structure Horizon (d e : Type) [Fintype d] [Fintype e]
    [IsScheme (TE d)] [IsScheme (TE e)] [IsScheme (TE (d ⊕ e))] where
  wide : BiAF (Sky d) (Sky e) (Sky (d ⊕ e))
  left {X} : vb X → ClearSky (wide.left X)
  right {Y} : vb Y → ClearSky (wide.right Y)

section
variable {K : AF (Sky d) (Sky e)} (h : ClearSky K)

def ClearSky.compose (h : ClearSky K) (F : Assignment e R) : Assignment d R where
  obj X := F (K X)
  map i := F.map (K.map i)
  id x := by rw [K.map_aid,F.id (h.bundle x)]
  seq x y z _ _ := by rw [K.map_seq, F.seq (h.bundle x) (h.bundle y) (h.bundle z)]
  add x y _ _ := by rw [K.map_add, F.add (h.bundle x) (h.bundle y)]

lemma Elliptic.compose {F : Assignment e R} (g : Elliptic T F) :
    Elliptic T (h.compose F) where
  short b := g.short (h.short b)
  linear a {X} x := by
    change F.map (K.map _) = _
    rw [h.linear, g.linear _ (h.bundle x)]
    rfl
end

lemma clear_path (F : Assignment d R) : ClearWay F.obj F.map := ⟨F.id,F.seq,F.add⟩

lemma Elliptic.fly {F : Assignment d R} (g : Elliptic T F)
    {K : AF R R} (k : T.Preserves T K) : Elliptic T (F.post K) where
  short b := k.exact (g.short b)
  linear a _ x := (congrArg K.map (g.linear a x)).trans (k.linear ..)


def twin (P : BiAF R R R) (F : Assignment d R) (G : Assignment e R) :
    Glass d e R where
  obj X Y := P (F X) (G Y)
  first Y _ _ f := P.map (F.map f) (aid (G Y))
  second X _ _ g := P.map (aid (F X)) (G.map g)
  left {Y} _ := clear_path (F.post (P.right (G Y)))
  right {X} _ := clear_path (G.post (P.left (F X)))
  comm _ _ _ _ _ _ := by rw [← P.map_seq, ← P.map_seq]; simp

lemma twin_exact {P : BiAF R R R} {F : Assignment d R} {G : Assignment e R}
    (hp : BiPreserves T T T P) (f : Elliptic T F) (g : Elliptic T G) :
    (twin P F G).Exact T where
  left {Y} _ := f.fly (hp.right (G Y))
  right {X} _ := g.fly (hp.left (F X))

namespace Horizon
variable [IsScheme (TE (d ⊕ e))] (z : Horizon d e)

lemma bundle {X Y} (hx : vb X) (hy : vb Y) : vb (z.wide X Y) :=
  (z.left hx).bundle hy

def sun (H : Assignment (d ⊕ e) R) : Glass d e R where
  obj X Y := H (z.wide X Y)
  first Y _ _ f := H.map (z.wide.map f (aid Y))
  second X _ _ g := H.map (z.wide.map (aid X) g)
  left hy := clear_path ((z.right hy).compose H)
  right hx := clear_path ((z.left hx).compose H)
  comm x v y w f g := by
    rw [← H.seq (z.bundle x y) (z.bundle v y) (z.bundle v w),
      ← H.seq (z.bundle x y) (z.bundle x w) (z.bundle v w),
      ← z.wide.map_seq, ← z.wide.map_seq]
    simp

lemma sun_exact {H : Assignment (d ⊕ e) R} (h : Elliptic T H) :
    (z.sun H).Exact T where
  left hy := h.compose (z.right hy)
  right hx := h.compose (z.left hx)

structure Glow (P : BiAF R R R) (F : Assignment d R) (G : Assignment e R)
    (H : Assignment (d ⊕ e) R) where
  hom : (z.sun H).Rays (twin P F G)
  inv : (twin P F G).Rays (z.sun H)
  uniform : (z.sun H).Uniform (twin P F G) hom inv

end Horizon
end OAI.NumberTheory.Langlands.ED.Section.Geo
