module

public import OAI.NumberTheory.Langlands.DG.Anchor.AnchorUnary
public import OAI.NumberTheory.Langlands.DG.Shape.ShapeJoin

/-! Extension of a binary operation to diagrams, via a split. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Anchor

open Shape

variable {I J K I' J' K' P Q P₀ Q₀ : Shape} {A B C M N V M' N' V' : DGCat.{0}}

theorem Reads.clasp {a : Anchor M I A} {t : (P ⋄ₖ I).Hom P₀}
    {X : Diag P M} {x : Diag P₀ A} (h : a.Reads t X x) :
    Clasp X.barMap x.barMap t a.eval :=
  h.square

theorem cross_res (a : Anchor M I A) (a' : Anchor M' I' A) (i : I.Hom I') :
    Cross i (a.res a' i).enh.barMap a.eval a'.eval :=
  res_eval ..

theorem simple_one (A : DGCat.{0}) : SimpleK (one A).eval := one_eval A

variable (a : Anchor M I A) (b : Anchor N J B) (c : Anchor V K C) (σ : Spl I J K)

def binary (f : Bia A B C) : Bia M N V :=
  c.extend (a.eval ⋈[σ] b.eval) f

/-- `F` is the extension of `f`. -/
def Binary (f : Bia A B C) (F : Bia M N V) : Prop :=
  c.Reads (a.eval ⋈[σ] b.eval) F f

theorem is_binary (f : Bia A B C) : Binary a b c σ f (binary a b c σ f) :=
  c.reads_extend ..

theorem binary_one (f : Bia A B C) :
    Binary (one A) (one B) (one C) diagOne f f :=
  reads_one ((simple_one A).join (simple_one B)) _

namespace Binary

variable {a b c σ} {a' : Anchor M' I' A} {b' : Anchor N' J' B} {c' : Anchor V' K' C}
    {σ' : Spl I' J' K'} {i : I.Hom I'} {j : J.Hom J'} {k : K.Hom K'}
    {f : Bia A B C} {F : Bia M N V} {F' : Bia M' N' V'}
    (h : Binary a b c σ f F)

include h

theorem reads : c.Reads (a.eval ⋈[σ] b.eval) F f := h

theorem unique {G} (h' : Binary a b c σ f G) : F = G := h.reads.unique h'

theorem apply {t : (P ⋄ₖ I).Hom P₀} {u : (Q ⋄ₖ J).Hom Q₀}
    {X : Diag P M} {Y : Diag Q N} {x : Diag P₀ A} {y : Diag Q₀ B}
    (r : a.Reads t X x) (s : b.Reads u Y y) :
    c.Reads (t ⋈[σ] u) (F.box X Y) (f.box x y) :=
  h.reads.act _ _ (r.clasp.join _ s.clasp)

theorem vert (x : M.Obj) (y : N.Obj) :
    c.atObj (F.obj x y) = σ.act (f.box (a.atObj x) (b.atObj y)) := by
  have l := h.reads.vertex (x,y)
  rw [join_inr, ← atObj_barMap, ← atObj_barMap, Hom.comp_act] at l
  exact l

theorem compare (h' : Binary a' b' c' σ' f F') (w : Splines σ σ' i j k) :
    F.bpre (a.res a' i).enh (b.res b' j).enh = F'.bpost (c.res c' k).enh :=
  h.reads.compare h'.reads _ _ ((cross_res ..).join (cross_res ..) w)

theorem res_obj (h' : Binary a' b' c' σ' f F') (w : Splines σ σ' i j k)
    (x : M'.Obj) (y : N'.Obj) :
    (c.res c' k).obj (F'.obj x y) =
      F.obj ((a.res a' i).obj x) ((b.res b' j).obj y) :=
  congrArg (fun G => G.obj x y) (h.compare h' w).symm

theorem res_wire (h' : Binary a' b' c' σ' f F') (w : Splines σ σ' i j k)
    (x : Cord M') (y : Cord N') :
    (c.res c' k).wire (F'.twin x y) =
      F.twin ((a.res a' i).wire x) ((b.res b' j).wire y) := by
  rw [← Strict.enh_route, ← Strict.enh_route, ← Strict.enh_route,
    ← Bia.twin_bpost, ← h.compare h' w, Bia.twin_bpre]

end Binary

end OAI.NumberTheory.Langlands.DG.Anchor
