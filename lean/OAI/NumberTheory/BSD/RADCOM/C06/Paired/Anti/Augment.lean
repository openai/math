module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Extend
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom

/-!
# Adding a wall image to a cut

If a natural transformation of pencil modules pulls a flat cut
back to a flat cut on a cofinal set, we can augment the target
cut by its image. This is still a lex cut and has predictable size.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired

open Pen Sheet

variable {T : Tower} {C : Sheet}
  {F G : Pen T C} {X Y : HMat ℕ → C.Cut} {a : HMat ℕ → C.Arr}
  {u : HMat ℕ}

def augment (Y : HMat ℕ → C.Cut) (a : HMat ℕ → C.Arr) (u) := Y u ⊔ (a u).im

/-- The pair of cuts linked by a wall. -/
structure Exchanges (F G : Pen T C) (X Y : HMat ℕ → C.Cut)
    (a : HMat ℕ → C.Arr) : Prop where
  dom : F.dom = G.dom
  source : F.Lex
  target : G.Ex
  x : F.FlatCut X
  y : G.FlatCut Y
  hom : F.HomOn G a G.dom
  pull {u : HMat ℕ} : u ∈ G.dom → (a u).comap (Y u) = X u

namespace Exchanges

lemma of_cofinal [T.Laws] [Steps] {D : Set (HMat ℕ)}
    (dom : F.dom = G.dom)
    (source : F.Lex) (target : G.Ex)
    (x : F.FlatCut X) (y : G.FlatCut Y)
    (hom : F.HomOn G a G.dom)
    (sub : D ⊆ G.dom) (cof : Cofinal F.supp D)
    (pull : ∀ u ∈ D, (a u).comap (Y u) = X u) :
    Exchanges F G X Y a :=
  ⟨dom,source,target,x,y,hom, fun hu =>
    (y.toLexCut.comap dom.le (dom ▸ hom)).eq_cofinal x.toLexCut source.toDomain
      (dom ▸ sub) cof (fun u => pull u) (dom.ge hu)⟩

lemma src_mem (e : Exchanges F G X Y a) (hu : u ∈ G.dom) :
    u ∈ F.dom := e.dom.ge hu

lemma lex [C.Coker] [T.BasicLaws]
    (e : Exchanges F G X Y a) : G.LexCut (augment Y a) := by
  have c := e.y.proj.comp e.hom
  have q := (e.y.quot e.target).toLex
  have ker : (F.over G.dom).FlatCut (fun u => (G.proj Y u ⊚ a u).ker) := by
    refine (e.x.over e.dom.ge).congr ?_
    intro u hu
    have p := e.y.proj.on hu
    beta_reduce
    have on := e.hom.on hu
    rwₒ [Arr.ker_comp, e.y.ker_proj hu, e.pull hu]
  refine ((c.lexCut_im e.source q e.dom.ge ker).comap (F := G) (fun _ h => h) e.y.proj).congr ?_
  intro u hu
  have p := e.y.proj.on hu
  beta_reduce
  have on := e.hom.on hu
  rw [Arr.im_comp, Arr.comap_map, e.y.ker_proj hu, inf_eq_left.mpr (by wt)]
  rfl

lemma gap (e : Exchanges F G X Y a)
    {ℓ : C.LocLen} (hu : u ∈ G.dom)
    (locF : ℓ.Local (F.obj u).full) (locG : ℓ.Local (G.obj u).full) :
    ℓ.gap (G.obj u).full (augment Y a u) =
      ℓ.gap (G.obj u).full (Y u) - ℓ.gap (F.obj u).full (X u) := by
  have l : (a u).im ≤ (G.obj u).full := (e.hom.on hu).tgt ▸ (a u).im_le_full
  have y := e.y.le hu
  rw [← e.pull hu, ← ℓ.gap_map (a u) locF (by rw [(e.hom.on hu).src]),
    Arr.map_full (e.hom.on hu).src, ℓ.gap_eq_sup (locG.of_le l) (locG.of_le y),
    sup_comm, ℓ.gap_of_ge y, sub_sub_sub_cancel_right]
  exact ℓ.gap_of_ge (sup_le y l)

end Exchanges
end OAI.NumberTheory.BSD.RADCOM.Paired
