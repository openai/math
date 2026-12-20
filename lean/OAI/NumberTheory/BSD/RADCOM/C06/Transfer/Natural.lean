module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.ArrSub
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Trans

/-!
# Natural propagation of identities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet Arr


variable {C D E : Sheet}

/-- The indicated objects generate under finite nonempty sums and subquotients. -/
def Generates (base : C.Ob → Prop) : Prop :=
  ∀ p : C.Ob → Prop, (∀ X, base X → p X) →
    (∀ X Y, p X → p Y → p (X ⊞ Y)) →
    (∀ i : C.Arr, i.Mono → p i.tgt → p i.src) →
    (∀ q : C.Arr, q.Epi → p q.src → p q.tgt) →
    ∀ X, p X

/-- Unbundled transformation, for total functors. -/
structure Natural (F G : C.Map D) (a : C.Ob → D.Arr) : Prop where
  on (S) : a S :ₒ F.ob S ⟶ G.ob S
  square (f : C.Arr) : G.arr f ⊚ a f.src = a f.tgt ⊚ F.arr f

variable {F G H : C.Map D} {a b : C.Ob → D.Arr}

namespace Natural

theorem square_on (h : Natural F G a) {f : C.Arr} {X Y} (on : f :ₒ X ⟶ Y) :
    G.arr f ⊚ a X = a Y ⊚ F.arr f := by rw [← on.src, ← on.tgt,h.square]

def trans [G.Total] (h : Natural F G a) : F.Trans G where
  dom _ := G.dom_all _
  app := a
  on := h.on
  natural' f _ _ := h.square f

theorem of_trans [F.Total] (t : F.Trans G) : Natural F G t.app where
  on := t.on
  square _ := t.natural' _ (F.dom_all _) (F.dom_all _)

theorem id (F : C.Map D) : Natural F F (fun S => (F.ob S).id) where
  on S := ⟨rfl,rfl⟩
  square f := by rw [comp_id (F.src_arr _),id_comp (F.tgt_arr _)]

theorem comp (k : Natural G H b) (h : Natural F G a) :
    Natural F H (fun S => b S ⊚ a S) where
  on S := (k.on S).comp (h.on S)
  square f := by rw [← comp_assoc, k.square,comp_assoc,h.square, ← comp_assoc]

theorem sub (h : Natural F G a) (k : Natural F G b) :
    Natural F G (fun S => a S - b S) where
  on S := ⟨(h.on S).src,(h.on S).tgt⟩
  square f := by
    rw [comp_sub _ ((h.on _).par (k.on _)),h.square,k.square,sub_comp ((h.on _).par (k.on _))]

theorem map (h : Natural F G a) (K : D.Map E) [K.Total] :
    Natural (K.comp F) (K.comp G) (fun S => K.arr (a S)) where
  on S := K.arr_on (h.on S)
  square f := by
    rw [Map.comp_arr,Map.comp_arr,
      ← K.arr_compT ((h.on _).tgt.trans (G.src_arr f).symm),
      h.square,K.arr_compT ((F.tgt_arr f).trans (h.on _).src.symm)]

theorem plus [F.Total] [G.Total] (h : Natural F G a) (X Y) :
    G.addator X Y ⊚ a (X ⊞ Y) = (a X ⊞ a Y) ⊚ F.addator X Y :=
  h.trans.addator_app (F.dom_all _) (F.dom_all _)

end Natural

theorem Generates.ext {base} (gen : Generates base)
    [F.Total] [G.Total] [F.PP] [G.PP]
    (h : Natural F G a) (k : Natural F G b)
    (agree : ∀ X, base X → a X = b X) (S) : a S = b S := by
  refine gen _ agree ?_ ?_ ?_ S
  · intro X Y hx hy
    apply (G.iso_addatorT X Y).mono.cancel
      ((h.on _).tgt.trans (G.src_addator X Y).symm)
      ((k.on _).tgt.trans (G.src_addator X Y).symm)
    rw [h.plus,k.plus,hx,hy]
  · intro i m e
    apply (G.mono_arrT m).cancel
      ((h.on _).tgt.trans (G.src_arr _).symm)
      ((k.on _).tgt.trans (G.src_arr _).symm)
    rw [h.square,k.square,e]
  · intro q epi e
    apply (F.epi_arrT epi).cancel
      ((F.tgt_arr _).trans (h.on _).src.symm)
      ((F.tgt_arr _).trans (k.on _).src.symm)
    rw [← h.square, ← k.square,e]

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
