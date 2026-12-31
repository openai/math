module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Reed.Pitch

/-!
# Flute property
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open DG.Brand Press
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R}
variable {S : Store.{0}} {W : Stock K S}
variable {D E : DGCat.{0}}
variable {j : Enh (Db W.C) (Db V.C)} {t : Hue V (stem W) j}
  {a : K → Brand (Db V.C).Obj}
  {m : Enh (Db W.C) D} {u : Hue V (stem W) m} {F : Enh (Db V.C) D}
  {p : K → Brand D.Obj} {w : Brand (Enh (Db W.C) D)}

lemma Reed.flute [Db.Law] [W.Sound] [V.Sound] (r : Reed t a) : Flute t where
  compare h := fun s k => r.compare h s k
  lift {_ _} _ _ {m u} h {G} inj {H z} s := by
    have l := (r.sounds s).musical
    have b : (tune u).Musical := by
      constructor
      · intro X
        apply inj X X
        rw [G.h.map_id]
        exact l.id X
      · intro X Y Z f g
        apply inj X Z
        rw [G.h.map_comp]
        exact l.seq f g
      · intro X Y f g
        apply inj X Y
        rw [G.h.map_add]
        exact l.add f g
    obtain ⟨F,p,e⟩ := Tune.concert h b
    refine ⟨F,r.play h e ?_⟩
    intro X Y f g eq
    have k := vertex_natural s.fits (printWire W f)
    rw [H.comp_h_map,G.comp_h_map,← eq] at k
    exact inj X Y _ _ ((s.across () g).unique k)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
