module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Upgrade
public import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.Defs

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

class CoordTheory : Prop where
  install {W : Coh} [W.Here] (L : W.Lit ⊤) :
    (∀ r (t : ℝ), L.line (t • Bill.atRP r) = (W.place r).line t) →
    ∃ d : W.AddCoords, let := d.coords; W.lit = L

  install_dense {W : Coh} [W.Core] [W.Dense] [W.TorComplete] (L : W.Lit ⊤) :
    ∃ d : W.CoordsData, let := d.coords; W.lit = L

  map_here {W V : Coh} [W.Here] [V.Here] [W.Dense] (F : W.Map V) :
    (∀ r t, F.c.ob ((W.place r).line t) = (V.place r).line t) →
    F.Here

  map_coords {W V : Coh} [W.Coords] [V.Coords] (F : W.Map V) [F.Here] :
    F.PreservesLit W.lit V.lit → F.Coords

  push_here {W V : Coh} [W.Here] [V.Core] [W.Dense] [V.Dense] [V.TorComplete]
    (F : W.Strong V) :
    ∃ d : V.HereData, let := d.here; F.Here

  push_lit {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
    {g : Ground} (L : W.Lit g) :
    ∃ M : V.Lit g, F.PreservesLit L M

  trim_lit {W V : Coh} [W.Core] [V.Core] [W.Dense] [W.Trimmed]
    (F : W.Strong V) [F.Trim] {g : Ground} (M : V.Lit g) :
    ∃ L : W.Lit g, F.PreservesLit L M

namespace CoordTheory
variable [CoordTheory] {W V : Coh}

lemma map_coords_dense [W.Coords] [V.Coords] [W.Dense] (F : W.Map V)
    (h : F.PreservesLit W.lit V.lit) : F.Coords := by
  have : F.Here := map_here F (fun r t => by
    rw [← W.lit_line, ← V.lit_line]
    exact h.line (by simp))
  exact map_coords F h

lemma push_more [W.Coords] [V.Here] (F : W.Strong V) [F.Here] :
    ∃ d : V.AddCoords, let := d.coords; F.Coords := by
  obtain ⟨L,hL⟩ := push_lit F W.lit
  obtain ⟨d,hd⟩ := install L (fun r t => by
    rw [← hL.line (by simp), W.lit_line]
    exact (F.place r).line t)
  let := d.coords
  have hd : V.lit = L := hd
  subst L
  exact ⟨d, map_coords F.toMap hL⟩

lemma push_coords [W.Coords] [V.Core] [W.Dense] [V.Dense] [V.TorComplete]
    (F : W.Strong V) :
    ∃ d : V.CoordsData, let := d.coords; F.Coords := by
  obtain ⟨d,hd⟩ := push_here F
  let := d.here
  have : F.Here := hd
  obtain ⟨e,he⟩ := push_more F
  exact ⟨⟨d,e⟩,he⟩

lemma trim_coords [W.Core] [V.Coords] [W.Dense] [W.Trimmed] [W.TorComplete]
    (F : W.Strong V) [F.Trim] :
    ∃ d : W.CoordsData, let := d.coords; F.Coords := by
  obtain ⟨L,hL⟩ := trim_lit F V.lit
  obtain ⟨d,hd⟩ := install_dense L
  let := d.coords
  have hd : W.lit = L := hd
  subst L
  exact ⟨d, map_coords_dense F.toMap hL⟩

end CoordTheory
end OAI.NumberTheory.BSD.RADCOM.Coh
