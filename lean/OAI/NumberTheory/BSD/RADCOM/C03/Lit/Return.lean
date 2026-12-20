module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CoordTheory
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs

/-! # Equipping returns with coordinates -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Filter

lemma near_here [CoordTheory] (W : Coh) [W.Here] [W.Dense] :
    ∀ᶠ F in W.near, F.Here := by
  suffices h : ∀ᶠ F in W.near, ∀ r t,
      F.c.ob ((W.place r).line t) = (W.place r).line t from
    h.mono fun F => CoordTheory.map_here F.toMap
  apply W.near_forall
  intro r
  apply W.near_forall
  intro t
  exact W.near_c_ob _

lemma near_lit {W : Coh} [W.Strict] {g : Ground} (L : W.Lit g) :
    ∀ᶠ F in W.near, F.PreservesLit L L := by
  have h : ∀ᶠ F in W.near, ∀ X, F.c.ob (L.obj X) = L.obj X :=
    W.near_forall fun _ => W.near_c_ob _
  have k : ∀ᶠ F in W.near, ∀ (X Y : Mold) (A : X.Mat Y), F.g.arr (L.map A) = L.map A := by
    apply W.near_forall
    intro X
    apply W.near_forall
    intro Y
    exact W.near_forall fun _ => W.near_g_arr _
  have l : ∀ᶠ F in W.near, ∀ d, F.c.ob (L.line d) = L.line d :=
    W.near_forall fun _ => W.near_c_ob _
  filter_upwards [h,k,l] with F h k l
  exact ⟨rfl, fun _ => h _, fun _ => k _ _ _, fun _ => l _⟩

lemma near_coords [CoordTheory] (W : Coh) [W.Coords] [W.Dense] :
    ∀ᶠ F in W.near, F.Coords :=
  (near_lit W.lit).mono fun F => CoordTheory.map_coords_dense F.toMap

namespace Strong.CompEq
variable {U W V : Coh}

lemma here [CoordTheory] [U.Here] [W.Here] [V.Here] [W.Dense]
    {G : W.Strong V} {F : U.Strong W} {H : U.Strong V}
    [F.Here] [H.Here] (h : G.CompEq F H) : G.Here :=
  CoordTheory.map_here G.toMap (fun r t => by
    rw [← (F.place r).line, h.c_ob, (H.place r).line])

lemma lit [U.Strict] [W.Strict] [V.Strict]
    {G : W.Strong V} {F : U.Strong W} {H : U.Strong V}
    (h : G.CompEq F H)
    {g : Ground} {L : U.Lit g} {M : W.Lit g} {N : V.Lit g}
    (hf : F.PreservesLit L M) (hh : H.PreservesLit L N) :
    G.PreservesLit M N where
  ultra := hf.ultra.symm.trans hh.ultra
  obj hx := by rw [← hf.obj hx, h.c_ob, hh.obj hx]
  map ha := by rw [← hf.map ha, h.g_arr, hh.map ha]
  line hd := by rw [← hf.line hd, h.c_ob, hh.line hd]

lemma coords [CoordTheory] [U.Coords] [W.Coords] [V.Coords] [W.Dense]
    {G : W.Strong V} {F : U.Strong W} {H : U.Strong V}
    [F.Coords] [H.Coords] (h : G.CompEq F H) : G.Coords :=
  CoordTheory.map_coords_dense G.toMap (h.lit F.lit H.lit)

end Strong.CompEq

namespace Return
variable [CoordTheory] {W V D : Coh} [D.Core] [D.Dense] [D.Trimmed] [D.TorComplete]

lemma exists_here [W.Here] [W.Dense] [V.Here]
    {F : W.Strong V} [F.Here] (r : Return F D) [r.roundtrip.Here] :
    ∃ d : D.HereData, let := d.here; r.up.Here ∧ r.via.Here ∧ r.back.Here := by
  obtain ⟨d,hd⟩ := CoordTheory.push_here r.up
  let := d.here
  have : r.up.Here := hd
  exact ⟨d,hd,r.out.here,r.roundtrip_eq.here⟩

lemma exists_coords [W.Coords] [W.Dense] [V.Coords]
    {F : W.Strong V} [F.Coords] (r : Return F D) [r.roundtrip.Coords] :
    ∃ d : D.CoordsData, let := d.coords; r.up.Coords ∧ r.via.Coords ∧ r.back.Coords := by
  obtain ⟨d,hd⟩ := CoordTheory.push_coords r.up
  let := d.coords
  have : r.up.Coords := hd
  exact ⟨d,hd,r.out.coords,r.roundtrip_eq.coords⟩

end Return
end OAI.NumberTheory.BSD.RADCOM.Coh
