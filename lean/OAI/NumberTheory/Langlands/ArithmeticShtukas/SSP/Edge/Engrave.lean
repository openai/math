module

public import OAI.NumberTheory.Langlands.IntegerDb
public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
public import OAI.NumberTheory.Langlands.Probe.Show
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.AFExact

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
A joint measured-heart test object need not support probe pricing
directly. Compare masses via a common master mint. This only needs
existence of the master, and uniqueness of Db realization up to iso.
-/

open _root_.CategoryTheory DG

namespace Edge

variable {E Y : Ac.{0}}

@[instance_reducible]
def functor (p : AF E Y) : E ⥤ Y where
  obj := p.obj
  map := p.map
  map_id := p.map_aid
  map_comp := p.map_seq

variable [QLinear E] [QLinear Y]

/-- Realize, remembering the comparison iso. -/
structure Plate (p : AF E Y) where
  t : Enh (Db E) (Db Y)
  cmp : Db.up E ⋙ t.h ≅ functor p ⋙ Db.up Y

variable [Db.Law] [Abel Y] [Measured Y]

theorem neg (X Y' : Y) :
    (Db Y).NoNeg ((Db.up Y).obj X) ((Db.up Y).obj Y') :=
  (Db.price Y).noNeg_heart (Db.unit Y X) (Db.unit Y Y')

variable [Abel E]

theorem plate {p : AF E Y} (hp : p.Exact) : Nonempty (Plate p) := by
  obtain ⟨t, e⟩ := Db.realize (hp.seq (Db.unit_exact Y))
  exact ⟨⟨t, eqToIso e⟩⟩

variable [Measured E]

open LatticeModifications

omit [Abel E] [Measured E] in
private theorem ext {N : Metal} (F G : Db E ⟶ N.C)
    (p : E ⥤ N.C.Obj) (neg : ∀ X Y, N.C.NoNeg (p.obj X) (p.obj Y))
    (f : Db.up E ⋙ F.h ≅ p) (g : Db.up E ⋙ G.h ≅ p) :
    F = G := by
  have n (x y) : N.C.NoNeg (F.rep.ob ((Db.up E).obj x)) (G.rep.ob ((Db.up E).obj y)) :=
    (neg x y).of_iso (f.app x).symm (g.app y).symm
  obtain ⟨i, _⟩ := (Db.control ..).lift_iso n (f ≪≫ g.symm)
  exact F.mk_rep.symm.trans ((DMap.mk_eq.mpr ⟨i⟩).trans G.mk_rep)

variable {ι : Type} [Fintype ι] {d : ι → ℕ} [Probe.PricingAPI] [Probe.ComparisonAPI]
  {z : ι → ℂ} (hz : z ∈ Probe.upper)
  (X : (Probe.cat ℚ d (Db E)).Obj)

omit [Db.Law] [Abel E] [Measured E] in
private def labor {M : Metal} (f : Db E ⟶ M.C) (m : M.Good) (z : ι → ℂ) : ℝ :=
  (Probe.price d ⟨_, m.complete⟩ z).mass ((f.diag _).obj X)

include hz

omit [Db.Law] [Abel E] [Measured E] in
private theorem labor_comp {M N : Metal} (F : Db E ⟶ M.C) {i : M.C ⟶ N.C}
    (m : M.Good) (n : N.Good) (h : i.Shows M.price N.price 1) :
    labor X (F ≫ i) n z = labor X F m z := by
  unfold labor
  rw [DMap.diag_comp, Price.mass_iso _ (DMap.objComp ..),
    (Probe.shows_diag d m.complete n.complete h hz).mass, one_mul]

variable (complete : (Db.price Y).Complete)

theorem labor_const [MintLaw] :
    ∃ r, ∀ (p : AF E Y), p.Scales 1 → ∀ a : Plate p,
      (Probe.price d ⟨_, complete⟩ z).mass ((a.t.post _).h.obj X) = r := by
  obtain ⟨A, m⟩ := MintLaw.rich (Heart.mk E)
  obtain ⟨t, ht⟩ := Db.realize m.exact
  let F : Db E ⟶ A.metal.C := DMap.mk t
  let f : Db.up E ⋙ F.h ≅ A.up :=
    Functor.isoWhiskerLeft _ (DMap.hMk t) ≪≫ eqToIso ht
  refine ⟨labor X F m.metal z, ?_⟩
  intro p hp a

  let B : Mint (Heart.mk E) := ⟨⟨Db Y, Db.price Y⟩, p.seq (Db.unit Y)⟩
  have b : B.Good 1 :=
    ⟨⟨Db.integral Y, complete⟩, hp.exact.seq (Db.unit_exact Y), one_pos,
      fun x => (Db.up_mass Y _).trans (hp.len_mul x)⟩
  let G : Db E ⟶ B.metal.C := DMap.mk a.t
  let g : Db.up E ⋙ G.h ≅ B.up :=
    Functor.isoWhiskerLeft _ (DMap.hMk _) ≪≫ a.cmp

  obtain ⟨N, n, i, j, hi, hj, ⟨e⟩⟩ := m.common b
  have eq : F ≫ i = G ≫ j := by
    let k (x) : N.heart := ⟨i.obj (A.up.obj x),
      hi.high_iff.mpr (A.lift x).2.1, hi.low_iff.mpr (A.lift x).2.2⟩
    exact ext (N := N) _ _ (A.up ⋙ i.h) (fun x y => N.price.noNeg_heart (k x) (k y))
      (Functor.isoWhiskerLeft _ (DMap.hComp ..) ≪≫ Functor.isoWhiskerRight f i.h)
      (Functor.isoWhiskerLeft _ (DMap.hComp ..) ≪≫ Functor.isoWhiskerRight g j.h ≪≫ e.symm)
  rw [← labor_comp hz X F _ n hi, eq, labor_comp hz X G b.metal n hj]
  unfold labor G
  rw [DMap.diag_mk]
  exact (Price.mass_iso _ (DMap.objMk _ X)).symm

end Edge
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

