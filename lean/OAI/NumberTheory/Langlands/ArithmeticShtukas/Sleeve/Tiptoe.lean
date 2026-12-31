module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Inboard
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirTip
import OAI.NumberTheory.Langlands.Reservoir.ReservoirCost
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-! Inboard for a coarsely bounded L via tips mapping into homes. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open DG _root_.CategoryTheory LatticeModifications.Sweep Reservoir UpperHalfPlane

private lemma toll {Y : Dial} (g : Gate Y) : Y.C.triCat.Tariff g.fee :=
  TriCat.Tariff.map (φ := g.Q.mass)
    ⟨fun _ _ => g.Q.mass_susp, fun _ _ _ => g.Q.mass_triangle⟩ g.G.exact

variable {J : Type} {U : UFrame J} {P : J → Cloud} {w : Width}
  [Serre.Available.{0}] [Brew] [∀ i, QLinear (P i).C] [Db.Law]

theorem Inboard.of_tip {Y : Dial} {home : Set Y.C.Obj}
    {F : (Eff U P w).triCat ⥤ Y.C.triCat} (e : TriCat.Exact F)
    (bound : ∀ z, ∃ M, ∀ v,
      (Y.price z).mass (F.obj v) ≤ M * (effPrice U P w).mass v)
    (lands : ∀ d : Width, ∀ k : d ≤ w, ∀ X,
      ∃ y ∈ home, Nonempty (F.obj (tip U P w k X) ≅ y)) :
    Inboard (effPrice U P w) home F := by
  obtain ⟨m, m_⟩ := bound I
  let M := max 1 m
  have hm : 1 ≤ M := le_max_left ..
  have hm0 : 0 ≤ M := zero_le_one.trans hm
  have b v : (Y.price I).mass (F.obj v) ≤ M * (effPrice U P w).mass v :=
    (m_ v).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Price.mass_nonneg ..))
  refine ⟨M, hm, fun v => ⟨b v, ?_⟩⟩
  intro z η hη g fits tiny
  rw [← mul_assoc]
  refine cost_tip ((toll g).map e) (mul_nonneg hη hm0) ?_ ?_ v
  · obtain ⟨r, r_⟩ := bound z
    refine ⟨max 0 (3 * r), le_max_left .., fun v => ?_⟩
    rw [← Db.up_mass]
    show g.fee _ ≤ _
    apply (fits.mass _).trans
    apply (mul_le_mul_of_nonneg_left (r_ _) (by norm_num)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Price.mass_nonneg ..)
  · intro d k X
    obtain ⟨y, hy, ⟨i⟩⟩ := lands d k X
    change g.fee _ ≤ _
    rw [(toll g).iso i]
    have a := tiny ⟨hy, rfl⟩
    rw [← (Y.price I).mass_iso i] at a
    rw [mul_assoc]
    exact a.trans (mul_le_mul_of_nonneg_left (b _) hη)
