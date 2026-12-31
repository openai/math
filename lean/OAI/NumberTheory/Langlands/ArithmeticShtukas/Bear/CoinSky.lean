module

public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.SkyAPI
public import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! Reading metal by zeroth cohomology. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Flight

open scoped Ac

namespace CoinSky

variable (M : Metal)

abbrev H := M.price.coh (-1/2)

def view : M.C.Obj ⥤ M.heart where
  obj X := M.price.H (-1/2) X
  map f := M.price.Hmap (-1/2) f
  map_id _ := M.price.Hmap_id _ _
  map_comp _ _ := M.price.Hmap_comp _ _ _

variable {K : Heart} (A : Mint K)

abbrev z := (A.lift.seq (A.metal.price.heartIncl (-1/2))).seq (H A.metal)

variable {A}

theorem lift_scales {r} (a : A.Good r) :
    letI := a.metal.integral.iMeasured
    A.lift.Scales r :=
  letI := a.metal.integral.iMeasured
  ⟨a.exact, fun _ => (a.metal.integral.iMeasured_length _).trans (a.mass _), a.pos.le⟩

theorem z_scales {r} (a : A.Good r) :
    letI := a.metal.integral.iMeasured
    (z A).Scales r :=
  letI := a.metal.integral.iMeasured
  (lift_scales a).of_iso
    { app := fun X => A.metal.price.Hiso _ (A.lift X)
      natural := fun f => A.metal.price.Hiso_nat _ (A.lift.map f) }

variable {ι : Type} {D : TriCat.{0}} {M}
variable {w : (ι → ℚ) → (D ⥤ M.C.triCat)} (hw : ∀ x, TriCat.Exact (w x))

def sky (hw : ∀ x, TriCat.Exact (w x)) : Sky ι D M.heart where
  test x := (hw x).af.seq (H M)

theorem lit_of_in {a : ι → ℚ} {X : D}
    (h : ∀ x, a ≤ x → M.price.Ioc (-1/2) (-1/2+1) ((w x).obj X)) :
    (sky hw).Lit a X := by
  intro x hx j hj
  obtain ⟨i⟩ := (hw x).shift X j
  change IsZeroA (M.price.H (-1/2) ((w x).obj (D.shift X j)))
  rcases hj.lt_or_gt with hj' | hj'
  · apply M.price.H_zero_low
    refine M.price.low_iso ?_ i.symm
    exact M.price.low_mono ((M.price.low_shift_int _).mpr (h x hx).2) (by
      have : (j : ℝ) ≤ -1 := by norm_cast; omega
      linarith)
  · apply M.price.H_zero_high
    refine M.price.high_iso ?_ i.symm
    exact M.price.high_mono ((M.price.high_shift_int _).mpr (h x hx).1) (by
      have : (1 : ℝ) ≤ j := by norm_cast
      linarith)

def asA {C : Ac} {X Y : C} (i : X ≅ Y) : IsoA X Y :=
  ⟨i.hom,i.inv,i.hom_inv_id,i.inv_hom_id⟩

section

open Probe
variable {C D₂ : DGCat.{0}} [Stable C] [Stable D₂]
  {F : C.triCat ⥤ D₂.triCat}
  {w : (ι → ℚ) → (D₂.triCat ⥤ M.C.triCat)}
  (hw : ∀ x, TriCat.Exact (w x))

theorem path [Fintype ι] [SkyAPI] [PricingAPI]
    (m : M.Good) {d : ι → ℕ} {j : D₂.triCat ⥤ (cat ℚ d M.C).triCat}
    (hj : TriCat.Exact j)
    (sample : ∀ x, Nonempty (w x ≅ j ⋙ eval ℚ d M.C x))
    (price : ∀ τ : ℚ, 0 < τ →
      ∃ (P : Price C.triCat) (Q : Price D₂.triCat),
        P.DirectComplete ∧ Q.DirectComplete ∧ P.Display Q F ∧
        Q.Display (Probe.price d ⟨M.price,m.complete⟩ (fun _ => -1 + τ * Complex.I)) j) :
    letI := m.integral.iMeasured
    (sky hw).Path F := by
  let := m.integral.iMeasured
  refine SkyAPI.path m.complete m.integral.iMeasured_zeroth hj ?_ price
  intro x
  obtain ⟨i⟩ := sample x
  let t := Functor.isoWhiskerRight i (view M)
  exact ⟨{ app := fun X => asA (t.app (D₂.triCat.unpack X))
           natural := fun f => t.hom.naturality f.untri }⟩

end

end CoinSky
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
