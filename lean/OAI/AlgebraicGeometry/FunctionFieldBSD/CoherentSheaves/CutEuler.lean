module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutFiltration
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
public import OAI.NumberTheory.Transcendence.Geo.QC.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.QC.Push

/-!
# Numerical formulas for cuts

* `euler_cut`: Cartier recurrence.
* `PowFlat.euler`: layers formula; `PowFlat.le_h01`: two-term analogue.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.ModSh

variable {k : Type} [Field k] {X Y : Scheme.{0}} {M : X.Mod} {N : Y.Mod}
  {s : X.Raw} {L : X.Line} {i : Y ⟶ X} {u : Map i.map𝒪 M N}

lemma FP.cutSub [IsLocallyNoetherian X] (hm : M.FP) (hs : L.Reg s) :
    (M.cutSub s).mod.FP := by
  have hu := M.isBC_unit (X.cutι s)
  rw [hs.cut.cutSub_eq_ker hu]
  exact FP.ker _ hm ((hu.fp hm).pushMod _).qc

lemma _root_.AlgebraicGeometry.Scheme.Hom.IsHypersurface.euler_cut
    (hi : i.IsHypersurface s) (hs : L.Reg s)
    (hreg : ∀ x : X, IsSMulRegular (M x) (s x))
    (hu : u.IsBC) (hm : M.FP) (f : X ⟶ Sp k) [IsProper f] :
    M.euler f = (M.twist L⁻¹).euler f + N.euler (i ≫ f) := by
  have := hi.closed
  have := f.noetherian_dom
  have hn := hu.fp hm
  rw [← euler_fwd f hn.qc]
  exact (hi.shortExact_cut hs hreg hu).euler_add f (hm.twist _) (hn.pushMod _)

/-- Two-term partial Euler characteristic. -/
def h01 (M : X.Mod) (f : X ⟶ Sp k) : ℤ :=
  (M.h f 0 : ℤ) - M.h f 1

variable (f : X ⟶ Sp k)

lemma h01_fwd [IsAffineHom i] (hn : N.QC) :
    (N.fwd i).h01 f = N.h01 (i ≫ f) := by
  simp only [h01, h_fwd f hn]

lemma Equiv.h01_eq {P : X.Mod} (e : M.Equiv P) : M.h01 f = P.h01 f := by
  simp only [h01, e.h_eq]

lemma ShortExact.le_h01 [IsProper f] {A C : X.Mod} {a : A.Hom M} {b : M.Hom C}
    (e : ShortExact a b) (hA : A.FP) (hC : C.FP) :
    A.h01 f + C.h01 f ≤ M.h01 f := by
  obtain ⟨_,_,_,h⟩ := e.h_split f hA hC
  have hneg := (h (-1)).2.2
  rw [h_neg _ _ (by decide)] at hneg
  have h₀ := h 0
  have h₁ := h 1
  rw [zero_sub] at h₀
  rw [sub_self] at h₁
  unfold h01
  omega

variable {f}

lemma Sub.bot_h (M : X.Mod) (f : X ⟶ Sp k) (q : ℤ) :
    (⊥ : M.Sub).mod.h f q = 0 :=
  h_eq_zero f (Sub.subsingleton_H_bot M q)

lemma Sub.bot_h01 (M : X.Mod) (f : X ⟶ Sp k) :
    (⊥ : M.Sub).mod.h01 f = 0 := by simp [h01, Sub.bot_h]

lemma Sub.bot_euler (M : X.Mod) (f : X ⟶ Sp k) :
    (⊥ : M.Sub).mod.euler f = 0 := by simp [euler, Sub.bot_h]

namespace PowFlat

variable {d : ℕ} (hm : M.PowFlat s d) (hs : L.Reg s) (hi : i.IsHypersurface s)
  (hu : u.IsBC) (hM : M.FP)
include hm hs hi hu hM

lemma euler (f : X ⟶ Sp k) [IsProper f] :
    M.euler f = ∑ a ∈ Finset.range d,
      (N.twist (i.lineMap L ^ (-(a:ℤ)))).euler (i ≫ f) := by
  have := hi.closed
  have := f.noetherian_dom
  have e := Finset.sum_range_sub' (fun a => (M.cutSub (s^a)).mod.euler f) d
  rw [hm.cutSub_last, pow_zero, cutSub_one, Sub.bot_euler, sub_zero,
    (Sub.topEquiv M).euler_eq] at e
  refine e.symm.trans (Finset.sum_congr rfl fun a ha => ?_)
  obtain ⟨_, he⟩ := hm.shortExact_layer hs hi hu (Finset.mem_range.mp ha)
  have hn := (hu.fp hM).twist (i.lineMap L ^ (-(a:ℤ)))
  rw [← euler_fwd f hn.qc, sub_eq_iff_eq_add']
  exact he.euler_add f (hM.cutSub (hs.pow _)) (hn.pushMod i)

lemma le_h01 (f : X ⟶ Sp k) [IsProper f] :
    ∑ a ∈ Finset.range d, (N.twist (i.lineMap L ^ (-(a:ℤ)))).h01 (i ≫ f) ≤ M.h01 f := by
  have := hi.closed
  have := f.noetherian_dom
  have e := Finset.sum_range_sub' (fun a => (M.cutSub (s^a)).mod.h01 f) d
  rw [hm.cutSub_last, pow_zero, cutSub_one, Sub.bot_h01, sub_zero,
    (Sub.topEquiv M).h01_eq] at e
  rw [← e]
  refine Finset.sum_le_sum fun a ha => ?_
  obtain ⟨_, he⟩ := hm.shortExact_layer hs hi hu (Finset.mem_range.mp ha)
  have hn := (hu.fp hM).twist (i.lineMap L ^ (-(a:ℤ)))
  rw [← h01_fwd f hn.qc, le_sub_iff_add_le']
  exact he.le_h01 f (hM.cutSub (hs.pow _)) (hn.pushMod i)

end PowFlat
end OAI.NumberTheory.Transcendence.ModSh

namespace OAI.NumberTheory.Transcendence.ModSh.VB

variable {k : Type} [Field k] {X : Scheme.{0}} {s : X.Raw} {L : X.Line}
  {d : ℕ} {hd : 1 ≤ d}
  {M : (X.thick s d).Mod} {N : (X.thick s 1).Mod}
  {u : Map (X.thickIncl s hd).map𝒪 M N}
  (hM : M.VB) (hs : L.Reg s) (hn : ∀ x, IsRegular (s x))
  (hu : u.IsBC) (f : X ⟶ Sp k) [IsProper (X.thickι s d ≫ f)]

include hM hs hn hu

lemma euler_thick :
    M.euler (X.thickι s d ≫ f) =
      ∑ a ∈ Finset.range d, (N.twist ((X.thickι s 1).lineMap L ^ (-(a:ℤ)))).euler
        (X.thickι s 1 ≫ f) := by
  rw [(hM.powFlat (hs.thick d) hn).euler (hs.pull _) (hs.thickIncl_one hd) hu hM.fp,
    ← Category.assoc, thickIncl_ι, thickIncl_lineMap]

lemma le_h01_thick :
    ∑ a ∈ Finset.range d, (N.twist ((X.thickι s 1).lineMap L ^ (-(a:ℤ)))).h01
      (X.thickι s 1 ≫ f) ≤ M.h01 (X.thickι s d ≫ f) := by
  have h := (hM.powFlat (hs.thick d) hn).le_h01 (hs.pull _)
    (hs.thickIncl_one hd) hu hM.fp (X.thickι s d ≫ f)
  rwa [← Category.assoc, thickIncl_ι, thickIncl_lineMap] at h

end OAI.NumberTheory.Transcendence.ModSh.VB
