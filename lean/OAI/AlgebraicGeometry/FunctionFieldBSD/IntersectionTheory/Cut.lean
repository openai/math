module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Basic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutEuler
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

/-!
# Degree on a cut
-/

public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.Hom.IsHypersurface

variable {k : Type} [Field k] {X Y : Scheme.{0}} {i : Y ⟶ X}
    {L : X.Line} {s : X.Raw} (hi : i.IsHypersurface s)
    (hs : L.Reg s) (hr : ∀ x, IsRegular (s x))
    (f : X ⟶ Sp k) [IsProper f]
include hi hs hr

open LineBundle

lemma euler_line_cut (K : X.Line) :
    K.euler f = (L⁻¹ * K).euler f + (i.lineMap K).euler (i ≫ f) := by
  simp only [euler, toMod_mul]
  exact hi.euler_cut (M := K.toMod) hs (fun x => (hr x).1) (i.map𝒪.isBC_mapLine K) K.fp f

lemma euler_one_cut :
    (1 : X.Line).euler f = L⁻¹.euler f + (1 : Y.Line).euler (i ≫ f) := by
  simpa using hi.euler_line_cut hs hr f 1

lemma degree_eq_euler (hd : Order.krullDim X ≤ 1) :
    L.degree f = (1 : Y.Line).euler (i ≫ f) := by
  rw [← neg_neg (L.degree f), ← degree_inv f hd, degree, hi.euler_one_cut hs hr f]
  abel

lemma inter_eq_degree (hd : Order.krullDim X ≤ 2) (K : X.Line) :
    L.inter f K = (i.lineMap K).degree (i ≫ f) := by
  rw [← neg_neg (L.inter f K), ← inv_inter f hd]
  simp only [inter, degree]
  rw [hi.euler_line_cut hs hr f K, hi.euler_one_cut hs hr f]
  abel

omit hs

lemma not_isMax (y : Y) : ¬ IsMax (i y) := by
  intro hy
  have h0 : Ring.KrullDimLE 0 (X.Os (i y)) := by
    rw [Ring.krullDimLE_iff]
    exact (ringKrullDim_stalk_eq_coheight _).le.trans (by rw [Order.coheight_eq_zero.mpr hy]; simp)
  obtain ⟨n,hn⟩ := show IsNilpotent (s (i y)) from
    Ring.KrullDimLE.isNilpotent_iff_mem_nonunits.mpr (hi.nonunit y)
  exact ((hr _).pow n).ne_zero hn

lemma krullDim_le {n : ℕ} (hd : Order.krullDim X ≤ n+1) : Order.krullDim Y ≤ n := by
  have := hi.closed
  rw [Order.krullDim_eq_iSup_height]
  refine iSup_le fun y => ?_
  rw [← i.height_of_isClosedImmersion]
  obtain ⟨x,hx⟩ := not_isMax_iff.mp (hi.not_isMax hr y)
  have h : (↑(Order.height (i y) + 1) : WithBot ℕ∞) ≤ ↑((n : ℕ∞) + 1) :=
    (WithBot.coe_le_coe.mpr (Order.height_add_one_le hx)).trans
      ((Order.height_le_krullDim x).trans (by simpa using hd))
  rw [WithBot.coe_le_coe, ENat.add_le_add_iff_right (by simp)] at h
  exact_mod_cast h

end AlgebraicGeometry.Scheme.Hom.IsHypersurface
