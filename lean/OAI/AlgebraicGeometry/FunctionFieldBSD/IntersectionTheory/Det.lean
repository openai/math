module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Filter
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.VB
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Determinant
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-!
# Degree via determinant
-/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh

variable {k : Type} [Field k] {X : Scheme.{0}} {A B C : X.Mod}
  {i : A.Hom B} {p : B.Hom C} {r s : ℕ}

public lemma degree_self (f : X ⟶ Sp k) : X.𝒪.self.degree f 1 = 0 := by
  simp [degree]

public lemma ShortExact.degree_add (f : X ⟶ Sp k) [IsProper f] (h : ShortExact i p)
    (ha : A.FP) (hc : C.FP) (r s : ℕ) :
    B.degree f (r+s) = A.degree f r + C.degree f s := by
  unfold degree
  rw [h.euler_add f ha hc, Nat.cast_add]
  ring

public lemma VBOfRank.degree_zero (f : X ⟶ Sp k) [IsProper f] (hv : B.VBOfRank 0) :
    B.degree f 0 = 0 := by
  have := (dimInvariant_euler f).zero hv.fp (fun x _ =>
    (B.length_zero_iff x).mp (by simp [hv.length]))
  simp [degree, this]

variable (f : X ⟶ Sp k) (hd : Order.krullDim X ≤ 1)
include hd

public lemma ShortExact.degree_det [IsProper f] (h : ShortExact i p)
    (ha : A.VBOfRank r) (hc : C.VBOfRank s) :
    (B.exterior (r+s)).degree f 1 =
      (A.exterior r).degree f 1 + (C.exterior s).degree f 1 := by
  let e := detExact i p h.inj h.exact h.surj ha.exists_basis hc.exists_basis rfl
  rw [← e.degree_eq f 1, add_comm]
  simpa using ha.exterior_top.degree_tensor f hd hc.exterior_top

variable [IsIntegral X] [IsProjective f] (reg : ∀ x, IsRegularLocalRing (X.Os x))
include reg

public theorem VBOfRank.degree_exterior_top (hv : B.VBOfRank r) :
    (B.exterior r).degree f 1 = B.degree f r := by
  have := IsProjective.isProper f
  have := f.noetherian_dom
  obtain ⟨_, h⟩ := IsProjective.exists_isAmple f
  induction r generalizing B with
  | zero =>
    rw [B.exteriorZero.degree_eq f, degree_self, hv.degree_zero f]
  | succ r ih =>
    obtain ⟨A, C, _, _, se, ha, hc⟩ := hv.exists_line_quotient hd reg h
    rw [se.degree_det f hd ha hc, ih ha, C.exteriorOne.degree_eq f,
      se.degree_add f ha.fp hc.fp r 1]

public theorem VBOfRank.degree_det_line (hv : B.VBOfRank r)
    {L : X.Line} (e : (B.exterior r).Equiv L.toMod) :
    L.degree f = B.degree f r := by
  rw [← degree_line, ← e.degree_eq f, hv.degree_exterior_top f hd reg]

end OAI.NumberTheory.Transcendence.ModSh
