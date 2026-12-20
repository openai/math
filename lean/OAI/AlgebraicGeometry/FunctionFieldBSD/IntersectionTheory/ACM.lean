module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Cut
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CMPure
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Push
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Negative
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundExists
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC

/-!
# Cohomology comparison via an acyclic template

Suppose on a Cohen–Macaulay projective surface, lines M,N agreeing on
an ample cut D. Suppose N has no middle cohomology under twisting by D.
Then h⁰(M) ≤ h⁰(N), h²(M) ≤ h²(N), χ(M) ≤ χ(N); same after twisting.

This tool lets us manufacture uniform regularity for lines trivial on a
fixed sufficiently positive cut, given numerical control.
-/

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {k : Type} [Field k] {X Y : Scheme.{0}}
  (f : X ⟶ Sp k) [IsProper f] (hd : X.CMPure 2)
  {D M N : X.Line}

include hd

public theorem eventual_vanish (ha : D.IsAmple) (M : X.Line) :
    ∃ c : ℤ, 0 < c ∧
      (∀ t : ℤ, t ≤ -c → ∀ i : ℤ, i < 2 → (D^t * M).toMod.h f i = 0) ∧
      (∀ t : ℤ, c ≤ t → ∀ i : ℤ, 0 < i → (D^t * M).toMod.h f i = 0) := by
  obtain ⟨b,hb,bnd⟩ := M.vb.exists_bound (ha.polarized f)
  obtain ⟨c,hc,neg⟩ := hd.negative_bound f ha
  refine ⟨b+c+1, by omega, fun t ht i hi => ?_, fun t ht i hi => ?_⟩
  · rw [toMod_mul]
    exact ModSh.h_eq_zero f (neg bnd (by omega) i (by omega))
  · rw [toMod_mul]
    exact ModSh.h_eq_zero f (bnd.regular t (by omega) i hi)

variable {s : X.Raw} {i : Y ⟶ X}
  (hs : D.Reg s) (hr : ∀ x, IsRegular (s x)) (hi : i.IsHypersurface s)
include hs hr hi

private lemma step (L : X.Line) :
    let A := (D⁻¹ * L).toMod.h f
    let B := L.toMod.h f
    let C := (i.lineMap L).toMod.h (i ≫ f)
    B 0 ≤ A 0 + C 0 ∧ A 2 ≤ C 1 + B 2 ∧
    A 0 + C 0 ≤ B 0 + A 1 ∧ C 1 + B 2 ≤ A 2 + B 1 := by
  have := hi.closed
  have := f.noetherian_dom
  have := (i ≫ f).noetherian_dom
  have se := hi.shortExact_cut_vb hs
    (fun x => isRegular_iff_mem_nonZeroDivisors.mp (hr x))
    L.vb (i.map𝒪.isBC_mapLine L)
  obtain ⟨a,b,c,h₀⟩ := se.h_split f (L.fp.twist _) ((i.lineMap L).fp.fwd i)
  intro A B C
  have h (j : ℤ) :
      A j = c (j-1) + a j ∧ B j = a j + b j ∧ C j = b j + c j := by
    unfold A C
    rw [toMod_mul, ← ModSh.h_fwd f (i.lineMap L).fp.qc]
    exact h₀ j
  have d : Order.krullDim Y ≤ (1 : ℕ) := hi.krullDim_le hr (by simpa [one_add_one_eq_two] using hd.dim_le)
  have x : C (-1) = 0 := ModSh.h_neg _ _ (by decide)
  have y : C 2 = 0 := ModSh.h_vanish _ _ d (by decide)
  have hh := And.intro (h (-1)) (And.intro (h 0) (And.intro (h 1) (h 2)))
  norm_num at hh
  omega

/-- Given identical restrictions, h⁰ and h² are bounded by those
of a template having no middle cohomology after twisting. -/
public theorem h_le_of_acm (ha : D.IsAmple)
    (he : (i.lineMap M).Isomorphic (i.lineMap N))
    (hac : ∀ t : ℤ, (D^t * N).toMod.h f 1 = 0) (t : ℤ) :
    (D^t * M).toMod.h f 0 ≤ (D^t * N).toMod.h f 0 ∧
    (D^t * M).toMod.h f 2 ≤ (D^t * N).toMod.h f 2 := by
  have eq (u j : ℤ) :
      (i.lineMap (D^u * M)).toMod.h (i ≫ f) j =
      (i.lineMap (D^u * N)).toMod.h (i ≫ f) j := by
    rw [map_mul, map_mul]
    obtain ⟨e⟩ := isomorphic_iff_equiv.mp ((Isomorphic.refl (i.lineMap (D^u))).mul he)
    exact e.h_eq _ _
  have shift (u : ℤ) (L : X.Line) : D⁻¹ * (D^u * L) = D^(u-1) * L := by
    rw [zpow_sub, zpow_one, mul_comm _ D⁻¹, mul_assoc]
  obtain ⟨c,_,hc,hc'⟩ := eventual_vanish f hd ha M
  constructor
  · obtain ⟨m,hm,ht⟩ := exists_le_le (-c) t
    induction t, ht using Int.leInduction with
    | base =>
      rw [hc m hm 0 (by decide)]
      exact Nat.zero_le _
    | succ u _ ih =>
      have a := (step f hd hs hr hi (D^(u+1) * M)).1
      have b := (step f hd hs hr hi (D^(u+1) * N)).2.2.1
      rw [shift, add_sub_cancel_right] at a b
      rw [eq] at a
      rw [hac, add_zero] at b
      exact a.trans ((Nat.add_le_add_right ih _).trans b)
  · obtain ⟨m,hm,ht⟩ := exists_ge_ge c t
    induction t, ht using Int.leInductionDown with
    | base =>
      rw [hc' m hm 2 (by decide)]
      exact Nat.zero_le _
    | pred u _ ih =>
      have a := (step f hd hs hr hi (D^u * M)).2.1
      have b := (step f hd hs hr hi (D^u * N)).2.2.2
      rw [shift] at a b
      rw [eq] at a
      rw [hac, add_zero] at b
      exact a.trans ((Nat.add_le_add_left ih _).trans b)

end OAI.NumberTheory.Transcendence.LineBundle
