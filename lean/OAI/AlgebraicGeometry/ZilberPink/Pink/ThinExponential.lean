module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.NegativeExponential
public import OAI.AlgebraicGeometry.ZilberPink.Pink.MumfordTateTest
public import OAI.AlgebraicGeometry.ZilberPink.Pink.SpecialDimension
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.InitialConditions

/-!
# Thin criterion via exponentials
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Module QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Hodge

lemma thin_bound {G R : QGrp} (h : Hodge (G.pair R)) (p : h.Types)
    {h₁ : Hodge G} {h₂ : Hodge R} (e : ∀ t, h₁ t = fst (h t)) (f : ∀ t, h₂ t = snd (h t))
    {d} (thin : Boundary.Thin h₁ h₂ d) :
    finrank ℂ (h.pitch fst) ≤ d := by
  obtain ⟨H,c,r,m,v⟩ := thin
  have k (g) (hg : g ∈ h.mumfordTate.inside) : (fst g,snd g) ∈ H :=
    h.paint (H.comap (fst.hom.prod snd.hom)) (c.preimage (fst.regular.prodMk snd.regular))
      (fun σ x hx => by
        change (fst _, snd _) ∈ H
        rw [fst.gal,snd.gal]
        exact r _ _ _ hx)
      (fun t => by change (fst _,snd _) ∈ H; rw [← e, ← f]; exact m t) hg
  let L := h.pitch fst
  let g (X : L) := (G.pair R).ex X.val
  let b (X : L) := snd (g X)
  have z (X : L) : fst (g X) = 1 := by
    rw [show g X = _ from rfl,fst.map_ex,(show fst.d _ = 0 from X.property.2),G.ex_zero]
  have i : Function.Injective b :=
    fun X Y w => Subtype.ext (ex_inj p X.property.1.2 Y.property.1.2
      (pair_ext ((z X).trans (z Y).symm) w))
  have n (X : L) (t : ℂˣ) :
      h₂ (t,1) * b X * (h₂ (t,1))⁻¹ = b (t.val • X) := by
    unfold b
    rw [f, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg snd.hom (conj_night p t X.property.1.2)
  have w (X : L) (nx : X ≠ 0) : Boundary.Candidate H h₂ (b X) := by
    refine ⟨z X ▸ k _ (h.mumfordTate.ex_mem X.property.1.1), ?_, ?_⟩
    · have a : b 0 = 1 := by simp [b,g]
      rw [← a]
      exact i.ne nx
    · rw [n]
      change snd ((G.pair R).ex ((2:ℂ) • X.val)) = _
      rw [show (2:ℂ) • X.val = (2 : ℕ) • X.val by rw [two_smul,two_smul], QGrp.ex_nsmul,map_pow]
  change finrank ℂ L ≤ d
  rcases subsingleton_or_nontrivial L with _|_
  · rw [finrank_zero_of_subsingleton]; exact d.zero_le
  obtain ⟨X,nx⟩ := exists_ne (0 : L)
  obtain ⟨rfl,q⟩ := v _ (w X nx)
  refine finrank_le_one_iff.mpr ⟨X,fun Y => ?_⟩
  by_cases ny : Y = 0
  · exact ⟨0,by rw [ny,zero_smul]⟩
  obtain ⟨t,a⟩ := q _ (w Y ny)
  exact ⟨t.val,i ((n X t).symm.trans a)⟩
