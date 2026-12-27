module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Primitive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Promotion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LeftExact

/-!
# Arithmetic bounds from lift periods of the mark
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open Common Common.Hodge CategoryTheory

variable {A B : Coeff}

/-- The extension onto the unit admits lifts of the unit period:
diagonally in crystalline φ-fixed vectors; away in invariants. -/
structure Warm (π : B ⟶ Coeff.unit) : Prop where
  period_lift (p) :
    ∃ d : Cris (base p) (B.localRep p).V, Cris.phi (base p) _ d = d ∧
      (Cris.map (base p) (π.localV p) d).val = Periods.pure p _ (Pi.single () 1)
  fixed_lift (p ℓ) : ℓ ≠ p →
    ∃ y, (π.atPrimeV p ℓ).hom y = Pi.single () 1 ∧ ∀ g, (B.atPrime p ℓ).V.ρ g y = y

namespace Warm

section
variable {p : Nat.Primes} {K : Base p}
  {V W T : CRep ℚ_[p] (GalAbs K)} {i : V ⟶ W} {π : W ⟶ T}

-- Subtract the lifted period from an arbitrary lift. The difference lies
-- wholly in the kernel coefficient and is the required primitive there.
private lemma subtract
    (hex : Function.Injective i.hom ∧ Function.Exact i.hom π.hom ∧ Function.Surjective π.hom)
    (x : T) (hx : ∀ g, T.ρ g x = x) (d : Cris K W)
    (hd : (Cris.map K π d).val = Periods.pure p _ x) :
    ∃ y c, π.hom y = x ∧ (∀ g, W.ρ g y - y = i.hom (c g)) ∧ HasPrimitive .cris K V c := by
  obtain ⟨y,rfl⟩ := hex.2.2 x
  choose c hc using fun g => (hex.2.1 (W.ρ g y - y)).mp
    (by rw [map_sub, π.comm, hx, sub_self])
  rw [D.val_map] at hd
  obtain ⟨b,hb⟩ := (Periods.map_leftExact hex.1 hex.2.1 (Periods.pure p W y - d.val)).mp
    (by rw [map_sub, Periods.map_pure, hd, sub_self])
  refine ⟨y,c,rfl,fun g => (hc g).symm, b, ?_, ?_⟩
  · intro l
    obtain ⟨r,rfl⟩ := LinearMap.dualMap_surjective_of_injective hex.1 l
    change Periods.map p i.hom b r ∈ _
    rw [hb]
    exact (Kind.cris.ring p).sub_mem ((Kind.cris.ring p).algebraMap_mem _) (d.property.2 _)
  · intro g
    apply Periods.map_injective hex.1
    rw [map_sub, Periods.map_pure, hc,
      ← Periods.gal_map K V W g i.hom (i.comm g), hb, map_sub, d.property.1 g,
      Periods.gal_pure, map_sub, sub_sub_sub_cancel_right]

end

variable {i : A ⟶ B} {π : B ⟶ Coeff.unit}
  (h : Warm π) (s : Matrix.Splitting i.matrix π.matrix)

include h s

private lemma primitive_lift (p : Nat.Primes)
    (x) (hx : x ∈ Set.range (Pi.basisFun ℚ_[p] Coeff.unit.ι)) :
    ∃ y c, (π.localV p).hom y = x ∧
      (∀ g, (B.localRep p).V.ρ g y - y = (i.localV p).hom (c g)) ∧
      HasPrimitive .cris (base p) (A.localRep p).V c := by
  obtain ⟨⟨⟩,rfl⟩ := hx
  obtain ⟨d,-,hd⟩ := h.period_lift p
  rw [Pi.basisFun_apply]
  refine subtract (V_exact s p p) _ (fun g => ?_) d hd
  rw [(v_act_one_iff g).mpr rfl]; rfl

lemma admits {p} {K : Base p} {k : Kind} (hk : Kind.cris.ring p ≤ k.ring p)
    (ha : IsAdm k K ((A.localRep p).V.res K.iota)) :
    IsAdm k K ((B.localRep p).V.res K.iota) := by
  rw [← K.res_base] at ha ⊢
  refine ha.extension ((i.localV p).res _) (π.localV p).hom
    (V_exact s p p).2.1.linearMap_ker_eq.le (Pi.basisFun ℚ_[p] Coeff.unit.ι).span_eq ?_
  intro x hx
  obtain ⟨y,c,hy,hc,hu⟩ := h.primitive_lift s p x hx
  exact ⟨y,_,hy,fun _ => hc _,(hu.mono hk).res K K.base_le⟩

private lemma potential {p}
    (ha : IsPotST (base p) (A.localRep p).V) : IsPotST (base p) (B.localRep p).V := by
  obtain ⟨L,hl,e⟩ := ha
  rw [L.res_base] at e
  exact ⟨L,hl,by rw [L.res_base]; exact h.admits s (BDR.cris_le_st p) e⟩

lemma goodAt {p} (ha : A.GoodAt p) : B.GoodAt p := by
  refine ha.extension s ?_ fun ℓ hne _ => h.fixed_lift p ℓ hne
  exact h.admits s (K := base p) le_rfl (goodAt_iff_rational.mp ha).1

lemma sound (ha : A.Sound) : B.Sound where
  weights := by
    obtain ⟨n,hw⟩ := ha.weights
    exact ⟨n, hw.extension ((DRWeights.trivial _).mono le_rfl (Int.natCast_nonneg n)) s
      (fun p => h.potential s (drWeights_iff_hodge.mp hw p).1)⟩
  eventually_goodAt := ha.eventually_goodAt.mono (fun _ => h.goodAt s)
  ramBounded p := (ha.ramBounded p).extension (.trivial _ p) s

end Warm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
