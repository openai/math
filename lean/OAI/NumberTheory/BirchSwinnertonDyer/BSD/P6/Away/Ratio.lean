module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Away.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.Weight

/-!
# Off-diagonal local determinant formula
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Away
open Common CRep Modular
open Inertia (weir)

variable {p q : Nat.Primes}

section
variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
    {Y : CRep ℚ_[p] (GalAbs F)} (L : Y.ZLattice p)

/-- Change to rational coefficients on coinvariants. -/
def ashMap : (L.T ⧸ L.T.soot) →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] (Y ⧸ Y.soot) :=
  L.T.soot.mapQ Y.soot L.inc.hom (L.T.soot_le fun g hg x => by
    rw [Submodule.mem_comap, map_sub, L.inc.comm]
    exact Y.mem_soot hg _)

theorem ashMap_mk (x : L.T) :
    ashMap L (L.T.soot.mkQ x) = Y.soot.mkQ (L.inc x) := rfl

theorem ashMap_action (g : GalAbs F) (x : L.T ⧸ L.T.soot) :
    ashMap L (L.T.ash g x) = Y.ash g (ashMap L x) := by
  obtain ⟨x,rfl⟩ := L.T.soot.mkQ_surjective x
  rw [ash_mkQ, ashMap_mk, ashMap_mk, ash_mkQ, L.inc.comm]


private lemma clear {y : Y} (hy : y ∈ Y.soot) :
    ∃ (n : ℕ), ∃ x ∈ L.T.soot, L.inc x = (p.val^n : ℕ) • y := by
  refine Submodule.iSup_induction (motive := fun y =>
    ∃ (n : ℕ), ∃ x ∈ L.T.soot, L.inc x = (p.val^n : ℕ) • y) _ hy ?_ ?_ ?_
  · rintro g _ ⟨z,rfl⟩
    obtain ⟨n,x,h⟩ := L.invertsP.surj z
    exact ⟨n,_, L.T.mem_soot g.2 x, by
      rw [map_sub, L.inc.comm, h, map_nsmul, ← smul_sub]; rfl⟩
  · exact ⟨0,0, L.T.soot.zero_mem, by simp⟩
  · rintro y z ⟨n,x,hx,e⟩ ⟨m,t,ht,f⟩
    exact ⟨m+n,_, add_mem (nsmul_mem hx (p.val^m)) (nsmul_mem ht (p.val^n)), by
      rw [map_add, map_nsmul, map_nsmul, e, f, ← mul_smul, ← mul_smul,
          mul_comm (p.val^n), pow_add, smul_add]⟩

theorem ashMap_inverts : InvertsP (ashMap L) where
  surj y := by
    obtain ⟨y,rfl⟩ := Y.soot.mkQ_surjective y
    obtain ⟨n,x,e⟩ := L.invertsP.surj y
    exact ⟨n, L.T.soot.mkQ x, by rw [ashMap_mk, e, map_nsmul]⟩
  ker {x} hx := by
    obtain ⟨x,rfl⟩ := L.T.soot.mkQ_surjective x
    rw [ashMap_mk] at hx
    obtain ⟨n,y,hy,e⟩ := clear L ((Submodule.Quotient.mk_eq_zero _).mp hx)
    rw [← map_nsmul] at e
    exact ⟨n, by
      rw [← map_nsmul, ← L.injective e]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hy⟩
end

variable {Y : CRep ℚ_[p] (Gq q)} (L : Y.ZLattice p)

def glenMap : glen L.T →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] glen Y :=
  L.inc.hom.restrict (by
    intro x hx
    exact (mem_glen Y _).mpr (fun g hg => by rw [← L.inc.comm, (mem_glen L.T x).mp hx _ hg]))

theorem glenMap_inverts : InvertsP (glenMap L) where
  surj y := by
    obtain ⟨n,x,e⟩ := L.invertsP.surj y
    have hx : x ∈ glen L.T :=
      (mem_glen L.T x).mpr fun g hg => L.injective (by
        rw [L.inc.comm, e, map_nsmul, (mem_glen Y _).mp y.2 _ hg])
    exact ⟨n,⟨x,hx⟩,Subtype.ext e⟩
  ker {x} hx := by
    have h : L.inc x.val = 0 := congrArg Subtype.val hx
    have : x = 0 := Subtype.ext (L.injective (by simpa using h))
    exact ⟨0, by simp [this]⟩

private lemma index {A V : Type} [AddCommGroup A] [Module ℤ_[p] A]
    [Module.Finite ℤ_[p] A] [AddCommGroup V] [Module ℚ_[p] V]
    (j : A →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] V)
    (u : Module.End ℤ_[p] A) (w : Module.End ℚ_[p] V)
    (h : InvertsP j) (d : LinearMap.det w ≠ 0) (e : ∀ x, j (u x) = w (j x)) :
    Finite (LinearMap.ker u) ∧ Finite (A ⧸ LinearMap.range u) ∧
      (alog p (A ⧸ LinearMap.range u) : ℤ) - alog p (LinearMap.ker u) =
        (LinearMap.det w).valuation := by
  have := h.finite
  have a := ZWeight.fredholm h u w e (LinearMap.equivOfDetNeZero _ d).bijective
  exact ⟨a.ker, a.coker, a.val⟩

variable (Y) in
/-- Euler determinant for the Tate dual, computed on coinvariants. -/
def mill : ℚ_[p] :=
  LinearMap.det (1 - (q.val : ℚ_[p])⁻¹ • Y.ash (Fq q))

open _root_.LinearMap (det)

omit L in
private lemma mill_weir (hne : p ≠ q) (h : mill Y ≠ 0) :
    det (weir Y) ≠ 0 ∧ (det (weir Y)).valuation = (mill Y).valuation := by
  have hz : (q.val : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr q.2.ne_zero
  have u : weir Y = -(q.val : ℚ_[p]) • (1 - (q.val : ℚ_[p])⁻¹ • Y.ash (Fq q)) := by
    rw [neg_smul (q.val : ℚ_[p]) (1 - (q.val : ℚ_[p])⁻¹ • Y.ash (Fq q)),
      smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul, neg_sub]
    rfl

  rw [u, LinearMap.det_smul]
  have cop := (Nat.coprime_primes p.2 q.2).mpr (fun e => hne (Subtype.ext e))
  have v : Padic.valuation (q.val : ℚ_[p]) = 0 := by
    rw [Padic.valuation_natCast, padicValNat.eq_zero_of_not_dvd (p.2.coprime_iff_not_dvd.mp cop)]
    norm_num
  have hv (d : ℕ) := pow_ne_zero d (neg_ne_zero.mpr hz)
  refine ⟨mul_ne_zero (hv _) h, ?_⟩
  unfold mill at h ⊢
  have vn : Padic.valuation (-(q.val : ℚ_[p])) = 0 := by
    have h2 := congrArg Padic.valuation (neg_sq (q.val : ℚ_[p]))
    rw [Padic.valuation_pow, Padic.valuation_pow, v] at h2
    omega
  rw [Padic.valuation_mul (hv _) h, Padic.valuation_pow, vn,
    mul_zero, zero_add]

theorem ratio (hne : p ≠ q)
    (h : det (ledge Y) ≠ 0) (h' : mill Y ≠ 0) :
    (alog p L.T.H1 : ℤ) - alog p (L.T.H 2) =
      (det (ledge Y)).valuation - (mill Y).valuation := by
  obtain ⟨d,e⟩ := mill_weir hne h'
  have ia := index _ (weir L.T) _ (ashMap_inverts L) d (by
    intro x
    unfold weir
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smulₛₗ, map_natCast, ashMap_action])
  have comm (x : glen L.T) : glenMap L (ledge L.T x) = ledge Y (glenMap L x) := by
    apply Subtype.ext
    change L.inc (x.val - L.T.ρ _ x) = L.inc x.val - Y.ρ _ _
    rw [map_sub, L.inc.comm]
    rfl
  have ig := index _ _ _ (glenMap_inverts L) h comm

  have := (glenMap_inverts L).finite
  have : Subsingleton (LinearMap.ker (ledge L.T)) :=
    ⟨fun x y => Subtype.ext ((glenMap_inverts L).injective
      ((LinearMap.equivOfDetNeZero _ h).injective (by
        change ledge Y _ = ledge Y _
        rw [← comm, ← comm, LinearMap.mem_ker.mp x.2, LinearMap.mem_ker.mp y.2])))⟩
  rw [balance L.T hne ig.2.1 ia.1, ia.2.2, ← ig.2.2, e, alog_unique _ (LinearMap.ker _),
    Nat.cast_zero, sub_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Away
