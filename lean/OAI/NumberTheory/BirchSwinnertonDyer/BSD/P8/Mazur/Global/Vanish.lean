module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef.Tack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Survey

/-!
# Residual and local vanishing
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Global

open Common Coef P6 Brand Length
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

open Multiplicative IsLocalRing
/-! ### The local cyclotomic kernel has no invariants on p-torsion -/

lemma not_index (H : Subgroup ℤ_[p]ˣ) : H.index ≠ p.val^2 - 1 := by
  intro e
  have hp := p.prop.two_le
  have hu : IsUnit (H.index : ℤ_[p]) := by
    rw [e, ← notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
    push_cast [show 1 ≤ p.val^2 by nlinarith]
    simp
  have le : (reduce p).ker ≤ H := by
    intro x hx
    obtain ⟨y, rfl⟩ := of_reduce p hx
    obtain ⟨z,hz⟩ := hu.dvd (a := y.toAdd)
    have : y = (ofAdd z)^H.index := toAdd.injective (by simpa [nsmul_eq_mul])
    rw [this, map_pow]
    exact H.pow_index_mem _
  have h := (H.map (reduce p)).index_dvd_card
  rw [Subgroup.index_map_eq H (surj_ρ p (rad p)) le, e, card_Δ] at h
  have hi := Nat.le_of_dvd (period_pos p) h
  unfold period at hi
  have : p.val + 1 < p.val^2 := by nlinarith
  split at hi <;> omega

variable {E : EC ℚ} (h : Transitive E p)

include h

open MulAction in
lemma vanishes (x : E.pts (Pond p)) (hx : p.val • x = 0)
    (ha : ∀ g, hereκ p g = 1 → oar E p g x = x) : x = 0 := by
  by_contra hn
  let := MulAction.compHom (E.pts (Pond p)) (oar E p)
  let H := stabilizer (GalAbs ℚ_[p]) x
  apply not_index (H.map (hereκ p).toMonoidHom)
  rw [H.index_map_eq (Hull.here_onto p) ha, index_stabilizer]
  let T := ntors (E.pts (Pond p)) p.val
  have he : orbit (GalAbs ℚ_[p]) x = (T : Set _) \ {0} := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      refine ⟨show p.val • oar E p g x = 0 by rw [← map_nsmul, hx, map_zero], ?_⟩
      exact (map_ne_zero_iff _ (send_inj _)).mpr hn
    · rintro ⟨hy,hyn⟩
      exact h x y hn hyn hx hy
  rw [he, Set.ncard_sdiff_singleton_of_mem T.zero_mem, ← Nat.card_coe_set_eq]
  change Nat.card T - _ = _
  rw [E.card_ntors, E.dim_eq_one, mul_one]

public lemma no_invariants {R : Type} [CommRing R]
    {D : CRep R (GalAbs ℚ_[p])} (s : Slots p (hereκ p) (oar E p) D) :
    Subsingleton D.invariants := by
  refine (subsingleton_of_forall_eq 0 fun d => Subtype.ext (s.ext fun a => ?_))
  let x := s.slot a d
  rw [ZeroMemClass.coe_zero, map_zero]
  obtain ⟨n, hn⟩ := s.tiny a d
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ', mul_smul] at hn
    refine ih (vanishes h (p.val^n • x) hn fun g hg => ?_)
    have := s.act a g d
    rw [hg, div_one, d.property] at this
    rw [map_nsmul]
    exact congrArg _ this.symm

/-! ### Residual invariants of the crew -/

omit h

open PowerSeries _root_.Matrix Matrix

variable {S : Finset Primes} {hs : E.Eligible p S} {τ : Branch p}

def stamp : Crew hs τ →+ Lattice E p where
  toFun x i := constantCoeff (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma stamp_gal (x : Crew hs τ) (g : GalAbs ℚ) (hg : cyc ℚ p g = 1) :
    stamp ((Crew hs τ).ρ (GalS.proj ℚ S g) x) = E.cof.act p g *ᵥ stamp x := by
  have hw : Patch.wind τ g = 1 := by simp [Patch.wind, Brand.gal, hg]
  funext i
  change constantCoeff (∑ j, (Patch.wind τ g * C (E.cof.act p g i j)) * x j) =
    ∑ j, E.cof.act p g i j * constantCoeff (x j)
  simp [hw]

lemma stamp_red (x : Crew hs τ) :
    tv E p 1 (stamp x) = 0 ↔ ∀ i, ¬ IsUnit (x i) := by
  simp only [isUnit_iff_constantCoeff]
  simp only [← notMem_maximalIdeal, not_not,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  change E.tateCofEquiv p (stamp x) 1 = 0 ↔ ∀ i, (p.val : ℤ_[p]) ∣ stamp x i
  rw [Tate.apply_eq_zero_iff, pow_one, (E.tateCofEquiv p).surjective.exists]
  simp only [← map_nsmul, (E.tateCofEquiv p).injective.eq_iff]
  constructor
  · rintro ⟨w,hw⟩ i
    rw [← hw]; exact ⟨w i, nsmul_eq_mul ..⟩
  · intro hi
    choose y hy using hi
    exact ⟨y, funext fun i => (nsmul_eq_mul ..).trans (hy i).symm⟩

include h

public theorem residual (x : Crew hs τ)
    (hx : ∀ g i, ¬ IsUnit ((Crew hs τ).coboundary x g i)) : ∀ i, ¬ IsUnit (x i) := by
  let y := tv E p 1 (stamp x)
  rw [← stamp_red]
  apply (map_eq_zero_iff _ (send_inj (plunge (p := p)))).mp
  refine vanishes h (send plunge y) ?_ (fun g hg => ?_)
  · rw [← map_nsmul]
    have : p.val • y = 0 := by simpa using pow_tv 1 (stamp x)
    rw [this, map_zero]
  · let σ := (ratPlace p).loc g
    have eq : σ • y = y := by
      have := (stamp_red _).mpr (hx (GalS.proj ℚ S σ))
      rwa [CRep.coboundary_apply, map_sub, map_sub, sub_eq_zero, stamp_gal _ σ hg, tv_act] at this
    calc
      _ = send plunge (σ • y) := (E.mapPts_galRestrict (ratPlace p).prolong g y).symm
      _ = _ := congrArg _ eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Global
