module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Signs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Monodromy

/-! # Toric conductor -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}


open CategoryTheory MeasureTheory
variable (χ : Gp p →ₜ* ℤ) (ℓ : Nat.Primes)

/-- Trivial sign on inertia. -/
def calm : Prop := ∀ g ∈ localInertia ℚ_[p], χ g = 1

/-- Monodromy correction. -/
def ripple : ℤ := open scoped Classical in if calm χ then 1 else 0

private lemma sign_dim : finrank ℚ_[ℓ] (signLine p χ ℓ) = 1 :=
  finrank_self _

private lemma sign_source (hne : ℓ ≠ p) (g) (hg : g ∈ localInertia ℚ_[p]) (x : ℚ_[ℓ]) :
    ((signLine p χ ℓ).tateTwist ℓ 1).ρ g x = (χ g : ℚ_[ℓ]) * x := by
  simpa [smul_eq_mul] using signLine_twist_ρ χ hne 1 (WeilP.inertia p ⟨g,hg⟩) x

section

variable (V : CRep ℚ_[ℓ] (Gp p))
variable (i : (signLine p χ ℓ).tateTwist ℓ 1 ⟶ V) (f : V ⟶ signLine p χ ℓ)
variable (hi : Function.Injective i.hom) (he : Function.Exact i.hom f.hom)
variable (hne : ℓ ≠ p)

include he hne

private lemma unip (g) (hg : g ∈ localInertia ℚ_[p]) (hc : χ g = 1) :
    IsNilpotent (V.ρ g - 1) := by
  refine ⟨2, LinearMap.ext (fun x => ?_)⟩
  have h : f.hom ((V.ρ g - 1) x) = 0 := by
    rw [LinearMap.sub_apply, End.one_apply, map_sub, f.comm, signLine_ρ,
      hc, Int.cast_one, one_mul, sub_self]
  obtain ⟨y,hy⟩ := (he _).mp h
  rw [pow_two, End.mul_apply, ← hy, LinearMap.sub_apply, ← i.comm, sign_source χ ℓ hne _ hg,
    hc, Int.cast_one, one_mul, End.one_apply, sub_self, LinearMap.zero_apply]

include hi

omit hi he hne in
private lemma sign_zero (g) (hg : χ g ≠ 1) (x : ℚ_[ℓ]) (h : (χ g : ℚ_[ℓ]) * x = x) : x = 0 := by
  by_contra hx
  have : (χ g : ℚ_[ℓ]) = 1 := mul_right_cancel₀ hx (h.trans (one_mul x).symm)
  apply hg
  exact_mod_cast this

private lemma storm_zero (g) (hg : g ∈ localInertia ℚ_[p]) (hc : χ g ≠ 1)
    (x : V) (h : V.ρ g x = x) : x = 0 := by
  have hf : f.hom x = 0 :=
    sign_zero χ ℓ g hc _ ((f.comm g x).symm.trans (congrArg _ h))
  obtain ⟨y,rfl⟩ := (he _).mp hf
  have hy := hi ((i.comm g y).trans h)
  rw [sign_source χ ℓ hne g hg] at hy
  have : y = 0 := sign_zero χ ℓ g hc y hy
  rw [this, map_zero]

private lemma calm_rank (hc : calm χ)
    (h : ∀ x, (∀ᶠ g : localInertia ℚ_[p] in 𝓝 1, V.ρ g x = x) → f.hom x = 0) :
    finrank ℚ_[ℓ] (V.ρ.pull (localInertia ℚ_[p]).subtype).invariants = 1 := by
  have hr : (V.ρ.pull (localInertia ℚ_[p]).subtype).invariants = LinearMap.range i.hom := by
    ext x
    constructor
    · intro hx; exact (he _).mp (h _ (Eventually.of_forall hx))
    · rintro ⟨y,rfl⟩ g
      change V.ρ g (i.hom y) = _
      rw [← i.comm, sign_source χ ℓ hne _ g.property, hc _ g.property, Int.cast_one, one_mul]
  rw [hr, LinearMap.finrank_range_of_inj hi]; exact sign_dim χ ℓ

end


variable (A : ∀ ℓ : Nat.Primes, CRep ℚ_[ℓ] (Gp p)) [Module.Finite ℚ_[ℓ] (A ℓ)]
  [IsModuleTopology ℚ_[ℓ] (A ℓ)]

open scoped Classical

private lemma toric_notch (hne : ℓ ≠ p) (hd : finrank ℚ_[ℓ] (A ℓ) = 2)
    (ht : ToricCase p A χ) (r : ℝ) :
    notch (A ℓ).ρ r = 2 * notch (signLine p χ ℓ).ρ r +
      (Set.Iic (0 : ℝ)).indicator (fun _ => (ripple χ : ℝ)) r := by
  obtain ⟨i,f,hi,he,_,h⟩ := ht.seq ℓ
  let U := localUpper ℚ_[p] r
  have hU : U ≤ localInertia ℚ_[p] := localUpper_le_inertia _ _
  by_cases hc : ∀ g ∈ U, χ g = 1
  · have hs : ((signLine p χ ℓ).ρ.pull U.subtype).invariants = ⊤ := by
      apply top_unique
      intro x _ g
      change (χ g : ℚ_[ℓ]) * x = (x : ℚ_[ℓ])
      rw [hc _ g.property, Int.cast_one, one_mul]
    rw [notch, notch, hs, finrank_top, sub_self, mul_zero, zero_add]
    rcases le_or_gt r 0 with hr|hr
    · have hcu : calm χ := by rw [calm, ← localUpper_nonpos _ hr]; exact hc
      rw [localUpper_nonpos _ hr, calm_rank χ ℓ _ i f hi he hne hcu (h hne), hd,
        Set.indicator_of_mem (Set.mem_Iic.mpr hr), ripple, _root_.ite_eq_left hcu]
      norm_num
    · have := IsModuleTopology.t2Space_of_free ℚ_[ℓ] (A ℓ)
      have := charP_localRes ℚ_[p] p
      have hn : (ℓ : LocalRes ℚ_[p]) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff _ (p : ℕ), ℓ.property.dvd_iff_eq p.property.ne_one]
        exact fun h' => hne (Subtype.ext h')
      have hk : U ≤ (A ℓ).ρ.ker :=
        positiveUpper_le_ker _ hn hr (fun g hg => unip χ ℓ _ i f he hne g (hU hg) (hc _ hg))
      have hw : ((A ℓ).ρ.pull U.subtype).invariants = ⊤ := by
        apply top_unique
        intro x _ g
        exact DFunLike.congr_fun (show (A ℓ).ρ g = 1 from hk g.property) x
      rw [hw, finrank_top, sub_self, Set.indicator_of_notMem (show r ∉ Set.Iic _ from not_le.mpr hr)]
  · push Not at hc
    obtain ⟨g,hg,hy⟩ := hc
    have hr : ripple χ = 0 := _root_.ite_eq_right (fun h' => hy (h' g (hU hg)))
    have hs : ((signLine p χ ℓ).ρ.pull U.subtype).invariants = ⊥ := by
      exact bot_unique (fun x hx => sign_zero χ ℓ g hy x (hx ⟨_,hg⟩))
    have hw : ((A ℓ).ρ.pull U.subtype).invariants = ⊥ :=
      bot_unique (fun x hx => storm_zero χ ℓ _ i f hi he hne g (hU hg) hy x (hx ⟨_,hg⟩))
    rw [notch, notch, hw, hs, hd, sign_dim, finrank_bot, finrank_bot, hr]
    simp

theorem toric_tax (hne : ℓ ≠ p) (hd : finrank ℚ_[ℓ] (A ℓ) = 2)
    (ht : ToricCase p A χ) (hi : IntegrableOn (notch (signLine p χ ℓ).ρ) (Set.Ioi (-1))) :
    tax (A ℓ).ρ = 2 * tax (signLine p χ ℓ).ρ + ripple χ := by
  have hi' : IntegrableOn ((Set.Iic (0:ℝ)).indicator (fun _ => (ripple χ : ℝ))) (Set.Ioi (-1)) := by
    rw [integrableOn_indicator_iff measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    exact integrableOn_const (by simp)
  rw [tax, tax, funext (toric_notch χ ℓ A hne hd ht), integral_add (hi.const_mul 2) hi',
    integral_const_mul, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
    setIntegral_const]
  simp [Real.volume_real_Ioc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
