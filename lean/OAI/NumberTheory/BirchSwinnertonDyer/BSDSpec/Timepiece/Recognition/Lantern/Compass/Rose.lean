module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Compass.Compass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Orbit

/-!
# Extending the column action to the cyclotomic kernel

For any column, the J and S data give a smooth action of G.
Periodicity makes this transparent in split coordinates. Orbits
are finite. The fixed field K is complete; the column is a Galois
extension of it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern

open Filter Function
open Topology
open BSD BSD.P3 BSD.P3.Timepiece BSD.Common.Hodge
open WeilGroup Cyc Hub

namespace Compass

variable {p : Nat.Primes} (C : Column p)

lemma jsmooth (x : C.F) : IsLocallyConstant (fun σ : J p => σ • x) := by
  obtain ⟨H,h⟩ := C.smooth x
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have ev : ∀ᶠ τ in 𝓝 σ, σ⁻¹ * τ ∈ H :=
    (H.isOpen.preimage (continuous_const.mul continuous_id')).mem_nhds
      (show σ⁻¹ * σ ∈ H by simp)
  filter_upwards [ev] with τ ht
  rw [← inv_smul_eq_iff, ← mul_smul]
  exact h _ ht

lemma extend (x : C.F) : ∃ f : G p → C.F, IsLocallyConstant f ∧
    ∀ σ n, f (raw (σ,n)) = σ • (C.S ^ n) x := by
  obtain ⟨m,hm,h⟩ := C.periodic x
  let q := ZHat.evalMul ⟨m,hm⟩
  let y (r) := (C.S ^ (q r).toAdd.val) x
  have ly : IsLocallyConstant y :=
    (IsLocallyConstant.of_discrete (fun b : Multiplicative (ZMod (⟨m,hm⟩ : ℕ+)) =>
      (C.S ^ b.toAdd.val) x)).comp_continuous q.continuous
  let k (u : J p × Multiplicative ZHat) := u.1 • y u.2
  have lk : IsLocallyConstant k := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    filter_upwards [(ly.comp_continuous continuous_snd).eventually_eq u,
      ((jsmooth C (y u.2)).comp_continuous continuous_fst).eventually_eq u]
      with _ hy hs
    simp only [comp_apply] at hy
    dsimp only [k]; rw [hy]; exact hs
  refine ⟨k ∘ split.symm,lk.comp_continuous split.symm.continuous, fun σ n => ?_⟩
  rw [Function.comp_apply, raw, Homeomorph.symm_apply_apply]
  dsimp only [k,y,q]
  rw [ZHat.evalMul_pow,toAdd_ofAdd,ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div n m]
  rw [pow_add,RingAut.mul_apply,C.S_pow_dvd (dvd_mul_right m _) h]
  rfl

def act (g : G p) (x) := (extend C x).choose g

lemma smooth (x) : IsLocallyConstant (fun g => act C g x) :=
  (extend C x).choose_spec.1

lemma cont (x) : Continuous (fun g => act C g x) := (smooth C x).continuous

lemma hit (σ : J p) (n : ℕ) (x) : act C (raw (σ,n)) x = σ • (C.S ^ n) x :=
  (extend C x).choose_spec.2 σ n

lemma one_act (x) : act C 1 x = x := by simpa [raw_one] using hit C 1 0 x

lemma mul_act (g h : G p) (x) : act C (g*h) x = act C g (act C h x) := by
  refine dense_raw.induction_on g (isClosed_eq
    ((cont ..).comp (continuous_id.mul continuous_const)) (cont ..)) ?_
  rintro ⟨σ,m⟩
  refine dense_raw.induction_on h (isClosed_eq
    ((cont ..).comp (continuous_const.mul continuous_id))
    ((smooth C x).comp (act C (raw (σ,m)))).continuous) ?_
  rintro ⟨τ,n⟩
  rw [raw_mul,hit,hit,hit,pow_add,RingAut.mul_apply,mul_smul,C.S_pow_smul]

/-- Smooth action on a column, extending its J and S data. -/
abbrev action : MulSemiringAction (G p) C.F where
  smul := act C
  one_smul := one_act C
  mul_smul := mul_act C
  smul_zero g := show act C g 0 = 0 from
    dense_raw.induction_on g (isClosed_eq (cont ..) continuous_const)
      (by rintro ⟨σ,n⟩; rw [hit,map_zero,smul_zero])
  smul_one g := show act C g 1 = 1 from
    dense_raw.induction_on g (isClosed_eq (cont ..) continuous_const)
      (by rintro ⟨σ,n⟩; rw [hit,map_one,smul_one])
  smul_add g x y := show act C g (x+y) = act C g x + act C g y from
    dense_raw.induction_on g (isClosed_eq (cont ..) ((cont ..).add (cont ..)))
      (by rintro ⟨σ,n⟩; rw [hit,hit,hit,map_add,smul_add])
  smul_mul g x y := show act C g (x*y) = act C g x * act C g y from
    dense_raw.induction_on g (isClosed_eq (cont ..) ((cont ..).mul (cont ..)))
      (by rintro ⟨σ,n⟩; rw [hit,hit,hit,map_mul,smul_mul'])

lemma norm_act (g) (x) : ‖act C g x‖ = ‖x‖ :=
  dense_raw.induction_on g (isClosed_eq (cont ..).norm continuous_const)
    (by rintro ⟨σ,n⟩; rw [hit,C.norm_act,C.norm_S_pow])

attribute [local instance] action

/-- Column fixed field. -/
abbrev K := FixedPoints.subfield (G p) C.F

lemma galois : IsGalois (K C) C.F := galois_of_smooth _ (smooth C)

lemma K_eq : K C = C.fixed ⊤ 1 := by
  ext x
  rw [C.mem_fixed,C.mem_layer]
  change (∀ g, act C g x = x) ↔ _
  constructor
  · exact fun h => ⟨fun σ _ => by simpa [hit] using h (raw (σ,0)),
      by simpa [hit] using h (raw (1,1))⟩
  · rintro ⟨hx,h⟩ g
    refine dense_raw.induction_on g (isClosed_eq (cont ..) continuous_const) ?_
    rintro ⟨σ,n⟩
    rw [hit,C.S_pow_dvd (one_dvd n) h]
    exact hx σ trivial

lemma complete : CompleteSpace (K C) := by
  rw [K_eq]
  exact (C.complete ⊤ Nat.one_pos).completeSpace_coe

lemma large : ∃ x : K C, 1 < ‖x‖ := by
  obtain ⟨t,-,ht⟩ := C.parameter ⊤
  have : 1 < ‖t⁻¹‖ := by rw [norm_inv,ht,one_lt_inv₀ (ρ_pos _)]; exact ρ_lt_one _
  exact large_fixed _ (smooth C) (norm_act C) this

end Compass

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern
