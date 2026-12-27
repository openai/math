module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs

/-!
# Cyclotomic transport

A path transport on Tate is obtained by lifting a local frame at the
starting point through the test ring. Over fields this is the cyclotomic
character (to the corresponding power).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open Modular.Auto CategoryTheory

variable {p : Nat.Primes} {X : Land} {x y : X.Pt}

namespace Box

open AlgebraicGeometry

private theorem bridge (t : Jet x y) :
    ∃ r : X.Sec →+* t.R, t.left.comp r = x.eval ∧ t.right.comp r = y.eval := by
  let r := (t.scm.appTop ≫ (Scheme.ΓSpecIso _).hom).hom
  have step (z : X.Pt) (g : t.R →+* Ω z.color)
      (h : Spec.map (CommRingCat.ofHom g) ≫ t.scm = z.scm) :
      g.comp r = z.eval := by
    change (t.scm.appTop ≫ (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom g).hom =
      (z.scm.appTop ≫ (Scheme.ΓSpecIso _).hom).hom
    rw [← h, Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  exact ⟨r,step x t.left t.left_eq,step y t.right t.right_eq⟩

/-- Finite-level path formula. -/
theorem fly_Tate_frame (v : X.Inv p) (n : ℕ) (t : Jet x y) :
    ∃ (u : ℤ_[p]ˣ) (z : t.R), z ^ (p.val ^ n) = 1 ∧
      t.left z = Ω.exp x.color (PMod.gen n : PMod p) ∧
      t.right z = Ω.exp y.color (u • (PMod.gen n : PMod p)) ∧
      ∀ (s : PMod p), Killed p n s → ∀ (k : ℤ), (Tate v k).fly t s = u ^ k • s := by
  revert x y t
  apply (TFrame.locally v n).jet_ind
  rintro Y f _ ⟨ρ,hρ⟩ a b t
  let σ (z) := ρ z * (ρ a)⁻¹
  have e : σ a = 1 := mul_inv_cancel _
  have h : TFrame p n σ := hρ.mul_const _
  obtain ⟨r,l,g⟩ := bridge t
  obtain ⟨w,hw,ww⟩ := h
  refine ⟨σ b,r w, ?_, ?_, ?_, ?_⟩
  · simpa only [map_pow, map_one] using congrArg r hw
  · change (t.left.comp r) w = _
    rw [l,ww,e,one_smul]
    rfl
  · change (t.right.comp r) w = _
    rw [g,ww]
    rfl
  · intro s hs k
    have gl : (Tate v k).Gl f (fun z => σ z ^ k • s) :=
      TGl.mk (ρ := σ) ⟨w,hw,ww⟩ hs (fun _ => rfl)
    simpa [e] using gl.fly t

@[simp] theorem lives_Tate (v : X.Inv p) (k : ℤ) : (Tate v k).Lives := by
  intro x y t
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro s h
    obtain ⟨n,hs⟩ := primary_pmod s
    obtain ⟨u,_,_,_,_,e⟩ := fly_Tate_frame v n t
    let r : PMod p := s
    suffices h' : u ^ k • r = u ^ k • (0 : PMod p) from
      (show r = 0 from smul_left_cancel _ h')
    rw [smul_zero, ← e r hs k]
    exact h
  · intro s
    obtain ⟨n,hs⟩ := primary_pmod s
    obtain ⟨u,_,_,_,_,e⟩ := fly_Tate_frame v n t
    let r : PMod p := s
    exact ⟨_, (e _ (hs.smul (u ^ k)⁻¹) k).trans (smul_inv_smul _ r)⟩

@[simp] theorem lisse_Tate (v : X.Inv p) (k : ℤ) : (Tate v k).Lisse :=
  (lives_Tate v k).lisse

end Box

open Common

variable {K : Type} [Field K] [Countable K]

private theorem enoughPow (v : (spec K).Inv p) (i : ℕ) :
    HasEnoughRootsOfUnity (AlgebraicClosure K) (p.val ^ i) := by
  let P := Pin.std K
  have : NeZero (((p.val ^ i : ℕ) : AlgebraicClosure K)) := by
    constructor
    intro h
    have h' := congrArg P.root h
    rw [map_natCast,map_zero] at h'
    exact v.cast_pow_ne_zero P.pt i h'
  infer_instance

theorem cyc_spec (v : (spec K).Inv p) (σ : Gabs K)
    {n : ℕ} {z : AlgebraicClosure K} (hz : z ^ (p.val ^ n) = 1) :
    σ z = z ^ (PadicInt.toZModPow n (cyc K p σ).val).val := by
  have := enoughPow v
  exact cyclotomicCharacter.spec p.val
    (MulSemiringAction.toRingAut _ _ σ) z hz

theorem Killed.smul_toZModPow {n} {s : PMod p}
    (hs : Killed p n s) (r : ℤ_[p]) :
    r • s = (PadicInt.toZModPow n r).val • s := by
  refine hs.smul_eq_nsmul ?_
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← PMod.ι_apply, ← PMod.ι_apply,
    map_natCast,ZMod.natCast_zmod_val]

theorem Box.gal_Tate (v : (spec K).Inv p) (k : ℤ)
    (P : Pin K) (σ : Gabs K) (s : PMod p) :
    (Tate v k).gal P σ s = cyc K p σ ^ k • s := by
  obtain ⟨n,hs⟩ := primary_pmod s
  obtain ⟨u,z,hz,left,right,g⟩ := fly_Tate_frame v n (P.jet P σ)
  change P.root z = _ at left
  change P.root (σ z) = _ at right
  refine (g s hs k).trans (hs.zpow_smul_eq ?_ k)
  apply Ω.exp_injective (v P.pt)
  rw [← right, cyc_spec v σ hz, map_pow,left, ← Ω.exp_nsmul]
  exact congrArg _ (killed_gen.smul_toZModPow _).symm

theorem cyc_eq (v : (spec K).Inv p) (σ : Gabs K) {r : ℤ_[p]}
    (h : ∀ (n : ℕ) (z : AlgebraicClosure K), IsPrimitiveRoot z (p.val ^ n) →
      σ z = z ^ (PadicInt.toZModPow n r).val) :
    (cyc K p σ).val = r := by
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  have := enoughPow v
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot
    (AlgebraicClosure K) (p.val ^ n)
  apply ZMod.val_injective
  exact hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    ((cyc_spec v σ hz.pow_eq_one).symm.trans (h n z hz))

theorem cyc_fr {k : Type} [Field k] [Finite k] (v : (spec k).Inv p) :
    ((cyc k p (fr k))⁻¹).val = Nat.card k := by
  rw [← map_inv]
  apply cyc_eq v
  intro n z hz
  rw [fr_inv,map_natCast,ZMod.val_natCast,hz.eq_orderOf,pow_mod_orderOf]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
