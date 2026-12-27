module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Symbol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.RationalImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineSpace

/-! Finite-prime properties of backed symbols; stability under loop corrections. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix
namespace BSD.P4.Symbol
open Common TruncPath
open scoped Analytic
section
variable {X : Sch ℚ} {d : ℕ} {a b : X.pts ℚ}

lemma ratSect_aug {R : Type*} [CommRing R] (e : Ω →+* ℂ) (x : RatP X R d a b) :
    aug (ratSect X R d a b e x) = aug x := by
  induction x using P.inductionOn <;> simp_all [ratSect_cls]

variable [X.IsAffineCurve]

lemma galQ_aug (ℓ : Nat.Primes) (g : GalAbs ℚ) (x) :
    aug (galQ X d a b ℓ g x) = aug x := by
  rw [← ratSect_aug (emb g), galQ.base_sect, gal.aug_eq, ratSect_aug]

lemma rat_arc : Nonempty (RatArc X a b) := by
  have := curve_pathConnected X incQ
  exact ⟨Quotient.mk _ (PathConnectedSpace.somePath _ _)⟩

end


variable {V : Coeff} {s : Symbol V}

lemma Backed.continuous (hs : s.Backed) (ℓ : Nat.Primes) : Continuous (s.z ℓ) := by
  obtain ⟨W⟩ := hs.backing
  obtain ⟨p⟩ : Nonempty (RatArc W.X W.a W.b) := rat_arc
  let x := cls ℚ_[ℓ] W.d p
  have hc : Continuous (fun g => prolong ℚ_[ℓ] W.t (galQ W.X W.d W.a W.b ℓ g x)) :=
    continuous_pi fun i => galQ.continuous ((LinearMap.proj i).comp (prolong _ W.t)) x
  refine (hc.sub ((V.continuous_actQ ℓ).matrix_mulVec
    (continuous_const (y := prolong ℚ_[ℓ] W.t x)))).congr fun g => ?_
  simp only [Pi.sub_apply]
  rw [W.gal, add_sub_cancel_left, aug_cls, one_smul]

lemma Backed.cocycle (hs : s.Backed) (ℓ : Nat.Primes) (g h : GalAbs ℚ) :
    s.z ℓ (g * h) = V.actQ ℓ g *ᵥ s.z ℓ h + s.z ℓ g := by
  obtain ⟨W⟩ := hs.backing
  obtain ⟨p⟩ : Nonempty (RatArc W.X W.a W.b) := rat_arc
  have eq := W.gal ℓ (g * h) (cls _ _ p)
  rw [galQ.mul, W.gal, W.gal, galQ_aug, aug_cls, one_smul, one_smul, one_smul,
    mulVec_add, mulVec_mulVec, map_mul, add_assoc] at eq
  exact add_left_cancel eq.symm


open AlgebraicGeometry CategoryTheory in
lemma example_curve : ∃ X : Sch ℚ, X.IsAffineCurve ∧ Nonempty (X.pts ℚ) := by
  let X := Sch.affineSpace ℚ (Fin 1)
  let o : X.pts ℚ := fun _ => 0
  let t := X.probe (Sch.AffineSpace.generic ℚ (Fin 1))
  have : ConnectedSpace X.scheme.left :=
    t.homeomorph.surjective.connectedSpace t.homeomorph.continuous
  refine ⟨X, ⟨?_, inferInstance, ?_⟩, ⟨o⟩⟩
  · rw [← MorphismProperty.cancel_left_of_respectsIso (@IsAffineHom) t,
      X.probe_over]
    infer_instance
  · refine GeomConn.of_section _ (X.probe o) ?_
    rw [X.probe_over]
    exact Spec.map_id _

lemma backed_zero (V : Coeff) : (0 : Symbol V).Backed where
  arch_real := by simp
  z_conj ℓ := rfl
  backing := by
    obtain ⟨X, _, ⟨a⟩⟩ := example_curve
    have hz (K : Type) [Field K] [CharZero K] :
        prolong K (0 : RatP X ℚ 0 a a →ₗ[ℚ] (V.ι → ℚ)) = 0 :=
      prolong_unique _ _ _ fun _ _ => by simp
    exact ⟨{ X := X
             d := 0
             a := a
             b := a
             F := fun _ => ⊤
             good := goodFil_top ..
             t := 0
             fil := by simp [hz]
             gal := by simp [hz] }⟩


lemma prolong_aug {X : Type} [TopologicalSpace X] {a b : X} {d : ℕ} {ι : Type}
    (K : Type*) [Field K] [CharZero K] (w : ι → ℚ) :
    prolong K ((aug (d := d) (a := a) (b := b)).smulRight w) =
      aug.smulRight (fun i => (w i : K)) :=
  prolong_unique _ _ _ fun _ _ => by simp [aug_extend]

lemma prolong_sub {X : Type} [TopologicalSpace X] {a b : X} {d : ℕ} {ι : Type}
    (K : Type*) [Field K] [CharZero K] (t u : P ℚ d a b →ₗ[ℚ] (ι → ℚ)) :
    prolong K (t-u) = prolong K t - prolong K u :=
  prolong_unique _ _ _ fun _ _ => by simp [prolong_extend]

@[expose] def Backing.addLoop (W : Backing s) (w : V.ι → ℚ) : Backing (s + loop V w) where
  X := W.X
  d := W.d
  a := W.a
  b := W.b
  F := W.F
  good := W.good
  t := W.t - aug.smulRight w
  fil x hx := by
    rw [prolong_sub, prolong_aug, arch_add, arch_loop, LinearMap.sub_apply,
      LinearMap.smulRight_apply, smul_add, ← W.fil x hx]
    abel
  gal ℓ g x := by
    rw [prolong_sub, prolong_aug, z_add, Pi.add_apply, Pi.add_apply, z_loop,
      LinearMap.sub_apply, W.gal, LinearMap.sub_apply,
      LinearMap.smulRight_apply, LinearMap.smulRight_apply, galQ_aug,
      mulVec_sub, mulVec_smul, smul_add, smul_sub]
    abel


lemma Backed.add_loop (hs : s.Backed) (w : V.ι → ℚ)
    (hw : V.conj.castInt ℚ *ᵥ w = w) :
    (s + loop V w).Backed := by
  have h (K : Type) [Field K] [CharZero K] :
      V.conj.castInt K *ᵥ (fun i => (w i : K)) = fun i => (w i : K) := by
    rw [show V.conj.castInt K = (V.conj.castInt ℚ).map (Rat.castHom K)
      from by ext; simp]
    funext i
    exact ((Rat.castHom K).map_mulVec _ w i).symm.trans (by rw [hw]; rfl)
  refine ⟨?_, fun ℓ => ?_, hs.backing.map fun W => W.addLoop w⟩
  · rw [arch_add, arch_loop, mulVec_add, hs.arch_real, star_add, h]
    ext i
    simp
  · simp [hs.z_conj, z_loop, Coeff.actQ_conj, h]

lemma backed_loop (V : Coeff) (w : V.ι → ℚ) (hw : V.conj.castInt ℚ *ᵥ w = w) :
    (loop V w).Backed := by
  simpa using (backed_zero V).add_loop w hw

end BSD.P4.Symbol

end OAI.NumberTheory.BirchSwinnertonDyer
