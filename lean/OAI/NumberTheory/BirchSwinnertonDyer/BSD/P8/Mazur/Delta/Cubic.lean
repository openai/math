module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta.Manifest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Survey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Global.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Speed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# The smooth model in the good reduction case

The integral cubic, the tangent basis corresponding to the parameter −X/Y, and
the generic-fiber log calculation.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta
open Nat (Primes)
open Common Cubic Comparator.Elliptic.Y Function _root_.CategoryTheory CategoryTheory
open scoped Integral

variable {R : Type} [CommRing R] (V : WeierstrassCurve R) [V.IsElliptic]

lemma grp_eq {V V' : WeierstrassCurve R} [V.IsElliptic] [V'.IsElliptic]
    (e : V = V') : grp V = grp V' := by subst V'; rfl

lemma identify {V V' : WeierstrassCurve R} [V.IsElliptic] [V'.IsElliptic]
    (e : V = V') : (eqToHom (grp_eq e)).lie (dg V) = dg V' := by
  subst V'; simp

open AlgebraicGeometry

attribute [local instance] Global.smooth Global.proper Global.separated

open Module IsLocalRing

lemma basis [IsLocalRing R] : ∃ b : Axis (grp V), b 0 = -dg V := by
  let k := residue R
  have : Free R (grp V).Lie := Module.free_of_flat_of_isLocalRing
  have h : finrank R (grp V).Lie = 1 := by
    rw [← (grp V).finrank_lie_bc k, grp_bc, GS.finrank_lie, Cubic.dim]
  let b := finBasisOfFinrankEq R _ h
  obtain ⟨c,hc⟩ := (run b).surjective (-dg V)
  rw [run_apply] at hc
  have hu : IsUnit c := by
    rw [← notMem_maximalIdeal]
    intro hn
    have hz : k c = 0 := (residue_eq_zero_iff _).mpr hn
    have := congrArg ((grp V).lieBaseChange k) hc
    rw [map_smulₛₗ, hz, zero_smul, map_neg, dg_bc] at this
    exact dg_ne _ (neg_eq_zero.mp this.symm)
  refine ⟨b.unitsSMul (fun _ => hu.unit), ?_⟩
  rw [Basis.unitsSMul_apply]
  exact hc

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

lemma model_equiv {H : GS K} (M : GroupModel (LocalInt K) H)
    [IsProper M.scheme.scheme.hom] [IsIso M.generic] : Bijective M.points :=
  (GS.isoPt (asIso M.generic) (.id K)).bijective.comp (M.scheme.map_bijective_valuation _)

lemma model_read (p : Primes) [NormedAlgebra ℚ_[p] K] (A : EC ℚ) (s : ℚ)
    (M : GroupModel (LocalInt K) (A.toGS.bc (algebraMap ℚ K)))
    [M.scheme.IsSmooth] [M.scheme.Separated]
    (v : M.scheme.Lie) (h : s * A.readingOver K (M.lie v) = 1)
    (x : LocalInt K) :
    stageLog A s (M.points (M.scheme.formalExp p le_rfl (x • v))) =
      p.val^2 • (x : K) := by
  have hp : ‖(p.val : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨_,he⟩ := (A.toGS.bc (algebraMap ℚ K)).isPadicLog M inferInstance inferInstance
    p hp 2 le_rfl _ (M.scheme.reducePow_formalExp ..) _
    (M.scheme.isFormalLog_formalExp p le_rfl (x • v))
  rw [stageLog_apply]
  change A.padicLogOver K _ = _ at he
  rw [he, map_nsmul, map_smul]
  change _ * (p.val ^ 2 • (A.readingOver K) ((x : K) • M.lie v)) = _
  rw [map_smul, smul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, mul_left_comm,
    mul_left_comm (s : K), h, mul_one]

lemma normalized (p : Primes) [NormedAlgebra ℚ_[p] K]
    (V : WeierstrassCurve ℤ_[p]) [V.IsElliptic] (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (b : Axis (grp V)) (hb : b 0 = -dg V) (s : ℚ)
    (e : (V.map (algebraMap ℤ_[p] (LocalInt K))).map (algebraMap (LocalInt K) K) = W.map (algebraMap ℚ K))
    (h : s * (ec W).readingOver K (-dg (W.map (algebraMap ℚ K))) = 1) :
    ∃ ν : (grp V).pts (LocalInt K) ≃+ (ec W).pts K,
      ∀ x, stageLog (ec W) s (ν (E b x)) = p.val^2 • (x : K) := by
  let T := V.map (algebraMap ℤ_[p] (LocalInt K))
  let M : GroupModel (LocalInt K) ((grp W).bc (algebraMap ℚ K)) :=
    ⟨grp T, eqToHom (grp_eq e)⟩
  have : IsProper M.scheme.scheme.hom := inferInstanceAs (IsProper (grp T).scheme.hom)
  have : IsIso M.generic := inferInstanceAs (IsIso (eqToHom (grp_eq e)))
  let ν := AddEquiv.ofBijective M.points (model_equiv M)
  refine ⟨ν, fun x => ?_⟩
  let v := -dg T
  have hm : M.lie v = -dg (W.map (algebraMap ℚ K)) := by
    rw [show v = -dg T from rfl, map_neg]
    change -(eqToHom (grp_eq e)).lie ((grp T).lieBaseChange _ (dg T)) = _
    rw [dg_bc]
    exact congrArg _ (identify e)
  have hv : (grp V).lieExtend (LocalInt K) (b 0) = v := by
    rw [hb, map_neg]
    exact congrArg Neg.neg (dg_bc V _)
  rw [E_apply, hv]
  have : M.scheme.IsSmooth := inferInstanceAs (grp T).IsSmooth
  have : M.scheme.Separated := inferInstanceAs (grp T).Separated
  exact model_read p (ec W) s M v (by erw [hm]; exact h) x

variable (p : Primes)

lemma special (V : WeierstrassCurve ℤ_[p]) [V.IsElliptic] :
    ((p.val + (1 : ℤ) - Nat.card ((grp V).pt PadicInt.toZMod)) ^ 2 ≤ 4 * (p.val : ℤ)) ∧
    Recurs (grp V) (p.val + (1 : ℤ) - Nat.card ((grp V).pt PadicInt.toZMod)) := by
  let G := grp (V.map PadicInt.toZMod)
  have h := Gale.av_law G (Cubic.dim _)
  have hc : Nat.card (ZMod p) = p.val := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Gale.av_a, hc] at h
  exact h

variable (W : WeierstrassCurve ℤ)

lemma base {R : Type} [CommRing R] {S : Type} [CommRing S] (f : R →+* S) :
    (W.baseChange R).map f = W.baseChange S := by
  unfold WeierstrassCurve.baseChange
  rw [WeierstrassCurve.map_map]
  congr 1
  exact Subsingleton.elim ..

lemma elliptic (good : (W.baseChange (ZMod p)).Δ ≠ 0) :
    (W.baseChange ℤ_[p]).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, ← notMem_maximalIdeal,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, ← WeierstrassCurve.map_Δ, base]
  exact good

variable [(W.baseChange ℚ).IsElliptic]

private def orbitAt (G : GS R) (i : R →+* AlgebraicClosure ℚ_[p]) : Prop :=
  ∀ x y : G.pt i, x ≠ 0 → y ≠ 0 → p.val • x = 0 → p.val • y = 0 →
    ∃ σ : GalAbs ℚ_[p],
      ∀ h : σ.toAlgHom.toRingHom.comp i = i, G.map σ.toAlgHom.toRingHom h x = y

private lemma orbitAt_bc (G : GS R) (i : R →+* ℚ_[p]) (j : R →+* AlgebraicClosure ℚ_[p])
    (e : j = (algebraMap _ _).comp i) :
    orbitAt p G j ↔ orbitAt p (G.bc i) (algebraMap _ _) := by
  rw [e]
  constructor
  · intro H x y hx hy kp kq
    obtain ⟨σ,h⟩ := H x y hx hy kp kq
    exact ⟨σ, fun k => h (right_whisker _ k)⟩
  · intro H x y hx hy kp kq
    obtain ⟨σ,h⟩ := H x y hx hy kp kq
    exact ⟨σ, fun _ => h (RingHom.ext (fun a => σ.commutes a))⟩

public theorem good_manifest (good : (W.baseChange (ZMod p)).Δ ≠ 0) (s : ℚ)
    (h : ∀ (K : Type) [Field K] [CharZero K],
      s * (ec (W.baseChange ℚ)).readingOver K
        (-dg ((W.baseChange ℚ).map (algebraMap ℚ K))) = 1) :
    Nonempty (Manifest p (ec (W.baseChange ℚ)) s
      (Nat.card (W.baseChange (ZMod p)).toAffine.Point)) ∧
      (Strong W p → Global.Transitive (ec (W.baseChange ℚ)) p) := by
  unfold Strong BSDSpec.Mazur.ap
  let V := W.baseChange ℤ_[p]
  have : V.IsElliptic := elliptic p W good
  rw [← base W (PadicInt.toZMod (p := p.val)), Nat.card_congr (ofPt V _).toEquiv]
  have recu := (special p V).2
  suffices h' : Nonempty _ by
    refine ⟨h', fun h x y hx hy kp kq => ?_⟩
    have o₁ : orbitAt p (grp V) (algebraMap _ _) := by
      intro x y hx hy kp kq
      obtain ⟨σ,h⟩ := Global.orbit recu h.1 x y hx hy kp kq
      exact ⟨σ, fun _ => h⟩
    have o₂ : orbitAt p (grp (W.baseChange ℚ)) (algebraMap _ _) := by
      rw [orbitAt_bc p _ (algebraMap _ _) _ (Subsingleton.elim ..)]
      have e : (grp (W.baseChange ℚ)).bc (algebraMap ℚ ℚ_[p]) =
          (grp V).bc (algebraMap ℤ_[p] ℚ_[p]) :=
        grp_eq ((base W _).trans (base W _).symm)
      rw [e]
      exact (orbitAt_bc p _ _ _ (IsScalarTower.algebraMap_eq ..)).mp o₁
    obtain ⟨σ,h⟩ := o₂ x y hx hy kp kq
    exact ⟨σ,h (Subsingleton.elim ..)⟩
  obtain ⟨b,hb⟩ := basis V
  refine ⟨⟨grp V, b, ?_, rfl, recu,
    fun K _ _ _ => normalized p V _ b hb s ?_ (h K)⟩⟩
  · change 0 < Nat.card ((grp (V.map PadicInt.toZMod)).pts (ZMod p))
    have := (grp (V.map PadicInt.toZMod)).finite_pt (algebraMap (ZMod p) (ZMod p))
    exact Nat.card_pos
  · dsimp [V]
    rw [base, base, base]

omit [(W.baseChange ℚ).IsElliptic] in
public theorem bound (good : (W.baseChange (ZMod p)).Δ ≠ 0) :
    BSDSpec.Mazur.ap W p ^ 2 ≤ 4 * (p.val : ℤ) := by
  let V := W.baseChange ℤ_[p]
  have : V.IsElliptic := elliptic p W good
  unfold BSDSpec.Mazur.ap
  rw [← base W (PadicInt.toZMod (p := p.val)), Nat.card_congr (ofPt V _).toEquiv]
  exact (special p V).1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta
