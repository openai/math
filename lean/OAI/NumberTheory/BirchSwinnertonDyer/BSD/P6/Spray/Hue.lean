module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Tongs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Hearth.Shrill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Chip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Hearth.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PushQP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Water

/-!
# Canonical fibre orientation from the periodic cube

Calibrate evaluation up to sign integrally by primitivity.
Fix the exact sign using one smooth-period test. Transfer the same
identity to all torsion coefficients by top purity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Plate

namespace BSD.P6.Spray

open Sing

namespace Hearth

variable {t : ℕ} {M : Type} [AddCommGroup M]

private lemma eval_tock : ∃ δ : ℤ,
    ∀ (M : Type) [AddCommGroup M] (x : Betti (Jar t) M),
    (Betti (Jar t) M).Deg ((t+t:ℕ):ℤ) x →
    bEval _ _ x (tock t) = δ • ((cellar t).orientation.classic M x) := by
  let o := (cellar t).orientation
  obtain ⟨⟨y,hy⟩, e⟩ := (o.classic_top_bijective cellar_dim ℤ).surjective 1
  change o.classic ℤ y = 1 at e
  refine ⟨bEval _ _ y (tock t), fun M _ x hx => ?_⟩
  let u : ℤ →+ M := (smulAddHom ℤ M).flip (o.classic M x)
  have hu := (bCoeff (Jar t) u).deg₀ hy
  have h : bCoeff (Jar t) u y = x := congrArg Subtype.val
    ((o.classic_top_bijective cellar_dim M).injective (a₁ := ⟨_,hu⟩) (a₂ := ⟨x,hx⟩) (by
      change o.classic M (bCoeff _ u y) = _
      rw [o.classic_bCoeff,e]
      exact one_smul ℤ (o.classic M x)))
  conv_lhs => rw [← h]
  rw [bEval_bCoeff]
  rfl

/-- Exact sign: grouped real axes (all period directions, then
all real directions) versus complex product orientation. -/
private theorem classic_tock (x : Betti (Jar t) M)
    (hx : (Betti _ _).Deg ((t+t:ℕ):ℤ) x) :
    (cellar t).orientation.classic M x =
      (-1:ℤ)^(t*(t+1)/2) • bEval _ _ x (tock t) := by
  obtain ⟨δ,h⟩ := eval_tock (t := t)
  obtain ⟨a,ha,ea⟩ := tock_primitive t
  rw [h _ _ ha, smul_eq_mul] at ea
  have hunit : IsUnit δ := ⟨Units.mkOfMulEqOne δ _ ea,rfl⟩
  obtain ⟨b,hb,hp,hq⟩ := shrill t
  rw [h _ _ hb,zsmul_eq_mul,← mul_assoc] at hq
  let ε := (-1:ℤ)^(t*(t+1)/2)
  have need : ε * δ = 1 := by
    rcases Int.isUnit_iff.mp ((isUnit_neg_one.pow _).mul hunit : IsUnit (ε * δ)) with u|u
    · exact u
    · have e : (-1:ℂ)^(t*(t+1)/2) * (δ : ℂ) = -1 := by
        exact_mod_cast u
      rw [e,neg_one_mul,Complex.neg_re,neg_nonneg] at hq
      exact (hp.not_ge hq).elim
  rw [h _ _ hx,← mul_smul,need,one_smul]

end Hearth

open BSD.Common Filter _root_.Topology Topology
open scoped BSD.Common.Analytic

open Esis Polar Edge Garden

attribute [local instance] kiteFact

open Hearth

namespace Stair.Twill

variable {p : Nat.Primes} {s : Stair p} {j t : ℕ} {b : ℚ →+* ℂ}
variable {d : Betti ((vine (s.D j) t).space.pt b) (ZMod (p.val ^ j))}

/-- Vertical PD trace computed exactly by the phase. -/
private lemma trace (h : s.Twill j t b d) (x) :
    ((vine (s.D j) 0).scene b).orientation.FibreTrace
      ((vine (s.D j) t).scene b).orientation ((foot _ t).hom.app b) (2*t)
      d x ((-1:ℤ)^(t*(t+1)/2) • s.pitch le_rfl t (phase b x)) := by
  obtain ⟨m,z,hz,rfl⟩ := onto_rootPt b x
  obtain ⟨w,rfl⟩ := exists_sill b m (Turn.std ℂ).axis Complex.finrank_real_complex.symm z hz
  rw [two_mul]
  refine Stage.Orientation.fibreTrace_mk w.lower_preserves w.upper_preserves (v := 0)
    rfl cellar_dim ?_ ?_
  · intro u
    refine ⟨fun _ _ => w.upper_lower _,fun _ _ _ _ e => ?_, ?_⟩
    · exact congrArg Prod.snd (w.upper_window.inj e)
    · intro y hy
      obtain ⟨a,rfl⟩ := (w.upper_image _ _).mp hy
      exact ⟨a,trivial,rfl⟩
  · rw [classic_tock _ ((bPull _ _).deg₀ h.deg)]
    congr 1
    exact h.vertical m _ hz _ _ fun _ => rfl

/-- Paired comparison after slant to E.
For any base input and degree-zero phase representative. -/
theorem pour (h : s.Twill j t b d) {E : EC ℚ} (φ : Pose s E)
    (c : Betti ((vine (s.D j) 0).space.pt b) (ZMod (p.val ^ j)))
    (dc : (Betti _ _).Deg 0 c)
    (hc : ∀ x, bAtPt x c = s.pitch le_rfl t (phase b x))
    (a : Betti ((vine (s.D j) 0).space.pt b) (ZMod (p.val ^ j))) :
    (φ.feedsHigh t b).pour _
      (((down_cover (s.base j) t).top b).bTransfer _
        (bCup _ _ (bPull ((foot _ t).hom.continuous_app b) _ a) d)) =
      (-1:ℤ)^(t*(t+1)/2) • (φ.feedsLow 0 b).pour _
        (((down_cover (s.base j) 0).top b).bTransfer _ (bCup _ _ a c)) := by
  have w : down (s.base j) t ≫ φ.high t = foot (s.D j) t ≫ φ.low j := by
    rw [PoseD.high, Pose.low,← Category.assoc,down_foot,Category.assoc]
  rw [(φ.feedsHigh t b).pour_bTransfer_et ((φ.feedsLow j b).pre_foot t)
    (down_cover ..) w, (φ.feedsLow 0 b).pour_bTransfer_et (φ.feedsLow j b)
      (down_cover ..) (φ.low_down (Nat.zero_le j)), ← map_zsmul,← map_zsmul]
  suffices ∀ n, n = 0+t →
      ∀ h' : ((vine (s.D j) t).scene b).Feeds (E.qp.scene b) n (0 : E.pt b)
        ((foot _ t ≫ φ.low j).pt b),
      h'.pour _ (bCup _ _ (bPull ((foot _ t).hom.continuous_app b) _ a) d) =
        (φ.feedsLow j b).pour _ (bCup _ _ a ((-1:ℤ)^(t*(t+1)/2) • c)) from this _ (zero_add t).symm _
  rintro _ rfl h'
  refine (φ.feedsLow j b).pour_bPull_cup h' (proper_foot _ _ _) (fun _ => rfl)
    ?_ (by unfold DG.Deg; rw [map_zsmul,dc.eq]) ?_ a
  · rw [two_mul,← Nat.cast_add]; exact h.deg
  · intro x
    refine ⟨x,mem_connectedComponent,?_⟩
    rw [map_zsmul,hc]
    exact h.trace x

end Stair.Twill

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
