module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Hike.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Needle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLimit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GroupModel.Lifting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology

/-!
# First-coordinate asymptotic of the path

Via formal logarithm first-order contact on the base-changed model.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Hike
open Common Hodge _root_.CategoryTheory CategoryTheory
open scoped LocalIntAlgebra

open Filter Topology
open scoped Analytic

variable {p : Nat.Primes} {K : Base p}
variable {H : Type} [NontriviallyNormedField H]

private def Contact (p : Nat.Primes) (G : GS H) (x : G.pts H) (v : G.Lie) : Prop :=
  Tendsto (fun n : ℕ => p.val^n • x) atTop (𝓝 0) ∧
  ∀ (c : G.space.AffChart) (hc : c.contains (0 : G.pt (.id H))) (s : c.S),
    Tendsto (fun n : ℕ =>
      (c.coord s (p.val^n • x) - c.coord s (0 : G.pt (.id H))) / p.val^n)
      atTop (𝓝 (p.val^2 * c.dlie hc s v))

private lemma rebase {f g : ℚ →+* H} (G : GS ℚ)
    (x : G.pt f) (v : (G.bc f).Lie) (e : f = g)
    (h : Contact p (G.bc f) x v) :
    Contact p (G.bc g) (G.map (.id H) e x) (G.lieMap (.id H) e v) := by
  subst g
  rwa [GS.map_id, GS.lieMap_id]

variable [CharZero H] [IsUltrametricDist H]
private lemma contact {G : GS H} (M : GroupModel (LocalInt H) G)
    (hp : ‖(p.val : H)‖ < 1)
    (z : M.scheme.Lie) (y : M.scheme.pts (LocalInt H)) (h : M.scheme.IsFormalLog p 2 y z) :
    Contact p G (M.points y) (M.lie z) := by
  obtain ⟨h1,h2⟩ := Neron.Limit.of_formal M p hp z y h
  refine ⟨h1, fun c hc s => ((h2 c hc s).const_mul _).congr fun n => ?_⟩
  have : (p.val : H) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [pow_add]
  field_simp

variable [NormedAlgebra K H] [FormalBase p (LocalInt H)]

-- First-order term on the rational curve over H. Factor through
-- the generic fiber base changed to H and the model over its integers.
private lemma bearing {E : EC ℚ} (M : Post E K) [M.scheme.IsSmooth] (w : M.scheme.Lie)
    (b : LocalInt H) :
    ∃ v : E.LieOver H,
      Contact p (E.toGS.bc (algebraMap ℚ H)) (out M (stroll M w b)) v ∧
      p^2 * E.readingOver H v = b * algebraMap K H (rate M w) := by
  let f := algebraMap K H
  let i := algebraMap (LocalInt K) (LocalInt H)
  let e : f.comp (algebraMap ℚ K) = algebraMap ℚ H := Subsingleton.elim ..
  let N := M.bc i f rfl
  let z : N.scheme.Lie := b • M.scheme.lieBaseChange i w
  have hp := norm_small K H
  have h := contact N hp z (stroll M w b)
    ((M.scheme.bc i).isFormalLog_formalExp p le_rfl z)
  refine ⟨_, rebase E.toGS _ _ e h, ?_⟩
  have l : N.lie z = (b : H) • E.lieMap (f := algebraMap ℚ K) f rfl (M.lie w) := by
    dsimp only [z]
    rw [map_smul]
    exact congrArg (b • ·) (M.lie_bc i f rfl w)
  have r : E.readingOver H (E.lieMap f e (M.lie w)) = f (E.readingOver K (M.lie w)) :=
    E.lieBasisOver_repr_lieExtendOver E.readingBasis _ _
  rw [l, LinearMap.map_smulₛₗ, RingHom.id_apply, E.toGS.lieMap_lieMap, map_smul]
  erw [r, rate, map_mul, map_pow, map_natCast, smul_eq_mul, mul_left_comm]

open Cubic BSDSpec.Kato

lemma terrain (W : WeierstrassCurve ℚ) [W.IsElliptic] [DecidableEq H]
    (M : Post (ec W) K) [M.scheme.IsSmooth] (w : M.scheme.Lie) (b : LocalInt H) :
    ∃ f g : ℕ → H,
      Tendsto (fun j => f j / p.val^j) atTop
        (𝓝 (adjust W * (b * algebraMap K H (rate M w)))) ∧
      Tendsto (fun j => g j / p.val^j) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, chart (p.val^j • (π W).symm (out M (stroll M w b))) = some (f j, g j) := by
  obtain ⟨v, ⟨c0, t⟩, r⟩ := bearing M w b
  obtain ⟨c,h,x,z,⟨x0,z0⟩,d,u⟩ := coords W H
  have dx := t c h x
  have dz := t c h z
  erw [x0, (d v).1, mul_left_comm, gauge_apply, r] at dx
  erw [z0, (d v).2, mul_zero] at dz
  simp only [sub_zero] at dx dz
  refine ⟨_,_,dx,dz,?_⟩
  filter_upwards [c0.eventually (c.eventually_contains h)] with j hj
  specialize u (p.val^j • (π W).symm (out M (stroll M w b)))
  dsimp only at u
  rw [map_nsmul, AddEquiv.apply_symm_apply] at u
  exact u hj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Hike
