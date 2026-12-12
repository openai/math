module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Specialization
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SignTwist
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SquareInvariance
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MarkedMap
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations

/-!
# Specialization of a sign character at the boundary
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace Sparks
open Coefficients Sign Tangent Filter _root_.Topology

variable {S H D U : Hall} {C : Coast D U} {j : Hom S D}

lemma descend (f : Pass S H) (a : H.Aˣ) (e : f.ψ a.val = 1)
    {s t : S.Mark} {x y : H.Mark} (dx : f.pt (S.loc s) = H.loc x)
    (dy : f.pt (S.loc t) = H.loc y) (r : S.Route (S.loc s) (S.loc t)) :
    (eps a _ _ (f.send dx dy r) : ℂ) * root a y = root a x := by
  have sq z : root a (f.lift z) ^ 2 = 1 := by
    rw [root_sq, f.eval_lift, RingHom.comp_apply, e, map_one]
  have eq : root a (f.lift s) = root a (f.lift t) := by
    simpa using cross ((continuous_root a).comp f.lift.continuous)
      (g := fun _ => 1) continuous_const (fun _ => one_ne_zero)
      (fun z => (sq z).trans (one_pow 2).symm) s t
  have ds := (f.loc_lift s).trans dx
  have dt := (f.loc_lift t).trans dy
  have n : eps a _ _ (f.send (f.loc_lift s).symm (f.loc_lift t).symm r) = 1 :=
    (eps_pass a f 1 e s t r).trans (eps_square 1 1 (one_pow _) _ _ _)

  have h := congrArg (eps a _ _) (Hom.send_dock_square f.toHom f.toHom rfl
    (f.loc_lift s).symm (f.loc_lift t).symm dx dy ds dt r)
  rw [eps_trans,eps_trans,n,mul_one] at h
  rw [root_dock a _ _ ds, root_dock a _ _ dt, eq, ← h, Int.cast_mul]
  rcases eps_cases a _ _ (f.send dx dy r) with h'|h' <;> simp [h']

private lemma probe (a : H.Aˣ) (s t r) :
    (((arithmeticSystem a (ArithmeticSystem.powers 2 H Unit 0)).tr s t r).val () () : ℚ_[2]) =
      (eps a s t r : ℚ_[2]) := by
  change (eps a s t r • ((ArithmeticSystem.powers 2 H Unit 0).tr s t r).val) () () = _
  simp

lemma eps_up [Current] (L : OrdinarySpecialization C H) (a : H.Aˣ) {x y}
    (α : C.Wave x) (β : C.Wave y) (r) :
    eps a _ _ (L.out.sendLift _ _ (α.up β r)) =
      eps a _ _ (L.base.send (L.home_loc α) (L.home_loc β) r) := by
  have h := L.up (arithmeticSystem a (ArithmeticSystem.powers 2 H Unit 0)) α β r
  rw [ArithmeticSystem.pull_tr] at h
  apply Int.cast_injective (α := ℚ_[2])
  rw [← probe,← probe,h]

lemma eps_inertia [Current] (L : OrdinarySpecialization C H) (a : H.Aˣ) {x}
    (α : C.Wave x) :
    eps a _ _ (L.out.sendLift _ _ α.inertia) = 1 := by
  apply Int.cast_injective (α := ℚ_[2])
  rw [← probe,L.inertia_route,ArithmeticSystem.tr_refl]; simp

def ratio (f : Pass U H) (a : H.Aˣ) (z : U.Aˣ) (u : U.Mark) : ℂ :=
  root a (f.lift u) / U.eval u z.val

abbrev PulledRay (C : Coast D U) (j : Hom S D) (s : S.Mark) :=
  C.Wave (j.pt (S.loc s))

variable [Current]

structure BoundarySign (C : Coast D U) (j : Hom S D) (f : Pass U H) (a : H.Aˣ) (z : U.Aˣ) where
  val (s : S.Mark) (α : PulledRay C j s) : ℤ
  cases_ (s α) : val s α = 1 ∨ val s α = -1
  limit (s α) : Tendsto (ratio f a z ∘ α.lift) (𝓝[>] 0) (𝓝 (val s α : ℂ))
  turn (s) (α : PulledRay C j s) : eps a _ _ (f.sendLift _ _ α.inertia) = 1
  ar (s t) (α : PulledRay C j s) (β : PulledRay C j t) (r) :
    eps a _ _ (f.sendLift _ _ (α.up β (j.send rfl rfl r))) * val t β = val s α

lemma signal {f : Pass U H} {a : H.Aˣ} {z : U.Aˣ}
    (b : C.F.Aˣ) (fac : f.ψ a.val = C.loc.ψ b.val * z.val ^ 2)
    (dry : (C.base.comp j).ψ b.val = 1) :
    Nonempty (BoundarySign C j f a z) := by
  let L : OrdinarySpecialization C C.F := ⟨Hom.id _,pass C.loc,rfl⟩
  let g := root b ∘ L.out.lift
  have z_ne u := (z.isUnit.map (U.eval u)).ne_zero
  have ct : Continuous (ratio f a z) :=
    ((continuous_root a).comp f.lift.continuous).div
      ((Sol.continuous_apply _).comp U.loc.continuous) z_ne
  have sq u : ratio f a z u ^ 2 = g u ^ 2 := by
    dsimp only [ratio,g,Function.comp_apply]
    rw [div_pow,root_sq,root_sq,f.eval_lift,L.out.eval_lift,RingHom.comp_apply,
      RingHom.comp_apply,fac,map_mul,map_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ (z_ne u))]
    rfl
  have ng u : g u ≠ 0 := root_ne _ _
  let c := ratio f a z U.zero / g U.zero
  have cs : c ^ 2 = 1 := by rw [div_pow,sq,div_self (pow_ne_zero _ (ng _))]
  have ratio_eq u : ratio f a z u = c * g u := by
    rw [div_mul_eq_mul_div,eq_div_iff (ng _)]
    exact cross ct ((continuous_root b).comp L.out.lift.continuous) ng sq u _

  have eps_eq s t r : eps a _ _ (f.sendLift s t r) = eps b _ _ (L.out.sendLift s t r) := by
    let w := Units.map C.loc.ψ.toMonoidHom b
    rw [eps_pass a f (w * z^2) fac, eps_mul_sq, eps_pass b L.out w rfl]
  let p := pass (L.base.comp j)
  have dv : p.ψ b.val = 1 := dry
  have ys (s) (α : PulledRay C j s) : ∃ v : ℤ, (v = 1 ∨ v = -1) ∧
      (v : ℂ) = c * root b (L.home α) := by
    have e : (c * root b (L.home α)) ^ 2 = 1 := by
      rw [mul_pow,cs,one_mul,root_sq]
      change C.F.loc (L.home α) _ = 1
      rw [← L.home_loc]
      change S.eval s (p.ψ b.val) = 1
      rw [dv,map_one]
    rcases sq_eq_one_iff.mp e with i|i
    · exact ⟨1,Or.inl rfl,by rw [i]; simp⟩
    · exact ⟨-1,Or.inr rfl,by rw [i]; simp⟩
  choose v vn ve using ys
  refine ⟨⟨v,vn,?_,?_,?_⟩⟩
  · intro s α
    rw [ve]
    exact (tendsto_const_nhds.mul
      (((continuous_root b).tendsto _).comp (L.limit α))).congr
      (fun _ => (ratio_eq _).symm)
  · intro s α; rw [eps_eq,eps_inertia]
  · intro s t α β r
    erw [eps_eq, eps_up, ← j.comp_send]
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_mul,ve,ve,mul_left_comm]
    exact congrArg (c * ·) (descend p b dv _ _ r)
