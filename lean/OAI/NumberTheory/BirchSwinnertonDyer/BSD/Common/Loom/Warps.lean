module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Scissors

/-! Coherent estimates on two affine charts with a Laurent coordinate. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Loom

open Ctx Sch

variable {R S : Type} [CommRing R] [CommRing S] {X : Sch R}
variable {C : Ctx X} {w : C.Code}
open Filter

/-- Multiply by a function, typically a coordinate on an affine chart finite over the affine line. -/
abbrev walk (t : X.Func) : Module.End R X.Func := LinearMap.mulLeft R t

section
variable {Y : Sch R} {t : X.Func} {u : Y ⟶ X}

lemma up_emit (x : C.Palette) (hx : Tone w x) (f : X.Func) :
    print x hx (walk t f) = shift w t (print x hx f) :=
  (shift_print ..).symm

lemma up_pair (y : C.Palette) (hy : Tone w⁻¹ y) (z : wt w) :
    pair y hy (shift w t z) = walk t (pair y hy z) :=
  C.oil_injective (by change _ = C.oil (_ * _); simp [mul_assoc])

lemma weighted_shore [X.Aff] (a : Shore (walk t) (walk (u.pullFun t)) u.pullFun.toLinearMap)
    (w : C.Code) :
    Shore (shift w t) (shift _ (u.pullFun t)) (sendWt w u) := by
  obtain ⟨ι,_,x,y,hx,hy,e⟩ := dual_pair w
  have hy' := fun i => ((hy i).rinse u).change (map_inv _ _)
  exact {
    orbital := a.orbital.family (fun i => print _ (hx i)) (fun _ _ => up_emit ..) (by
      intro P h z
      rw [← expand hx hy e z]
      exact Submodule.sum_mem _ fun i _ => h i _)
    step := send_shift t u

    zero := by
      intro z hz
      filter_upwards [eventually_all.mpr (fun i => a.zero (pair _ (hy i) z) (by
        rw [AlgHom.toLinearMap_apply,send_pair,hz,map_zero]))] with n hn
      rw [← expand hx hy e ((shift w t ^ n) z)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [step_pow (up_pair _ _) n z, hn, map_zero]
    clear := by
      intro z
      filter_upwards [eventually_all.mpr (fun i => a.clear (pair _ (hy' i) z))] with n hn
      rw [← expand (fun i => (hx i).rinse u) hy'
        (by simpa using congrArg (C.rinse u) e) ((shift _ _ ^ n) z)]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨v,hv⟩ := hn i
      refine ⟨print _ (hx i) v, ?_⟩
      rw [send_print, step_pow (up_pair _ _) n z, ← hv]
      rfl }

end

/-- The overlap coordinate on each chart. -/
structure Shuttle (G : Gate X) where
  t : ∀ i, (G.arm i).obj.Func
  unit : (G.link false).pullFun (t false) * (G.link true).pullFun (t true) = 1
  shore : ∀ i, Shore (walk (t i)) (walk ((G.link i).pullFun (t i)))
    (G.link i).pullFun.toLinearMap

variable {G : Gate X}
namespace Shuttle
variable (Sht : Shuttle G)

def d (i : Bool) : G.heart.obj.Func := (G.link i).pullFun (Sht.t i)

lemma d_mul (i : Bool) : Sht.d i * Sht.d (!i) = 1 := by
  cases i
  · exact Sht.unit
  · rw [mul_comm]; exact Sht.unit

def rotate (w : C.Code) (i : Bool) : Module.End R (wt (G.hub w)) :=
  shift _ (Sht.d i)

lemma cancel (i : Bool) (z : wt (G.hub w)) :
    Sht.rotate w i (Sht.rotate w (!i) z) = z := by
  apply Subtype.ext
  rw [rotate,rotate, shift_val,shift_val,← mul_assoc,← map_mul,d_mul,map_one,one_mul]

lemma side (w : C.Code) (i : Bool) :
    Shore (shift _ (Sht.t i)) (Sht.rotate w i) (G.residue w i) :=
  weighted_shore (Sht.shore i) (G.tip w i)

include Sht

lemma finite [IsNoetherianRing R] (w : C.Code) : Module.Finite R (wt w) := by
  have : Module.Finite R (LinearMap.ker (G.delta w)) :=
    (Sht.side w false).finite_kernel (Sht.side w true) (Sht.cancel false) (Sht.cancel true)
  let f : wt w →ₗ[R] (LinearMap.ker (G.delta w)) := (G.cut w).codRestrict _ (G.full w).apply_apply_eq_zero
  exact Module.Finite.equiv (LinearEquiv.ofBijective f
    ⟨fun _ _ e => G.injective w (congrArg (fun x : LinearMap.ker (G.delta w) => x.val) e),
    fun x => ((G.full w x.val).mp x.2).imp (fun _ e => Subtype.ext e)⟩).symm

lemma finite_func [IsNoetherianRing R] : Module.Finite R X.Func := by
  have := Sht.finite (C := Ctx.unit X) 1
  exact Module.Finite.equiv (Ctx.unit X).oilEquiv.symm

lemma overflow :
    ∃ P : Submodule R G.heart.obj.Func, P.FG ∧
      ((LinearMap.range (G.link false).pullFun.toLinearMap ⊔
        LinearMap.range (G.link true).pullFun.toLinearMap) ⊔ P) = ⊤ := by
  have hop (i : Bool) (z : G.heart.obj.Func) :
      walk (Sht.d i) (walk (Sht.d (!i)) z) = z := by
    change _ * (_ * z) = z
    rw [← mul_assoc,d_mul,one_mul]
  simpa only [range_diff] using
    (Sht.shore false).overflow (Sht.shore true) (hop false) (hop true)

end Shuttle

structure Lamp (D : Shuttle G) (h : C.Code) where
  x : Bool → C.Palette
  tone : ∀ i, Tone h (x i)
  unit : ∀ i, IsUnit (C.rinse (G.arm i).ι (x i))
  ratio : ∀ i, C.rinse G.heart.ι (x (!i)) =
    (C.pull G.heart.ι).oil (D.d i) * C.rinse G.heart.ι (x i)

namespace Lamp

variable {D : Shuttle G} {h : C.Code} (L : Lamp D h)

lemma unit_hub (i : Bool) : IsUnit (C.rinse G.heart.ι (L.x i)) :=
  (L.unit i).map (G.edge i)

def byArm (w : C.Code) (n : ℕ) (i : Bool) :
    wt (G.tip w i) ≃ₗ[R] wt (G.tip (w*h^n) i) :=
  (((L.tone i).rinse _).pow n).swing ((L.unit i).pow n) (by simp [Gate.tip])

def byHub (w : C.Code) (n : ℕ) (i : Bool) :
    wt (G.hub w) ≃ₗ[R] wt (G.hub (w*h^n)) :=
  (((L.tone i).rinse _).pow n).swing ((L.unit_hub i).pow n) (by simp [Gate.hub])

lemma same (n : ℕ) (i : Bool) (x : wt (G.tip w i)) :
    G.residue _ _ (L.byArm w n i x) = L.byHub w n i (G.residue w i x) := by
  apply Subtype.ext
  simp [byArm,byHub]

lemma other (n : ℕ) (i : Bool) (y : wt (G.hub w)) :
    L.byHub w n (!i) y = L.byHub w n i ((D.rotate w i ^ n) y) := by
  apply Subtype.ext
  rw [byHub,byHub,Tone.swing_val,Tone.swing_val,ratio,mul_pow, Shuttle.rotate, shift_pow_val]
  ac_rfl

lemma turn (n : ℕ) (z : G.Duo w) :
    G.delta _ (LinearEquiv.prodCongr (L.byArm w n false) (L.byArm w n true) z) =
      L.byHub w n false
        (diff (G.residue w false) (((D.rotate w false)^n).comp (G.residue w true)) z) := by
  rw [Gate.delta,diff_apply,diff_apply,map_sub]
  change G.residue _ _ (L.byArm w n false z.1) - G.residue _ _ (L.byArm w n true z.2) = _
  rw [same,same]
  exact congrArg (_ - ·) (L.other n false _)

include L

lemma ruled [IsNoetherianRing R] (w : C.Code) {ι : Type*} [Fintype ι] (r : ι → R) :
    ∀ᶠ n : ℕ in atTop, G.Acyclic (w * h^n) ∧ Lifts r (G.delta (w * h^n)) := by
  have a := D.side w false
  have b := D.side w true
  filter_upwards [a.acyclic b (D.cancel false) (D.cancel true),
    a.lifts r b (D.cancel false) (D.cancel true)] with n h₁ h₂
  exact move_lifts r _ _ _ _ (L.turn n) h₁ h₂

lemma acyclic [IsNoetherianRing R] (w : C.Code) :
    ∀ᶠ n : ℕ in atTop, G.Acyclic (w * h^n) :=
  (L.ruled w (fun _ : Unit => 0)).mono fun _ e => e.1

lemma transfer [IsNoetherianRing R] (w : C.Code) (k : Type) [Field k] [Algebra R k] :
    ∀ᶠ n : ℕ in atTop, Transfer (liftWt (w * h^n) (algebraMap R k)) := by
  obtain ⟨s,e⟩ := IsNoetherian.noetherian (RingHom.ker (algebraMap R k))
  filter_upwards [L.ruled w (fun i : s => i.val)] with n hn
  exact G.field_base _ (by simpa [Ideal.span] using e) hn.1 hn.2

lemma extend (i : Bool) (x : wt (G.tip w i)) :
    ∀ᶠ n : ℕ in atTop, ∃ y, Tone (w * h^n) y ∧ C.rinse (G.arm i).ι y = L.byArm w n i x := by
  filter_upwards [(D.side w (!i)).clear (G.residue w i x)] with n hn
  obtain ⟨z,hz⟩ := hn
  have e :
      G.residue _ i (L.byArm w n i x) =
      G.residue _ (!i) (L.byArm w n (!i) z) := by
    rw [same,same,hz]
    simpa using L.other n (!i) (G.residue w i x)
  have ex := congrArg Subtype.val e
  rw [Gate.residue_val,Gate.residue_val] at ex
  cases i
  · obtain ⟨y,hy,a,_⟩ := G.glue (tone_of _) (tone_of _) ex
    exact ⟨y,hy,a⟩
  · obtain ⟨y,hy,_,a⟩ := G.glue (tone_of _) (tone_of _) ex.symm
    exact ⟨y,hy,a⟩

lemma near (w : C.Code) (i : Bool) :
    ∀ᶠ n : ℕ in atTop, ∀ a : (C.pull (G.arm i).ι).Sample,
      ∃ y, Tone (w * h^n) y ∧ a.probe (C.rinse (G.arm i).ι y) ≠ 0 := by
  obtain ⟨ι,_,x,y,hx,_,e⟩ := dual_pair (G.tip w i)
  filter_upwards [eventually_all.mpr (fun j => L.extend i ⟨_,hx j⟩)] with n hn a

  obtain ⟨j,hj⟩ : ∃ j, a.probe (x j) ≠ 0 := by
    by_contra! c
    simpa [c] using congrArg a.probe e
  obtain ⟨z,hz,r⟩ := hn j
  refine ⟨z,hz,?_⟩
  rw [r,byArm,Tone.swing_val,map_mul,map_pow]
  exact mul_ne_zero hj (pow_ne_zero _ ((L.unit i).map _).ne_zero)

lemma generated (w : C.Code) : ∀ᶠ n : ℕ in atTop, Generated (w * h^n) := by
  filter_upwards [eventually_all.mpr (L.near w)] with n hn a
  obtain ⟨i,hi⟩ := G.cover a.pt
  exact hn i ⟨a.K,a.ι,⟨a.pt,hi⟩,a.label⟩

end Lamp
end BSD.Common.Loom

end OAI.NumberTheory.BirchSwinnertonDyer
