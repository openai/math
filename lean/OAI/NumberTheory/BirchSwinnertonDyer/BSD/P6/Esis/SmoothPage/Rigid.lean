module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Pennant.Pennant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Flag

/-!
## Rigidity of fiber-constant forms

At nonzero level: a smooth closed signed form of low degree, if
fiber-constant on all charts (and, at t=0, fresh), is forced to be zero
(use the upper and lower shear for t>0).

-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate Matrix Module Function Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace BSD.P6.Esis

namespace SmoothPage

open Pennant Edge

variable {D t : ℕ} {X : Type} [TopologicalSpace X] {B : Scene X}
variable (b : Book D t B) {α β : B.Form} {M N : Label D} {x : Plane t}
variable {f g : (flat t).Form} {z : ℂ}


def Nice (f : (flat t).Form) : Prop := ∀ x, 0 < x.1.im → (flat t).Good f x
def Closed (f : (flat t).Form) : Prop := ∀ x, 0 < x.1.im → (flat t).d f x = 0
def Periodic (f : (flat t).Form) : Prop :=
  ∀ n x, 0 < x.1.im → f (addL n x) = f x

def Rigid (f : (flat t).Form) (z : ℂ) : Prop := ∀ v w, f (z,v) = f (z,w)
def Stiff (f : (flat t).Form) : Prop := ∀ z, 0 < z.im → Rigid f z

def Frozen (α : B.Form) : Prop := ∀ M, Stiff (b.pull M α)

lemma nice_pull (ha : ∀ q, B.Good α q) (M) : Nice (b.pull M α) :=
  b.good_iff.mp ha M

lemma closed_pull (ha : ∀ q, B.Good α q) (da : B.d α = 0) (M) : Closed (b.pull M α) :=
  fun x hx => by rw [← b.pull_d M hx (ha _), da, map_zero]; rfl

lemma Rigid.congr (h : Rigid f z) (e : ∀ v, f (z,v) = g (z,v)) : Rigid g z :=
  fun v w => by rw [← e, ← e, h v w]

lemma Stiff.periodic (h : Stiff f) : Periodic f :=
  fun _ _ hx => h _ hx _ _

lemma stiff_low (hn : Nice f) (hc : Closed f) (hr : Stiff f)
    (hd : ∀ x, 0 < x.1.im → Blade.Deg t (f x))
    (hs : ∀ x, 0 < x.1.im → Sings (f x)) {y : Plane t}
    (hx : 0 < x.1.im) (hy : 0 < y.1.im) : f x = f y := by
  let L : ℂ →L[ℝ] Plane t := ContinuousLinearMap.inl ..
  let F : ℂ → Blade (Plane t) := fun z => f (L z)
  have der {z : ℂ} (hz : 0 < z.im) : HasFDerivAt F (0 : ℂ →L[ℝ] _) z := by
    have hf := hn (L z) hz
    convert! hf.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt using 1
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.comp_apply, ← hf.cartan, hc (L z) hz, map_zero, zero_add]
    have e : (flat t).Agree (L z) (fun p => Blade.cut (L v) (f p)) 0 :=
      (near_high (x := L z) hz).mono fun p hp => (hs p hp).cut_zero (hd p hp) _
    rw [(flat t).d_congr e,map_zero]; rfl
  let U := {z : ℂ | 0 < z.im}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have cv : Convex ℝ U := convex_halfSpace_gt Complex.imLm.isLinear 0
  exact (hr _ hx x.2 0).trans ((op.is_const_of_fderiv_eq_zero cv.isPreconnected
    (fun _ hz => (der hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (der hz).fderiv) hx hy).trans (hr _ hy 0 y.2))

def wind (γ : Mob) (z : ℂ) : Plane t →ₗ[ℝ] Plane t :=
  (fderiv ℝ (mz γ) z).toLinearMap.prodMap (act ↑(γ⁻¹))

lemma D_move (γ : Mob) (hx : 0 < x.1.im) :
    (flat t).D (flat t) (move γ) x = wind γ x.1 := by
  let R := (act ↑(γ⁻¹) : Fiber t →ₗ[ℝ] Fiber t).toContinuousLinearMap
  have hm := ((mz_analytic (det_pos γ) hx).differentiableAt.restrictScalars ℝ).hasFDerivAt
  have h : HasFDerivAt (move γ) _ x := hm.prodMap x R.hasFDerivAt
  rw [Stage.D_room, h.fderiv]
  rfl

lemma wind_pull (γ : Mob) (hx : 0 < x.1.im) (f) :
    (flat t).pull (flat t) (move γ) f x = Blade.pull (wind γ x.1) (f (move γ x)) := by
  rw [Stage.pull_apply, D_move γ hx]
  rfl

lemma rigid_switch (γ : Mob) (hz : 0 < z.im)
    (h : Rigid (b.pull (tag γ M) α) (mz γ z)) : Rigid (b.pull M α) z := by
  intro v w
  rw [← b.pull_switch γ M α (z,v) hz, ← b.pull_switch γ M α (z,w) hz,
    wind_pull _ (x := (z,v)) hz, wind_pull _ (x := (z,w)) hz]
  exact congrArg _ (h _ _)

lemma rigid_tag (γ : Mob) (hz : 0 < z.im)
    (h : Rigid (b.pull M α) z) : Rigid (b.pull (tag γ M) α) (mz γ z) := by
  apply rigid_switch b γ⁻¹ (mz_pos (det_pos γ) hz)
  rwa [← tag_mul,inv_mul_cancel,tag_one,mz_inv_mz γ hz]

lemma Frozen.sings (hr : Frozen b α) (hs : b.Accent α) (M) (hx : 0 < x.1.im) :
    Sings (b.pull M α x) := by
  intro g
  have e : b.pull M α (g.page x) = b.pull M α x := hr M x.1 hx _ _
  exact (congrArg _ e.symm).trans (b.accent_iff.mp hs g M x hx)

lemma wind_up_stamp (z k) (a b : ℝ) (i : Fin t) :
    wind (up k) z (stamp i (a,b)) = stamp i (a,b+(-↑k)*a) := by
  ext <;> simp [wind,stamp_apply,inv_up,act_fst,act_snd]
  all_goals simp [up,Pi.single_apply] <;> split <;> ring

def down (k : ℤ) : Mob :=
  ⟨!![1,0;k,1], by simp [det_fin_two]⟩

lemma inv_down (k) : (down k)⁻¹ = down (-k) := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;> simp [down, Matrix.mul_apply, Fin.sum_univ_two]

lemma tag_down (M : Label D) : tag (down D) M = M := by
  have e : red D (down D) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [down]
  simp [tag,e]

lemma wind_down_stamp (z k) (a b : ℝ) (i : Fin t) :
    wind (down k) z (stamp i (a,b)) = stamp i (a+(-↑k)*b,b) := by
  ext <;> simp [wind,stamp_apply,inv_down,act_fst,act_snd]
  all_goals simp [down,Pi.single_apply] <;> split <;> ring

lemma tag_hits (M : Label D) (g : Step D) :
    ∃ γ : Mob, tag γ M = incl D g * M := by
  let det := GeneralLinearGroup.det (n := Fin 2) (R := ZMod D)
  have h : det (incl D g) = 1 := Units.ext g.prop
  let m := M⁻¹ * (incl D g)⁻¹ * M
  have hm : det m = 1 := by simp [m,h]
  let n : Step D := ⟨m,congrArg Units.val hm⟩
  obtain ⟨γ,hγ⟩ := red_surjective D n
  refine ⟨γ,?_⟩
  have e : incl D n = m := Units.ext rfl
  simp [tag,hγ,e,m,← mul_assoc]

lemma frozen_zero [NeZero D] {n : ℤ}
    (ha : ∀ q, B.Good α q) (da : B.d α = 0)
    (hd : B.Deg n α) (hn : n < t+1)
    (hs : b.Accent α) (ht : t=0 → b.Fresh α)
    (hr : Frozen b α) :
    α = 0 := by
  apply b.pull_ext
  intro M x hx
  rw [map_zero,Pi.zero_apply]
  have sg {y} N := hr.sings b (x := y) hs N
  have dg := b.deg_iff.mp hd
  by_cases he : n = t
  swap
  · exact (sg M hx).zero_of_low (dg M x hx) (by omega)
  subst n
  have K {x y} N := stiff_low (x := x) (y := y) (nice_pull b ha N) (closed_pull b ha da N) (hr N)
    (dg N) (fun _ h => sg N h)
  have W (γ : Mob) :
      Blade.pull (wind γ x.1) (b.pull (tag γ M) α x) = b.pull M α x := by
    rw [K _ hx (move_pos γ hx), ← wind_pull _ hx, b.pull_switch _ _ _ _ hx]
  by_cases h0 : t = 0
  · have step (g : Step D) : b.pull (incl D g * M) α x = b.pull M α x := by
      obtain ⟨γ,e⟩ := tag_hits M g
      rw [← e, ← W γ]
      have hz := dg (tag γ M) x hx
      rw [show (t:ℤ) = 0 by omega] at hz
      rw [← hz.eq, Blade.part_zero,map_smul,map_one]
    have s := ht h0 M x hx
    simp only [step, Finset.sum_const, Finset.card_univ] at s
    rw [← Nat.cast_smul_eq_nsmul ℂ] at s
    exact (smul_eq_zero.mp s).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  · apply (sg M hx).zero_of_shears (dg M x hx) h0
      (c := -((D:ℤ):ℝ)) (neg_ne_zero.mpr (by exact_mod_cast NeZero.ne D))
    · intro a c
      have w := W (up D)
      rw [tag_up] at w
      rw [← dye_pull _ (wind_up_stamp x.1 D a c), w]
    · intro a c
      have w := W (down D)
      rw [tag_down] at w
      rw [← dye_pull _ (wind_down_stamp x.1 D a c), w]

end SmoothPage
end BSD.P6.Esis

end
end OAI.NumberTheory.BirchSwinnertonDyer
