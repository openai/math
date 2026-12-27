module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able.Pennant.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able.Yaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able.Axle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Translate

/-!
# The theta formula
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able

open Common CategoryTheory
open Filter hiding principal

open Sch Cartier EC.Capstan
open scoped LocalNorm

attribute [local instance] integral_curve proper_curve smooth_dim_curve

variable {E : EC ℚ} {q : Nat.Primes} {C : E.Capstan q}

namespace Pennant
open Cubic

variable (w : Pennant C)

section

variable {W : WeierstrassCurve (Pool q)} [W.IsElliptic] (i : Keel E q ≅ grp W) (M : Post E q)

def model : Deck E q ≅ space W :=
  (Keel E q).translateIso (-M) ≪≫ (GS.forgetSpace _).mapIso i

lemma model_apply (P : Post E q) : (model i M).hom.app _ P = i.hom.app _ (P-M) := by
  change i.hom.app _ (((Keel E q).translate (-M)).onPts _ P) = _
  rw [GS.translate_onPts, GS.extend_self, sub_eq_add_neg]

lemma away (P : Post E q) (h : P ≠ M) : ∃ x y, At (model i M) P x y := by
  have g : Function.Injective (i.hom.app (algebraMap _ (Pool q))) :=
    (GS.mono_iff_app _).mp (by infer_instance) _
  obtain ⟨x,y,z,e⟩ := (aff_or_zero W _ (i.hom.app _ (P-M))).resolve_right
    (fun e => (sub_ne_zero.mpr h) (g (e.trans (map_zero _).symm)))
  exact ⟨x,y,z,(model_apply i M P).trans e⟩

end

private lemma pair_model (θ : C.Theta) (A B M : Post E q)
    (e : A+B=M+M) (h : A ≠ M) :
    ∃ (W : WeierstrassCurve (Pool q)) (_ : W.IsElliptic) (i : Deck E q ≅ space W),
      (∀ P : Post E q, P ≠ M → ∃ x y, At i P x y) ∧
      ∃ (n : ℤ) (c a y : Pool q), c ≠ 0 ∧ At i A a y ∧
        ∀ u ≠ 0, C.t u ≠ M → ∀ x z, At (r := algebraMap _ (Pool q)) i (C.t u) x z →
          x - a = c * u^n * (fan C.q (u/w.v A) * fan C.q (u/w.v B)
            / (fan C.q (u/w.v M))^2) := by
  obtain ⟨W,hW,i,θ⟩ := θ
  let v := w.v A / w.v M
  have sv : v ≠ 0 := div_ne_zero (w.ne _) (w.ne _)
  have vt : C.t v = A-M := by
    unfold v
    rw [C.div (w.ne _) (w.ne _), w.lift, w.lift]
  have bt : C.t (w.v M / v) = C.t (w.v B) := by
    rw [C.div (w.ne _) sv,w.lift,w.lift,vt]
    linear_combination (norm := abel) -e

  obtain ⟨n,c,hc,r⟩ := fan_move C (div_ne_zero (w.ne _) sv) (w.ne _) bt
  obtain ⟨d,hd,s⟩ := θ v sv (vt.trans_ne (sub_ne_zero.mpr h))
  obtain ⟨a,y,pa⟩ := away i M A h
  refine ⟨W,hW,model i M,away i M,n,d*c,a,y,mul_ne_zero hd hc,pa,
    fun u hu hm x z pu => ?_⟩
  have ut : C.t (u/w.v M) = C.t u - M := by rw [C.div hu (w.ne _),w.lift]
  rw [s _ (div_ne_zero hu (w.ne _)) (ut.trans_ne (sub_ne_zero.mpr hm))
    x z pu.choose a y pa.choose ?_ ?_]
  · rw [show u/w.v M*v = u/(w.v M / v) by field_simp,
      show u/w.v M / v = u/w.v A by unfold v; field_simp [w.ne],
      r _ hu]
    ring
  · rw [ut]
    exact (model_apply i M _).symm.trans pu.choose_spec
  · rw [vt]
    exact (model_apply i M _).symm.trans pa.choose_spec

private lemma furnish (θ : C.Theta) (z A B M : Post E q)
    (e : A+B=M+M) (h : A ≠ B) (az : A ≠ z) (bz : B ≠ z) (mz : M ≠ z) :
    ∃ f ∈ w.box (pure z ⊔ cofinite),
      principal f = point A + point B - (point M + point M) := by
  have am : A ≠ M := by rintro rfl; exact h (add_left_cancel e).symm
  have bm : B ≠ M := by rintro rfl; exact h (add_right_cancel e)
  obtain ⟨W,hW,i,off,n,c,a,y,hc,p,formula⟩ := w.pair_model θ A B M e am
  obtain ⟨b,t,pt⟩ := off B bm
  have eq : b = a := by
    rw [← sub_eq_zero,formula (w.v B) (w.ne _) ((w.lift _).trans_ne bm) b t (by rw [w.lift]; exact pt),
      div_self (w.ne B),
      (fan_eq_zero C.small C.q_ne one_ne_zero).mpr ((C.ker one_ne_zero).mp C.one)]
    simp
  subst b
  obtain ⟨f,d,s⟩ := p.pair pt h M off
  refine ⟨f,⟨n,c,hc,?_⟩,d⟩
  have ev {P} (hp : P ≠ z) : ∀ᶠ Q in pure z ⊔ cofinite, Q ≠ P :=
    eventually_sup.mpr ⟨eventually_pure.mpr hp.symm, eventually_cofinite_ne P⟩
  filter_upwards [ev az,ev bz, ev mz] with P ha hb hm u hu e
  subst P
  obtain ⟨x,y,px⟩ := off _ hm

  rw [d,cloth_sub,cloth_add,cloth_add,cloth_point,cloth_point,cloth_point,
    thread_eq _ hu ha,thread_eq _ hu hb,thread_eq _ hu hm,←pow_two,
    ← formula u hu hm x y px]
  exact s _ _ _ px

/-- For any nonzero rational function on the base-changed elliptic curve:
the theta formula on all points off the support of the divisor. -/
theorem theta (θ : C.Theta) (f : (Deck E q).ffˣ) :
    ∃ (n : ℤ) (c : Pool q), c ≠ 0 ∧ ∀ u ≠ 0, (principal f).coeff (C.t u) = 0 →
      Reads f (C.t u) (c * u^n *
        (toWeil (principal f)).prod (fun P b => fan C.q (u / w.v P) ^ b)) := by
  refine w.patch _ fun z hf => ?_
  let : AddCommGroup ((Deck E q).pts (Pool q)) := inferInstanceAs (AddCommGroup (Post E q))
  refine axle (genus E q) z ?_ _ (fun g a => w.box_scalar g _ a) (w.furnish θ z) _ hf
  intro P
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (w.v P) (show (2:ℕ) > 0 by decide)
  have h : t ≠ 0 := by rintro rfl; exact w.ne P (by simp [← ht])
  exact ⟨C.t t, by rw [← C.mul h h,←pow_two,ht,w.lift]⟩

end Pennant

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able
