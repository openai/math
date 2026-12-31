module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicTensor
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Lattice
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Tensor products commute with inverse limit and rationalization -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Function
open scoped TensorProduct

namespace Tower
variable {ℓ : ℕ} {T U V : Tower ℓ}

def Pair.IsTensor (p : T.Pair U V) : Prop := ∀ n, Bijective (liftTensor (p.app n))

lemma finite_tensor (M N : Type*) [AddCommGroup M] [AddCommGroup N]
    [Finite M] [Finite N] : Finite (M ⊗[ℤ] N) := by
  classical
  let := Fintype.ofFinite M
  refine Finite.of_surjective (fun f : M → N => ∑ x, x ⊗ₜ[ℤ] f x) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    refine ⟨fun w => if w = x then y else 0, ?_⟩
    beta_reduce
    rw [Finset.sum_eq_single x]
    · simp
    · intro w hw e; simp [e]
    · simp
  | add a b ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x+y, by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩

lemma Pair.IsTensor.finiteLevels {p : T.Pair U V} (h : p.IsTensor)
    (t : T.FiniteLevels) (u : U.FiniteLevels) : V.FiniteLevels := by
  intro n
  have := t n
  have := u n
  have := finite_tensor (T.obj n) (U.obj n)
  exact Finite.of_surjective _ (h n).2

open Filter

lemma FiniteLevels.eventually_stable (h : T.FiniteLevels) (a) :
    ∀ᶠ b in atTop, ∃ e : a ≤ b, ∀ x, ∃ y : T.lim, y.val a = T.drop e x := by
  obtain ⟨b,e,k⟩ := h.stable a
  filter_upwards [eventually_ge_atTop b] with c f
  refine ⟨le_trans e f, fun x => ?_⟩
  rw [← drop_drop T e f]
  exact k _

variable [Fact ℓ.Prime]

lemma FG.factor (h : T.FG) (t : T.FiniteLevels)
    {M : Type*} [AddCommGroup M] (f : T.lim →+ M)
    (k : ℕ) (e : ∀ x, (ℓ ^ k : ℕ) • f x = 0) :
    ∀ᶠ n in atTop, ∃ g : T.obj n →+ M, ∀ x : T.lim, g (x.val n) = f x := by
  obtain ⟨a,w⟩ := h.deep k
  have i (x y : T.lim) (he : x.val a = y.val a) : f x = f y := by
    obtain ⟨z,hz⟩ := w (x-y) (by rw [lim.sub_val,he,sub_self])
    rw [← sub_eq_zero, ← map_sub, ← hz,map_nsmul,e]
  filter_upwards [t.eventually_stable a] with n hn
  obtain ⟨b,u⟩ := hn
  choose s hs using u
  refine ⟨.mk' (fun x => f (s x)) ?_, fun x => i _ _ (by rw [hs,x.drop])⟩
  intro x y
  rw [← map_add]
  exact i _ _ (by rw [lim.add_val,hs,hs,hs,map_add])

variable {p : T.Pair U V}
namespace Pair.IsTensor

lemma factor (h : p.IsTensor)
    (t : T.FiniteLevels) (u : U.FiniteLevels) (tf : T.FG) (uf : U.FG)
    {M : Type*} [AddCommGroup M] (f : T.lim →+ U.lim →+ M)
    (k : ℕ) (e : ∀ x : M, (ℓ ^ k : ℕ) • x = 0) :
    ∀ᶠ n in atTop, ∃ g : V.obj n →+ M, ∀ x y, g ((p.lim x y).val n) = f x y := by
  obtain ⟨m,g,hg⟩ := (tf.factor t f k (fun _ => AddMonoidHom.ext fun _ => e _)).exists
  have : ∀ x, (ℓ ^ k : ℕ) • g.flip x = 0 := fun _ => AddMonoidHom.ext fun _ => e _
  filter_upwards [eventually_ge_atTop m, uf.factor u g.flip k this] with n b hn
  obtain ⟨w,hw⟩ := hn
  let s := AddEquiv.ofBijective _ (h n)
  refine ⟨(liftTensor (w.flip.comp (T.drop b))).comp s.symm.toAddMonoidHom, fun x y => ?_⟩
  rw [Pair.lim_val]
  rw [← liftTensor_tmul]
  change liftTensor (w.flip.comp (T.drop b)) (s.symm (s (x.val n ⊗ₜ y.val n))) = _
  rw [s.symm_apply_apply,liftTensor_tmul]
  change w (y.val _) (T.drop b (x.val _)) = _
  rw [x.drop,hw]
  exact DFunLike.congr_fun (hg x) y

variable (h : p.IsTensor)
    (t : T.FiniteLevels) (u : U.FiniteLevels) (tf : T.FG) (uf : U.FG)
include h t u tf uf

lemma lim : Bijective (TensorProduct.lift p.lim) := by
  have := tf.module
  have := uf.module
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    apply separate_mod ℓ
    intro k
    let r := mod ℓ (T.lim ⊗[ℤ_[ℓ]] U.lim) k
    let f := AddMonoidHom.mk' (fun x => r.comp ((TensorProduct.mk _ _ _) x).toAddMonoidHom)
      (fun _ _ => AddMonoidHom.ext fun _ => by simp)
    obtain ⟨n,g,hg⟩ := (h.factor t u tf uf f k (mod_killed _ _ _)).exists
    have : r z = g ((TensorProduct.lift p.lim z).val n) := by
      clear hz
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => simp [hx,hy]
      | tmul x y => rw [TensorProduct.lift.tmul,hg]; rfl
    simpa [hz] using this
  · refine surj_dense (TensorProduct.lift p.lim).toAddMonoidHom (fun n z => ?_)
    obtain ⟨m,⟨b,t'⟩,_,u'⟩ := ((t.eventually_stable n).and (u.eventually_stable n)).exists
    obtain ⟨w,hw⟩ := (h m).2 (z.val m)
    rw [← z.drop b, ← hw]
    clear hw
    induction w using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨x,hx⟩ := hx
      obtain ⟨y,hy⟩ := hy
      exact ⟨x+y, by rw [map_add,Tower.lim.add_val,hx,hy,map_add,map_add]⟩
    | tmul x y =>
      obtain ⟨x,hx⟩ := t' x
      obtain ⟨y,hy⟩ := u' y
      exact ⟨x ⊗ₜ y, by simp [hx,hy,liftTensor_tmul,p.drop]⟩

lemma fg : V.FG := by
  have := tf.module
  have := uf.module
  exact Module.Finite.of_surjective _ (h.lim t u tf uf).2

lemma Q : Bijective (TensorProduct.lift p.Q) := by
  let d : ℚ_[ℓ] ⊗[ℤ_[ℓ]] (T.lim ⊗[ℤ_[ℓ]] U.lim) ≃ₗ[ℚ_[ℓ]] T.Q ⊗[ℚ_[ℓ]] U.Q :=
    TensorProduct.AlgebraTensorModule.distribBaseChange _ _ _ _
  have i : (TensorProduct.lift p.Q).comp d.toLinearMap =
      (TensorProduct.lift p.lim).baseChange ℚ_[ℓ] := by
    ext x y
    simp [d]
    exact p.Q_of x y
  apply (d.bijective.of_comp_iff _).mp
  change Bijective ((TensorProduct.lift p.Q).comp d.toLinearMap)
  rw [i]
  exact (LinearEquiv.baseChange _ ℚ_[ℓ] _ _ (LinearEquiv.ofBijective _ (h.lim t u tf uf))).bijective

end Pair.IsTensor
end Tower

lemma Adic.isTensor {ℓ : ℕ} {S : Site} {X : Spc}
    (A B : Adic ℓ S X) (p) : ((A.tmul B).pt p).IsTensor := by
  intro n
  refine Eq.mp (congrArg Bijective (funext ?_)) bijective_id
  intro z
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, ← hx, ← hy]; rfl
  | tmul x y => rw [liftTensor_tmul]; rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
