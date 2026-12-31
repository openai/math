module

public import OAI.NumberTheory.Langlands.AG.Net.K.H
import OAI.NumberTheory.Langlands.IsBCExact

/-!
# Gluing arrows and clearing cartesianness
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid BComplex Function

namespace Net.K
variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
  {P : BComplex A} {Q : BComplex B} {R : BComplex C}
  {φ : A ⟶ B} {ψ : B ⟶ C} {n : ℤ}

lemma exists_launch (a : ArrK P Q) (e : ⌊a⌋ₐ = φ) :
    ∃ u : maps φ P Q, launch u = a := by cases e; exact ⟨a.el, rfl⟩

lemma detect (p : P.IsPerf) {f g : ArrK P Q} (e : ⌊f⌋ₐ = ⌊g⌋ₐ)
    (agree : FLocal B (fun ψ => FF ψ →
      ∃ R, ∃ (b : ArrK Q R), ⌊b⌋ₐ = ψ ∧ Cart b ∧ f ≫ₐ b = g ≫ₐ b)) :
    f = g := by
  obtain ⟨u, m⟩ := exists_launch f e
  obtain ⟨v, n⟩ := exists_launch g rfl
  suffices u = v from m.symm.trans ((congrArg launch this).trans n)
  refine eq_local (A := B) (agree.mono ?_)
  intro C ψ d ff
  obtain ⟨R, b, t, c, h⟩ := d ff
  refine ⟨_, _, post_bc p b t rfl ff c, launch_injective ?_⟩
  rw [launch_post, launch_post, m, n, h]

set_option backward.isDefEq.respectTransparency.types false in
lemma glue (p : P.IsPerf) (φ : A ⟶ B) (c : FlatCover B)
    {z : ∀ i, BComplex (c.B i)} (b : ∀ i, ArrK Q (z i)) (a : ∀ i, ArrK P (z i))
    (bb : ∀ i, ⌊b i⌋ₐ = c.f i) (ba : ∀ i, ⌊a i⌋ₐ = φ ≫ c.f i)
    (cart : ∀ i, Cart (b i))
    (s : ∀ {D : CommAlgCat.{0} k} {w : BComplex D} (i j)
      (d : ArrK (z i) w) (e : ArrK (z j) w),
      Cart d → Cart e → FF ⌊d⌋ₐ → FF ⌊e⌋ₐ → b i ≫ₐ d = b j ≫ₐ e →
        a i ≫ₐ d = a j ≫ₐ e) :
    ∃ f, ⌊f⌋ₐ = φ ∧ ∀ i, f ≫ₐ b i = a i := by
  choose x hx using fun i => exists_launch (a i) (ba i)
  obtain ⟨y, hy⟩ := glue_elem c (fun i => post_bc p _ (bb i) rfl (c.flat i) (cart i)) x (by
    intro i j D α β f g eq
    obtain ⟨w, d, e, rfl, rfl, cd, ce, h⟩ :=
      overlap (cart i) (cart j) (a := α) (b := β) (by rw [bb, bb, eq])
    have ee : (φ ≫ c.f j) ≫ ⌊e⌋ₐ = (φ ≫ c.f i) ≫ ⌊d⌋ₐ := by simp [eq]
    refine ⟨_, _, post e rfl ee, post_bc p d rfl rfl f cd,
      fun z => launch_injective ?_, launch_injective ?_⟩
    · simp only [launch_post, Fluid.assoc, h]
    · rw [launch_post, launch_post, hx, hx]
      exact s _ _ _ _ cd ce f g h)
  exact ⟨launch y, rfl, fun i =>
    (launch_post _ (bb i) rfl _).symm.trans ((congrArg launch (hy i)).trans (hx i))⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma clearCart (p : P.IsPerf) (q : Q.IsPerf) {f : ArrK P Q}
    (s : FLocal B (fun ψ => FF ψ →
      ∃ R, ∃ (b : ArrK Q R), ⌊b⌋ₐ = ψ ∧ Cart b ∧ Cart (f ≫ₐ b))) :
    Cart f := by
  obtain ⟨Y, a, m, c, y⟩ := move p ⌊f⌋ₐ
  obtain ⟨g, e, n⟩ := c.lift (𝟙 B) f (by rw [m, Category.comp_id])
  have ff : FF (𝟙 B) := RingHom.Flat.id B
  rw [← n]
  refine c.comp (cart_of_onH g e ff y q fun i => IsBC.descend fun u => ?_)
  obtain ⟨_, _, v, rfl, d, h⟩ := s.exists_flat u
  obtain ⟨R, b, rfl, cb, t⟩ := h d
  refine ⟨_, _, _, d, ⟨v, rfl⟩, _, _, _, _, onH_bc b rfl d cb i, ?_⟩
  have r : ⌊g ≫ₐ b⌋ₐ = ⌊b⌋ₐ := by simp [e]
  have eq : ((onH b rfl i).comp (onH g e i) : _ →ₛₗ[(ring ⌊b⌋ₐ).comp (ring (𝟙 B))] _) =
      onH _ r i := LinearMap.ext fun x => (runH_comp ..).symm
  erw [eq]
  exact onH_bc _ r d (c.of_comp (by rw [← Fluid.assoc, n]; exact t)) i

end Net.K
end OAI.NumberTheory.Langlands.AG
