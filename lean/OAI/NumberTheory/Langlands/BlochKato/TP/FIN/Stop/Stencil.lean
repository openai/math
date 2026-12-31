module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Stripe.StripeLink
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Stop

/-! Stencil: recovering bands from two-width presentations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function
open scoped DC

namespace Stop

variable {R : Type} [Ring R]

abbrev stripe (X : Stop R) (n : ℕ) : Stripe R :=
  ⟨_,_,X.dh.f n⟩

abbrev outer (X : Stop R) (n : ℕ) : Stripe R :=
  ⟨_,_,X.sw.f n⟩

namespace Cart
variable {X Y : Stop R} (c : X.Cart) (n : ℕ)
include c

lemma border : (X.stripe n).Maps (X.outer n) (X.ds.f n) (X.hw.f n) := by
  unfold Stripe.Maps
  ext x
  exact (c n).comm x

/-- Excision across the MV square. -/
def slip : (X.stripe n).Band ≃ₗ[R] (X.outer n).Band :=
  .ofBijective _ ((c.border n).of_mv (c n)).bijective

def stencil : (X.W.X n).cycles 0 →ₗ[R] (X.stripe n).Band :=
  (c.slip n).symm.toLinearMap.comp (X.outer n).ink

lemma slip_stencil (z) : c.slip n (c.stencil n z) = (X.outer n).ink z :=
  (c.slip n).apply_symm_apply _

lemma stencil_hot (z) :
    c.stencil n ((X.hw.f n).cycles 0 z) = (X.stripe n).ink z := by
  apply (c.slip n).injective
  rw [slip_stencil]
  exact ((c.border n).pass_ink z).symm


lemma exact_stencil (snd : (X.outer n).Sound) :
    Exact ((X.sw.f n).cycles 0) (c.stencil n) := by
  intro z
  rw [← (c.slip n).injective.eq_iff, slip_stencil, map_zero]
  exact ((X.outer n).short snd).exact_cycles 0 z

lemma surjective_stencil (snd : (X.outer n).Sound) (v : (X.S.X n).Van 1) :
    Surjective (c.stencil n) := by
  intro z
  obtain ⟨x,hx⟩ := (((X.outer n).short snd).ses_cycles 0 v).surj (c.slip n z)
  exact ⟨x,(c.slip n).injective ((c.slip_stencil n x).trans hx)⟩

lemma send_stencil (snd : (X.stripe n).Sound) (z) :
    (X.stripe n).send (c.stencil n z) = c.step n z := by
  obtain ⟨x,px,dx,cx⟩ := (X.D.X n).exists_cls (c.step n z)
  obtain ⟨a,b,e,pa,_,da,_⟩ := c.split z px dx cx.symm
  have ha : (X.stripe n).proj.f a = (c.stencil n z).val := by
    apply (c.border n).parallel_injective (c n)
    rw [(c.border n).parallel_proj]
    change _ = (c.slip n (c.stencil n z)).val
    rw [slip_stencil]
    change _ = (X.outer n).proj.f z.val
    have u : (X.outer n).proj.f ((X.sw.f n).f b) = 0 :=
      (X.outer n).i.range.proj_zero.mpr ⟨_,rfl⟩
    rw [← e,map_sub,u,sub_zero]
  have δ := ((X.stripe n).short snd).δ_cls 0 1 rfl px pa da.symm

  rw [ha,DC.cls_val] at δ
  rw [snd.formula]
  exact δ.trans cx

lemma stencil_map (d : Y.Cart)
    {lo : X.D.X n ⟶d Y.D.X n} {hi : X.H.X n ⟶d Y.H.X n}
    {stakes : X.S.X n ⟶d Y.S.X n} {wide : X.W.X n ⟶d Y.W.X n}
    (mi : (X.stripe n).Maps (Y.stripe n) lo hi)
    (mo : (X.outer n).Maps (Y.outer n) stakes wide)
    (sq : wide.comp (X.hw.f n) = (Y.hw.f n).comp hi) (z) :
    d.stencil n (wide.cycles 0 z) =
      (X.stripe n).pass (Y.stripe n) hi (c.stencil n z) := by
  apply (d.slip n).injective
  rw [slip_stencil,← mo.pass_ink,← c.slip_stencil]
  exact ((c.border n).pass_pass mo _).trans
    (by rw [sq]; exact (mi.pass_pass (d.border n) _).symm)

end Cart
end Stop

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
