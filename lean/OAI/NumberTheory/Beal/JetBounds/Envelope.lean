module

public import OAI.NumberTheory.Beal.JetBounds.Clear
public import OAI.NumberTheory.Beal.JetBounds.Aligned
public import OAI.NumberTheory.Beal.JetBounds.Bridge

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

variable {m : ℕ} (c : Clearing s v P m)
variable (T : Frame L P b) (I : Sector)

namespace Frame

def envelope (g : Strip b) : BProbe L I T.X :=
  T.C.star c.a (T.joint I 2 Finset.univ (fun σ => (m,σ)) g)

theorem le_envelope (g : Strip b) (σ) :
    T.C.star c.a (T.jet I (m,σ) 2 g) ≤ T.envelope c I g :=
  T.C.star_mono _ (Finset.le_sup (f := fun σ => T.jet I (m,σ) 2 g) (Finset.mem_univ _))

end Frame
namespace Clearing

/-- The envelope dominates a block profile. -/
theorem contains :
    ∃ B : ℝ, 0 ≤ B ∧
    ∀ {b : Budget v.resPrime} (_ : m ≤ b.shifts)
      {ι : Type} {u : Ultrafilter ι} {L : Series u}
      (T : Frame L P b) (I : Sector) (g : Strip b),
      T.block I m 2 (g.tilt B) ≤ T.envelope c I g := by
  obtain ⟨z, x, hz, hn, hd⟩ := P.bezout m c.a c.a_ne 2 (by decide)
  let i := branch v m 1
  refine ⟨P.w i z, P.w_nonneg .., ?_⟩
  intro b hm ι u L T I g
  rw [← T.block_teich I _ _ _ hz hn, T.C.star_congr
    (T.C.kill_dvd (T.kill_block I hm le_rfl g) hd)]
  refine (T.C.star_sum ..).trans (Finset.sup_le fun σ _ => ?_)
  refine le_trans ?_ (T.le_envelope c I g σ)
  rw [Frame.jet, ← Coeff.star_mul]
  exact T.C.star_anti (T.stable_block I m 2 g) (dvd_mul_right ..)

private theorem contacts (v : FinPlace K) (P : Prism v.resPrime K) (m : ℕ)
    [LinearOrder (K →+* ℂ_[v.resPrime])] :
    -Real.log (v.abv (discr K)) / factor v.resPrime m ≤
      2 * P.contacts Finset.univ (fun σ => (m,σ)) := by
  rw [← discr_norm v, Prism.contacts]
  simp only [Prism.w, ← Finset.sum_div, Finset.sum_neg_distrib, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (by rw [mul_neg]; exact neg_le_neg (P.contact_discr m)) (factor_pos ..).le

/-- Capacity with the discriminant saving. -/
theorem discount :
    ∃ H : ℝ,
    ∀ {b : Budget v.resPrime} (_ : m ≤ b.shifts)
      {ι : Type} {u : Ultrafilter ι} {L : Series u}
      (T : Frame L P b) (I : Sector) {g : Strip b} {D : Band},
      g.High D H →
      (T.envelope c I g).cap ≤
        Module.finrank ℚ K * (2*g.area - 2*((c.Z + s.δ v) / factor v.resPrime m) * D.width)
          + 2 * (Real.log (v.abv (discr K)) / factor v.resPrime m) * D.width := by
  let : LinearOrder (K →+* ℂ_[v.resPrime]) := IsWellOrder.linearOrder WellOrderingRel
  refine ⟨((2:ℕ):ℝ)^2 * P.contacts Finset.univ (fun σ => (m,σ)) +
    P.charge 2 Finset.univ (fun σ => (m,σ)) c.a, ?_⟩
  intro b hm ι u L T I g D hg
  rw [Frame.envelope, T.cap_star_joint I (fun _ _ => hm)
    (fun _ _ _ _ he => congrArg Prod.snd he) (by decide) le_rfl (fun _ _ => c.a_ne _) hg]
  simp only [Prism.charge, c.a_w, Finset.sum_const, Finset.card_univ, Embeddings.card,
    nsmul_eq_mul, Nat.cast_ofNat]
  have he := contacts v P m
  rw [neg_div] at he
  have := D.width_pos
  linear_combination (2*D.width) * he

end Clearing

end OAI.NumberTheory.Beal.Jets
