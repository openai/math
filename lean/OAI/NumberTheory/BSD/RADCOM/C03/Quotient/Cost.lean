module
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Saturation
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.J
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Defs

/-!
# Quotient cost API

Translations of basic cut identities (order reversed for the quotient
interpretation). Includes the tensor formula and the cost of modification
toward a target.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {A B : W.C.Ob} {U V : W.G.Cut}

lemma Bundle.qdeg_bot (h : W.Bundle A) : W.qdeg A ⊥ = W.d A := by
  simp [qdeg, h.deg_bot]

lemma qdeg_full (W : Coh) (A : W.C.Ob) :
    W.qdeg A (W.η.ob A).full = 0 := by simp [qdeg]

lemma Reg.qdeg (h : W.Reg A U) : W.qdeg A U = W.d (W.post A U) :=
  h.d_post.symm

lemma Reg.codim (h : W.Reg A U) :
    (W.η.ob A).codim U = W.r (W.post A U) :=
  h.r_post.symm

lemma Reg.qdeg_submod (hu : W.Reg A U) (hv : W.Reg A V) :
    W.qdeg A (U ⊓ V) + W.qdeg A (U ⊔ V) ≤ W.qdeg A U + W.qdeg A V := by
  unfold Coh.qdeg
  rw [sub_add_sub_comm, sub_add_sub_comm _ (W.deg A U)]
  exact sub_le_sub_left (W.supermod hu hv) _

lemma Integral.qdeg_submod {f} (h : W.Integral A B f) (hu : W.Reg A U) (hv : W.Reg B V) :
    W.qdeg A (U ⊓ f.comap V) + W.qdeg B (V ⊔ f.map U)
      ≤ W.qdeg A U + W.qdeg B V := by
  rw [← h.eta_lift]
  unfold qdeg
  rw [sub_add_sub_comm, sub_add_sub_comm _ (W.deg A U)]
  exact sub_le_sub_left (W.map_supermod (W.lift_on ..) hu hv) _

lemma Integral.qdeg_comap {f} (h : W.Integral A B f) (hv : W.Reg B V) :
    W.qdeg A (f.comap V) + W.qdeg B (V ⊔ f.im) ≤ W.qdeg B V := by
  have e := h.qdeg_submod h.left.reg_full hv
  rw [qdeg_full, zero_add, f.map_full h.on.src, inf_of_le_right] at e
  · exact e
  · rw [← h.on.src]
    exact f.comap_le_full V

lemma Isom.qdeg_map {f} (h : W.Isom A B f) (hu : W.Reg A U) :
    W.qdeg B (f.map U) = W.qdeg A U := by
  rw [qdeg, qdeg, h.deg_map hu, h.d]

/-- Loss in quotient notation. Use with `sum_cutDefect_le`. -/
lemma cutLoss_qdeg {f} (hf : f :ₒ A ⟶ B) (U V : W.G.Cut) :
    W.cutLoss f U V =
      W.qdeg A U + W.qdeg B V -
        W.qdeg A (U ⊓ (W.η.arr f).comap V) -
        W.qdeg B ((W.η.arr f).map U ⊔ V) := by
  rw [cutLoss, hf.src, hf.tgt]
  unfold qdeg
  ring

variable [W.Strict]

lemma Below.qdeg_le (h : W.Below A B) (hu : W.Reg A U) :
    W.qdeg A U ≤ W.qdeg B U := by
  rw [hu.qdeg, (h.reg_iff.mp hu).qdeg]
  exact (h.post hu).d_le

lemma Reg.qdeg_proj_map (hu : W.Reg A U) (hv : W.Reg A V) (h : U ≤ V) :
    W.qdeg (W.post A U) (((W.η.ob A).proj U).map V) = W.qdeg A V := by
  rw [Coh.qdeg, hu.d_post, hu.deg_proj_map hv h, Coh.qdeg]
  ring

lemma Reg.qdeg_proj_comap (hu : W.Reg A U) (hv : W.Reg (W.post A U) V) :
    W.qdeg A (((W.η.ob A).proj U).comap V) = W.qdeg (W.post A U) V := by
  rw [Coh.qdeg, hu.deg_proj_comap hv, Coh.qdeg, hu.d_post]
  ring

lemma Reg.qdeg_cross (hu : W.Reg A U) (hv : W.Reg B V) :
    W.qdeg (A * B) ((W.η.ob A).cross (W.η.ob B) U V) =
      (W.η.ob A).codim U * W.qdeg B V + W.qdeg A U * (W.η.ob B).codim V := by
  change W.qdeg _ (W.cyl A B U V) = _
  rw [Coh.qdeg, hu.deg_cyl hv, W.d_mul hu.bundle]
  change _ = (W.r A - len U) * (W.d B - _) + (W.d A - _) * (W.r B - len V)
  ring

namespace Place

variable (v : W.Place) {h : ℝ} (p : 0 ≤ h) (a : W.Bundle A) {S : W.C.Cut}
include p a

lemma below_qmod (S : W.C.Cut) : W.Below A (v.qmod h A S) := by
  simpa [qmod] using (v.below_modif p a S).shift v h

lemma bound_qmod (S : W.C.Cut) : v.Bound 0 h A (v.qmod h A S) :=
  ⟨p, a, by simpa using v.below_qmod p a S, (v.modif_below p a S).shift v h⟩

lemma bundle_qmod (S : W.C.Cut) : W.Bundle (v.qmod h A S) :=
  (v.below_qmod p a S).right

lemma eta_qmod (S : W.C.Cut) : W.η.ob (v.qmod h A S) = W.η.ob A :=
  (v.below_qmod p a S).eta.symm

lemma reg_qmod (S : W.C.Cut) :
    W.Reg (v.qmod h A S) U ↔ W.Reg A U :=
  (v.below_qmod p a S).reg_iff.symm

lemma qmod_bot : v.qmod h A ⊥ = A := by
  simp [qmod, v.modif_bot p a]

lemma qmod_full : v.qmod h A (v.red h A).full = v.shift h A := by
  rw [qmod, modif_full v p a]

lemma qmod_mono {S' : W.C.Cut} (hS : S ≤ S') :
    W.Below (v.qmod h A S) (v.qmod h A S') :=
  (v.modif_mono p a hS).shift v h

lemma qmod_mul_full (b : W.Bundle B) (hS : S ≤ (v.red h A).full) :
    v.qmod h (A * B) (S * B.full) = v.qmod h A S * B := by
  rw [qmod, qmod, v.modif_mul_full p a b hS, shift_mul]

lemma qmod_full_mul (b : W.Bundle B) (hS : S ≤ (v.red h B).full) :
    v.qmod h (A * B) (A.full * S) = A * v.qmod h B S := by
  rw [qmod, qmod, v.modif_full_mul p a b hS, mul_shift]

lemma d_qmod (hS : S ≤ (v.red h A).full) :
    W.d (v.qmod h A S) = W.d A + W.charge S := by
  rw [qmod, d_shift, v.d_modif p a hS, d_shift, (v.modif_below p a S).r]
  ring

omit a
lemma integral_qmod_iff {f} (hf : W.Integral A B f)
    (hS : S ≤ (v.red h A).full) (S' : W.C.Cut) :
    W.Integral (v.qmod h A S) (v.qmod h B S') f ↔
      (v.redArr h (W.lift A B f)).map S ≤ S' := by
  rw [qmod, qmod, integral_shift, v.integral_modif_iff p hf hS]

lemma deg_qmod (hu : W.Reg A U) (hS : S ≤ (v.red h A).full) :
    W.deg (v.qmod h A S) U = W.deg A U + W.charge (v.spec h A U ⊓ S) := by
  rw [qmod, v.deg_shift h ((v.modif_below p hu.bundle S).reg_iff.mpr hu),
    hu.deg_modif p hS, Charge.gap, (hu.dom v).charge_spec p]
  ring

lemma qdeg_qmod (hu : W.Reg A U) (hS : S ≤ (v.red h A).full) :
    W.qdeg (v.qmod h A S) U = W.qdeg A U + W.charge.gap S (v.spec h A U) := by
  rw [qdeg, qdeg, v.d_qmod p hu.bundle hS, v.deg_qmod p hu hS,
    Charge.gap, inf_comm S]
  ring

omit p
lemma qdeg_shift (t : ℝ) (hu : W.Reg A U) :
    W.qdeg (v.shift t A) U =
      W.qdeg A U + v.weight * t * (W.η.ob A).codim U := by
  rw [qdeg, qdeg, d_shift, v.deg_shift t hu]
  change _ = _ + _ * (W.r A - len U)
  ring

end Place
end OAI.NumberTheory.BSD.RADCOM.Coh
