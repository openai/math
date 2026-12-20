module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact

/-!
# Tensor basic laws for coherent categories

Doesn't require strictification. Includes reflection of bundles
after multiplying by positive rank. In fact, tensoring by an object
of positive rank reflects inclusion of cuts, whether flat or not.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Sheet.Ob Sheet.Arr OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut}

@[simp] theorem r_one : W.r 1 = 1 := by
  simpa only [W.η.splits.unit_on.src,W.η.splits.unit_on.tgt,rk_eta,rk_one]
    using W.η.splits.unit_iso.rk_eq

@[simp] theorem r_mul (A B) : W.r (A * B) = W.r A * W.r B := by
  have t := W.η.splits.split_on A B
  simpa only [t.src,t.tgt,rk_mul,rk_eta] using
    (W.η.splits.split_iso A B (by wt) (by wt)).rk_eq

@[simp] theorem tor_mul : W.Tor (A * B) ↔ W.Tor A ∨ W.Tor B := by
  rw [Tor,r_mul,mul_eq_zero]
  rfl

@[wt] theorem Tor.mul_right {W : Coh} {A} (a : W.Tor A) (B) : W.Tor (A * B) :=
  W.tor_mul.mpr (Or.inl a)

@[wt] theorem Tor.mul_left {W : Coh} {B} (b : W.Tor B) (A) : W.Tor (A * B) :=
  W.tor_mul.mpr (Or.inr b)


@[simp] theorem d_one : W.d 1 = 0 := by
  have h := W.d_mul W.bundle_one 1
  rw [r_one,one_mul,one_mul,mul_one] at h
  exact (add_eq_left.mp h.symm)

theorem d_mul_comm (A B) : W.d (A * B) = W.d (B * A) :=
  W.d_iso (swap_on ..) (iso_swap ..)

theorem d_mul' (A) (b : W.Bundle B) :
    W.d (A * B) = W.r A * W.d B + W.d A * W.r B := by
  rw [d_mul_comm, W.d_mul b,add_comm,mul_comm (W.r B),mul_comm (W.d B)]

theorem charge_mul_full (hu : U ≤ A.full) (b : W.Bundle B) :
    W.charge (U * B.full) =
      len (W.η.cut U) * W.d B + W.charge U * W.r B := by
  have m := b.flat.mono_mul_id (mono_incl A U)
  have h := W.d_im (src_mul _ _) m
  rwa [im_mul, im_id, im_incl hu, src_incl, src_id,
    W.d_mul' _ b, W.r_sub hu, W.d_sub hu] at h

theorem charge_full_mul (a : W.Bundle A) (hu : U ≤ B.full) :
    W.charge (A.full * U) =
      W.r A * W.charge U + W.d A * len (W.η.cut U) := by
  have m := a.flat.mono_id_mul (mono_incl B U)
  have h := W.d_im (src_mul _ _) m
  rwa [im_mul, im_id, im_incl hu, src_id, src_incl,
    W.d_mul a, W.r_sub hu, W.d_sub hu] at h


private theorem refl_bundle (b : W.Bundle B) (p : 0 < W.r B)
    (h : (A * B).full = ⊥) : A.full = ⊥ := by
  have t : W.Tor (A * B) := W.tor_iff.mpr (by rw [← W.η.cut_fullT,h,W.η.cut_bot])
  have a := (W.tor_mul.mp t).resolve_right p.ne'
  have d : W.d (A * B) = 0 := by rw [d,h,W.charge.zero]
  rw [W.d_mul' _ b,a.r_eq,zero_mul,zero_add] at d
  exact a.full_eq_bot ((mul_eq_zero.mp d).resolve_right p.ne').le

private theorem refl_cut_bundle (hu : U ≤ A.full) (b : W.Bundle B) (p : 0 < W.r B)
    (h : U * B.full = ⊥) : U = ⊥ := by
  have m := b.flat.mono_mul_id (mono_incl A U)
  have e : ((A.sub U) * B).full = ⊥ := by
    apply (m.map_inj (by wt) bot_le).mp
    rwₒ [map_full, map_bot, im_mul, im_id, im_incl hu,h]
  rw [← im_incl hu, ← map_full (src_incl A U),
    W.refl_bundle b p e,map_bot]


theorem mul_full_eq_bot (hu : U ≤ A.full) (p : 0 < W.r B) :
    U * B.full = ⊥ ↔ U = ⊥ := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  obtain ⟨V,hv,t,b⟩ := W.exists_torsion B
  apply W.refl_cut_bundle hu b
  · simpa [W.r_quot hv,t]
  · rwₒ [← tgt_proj B V, ← (epi_proj B V).im, ← map_full (src_proj B V),
      ← map_id_mul hu, h, map_bot]

theorem mul_full_le_mul_full (hu : U ≤ A.full) (hv : V ≤ A.full) (p : 0 < W.r B) :
    U * B.full ≤ V * B.full ↔ U ≤ V := by
  constructor
  · intro h
    have e := (A.proj V * B.id).map_mono h
    rwₒ [map_mul_id,map_mul_id,map_proj_self,Cut.bot_mul_cut,le_bot_iff,
      W.mul_full_eq_bot (A := A.quot V) _ p,map_eq_bot_iff,ker_proj hv] at e
    exact e
  · exact fun h => mul_le_mul_left h _

theorem full_mul_le_full_mul (hu : U ≤ A.full) (hv : V ≤ A.full) (p : 0 < W.r B) :
    B.full * U ≤ B.full * V ↔ U ≤ V := by
  rwₒ [← (mono_swap B A).map_le_map_iff,map_swap_mul,map_swap_mul]
  exact W.mul_full_le_mul_full hu hv p

theorem full_mul_eq_bot (hu : U ≤ A.full) (p : 0 < W.r B) :
    B.full * U = ⊥ ↔ U = ⊥ := by
  simpa using W.full_mul_le_full_mul hu bot_le p


namespace Bundle
variable {W}

theorem mul_flip (h : W.Bundle (A * B)) : W.Bundle (B * A) :=
  h.of_iso (swap_on ..) (iso_swap ..)

/-- If a product is a bundle and the right factor has positive
rank, the left factor is a bundle. -/
theorem of_mul_left (h : W.Bundle (A * B)) (p : 0 < W.r B) : W.Bundle A := by
  rw [W.bundle_iff]
  intro U hu e
  have t := (W.tor_sub hu).mpr e
  have z := h.eq_zero_of_tor (f := A.incl U * B.id) (by wt) (t.mul_right B)
  apply (W.mul_full_eq_bot hu p).mp
  rw [← im_incl hu, ← im_id B, ← im_mul,z,im_zero]

theorem of_mul_right (h : W.Bundle (A * B)) (p : 0 < W.r A) : W.Bundle B :=
  h.mul_flip.of_mul_left p

theorem of_mul (h : W.Bundle (A * B)) (ne : (A * B).full ≠ ⊥) : W.Bundle A ∧ W.Bundle B := by
  have p := h.r_pos' ne
  rw [W.r_mul] at p
  exact ⟨h.of_mul_left (pos_of_mul_pos_right p (W.r_nonneg _)),
    h.of_mul_right (pos_of_mul_pos_left p (W.r_nonneg _))⟩

end Bundle

instance : W.C.EnoughFlat where
  cover X := by
    obtain ⟨p,t,b,e⟩ := W.exists_cover X
    exact ⟨p,t,e,b.flat⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
