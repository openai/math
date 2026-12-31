module

public import OAI.NumberTheory.Langlands.ED.Physical.Cardinal

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

open scoped Quaternion

/-- Gauge factor multiplying the J-axis (label w and action J).
The same factor thus acts *inversely* on form coordinates ω. -/
abbrev Tint := {t : ℂ // ‖t‖ = 1}

/-- Label as measured relative to phase t, converted to central axes. -/
def rawLabel (t : Tint) (q : Label) : Label := ⟨q.z,t.val*q.w⟩

/-- Form from central axes converted to phase t. -/
def tint (t : Tint) (q : Label) : Label := ⟨q.z,conj t.val*q.w⟩

lemma raw_tint (t : Tint) (q) : rawLabel t (tint t q) = q := by
  unfold rawLabel tint
  dsimp
  rw [← mul_assoc,Complex.mul_conj,← Complex.sq_norm,t.property]
  simp

lemma tint_raw (t : Tint) (q) : tint t (rawLabel t q) = q := by
  unfold rawLabel tint
  dsimp
  rw [← mul_assoc,mul_comm _ t.val,Complex.mul_conj,← Complex.sq_norm,t.property]
  simp

def raw (t : Tint) : Labels ≃ Labels :=
  Equiv.subtypeEquiv ⟨rawLabel t,tint t,tint_raw _,raw_tint _⟩ (fun _ => by
    dsimp [Label.Unit,rawLabel]; rw [norm_mul,t.property,one_mul])

lemma halo_tint (t : Tint) (p q : Label) :
    (p * tint t q).halo = (rawLabel t p * q).halo := by
  change -2 * (p.z*q.z - p.w*conj (conj t.val*q.w)).re =
    -2 * (p.z*q.z - t.val*p.w*conj q.w).re
  rw [map_mul,starRingEnd_self_apply, ← mul_assoc, mul_comm p.w]

lemma Preserves.tintPhase {f : Labels → Label} (h : Preserves f)
    (fix : ∀ x, (f x).z = x.val.z) :
    ∃ t : Tint, ∀ x, f x = rawLabel t x.val := by
  obtain ⟨u,m,e⟩ := h.multiplicative
  let y : Labels := ⟨⟨0,1⟩,by simp [Label.Unit]⟩
  have jy : (f y).z = 0 := fix y
  have n : ‖(f y).w‖ = 1 := by
    have k : (f y).Unit := by rw [unit_iff,← e]; exact (u.norm_map _).trans (norm_label _)
    rw [Label.Unit,jy] at k
    simp only [norm_zero] at k
    nlinarith [norm_nonneg (f y).w]
  refine ⟨⟨_,n⟩,fun x => ?_⟩
  let z : Labels := ⟨x.val * y.val, by
    rw [unit_iff,quat_mul,norm_mul,norm_label,norm_label,mul_one]⟩
  have q : f z = f x * f y := by
    apply quat.injective
    rw [← e, quat_mul, m, e, e, ← quat_mul]
  have r := fix z
  rw [q] at r
  change _ * _ - _ = _ * 0 - _ at r
  change _ = Label.mk x.val.z ((f y).w * x.val.w)
  have g : (f x).w * conj (f y).w = x.val.w := by simpa [jy,y] using r
  rw [← g, mul_left_comm,Complex.mul_conj,← Complex.sq_norm,n, ← fix]
  simp

variable [Division] [Division.Laws] [PencilExtension.{0}] [AnomalyAPI]
variable {R : Arith} [R.Coherent] {s : Scalar R}

/-- Oriented physical tests work up to a single phase on the J axis. -/
theorem Voyager.orientation (v : s.Valid) {p : Tests R} (a : Voyager s p) :
    ∃ t : Tint, IsPhysical s (p ∘ (raw t).symm) := by
  have b : Armada s p := ⟨a.test,a.cycles⟩
  have fix (x : Labels) : (heading s p x).z = x.val.z :=
    (glance_read v (a.test x) (axis false) (axis true)).symm.trans (a.norm x)
  obtain ⟨t,k⟩ := (b.preserves v).tintPhase fix
  refine ⟨t,physical_of_bearing v (fun _ => a.test _) (fun q => ?_)⟩
  obtain ⟨x,rfl⟩ := (raw t).surjective q
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  exact k x

end OAI.NumberTheory.Langlands.ED.Physical
