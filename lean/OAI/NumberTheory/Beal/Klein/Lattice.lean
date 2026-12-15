module
public import OAI.NumberTheory.Beal.Klein.Linear
public import OAI.NumberTheory.Beal.Klein.Theory

/-!
## Basic volumes and lattices

Part of the finite exclusion of (3,4,7).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein
set_option autoImplicit false
open scoped Classical

lemma delta_pos : 0 < delta := Real.sqrt_pos_of_pos (by norm_num)
lemma delta_sq : delta^2 = 108 := Real.sq_sqrt (by norm_num)

namespace Mat

lemma vol_mul (X Y : Mat ℝ) : (X * Y).vol = X.vol * Y.det := by
  rw [vol, det_mul, vol]
  ring

lemma vol_scale (s : ℝ) (X : Mat ℝ) : (X.scale s).vol = s^3 * X.vol := by
  rw [vol, det_scale, vol]
  ring

lemma vol_mul_delta (X : Mat ℝ) : X.vol * delta = X.det :=
  div_mul_cancel₀ _ delta_pos.ne'

lemma det_of_vol {X : Mat ℝ} (h : X.vol = 1) : X.det = delta := by
  rw [← vol_mul_delta, h, one_mul]

end Mat

open Vec Mat
variable {L X : Mat ℝ} {u v : Vec ℝ}

lemma IsZ.intCast (n : ℤ) : IsZ n := ⟨n, rfl⟩

lemma InL.inQ (hu : InL L u) : InQ L u :=
  ⟨1, one_ne_zero, by simpa using hu⟩

lemma InL.a (L : Mat ℝ) : InL L L.a :=
  ⟨.e1, by simpa [Vec.cast, Vec.map, e1] using mulVec_e1 L⟩

lemma InL.b (L : Mat ℝ) : InL L L.b :=
  ⟨.e2, by simpa [Vec.cast, Vec.map, e2] using mulVec_e2 L⟩

lemma InL.c (L : Mat ℝ) : InL L L.c :=
  ⟨.e3, by simpa [Vec.cast, Vec.map, e3] using mulVec_e3 L⟩

lemma InL.add (hu : InL L u) (hv : InL L v) : InL L (u + v) := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  rw [← mulVec_add]
  exact ⟨x+y, congrArg L.mulVec (by ext <;> simp)⟩

lemma InL.scale (hu : InL L u) (n : ℤ) : InL L (u.scale (n:ℝ)) := by
  obtain ⟨x,rfl⟩ := hu
  rw [← mulVec_scale]
  exact ⟨x.scale n, congrArg L.mulVec (by ext <;> simp)⟩

lemma InL.mulVec (h : X.Cols (InL L)) (v : Vec ℤ) : InL L (X.mulVec v.cast) :=
  ((h.1.scale v.x).add (h.2.1.scale v.y)).add (h.2.2.scale v.z)

lemma InQ.of_scale {n : ℤ} (h : InQ L (u.scale (n:ℝ))) (hn : n ≠ 0) : InQ L u := by
  obtain ⟨m, hm, h⟩ := h
  rw [Vec.scale_scale, ← Int.cast_mul] at h
  exact ⟨m * n, mul_ne_zero hm hn, h⟩

lemma InQ.scale (hu : InQ L u) (n : ℤ) : InQ L (u.scale (n:ℝ)) := by
  obtain ⟨m, hm, hu⟩ := hu
  refine ⟨m, hm, ?_⟩
  rw [Vec.scale_scale, mul_comm, ← Vec.scale_scale]
  exact hu.scale n

lemma InQ.scale_inv (hu : InQ L u) {n : ℤ} (hn : n ≠ 0) :
    InQ L (u.scale (n:ℝ)⁻¹) := by
  refine InQ.of_scale ?_ hn
  rwa [Vec.scale_scale, mul_inv_cancel₀ (by exact_mod_cast hn), Vec.one_scale]

lemma InQ.add (hu : InQ L u) (hv : InQ L v) : InQ L (u + v) := by
  obtain ⟨m, hm, hu⟩ := hu
  obtain ⟨n, hn, hv⟩ := hv
  refine ⟨m*n, mul_ne_zero hm hn, ?_⟩
  rw [Int.cast_mul, Vec.scale_add]
  apply InL.add
  · rw [mul_comm, ← Vec.scale_scale]
    exact hu.scale n
  · rw [← Vec.scale_scale]
    exact hv.scale m

lemma InQ.mulVec (h : X.Cols (InQ L)) (v : Vec ℤ) : InQ L (X.mulVec v.cast) :=
  ((h.1.scale v.x).add (h.2.1.scale v.y)).add (h.2.2.scale v.z)

/-- Cast convenience for volumes. -/
lemma Mat.vol_mul_int (X : Mat ℝ) (U : Mat ℤ) :
    (X * U.cast).vol = X.vol * U.det := by
  rw [vol_mul]
  simp [det, Vec.dot, cross]

lemma InQ.vol (h : X.Cols (InQ L)) (hvol : L.vol = 1) :
    ∃ n d : ℤ, d ≠ 0 ∧ X.vol * (d:ℝ) = n := by
  obtain ⟨⟨m, hm, x, hx⟩, ⟨n, hn, y, hy⟩, p, hp, z, hz⟩ := h
  let U : Mat ℤ := ⟨x,y,z⟩
  refine ⟨U.det, m*n*p, mul_ne_zero (mul_ne_zero hm hn) hp, ?_⟩
  have he : L * U.cast = ⟨X.a.scale (m:ℝ), X.b.scale (n:ℝ), X.c.scale (p:ℝ)⟩ :=
    Mat.ext hx hy hz
  have ht := vol_mul_int L U
  rw [he, hvol, one_mul] at ht
  rw [← ht]
  simp [Mat.vol, det, scale_cross, cross_scale, scale_dot, dot_scale]
  ring

end OAI.NumberTheory.Beal.Klein
