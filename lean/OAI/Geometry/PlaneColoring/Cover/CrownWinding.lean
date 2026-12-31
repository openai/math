module

public import OAI.Geometry.PlaneColoring.Cover.CrownPointing
public import OAI.Geometry.PlaneColoring.Cover.BeamHull
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Winding around a crown, via polar lifting
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

structure Compass (H : Cover) (x : ℂ) (k : ℤ) extends Circuit H x where
  aim : Color → ℝ
  dot {a : Color} {t : ℝ} : H.Tangent x a t → 0 < ⟪ray (aim a), ray t⟫_ℝ
  mid : ℤ → ℝ
  ray_mid (i) : ray (mid i) = ray (aim (color i))
  gap (i) : |mid (i+1) - mid i| ≤ 3
  shift (i) : mid (i+n) = mid i + k * (6:ℝ)

private lemma primitive (g : ℤ → ℝ) (t : ℝ) :
    ∃ f : ℤ → ℝ, f 0 = t ∧ ∀ i, f (i+1) = f i + g i := by
  let f (i : ℤ) : ℝ := i.inductionOn' 0 t (fun i _ y => y + g i) (fun i _ y => y - g (i-1))
  refine ⟨f, Int.inductionOn'_self, fun i => ?_⟩
  rcases le_or_gt 0 i with hi|hi
  · unfold f
    rw [Int.inductionOn'_add_one hi]
  · have h : f (i+1-1) = f (i+1) - g (i+1-1) := by
      unfold f
      rw [Int.inductionOn'_sub_one (by omega)]
    rw [add_sub_cancel_right] at h
    linarith

private lemma int_step {P : ℤ → Prop} (h0 : P 0) (hs : ∀ i, P (i+1) ↔ P i) (i) : P i :=
  i.inductionOn' 0 h0 (fun j _ => (hs _).mpr) (fun j _ => by simpa using (hs (j-1)).mp)

lemma shift_mul {f : ℤ → ℝ} {n : ℤ} {r : ℝ} (h : ∀ i, f (i+n) = f i + r) (i j : ℤ) :
    f (i+n*j) = f i + j*r := by
  revert j
  apply int_step
  · simp
  · intro j
    rw [mul_add_one, ← add_assoc, h]
    push_cast
    rw [add_one_mul, ← add_assoc, add_left_inj]

private lemma short_lift {f : ℤ → ℝ} {n : ℤ} (hf : ∀ i, f (i+n) = f i) :
    ∃ (k : ℤ) (m : ℤ → ℝ), (∀ i, ray (m i) = ray (f i)) ∧
      (∀ i, |m (i+1) - m i| ≤ 3) ∧ ∀ i, m (i+n) = m i + k*(6:ℝ) := by
  choose wrap hw ew using close_angle 0
  let g i := wrap (f (i+1) - f i)
  have hg i : g (i+n) = g i := by
    unfold g
    rw [add_right_comm, hf, hf]
  obtain ⟨m,h0,hm⟩ := primitive g (f 0)
  have he : ∀ i, ray (m i) = ray (f i) := by
    refine int_step (by rw [h0]) fun i => ?_
    have : ray (f (i+1)) = ray (f i) * ray (g i) := by
      unfold g
      rw [ew, ← ray_add, add_sub_cancel]
    rw [hm, ray_add, this, mul_left_inj' (ray_ne_zero _)]
  obtain ⟨k,hk⟩ := ray_eq_ray_iff.mp
    (show ray (m (0+n)) = ray (m 0) by rw [he, he, hf])
  refine ⟨k,m,he,?_,int_step hk (fun i => ?_)⟩
  · intro i
    rw [hm, add_sub_cancel_left]
    simpa using hw (f (i+1) - f i)
  · rw [add_right_comm, hm, hm i, hg, add_right_comm (m i), add_left_inj]

private lemma exists_compass [H.Good] [H.HasParity] (h : H.Crown x) :
    ∃ k, Nonempty (Compass H x k) := by
  obtain ⟨C⟩ := h.circuit
  have aux (a) : ∃ c, ∀ t, H.Tangent x a t → 0 < ⟪ray c, ray t⟫_ℝ := by
    by_cases ha : a ∈ H.M x
    · exact (h.pointed ha).2
    exact ⟨0, fun _ ht => (ha ht.mem).elim⟩
  choose aim dot using aux
  obtain ⟨k,m,he,hg,hs⟩ := short_lift (f := fun i => aim (C.color i)) (fun i => congrArg aim (C.period i))
  exact ⟨k,⟨⟨C, aim, dot _ _, m, he, hg, hs⟩⟩⟩

@[expose] def closeMid (u t : ℝ) := |u-t| < 3/2

namespace closeMid

variable {u v : ℝ}

lemma lift (h : 0 < ⟪ray s, ray t⟫_ℝ) : ∃ u, ray u = ray s ∧ closeMid u t := by
  obtain ⟨u,hu,he⟩ := close_angle t s
  rw [← he, inner_ray_pos hu] at h
  exact ⟨_,he,h⟩

lemma symm (h : closeMid u t) : closeMid t u := by rw [closeMid, abs_sub_comm]; exact h

lemma eq (h : closeMid u t) (h' : closeMid v t) (he : ray u = ray v) : u = v :=
  ray_inj ((abs_sub_le u t v).trans_lt ((add_lt_add h h'.symm).trans (by norm_num))) he

lemma step (h : closeMid u t) (hg : |v-u| ≤ 3) (hd : 0 < ⟪ray v, ray t⟫_ℝ) : closeMid v t := by
  obtain ⟨w,ew,hw⟩ := lift hd
  have : |v-w| < 6 := calc
    _ ≤ |v-u| + |u-w| := abs_sub_le ..
    _ < 3 + (3/2 + 3/2) :=
      add_lt_add_of_le_of_lt hg ((abs_sub_le ..).trans_lt (add_lt_add h hw.symm))
    _ = 6 := by norm_num
  exact ray_inj this ew.symm ▸ hw

lemma add (h : closeMid u t) (s) : closeMid (u+s) (t+s) := by simpa [closeMid]

end closeMid

namespace Compass

open Polar
variable {k : ℤ} (C : Compass H x k) {i j : ℤ}

lemma ray_eq (h : C.color i = C.color j) : ray (C.mid i) = ray (C.mid j) := by
  rw [C.ray_mid, C.ray_mid, h]

lemma gap_left (i) : |C.mid (i-1) - C.mid i| ≤ 3 := by
  rw [abs_sub_comm]
  simpa using C.gap (i-1)

structure Spot (C : Compass H x k) (y : ℂ) (t : ℝ) : Prop where
  sub : H.M y ⊆ H.M x
  edge {a b : Color} : H.Edge y a b → H.Edge x a b
  pos {a : Color} : a ∈ H.M y → 0 < ⟪ray (C.aim a), ray t⟫_ℝ

lemma eventually_spot : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t, C.Spot (atRay x r t) t := by
  have hp : ∀ᶠ y in 𝓝[≠] x, ∀ a ∈ H.M y, 0 < ⟪ray (C.aim a), NormedSpace.normalize (y-x)⟫_ℝ := by
    rw [eventually_all]
    intro a
    refine eventually_nhdsNE_of_beams (fun t => ?_)
    by_cases ht : H.Tangent x a t
    · have hc : Continuous (fun z : ℂ => ⟪ray (C.aim a), z⟫_ℝ) := by fun_prop
      have hpos := (hc.continuousAt.tendsto.comp (tendsto_normalize_beam x t)).eventually
        (lt_mem_nhds (C.dot ht))
      exact hpos.mono fun _ hy _ => hy
    · exact (not_frequently.mp ht).mono fun _ hn ha => (hn (H.mem_M.mp ha)).elim
  filter_upwards [eventually_polar (hp.and
    (((H.eventually_M_subset x).and (eventually_edge_local H x)).filter_mono nhdsWithin_le_nhds)),
    self_mem_nhdsWithin] with r hr (hr' : 0 < r) t
  obtain ⟨hp,hm,he⟩ := hr t
  have e : NormedSpace.normalize (atRay x r t - x) = ray t := by
    rw [atRay, add_sub_cancel_left, NormedSpace.normalize, norm_smul, norm_ray, mul_one, Real.norm_of_nonneg hr'.le,
      inv_smul_smul₀ hr'.ne']
  rw [e] at hp
  exact ⟨hm, he _ _, hp _⟩

/-- Does the color have a lift near direction t, indexed in I? -/
@[expose] def Indexed (I : Set ℤ) (t : ℝ) (a : Color) :=
  ∃ i ∈ I, C.color i = a ∧ closeMid (C.mid i) t

lemma indexed_stable (I) (h : C.Spot y t) (ha : a ∈ H.M y) :
    ∀ᶠ s in 𝓝 t, C.Indexed I t a ↔ C.Indexed I s a := by
  obtain ⟨u,eu,hu⟩ := closeMid.lift (h.pos ha)
  have aux {t} (ht : closeMid u t) :
      C.Indexed I t a ↔ ∃ i ∈ I, C.color i = a ∧ C.mid i = u :=
    ⟨by rintro ⟨i,hi,rfl,hm⟩; exact ⟨_,hi,rfl,hm.eq ht ((C.ray_mid _).trans eu.symm)⟩,
     by rintro ⟨i,hi,rfl,h⟩; exact ⟨_,hi,rfl,h.symm ▸ ht⟩⟩
  exact ((continuous_const.sub continuous_id').abs.continuousAt.eventually
    (gt_mem_nhds hu)).mono fun _ hs => (aux hu).trans (aux hs).symm

lemma step (h : C.Spot y t) (he : H.Edge y (C.color i) b) (hi : closeMid (C.mid i) t) :
    ∃ j, (j = i+1 ∨ j = i-1) ∧ C.color j = b ∧ closeMid (C.mid j) t := by
  rcases C.toCircuit.neighbors (h.edge he) with rfl|rfl
  · exact ⟨_, .inl rfl, rfl, hi.step (C.gap _) (by rw [C.ray_mid]; exact h.pos he.right)⟩
  · exact ⟨_, .inr rfl, rfl, hi.step (C.gap_left _) (by rw [C.ray_mid]; exact h.pos he.right)⟩

lemma eventually_indexed : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t, ∀ a ∈ H.M (atRay x r t),
    C.Indexed univ t a := by
  filter_upwards [C.eventually_spot] with r hr
  have hc : Continuous (atRay x r) :=
    continuous_const.add ((continuous_const (y := r)).smul continuous_ray)
  refine invariant hc (fun t _ => C.indexed_stable _ (hr t)) ?_ ?_
  · rintro t _ b he ⟨i,-,rfl,hi⟩
    obtain ⟨j,-,rfl,hj⟩ := C.step (hr t) he hi
    exact ⟨_,trivial,rfl,hj⟩
  obtain ⟨a,ha⟩ := H.M_nonempty (atRay x r 0)
  obtain ⟨i,rfl⟩ := C.mem_iff.mp ((hr _).sub ha)
  obtain ⟨t,et,ht⟩ := closeMid.lift (s := 0) (t := C.mid i)
    (by rw [real_inner_comm,C.ray_mid]; exact (hr _).pos ha)
  refine ⟨t,C.color i,?_,_,trivial,rfl,ht.symm⟩
  rwa [atRay,et]

include C in
lemma wind : k = 1 ∨ k = -1 := by
  obtain ⟨r,hr⟩ := C.eventually_indexed.exists
  obtain ⟨a,ha⟩ := H.M_nonempty (atRay x r 0)
  obtain ⟨i,-,rfl,hi⟩ := hr 0 _ ha
  obtain ⟨j,-,he,hj⟩ := hr (0+6) (C.color i) (by rwa [atRay,ray_add_six])
  have hm := hj.eq (hi.add 6) (by rw [ray_add_six,C.ray_eq he])
  obtain ⟨z,rfl⟩ := Int.modEq_iff_add_fac.mp (C.eq_iff.mp he.symm)
  rw [shift_mul C.shift] at hm
  have e : (k:ℝ)*z = 1 := by linarith
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v := z)
  exact_mod_cast e

end Compass

lemma Crown.compass [H.Good] [H.HasParity] (h : H.Crown x) :
    Nonempty (Compass H x 1) := by
  obtain ⟨k,⟨C⟩⟩ := exists_compass h
  rcases C.wind with rfl|rfl
  · exact ⟨C⟩
  refine ⟨⟨C.toCircuit.reverse,C.aim,C.dot,fun i => C.mid (2-i),fun _ => C.ray_mid _,?_,?_⟩⟩
  · intro i
    rw [← sub_sub]
    exact C.gap_left _
  · intro i
    change C.mid (2 - (i+C.n)) = _
    have hs := C.shift (2 - (i+C.n))
    rw [show 2-(i+C.n)+C.n = (2-i : ℤ) by omega] at hs
    push_cast at *
    linarith

end OAI.Geometry.PlaneColoring.Cover
