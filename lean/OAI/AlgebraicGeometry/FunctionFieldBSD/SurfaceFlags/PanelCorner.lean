module

import OAI.NumberTheory.Transcendence.Geo.Resolution.Place
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Corner
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Panel
public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Panel

open BFlag Function

variable {k : Type} [Field k] {d m n : ℕ} (P : Panel k d)

abbrev πD (m : ℕ) := P.ι m ≫ P.π

abbrev πK (b : Side) (m n : ℕ) := P.κι b m n ≫ P.πD m

theorem point_injective : Function.Injective P.point :=
  fun _ _ e => ((P.split.point_inj ..).mp e).1

theorem pointD_injective (hm : 0 < m) : Function.Injective (P.pointD hm) :=
  fun _ _ e => P.point_injective (by rw [← P.ι_pointD hm, e, P.ι_pointD])

@[simp] theorem point_inj (b b' : Mark d) : P.point b = P.point b' ↔ b = b' :=
  P.point_injective.eq_iff

@[simp] theorem pointD_inj (hm : 0 < m) (b b' : Mark d) :
    P.pointD hm b = P.pointD hm b' ↔ b = b' :=
  (P.pointD_injective hm).eq_iff


theorem exists_point {b : Side} {p : P.X}
    (hx : ¬ IsUnit (P.F.x p)) (hb : ¬ IsUnit (P.F.axis b p)) :
    ∃ i, P.point (b, i) = p := by
  unfold point
  rw [Subsingleton.elim (IsLocalRing.closedPoint k) (P.π p)]
  exact P.split.exists_point hx hb

theorem exists_pointD (hm : 0 < m) {b : Side} {p : P.D m}
    (hb : ¬ IsUnit (P.F.axisD b m p)) :
    ∃ i, P.pointD hm (b, i) = p := by
  unfold pointD
  rw [Subsingleton.elim (IsLocalRing.closedPoint k) (P.π (P.ι m p))]
  exact P.split.exists_pointD hm hb

theorem pointK_bijective (hm : 0 < m) (hn : 0 < n) (b : Side) :
    Bijective (fun i => show P.K b m n from P.pointK hm hn (b, i)) := by
  constructor
  · intro i j e
    have he := congrArg (P.κι b m n) e
    rw [P.κι_pointK hm hn (b, i), P.κι_pointK hm hn (b, j), P.pointD_inj] at he
    exact congrArg Prod.snd he
  · intro p
    unfold pointK
    rw [Subsingleton.elim (IsLocalRing.closedPoint k) (P.π (P.F.inc b m n p))]
    exact P.split.exists_pointK hm hn p

theorem point_map {P' : Panel k d} {f : P.X ⟶ P'.X} (h : P'.F.pull f = P.F)
    (b : Mark d) : f (P.point b) = P'.point b :=
  P.split.point_map P'.split h b _ _ (Subsingleton.elim ..)

instance finite_K (b : Side) (m n : ℕ) : IsFinite (P.πK b m n) :=
  (P.surface.finite_flat_corner b m n).1

theorem bijective_simple {b : Side} (p : P.K b 1 1) :
    Bijective ((P.πK b 1 1).spStalk p) := by
  have h := P.split.bijective_simple b p
  unfold inc at h
  rw [Category.assoc] at h
  exact h.comp (Resolution.Place.base_bijective _)

open IsLocalRing

theorem nonunit_pointD (hm : 0 < m) (b : Mark d) :
    ¬ IsUnit (P.F.axisD b.1 m (P.pointD hm b)) := by
  rw [axisD, Scheme.Hom.rawMap_apply, isUnit_map_iff, ι_pointD]
  exact (P.split.nonunit_point b _).2

theorem approximate_simple (b : Mark d) (a : (P.F.D 1).𝒪 (P.pointD zero_lt_one b)) :
    ∃ c : k, P.F.axisD b.1 1 (P.pointD zero_lt_one b) ∣
      a - (P.πD 1).spStalk (P.pointD zero_lt_one b) c := by
  revert a
  rw [← P.κι_pointK zero_lt_one zero_lt_one b]
  let p := P.pointK zero_lt_one zero_lt_one b
  intro a
  obtain ⟨c, hc⟩ := (P.bijective_simple p).surjective ((P.κι b.1 1 1).mapOs p a)
  refine ⟨c, ?_⟩
  rw [πK, Scheme.Hom.comp_spStalk] at hc
  have := (P.F.hypK b.1 1 1).mapOs_zero_iff p
  rw [pow_one] at this
  exact (this _).mp ((map_sub ..).trans (sub_eq_zero.mpr hc.symm))


theorem maximalIdeal_D (b : Mark d) :
    maximalIdeal ((P.D 1).Os (P.pointD zero_lt_one b)) =
      Ideal.span {P.F.axisD b.1 1 (P.pointD zero_lt_one b)} := by
  let I := maximalIdeal ((P.D 1).Os (P.pointD zero_lt_one b))
  have hx := P.nonunit_pointD zero_lt_one b
  ext a
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ha => ?_, fun e => I.mem_of_dvd e hx⟩
  obtain ⟨c, hc⟩ := P.approximate_simple b a
  have hc' := I.sub_mem ha (I.mem_of_dvd hc hx)
  rw [sub_sub_cancel] at hc'
  have : c = 0 := by
    by_contra h
    exact hc' ((isUnit_iff_ne_zero.mpr h).map ((P.πD 1).spStalk _))
  simpa only [this, map_zero, sub_zero] using hc

theorem bijective_residue_D (b : Mark d) :
    let O := (P.D 1).Os (P.pointD zero_lt_one b)
    Bijective ((residue O).comp ((P.πD 1).spStalk (P.pointD zero_lt_one b))) := by
  intro O
  refine ⟨RingHom.injective _, ?_⟩
  intro v
  obtain ⟨a, rfl⟩ := residue_surjective v
  obtain ⟨c, hc⟩ := P.approximate_simple b a
  refine ⟨c, ?_⟩
  rw [RingHom.comp_apply, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact (maximalIdeal O).mem_of_dvd hc (P.nonunit_pointD zero_lt_one b)

end Panel
end OAI.AlgebraicGeometry.FunctionFieldBSD
