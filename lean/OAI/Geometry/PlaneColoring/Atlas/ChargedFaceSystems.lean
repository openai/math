module

public import OAI.Geometry.PlaneColoring.GridAtlas
import OAI.Geometry.PlaneColoring.Atlas.SeaDegree
import OAI.Geometry.PlaneColoring.Sea.Ports

/-!
Parity Sea theorem. We obtain charged systems directly on the grid,
without an intervening planar skeleton or a Hex theorem.
-/

noncomputable section
namespace OAI.Geometry.PlaneColoring.Atlas
open Sea Grid Finset CharTwo

variable (A : Atlas) (c : ℂ)

private lemma loc_junctions {j k : A.J} (h : A.sys j = A.sys k) (i l : Fin 3) :
    dist (A.loc c (A.corner j i)) (A.loc c (A.corner k l)) ≤ 6 := by
  let x := A.pos (j.1.vert i) - c
  let y := A.pos (k.1.vert l) - c
  have hd : dist x y ≤ 2 := by
    unfold x y
    rw [dist_sub_right]
    exact (A.sys_dist h i l).trans (by linarith [A.δ_small])
  calc
    _ ≤ dist (A.loc c (A.corner j i)) x + dist x (A.loc c (A.corner k l)) := dist_triangle ..
    _ ≤ 2 + (2 + 2) := by
      refine add_le_add (A.near_loc ..) ((dist_triangle _ y _).trans (add_le_add hd ?_))
      rw [dist_comm]
      exact A.near_loc ..
    _ = _ := by norm_num

private def graph : Six A.Tile where
  pos := A.loc c
  lab := A.label
  edge := A.Link
  symm := A.link_symm
  diff := A.link_label
  near := A.Near
  refl := A.near_refl
  flip := A.near_symm
  short := by
    rintro u v (e|n)
    · obtain ⟨d,_,rfl,rfl⟩ := e
      exact (A.loc_junctions c (j := d.1) rfl d.2 (d.2+1)).trans (by norm_num)
    · rw [loc, loc, dist_sub_right]
      exact (A.near_dist (by simpa using n)).trans (by linarith [A.δ_small])

private def patch (S : A.Sys) : (A.graph c).Patch where
  pal := A.triple S
  card := A.triple_card S
  hit := A.Occurs S
  lab_mem _ := A.occurs_label
  agree := by
    rintro x y hx hy l b hb ⟨_,ex,_⟩ ⟨_,ey,_⟩
    have ax := A.link_active ex
    have ay := A.link_active ey
    ext t
    constructor
    · rintro ⟨h,⟨u,e,k⟩,n⟩
      change A.label u = b at k
      exact ⟨h.trans l, ⟨u,e,k⟩, A.compare_left e (k ▸ hb) hx hy ax ay h (h.trans l) n⟩
    · rintro ⟨h,⟨u,e,k⟩,n⟩
      change A.label u = b at k
      exact ⟨h.trans l.symm, ⟨u,e,k⟩,
        A.compare_left e (k ▸ hb) hy hx ay ax h (h.trans l.symm) n⟩

private def raw (d : A.D) := W (A.loc c (A.src d)) (A.loc c (A.tgt d))

private lemma raw_back (d : A.D) : A.raw c (A.back d) = A.raw c d := by
  unfold raw
  rw [A.src_back, A.tgt_back, W_symm]

/-- Corrected dart costs with constant triangle sum in each system.
On pure bands we simply use the patch splitting; both sides of the
band belong to the same system. -/
private theorem corrected :
    ∃ f : A.D → F₂,
      (∀ d, f (A.back d) = f d) ∧
      (∀ d, A.Through d → 6000 < ‖A.loc c (A.src d)‖ → f d = A.raw c d) ∧
      (∀ j j' : A.J, A.sys j = A.sys j' → ∑ i, f (j,i) = ∑ i, f (j',i)) := by
  obtain ⟨corr,sym,agree,hs⟩ := (A.graph c).correction
  choose g k ksym split using fun S => hs (A.patch c S)
  let f (d : A.D) :=
    g (A.sys d.1) (A.src d) + g (A.sys d.1) (A.tgt d) +
      k (A.sys d.1) (A.label (A.src d)) (A.label (A.tgt d))
  have through (d : A.D) (h : A.Through d) :
      f d = corr (A.src d) (A.tgt d) :=
    (split _ _ _ (A.occurs_corner ..) (A.occurs_corner ..) (A.through_link h)).symm
  refine ⟨f, fun d => ?_, fun d h far => ?_, fun j j' eq => ?_⟩
  · by_cases h : A.Through d
    · rw [through _ ((A.through_back d).mpr h), through _ h, A.src_back, A.tgt_back, sym]
    · unfold f
      rw [A.sys_back d h, A.src_back, A.tgt_back, ksym, add_comm (g _ _)]
  · exact (through _ h).trans (agree _ _ (A.through_link h) far)
  · have q (j : A.J) :
        ∑ i, f (j,i) = cir (k (A.sys j)) (fun i => A.label (A.corner j i)) := by
      unfold f Paving.src Paving.tgt
      rw [sum_add_distrib, sum_add_distrib]
      have : (∑ i, g (A.sys j) (A.corner j (i+1))) =
          ∑ i, g (A.sys j) (A.corner j i) :=
        Equiv.sum_comp (Equiv.addRight 1) (fun i => g (A.sys j) (A.corner j i))
      simp only [this, CharTwo.add_self_eq_zero, zero_add]
      rfl
    rw [q, q, eq]
    apply cir_image _ (ksym _) _ _ (A.corner_inj _)
    intro i
    apply (A.triple_spec _ _).mp
    rw [← eq]
    exact (A.triple_spec _ _).mpr ⟨i,rfl⟩

/-- Arbitrarily far systems with odd number of junctions. -/
public theorem sea (R : ℝ) :
    ∃ S : A.Sys, Odd (A.sysJunctions S).card ∧
      ∀ j ∈ A.sysJunctions S, ∀ k, R < ‖A.pos (j.1.vert k)‖ := by
  classical
  let c : ℂ := ↑(R + 7000)
  have hc : R + 7000 ≤ ‖c‖ := by simpa only [c,Complex.norm_real, Real.norm_eq_abs] using le_abs_self (R + 7000)
  -- Use every system coming sufficiently close to c.
  have fin := (Face.finite_incident
    (A.finite_pos (Metric.isBounded_closedBall (x := c) (r := 6002)))).preimage
    (Subtype.val_injective (p := A.Tri)).injOn
  let systems := (fin.image A.sys).toFinset
  have occurs (j : A.J) (i : Fin 3) (h : ‖A.loc c (A.corner j i)‖ ≤ 6000) :
      A.sys j ∈ systems := by
    apply (fin.image A.sys).mem_toFinset.mpr
    refine ⟨j,⟨i,?_⟩,rfl⟩
    let v := j.1.vert i
    change dist (A.pos v) c ≤ 6002
    have h' := A.near_loc c v
    change dist (A.loc c (A.corner j i)) _ ≤ 2 at h'
    rw [dist_eq_norm]
    rw [dist_comm, dist_eq_norm] at h'
    linarith [norm_sub_norm_le (A.pos v - c) (A.loc c (A.corner j i))]

  have distant (S) (hs : S ∈ systems) (j : A.J) (hj : j ∈ A.sysJunctions S) (i : Fin 3) :
      R < ‖A.pos (j.1.vert i)‖ := by
    obtain ⟨j',⟨i',h⟩,rfl⟩ := (fin.image A.sys).mem_toFinset.mp hs
    have d : dist (A.pos (j.1.vert i)) c ≤ 6004 := by
      apply (dist_triangle _ (A.pos (j'.1.vert i')) _).trans
      exact (add_le_add (A.sys_dist (A.mem_sysJunctions.mp hj) i i')
        (show dist (A.pos (j'.1.vert i')) c ≤ 6002 from h)).trans
          (by linarith [A.δ_small])
    rw [dist_comm, dist_eq_norm] at d
    linarith [norm_sub_norm_le c (A.pos (j.1.vert i))]
  let z := systems.biUnion A.sysJunctions
  have mem_z (j : A.J) : j ∈ z ↔ A.sys j ∈ systems := by simp [z]
  have deg : ∑ j ∈ z, ∑ i, A.raw c (j,i) = 1 := by
    apply A.degree c z
    intro j q
    apply (mem_z j).mpr
    apply occurs j 0
    by_contra! h
    let p i := A.loc c (A.corner j i)
    apply q
    change cir W p = 0
    rw [cir_eq, W_far 6 (show 2 * 6 < ‖p 0‖ from lt_trans (by norm_num) h)
      (show dist (p 0) (p 1) ≤ 6 from A.loc_junctions c rfl _ _)
      (show dist (p 0) (p 2) ≤ 6 from A.loc_junctions c rfl _ _),
      W_symm (p 2), CharTwo.add_cancel_left, CharTwo.add_self_eq_zero]
  obtain ⟨f, back, far, same⟩ := A.corrected c
  have odd : ∑ j ∈ z, ∑ i, f (j,i) = 1 := by
    rw [← deg, ← CharTwo.add_eq_zero, ← sum_add_distrib]
    simp only [← sum_add_distrib]
    apply cancel z (fun d => f d + A.raw c d) A.back A.back_back A.back_ne
    · intro d
      simp only [back, raw_back]
    · intro d hd hn
      have thru : A.Through d := by
        rw [through_iff]
        exact fun e => hn ((mem_z _).mpr (e ▸ (mem_z _).mp hd))
      have h : 6000 < ‖A.loc c (A.src (A.back d))‖ :=
        lt_of_not_ge fun e => hn ((mem_z _).mpr (occurs _ _ e))
      exact CharTwo.add_eq_zero.mpr <|
        (back d).symm.trans <| (far _ ((A.through_back d).mpr thru) h).trans (A.raw_back c d)
  have dj : Set.PairwiseDisjoint (↑systems) A.sysJunctions := by
    intro S _ T _ h
    exact Finset.disjoint_left.mpr fun j hs ht =>
      h ((A.mem_sysJunctions.mp hs).symm.trans (A.mem_sysJunctions.mp ht))
  unfold z at odd
  rw [sum_biUnion dj] at odd
  obtain ⟨S,hs,h⟩ := exists_ne_zero_of_sum_ne_zero (odd.symm ▸ one_ne_zero)
  refine ⟨S,?_,distant _ hs⟩
  rw [← Nat.not_even_iff_odd]
  intro e
  obtain ⟨j,hj⟩ := A.sys_surj S
  apply h
  rw [sum_congr rfl (show ∀ i ∈ A.sysJunctions S, (∑ l, f (i,l)) = ∑ l, f (j,l)
      from fun i hi => same i j ((A.mem_sysJunctions.mp hi).trans hj.symm)),
    sum_const, nsmul_eq_mul, CharTwo.natCast_eq_ite, ite_eq_left e, zero_mul]
